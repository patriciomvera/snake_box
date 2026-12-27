import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1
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
private def s33469 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3309863) (lf 13557497930) (lf 90117)) (node (lf 253979) (lf 1035937874518523976) (lf 253979) (lf 253979)) (node (lf 12953559221) (lf 7527109351664846848054) (lf 12953559221) (lf 12953559221)) (node (lf 120410684874907) (lf 134703328591940) (lf 120410684874907) (lf 120410684874907))) (node (node (lf 13490069641) (lf 3408225) (lf 13490069641) (lf 13490069641)) (node (lf 125906229436579) (lf 7379472332187444281368) (lf 125906229436579) (lf 125906229436579)) (node (lf 117111478853765) (lf 9150485882748046737466) (lf 117111478853765) (lf 117111478853765)) (node (lf 15504023779) (lf 1071931485487693832) (lf 15504023779) (lf 15504023779))) (node (node (lf 14026940553) (lf 819749693805658123) (lf 14026940553) (lf 14026940553)) (node (lf 97318390292621) (lf 9150620972045170425880) (lf 97318390292621) (lf 97318390292621)) (node (lf 13758980291) (lf 8265096218100487585864) (lf 13758980291) (lf 13758980291)) (node (lf 1648378493358686254) (lf 12349243412) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 13745439023113) (lf 963870384875814966) (lf 13745439023113) (lf 13745439023113)) (node (lf 169328347856932) (lf 8412697176895033917484) (lf 169328347856932) (lf 169328347856932)) (node (lf 123709085524113) (lf 9150621008329054142554) (lf 123709085524113) (lf 123709085524113)) (node (lf 2105589) (lf 122056528871456) (lf 2105589) (lf 2105589)))) (node (node (node (lf 1335431) (lf 3391803) (lf 122058944790596) (lf 1335431)) (node (lf 10625612834976808763408) (lf 1026932874555457612) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 450591) (lf 7527172402059630149686) (lf 450591) (lf 450591)) (node (lf 53332690034775) (lf 828743704423596040) (lf 53332690034775) (lf 53332690034775))) (node (node (lf 11611021453) (lf 3424627) (lf 11611021453) (lf 11611021453)) (node (lf 10847144912192639614982) (lf 8486313005409049673752) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 56630687899719) (lf 8265123232001670463546) (lf 56630687899719) (lf 56630687899719)) (node (lf 6778560549) (lf 6272631652368769122316) (lf 6778560549) (lf 6778560549))) (node (node (lf 14161207443) (lf 981879282806915083) (lf 14161207443) (lf 14161207443)) (node (lf 3154468903) (lf 8043600165833586163756) (lf 3154468903) (lf 3154468903)) (node (lf 121509793849541) (lf 8486529204579442917448) (lf 121509793849541) (lf 121509793849541)) (node (lf 974931) (lf 8191102048734865047574) (lf 974931) (lf 974931))) (node (node (lf 6789122479188201341064) (lf 918836583665713159) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 3691307031) (lf 7084387492795500675124) (lf 3691307031) (lf 3691307031)) (node (lf 14698602707) (lf 1103492968507588616) (lf 14698602707) (lf 14698602707)) (node (lf 3195139) (lf 96768163708966) (lf 3195139) (lf 3195139)))) (node (node (node (lf 4630683653) (lf 3342663) (lf 13556842570) (lf 4630683653)) (node (lf 106113677861009) (lf 981902375571374166) (lf 106113677861009) (lf 106113677861009)) (node (lf 4765294659) (lf 8412670160794827784246) (lf 4765294659) (lf 4765294659)) (node (lf 122610245099679) (lf 8191075019440519381000) (lf 122610245099679) (lf 122610245099679))) (node (node (lf 81605370723245044590002182) (lf 3441023) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11879620745) (lf 8264979098121896673304) (lf 11879620745) (lf 11879620745)) (node (lf 8486466157489772093574) (lf 7822338327135587500096) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 108203214782563847118798886) (lf 909828289194442764) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 12147957909) (lf 864790088797028363) (lf 12147957909) (lf 12147957909)) (node (lf 11215908654132681342992) (lf 7527136367765052981292) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 7449731147) (lf 9150593979034708475980) (lf 7449731147) (lf 7449731147)) (node (lf 1108019663920054450) (lf 130851950936086) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 102815008776339) (lf 900825487650652224) (lf 102815008776339) (lf 102815008776339)) (node (lf 136901614297269) (lf 9150449850652492824628) (lf 136901614297269) (lf 136901614297269)) (node (lf 9003002017000365523092) (lf 16442900502) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3244301) (lf 792726999885283370) (lf 3244301) (lf 3244301)))) (node (node (node (lf 581639) (lf 3424597) (lf 581639) (lf 581639)) (node (lf 12013854883) (lf 1035951068658057312) (lf 12013854883) (lf 12013854883)) (node (lf 55531042021443) (lf 7379562422871689527354) (lf 55531042021443) (lf 55531042021443)) (node (lf 123710025113761) (lf 101164197412872) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 1140957193) (lf 864774695634010123) (lf 1140957193) (lf 1140957193)) (node (lf 11611234467) (lf 8486421091800106762264) (lf 11611234467) (lf 11611234467)) (node (lf 114912455614661) (lf 9150548936441364922432) (lf 114912455614661) (lf 114912455614661)) (node (lf 1621353597059760200) (lf 130851279847436) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 100615582834835) (lf 1035926879670681652) (lf 100615582834835) (lf 100615582834835)) (node (lf 3557187619) (lf 7822338316140471222316) (lf 3557187619) (lf 3557187619)) (node (lf 53331750395977) (lf 9150621005030519259220) (lf 53331750395977) (lf 53331750395977)) (node (lf 16712130791) (lf 828753601639006240) (lf 16712130791) (lf 16712130791))) (node (node (lf 14832378005) (lf 1026926277485690944) (lf 14832378005) (lf 14832378005)) (node (lf 9150449853405433594008) (lf 9150539922645040398388) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 999917328870719638) (lf 134701315325990) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3408153) (lf 108863462883376) (lf 3408153) (lf 3408153))))) (node (node (node (node (lf 286731) (lf 3178801) (lf 14899675230) (lf 286731)) (node (lf 10805829787) (lf 1117002668079775816) (lf 10805829787) (lf 10805829787)) (node (lf 1548469) (lf 8412553067204515938358) (lf 1548469) (lf 1548469)) (node (lf 990912328639266970) (lf 134703462809670) (lf 990912328639266970) (lf 990912328639266970))) (node (node (lf 106507) (lf 3539297) (lf 106507) (lf 106507)) (node (lf 12148056197) (lf 8486276976612030644248) (lf 12148056197) (lf 12148056197)) (node (lf 125907840311429) (lf 8265060181606887161914) (lf 125907840311429) (lf 125907840311429)) (node (lf 1892579) (lf 82472767504396) (lf 1892579) (lf 1892579))) (node (node (lf 7674638256168252833928) (lf 864785690750451719) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 97318390243469) (lf 7379508371979579588652) (lf 97318390243469) (lf 97318390243469)) (node (lf 14698504387) (lf 8043744296414825070664) (lf 14698504387) (lf 14698504387)) (node (lf 16040911055) (lf 114359142055956) (lf 16040911055) (lf 16040911055))) (node (node (lf 1261021641035644936) (lf 1026920777309929483) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 101716973740181) (lf 8486511174787770613804) (lf 101716973740181) (lf 101716973740181)) (node (lf 1728595) (lf 9150621013826612281444) (lf 1728595) (lf 1728595)) (node (lf 2007229) (lf 828755800930730020) (lf 2007229) (lf 2007229)))) (node (node (node (lf 1597579) (lf 3309887) (lf 111063962566726) (lf 1597579)) (node (lf 10805829785) (lf 1117004866834595916) (lf 10805829785) (lf 10805829785)) (node (lf 175926222913568) (lf 8412616117599299239990) (lf 175926222913568) (lf 175926222913568)) (node (lf 6510338079) (lf 828744803935240200) (lf 6510338079) (lf 6510338079))) (node (node (lf 13758472325) (lf 3408249) (lf 13758472325) (lf 13758472325)) (node (lf 15503515811) (lf 7379517368183718068248) (lf 15503515811) (lf 15503515811)) (node (lf 98531217821735768226848774) (lf 8486511182484352008250) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 134155788370084) (lf 7453232280287582666764) (lf 134155788370084) (lf 134155788370084))) (node (node (lf 1220629) (lf 1026915279751708683) (lf 1220629) (lf 1220629)) (node (lf 909359) (lf 9150404810258172526636) (lf 909359) (lf 909359)) (node (lf 121510062301325) (lf 8412670172889455689804) (lf 121510062301325) (lf 121510062301325)) (node (lf 679987) (lf 891813891356016662) (lf 679987) (lf 679987))) (node (node (lf 828750302635278472) (lf 954865381221548043) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 135802102669463) (lf 8264979113515059462196) (lf 135802102669463) (lf 135802102669463)) (node (lf 14698569875) (lf 134699302060040) (lf 14698569875) (lf 14698569875)) (node (lf 3318163) (lf 107763280150566) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13221568645) (lf 3260747) (lf 14899019870) (lf 13221568645)) (node (lf 1335331) (lf 1035945571099918422) (lf 1335331) (lf 1335331)) (node (lf 13356277955) (lf 8412679167994082541622) (lf 13356277955) (lf 13356277955)) (node (lf 1008928926708908190) (lf 7305658325498614562824) (lf 1008928926708908190) (lf 1008928926708908190))) (node (node (lf 1433745) (lf 123154362793995) (lf 1433745) (lf 1433745)) (node (lf 101166882275492) (lf 7379562404179991855128) (lf 101166882275492) (lf 101166882275492)) (node (lf 57729259987013) (lf 8412634137495366893632) (lf 57729259987013) (lf 57729259987013)) (node (lf 135805726941351) (lf 7305793435686459179020) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 12147925125) (lf 918833285130780683) (lf 12147925125) (lf 12147925125)) (node (lf 12953460911) (lf 8265006130714777223212) (lf 12953460911) (lf 12953460911)) (node (lf 14027448523) (lf 8043744303011894837332) (lf 14027448523) (lf 14027448523)) (node (lf 2007221) (lf 891813891624452122) (lf 2007221) (lf 2007221))) (node (node (lf 8043618172539877081226) (lf 918839886428602432) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12416639129) (lf 8043681235024925491252) (lf 12416639129) (lf 12416639129)) (node (lf 52232641372183) (lf 1103473179177041956) (lf 52232641372183) (lf 52232641372183)) (node (lf 3211535) (lf 999900283755282474) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1630343) (lf 3408215) (lf 1630343) (lf 1630343)) (node (lf 1351717) (lf 1035953265466703879) (lf 1351717) (lf 1351717)) (node (lf 55531042086981) (lf 8043645209526441345082) (lf 55531042086981) (lf 55531042086981)) (node (lf 1153045214564942032) (lf 882780300735184904) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 2214731785) (lf 963853892201398296) (lf 2214731785) (lf 2214731785)) (node (lf 12550758563) (lf 8043744270026546003992) (lf 12550758563) (lf 12550758563)) (node (lf 114362699792580) (lf 9150566950839874437184) (lf 114362699792580) (lf 114362699792580)) (node (lf 16040681643) (lf 82473304375316) (lf 16040681643) (lf 16040681643))) (node (node (lf 118209782161559) (lf 837769595309211702) (lf 118209782161559) (lf 118209782161559)) (node (lf 12282405043) (lf 8412634126500250615852) (lf 12282405043) (lf 12282405043)) (node (lf 114912858317001) (lf 9150566962934502342742) (lf 114912858317001) (lf 114912858317001)) (node (lf 16577781943) (lf 828755800662294560) (lf 16577781943) (lf 16577781943))) (node (node (lf 14832279693) (lf 1116998268757737483) (lf 14832279693) (lf 14832279693)) (node (lf 1414162721943142426) (lf 8486466143189543338036) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 9076798001593970114710) (lf 1103503966308384816) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3244315) (lf 122057602613296) (lf 3244315) (lf 3244315))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375413) (lf 7453376426261984362564) (lf 77978150488493595035746308)) (node (lf 14966579355) (lf 963882476215304203) (lf 14966579355) (lf 14966579355)) (node (lf 4362526767) (lf 7527136373262611120182) (lf 4362526767) (lf 4362526767)) (node (lf 1810651) (lf 134704133898320) (lf 1810651) (lf 1810651))) (node (node (lf 1155211) (lf 3408231) (lf 1155211) (lf 1155211)) (node (lf 125906229502117) (lf 7084360455804573614104) (lf 125906229502117) (lf 125906229502117)) (node (lf 8412634141899923931268) (lf 8043735281518988918842) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1859747) (lf 828747003226963980) (lf 1859747) (lf 1859747))) (node (node (lf 1812127763) (lf 900814492802809900) (lf 1812127763) (lf 1812127763)) (node (lf 846773498580123788) (lf 8264952087519248678956) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 44535388921869) (lf 9150548940839411433544) (lf 44535388921869) (lf 44535388921869)) (node (lf 17248936113) (lf 8191048005539336503318) (lf 17248936113) (lf 17248936113))) (node (node (lf 101715094462613) (lf 1116992772206690358) (lf 101715094462613) (lf 101715094462613)) (node (lf 101716973625493) (lf 9150620983040286703660) (lf 101716973625493) (lf 101716973625493)) (node (lf 6107619411) (lf 1103469878763061256) (lf 6107619411) (lf 6107619411)) (node (lf 210014640652382) (lf 96768029491236) (lf 210014640652382) (lf 210014640652382)))) (node (node (node (lf 7158066364012550996100) (lf 3506497) (lf 122059079008326) (lf 7158066364012550996100)) (node (lf 123705863954585) (lf 1008922873824018516) (lf 123705863954585) (lf 123705863954585)) (node (lf 141300197695665) (lf 7896125297933001785398) (lf 141300197695665) (lf 141300197695665)) (node (lf 6376054815) (lf 675614717875765256) (lf 6376054815) (lf 6376054815))) (node (node (lf 139275) (lf 3506553) (lf 139275) (lf 139275)) (node (lf 8486322024707295297670) (lf 8486322012608304431128) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 118211393167559) (lf 9150620990736868098106) (lf 118211393167559) (lf 118211393167559)) (node (lf 61029942616163) (lf 93467883945996) (lf 61029942616163) (lf 61029942616163))) (node (node (lf 10182836929063844724740) (lf 1035922481624170540) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 11745452199) (lf 7822257251347178405932) (lf 11745452199) (lf 11745452199)) (node (lf 990906280989720716) (lf 8412679180088710447180) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 2007251) (lf 7674728322658879438870) (lf 2007251) (lf 2007251))) (node (node (lf 10404368998033136959498) (lf 1008908580172857402) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 1107986675685277862) (lf 7379562419573154644020) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 186922681647172) (lf 1103489670241091596) (lf 186922681647172) (lf 186922681647172)) (node (lf 3178761) (lf 111061815083046) (lf 3178761) (lf 3178761)))) (node (node (node (lf 11074183301) (lf 3457357) (lf 11074183301) (lf 11074183301)) (node (lf 2886000675) (lf 1008926172358901850) (lf 2886000675) (lf 2886000675)) (node (lf 13624729795) (lf 8412697182392592056374) (lf 13624729795) (lf 13624729795)) (node (lf 53332689952801) (lf 8781397851398063046664) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 1695883) (lf 810731499300257799) (lf 1695883) (lf 1695883)) (node (lf 101166882259080) (lf 8486367048604578218008) (lf 101166882259080) (lf 101166882259080)) (node (lf 57729259986953) (lf 8043735284817523802176) (lf 57729259986953) (lf 57729259986953)) (node (lf 1108016365720846502) (lf 891789699013197836) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 7822230218758660702340) (lf 963869282075574283) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12953460909) (lf 7527172396562072010796) (lf 12953460909) (lf 12953460909)) (node (lf 13893198023) (lf 8265123246295321624660) (lf 13893198023) (lf 13893198023)) (node (lf 8121147479) (lf 107762474844186) (lf 8121147479) (lf 8121147479))) (node (node (lf 14832378011) (lf 963875882433953856) (lf 14832378011) (lf 14832378011)) (node (lf 106115288703129) (lf 9150485879449511854132) (lf 106115288703129) (lf 106115288703129)) (node (lf 12618104422856248573974) (lf 1103503965503078436) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 3326223) (lf 114360618450986) (lf 3326223) (lf 3326223)))) (node (node (node (lf 9739988966106397196292) (lf 3391835) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 55528894341157) (lf 1117018060974129252) (lf 55528894341157) (lf 55528894341157)) (node (lf 125907571876035) (lf 9150449853951027707962) (lf 125907571876035) (lf 125907571876035)) (node (lf 1153045214564843680) (lf 8781541966586139164680) (lf 1153045214564843680) (lf 1153045214564843680))) (node (node (lf 5436088337) (lf 1026904286984699928) (lf 5436088337) (lf 5436088337)) (node (lf 26941055131661) (lf 8265123213309972791320) (lf 26941055131661) (lf 26941055131661)) (node (lf 114362699792520) (lf 8486529200181396406336) (lf 114362699792520) (lf 114362699792520)) (node (lf 15973564586) (lf 87970862596116) (lf 15973564586) (lf 15973564586))) (node (node (lf 118209782210711) (lf 864791188308672523) (lf 118209782210711) (lf 118209782210711)) (node (lf 12550856883) (lf 8043735273822407524396) (lf 12550856883) (lf 12550856883)) (node (lf 15101206735) (lf 8486529212276024311894) (lf 15101206735) (lf 15101206735)) (node (lf 206716307161192) (lf 12349341728) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 990895282853200012) (lf 954873081225707592) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 103366643826842) (lf 8486484157588052852788) (lf 103366643826842) (lf 103366643826842)) (node (lf 1558297154224275482) (lf 134704134553680) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3211553) (lf 909834889216999492) (lf 3211553) (lf 3211553))))) (node (node (node (node (lf 1335429) (lf 3522869) (lf 891820485338775620) (lf 1335429)) (node (lf 53330676293663) (lf 1008918473160097803) (lf 53330676293663) (lf 53330676293663)) (node (lf 483383) (lf 8265006136212335362102) (lf 483383) (lf 483383)) (node (lf 14832804045) (lf 134705073422430) (lf 14832804045) (lf 14832804045))) (node (node (lf 1155085) (lf 3309935) (lf 1155085) (lf 1155085)) (node (lf 1368103) (lf 7896017195049270280216) (lf 1368103) (lf 1368103)) (node (lf 1630279) (lf 9150539925943575281722) (lf 1630279) (lf 1630279)) (node (lf 6778806309) (lf 8191048000041778364428) (lf 6778806309) (lf 6778806309))) (node (node (lf 12013707411) (lf 918828891312324652) (lf 12013707411) (lf 12013707411)) (node (lf 3288719403) (lf 6863008545114027376684) (lf 3288719403) (lf 3288719403)) (node (lf 44535388872717) (lf 9150566955237920948296) (lf 44535388872717) (lf 44535388872717)) (node (lf 17181819056) (lf 720658410730946582) (lf 17181819056) (lf 17181819056))) (node (node (lf 88520954912905) (lf 864793387331960843) (lf 88520954912905) (lf 88520954912905)) (node (lf 9002857885867424645268) (lf 7822239241346715402292) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14430150867) (lf 1103478674856214536) (lf 14430150867) (lf 14430150867)) (node (lf 2105569) (lf 111061680865316) (lf 2105569) (lf 2105569)))) (node (node (node (lf 2483101701) (lf 3211591) (lf 8781650087062056714310) (lf 2483101701)) (node (lf 15100813465) (lf 1035944471588290644) (lf 15100813465) (lf 15100813465)) (node (lf 1153027620096901280) (lf 8486421108292781178934) (lf 1153027620096901280) (lf 1153027620096901280)) (node (lf 123710025195679) (lf 828750301493461000) (lf 123710025195679) (lf 123710025195679))) (node (node (lf 385035) (lf 3416479) (lf 385035) (lf 385035)) (node (lf 12416589991) (lf 7527109335172172431384) (lf 12416589991) (lf 12416589991)) (node (lf 127008023109831) (lf 8265042170506912530496) (lf 127008023109831) (lf 127008023109831)) (node (lf 57731273252903) (lf 7305703363693911605260) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 12147925139) (lf 819754097288069172) (lf 12147925139) (lf 12147925139)) (node (lf 35737416622125) (lf 8412553061706957799468) (lf 35737416622125) (lf 35737416622125)) (node (lf 6376005711) (lf 8486484170782192386124) (lf 6376005711) (lf 6376005711)) (node (lf 2023603) (lf 111060741341206) (lf 2023603) (lf 2023603))) (node (node (lf 14698143899) (lf 1035930175722176519) (lf 14698143899) (lf 14698143899)) (node (lf 1107986125593821334) (lf 8043645206227906461748) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 121510330671253) (lf 16442818572) (lf 121510330671253) (lf 121510330671253)) (node (lf 3293449) (lf 130853024677926) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1105927) (lf 3293521) (lf 1105927) (lf 1105927)) (node (lf 11476967587) (lf 1117012563415990362) (lf 11476967587) (lf 11476967587)) (node (lf 15235375299) (lf 9150593966940080570422) (lf 15235375299) (lf 15235375299)) (node (lf 1585320401457250336) (lf 891813890416492552) (lf 1585320401457250336) (lf 1585320401457250336))) (node (node (lf 1433759) (lf 819738704125280280) (lf 1433759) (lf 1433759)) (node (lf 10994520702000933650442) (lf 8486403077401597247512) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 57729796874249) (lf 9150539929242110165056) (lf 57729796874249) (lf 57729796874249)) (node (lf 66527500755045) (lf 8781559983183671934988) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 84022336846697872777953286) (lf 1026919677798285323) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12953460881) (lf 8265042159511796252716) (lf 12953460881) (lf 12953460881)) (node (lf 16040714439) (lf 8486511196778003169364) (lf 16040714439) (lf 16040714439)) (node (lf 974903) (lf 122056126218266) (lf 974903) (lf 974903))) (node (node (lf 12684845197) (lf 1008911878707740736) (lf 12684845197) (lf 12684845197)) (node (lf 12953526425) (lf 8412634130898297126964) (lf 12953526425) (lf 12953526425)) (node (lf 135804653068487) (lf 1103492970520854566) (lf 135804653068487) (lf 135804653068487)) (node (lf 3227927) (lf 936849889374634032) (lf 3227927) (lf 3227927)))) (node (node (node (lf 9740205143287027277830) (lf 3539291) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 12148056227) (lf 1117019159478976523) (lf 12148056227) (lf 12148056227)) (node (lf 117111747322053) (lf 8043681238323460374586) (lf 117111747322053) (lf 117111747322053)) (node (lf 6778806307) (lf 122054918258696) (lf 6778806307) (lf 6778806307))) (node (node (lf 11879456909) (lf 1116976279532273688) (lf 11879456909) (lf 11879456909)) (node (lf 3288702989) (lf 8412724187497681911832) (lf 3288702989) (lf 3288702989)) (node (lf 12175202411205714526218) (lf 8412634141893413404744) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 630829) (lf 828755799856988180) (lf 630829) (lf 630829))) (node (node (lf 7896026205551489900678) (lf 918834388602028086) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 12550824083) (lf 8043744281021662281772) (lf 12550824083) (lf 12550824083)) (node (lf 15101206733) (lf 8486511200076538052698) (lf 15101206733) (lf 15101206733)) (node (lf 140754200477940) (lf 108862389141536) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 2214846491) (lf 1026930672914726919) (lf 2214846491) (lf 2214846491)) (node (lf 12953559227) (lf 8486529193584326639668) (lf 12953559227) (lf 12953559227)) (node (lf 122610379350219) (lf 1103490773510832196) (lf 122610379350219) (lf 122610379350219)) (node (lf 3162407) (lf 13289062470) (lf 3162407) (lf 3162407)))))) (node (node (node (node (node (lf 155653) (lf 3162411) (lf 111063023288394) (lf 155653)) (node (lf 253975) (lf 1035937872303685643) (lf 253975) (lf 253975)) (node (lf 12953559213) (lf 7822257256844736544822) (lf 12953559213) (lf 12953559213)) (node (lf 999920078253867210) (lf 1103496271203270726) (lf 999920078253867210) (lf 999920078253867210))) (node (node (lf 13490135177) (lf 3440993) (lf 13490135177) (lf 13490135177)) (node (lf 12148121765) (lf 7527046284777389129752) (lf 12148121765) (lf 12148121765)) (node (lf 125907571875973) (lf 7822338323837052616762) (lf 125907571875973) (lf 125907571875973)) (node (lf 1876195) (lf 81373255860236) (lf 1876195) (lf 1876195))) (node (node (lf 11879587985) (lf 819749699509993516) (lf 11879587985) (lf 11879587985)) (node (lf 103915460059301) (lf 6715425585324827770924) (lf 103915460059301) (lf 103915460059301)) (node (lf 14698520779) (lf 8412670170690432434248) (lf 14698520779) (lf 14698520779)) (node (lf 1958119) (lf 107762072190996) (lf 1958119) (lf 1958119))) (node (node (lf 18143619768329) (lf 981884783385329718) (lf 18143619768329) (lf 18143619768329)) (node (lf 169328347856916) (lf 8486484153190006341676) (lf 169328347856916) (lf 169328347856916)) (node (lf 14027399313) (lf 8486529217773582450784) (lf 14027399313) (lf 14027399313)) (node (lf 2105565) (lf 10738270240) (lf 2105565) (lf 2105565)))) (node (node (node (lf 1597575) (lf 3440955) (lf 13154189380) (lf 1597575)) (node (lf 10625756950164884619280) (lf 1035940073541779532) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 11732417493144888000542) (lf 7896107283534492270646) (lf 11732417493144888000542) (lf 11732417493144888000542)) (node (lf 6510338139) (lf 81372987424776) (lf 6510338139) (lf 6510338139))) (node (node (lf 13758505101) (lf 3506547) (lf 13758505101) (lf 13758505101)) (node (lf 10847144912193109417990) (lf 9150395792063801491480) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 56630687948871) (lf 8412697184591615311930) (lf 56630687948871) (lf 56630687948871)) (node (lf 13134550210374361710628) (lf 90169349013516) (lf 13134550210374361710628) (lf 13134550210374361710628))) (node (node (lf 12013756563) (lf 1008900883591462956) (lf 12013756563) (lf 12013756563)) (node (lf 385067) (lf 8264961094718503436332) (lf 385067) (lf 385067)) (node (lf 112713566560397) (lf 9150611991234194735176) (lf 112713566560397) (lf 112713566560397)) (node (lf 974899) (lf 747680008495218710) (lf 974899) (lf 974899))) (node (node (lf 720660063086346376) (lf 918836583665713163) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 11437512780695877238806) (lf 7527109350565335220276) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 14430134467) (lf 1103496267042521096) (lf 14430134467) (lf 14430134467)) (node (lf 3227907) (lf 891813892429758502) (lf 3227907) (lf 3227907)))) (node (node (node (lf 9463472261) (lf 3457353) (lf 130855440597066) (lf 9463472261)) (node (lf 123708011454617) (lf 1008923973335646294) (lf 123708011454617) (lf 123708011454617)) (node (lf 5033730115) (lf 9150539923744552026166) (lf 5033730115) (lf 5033730115)) (node (lf 1008928926708973774) (lf 720650714149552136) (lf 1008928926708973774) (lf 1008928926708973774))) (node (node (lf 1187979) (lf 3506559) (lf 1187979) (lf 1187979)) (node (lf 12416491657) (lf 8412553050711841521688) (lf 12416491657) (lf 12416491657)) (node (lf 8486466157489704943750) (lf 7896125303430559924288) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 108203214755541699262988326) (lf 936849886958714892) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 14295441557) (lf 864790093830291508) (lf 14295441557) (lf 14295441557)) (node (lf 1369129474381430800) (lf 7822284272944942678060) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 6375989319) (lf 8486529206778466173004) (lf 6375989319) (lf 6375989319)) (node (lf 2040053) (lf 7453250302382673575962) (lf 2040053) (lf 2040053))) (node (node (lf 120407194820755) (lf 900825487919087680) (lf 120407194820755) (lf 120407194820755)) (node (lf 12953526455) (lf 7527172400960118521908) (lf 12953526455) (lf 12953526455)) (node (lf 1098999269653250196) (lf 1103503964563554326) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 3260685) (lf 909828291207708714) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1122439) (lf 3490133) (lf 1122439) (lf 1122439)) (node (lf 12013887651) (lf 1035951066443415563) (lf 12013887651) (lf 12013887651)) (node (lf 46734412161093) (lf 7527136375461634375738) (lf 46734412161093) (lf 46734412161093)) (node (lf 141302345490593) (lf 7305793433487435923464) (lf 141302345490593) (lf 141302345490593))) (node (node (lf 2214731789) (lf 900803497418096664) (lf 2214731789) (lf 2214731789)) (node (lf 12550774955) (lf 9150503878454858579992) (lf 12550774955) (lf 12550774955)) (node (lf 110514274869385) (lf 8265123235300205346880) (lf 110514274869385) (lf 110514274869385)) (node (lf 1621361843598295112) (lf 1071933684510949388) (lf 1621361843598295112) (lf 1621361843598295112))) (node (node (lf 118207768879251) (lf 1116991672695062580) (lf 118207768879251) (lf 118207768879251)) (node (lf 3557187603) (lf 7896125292435443646508) (lf 3557187603) (lf 3557187603)) (node (lf 53331750363153) (lf 8265123247394833252438) (lf 53331750363153) (lf 53331750363153)) (node (lf 16712130775) (lf 91270202834976) (lf 16712130775) (lf 16712130775))) (node (node (lf 12684894349) (lf 1035933476472012864) (lf 12684894349) (lf 12684894349)) (node (lf 1531963) (lf 8043744285419708792884) (lf 1531963) (lf 1531963)) (node (lf 1108007568553951382) (lf 1103512761730449446) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3490073) (lf 891809490222497840) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 548875) (lf 3211569) (lf 1507432) (lf 548875)) (node (lf 10805829783) (lf 954875280248963148) (lf 10805829783) (lf 10805829783)) (node (lf 1548461) (lf 8486340043499488362550) (lf 1548461) (lf 1548461)) (node (lf 15101305051) (lf 1103512763877933126) (lf 15101305051) (lf 15101305051))) (node (node (lf 221195) (lf 3228003) (lf 221195) (lf 221195)) (node (lf 15369412773) (lf 9150359763266782461976) (lf 15369412773) (lf 15369412773)) (node (lf 125908377182341) (lf 8412634134196832010298) (lf 125908377182341) (lf 125908377182341)) (node (lf 15504007363) (lf 8781325796003048243212) (lf 15504007363) (lf 15504007363))) (node (node (lf 1543675923) (lf 864785690750451723) (lf 1543675923) (lf 1543675923)) (node (lf 103915728511117) (lf 7527082324569524437036) (lf 103915728511117) (lf 103915728511117)) (node (lf 8043708269824413548682) (lf 8265105225299742343240) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16040911055) (lf 122055723565076) (lf 16040911055) (lf 16040911055))) (node (node (lf 1261025489527668744) (lf 1026920779927552054) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 99517816152213) (lf 9150593961442522431532) (lf 99517816152213) (lf 99517816152213)) (node (lf 5839167571) (lf 1103458883646619656) (lf 5839167571) (lf 5839167571)) (node (lf 1810621) (lf 7453250307880231714852) (lf 1810621) (lf 1810621)))) (node (node (node (lf 1335443) (lf 3350935) (lf 909835983359918150) (lf 1335443)) (node (lf 12953329823) (lf 1117004865827602443) (lf 12953329823) (lf 12953329823)) (node (lf 106115557171377) (lf 8486403093894271664182) (lf 106115557171377) (lf 106115557171377)) (node (lf 6376087639) (lf 7231799291609604079624) (lf 6376087639) (lf 6376087639))) (node (node (lf 112711552835717) (lf 3424633) (lf 112711552835717) (lf 112711552835717)) (node (lf 12282355879) (lf 7527091320773662916632) (lf 12282355879) (lf 12282355879)) (node (lf 98531217821735768159698950) (lf 9150593969139103825978) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1099004218327990436) (lf 747674510937079820) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 46732801122323) (lf 1026915282369413164) (lf 46732801122323) (lf 46732801122323)) (node (lf 11879702699) (lf 7084387488397454164012) (lf 11879702699) (lf 11879702699)) (node (lf 990906280989769924) (lf 8486457149184428113996) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 1666396739890462770) (lf 12349259798) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 828750302635262088) (lf 963872583899070522) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 100617327796375) (lf 8412553066105004310580) (lf 100617327796375) (lf 100617327796375)) (node (lf 8043744303020015894674) (lf 1103512759717183496) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 3326211) (lf 8191237165519779430438) (lf 3326211) (lf 3326211)))) (node (node (node (lf 10000375941) (lf 3293515) (lf 15972810856) (lf 10000375941)) (node (lf 2617548835) (lf 1035945568885194763) (lf 2617548835) (lf 2617548835)) (node (lf 13624713411) (lf 8486466144289054965814) (lf 13624713411) (lf 13624713411)) (node (lf 1008928926440472734) (lf 91268592222216) (lf 1008928926440472734) (lf 1008928926440472734))) (node (node (lf 1695889) (lf 126452897726475) (lf 1695889) (lf 1695889)) (node (lf 96768164659336) (lf 8043645190834743672856) (lf 96768164659336) (lf 96768164659336)) (node (lf 40136939708425) (lf 8486421113790339317824) (lf 40136939708425) (lf 40136939708425)) (node (lf 131407143297191) (lf 107761535320076) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 14295408773) (lf 954862086109429812) (lf 14295408773) (lf 14295408773)) (node (lf 12953460909) (lf 8412580083304722071596) (lf 12953460909) (lf 12953460909)) (node (lf 14027448519) (lf 8265105231896812109908) (lf 14027448519) (lf 14027448519)) (node (lf 2023543) (lf 909828290133966874) (lf 2023543) (lf 2023543))) (node (node (lf 10805797013) (lf 954868683179196480) (lf 10805797013) (lf 10805797013)) (node (lf 16711622839) (lf 8265042163909842763828) (lf 16711622839) (lf 16711622839)) (node (lf 12618104422856248672326) (lf 1103490771363348516) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3244303) (lf 107763548586026) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1122313) (lf 3424599) (lf 1122313) (lf 1122313)) (node (lf 29140078338083) (lf 1035953267681312868) (lf 29140078338083) (lf 29140078338083)) (node (lf 55531042021381) (lf 8265006138411358617658) (lf 55531042021381) (lf 55531042021381)) (node (lf 1013431976714698912) (lf 7674737322161552801800) (lf 1013431976714698912) (lf 1013431976714698912))) (node (node (lf 3288473609) (lf 981868290710913048) (lf 3288473609) (lf 3288473609)) (node (lf 6862972516324592599178) (lf 8265105198911463276568) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 936859236700815496) (lf 8412724209487914467392) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 15235375275) (lf 675621314945531924) (lf 15235375275) (lf 15235375275))) (node (node (lf 100615985488019) (lf 837769590141796363) (lf 100615985488019) (lf 100615985488019)) (node (lf 12550840499) (lf 8486421102795223040044) (lf 12550840499) (lf 12550840499)) (node (lf 14027448525) (lf 8412724221582542372950) (lf 14027448525) (lf 14027448525)) (node (lf 16577650871) (lf 93469226123296) (lf 16577650871) (lf 16577650871))) (node (node (lf 846764701211852940) (lf 1116998270033264704) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 103916399583387) (lf 9150548929844295155764) (lf 103916399583387) (lf 103916399583387)) (node (lf 1794139) (lf 134701986414640) (lf 1794139) (lf 1794139)) (node (lf 3277083) (lf 11812012080) (lf 3277083) (lf 3277083))))) (node (node (node (node (lf 1106053) (lf 3391797) (lf 7674737355146901635140) (lf 1106053)) (node (lf 14966579351) (lf 981896874993221643) (lf 14966579351) (lf 14966579351)) (node (lf 532535) (lf 7822284278442500816950) (lf 532535) (lf 532535)) (node (lf 15101305045) (lf 16443490398) (lf 15101305045) (lf 15101305045))) (node (node (lf 1269899) (lf 3309929) (lf 1269899) (lf 1269899)) (node (lf 125905692565637) (lf 7379508360984463310872) (lf 125905692565637) (lf 125905692565637)) (node (lf 8412670170696942895236) (lf 8265096210403906191418) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1876069) (lf 7305604284502109274124) (lf 1876069) (lf 1876069))) (node (node (lf 5570224147) (lf 918828887084204039) (lf 5570224147) (lf 5570224147)) (node (lf 846771849111306380) (lf 8412526040109193527340) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 5167996997) (lf 8265123239698251857992) (lf 5167996997) (lf 5167996997)) (node (lf 16040730801) (lf 6493974572352735019030) (lf 16040730801) (lf 16040730801))) (node (node (lf 88520954929289) (lf 1116992771199516683) (lf 88520954929289) (lf 88520954929289)) (node (lf 9002857885867424759972) (lf 6863008549512073887796) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 5839151171) (lf 1103472077786349576) (lf 5839151171) (lf 5839151171)) (node (lf 2105593) (lf 792723701350400036) (lf 2105593) (lf 2105593)))) (node (node (node (lf 1089541) (lf 3522881) (lf 13288407110) (lf 1089541)) (node (lf 123708011454623) (lf 1026937269984591879) (lf 123708011454623) (lf 123708011454623)) (node (lf 141300197695649) (lf 8043699250522946633782) (lf 141300197695649) (lf 141300197695649)) (node (lf 105784551419033653416149022) (lf 828747002958528520) (lf 105784551419033653416149022) (lf 105784551419033653416149022))) (node (node (lf 253969) (lf 3539321) (lf 253969) (lf 253969)) (node (lf 11879637157) (lf 9150404799263056248856) (lf 11879637157) (lf 11879637157)) (node (lf 127007486189767) (lf 7527172407557188288576) (lf 127007486189767) (lf 127007486189767)) (node (lf 57731273482311) (lf 8191120057635816423436) (lf 57731273482311) (lf 57731273482311))) (node (node (lf 10268876947) (lf 1116987274648551468) (lf 10268876947) (lf 10268876947)) (node (lf 16040452267) (lf 7896044227642150830124) (lf 16040452267) (lf 16040452267)) (node (lf 1695823) (lf 8486466156383682871372) (lf 1695823) (lf 1695823)) (node (lf 2007219) (lf 108861718052886) (lf 2007219) (lf 2007219))) (node (node (lf 85232590957989897410068490) (lf 1008908580441292858) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1107986675685277846) (lf 7527136372163099492404) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 186922681647124) (lf 1103490769752735756) (lf 186922681647124) (lf 186922681647124)) (node (lf 3211529) (lf 114360350015526) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13221666949) (lf 3178833) (lf 13221666949) (lf 13221666949)) (node (lf 3422871587) (lf 1008926169741606923) (lf 3422871587) (lf 3422871587)) (node (lf 14161600707) (lf 9150566945342316298294) (lf 14161600707) (lf 14161600707)) (node (lf 193520556818512) (lf 93467615510536) (lf 193520556818512) (lf 193520556818512))) (node (node (lf 1302663) (lf 810731504870522904) (lf 1302663) (lf 1302663)) (node (lf 1400875) (lf 9150449835259330035736) (lf 1400875) (lf 1400875)) (node (lf 57729796874309) (lf 8265096213702441074752) (lf 57729796874309) (lf 57729796874309)) (node (lf 1071983720075411622) (lf 8781541968785162420236) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 1237015) (lf 981883680853491723) (lf 1237015) (lf 1237015)) (node (lf 11879686289) (lf 7822320301741961707564) (lf 11879686289) (lf 11879686289)) (node (lf 14966972619) (lf 8412697198885266473044) (lf 14966972619) (lf 14966972619)) (node (lf 8121147447) (lf 108861986488346) (lf 8121147447) (lf 8121147447))) (node (node (lf 10403094669) (lf 963875879145439243) (lf 10403094669) (lf 10403094669)) (node (lf 12416622745) (lf 7822338320538517733428) (lf 12416622745) (lf 12416622745)) (node (lf 103367511432038389123694614) (lf 134701181108260) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 3227925) (lf 122057199960106) (lf 3227925) (lf 3227925)))) (node (node (node (lf 79791760533807327459983364) (lf 3440987) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 55528894275589) (lf 1117018059967332363) (lf 55528894275589) (lf 55528894275589)) (node (lf 117111747289283) (lf 7527172404258653405242) (lf 117111747289283) (lf 117111747289283)) (node (lf 1153045214430625952) (lf 111059801817096) (lf 1153045214430625952) (lf 1153045214430625952))) (node (node (lf 5436219409) (lf 1026904284635267083) (lf 5436219409) (lf 5436219409)) (node (lf 24741897609229) (lf 8412697165899917639704) (lf 24741897609229) (lf 24741897609229)) (node (lf 114362699776136) (lf 9150611986836148224064) (lf 114362699776136) (lf 114362699776136)) (node (lf 15168258218) (lf 720657311219318804) (lf 15168258218) (lf 15168258218))) (node (node (lf 6715326495144419672198) (lf 864791193341919286) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12282388643) (lf 8265096202707324796972) (lf 12282388643) (lf 12282388643)) (node (lf 123709085556937) (lf 9150611998930776129622) (lf 123709085556937) (lf 123709085556937)) (node (lf 206716307161192) (lf 999900283084193824) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 990895282450497676) (lf 963880280480464968) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 103366643761306) (lf 9150566944242804670516) (lf 103366643761306) (lf 103366643761306)) (node (lf 1558297154224209946) (lf 2007224) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3244321) (lf 936856486981271620) (lf 3244321) (lf 3244321))))) (node (node (node (node (lf 1597573) (lf 3359031) (lf 8781541999571487998020) (lf 1597573)) (node (lf 53328528744465) (lf 1026932871938015239) (lf 53328528744465) (lf 53328528744465)) (node (lf 483375) (lf 8412580088802280210486) (lf 483375) (lf 483375)) (node (lf 1810645) (lf 134706147213416) (lf 1810645) (lf 1810645))) (node (node (lf 9887652990688889487364) (lf 3482023) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 30239724199971) (lf 8043591147639215128600) (lf 30239724199971) (lf 30239724199971)) (node (lf 47833655337027) (lf 8265105217603160948794) (lf 47833655337027) (lf 47833655337027)) (node (lf 7047258181) (lf 693631315408535564) (lf 7047258181) (lf 7047258181))) (node (node (lf 14161191059) (lf 954857688062918700) (lf 14161191059) (lf 14161191059)) (node (lf 3288719399) (lf 7084369473998944649260) (lf 3288719399) (lf 3288719399)) (node (lf 12248998395249496195084) (lf 8412724213885960978504) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 15973613744) (lf 90170020102166) (lf 15973613744) (lf 15973613744))) (node (node (lf 101715631349909) (lf 864793392365174842) (lf 101715631349909) (lf 101715631349909)) (node (lf 1499191) (lf 7896026217641687826484) (lf 1499191) (lf 1499191)) (node (lf 14698586323) (lf 134702523547656) (lf 14698586323) (lf 14698586323)) (node (lf 2105537) (lf 114360215797796) (lf 2105537) (lf 2105537)))) (node (node (node (lf 4630585349) (lf 3227975) (lf 1071965570348154950) (lf 4630585349)) (node (lf 12953329809) (lf 1035944469373550603) (lf 12953329809) (lf 12953329809)) (node (lf 1153027620096835744) (lf 9150503894947532996662) (lf 1153027620096835744) (lf 1153027620096835744)) (node (lf 123710025162959) (lf 7231844327605877866504) (lf 123710025162959) (lf 123710025162959))) (node (node (lf 647179) (lf 3359103) (lf 647179) (lf 647179)) (node (lf 11879637129) (lf 7822257240352062128152) (lf 11879637129) (lf 11879637129)) (node (lf 7896134315035445444742) (lf 8412616123096857378880) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 61029808365639) (lf 96766418878476) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 14295408787) (lf 819754091852234763) (lf 14295408787) (lf 14295408787)) (node (lf 35737416605713) (lf 8486340038001930223660) (lf 35737416605713) (lf 35737416605713)) (node (lf 7449747535) (lf 9150566957436944203852) (lf 7449747535) (lf 7449747535)) (node (lf 1859795) (lf 114359276273686) (lf 1859795) (lf 1859795))) (node (node (lf 12550627475) (lf 1035930175722176523) (lf 12550627475) (lf 12550627475)) (node (lf 106115288719541) (lf 8265006135112823734324) (lf 106115288719541) (lf 106115288719541)) (node (lf 1098999269653364932) (lf 134699570495500) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 3326217) (lf 999890383721447462) (lf 3326217) (lf 3326217)))) (node (node (node (lf 73735) (lf 3342673) (lf 73735) (lf 73735)) (node (lf 12013838499) (lf 1117012562409111563) (lf 12013838499) (lf 12013838499)) (node (lf 8338874188302428700867) (lf 8486529194683838267446) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 193520556703776) (lf 936849886690279432) (lf 193520556703776) (lf 193520556703776))) (node (node (lf 1695903) (lf 837753102634795032) (lf 1695903) (lf 1695903)) (node (lf 102816082665643) (lf 9150485864056349065240) (lf 102816082665643) (lf 102816082665643)) (node (lf 12101532530700077023300) (lf 8043744292016778559552) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 57731273498697) (lf 114358605185036) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 84023517438318590189256710) (lf 1026919680415924276) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1466419) (lf 8412616112101741101100) (lf 1466419) (lf 1466419)) (node (lf 16040845519) (lf 9150593983432754987092) (lf 16040845519) (lf 16040845519)) (node (lf 7986798679) (lf 10335617050) (lf 7986798679) (lf 7986798679))) (node (node (lf 14832328845) (lf 1008911876090232843) (lf 14832328845) (lf 14832328845)) (node (lf 16711688377) (lf 9150503893848021368884) (lf 16711688377) (lf 16711688377)) (node (lf 122609976533143) (lf 1103496269055787046) (lf 122609976533143) (lf 122609976533143)) (node (lf 3277079) (lf 12349472816) (lf 3277079) (lf 3277079)))) (node (node (node (lf 10268778629) (lf 3318163) (lf 10268778629) (lf 10268778629)) (node (lf 15369281699) (lf 6641602569237720039448) (lf 15369281699) (lf 15369281699)) (node (lf 125907840344261) (lf 8265042167208377647162) (lf 125907840344261) (lf 125907840344261)) (node (lf 6913024067) (lf 9127657480) (lf 6913024067) (lf 6913024067))) (node (node (lf 14026940557) (lf 1116976278524854283) (lf 14026940557) (lf 14026940557)) (node (lf 3020201997) (lf 9150593950447406153752) (lf 3020201997) (lf 3020201997)) (node (lf 12175256455500754599946) (lf 8486421118188385828936) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1957999) (lf 7453250299084138692628) (lf 1957999) (lf 1957999))) (node (node (lf 7896026205551422750854) (lf 918834384642424843) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 6863008549520194945170) (lf 8265105209906579554348) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 123709085556881) (lf 9150593986731289870426) (lf 123709085556881) (lf 123709085556881)) (node (lf 1153058410315284664) (lf 8191246169420499304480) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 2214846487) (lf 1026930675263766600) (lf 2214846487) (lf 2214846487)) (node (lf 12685107381) (lf 9150611980239078457396) (lf 12685107381) (lf 12685107381)) (node (lf 122610245066955) (lf 1103496271069052996) (lf 122610245066955) (lf 122610245066955)) (node (lf 3211559) (lf 999907981276201030) (lf 3211559) (lf 3211559)))))) (node (node (node (node (node (lf 286725) (lf 3195179) (lf 13960151120) (lf 286725)) (node (lf 6375596055) (lf 1035937874786959432) (lf 6375596055) (lf 6375596055)) (node (lf 1581245) (lf 7896044233139708969014) (lf 1581245) (lf 1581245)) (node (lf 999920078253867162) (lf 16443293766) (lf 999920078253867162) (lf 999920078253867162))) (node (node (lf 7379382255801213173892) (lf 3490145) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 11611185285) (lf 7822194189957278826520) (lf 11611185285) (lf 11611185285)) (node (lf 125908377247941) (lf 7896125300132025040954) (lf 125908377247941) (lf 125908377247941)) (node (lf 15369789635) (lf 6272568601973985820684) (lf 15369789635) (lf 15369789635))) (node (node (lf 14027071633) (lf 837764092583575563) (lf 14027071633) (lf 14027071633)) (node (lf 95119232770189) (lf 6862999537914772619308) (lf 95119232770189) (lf 95119232770189)) (node (lf 13893198019) (lf 8486457146985404858440) (lf 13893198019) (lf 13893198019)) (node (lf 1958095) (lf 108861583835156) (lf 1958095) (lf 1958095))) (node (node (lf 18143619751945) (lf 1008906381149601846) (lf 18143619751945) (lf 18143619751945)) (node (lf 1387137825643986964) (lf 9150566939844758159404) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 15101206673) (lf 9150612004428334268512) (lf 15101206673) (lf 15101206673)) (node (lf 2105533) (lf 130852622024736) (lf 2105533) (lf 2105533)))) (node (node (node (lf 1204363) (lf 3522875) (lf 130855037943876) (lf 1204363)) (node (lf 10625756967207516225560) (lf 1035940071326973963) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 1581121) (lf 8043681236124437119030) (lf 1581121) (lf 1581121)) (node (lf 6510338135) (lf 666607518621007880) (lf 6510338135) (lf 6510338135))) (node (node (lf 112711552868493) (lf 3252619) (lf 112711552868493) (lf 112711552868493)) (node (lf 88859811120685952352403462) (lf 6863008534118911098904) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 98530627489893313900199942) (lf 9150566947541339553850) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 125909316706469) (lf 738667311682322444) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 14161240211) (lf 1008900880973791243) (lf 14161240211) (lf 14161240211)) (node (lf 385063) (lf 8412535047308448284716) (lf 385063) (lf 385063)) (node (lf 121510062301381) (lf 8043735291414593568844) (lf 121510062301381) (lf 121510062301381)) (node (lf 811091) (lf 93468555034646) (lf 811091) (lf 811091))) (node (node (lf 828750302635278484) (lf 918836587893719098) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 101717107957911) (lf 7822257255745224917044) (lf 101717107957911) (lf 101717107957911)) (node (lf 14430134419) (lf 16442785800) (lf 14430134419) (lf 14430134419)) (node (lf 3260675) (lf 12349390886) (lf 3260675) (lf 3260675)))) (node (node (node (lf 10000343173) (lf 3490121) (lf 13959495760) (lf 10000343173)) (node (lf 123708011454609) (lf 1008923970718318603) (lf 123708011454609) (lf 123708011454609)) (node (lf 5033746499) (lf 8043744286519220420662) (lf 5033746499) (lf 5033746499)) (node (lf 8265145767599913156766) (lf 90169080578056) (lf 8265145767599913156766) (lf 8265145767599913156766))) (node (node (lf 1187975) (lf 83571943604235) (lf 1187975) (lf 1187975)) (node (lf 12416589961) (lf 8486340027006813945880) (lf 12416589961) (lf 12416589961)) (node (lf 1646665) (lf 8043699256020504772672) (lf 1646665) (lf 1646665)) (node (lf 131407143526599) (lf 12349177868) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 117108257235077) (lf 900818890580885556) (lf 117108257235077) (lf 117108257235077)) (node (lf 11879702701) (lf 7896071249239915102252) (lf 11879702701) (lf 11879702701)) (node (lf 7449731143) (lf 9150611993433217990732) (lf 7449731143) (lf 7449731143)) (node (lf 2007269) (lf 93468823470106) (lf 2007269) (lf 2007269))) (node (node (lf 120409073901723) (lf 918839882200645639) (lf 120409073901723) (lf 120409073901723)) (node (lf 106115288719513) (lf 7822320306140008218676) (lf 106115288719513) (lf 106115288719513)) (node (lf 1761367) (lf 16442982432) (lf 1761367) (lf 1761367)) (node (lf 3293453) (lf 936849888971980842) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1237127) (lf 3539285) (lf 1237127) (lf 1237127)) (node (lf 15235113123) (lf 1117015861950873696) (lf 15235113123) (lf 15235113123)) (node (lf 55530505183301) (lf 7822284280641524072506) (lf 55530505183301) (lf 55530505183301)) (node (lf 123709890896033) (lf 7674728314962298044424) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 3288473613) (lf 918817895927611416) (lf 3288473613) (lf 3288473613)) (node (lf 11745452195) (lf 8412670144302153367576) (lf 11745452195) (lf 11745452195)) (node (lf 114912455614601) (lf 8412697187890150195264) (lf 114912455614601) (lf 114912455614601)) (node (lf 16040878283) (lf 6493929535256949604372) (lf 16040878283) (lf 16040878283))) (node (node (lf 100615985504407) (lf 1116991671687872523) (lf 100615985504407) (lf 100615985504407)) (node (lf 3959873587) (lf 8043699245025388494892) (lf 3959873587) (lf 3959873587)) (node (lf 12396576851988690042896) (lf 8412697199984778100822) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 16712130743) (lf 8191102054232423186464) (lf 16712130743) (lf 16712130743))) (node (node (lf 14832377997) (lf 1035933474257109003) (lf 14832377997) (lf 14832377997)) (node (lf 3959840795) (lf 8265105214304626065460) (lf 3959840795) (lf 3959840795)) (node (lf 1108003719927611542) (lf 16443064362) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3162395) (lf 111062486171696) (lf 3162395) (lf 3162395))))) (node (node (node (node (lf 286739) (lf 3244337) (lf 15973417070) (lf 286739)) (node (lf 14966595743) (lf 954875276826345483) (lf 14966595743) (lf 14966595743)) (node (lf 4362559543) (lf 9150422830154240180278) (lf 4362559543) (lf 4362559543)) (node (lf 14832853205) (lf 16443326538) (lf 14832853205) (lf 14832853205))) (node (node (lf 352267) (lf 3391845) (lf 352267) (lf 352267)) (node (lf 15369281669) (lf 6715425574329711493144) (lf 15369281669) (lf 15369281669)) (node (lf 8412670172896167502018) (lf 8486421110491804434490) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15504007331) (lf 6125012663782550487052) (lf 15504007331) (lf 15504007331))) (node (node (lf 1812111379) (lf 864785695783780396) (lf 1812111379) (lf 1812111379)) (node (lf 846773498580123812) (lf 7896017206044386557996) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 1679437) (lf 8412679177889687191624) (lf 1679437) (lf 1679437)) (node (lf 16040911023) (lf 9932963860) (lf 16040911023) (lf 16040911023))) (node (node (lf 88520954929301) (lf 1035927978913873974) (lf 88520954929301) (lf 88520954929301)) (node (lf 103916265447589) (lf 8486529189186280128556) (lf 103916265447589) (lf 103916265447589)) (node (lf 6107603027) (lf 1103464381204840456) (lf 6107603027) (lf 6107603027)) (node (lf 140753864720572) (lf 93469494558756) (lf 140753864720572) (lf 140753864720572)))) (node (node (node (lf 1597587) (lf 3408193) (lf 114362497499206) (lf 1597587)) (node (lf 15100813471) (lf 963886877550231636) (lf 15100813471) (lf 15100813471)) (node (lf 106115557171361) (lf 9150485880549023481910) (lf 106115557171361) (lf 106115557171361)) (node (lf 6376087631) (lf 7674521149379438624776) (lf 6376087631) (lf 6376087631))) (node (node (lf 13758734477) (lf 3449251) (lf 13758734477) (lf 13758734477)) (node (lf 15503646887) (lf 8043600154838469885976) (lf 15503646887) (lf 15503646887)) (node (lf 118210990497987) (lf 8486529196882861523002) (lf 118210990497987) (lf 118210990497987)) (node (lf 134155788124324) (lf 828755799320117260) (lf 134155788124324) (lf 134155788124324))) (node (node (lf 46732801155093) (lf 1035922481355735084) (lf 46732801155093) (lf 46732801155093)) (node (lf 11879702695) (lf 7379535393577343860780) (lf 11879702695) (lf 11879702695)) (node (lf 990906280989769868) (lf 9150539935839179931724) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 2023669) (lf 999900282413105174) (lf 2023669) (lf 2023669))) (node (node (lf 1269787) (lf 963872580610506763) (lf 1269787) (lf 1269787)) (node (lf 135801968320663) (lf 8486340042399976734772) (lf 135801968320663) (lf 135801968320663)) (node (lf 1744981) (lf 1103478675124649996) (lf 1744981) (lf 1744981)) (node (lf 3514795) (lf 108862791794726) (lf 3514795) (lf 3514795)))) (node (node (node (lf 11074117765) (lf 3342667) (lf 1071978764487688286) (lf 11074117765)) (node (lf 2885984291) (lf 1117010364392734806) (lf 2885984291) (lf 2885984291)) (node (lf 14161584323) (lf 9150548930943806783542) (lf 14161584323) (lf 14161584323)) (node (lf 1004422578034032798) (lf 8191102041038283653128) (lf 1004422578034032798) (lf 1004422578034032798))) (node (node (lf 1302667) (lf 136348502523915) (lf 1302667) (lf 1302667)) (node (lf 101166211170440) (lf 8265006119719660945432) (lf 101166211170440) (lf 101166211170440)) (node (lf 57729796874311) (lf 9150503900445091135552) (lf 57729796874311) (lf 57729796874311)) (node (lf 135805189808295) (lf 7453376395475658784780) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 14295670933) (lf 954862082686615563) (lf 14295670933) (lf 14295670933)) (node (lf 11879686289) (lf 8486367059599694495788) (lf 11879686289) (lf 11879686289)) (node (lf 14966989007) (lf 8412679184486756958292) (lf 14966989007) (lf 14966989007)) (node (lf 991351) (lf 936849887898239002) (lf 991351) (lf 991351))) (node (node (lf 10805797005) (lf 954868679756480523) (lf 10805797005) (lf 10805797005)) (node (lf 136901614297241) (lf 8412616116499787612212) (lf 136901614297241) (lf 136901614297241)) (node (lf 12618104422856248672278) (lf 1103492970386636836) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3260687) (lf 108863060230186) (lf 3260687) (lf 3260687)))) (node (node (node (lf 40133852209157) (lf 3490135) (lf 40133852209157) (lf 40133852209157)) (node (lf 55528894275619) (lf 1035953265466703883) (lf 55528894275619) (lf 55528894275619)) (node (lf 112713432342723) (lf 8412580091001303466042) (lf 112713432342723) (lf 112713432342723)) (node (lf 1153045214564941984) (lf 108860778528776) (lf 1153045214564941984) (lf 1153045214564941984))) (node (node (lf 5435957257) (lf 1008889888475185176) (lf 5435957257) (lf 5435957257)) (node (lf 1417261) (lf 8412679151501408124952) (lf 1417261) (lf 1417261)) (node (lf 936859236700815496) (lf 8486511185782886891584) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 15973761226) (lf 6493974571253223391252) (lf 15973761226) (lf 15973761226))) (node (node (lf 118208171532435) (lf 837769595577647158) (lf 118208171532435) (lf 118208171532435)) (node (lf 12148170915) (lf 9150503889449974857772) (lf 12148170915) (lf 12148170915)) (node (lf 123709085573321) (lf 8486511197877514797142) (lf 123709085573321) (lf 123709085573321)) (node (lf 1117028512710705334) (lf 96767761055776) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 990879889287708812) (lf 918844284206678088) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 102816351084699) (lf 8265123228703135580212) (lf 102816351084699) (lf 102816351084699)) (node (lf 52232909840411) (lf 134703329247300) (lf 52232909840411) (lf 52232909840411)) (node (lf 3293467) (lf 130853695766576) (lf 3293467) (lf 3293467))))) (node (node (node (node (lf 1138821) (lf 3424565) (lf 108864805060676) (lf 1138821)) (node (lf 999887088878043286) (lf 1008918473160097799) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 532527) (lf 7896071254737473241142) (lf 532527) (lf 532527)) (node (lf 15101305037) (lf 2007144) (lf 15101305037) (lf 15101305037))) (node (node (lf 1400971) (lf 3244399) (lf 1400971) (lf 1400971)) (node (lf 125906229436549) (lf 7527082313574408159256) (lf 125906229436549) (lf 125906229436549)) (node (lf 8412670172895966150788) (lf 8412670162993851039802) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7047258211) (lf 7453178237092054122508) (lf 7047258211) (lf 7047258211))) (node (node (lf 10134659219) (lf 918828891043889196) (lf 10134659219) (lf 10134659219)) (node (lf 846773498580074636) (lf 8486313016404165951532) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 42336231399437) (lf 8412697192288196706376) (lf 42336231399437) (lf 42336231399437)) (node (lf 17248690353) (lf 828750302432985110) (lf 17248690353) (lf 17248690353))) (node (node (lf 101715631349911) (lf 1116992772475125814) (lf 101715631349911) (lf 101715631349911)) (node (lf 9002857885867424759956) (lf 7084369478396991160372) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 5839151123) (lf 1103473177297993736) (lf 5839151123) (lf 5839151123)) (node (lf 17249018081) (lf 12349374500) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 872488965) (lf 3547567) (lf 130855172161606) (lf 872488965)) (node (lf 10805780625) (lf 1026937272333533268) (lf 10805780625) (lf 10805780625)) (node (lf 869298094524989600) (lf 8265060179407863906358) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 123710025195735) (lf 84671522357256) (lf 123710025195735) (lf 123710025195735))) (node (node (lf 647185) (lf 3187075) (lf 647185) (lf 647185)) (node (lf 12416508069) (lf 7084387477402337886232) (lf 12416508069) (lf 12416508069)) (node (lf 127008023060679) (lf 7822320312737077985344) (lf 127008023060679) (lf 127008023060679)) (node (lf 61029942616135) (lf 765688909446594572) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 99516071190675) (lf 1116987273641295883) (lf 99516071190675) (lf 99516071190675)) (node (lf 16040452263) (lf 8043618180232095678508) (lf 16040452263) (lf 16040452263)) (node (lf 5436465227) (lf 8265123241897275113548) (lf 5436465227) (lf 5436465227)) (node (lf 2023651) (lf 8191246163922941165590) (lf 2023651) (lf 2023651))) (node (node (lf 10671579283) (lf 1026922976333217803) (lf 10671579283) (lf 10671579283)) (node (lf 9076626847213796245654) (lf 7822284277342989189172) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1531270608053633044) (lf 1103492968776024076) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3227913) (lf 122056931524646) (lf 3227913) (lf 3227913)))) (node (node (node (lf 13221798021) (lf 3211601) (lf 13221798021) (lf 13221798021)) (node (lf 6644097059) (lf 1026940568519524363) (lf 6644097059) (lf 6644097059)) (node (lf 15235342531) (lf 8412724203990356328502) (lf 15235342531) (lf 15235342531)) (node (lf 193520556818464) (lf 96766150443016) (lf 193520556818464) (lf 193520556818464))) (node (node (lf 1433735) (lf 810731499300257803) (lf 1433735) (lf 1433735)) (node (lf 90067113590792198824411146) (lf 7527172385566955733016) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 44535120437257) (lf 8412670166292385923136) (lf 44535120437257) (lf 44535120437257)) (node (lf 1108012517094375590) (lf 111060070252556) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 47830433718291) (lf 1008905281637974068) (lf 47830433718291) (lf 47830433718291)) (node (lf 1581233) (lf 7896107278036934131756) (lf 1581233) (lf 1581233)) (node (lf 16040714443) (lf 8486484175180238897236) (lf 16040714443) (lf 16040714443)) (node (lf 974951) (lf 111061009776666) (lf 974951) (lf 974951))) (node (node (lf 12684845205) (lf 981890280943468608) (lf 12684845205) (lf 12684845205)) (node (lf 16711622837) (lf 8043699249423435006004) (lf 16711622837) (lf 16711622837)) (node (lf 122609976631495) (lf 1103512761596231716) (lf 122609976631495) (lf 122609976631495)) (node (lf 3162391) (lf 11409358890) (lf 3162391) (lf 3162391)))) (node (node (node (lf 9740205138888510980100) (lf 3473755) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 10773348923200854310916) (lf 1117018061242564708) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 125907840311491) (lf 7822320309438543102010) (lf 125907840311491) (lf 125907840311491)) (node (lf 1859683) (lf 114358336749576) (lf 1859683) (lf 1859683))) (node (node (lf 9731940489) (lf 1035911486239457304) (lf 9731940489) (lf 9731940489)) (node (lf 26941055082509) (lf 8486484142194890063896) (lf 26941055082509) (lf 26941055082509)) (node (lf 1663051) (lf 9150620994035402981440) (lf 1663051) (lf 1663051)) (node (lf 827469) (lf 90169885884436) (lf 827469) (lf 827469))) (node (node (lf 7895918115861830975622) (lf 900819990092513334) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12282388627) (lf 8412670155297269645356) (lf 12282388627) (lf 12282388627)) (node (lf 14027432137) (lf 9150621006130030886998) (lf 14027432137) (lf 14027432137)) (node (lf 25233924214) (lf 7305793446681575456800) (lf 25233924214) (lf 25233924214))) (node (node (lf 990895282853150860) (lf 981894678989979720) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 846779546229620890) (lf 8412724202890844700724) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 1558295504352788506) (lf 134705074077790) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3277089) (lf 13154844740) (lf 3277089) (lf 3277089))))) (node (node (node (node (lf 1138823) (lf 3408183) (lf 114362363281476) (lf 1138823)) (node (lf 53330676293657) (lf 1026932874287022156) (lf 53330676293657) (lf 53330676293657)) (node (lf 483359) (lf 8486367065097252634678) (lf 483359) (lf 483359)) (node (lf 1810637) (lf 76974940848136) (lf 1810637) (lf 1810637))) (node (node (lf 9887797105876965343236) (lf 3359091) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 10846928735012479320070) (lf 8264952076524132401176) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 47834058006599) (lf 8412679170193105797178) (lf 47834058006599) (lf 47834058006599)) (node (lf 7047258149) (lf 8781343810401557757964) (lf 7047258149) (lf 7047258149))) (node (node (lf 10403111059) (lf 954857684640038923) (lf 10403111059) (lf 10403111059)) (node (lf 401455) (lf 7379517379178834346028) (lf 401455) (lf 401455)) (node (lf 114912724082885) (lf 8486511190180933402696) (lf 114912724082885) (lf 114912724082885)) (node (lf 140753461969072) (lf 828753600967917590) (lf 140753461969072) (lf 140753461969072))) (node (node (lf 101715094446217) (lf 900822189115768890) (lf 101715094446217) (lf 101715094446217)) (node (lf 3691405351) (lf 8264961099116549947444) (lf 3691405351) (lf 3691405351)) (node (lf 14295916739) (lf 1103489669972656136) (lf 14295916739) (lf 14295916739)) (node (lf 17248821441) (lf 11006705700) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 1409392645) (lf 3260743) (lf 114362765934666) (lf 1409392645)) (node (lf 15100813457) (lf 1117009264881107028) (lf 15100813457) (lf 15100813457)) (node (lf 1153027619828400288) (lf 8043735279319965663286) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 123710025162911) (lf 7305631303900850290696) (lf 123710025162911) (lf 123710025162911))) (node (node (lf 647199) (lf 3383707) (lf 647199) (lf 647199)) (node (lf 12416508041) (lf 7896044216647034552344) (lf 12416508041) (lf 12416508041)) (node (lf 8486430125394151096454) (lf 8486403099391829803072) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 61029808136231) (lf 792710507210866700) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 117110136283283) (lf 837768490630152203) (lf 117110136283283) (lf 117110136283283)) (node (lf 11215908654132681342992) (lf 9150422824656682041388) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 5302214727) (lf 8412724216084984234060) (lf 5302214727) (lf 5302214727)) (node (lf 1859763) (lf 122055857782806) (lf 1859763) (lf 1859763))) (node (node (lf 14698111123) (lf 1116994971229945914) (lf 14698111123) (lf 14698111123)) (node (lf 12416639157) (lf 8412580087702768582708) (lf 12416639157) (lf 12416639157)) (node (lf 1098999269653364884) (lf 1103464382010146836) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 3178765) (lf 8781650069469870669862) (lf 3178765) (lf 3178765)))) (node (node (node (lf 188423) (lf 3375445) (lf 188423) (lf 188423)) (node (lf 15235063971) (lf 1026943869403299936) (lf 15235063971) (lf 15235063971)) (node (lf 1613893) (lf 9150611981338590085174) (lf 1613893) (lf 1613893)) (node (lf 123710025212113) (lf 12349145096) (lf 123710025212113) (lf 123710025212113))) (node (node (lf 1695919) (lf 837753102903230488) (lf 1695919) (lf 1695919)) (node (lf 11745468587) (lf 8265060162915189489688) (lf 11745468587) (lf 11745468587)) (node (lf 12101532526851584983048) (lf 8412679173491640680512) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 66527500755017) (lf 122055186694156) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 84023517546408279848181766) (lf 1035926879402246196) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 3691421747) (lf 8486403088396713525292) (lf 3691421747) (lf 3691421747)) (node (lf 1712209) (lf 8486529211176512684116) (lf 1712209) (lf 1712209)) (node (lf 7986798647) (lf 130852219371546) (lf 7986798647) (lf 7986798647))) (node (node (lf 10805747853) (lf 1026926274868150279) (lf 10805747853) (lf 10805747853)) (node (lf 136902151184537) (lf 8265096207105371308084) (lf 136902151184537) (lf 136902151184537)) (node (lf 135804116066455) (lf 16443031590) (lf 135804116066455) (lf 135804116066455)) (node (lf 3293463) (lf 101166881767472) (lf 3293463) (lf 3293463)))) (node (node (node (lf 13490004101) (lf 3342687) (lf 13490004101) (lf 13490004101)) (node (lf 99517413499043) (lf 6862963498122637312024) (lf 99517413499043) (lf 99517413499043)) (node (lf 112713432342661) (lf 8412616119798322495546) (lf 112713432342661) (lf 112713432342661)) (node (lf 6913024035) (lf 130851011411976) (lf 6913024035) (lf 6913024035))) (node (node (lf 10805715081) (lf 1116976279800709144) (lf 10805715081) (lf 10805715081)) (node (lf 97318390292645) (lf 8486529178191163850776) (lf 97318390292645) (lf 97318390292645)) (node (lf 13893214411) (lf 9150503904843137646664) (lf 13893214411) (lf 13893214411)) (node (lf 7449927759) (lf 93468420816916) (lf 7449927759) (lf 7449927759))) (node (node (lf 1253401) (lf 954863185621057590) (lf 1253401) (lf 1253401)) (node (lf 1482805) (lf 8486466138791496826924) (lf 1482805) (lf 1482805)) (node (lf 14027432081) (lf 8486529214475047567450) (lf 14027432081) (lf 14027432081)) (node (lf 1153058410315284664) (lf 111061412429856) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 270367) (lf 1026930672914726923) (lf 270367) (lf 270367)) (node (lf 12685107373) (lf 9150620987438333214772) (lf 12685107373) (lf 12685107373)) (node (lf 122610245066907) (lf 16443277380) (lf 122610245066907) (lf 122610245066907)) (node (lf 3227943) (lf 108864000032838) (lf 3227943) (lf 3227943)))))) (node (node (node (node (node (lf 548869) (lf 3309867) (lf 114361558171728) (lf 548869)) (node (lf 778271) (lf 1117002667811340360) (lf 778271) (lf 778271)) (node (lf 12685058221) (lf 8264979114614571089974) (lf 12685058221) (lf 12685058221)) (node (lf 999920078253801626) (lf 1103503967784779846) (lf 999920078253801626) (lf 999920078253801626))) (node (node (lf 1138699) (lf 3514795) (lf 1138699) (lf 1138699)) (node (lf 15369347237) (lf 8412490000317058220056) (lf 15369347237) (lf 15369347237)) (node (lf 117111747289221) (lf 8043699252721969889338) (lf 117111747289221) (lf 117111747289221)) (node (lf 15369789603) (lf 7305586270103599759372) (lf 15369789603) (lf 15369789603))) (node (node (lf 14027202705) (lf 837764098019508268) (lf 14027202705) (lf 14027202705)) (node (lf 103915460059277) (lf 7084360466799689891884) (lf 103915460059277) (lf 103915460059277)) (node (lf 14698537163) (lf 9150539933640156676168) (lf 14698537163) (lf 14698537163)) (node (lf 1958063) (lf 111060607123476) (lf 1958063) (lf 1958063))) (node (node (lf 1261025489527685140) (lf 1026920779659116598) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 169328347742228) (lf 8412724198492798189612) (lf 169328347742228) (lf 169328347742228)) (node (lf 8265082710607389065360) (lf 9150621011627589025888) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 2007261) (lf 747687705076613156) (lf 2007261) (lf 2007261)))) (node (node (node (lf 1335435) (lf 3244351) (lf 999906876395864132) (lf 1335435)) (node (lf 10625756967207516176400) (lf 1035940073810214988) (lf 10625756967207516176400) (lf 10625756967207516176400)) (node (lf 4362477601) (lf 8265042165009354391606) (lf 4362477601) (lf 4362477601)) (node (lf 6510338127) (lf 6493929528659879837704) (lf 6510338127) (lf 6510338127))) (node (node (lf 11610988677) (lf 3375481) (lf 11610988677) (lf 11610988677)) (node (lf 12282290339) (lf 7084369463003828371480) (lf 12282290339) (lf 12282290339)) (node (lf 98531217785703672605851654) (lf 8412724206189379584058) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 134155788370116) (lf 7305658327697637818380) (lf 134155788370116) (lf 134155788370116))) (node (node (lf 7748434236364146507923) (lf 1026915282100977708) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 7449468967) (lf 8486322023603420708908) (lf 7449468967) (lf 7449468967)) (node (lf 114912724033677) (lf 8265096220299510841420) (lf 114912724033677) (lf 114912724033677)) (node (lf 811059) (lf 96767089967126) (lf 811059) (lf 811059))) (node (node (lf 828746454143238280) (lf 954865384644313146) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 101717107859607) (lf 8043618184630142189620) (lf 101717107859607) (lf 101717107859607)) (node (lf 14698569923) (lf 1103503963624030216) (lf 14698569923) (lf 14698569923)) (node (lf 3293443) (lf 999900283486847014) (lf 3293443) (lf 3293443)))) (node (node (node (lf 11074084997) (lf 3195211) (lf 130855843250256) (lf 11074084997)) (node (lf 8265006124671624741008) (lf 1026938371845161046) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 6644392003) (lf 8265105215404137693238) (lf 6644392003) (lf 6644392003)) (node (lf 1008928926708973726) (lf 828753600028393480) (lf 1008928926708973726) (lf 1008928926708973726))) (node (node (lf 1302673) (lf 117656804573195) (lf 1302673) (lf 1302673)) (node (lf 828759099600830600) (lf 9150422813661565763608) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 44535120453701) (lf 8265060184905422045248) (lf 44535120453701) (lf 44535120453701)) (node (lf 135805726941383) (lf 101164465848332) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 117110136316053) (lf 918833289090400308) (lf 117110136316053) (lf 117110136316053)) (node (lf 1450159) (lf 8043645201829859950636) (lf 1450159) (lf 1450159)) (node (lf 7449862223) (lf 9150621000632472748108) (lf 7449862223) (lf 7449862223)) (node (lf 2007253) (lf 96767358402586) (lf 2007253) (lf 2007253))) (node (node (lf 120409073868947) (lf 918839882200645643) (lf 120409073868947) (lf 120409073868947)) (node (lf 136902151184567) (lf 7896107282434980642868) (lf 136902151184567) (lf 136902151184567)) (node (lf 47834326425623) (lf 1103503965234642976) (lf 47834326425623) (lf 47834326425623)) (node (lf 3162383) (lf 12349423658) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1368199) (lf 3359063) (lf 1368199) (lf 1368199)) (node (lf 8338730055520019054755) (lf 1117015860944044043) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 55531042054213) (lf 7896071256936496496698) (lf 55531042054213) (lf 55531042054213)) (node (lf 141302345375905) (lf 107761266884616) (lf 141302345375905) (lf 141302345375905))) (node (node (lf 5435957261) (lf 954846692946640920) (lf 5435957261) (lf 5435957261)) (node (lf 12550791339) (lf 9150539907251877609496) (lf 12550791339) (lf 12550791339)) (node (lf 114912455598217) (lf 8486484164185122619456) (lf 114912455598217) (lf 114912455598217)) (node (lf 16040878251) (lf 828744804740546580) (lf 16040878251) (lf 16040878251))) (node (node (lf 118208171548823) (lf 1116991672963498036) (lf 118208171548823) (lf 118208171548823)) (node (lf 3691405347) (lf 8265060173910305767468) (lf 3691405347) (lf 3691405347)) (node (lf 12396644407632368042000) (lf 8486484176279750525014) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 16577781975) (lf 747685506053357600) (lf 16577781975) (lf 16577781975))) (node (node (lf 12684796045) (lf 1116998269764829248) (lf 12684796045) (lf 12684796045)) (node (lf 3959775259) (lf 8412679166894570913844) (lf 3959775259) (lf 3959775259)) (node (lf 1108007568553853078) (lf 16443113520) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 3195163) (lf 114361021104176) (lf 3195163) (lf 3195163))))) (node (node (node (node (lf 548899) (lf 3309873) (lf 122058139566174) (lf 548899)) (node (lf 10671579287) (lf 963882479503720524) (lf 10671579287) (lf 10671579287)) (node (lf 532539) (lf 7379562420672666271798) (lf 532539) (lf 532539)) (node (lf 14832853197) (lf 16443375696) (lf 14832853197) (lf 14832853197))) (node (node (lf 614411) (lf 3359079) (lf 614411) (lf 614411)) (node (lf 99517413499013) (lf 6862999526919656341528) (lf 99517413499013) (lf 99517413499013)) (node (lf 7822338331541218279556) (lf 9150503897146556252218) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1859779) (lf 6272586616372495335436) (lf 1859779) (lf 1859779))) (node (node (lf 5570207763) (lf 900814492534374444) (lf 5570207763) (lf 5570207763)) (node (lf 792728653582860428) (lf 8043591158634331406380) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 44535388921925) (lf 8486466154184659615816) (lf 44535388921925) (lf 44535388921925)) (node (lf 17248936145) (lf 130851816718356) (lf 17248936145) (lf 17248936145))) (node (node (lf 84122774184073) (lf 1035927976698888203) (lf 84122774184073) (lf 84122774184073)) (node (lf 103916265447573) (lf 9150611975841031946284) (lf 103916265447573) (lf 103916265447573)) (node (lf 5704933443) (lf 1103466580228128776) (lf 5704933443) (lf 5704933443)) (node (lf 909407) (lf 765702103586127908) (lf 909407) (lf 909407)))) (node (node (node (lf 1597603) (lf 3440961) (lf 936857581124190278) (lf 1597603)) (node (lf 106113677910169) (lf 981901276059746388) (lf 106113677910169) (lf 106113677910169)) (node (lf 106115288670369) (lf 7822338321638029361206) (lf 106115288670369) (lf 106115288670369)) (node (lf 6376087583) (lf 82472499068936) (lf 6376087583) (lf 6376087583))) (node (node (lf 7527046280383705464964) (lf 3473785) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 127005875298467) (lf 8412535036313332006936) (lf 127005875298467) (lf 127005875298467)) (node (lf 127007083520195) (lf 9150611983537613340730) (lf 127007083520195) (lf 127007083520195)) (node (lf 1892455) (lf 7305676342096147333132) (lf 1892455) (lf 1892455))) (node (node (lf 46732801122309) (lf 1035922479140667403) (lf 46732801122309) (lf 46732801122309)) (node (lf 16040468655) (lf 7527109346167288709164) (lf 16040468655) (lf 16040468655)) (node (lf 990904631520952460) (lf 8265105227498765598796) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 2007267) (lf 101165136936982) (lf 2007267) (lf 2007267))) (node (node (lf 10404224882845061103626) (lf 981886979388424203) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 828762948696850582) (lf 9150422829054728552500) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 46734814781461) (lf 134702523580428) (lf 46734814781461) (lf 46734814781461)) (node (lf 3383707) (lf 8191246172719034187814) (lf 3383707) (lf 3383707)))) (node (node (node (lf 13221601413) (lf 3391821) (lf 13221601413) (lf 13221601413)) (node (lf 6644080675) (lf 1117010363385823243) (lf 6644080675) (lf 6644080675)) (node (lf 15235326147) (lf 8265123229802647207990) (lf 15235326147) (lf 15235326147)) (node (lf 1843297) (lf 747672311913824264) (lf 1843297) (lf 1843297))) (node (node (lf 1433739) (lf 774702701744422923) (lf 1433739) (lf 1433739)) (node (lf 101166882275464) (lf 8412580072309605793816) (lf 101166882275464) (lf 101166882275464)) (node (lf 44535120453641) (lf 7896161332227578953792) (lf 44535120453641) (lf 44535120453641)) (node (lf 1108016365720846534) (lf 108861046964236) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 117110136283269) (lf 963869285364187188) (lf 117110136283269) (lf 117110136283269)) (node (lf 1450157) (lf 9150449846254446313516) (lf 1450157) (lf 1450157)) (node (lf 16040730831) (lf 9150548947436481200212) (lf 16040730831) (lf 16040730831)) (node (lf 8121147495) (lf 12349292570) (lf 8121147495) (lf 8121147495))) (node (node (lf 12684894363) (lf 954868683447631936) (lf 12684894363) (lf 12684894363)) (node (lf 12953526453) (lf 8486403092794760036404) (lf 12953526453) (lf 12953526453)) (node (lf 12618104419007622332438) (lf 16443015204) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3293455) (lf 111062083518506) (lf 3293455) (lf 3293455)))) (node (node (node (lf 40133852274697) (lf 3359067) (lf 40133852274697) (lf 40133852274697)) (node (lf 29140078338053) (lf 1035953267949748324) (lf 29140078338053) (lf 29140078338053)) (node (lf 117111478853827) (lf 8486367067296275890234) (lf 117111478853827) (lf 117111478853827)) (node (lf 9445746397716005126304) (lf 891787499989942280) (lf 9445746397716005126304) (lf 9445746397716005126304))) (node (node (lf 3288604689) (lf 1008889885857349643) (lf 3288604689) (lf 3288604689)) (node (lf 26941055131685) (lf 8486466127796380549144) (lf 26941055131685) (lf 26941055131685)) (node (lf 110514207752328) (lf 9150593972437638709312) (lf 110514207752328) (lf 110514207752328)) (node (lf 15973761194) (lf 828750302298767380) (lf 15973761194) (lf 15973761194))) (node (node (lf 118209782145171) (lf 864791193073483830) (lf 118209782145171) (lf 118209782145171)) (node (lf 12148170899) (lf 7896161321232462676012) (lf 12148170899) (lf 12148170899)) (node (lf 14027448521) (lf 9150593984532266614870) (lf 14027448521) (lf 14027448521)) (node (lf 2039929) (lf 891813892027105312) (lf 2039929) (lf 2039929))) (node (node (lf 990895282853200020) (lf 954873077803057159) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 103366643826858) (lf 8412697181293080428596) (lf 103366643826858) (lf 103366643826858)) (node (lf 1558297154224275530) (lf 134703463465030) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3178785) (lf 891820490707484740) (lf 3178785) (lf 3178785))))) (node (node (node (node (lf 1204357) (lf 3506485) (lf 8191246189211708604484) (lf 1204357)) (node (lf 1318945) (lf 1008918475777507404) (lf 1318945) (lf 1318945)) (node (lf 532511) (lf 8043645207327418089526) (lf 532511) (lf 532511)) (node (lf 1843421) (lf 16443621486) (lf 1843421) (lf 1843421))) (node (node (lf 1663115) (lf 3285391) (lf 1663115) (lf 1663115)) (node (lf 8412526040113556504708) (lf 7822230218754297856024) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8412670172896167501956) (lf 8486457139288823463994) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 57731139264549) (lf 84671790792716) (lf 57731139264549) (lf 57731139264549))) (node (node (lf 10403094675) (lf 918828887084204043) (lf 10403094675) (lf 10403094675)) (node (lf 1433647) (lf 9150395803058917769260) (lf 1433647) (lf 1433647)) (node (lf 5436448837) (lf 8486484168583169130568) (lf 5436448837) (lf 5436448837)) (node (lf 17181819088) (lf 87970996813846) (lf 17181819088) (lf 17181819088))) (node (node (lf 101715094462601) (lf 864793392096739386) (lf 101715094462601) (lf 101715094462601)) (node (lf 9002857884217955877012) (lf 7527091336166825705524) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 6107586627) (lf 1103475376321282056) (lf 6107586627) (lf 6107586627)) (node (lf 17249018049) (lf 108862657576996) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 1409359877) (lf 3162439) (lf 999907975907491910) (lf 1409359877)) (node (lf 12953329817) (lf 1026937269984591883) (lf 12953329817) (lf 12953329817)) (node (lf 1153027620096901296) (lf 8412634131997808754742) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 123710025195727) (lf 6493974564656153624584) (lf 123710025195727) (lf 123710025195727))) (node (node (lf 253963) (lf 3219847) (lf 253963) (lf 253963)) (node (lf 11208532105) (lf 7379535382582227583000) (lf 11208532105) (lf 11208532105)) (node (lf 127008023044291) (lf 7896107289032050409536) (lf 127008023044291) (lf 127008023044291)) (node (lf 61029942616103) (lf 828759097855049740) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 117108257235091) (lf 1116987274916986924) (lf 117108257235091) (lf 117108257235091)) (node (lf 1450033) (lf 8264979109117012951084) (lf 1450033) (lf 1450033)) (node (lf 5436465223) (lf 8412697194487219961932) (lf 5436465223) (lf 5436465223)) (node (lf 2023635) (lf 891795196571336726) (lf 2023635) (lf 2023635))) (node (node (lf 12550660251) (lf 1026922978950807610) (lf 12550660251) (lf 12550660251)) (node (lf 1107986675685179542) (lf 7896071253637961613364) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 186922681532436) (lf 1103496267310956556) (lf 186922681532436) (lf 186922681532436)) (node (lf 3260681) (lf 11140923430) (lf 3260681) (lf 3260681)))) (node (node (node (lf 7231862348606289805445) (lf 3244369) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 11208532131) (lf 1035947767908483083) (lf 11208532131) (lf 11208532131)) (node (lf 14161633475) (lf 8486511180285328752694) (lf 14161633475) (lf 14161633475)) (node (lf 1585320401457250336) (lf 882806691161735176) (lf 1585320401457250336) (lf 1585320401457250336))) (node (node (lf 1695879) (lf 810731505138958360) (lf 1695879) (lf 1695879)) (node (lf 10994466657705893576714) (lf 8412616101106624823320) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 57729259970569) (lf 8486457142587358347328) (lf 57729259970569) (lf 57729259970569)) (node (lf 1108016365720617126) (lf 909804097522712588) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 47832447000599) (lf 1026919680147488820) (lf 47832447000599) (lf 47832447000599)) (node (lf 1450129) (lf 8043681230626878980140) (lf 1450129) (lf 1450129)) (node (lf 14966972615) (lf 8412724220483030745172) (lf 14966972615) (lf 14966972615)) (node (lf 974935) (lf 114359544709146) (lf 974935) (lf 974935))) (node (node (lf 14832328853) (lf 981890277923356683) (lf 14832328853) (lf 14832328853)) (node (lf 136901614280857) (lf 8265060178308352278580) (lf 136901614280857) (lf 136901614280857)) (node (lf 118211661586583) (lf 1103490771497566246) (lf 118211661586583) (lf 118211661586583)) (node (lf 3211543) (lf 130853293113386) (lf 3211543) (lf 3211543)))) (node (node (node (lf 9740205143286557491204) (lf 3490139) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 11611185315) (lf 1117019160485757030) (lf 11611185315) (lf 11611185315)) (node (lf 125908377182403) (lf 7896107285733515526202) (lf 125908377182403) (lf 125908377182403)) (node (lf 6913040483) (lf 936823496263729160) (lf 6913040483) (lf 6913040483))) (node (node (lf 10805715085) (lf 1035911484024225803) (lf 10805715085) (lf 10805715085)) (node (lf 3288703013) (lf 9150566928849641881624) (lf 3288703013) (lf 3288703013)) (node (lf 99739700883462732043010058) (lf 7822338331533634011208) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 827437) (lf 91269397528596) (lf 827437) (lf 827437))) (node (node (lf 7896026202252887867526) (lf 918834384642424839) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12550824099) (lf 9150539918246993887276) (lf 12550824099) (lf 12550824099)) (node (lf 114912724066449) (lf 8412724223781565628506) (lf 114912724066449) (lf 114912724066449)) (node (lf 25233924200) (lf 107762877497376) (lf 25233924200) (lf 25233924200))) (node (node (lf 1302559) (lf 1008916276754251848) (lf 1302559) (lf 1302559)) (node (lf 102816283967642) (lf 9150593965840568942644) (lf 102816283967642) (lf 102816283967642)) (node (lf 12765570287405265141786) (lf 16443179112) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3309861) (lf 107764488405060) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1204359) (lf 3359035) (lf 936856481612562500) (lf 1204359)) (node (lf 53330676293649) (lf 1026932871938015243) (lf 53330676293649) (lf 53330676293649)) (node (lf 450607) (lf 9150449851752004452406) (lf 450607) (lf 450607)) (node (lf 1826911) (lf 6493920521460625080328) (lf 1826911) (lf 1826911))) (node (node (lf 81000834017446539126980612) (lf 3391859) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 10847144907794593103878) (lf 8412526029114077249560) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 56630151028807) (lf 8486466146488078221370) (lf 56630151028807) (lf 56630151028807)) (node (lf 57731139018789) (lf 87970325725196) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 12013723795) (lf 963864887317676076) (lf 12013723795) (lf 12013723795)) (node (lf 7449485359) (lf 7527091331768779194412) (lf 7449485359) (lf 7449485359)) (node (lf 114912724082829) (lf 9150593976835685220424) (lf 114912724082829) (lf 114912724082829)) (node (lf 17181573296) (lf 91269531746326) (lf 17181573296) (lf 17181573296))) (node (node (lf 101715631349897) (lf 900822184887795723) (lf 101715631349897) (lf 101715631349897)) (node (lf 30239992635415) (lf 8412535051706494795828) (lf 30239992635415) (lf 30239992635415)) (node (lf 14295916691) (lf 1103490769484300296) (lf 14295916691) (lf 14295916691)) (node (lf 3187075) (lf 130852890460196) (lf 3187075) (lf 3187075)))) (node (node (node (lf 2483134469) (lf 3293511) (lf 122059347443786) (lf 2483134469)) (node (lf 15101075617) (lf 1117009263874179083) (lf 15101075617) (lf 15101075617)) (node (lf 9445602263833815416992) (lf 8265096208204882935862) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 122610245099727) (lf 87970057289736) (lf 122610245099727) (lf 122610245099727))) (node (node (lf 647215) (lf 3408255) (lf 647215) (lf 647215)) (node (lf 12416589989) (lf 8043618169236979400728) (lf 12416589989) (lf 12416589989)) (node (lf 8486466154191170060422) (lf 9150485886046581620800) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 65427854647335) (lf 882806691430170636) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 10268876933) (lf 864790093561856052) (lf 10268876933) (lf 10268876933)) (node (lf 1369121227842879504) (lf 7379562415175108132908) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 6375989323) (lf 8486511192379956658252) (lf 6375989323) (lf 6375989323)) (node (lf 1728691) (lf 10067181590) (lf 1728691) (lf 1728691))) (node (node (lf 14698373275) (lf 1116994970222805003) (lf 14698373275) (lf 14698373275)) (node (lf 101717107974297) (lf 8486367063997741006900) (lf 101717107974297) (lf 101717107974297)) (node (lf 1098995421161226388) (lf 16442884116) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3195149) (lf 96768432144426) (lf 3195149) (lf 3195149)))) (node (node (node (lf 319495) (lf 3391829) (lf 319495) (lf 319495)) (node (lf 11476983971) (lf 1026943867054456843) (lf 11476983971) (lf 11476983971)) (node (lf 46734143692867) (lf 9150620988537844842550) (lf 46734143692867) (lf 46734143692867)) (node (lf 141302345490641) (lf 999900281473581064) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 7600842271574581133446) (lf 864774700399067160) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 102815948431523) (lf 8412634115505134338072) (lf 102815948431523) (lf 102815948431523)) (node (lf 12101532530700077006856) (lf 8486466149786613104704) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 66527500738633) (lf 9396092940) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 84023517546408279781031942) (lf 1035926877187244043) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 3959857203) (lf 9150485875051465343020) (lf 3959857203) (lf 3959857203)) (node (lf 53331750412361) (lf 9150611997831264501844) (lf 53331750412361) (lf 53331750412361)) (node (lf 7986667575) (lf 90170691190816) (lf 7986667575) (lf 7986667575))) (node (node (lf 12684894357) (lf 1026926274868150283) (lf 12684894357) (lf 12684894357)) (node (lf 16711622809) (lf 8412670159695316156468) (lf 16711622809) (lf 16711622809)) (node (lf 1108007568553951430) (lf 1103503965637296166) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 3326231) (lf 107763951239216) (lf 3326231) (lf 3326231)))) (node (node (node (lf 10268844169) (lf 3375457) (lf 10268844169) (lf 10268844169)) (node (lf 125905692565667) (lf 7084324427007554584600) (lf 125905692565667) (lf 125905692565667)) (node (lf 125908377215173) (lf 8486403096093294919738) (lf 125908377215173) (lf 125908377215173)) (node (lf 13060754226330580041762) (lf 999873891047030792) (lf 13060754226330580041762) (lf 13060754226330580041762))) (node (node (lf 11879456905) (lf 810742494416699403) (lf 11879456905) (lf 11879456905)) (node (lf 103915728511147) (lf 9150611964845915668504) (lf 103915728511147) (lf 103915728511147)) (node (lf 120410282221763) (lf 8043735289215570313288) (lf 120410282221763) (lf 120410282221763)) (node (lf 7449927727) (lf 96766955749396) (lf 7449927727) (lf 7449927727))) (node (node (lf 18143619768341) (lf 954863182198259723) (lf 18143619768341) (lf 18143619768341)) (node (lf 29140480991253) (lf 8265123224305089069100) (lf 29140480991253) (lf 29140480991253)) (node (lf 15101206729) (lf 9150612001129799385178) (lf 15101206729) (lf 15101206729)) (node (lf 140754200461496) (lf 114359947362336) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 2080595991) (lf 1026930675532202056) (lf 2080595991) (lf 2080595991)) (node (lf 1548475) (lf 7379535399074901999670) (lf 1548475) (lf 1548475)) (node (lf 122610245001371) (lf 1103503967650562116) (lf 122610245001371) (lf 122610245001371)) (node (lf 3260711) (lf 936859785516154954) (lf 3260711) (lf 3260711)))))))
set_option maxRecDepth 524288 in
private def p33469 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x201e045820107ce0444192825105b24664403462d8402017c1d091708683109c1a0415f8c5618b40af44c380d2130a21ec6490c9616843044423864a017c1008423087a44623fec7830f1610da21ec7fd114a209a21ac43d0f0a10d28d6c62516f12136415884ca35715d429547e5916a1f928d4c10b02fe05628d3c02d0929469604982112329468e36c8c1aa343019c10583a702e5467e10580dea0df0124837519d815a300214fc05f053d1f362bf824681831f34060519b821a06ba8ccc87b0fda06ba8cbc1070a96037a8cac1072327153406f51918afe1c7a429c8370f611f1e06088530f8d463e1a380de89f7111427d518d8642446241cc839108f22dc423512d812a0cac06f483b86a6037a3e5c0c1225a056a003c0c10f8e1f2c45a88a50f6220ec00384a4a31715e438f4007800e01d28c4c54d0c9920061d08800a30f00d404f47d18fa203028c2c0c10f8e22d43d88074a307016c0c1815aa3031f1c060511ba2360a7a44fc8b9113e1caa8bfc7f30441108e1f3842280f3016c03c5139830603a418d8800a247109c1a1480180b644e443d8801053a00340029122a273016c3dc87dd22711fa63ec87e89093004406088490f4145f643d8806905308040458828a2f70964188484190562102414c423035e20a443d87ec8f931f2406047e787ce03043f381aea2f30cbc38b482f905e10a28bbd153044145d602d80e1013601cc8b9c7b50f8145c6088815885ab0f9c16a516f8b2218842f8516d811a0b52410c8b910411f16403887b0f8920be455882ea217163488547ad8f5a218a8b5d0ab0ca945a63a68772a2cf22fc438c8b910e122ae45688aa8f9f1f3c060516590da221c461485f9172217a8b1c17f070542761af83829007200c84e833ca2c343f41c0515f86be0e028aec3550875456e1aa8436a2b3153c06f5157916a200a8aac8a50ff9454e3f987b5914a1ed28a6c05f2299057e02e80c1225a057a40fc8bd103d45461c087bfa1fa1dca19fc33f0f7d453e402833f90160cfa0ccc0450331453601b8070a29722dc3df5141847e10fa894c05f22811fe607282f5067d1ea6021804503e51e7e3fc88010f3e1ea43d8883f225145263e580c0a25344a403a5147914a20ea8a2c80110f620fa8a1c80f067d4506128829ea27f11142e484aaa27b03043e3879f10120cfa89dc111225544e6038800302b144de04d833d226b1efc405c8b7101544ce04b91318a92037a897d12d018144ae89580c08fb322943ec512d8fb222943e5512b8f9a42540ac480f8f52203a894c007094d1f5645a87d4a22f017401c80e9030601c406091170f611fae44b87eaa24f138424847ef906e1fba890d1210ff1449645a87f8906f22d441b47e78fce212645b87c88fff1fac44b88488fb71f6c44b87fea247056403887d5224322d43d8511f86aa10fa88ec7a91001446e40080c10f521f3a0e4c09303914466128829c839304740e45117916a1f1a88ac0930391444e2ab864ca223155c334510f8e8e11e430c85baa197432c40f510d8e8e1df2885c5b31177218c3ba87ad8f5a22c23d7c7af117544261aa91078f361c7a882c1690769440e0518530a2031d3c36e8770a17b42f440f50ff870643f645488139172204a87dc8a90ee943ce3a490f2a1f3160c06f486790ce1ebe3d788a70ee9214e3cf88530ac943de204878ca1eb1d6c25085caa1e70da41ca50f18f2643be3b290baa1db04a41c150eb8f5a221432a50e98eca1d0c3cb83c70ef91dee3a187930ef5439e3b590e58e861e4c3bc50e38e520e0a870c74d0ee9437e8478030a1bb1d1c09485bca1b719542c5888321b321842d950d58e86166486a50d78b1a17c286ac14d0b79206e45e881aa1a71d0c1ef877ca1a3194c42f88b91101433e2c885f0a19b1d1c2cc861b028616f2865c8bd1021432630d878ca18f0d741c150c5810613c2861c60f0f1943063cb874307b61df2450c8a10e55218645688608fc71eb43f150bf90ba21be45e886ea17b22f445350bb8e861de285cc5cb216f217440ac8bd10cd0d66456881486930d641a480dea16b1d7c859c1570b9941963979064a16310143c650af8c1e140c29550ad8ca642ae45588ad11051a9e3a286a6a153162c2d850a7802e00b424750a584b20c0c17550a388060fe4597507988a241e2850ce75099a39b23bfc7950efd427e19f87f9213b22d4404509b87fa0fd284cc4030f19425e03484bd0ece12ea0ccc06301fa06640425095912e1f6a849c3fb06d60e4a848c0d101ae00c2847c25b04ba1d022f0c7670bc201a42a884bca11b01a42a884baa1171d8c321508980d21de43b087630985421e38b871f065e156c06f5085823616aa841c6150a5942063cb877ea0ff188c32b507d8c2a14c283dc7430efd41e604b85510a15179e2f387370bc141de33386650f1941d632f865d0f1941ce3a4828b0d5941b604b844b20d9191e2a5806909c2112425e46438c8e036c3215071841a19842a68648a0df018c08084e7010941b628e85490a150a0614a8281006141ae30e906988161e32833c73120cb1014831c61d0f19418612f82ea911b22e444645818c2a1e322b6c56d0b02037a82fc8bd117541763a88774a0b71cdc3988795079a1df282cc7530ee9415e2ce859f0061415612f83310561414e31090518b2217ba827c4a109b5) (ReplayFast.packedGroup 6 0x4366045808f246e1634465d0d910e513fe09484ff13761d3487d808b011a208442f85b30e520fa227fc611042e1d341ff81bf03e2012c3ba81291196021c454885f0b6616dc2c4860907e204641bb803109fe145c512527f8252022c04686550c3e188c3128a571496168487088a91042217c2d9872924df18441f4926f0c09447e3cd911ea4fb1e6c3c6527b9102220c42f88ab0b661c843ba5279843a196a93bc14b0b8149d63438685006149ce2ae8652a4e316cc2d8812908ba07d429882170aba196a937c1bf137549b62cd8602a4d71d143c65249811602341fe8407249120ee1a2883aa4d30ff43c652678bea295a932c23d045a037a931c5790cd1497e92f878ca4c305341cb525f880a0ffc4f2840d137549760a185bca4b711fc2dd52578116023c305861324ad4966045808f0c36184492bca57246e28ea92ac6f50c3a2892929c72f0dd9494617186eea49f1a0c354524d87fe26ea925c2e307dd49264dd895f248f0d7c1f44437869610da922c3ff248718443c65241a2de48fe439923d91561dd291dc54d0b0a037a91cc14d0b7948de2c685f4907f017c41f9147223a4524004829ea46b023c2a08834a467183c30447f184421fc404d4f11840608041038f10a4631114268922f894e214e4298074a32708340829192a45b00ec07584d700e948ae34486ec8ce3185c0fa463f8c7e1684301466b8ce21e0c3355229832205ca913c20307420562912c5a10c1618d430151e38892176c8f1522383c61e32910c03900e94536348914ca43f1b1436387408fcf115422987408647023419187e6a43b10241c9521b8c2a14aa90cc4d10d7201dc890829ea42f453c24752158a9612f2909c1510c3607c2908c5990b75483e44388730bdd483639a877ca28b4514150520b86d20e4a904c661048d481e215878ca40b45cc04e5203842605ca900c7110f1947fe34186a6a33f01948cf51fd8a1a02728fdc7150f1947e6070803500e147de08190770b0d47d630c878ca3e70f9c19187e522ae47cc00682d8a3e70f9c10081aea3e3102c18951ef8d121bca8f6c599221d47ae22084a4a3d31c1406f47f1a2961fc28f3d14f0925479634186f2a28b451425451e38aae12ea8f0d0430a8e40fa8efc6190b79477676686b91dad476e2a584ba854b1f6c15251d982b6475e84a87a4a3ab152c2c351d38f62209a8e8c449091d1fd601784908f6f1edc3fa8222a39f1d0c3c651cd8f0a1c7a8e5c02b052d472609c82790061471e37986830d220a5a8e2c4490985470e8478296a38301d4890918ca37f156422484bca37b1d243a183e0a377152c26151b9848e078c83b51b7822a05ca8dac5750e3d46a623d90650d4d4686436872aa32f1ed403841f983f2461e01b9198a30703ec29380aea30311242495143a2861ee2401c2f10632023445c8005100545d604682ef049a200a8a7c44f089a1d02331c6630f190b5e18c82ef049a453c16b513f8f2641ea89cc8850ca544de072803f05ea22e2891c1050b0d446e1db8174867f00d4072833ea22f163423185b0a113452c04d433f867e026a45ec3c3048d0ede3b583b0875f0ebc39c83b685470a8c8a284a682bf081c0af48038632200a45cc089226d22de02f911a8f3f01843cf48b583f6445a2f0c5e10bc50b5604682d4915b0c7489144fb811e13ea452c53f227d228e044917491431d0c844489d83f646a244dc069232d22660fd9182912f07ec89c48938112461a03ac05b00e901c602d807080ef016c03b407380b601ca0d7c08b035d0a7602f829c813f022404f42d7811a0b5a0d8c08b036106ce04581b2894f0184253409b8112026a27cc08f09f1129603084a48957018425544a980c212a2150c05f05410a9602f82a48547017c151415b80ba056a0aec05d02b9056602e815889ef023c27b409d8112027216cc08d05b11de63a18778911f06548d04887915a2282435c8ad10d5213e45c884e8cff229433f47a3914a1e8a3e9c8a50fa520d645a9180906720d44194825906a209240cc83510312216443888490ef221c43b486d910e21b2431c88710c52116443884490a3226c42848439136210a3d5c8bd0f5521f645e888e905720ac43e485b9056216a43dc87b1131222e43d88928fef21ec3fb47f5912e1fd23d0c8b70f411cae451872a8f572274395467f911619fa008c7ab00211e9e3d380108f4b1e9400847a38f4600423d0c7a100214666074805b233146ce02d81f901d6061401b9198a31b017c8c6517183f245c28d8c7612175435630d90d4a21b1d8c886477f8e861dfa852c095214942063a190808a17025c28540af812202ba354c7450d510e5e3a483968563019c15842eb812a0baa830c09520c116f63a385bc897b01a425e417380ca05ca0bcc06502f105ee032817a810b018c042417780ca05da0bac06502e91ab63a286ac8d571d1435545c38e8e170a2dfc7470b7d16ee3a385ba8b831d1c2e043958e920e521ccc74907310e4e3a483928efb1d0c3be44bf80d212fa260c069098112ee03484baa35f1d8487250938e92424a846c4512119415603390549007200c16b519b80ca082c0ca8172a33345dc03851718116466a8a6c68f006144662138f7c904f03ac8a6480b8f3219a20f6c0650416064c0b941eb83da1e2c0f547798ec61de21a0c31d01de0d02402c80b1009)) (q (ReplayFast.packedGroup 6 0x27b42338a1ca59311a423189faa2cf459c2f852c780d2179a3e2c2f10f8945b602881508f8b026c3e2916ca58b1b2c15852c38f2a1e32960d1970f814af69028070a3fb038401a866123fa161a911c1e52445048e0919114a11301c484487b28f9701743e547e983fe06bc3f4815aa553015401852a18ec620163ca90ba867b0c6419e880522d905ee107811d02f54a6e2ab84c087bb15441ee512f83f644bc0ae529586d210241ca52838eca0f043be48ab8ca62204441885f115616dc2d984c90e421dc2933c0f9015d497e1b883eea4af187405681f4a4ab2174924d05f0f21473e2c585b2a1032184460505b87b6420253cc141072929b6141839294c7051c1e883948f2f1e5c3c64a578c261e3251dc6130b75263e3a6910a925f1684302451b8d060e3623d86a683ab0e34531861703aa29e43ca874321761d9492f898e871b146c52b81d514f2022c047927f10e621841c68a3b0b1a24bc536879303aa29e485d87350d4e11742d8492fa4aa24ba1c6c61b071a24bc536438d871a11fc512c5bb0e761a9a497c6f724cd146e28d840b07fe24bc37b86f914da2894281924f23ca4a84501c3332149146e308905a871b075453c879307190f7622884bc871b280c1c6851b0c3628ea1c6c38d125e102c8e7438d87ba473c1c68a3b0b761cdc92451cf83aa473c53c524983aa42ec53c43dda49228ec1ee85b924ae499e49781d514f21d0c83481d50f2629e292cc0ad0629492692b892f2492280a92bca0324b2499c92b8a3aa4cf12149335259944a1be437a892f14da125e143924e891b123400d849687bb280c1ee8a3b24b249262059248a4cf1bdc536525994060f7451d892f24af0e34924c51b20b7075453c903f8e861e4c3c64a4b81f602ba4afc04f0a4623de225848e90eb09a49274851a1761cd4354438d8f0a075453c86f714da1a0c85d907b0d4e1aa43b1876508ba09a41c68a4b131e42a44af886506ba20641c0451b8a36185c531451ba4b2023c044887510a223dc52b860f144a1584231851a91ef21cc430878303aa29e42c685b108ba119c53686a70e6a42ea1eec08b011e02244f28a5707ba18643098a2514c6158493f887510a2146c37a845d23fe29b21eec9e514ae023c04485c30b7a16242cc9267149621cc43887570c5621ac44085cd07ba298c3218653207e3b742b0852314490f7639b81d514f21e543be81d514f20f7447b81570796263a1eec1d514f2416c1ee9295131d36d6311865493cb18342cd85bc937708e495641d583aa213e45490e083ab21c44278a6d0116023c37a8a2503aa495c307928314c50756410884f14da1bdc49792490dea289443881d5011e02249548a57253626ec3c680ad1b6926ee41092490f36279496089baa553022c047923724fe28ec9548a62a5770dac1fa47258e4a16c22fbc62b0bed49362c5885f0b61213e4278a630f3243844548871109e298c92b87450f1a43844548821109e4934531528f8b361702926d28f249926ee20789ba909f213c955c45d23fd213e04790e1115221c404581d5109e4aec51d923714ae229c82f885f0b62162495e92ab14494b0630780ad257f06fc0f952ab8c1e1d3434185030c064aac37652bd83aa4384454884f10e24aec51d885f0b621ca440986f9125e1a0c354826905220e044af52bb8116023c044926724fe295c30685c108ba11fc2428a03144a158428d52b98ed617a295bc76b07654ad63cd83550e314ace23f85990b7d4ac63128654a55f040c334820d210d4ab63cc857f0ce54aae37d861f0f21113639d86a90d4e0154226848ea54f184c951c5990b79208e200878c89ff121435541d5825213fc53181d514ae4a8c4af92a713764a3c1acc82306b24272953c61707fe4a9c51d92a98e8e0fa2953c74d0116023c91b858d10e60d644558861070e1dcc2da82690d3a11743568a6ca54b1dac0b483b2a547075452b8129029a436451d481f85c6426a0eac4ff14c6182c09481d50b121cc42cd8a3b0b66217440f928f13764a761ff83e98f321e320eac4ff14c6182c09483e90c0a180c94d8a6d0e8a1e640ea878ca5371bd494e43e98c1618d4525929b1376103c4f2879d2162022c04687490e8e257c51d835f0b160fa42d9886110454a8637b8a6d253f1a0c376529d8a06289294dc60b07fe06fc1f8873306e21e344c7879d252b104c4f2528f811602341f4841906be263c207895f13ca0eec204926f8f3a08fc21c44ffa51e28ec094927b025213fc9478a3b252a436452b86530c3e4384454882110be16cc394926ea533183c2818602a4df022c046926ea52f18449465295a1b2295c2c485a10b66292c949c85f0c4a4a4a947c4ff251e166c9338a5710e2188c949c8810ca54a463b581690bc54a3e27f81290e9a186c0a6895f0eea22a44588813110a427432989bb0c3e188c52b928d837e1812944c683247f11fc35344ff89fe28ec044923f14ae4a2430f86510c1a166c30281d303963a7a945c68700614a2627f8a3b0aba1d343ba88a71162417c44287910caa1bec0a1871711ee1e6c10e89e4a47f1d34045808f0c4648fc2f952878f0a1c5a942c61b0b754a0e52b927f8c4617ca933c08b011e16242cd926689ff157409490d914ae13fc440885f0b6e117428b90af144913fe09490d914ae13fc93f5281810613ca45dc74d1175) (ReplayFast.packedGroup 6 0x28c49c4d3890eed4f0626884cb20454ef680a84d720654af64558ee714ca01a481992bd0dba29829d3c8a91026431a9c5d02d09b240ca9c4c8a910be16da36bc6d7274e0952897c4cf1e1109560318e2284a7095412987aa9ccb085c0d148ab8c9e44bc0348063115639b251cc4c91cc922ae897938b098a3b9c06b80c500ce018c73a8e791c964e242c384c90d721434733851d1ce612ac53b88ab277a121451c5389a25e4e229dfc6810d514ef636e86df14d54eee39d87350bc94ee603182caa76f1d249b34845908a22c29dad2350f614ece04788b4a72b0c94400512fa71644bc9ca93af25794ec63b39378a75f131406b80c50996408c82290490b0e143428e84ab20814e5626892bd81ae034c03490310c961d9c714512fa7524e949c584c501ae034c0628069225e4e5426b92bd1c0a40548168f790b0e066c9d6d039048e149493e52bd81d2135c26280d7018a01a40328f33202a40b40c185870a1a149c767803525794eae3cd934ca25f132c268902309a24ea49d2938b098a035c06980c5208a38542c38525225e3e0c0cd903924fa091a897cee7098a134406b80c5271641142c385271dbe038428e90410a7a023c0338fb700ca3cfc02c81832756128489753aba73e29da9d4c6d7274f134478644f790260e1a255c4450a7a035c06986af0c9619242e285eb09ee12aa36bc0691e091b4e36b87350da54e9603493a0a747077c3c653a19ff21344805539fa15a1dda9cec77727371eb4854539983063ba29b2c76726c94e5e3a68790a727140c376538ba72613649c59394a25f0e84192912ea72b01a48195393a7164e4603180691cd94e3e3cd90b0a71b02b4298538b899e13349c4c0631cf54e1e8b5877689ef20e427b538590260e0298cd3190eed4e0e0bf86549c43034c062817d048e3882917c3cb26e500160078005245d4dc61ff93709c4301940318e20a703101486448378f6220dc252537f825a16da9bec3df227d3bbe03480631cfa1af47364ee79dce3bba714c0d701a601a4032864b1c5219229bdc06700ca018c7258f1f03063d8a9bcc06900ca16642f24eef9dde0f6c0338fb500ca3cf49bb8eef01a603149bc82471f02060c1e583a111b14de61ef8eeea6ef018c73c504d843a3e02777d0091dcf035c069806900ca192c32487631c5316842f24e219dce3bbc710806500c605fc7144eef80ca3b9c0318e389dcf3bbc0c181851dcd3bbe77781811e293dce0c18f72a073034c0628405048d3ef681c8fbb1f5e1ad47de5039a09a40dc35b9038a09b1ae435e904ca6eb01a47fd5139a272230a9b9c06700ca0eba92bc40b24ad4dc630881bf03dd4dbe4098382a6db27dc471821d13814dae3c6861b26d3187424753678812418a7b7c3f908753966034806500c63ca472c81831edd4d9603480670d021b528d0c75b234243d285bc58b21ea194c40a887ea16b162c9b190b721694d8e09691cea6c31ba437586cea6bf0c6c41f479f8f3e0a7a9aec24b064e0a7a9add28502a145f602180f50109212e84884bc8fdb156425e47c58a461f0e225850a836304340d845fd8bfa445216ac4f90e0221ec42541af87ce0bc416a81af000600343e242d58fda1fac8be87c305aa001404d535987fe418a3e2c3190f894d5e2d1935588b21d020c6c18d02e94d4e33492c70ad94d4620581f10ce2045c88a534fa4ca4d2292fc3f924bd090e03280630486068a9a6c3f90f194d2e2cc92fd8ed61d028ddc4ef237613ca391c59d09211c86390872325f94d2630b866e877f0efc94a4a038d06479450186eca68f140c29753458d021a9a47bc6a90d4e015447b53438d060b7437753418ed6177a99fc78309fa14b299ec36f027a0e5a99dc03120ae04ec2de53398c4617ba99bc40b015a0c4299ac0a30a594cce23884830061469e00b91a6a3df025c04a91eea663204c1c2532f9206024404a834b05060c3a984c08305a1240e4819309120d4cb640a85cca657025c04a87350de54ca649b8097012a4794993c6f714e94c9604b80930c22181a481c41912054c1630a9304a647090c21f5315812e02548f280910052005498a472b8e56218c2d85321812e02548f2531f8c361014989531d8c3a14b2510c6f914414c6e3818718a63322a4409909ca62f4c2c48c53158a5e14b42b98492a6271d1c93e530b812e0254985531187064c3e40c88b30ee94c3693d8654a6171bd48f2892aa613025c04a86f723ca26da983c8a91026457a982c097012215e42964a21812e025437b8a20a60716342d95301812e024c30692f4a5ff163409692fd8b664bee1c192f990322192909c091004a0054049921303d54bde048809506214bd62cd8608a5df101c97752f38f261df2974c40325d148c601a853d24614ba6048809525e1240e97489029443479451052f186960c42977c2830625208e3a48822a5db218c4589058a5d3025c04a86f725d14bae31185f0a5d347944c552e78122024c30b823903e11df63b1877ca5cb013c05742fb90260bec1c3426384c609943a052e390e2220432a52e18816292a96fc08f0a7e20d296ec325040e4522180c5d708a6130a07cc0f9060202ba96dc10325b3083406f52d78ab2130296ac32b05fa4b4e12c82eaa5a3011c04252cf88ce408a966cd890dee2e42963c065258d4a362d0928ca597415416552c9a592))) (q (q (ReplayFast.packedGroup 6 0x111c3a38745278e282c6fc444780d2131406b91f72715088e11180691ef10fae10193948447088c496439f8c1e14b2190c75110ce172a128c1fb01d21eda111c1fd2722095426280d7018a088c2c3825106420e7c1f5861d0a1a0614074803700d201643c691fb0e1e111c26b80710f621ecc8a590211d723b4c764831b0a3a48d47664447830a00dc7688fe3204245cc41343eb82521e1c0fa439f81ae0314262858700d2149c28f85291c0a0614074803700d201643c691fb0e1e406c193839f09ae40449da8070873f0c9c0c280e900d201648158fe3246a474a190c06900ce3eb2128d197098a035c06282230b0e14349c88255030a03a401b806904a2135c1908ed084a3465c26280d7018a088c2c3850d272209540c280e9006e01a403382511d4e0c86960902084a3465c26280d7018a088c2c3850d272209540c280e9006e01a403887b10f661f948a5902106423b2428e8250864301a419083e307d645c4749432181aa019c031802105d6429417f82ca84a30614074803700d2019402c80710f621ecc3ea9125229640847438ecd1d5e042c44c889d06420944894839f25be164c22391a0a32f035c06284c50446161c9c880692077149c9de501ba036135c81d512f80ce4ee2111d39104aa061407480370446465c3f942238c9e4e4412a818501d2088a128c08d04a21e82810c0e301393c163b583b89cef4b1c5264e6b8c364a8a48fc0230026184c48f4e698e6e16f2422c73b0b8113763b8884509b9398e30c85990b8128e603480631472398c73584d31cdd28e651c8e69098e39da716c06900ce1d9c36a4e2b80ca018c71584c71c5928e62668a389417131450547b783061edc038409f85ea027a452c7990cdd10c6218920690cb092c14e48198f5a1dda400c86510320e1a3e5c6070bda2902255c73f0e7217a212ac2550c2e12ac12a84c501ae031430e85868957095426280690046004c89786d7272240b426a90150b724da212ac92d00ca095440084d11e7e1314255902104aa229440084cb09a23c149e4861f258e3c347f593a30f9641dc0c18f829e0b019c7db480180d2019c7d6806900ca3ccc81080691fc212ac8108255114a187c034880103063c147028f79274641da400c31b04aa03ac255820510011f2e2a18059040a172446380eb063620d43e587b1000601c2452c4c501ae03142c3850d00ce019402c935f09a24f047f58fb71e7e147429380eb0636081482088a51dbd4d7e26280d7018a161c286806900ce019402c8fe11e663eb49de80eb040a0c6c28e852720523b3c452d2df006a1ef404e4255a04212ac12a84c501ae03142c3806900ce019403180591caa39b47178e4b0a86081473d84c90d72399c28e85271ce6387445280e526bd0956255806900c639b40328e2f0b92019c7258da50c3e09549d192c71cf61ae452486d30e1e1e329d1c78503be19b2810c0632042388c81093a8a25f01a412a912f1e0940862559021125a01a49d193a10f0a187c96384c501ae0314034806700ca0afc0ef866d0b0e1c4c36993b309a23edc79f904b0b921af452453b380d2019c03293bd0a3a3e5c7bc8f331f5a40d48148547064e4eca9d1c06900c61c4c736806700d21b4c30f92c700ca018c7178e4b1dde17245245365899e4012810d02112591b5e32f86d6a04340843c091faa0431314034878d278e4f349e08e04925b1b5c32f93a28daf01a403190a11cf5197e26784d1208912ae26286d70956197c9b284cf0996134449693cb208a131426784cb125a4f24268879900d21e340ef93a100ce019415f8f9d1f063edc79f803901d2060c03887b1224a1c4c82586bd26b924b649690210cba40729e5c6d70956197c9b293cb03be134403380651f063edc79f8feb01d2060c0fd93cea797131426583e927934f1c6fe53658dae12ac32f8799279201a4262902d1c0a135480a892d26c94f26255865f279201a403380650cc23fe47998fad1ef203a40c181fb20664f2c7f093cf863620029e5c069057e3e5c01c806900ce3eb403887b1224a1c4c81a86b726b94f260349030a74701a49c5465f89561b5c03480630cbe39b403184c51b4a39d42638e67125a1e649b2d3a30ce524b601180130b72247e30a848e8cbf018c72e84ab0dae4ddc9e4806900c639b49c480630cba197c2628da5279e38740118013092239ec32e865f27a20e3c205806700c6392c0348e6d0d72197432f93d10cc238fc071808900ca38bc0fd891f27961c4c3698e7d057e24b44ae83270a8a391413588b6923f019c0318e4b00d239b435c80e30112019471781fb01aa008418d891f05e2394c1ff82ea923f0164496913d26ca247a9e8c0631b4a1e329e7c01325c21e329e6c0631b494f2e0318e54a79315e425553c78046004c3a387450925247e24e891ea78b06fc987c37107e1282e9648a0b08ca28d295ec8db11574c3c84e44aba57a22ac25586bf899e134435f93af14c11afe03386bf1f6d12ae25588ab1dce299403193c514c21b7473d53c581ae034c9d8864b26ed1afe7738a650d7e1af49e1c7712493492445344aba57a018c9e184ab2713399c2648e7a895722ac7738a651462018c9e18e79257a131403480230026117424784ab21424e22255c50d00c61474739806700c6392c73d84ab0d7229829e1c8ab1dce299495e84cb09a2) (ReplayFast.packedGroup 6 0x4b7e2bc879925bd498e30a879924c54d7622c844b0d4d4d4639d87350bbd4d2e23d9344a68f1dd445488130a83217c2a050bfa0a642fc8e75315a2c21dda985c7610d9d352631186251a914b7e1a7871ca5bb13dc45452c58b1a4ce2960c5b10b96131c329528d80620de43edc5a50e81197e32f87daa45316349149236a46b4ce4914d0bf0b61481e3158d6ca3fb03cc3e351f790de21fa3cbc7430f2d474e06c8246a197491c865915ea393103c657519786960c528c8c1530b9944a6201927ca227015429850a1a74e4162844c20901bd1f561a887d4a0ef1ae43ee5063850e1aaa4a2c0d51289418614386aca0770a1c3544801900216da817c0d513e140ae04181a2869b0d3418a4541a1c616ca16ac54105a9408630b9350835f0c740d7501b8512472245cc0e5117120c602f92dc90070394401409f8ea220c201fc03f013d40669e093bca027183c9a347e98e8e4d2a088c1110fd117de2c885f6a0231e648c841f9830a07e2456c0ef115913ee29e84fa914700d44514e538c22394a715c60d1c551b5e10886d694f3102453c4327a54e0c9a7f1c03d20413cc630e938c9ddf185498a418d84160632531c40114c53b2619a92c49d731844946489d80ba2272449c0e11125231e1b588c6824b08440924e938df24c2a1dfc141077d0cc619890609d0f013414b4e7d9c9626d2739c2c50e35394e0df86069c97022c04692469c8b156c71ac33301bd38ae0df87f69c3b0dc41d8492d8ec24302463c3fb07dd23160758004908f1cfc1da479f86d60fec1f84005800a1e7a418c58b0b9d20ae30985bc8cbf197c85047db9cf6197e32f938a8f5f35842348d468bfb00d43d745d58baa444a092c1250bf905763ed815c8fef166c30247f18d1a00c23eec74d27851f5e22491da8fab1e6c38e47af81c24222300c1250c02445236bc5530bfe192235fc68f0a021bb2332c61708160fa2319c115074a48a224fc2570561088e171830c81ab019411180d5093e134479f449f80ca018c717449d8c3a07d2223c0651c56132c2678f30886718642e0442d8b1a16c2191c43311610a6e3d7879084ab1c0c369424381c61fc20afd3c70fa9035611186d704460a6c12a80d502be13447c1864f006e09420afc29b0446035412a81810cc24b1c0af88e90b9210b20afc25502520a6c1218661258e085c327822301aa0604268810b0fee10b410285430b92111c19188c713a21f7c41587770c6622cc419842908261054075815e885b088c268904886471724191429b84aa03540c082230fee0a6c216861f0b924b1c19188e8885b088c14d80d504aa06043fb812900ca018c77388f9034610b436b8ee7098a132c9e484d1099e035c06280670b0e18743c68fb7275e1c3c53b86bd209510b621689e707fe26f420683c913210a6e111829b093a1afc06a449d8c3e17249638a428537131406b80c5125a161c286822301aa132c9e4825503021344267812900ce01643bb88b1110a4f047db8eb90faa410476f853d088a0a6c32d432780ca01a42f380d701a60c9a219c8850cb50c9e4f2864886470f7c52640d584aa042c1118129098a019403180d5064638fc0d181fb064e14dc24f849d0a7a39d447a88e902b639cc9d887d71d72239c8a58e6708c6010447290210a3e3872193c0d500c6095409480650646068c71f80671c96088c1d088c503f6018c6d2810b098a0164193912b01e2038c73a84331c390c9e03380631c960c6c1938e551cfa1c4c496432384461b5c26280d7018a095411180d50646161c286806700c6392c08587f70cca387401e88310fae1f748a5911d013a039472a87131cfa3bbc15f935d1c8920c60318067244e392a3e5c885106119960318da5098a10ce3ea93888647018c33092c71cf2172411c88e881ab018c6d287f70446095409484c501a603140be817f1c7e035473384c71cea0c8c12386670cca19842e192c71cf217245168463025a283c9b3894e864710cc216823f01ae0314831858681ab018c12a817f1c7e05f46d287f7098a034c062802300260354123903908664daa06ac4c5123e088c0318255025205f40bf8e3f0f9639d406a80631b4a0fa206ac53700c6042c06a80590042078c0e7840b07fe387471a82eb01ce07fc1918e528f97018c6d28eb91ce6211c48f866120ee4b1c73c85c9039e1f2c71a484781ae034c062884690cf01947954847a75a161a413c3a113011f0642384f8853700f4044810b03f6408407187c10f7a1f643d18835053605623fbc063274a39723eac0d7018a004c293858725c21e6448f878c84eb1fdc13a4447840a17240ad4223a72201a49d082232722095403484471fc213143ea93c7044609549c8882700d2131406b80c50026219c9c5858725c241da413ce8702521314034938b1d9e3ae40c080eb01ae0314034806700b23eb4814831b104e1ec43d9914b23fa3a4c8184eb98046004c28e906d13ca123a749c20525bd3a1e03480651e651f569c880692779111e3ea84469417282c26a84d7205d282e80984d92031111e0348129098a035c06280230026111c9c593bd0b0e123c24886650b7a1cec44cc2bf0d51111e034938b0c3a111c8fd8579207205f4034806700ca3ccc7678fad01c20faa223c069088e219e81d938a8fab01a470247b789ae37e2223c4c5018a01a400980af0816)) (q (ReplayFast.packedGroup 6 0x33a466c949b197d2ec65dd8bb117722ecc5da86232935408693280df014240825d0c5a90c092e565ca84191741418e20582e320c606fc1f95063a0c60b8c20580ad050e0c4aa94c0a10621418e17186830de61bbc2aa90630a15549e2ab84f0aa4b1d9c3685523895a13c2a90c5e52406177aa8fc0d5121d54760df8608aa371cdc2dd42c784d20b1aa8cc45b28b9545e22484beaa2b0b3c96882c8a9df1d5ca7755138afe13c2859c62b216554461e7911eaa1f055c7955349842e187c9a4550da9ba0e4aa85c5a326ae116aa84c58d0b16336a859c591216553fe23494feaa0f00540a8945aaa0b3b8417a8f9ea2cb1d5c8b28790aa071d8440251678eae18ac2c891670f215406065864ca9ff119c67e54fd8dee2e12a7dc61b0b7953e6350842ca2d7085c8b554f78dea2d92a7ac6f517a953ce2ce9448a9e31d9c3a087f18d161fc28d5c479235552063469480a9df20542c8862b0b9a054c1dc54ed8b1a53ae3159412a2cb45942e654e98b1a504e4548871282617c2a51c8a9114e22c442f8815110a528aa73c0f10f8d45763cd88b1110a195410b915ca9cb217c9f154e38786456aa70c5752211456e3cd915aa65b4cb445354df837e0fc2a6ec279051200c2a6dc769055a1a2c25786d4910f0d743ac8886a9b30f6488f547f8ed651fa57bc62315ed535e04184eea9ab0a241cb54018ea65002a69c3570b061c6a2dad2f90b6950f62c8943d0be1534642f91cea99f104c627449d81521272a66c1ad03dd472e02891caa99719dc44f54c98c364842a63c3d50ef553161ef877aa35b188c8d64ae98c461894574544d8c465132a61c4670859530607e81f4a97f11e4a1d543da87a1732a4cd49921ad4bd630d81bf25e952f60df9464a977188432a54b98e3e0b0427654b78fce130a97dc12d25f552d60d69228a96707bc0f894b180960542400c12d100152be1ae92fea95b04b49fb54ab8196192a920c751248152a606d8586a94f04840bb54a58b4612b422d54a3a39e4e0c2e653e3910222fc9f154a18b461d02a4fc74d247a21cc97581ad0f3d527610e8654852b052414a8396a5274a4c854549b88c61584868842ca93321cc430842ca7c71d5c31293e2a92f51dca4ac04f03e5524e308903ea9231174216548fa6661a9aa46c7551a1d522e0968386a913187481f548788c642a2a42c55d0c3e194aa41c12d2605520615486d4a8ff0f24882547d896a4f0aa3dc3d9035551e610e8428a15b42b43ba547783de07cc07b80aea68f0064017848e83a34d1c1ff874527561e6c0e8915ca5d716349755475851a1ab2a39c5530c9551c606a88e2a8df018c03281a8a8db024c00e9462a8d741147c18651209151a6a2e83eea3ef12ec36945f38ca647dc2f953eb8c364faa5f1c6250c462f8a21cc439057e10eaa33c21703e951961ff83f0a8c70fc41f9809528b95186049809507e5517e06180cd048e484aa2ec37706f200c2a2dc093012207ca7afcf5f084e3e42a2cc24703e1515e0f781f301ee091aa2ac7510ea6311aa29c3ef0dce1d02a28c74d262144ee02e913aa89f1584329543b8c3650ea876c5890e5243b2a26c62519b5212e34386811095512e3159396a8931b5436885590975511e3a29358a88b18943ee544388fe4d12876d0ed0b8151060d685f4a46b163491a543f905a10a2a1ec86b10e543f687e8386a877050c2e145f7835a17daa1cc4850d4d4eb631193aca86f314c2098ce8a86b18ac3118d6ea867186405484870a6150c61ae9310a85f1d1c30c93aaa1d70874875542d8c321214512542b86e21fa2a14c62b1ad5509e39e83eea84b45ac3ba54238c1a166c2dd89e52843112ca0fc0530921507609490c6a8371a1c13d86a8a833166c30685baa5bb1dd413492dca82f0154a0ac0510b81504e0d683f0a8231d0c1b887650e81503e1b883f6a7cf0cdc9f351038c3a440a9dad3b50ee1503609685b2a817185c33453e38f224f8c329540988ce16c2a03c34f2021501602a8492a80718749d5540186ba227c87d53ff8aea3cc29fec12d0e414fee1a79336a7f31cb439786cea7ef4bec2db53f58c4a1e4243ec87d114d4fce1ae875d0f554fc61ab871ea5171ab4354848925154fbe66a92c18dee2d0a8bcd1790e3d21b6442886d10c61d5c2c5862525814fb63b190e4a7d70ffc81f53e984e24ef69de9058a2c30d748b087748cdf15e433753e7842e10a28c7c357231d4f962ba8716a7c715749f0c6fb0e2d4f2e3a793caa7bf15749eec6fb0e394f6e13893d986ba0e029aac45726a94f5e3c98716a7ab4efc9e9c6d305661c6a9e8c55501bd4d1e1fc930e8e431c849a353cf8a92155438e53cd8b52071c30253cb8db21dca871d0e30b694f261a7871ea1b7189486d53c788d242a29e1c7670d9d4f06274804909e1418e2259062a77b0d748b053b9a0ae16ea9dac8a910e2414a8cbc403232d4ece96e8774a763025c82b85bb0b7a112c09d8030a1fb43f43bb53a78c324e9a9d7c62b0bdd42ae32a90ab0ee14eb63128d64a75318642439276a74f12142dd53a581aa281a9d1c0d513811f2e3e58428a74306b49235391815a102c9388776870b0d741c252c38e864b0a9c6c5a3006120be4178774a71704b48855389869e0c529b5c22901bd49c630e88a91162217c4429270a6d315e49b3c7990e2d4d7e43b88c30f21) (q (ReplayFast.packedGroup 6 0x1aa4abcc73d0e6a0ecaabbc2a704cd522e1048246a4bb186c92e4ef186aa310c07b86830d4e1aa423b848b04f63bc462ccc59242f4e8c06a91d1881e267262cd30117e5310e07b959297c3004c011848e9797103c55248018ed605a42f24439a77e1a0415680f9051a474210ad5330c1218fc10880de81f31da436a40f78e8a0ffcae186830d4e1aa4146827b01ee186c23b93ab2bb603e45f94111928a4e9406a93bd12e903e6a8f80d50df227b207bc7452b861a0c354828d04d21a9c22e844d11ee123cabc929f0de6112437d8111015e460c07c80f50e3e1e0c3cd951d01ee310c32f8371100103de3a2868311ee1aa41468111015e1a9c37980f901ea03dc10a83c906e20b3c0d483ad242d08563a295c30d0623dc354828d0222113435391830de603e438f87832a3a1e6c134929f0df63162088c7452b861a0c47b86f3253e0ccc38286fb0d4e1aa4146848f0892008c0149579089a429c134845d07fe10e4088878d2b3e547438782152bae50d4a3b81b707da091c07e865f18862006a508aeb15b62f844008d0695d7438414d88a915d22f2c57592319026522a621d05507c20b3a10ac3ff26d607c40db80df021301fc0844111ab861bcc21c848f0892008c85387830c220854a1a8c4306e2528432181112aba1c7c0638105020205d47118ae92b0a0a6c6294111857e0442621d05507c20444aae871f02020b3a088c3e306ae0b0489681b703d608341058f2b1ff240247808e5d1e9e06042e48110842b1844ae186f30872123c2248023005211749b59583042a0dc4a5092170c86402cabb80df06ae01fc91883ad035108563c19055042a557403f82ce842b18441ab912d036e07ac0948c4321c20a6c454861f10be08542db816715d5560e30895c3087209a41e48c5988ba310c870829b1152217cac1841318b2188c59086f91865560e5d893bd2b0510e61ff879b06aa557411d8438a1b740bc06a936d13ee436c4f955db8c36516c0a1945ea3a703248e955d984124452aebc1f503e2045c8b6543580a605426bdc37522293526a1a8d491af557562b5933eaba7031406b8586aba300c40dd9462ab9f168c22d55cd82c6049aae5c371220952863b594a0ab93050c11c866d03d604942de55c787ba1b5c2f355bd881207d40f881392b795716383832b0e39073e0e7866cab870ffc5f555c182862792adfc7030ddd3bc6ac491b31eee096477847db8ece1f6aadec09300615696ad286850d5156ee34193bf0e06562437795b98662568aadbc093012a0fd2adac78503e948a666c922919d156ce7e38fdb05e23b12a2cc0c3019a51629ccc097273156c636b83f09f1b1e1438c4ea39d463efc75d82f31f213a8e75182ef05ea3ac2751cea305e23e32ad7c413081e2c62ad6d44d25f956ae2a6864aab5340bc06a842d13e9569e0a08246ab4b102435486ad0e7a0a5424755a38da654948464ba1837a2e8297ec5a125f947dea9291f686570cac19786eeab431a0c9df870325aa1bbaacfc6830e8a567c3c6871111ee4a7aacfc3ff2b27564c927559d86560baaa54c0c72951566e1078174ab330154353559786d60e52acac20f023a05caac9c68311ee5622471ce2311c54e6622580309de303741754e239ea23bc49cc8e22a86f042c0ad51b38d061bbc37987051eef4d742854f519ea238bc0c28f169ea305fc0c08e3e9e073ddc7338fdf1e0646cc7a84c59987e10b4627445788ae142a621cc53286e104c62c86231885546639f873d2a3156460328030aa03031ca80558f8282069aac6c5570979225e7c18e7b1fd63cfc44b8fb6ab1706d40f7820b024d5626341929f0de60964ab3558786d24bf288dd11b075d56167c084271fd1560e60b8623183156067148030aaff1324736557da0121e3c806557b83721812abcc703253d557638f955d0e3155de0db822902ca0852a95c29b21c22f2c983952a98e31da4a268740981b30346385081a10216daabac40f17fd32e665c840f2a5555ceab3929eaae333642078c98aadf0ed4ab6c1210e813e567ed8f9505de3f1aab5c76b0fb555a6354873d0725559e379870705d55596354873d0d0a1a1c1cb9563827200c2ab0c36d06de00c2a26c3732899460e0279182aabf1684a99555d8a9e161aa26c37500612f2e5f18bca9973513465c555b8f221d54aacccb11ad3103c67a429b8e9a0a6a638cc710832307a6a4c6251ad12bae6a48aeaaaaf06e411481eea4633b147ed90011f4a3fe472e80e50d7248c2aaac4e31ff1554e0da8133045207aaaa8c4710e8a01a4261933329371dac2d283750e814cee2c8862b21e92fce30d933a97d7185c1f44be197b62fdc5f08bf317a22faca4d4c5398a633baaa7c61f0fb93c16324864304263c12882c76b22095536056931caa9705041cc5549a6821dacaa3c73f076154ae63c862b18ed301620784131809314e629952a97d72fcc3158bea95e33f6c2138f7095d7352c3158d5095d32ba4578862b15d555163b68740aa87319420c8c12981b104c2078c0caa8318440dc8608a57305c495c4c5399d2188c6774c4398a630ec6218c2d29363162a9fc617258554f608c811b0e8154ee09690daaa73032c06d8246aa6f0834325536b846a4daaa9ac61d0a5d54ce3088602aa63091c0f549b1936218944d5552fa60e45a2a96d489207e1844285552b999a) (ReplayFast.packedGroup 6 0x248e0338063059e23261a7892301aa27dc034806309e215d437c8a1688230e7452186891c590e764648a61073a03e44c2439d873a171406b80d30c960e841ce89d9082248ba4ecc06900ce3e8c2e48fa6919324b4532875113b203543b989f71152217c4648a5d0d0654d2464c92d14ca1d444ec88c9130a390c4aa835d00ce018c8a8826904e20b2c1a789229c870e74464898502ae23b4033806307a60b34145828314ba1bdc49149d9873a23244c2815711da24b4532806700c61b6452e89d912aa0a2c1e982cc93b323244c2892d14ca1b744fb86d914ba27642e2875106ba1dd445488a710be551433a87aa93b3162c2c88a312a222942464c92d14ca1714033806501aa27dc82e88a910be232436c8a5d2a8a1cf439a83b891934dcc4968a65079223b482e88a910be204c1e183bd12aa03544fb80c501a6091c1ce85c500ce0194031886721fa0e0c134835b05960ee41a78735124655141388a5c90cf06040bf8e428c8b0d7c3d54411873a0f641e188ed02ae26121cec06900ca3ccc433839d07a625541e4898507b22764496817d1e3e29943a8806500c638bc8b0824b0072104490c8f3e873b219c1ce83cf077a3ca21cec06500c624b453288ed1c5e171478f8867073a3c5c0748f5101aa1d44464895520ba4c449d988a70e5200e440a80750b9a1ed4998439d80ca018c71788ed01aa232406b80d3018a091c21283cf078610bc4aa89851e4e0e7419280eb226e3ba40968037146201d44f287b50c8a3cf4998c543106144de10b812903ba061c74487e1226e4cc2aa9c06500c6050c0d34f1f80ca019c78f4fad8c1a1e32496c06700ca24b478f8ee70c3e4b1c521892d00d2019c2e48fac925b24b48788984925b24b4773861f00d24b1c52185c902ae23b41ef8ff8a45f104c4ec492da45e261449683db1e5327642098984925b01a40328f2f1e521ae45308413125a2762aa5c79b06a21c62aa2ca432a6b1a9c22e847f215228c207cc06900ce01943b480f90e7a0ee2a95c3fd2495547692882e3284d544623f9418a8b31e143888314a4df05fc937543f815a54d2a1cc4092a9550de2009510a7e31844a8e51ab8c3246aa14ac4090529088e1fe8222807f039401f4ba18c222e8297dc3fb2b2d063608a818ca257017489543b58ed655bc1da94a12b2149be0fd943685f70be417d943ea4534d8c1af92faa42f102ca9f5159808a0212536c40714d9436e353941b266542160829158a0330cbc96d4fe9810605a40d34f119e0239740c08f2a9097013c02981ea82131d140848409051655a435483cf07a60ef439d873d0e6a1a145f58295072e04a409c814d10965694a90861d11c6436cab248e381260244a2c410981ee0424088c40b015a0a1c9c4410981ee1d1408495c324de485c07b861d021215e498287990e3e0d5c3cc86690ce608b4843410981ee554c30e941b0212121471386ad0d4e09a439d873d0e6a170409d81210062019445d81108243024404b852e8213042407b926f2aa6048400f806300ca03140698151048e03544714121824247fa68fc093012e182265cd0191cce55fc73d41218d060482621c16f0bca56342f14121a83603dcaa9926f021211d4ac0861d024216a40de85030c112bae0b783b492bf412481884d11cf122ee1d982b50771048657586a9283603dc45d81092b76562428e84fd28da0bac37786fb024106bea26956a82430f7407b851d2836554c93784752b0218743a292290c8606bc090811f0e8255141d4900b201240147fc84cd197106bea0d80f70c3a49bc23a95532b02147491483dd12be1aa40128c43289a06bc84281f30f0a1c7c15f9582835f147427a8269004a117409381af018e4b4432f952b1a32341c91a8d1e835f190c28e895f04d2037c1ab8f110e3e06bc3c28fe9287148a601285a5245204540b6945701be1e149f8522987ba17943b58c4387c20ac47a78fc71e56201c7d24aeba83603dcaa988bb24de042423a9581022e04740da81ad0d5209a4012845d2b76562427a851d09fa0f74ae3946d05d6037c37783570df61c7c3c28c4315d648a4ad4c40f1901560601894350126024406180cd2a614c960498097019a10f499253c3858a197a384c2b7076912e625c8709278550e6a958d48821303dc34194390211554e2449474821303dc45d941b0d061a9c354848904d256244af851d09fa51b4084811129830f249b94109812e4e64aa980df26d60d5c084546d868e1c1c38d526f8c3a3dde3a2938e917703dc30e941b0d061a9c24484751eee22ec2818e532a3a1cdc2d495809fd318744af851d2bae066432f48bb81ee1a0c353848908ea3ddc242845d28363fa49d288bb2b513fa623a84891fa70ffcae84f7787fe51b27acd45d006204cc0dd85a52b9903de24b80f69de31da415694489dbb03d40574e278d0a11dc3534c59880a49ba0d7cedd1fa63fa47ac80e5035d0856308821498871c7c32f8783010a45f4a6040f781ee47fa2b8c18502fe389a07bcc4308ee5784aef8ef10f321c7c2b887190e8a186c9c780f728361a0cab38c591eed577e62195e10c363bc407b941b2bbe1e1438c871f0d06559cae993b0abbf03dc3a28c430c364e3caed95deabc3122ca3a55df8d061a9c3548477091609ec90b8bf2abbb07ac0bd81a0ab3f1a1c13d82a706e6099aac1c3af0566))))) (q (q (q (ReplayFast.packedGroup 6 0x1aac52342c792de0554010882901aa0b1c4e589d5137a1d2c3ba88b1110a22a4438885f0e721cdc03280631482260c4fa835d262204a40d1802100d2018c10b925d125a261e85489870cb5275630f92c69397188c47542c782aa25bc4de874b004220a43ba88b310661dbc001806700c605f410e8429066e0f847108129058e4eca4dec76b12ad236e20688da936301a403285e7130125be4b78154934f103c4cbd297135525be20987370c3e4a5c4b7840f12d125be39b861f252e1dac20789b09053055430f802100d2019431285e7129d05560aa94c1105125763ba88b1110a229c40a88a910e2164492090530ca617340458535227520a6010874b0eea22c444280d502aa01940318829128a25d41ae93110252399432a493f916620cc4588885043e196446fc0f30851231608585950b9920a6010874b10521cdc0aa87751162221492e88a910be01a403188df118a25f246fc0210e9620a43ba88b1110a22a442f806900c62314010874b1052237c39b81550eea497445488710e7224b620689a707fe0fc40d681bf22de28ba46fc82902aa0084001874b0e6e237c92e89ca91bf4e8c3ba88b1110a22a442f806900c6231685489870ca520a6001873901ae034c03480651052231446f896f0bce192420c94bd132d237e41480d30006231439c80d700d2019420985e7081e1924a5e8968918b1d2c3ba88a910e2204c39c8737129e27444c08a51145a10344d583ff07e206b40df90d7148120a606b80d30ed6192c72641558042000c3a580d701a60314034806700c6091c41480d502aa237c3b589d10c96231246fc1550042000c41480c501a6091c3b7806707c2396446f87671ee208744f189f71f49237e4e88413130105560018829018a034c123876f01ae019403185c50c9605541f08f2d1ee6397a0aac5c501ae034c325876914d60e6c4148003018a091c010874b0e6a1ce439b80690eea22c44428155127e287410e895d1ef5055601087751152208414d83290df6035406b80d30b8a192c034806700c623140aa861b13aa1814a5e81ad132e1bbc1699246918b0a6c194821d1eca3dec720882f0a8a27dc46248298042000c39b80d701a6237c209840f11b2236c3b588e90c9626f494b88ea800724b40014155a0ba22c444288a7102a22a44098591248219542e6815502fe427441449bd8e961cd43ba829b11521bec43890530fdf13d437640039e3e035c00180d30c96288c4de802100ca018c00f801302a23c2c79e8e790302239c4748a6b0ed21fba78fc0d70006034c3258a2307b24022726c06900ce3ed481889f714921da4721c98114e3019c0328fb507423cf2535c06900ce0194031801f002605447da8f3d1cf240c4785818113ee23d23f7c76f0eda1abc212874b0eea162c45488a71162528c42f905f102a221443690a9272e172c3298655088207f42a280f104421fbc2534a658c2242c2530d17700f1044e089810b0b65294606a89f3221e283c528941d0b7d294606a89f308fe2942472c8e508fe1bd44784a5d88fe283c528c6f5148d290e3128020944700843128003137a288c528898112ae187c010874b0e6e1dd4454881326e60f144aa929713624274094812d148529464ab861f0e6e106494b89b0948727945164a318b16172a511c0210006253c06b80d300d20194325862514463cd451888d302ae4dd41e189389463019c0348faf00ca3cd47fd83a1078a24e2511c0210006253c31280d701a6192c4de806712ba3ed250ec021129e1894033806501ae034c3258f2100c6393446981830ca92576034806713ee25743698a178df60a6a4fbc6bd20ed27661d0932d20b901ce074822122a601ca4dec003125a416c5268a3d0042035c069864b11da25e62c5806900ce01940318fb51e7a40c44bc88bf1186217c442886d0b62194c503898788ba26162ae84ea92f31d2c3c883a10d7a26443b48a7692af008431286231481255631288e8928f18944f9492d8e5a1e6c9c048ed8c4a29321dac6251301000e00183b50ec6035c06993a523da4b1c5148649283211fc208c6f514e10ed6001876701ae034c06a83b5140247b49638a230c92506423f86f514d50ed639b8003076a23b420889278c3216ea208c003076a035420880d7018a161c4f686f9121e248e3cd83510e3d23b620887630e5a23b4011801302121242476c0d5090a18644fd86f72252243a208c76b01ae034c8f692c7064e1924094941908fe10441ae88ed143a43fc9e548ed8c1a1cb437a86f92252249a208c9790dea261a1dac0d701a64b1c3249419128a47b423f89470dea255a001c021076a1044963861f0b8a10943a5806500c623b4a1280d51cba000c79548eda58e187c3b5874b07b223643ba841911b60fe48ae48c9842e5092208c021076a4b1c30f874b00ca018c00f801302fa05443ba916b1c450ed606b80d3258e19243b587630e7201940318411119223e471183b52072537a464c06500c608dc0d1441180ca018c00f801302a208dc1ec81a8800703a40fd82210fe61ed43ec80730006056a1dac991083226f21cec62329d100864648985073a290c3b5892d14ca1044530874f00d2019c0328013003a00849dd85e526f21cc439f85a114620ed452883c9077a23b49c589549193019c031892311920b2c91783cf12aa09a449693bd14c9) (ReplayFast.packedGroup 6 0x16947208b6d07822c2c48a8919010628bc5a0835507b20b3c1688269045e2da436c8b6b055a4ef458f422f86aa020c1ec82d1059e4d1495a822f1c3b0cd424f4a2f94b20f04585816316c639045b685a5010641744548813122a24641e48a2f16d21b645b58769055a0b34134915f1c3a2cba517c3c90d4e51d4a0d873d0e6a1a140188161076508be04183c906aa1e6c95a871f059e08bc19a856f21f116967208b6d0b4a2dac36c8b6908fe2d8422e8163119a2d8a464c7ad20b916961e08b0b0b4a39045b688c9163e11fc5b4869d277923262d2846f0902245448c8769055a51344648b6502c62d8c7208b6d29de229c82e48c988de120448c8915289a1da43a3859b1485169622e8b6102c62d8c72088cd16d912d611b840529b1058e7208b6d02c61d9c5b586d916d21cd435482690ed62c7c3a583c122c22c2a0b1c163078239045b68b510dbe03dc5b441639c822db448a8919096a2dac36c874f16d2506c51784b1095a39340418e7716ce396446493330b4a058a464c0830d4e51d439d803102c7058c2f181a30c3e232273bc08328361e642bf9011143a45e41ab933301be16940b1863d0bc539667268a2f095a39045b684b516d61b645b4941b122a246472c9475026600c272cce4116da12d45b586d916d21d14a0d8915123239e49994e4d945e12c47208b6d096a2dac3a786d916d21d14a0d83c11616245448c8a831c9a2d840968e59266639dc73cc6832a7939de323941b1e0221d477a86a5057e554438f879b07c1399629a85649cb30f045858a831c9a2d840968e4116da4b743564e4d87822c2c7208b6d0b3211fc35685bf04d204a49d94a2f9c822db425a8b6b0db22da4a0d83c1122a24645178a831c9a2d842cc847f2bc217942df811526b528be04184ef266616945174e4d87822c2c0968e410e422db225ac689096a1c0c3674e4380aa0a5a710ce21163d390689f90f1163e0f6c7104a6b87aa0a2c53583930f0a48343544a6b8e7a1aa21e0c3c114d538862098b40826b55840188135072929c62bf936694d729645a08a5d88020f3c8ad4a5988262c7a528c3fb072d202e309857f101528be0b185e4878328bc5b68765078128be5288a2f16d529461de83690ed20ab41d84a438d121d021e0c3c10ef5290634584b70da928be36c8b6914470a2c9274a1d8afe13ca4fbc1470b7d278e2a9850a93b31cfc39c85e293a3329c20c8c549397186429849bd8d4e559c28e9592934f1da44cbc6890da125be9e787050dd908be117843492bb1424301493387f20fcc21d820921090eee1dd90f2925b100c1a8879b0875239602a9398919b4e6c870483d87fe0fc43999358904f464c2a585de8fef08240498105226118b602d91848a8b14f422284a484cb0bac13286ec89d706140c18ee48953125c49944418d061bba1e3c60d0fed0a9620282538e8e43220adc3a11f49055623c88e482171a24928405981ae034c325802102aa01640328063034e3c444aa900880b3055406b80d30c960084034806700ca01643a690e1114e056c312937720623ed479e8f0b14e20c942e389f70216080c0c0815904a60a920adc05921c222a442f874d0042055406b80d30c96253c0ad895713ca28b41e388e9025a22ac2d98589132d0f1e4f28a2d01aa27cc87088b1110a22a442f806900ca018c0d182170cb61574275845d046e16c44e88589134d056e06a806900ce019403190311f6a3cf473c8f0b053627dc2a284a90216080c0c0883d212a056a02cc15501ae034c325806500c601644a78a4d1dce255c4f28a2d07be23a40968ee91c46034c062806711d2091c09683c7104e3bda02cc02100d2019c032806300b218943ab8ee726ee40c47da8f3d1e16233401b85c70302042c47c81a3042e110451e89e514b21954440887f10e2094c829916f088a475c31644418b8e1d5c3128655110221fc42f8253215211048eb922691db06fc45ec73f07e1055606b80d30c9600840338065003e004c0aa815102fa22f431293771f6a3cf4804819b1f0223ae07481fb272922f600f801302aa054401081290006253c51688bd0e42531447648bd9dce1c84526415581ae034c325800302aa255c77388bd129e2934721874d0252019c03283b906e222ac4d548bd82aa255c06b80d30c9623ac06b80d30c964ddc77380c500ca40240a188f91e7a055c0c18991117a3e02475c7570042019c7da80651e7a01a481885c713b24ddc0a1892d030603a40fd88eb0eae0c944ae492d8042234e3ab942482ab035c069864b0b3618343028155125a4ddc4b780651e7a49740e589cb11a525be2cd941912de26f24e5c1831f0126f677393a50823443c23f8411145125be9bb87570b361834302925d00ca3cf4094929703963e040c192bc925b3b9c2cd8129129e29344cb82c786be51420aac0210c4a166ca0c80d5128e443c52e400392de000c0aa892d058d25e629d821f0f8d0b1e06b85c501a6192c7738021058e1cdc0628979147a497447c8247209925be0018155058e24b47738a4d0ed6104c4c8492d8006055416380210c3e290c73b87650ec6104c1da42c78042279c77387630d55055600182c702aa187c0108829a58e1aae31289d0858f055430f80210e961cd439b88290eea22a4409885f12de26f44ea82c70c4226c49ec8a5104d228b4216845d0d42)) (q (ReplayFast.packedGroup 6 0xa5c994897281ef1bd4513401d858e244400a80f70122009c00e8029058e56f430e8e92858f0b1c4b6809526423dcc4ad86d912c146ae20083bb265d2446048809525dd0b1e9c282c726ee0df407b93671d250b1e9c2837d01ee25b4048809303d64d9c909812907fe244416389b692231b7c37b8097122246ac749538586fa03dc0488025002a024c0a881eaa6ef18642428120a62711fc90840f7819a030c07b8247080a4ba49bb80251d261874989950681ef4ddc98280f7270a4ca474991f1812202548f85329802a009c994538581ee4ddc00a8027270a25cc14b5385a60a024404a830f1d2503de982937712da1dbc07b9011069e3a4e5108e9302c54dde9bb80cd0186091c9c0c4090e922faa9bbc401265e0eec0f0879b104528164b686df0db228129bac01d0052005404983ff28c54ca61a78296a64b025c048852ca5e3034499252bd8f061e1447152af89c616ea4f5c34f0e3126561a792af25ed25b64b68995077a0da453690f1265126564b692bb265e4bc44b6932f132a4af44f5532fa5764cba4cac96d257a10344ca52bd87aa4af2993c7390e7a1b3a4b6c96d13370d3c4b9c40b25ed25b6990896d264e24da4b6c96d07be4af24b6d37526ee484c3c283ff21de25cc207896c92e725cc20c899aa6ef4dd406680c3048e1e5499590baa6eb43a4481536f86e256da738c6b91ce14d9e2059212a6a7204c9ec53318f261c62978c99b12db104c4b649038122025496e890308064bc296ec09501260fe41f952bb812a024c1fd92baa57b4cac3bd52af8f0a4f22953c3dd242a14b284dc0190109211630c8485108a13fa0e3c031038e518a1bcc683005a0b8c1bc925123ca426c2aa81c70a151a1e343827f09fd48be2038283061945ce6d4922f1c21224e8b98892a5234ba4481525f8f021c7a917c4cf1c11486e44693850e4e1a8a150c24b054148663a987bf27b1483635187270701482e37a8ae28c770b8c188456d8ada44c411e863aa4070b8c92f51d7a7ba1e4231dc7870f0218ec06f51a38a4e12328c2c5230929460633b93f2a1f31e0438c4827a26243e43968731104e037a8bbc72f22d7025404b86f2a2c31e0438b917921f21cb4398908701be15642ef515d8e8a1d1c8c051538dea33f289bc0db0f02153484351318e5a1cc4106820b0bc518ee31d93528adb43e43c387810cda19cc31e856ca2532a8c1388afea23708dca3d4fe987923fa287fc7070e3143e6396873100ca01a42f250d7868e0aac16750c98e061c5a85cc7870f0242e280cd0190e2d42e62bf9011255e4ab2858cb01025a2ff2851c769077141de3a3840b21910b7e16f909a8feb00643fa41af835e00c280cc55b2031394e2818e52a09b0b24165808307c140e62ad855324553f8e10883f09f5b0ffc1fa838906f20542400c5991001038e3a38fac8137188c9cb403d807a038c04d86f91fc53ed630d93b89dbb010c76e4faf809a292a7d3c59925213e8e95386131f03014c2dd4f7ba152162c85c4f738d1256fa7b2c51f0096292a79ac3bd241529062bc921a907f1c0c915438b812a0ccc842418d808e063c08a906f056e0b0c0c682132406446c520838b26b506360808047031e021427282c3056e0b04837818d107e402a520c7372a8d20fe08a8a4102ea07dc2628f711f4a3f6c7fc9009064a1ae40778543107d0a8e35c83250545290608a80652a9256540b980cd01b229048058f652a923cd47d24f6584b200c42d1935b05061e7c1754f359e6a0ffc1f94a418ece520452080309e6b10d45788c1f0d723fe260fcc6f083230720f6cc1f234630720c6c11503da55240c647d183fa03c43e84f2d8a961302794c6190b853c861ed907a92cf29d449b827112cd3c7e72e81831e553c2e20281f09def098c1754ef58aa61f0a772c44f0921001635c80049c3f13843eb4571802e3b92275c4eb0ae2387a778c055006211dc7214ee9811a022c747433d849a0bbc19e4ee5805a124207fc0ff0e3d0dee017802d06f6453a73cca9d0c4a2a6273bc0fd1cb3082c1234e4d8f2a19ca720d457041607ba5b5c11d2b352da60228150916f05e40bb80c7002e02122a8c55108a2130a41fc83f094e002c00788b69233151c29d865292271b643614697a0de1c7a340c503246516960c88439822a05da1e0c12d26dd08be0b481a882c739045b6816316c61d441e08b0b045e2d4436f86dd16d22dac9a28681277e09a48b08b1f1de2389c21c422f9c822db40b18b630d2e2d0482e88b3106608bc5b385a5066e10a410b861725591696117901116cd08be2d2822f0d2e244c7208b6d02c62d8c5418b4120ba22cc41988b1110a1f8c454885f07822c2c262821d26c610a45b0831d123252ec5b2860d0b8204a40c58039145f03ac8a18074923308bc2d289130e761a9c34e8b68922739045b6816316c62a0c1e08b0b0ea24ecc094812d16c21fee30d85c28d2f0f045858e4116da16940b18b630d2e2da43a286a7256a1ab439d873d0e6a09a482e88a91026457c59790a328a51a5e1aa8e4116da08bc541891512321b645b58697163e0f0c156876929b60b3c1648047289a0ec234bce4116da1b641e08b0b145e09cc136869702c62d8c0ab83c116160d747208b6d0ea2245c489905d114e206c1d18325053e1feca0085930b2a1e82517c3c1161639049de8b6c845f) (q (ReplayFast.packedGroup 6 0x1ce4205924b0b163284644862b085a17bc22e84f5287d30663b387390e6e30649e38c4720722d9a623c7670e721cdc20593c32072322260ccb7b1936102c9e145f790e2352c5b9840b1832354420c8c9308161cd439c82e30bed306639c8737278626ee20c8c9285ff1da492d8c5505fe1da492d8c55137645a4454887110be1d9c6238c19187e4f1c61a8769187e40e49d79491189d4ebe3b48767188e30fc2c59039275e50fa60cc76920ee1e6c60c8f7305c6262a9e7c6a708ba233292dc761021226ec8b488a910be1da43b38c470e6a1cdc9a58c35279e30fc30d925a93771da43b0873727e6186c4dd8c5524b604224ddc76913764f7637a8c3493774fcc3b48767188e1cdc9ee8c550dbe309c2ba84790b7e3cc482e8129029a22a45ce89bb09ed4fce3b48767188e1cd461f858b21c222a442f8871279e30d481c883f275f313c27a93aea7bb1d849a58108a79f162c2d8845d08d21a9c62a50398ece1cdc3409299037240e29e1d29727864fc281cd0390c954f0e7f19472a77311fc08453b3802e04e4a3b539b85c61bca9cac5030de54e1623985be8bef1bcc1fa84f50bed4d9e1ff82529f830a1c9df442b8856104c20c8ab49f27101421d4f8f9f1e3f041798f929f1f0bd41788f8ea6571e0cada43bb88020eea978c09107fe02a4ae8515d8a464b92528c36b14a1448622484ba8757133c8ae42a1854200e4890426184c20eac158429d87420a728a2c7350dd90a8e29d83292291003e1d086b909a21724151800f22894bbe26c80ed0a7218b2964c0ed0c594b0e36592a98ab2130a91dc103233d48be29a844309f1484e08f956ca243448403a51d183fa0c7441a51aba29e4aa28c2c21302e90036006829ca2bb03b403a5159881602840fa50a5a14a399c267901ca14b131c2658e749ed319447b4509b88fa01f42794a839506407e54386f915bd2a0e37b86f51505405e1a7922e92274f2c43e89129f57109c7b54f21a39233ca749ccd5081e3252732cbff0dee307e60f8c1b1bc710646364c1f8826302e2078c08980f307c209840f18152ffead78b1b08322caa5e5c49f05a12db660c841918d5244e33b8912954f19045134a6f8dea2db2535c301149317743a04a47a89a4ada51cc5390ac9289e308957a941f187429545138a262b7a505c05509291f063e08564940b013c3a28747141521562878a050f831f0442a4a0b88964612502c50f1cc927d6994831293e727cc35b86b91c1527ce6f186b51bad27c6027915c938345cc26684d91b3d265e2258492888f1c0c4cb4231846219aa215cbcb154d035e3a187930856035c83a8447217526ee5ce8b2304e231524cdc34f04d2088a06bc79301ae42ea4cac413187d232e2c688cb0bdd262e20787cb8826301a330c64925e2037a1c7c10122b10bfe37b8b2281af10ac2a680d70f261cdc39a932b088e17e42bc8661247641ec108863905fe1bcc77a850b005a006c97081eb071e0f7c9ad42ff8f2610ac223932b01ae1cd42fc923b0c7215e42a687cb0e260bfc376850b005e0ffcace496d882655d23e5c40b0f2610ac223907b0e321d943b090550e6a17e42c2874307be1ba4ae190a52ace426c16545f9865643fa223c7630e6e1534845864b29520844340442b81ae1e4c38f871722f21c1485d907b0e6e1d8c99592db0856111c3c58e4d2116192c10886090d02508c15f924e888f1d0c3c680e30c26422a215c7931e4210aca9f87930e8610ac3c690bb0ec61d943a587350e72111c38b87050df61c7c30f908b0c96183c2fc8fe30de64b5492787ca8857035c3c987170e0a45e438f90bb26564b6c83d87630eca1d2c39a87390e6e111c37d861f0f1610ac726908b0c96084430486810dd223dc1fb87cb8f9622fc3c847cb90be1f2c2078bff082631824abc7572919251e37b89318dea2d423e5ccb7196632ec9e38cb48bb308743e586548a4353942d844478f261c5c38184470e3e4f0c83d4447a536176485d443189a640b20e7c8f7091903de29085f91de9035e06a8793088e1c5c38181cf01ee4a8406b80d300d2019c50084312586247c30586130c2a47fc326893113e110c63c984470e3e1e2c3a190bb20f61d94218865d92ea104c4e044478f2603dc22390bb0eca03544ba865d0e86104c9c793a2888f035422380f70af2073c0348067123e184c8ff91af13e22804498d2c9204e3eac35c9016888f03dc2bc89ed0f261d0c81f8405088e49a437c890e888f47444e041cf8f2642ec30f80f72542073c06a89f30c5627d20e7c73701ee1e4c305903f0c0a182c0e740f780d2008c00980211dce24c43b08763000603dc4a395d314d6124451c8a0b12ae172422349579492283c2b08a4708ca1b6c80f49319dce187c010806900ca03544a386230bd216844fa40f79dce187c39b87632532255a00ed32112da007436c80f7126125ce30b89ba9263025437b8f731261256e0a6897281ef0254513896d003a1b6404a89950aea3dcc07b401d93362814537801d012e024400a8095004e0a5c4958f730de2256c041898b07920b4451087132639262e4f08413131529be502801d002a025401392e907b20d5414b82d10106289e7b9895a940b007450281412355281695d89b7003a27841df840d131525ce204861b28b525860a0945a92b725b450289ff0dba29ba163c015004e) (ReplayFast.packedGroup 6 0x577e339820d0cd120362bf84e886834e6c2aa9250801b0e841a0831d001a2032aedc69105c21bba31dc3fd0c75080e2d4812682bb080c1d0815d0539391604a8e44aba733ec69584671a85450e075914324592f963158be4aba342bca42d485253147d63a391f4ab9b0fe41f7405f80ba017c79155c98b42178a77ece831dfa0bc477f51fd8a7647f2ae3c73b0dd956fe01b80e9030a01c2757c08d01123aba94ac3bd252956f639f859d0b3e537465055bb8e721cf43684a6f94de351437c8b8e94df1bdc53755b78dee1bd40b155b58aaa1f0aabbc2e10d2255da27fd3a70e7613fa8d0c5910c424682ad7c6fb27e956963488266a5f34be49814f199e3222a29f2cc1b0dea304295bc083045d44d60b483c9256d1fe638193e4807f00fc89a87f8ab37318c37a8c6ca813513401886910fd1206636f88192811565e2aa850aa2231e2c3c2854b2221564e03484f12745564683c84570bc9561e13b8285006156062cc8a3aaaff131403a4f1990be4c0a5c9c413081e2e4a489c74f12253bce77988671e311df61e5877caaf71f8c442818b09b2196a9bcc00326f155be06a936caadb41541588335088155ae2c8862b0b950a76192829ca7eb1d5c9fa556581d601e2904c20d241148be4ad95daa24f143c9174e778e5e449a071c79b01c51a2e3b3868a8327064c73b526d8c1a49b2774c0891dd13e8e2cc8fa28393083c0e4555b88125592aabd3972ab53c162ad8f04a917185cae450b38eae42ca9d8c61b276151463a49586a4e31844aab52278f264f92684cd090c4a344a3ebd08d0fae14b271ac6ed0de6156471a4bcb97960b3a86fc05121bd0cb619692da875b0eb43f35155833a0e3a006c7d922aa0034913516d80a200c48b6829708ee3ed286ec04f0896148c24848478e6e211a852d0a521ba40528bfc6130f2a19a2893c7350e7a5142887c14b02761fc2886c449224d231632985ef0aba13d450747d38b1649c20fdd4db221905fe887873721c904c6a4581f28083162c3a88775284a22a445388b110be205444291cf215217344628653008207ec0bf813101e21f4c8bf55698b06471627991c509e146462c4919122795546205903e828b0514aa4c4810b7d0abe1578266a65b4cb43b854cd8b1a4c0c2f881292999551e1ef877ea8171e64a054a578e8e295a337c7990c2a19ba86ed0dd205910de201879b086d551682a83eeaa6b1234249804f2105085610a8507154e037aa88c3ff0c2206fca3b550787fe524aa76c68329d70e340845019a0321c7aa72c5e5022a5482a62c76329890e8e0ab83a29e3b0ba41334e479ec23c740c18e46a9b7166495185bb00a61244016844f0892177c2f28213032205cc31987e8a9830dc495254a388322cf2a47c5a1253152369ca873b0d014c1e98390e086930d243cd8f92a9034534379539f8e7a0dd41b9948e93d71e4c4f5455f8abe189c9cf534788f61ab225dc7e709754a2e015802f268e4a2c249547b80a6479aa3ac39122d903fe07f8084a8e70f4497d545782ee1de41f0433d81de109c1f3833c906f152428543ab875614dc41b545383e2012c0f7538d80a201340f9485390a61512882c2a72209046e08d938c81c7100c07154518fce12fa60acc05182950e637c86f517012e1669d86f917094b8e31192e30be11f1637983130aaa1f12a18c639144d507601782eb06661afaa00c6b50b954fce1e99438a7a30b8c1fe83128b031e642c04a578f32295a9e7d24f00aa47fa9e3c28527114f0e0a48a50a6c320fc7b9907926c1436e86d941b24ea4ccca3a410b8e06042a8f4c70723d14ebe2438432a5b31e0c2984b799aca1bdc5bc468b8d1612dc3675261880e0a0c79a525b87fe0fba7c7c09700ce0cd49e84ebd812e154c96c4ea59f1e3af475282ef1d69492e2b9907c9af3359c3128d789af70dc46bd513d8e6e1cfc1d950dda14a1354736431981120c64178913c9dcb4a7c77286ec9e3f3c7c7b850398b324e9a69ac3711a9517de23c8f2889331cd491f42ff8e6e1ce43b384990bee0bfc81c90dd1a961bdc6bb924b0df234d2925c737274d43761ff9238a0730bfc39b87390ece17dc6a590dd20722dfa91ccd5121c1437639c952b0bed40e6870873907fe35462c894ea85ff1cdc3b384990c3640e417f84990e9650c430d873721b917de24c87670e961ce439b85f71aa2326a734c61b1cd1354630d8d5121c222a4409915f207348e45f24d518c3609a46508be50b7a04a44554ca1881249822fbc49905fe1d843a587370bee3544560905d114e20548598ca1250a4ee465390391ac71bd46444d518932313e39b925c988f1bd465349bb8a121bb22fbc41905fd126617f87670e721cdc24c8d4b1376126439b8c470e721da43b385f71a96274439a93ce8933311c2fb87690e72126487089d107fe313a24cd0e1114e205482f8c4705fe00843a58fc11aa2164431593970b961bec24c86d30552358c19884409ac71cd439c83ff07e2493c37681bb051a4e643534d519152204c927826905164f645f64d4b87fe4f0a627cd5729da35da623c5f70ece35ac927826905fe0a2c9de8be498333edc1d08f3e8bef1d2c87d82ff08321d9c17f86f70bee217c60c8c4716f6358c216845d08ce11a468593ff1a5d311e42f8c190e72162c8708c4716fe2cdc31583ff2825311e42f93c710e2)))) (q (q (ReplayFast.packedGroup 6 0x1aac0a388f514ee087419190e0800703548d78a010342000a009c0130f2642ec3b2801f01aa1aac00181a113cd004e00980d5140e06840698147018a091c01086ab00d2019c47c821d02a9000e87283d50005004e3a790fb0026051c06a881310be008c193947113f61a9c356815f20e61cec134894514760e1c096902e8047004c22e874f028e01a4031802328e223c427881a108fe157401088e7215242b44ea88e880471d3c0a386ab01a603140348023082206840108247043a01649bd441181aa27ec817848513da057c52b840b0df2547a0afc14701aa034c062806900ce4db412381559ec601667bc86b91f05008e22e86ab0b5a1dd4011879903422f8448f857924c619cc30f82170821008e0a380d3018a019403182471ea216da009c15f0dea4f2c45888851152223433b86d90d26016422e86a30dee09a4009806900c60554278401381aa008c0098491121e0f461a781a280b3035419389ed0dee243c798814701aa15742bc802126da01644ea8658864f01a403184ee82bf007c034806302be0ef427783d082bf1b6433b93cb1152223422e86a30dea1bdc13480d500d2018c0af84f1003e0ef406a86ab12ea243c1a7832682bf0554487815f080e4e220aac1550aea2452254c1ef25c207aa0a3c01f0792051a208c8a71166417c4198429066e475a1ebc2692779051e0a383d181aa1972193c223081a2672120c06900ce09520a3c01f07a6051c15f90110769051e4b9814724ba1cfc65083b4828f051c0aac34f225d051e0a3924f02a9068e2059258828f051c12081a30472007c1e983b4834716b4034806500c6008c00981a309e213bc094857508ba12541938a290df212a21dac00300d2019402c8e290bcd0c9e97685b684830f7c00f4147828e068603480632a25051e0d0806500c6068c0948147028625f20a3c147003e473c43188b120ba0f7c4c841478342019403189811362187c0d18ee7025226440a3897d0e42050449c4147828e4de20d0c02100d2019410b81a1130226c49dd861f1dce2644a12874f1c5a26320d0c01f0336085c01085c5034226441eb8058834301a4031905d115222c442f88852976260c4f2898712f9055648d86f71469007e7238069064e203400f82411c8e06840aa88e6864f007c0d0824111ce0ed4193814d26f10ed6120801f0342239c355805926e623640a692fb11b509061da83d100420684aa98241145a41744588885003e01a4033806500c606a47fc8f2b1cba3e9410b85c90cb203b41f5424187a2554c01081a11c8e01a4033806500c6179ca3782410c3e085c09481411296000c2f2884712fa431c40b888509e2157432b43b583420ed4aa98a3c83430ed40d0841112c6007c9d188f88343007c355806700ca198c0d083d1004106860328067075e1aac20881a10b661eb4451894f1302050497d840d1355228e03480650bce090430f812926191eb62d9864f003e034c062806700ca091c46c8f1507423d822d9c21728de007c3d688d88343007c032806320ba162c454885f0b6604a44518217034223644aa8f2a91474174454885f2152117445888851c8e01a403189850cb5104600f86ab00ca018c2088129034e019c032866388260ebc46c44118e4210421e8c06500c60f42208c6ab076a391c00f84c500ca018c47c81a9034e085c0ee8e5d1d8a0bec45143d1847206a200fc06500c6007c009817d07a210442d68662882305f472383b501a60314032806312d228f478f824708221eb44c8441180ce01944238411147525a603280631e3e019c032896902b7056c795496980ca018c78881cb03be04a435583d126e624e43a6840f12d20fc41ad93108cc7054478843d180ca018c78f874902fa0ed406980c5048e102430b83d1258e198c52652c7876a4bcc1e88a3d2b1e04a40338065258e055c1d78990a58f085c0c394d10fc10f461e887ad88261aaa1e8c0d3018a05f4123861708121d241e886638cc64b1a1e8d58f02524bcc0338065075e0f444c0897d0f5a1dd2ac7c06500c63c42979c06500c6053478847ad8f5a473a723c6ab01aa4dcc4f3c41312e92556033815a876b4dcc35580d3018a019c03280630efe4bcc0108ee7076a279c4aa8247043a391c1d08f1493cf279c9d1c06500c6563a4f3c77f25e60162414c6130cd11aae9d180210d56279c41495928d5700849f686ab1dcd20a62ae874d215a187c41453a3abde4e8aafbc613255957be2bf959380c6564aa4ac73f2bc64cbe17483f494c7014ca4a440185c60fca1f6c74107da3bda1e8c7510ea6260209ac401028e0f448798241265e04d2120c06300ca069a09ac14714c61cfc2de86190f060f4441584012bde04d412055f58dda1bcc1998ef684830d54a6c82412ab957ce37a8c86abe3322c37c8b3893ef1bdc5964145988e322209ac145026a11bc4fb55ef86da298a512c47f21761e0c51250898f2621427ecc02d003e4a5480d8f349d6f1e0438b4bed88160c325f2c093211103ce5f18be517d9039e0738ec301e63ada073c0e501ce3f62af6c79b0e3157ae6bf86231b0910c62648430a943408c81984c720893a56044808f1d2944ee045913a8bf717ec2a984569af735ec92dd25b222920e682b85c089f720e427d41afa94206baaf4c4af264d579e2c88cd093ef415c4fb55e58e82578e2d485a70061) (ReplayFast.packedGroup 6 0x341685c86d90dbe469465e8d1d1a0a2b6410e840f21c231fc458837107fe22146da94df1a2d34168f48371079242e436c86df21c234143c292a51a1e537c6a88d169a0b47a485c86d90dbe484c6879367210e3412909d1e9226b0dc489a51e9a1721b7c36c91a5197a103c63f51d78d6a0c821fcc3f929c546ae9d68654a34b0f0c8adc40522b54656a148d76954f1684553426584ca1bc28c9c0c72955463e3a3859b0e8146062b7858301bd45b692688bea29b117485451418c061e1c3a0513799d6026c672413d829e04f2899c64b04221822897c5792a6a29027c0cf810b7944b63cc801d221f15e49318e5f0ce5442e1ab8be4a1f71d3431190aca1ef1e0c38c50df866e1c622c2c5850e3d3e8e7d184912b01436e31e86411e0912ee2a584baa1730ab43b48446a12b1a7498350878d3623321d6c01d05560a9c130803108de0eb427750858aa213b2020c6250081293634d90a88d67186c39f8985090249da34ac35f0b161a5233ec625002519ee9c5910b17f204a494a45cb8c561d4482f8815272e1ad4ab5413d827a00c2101c1bd040508163448a4c82b31d3c14d90ad284a233437f86fd083a145ca73409f8b161d3c359867d0cf6027c2e587a5040a42540ac5073827600c282bc13b000540be1b8802128ca4a946be81ad248235c2810c6fd0f8d406e312829a98e30ff4a8e49978af2068caa68f3100aa265a2d1c5a318e1406609485be9fff0f6463047f78c3a1fda7f8c4b71a1732fc2098c2c98f312dc64084191859309e11c8672984b1c0c95a46738f3215e430a8672896f309420c896d1a1630943a984b70f360d547c944b798f643844588885042e08dca128db50c3e189463c84b718ed3096685896d18521bdc58e892d042e08dc87088b1110a1d3461394251b6a187c3128c25184612de308892f0b4212dcaaf4d0b92da34261aa823e8bc33424311862b1a1512deaca85e70bc212dc1ee4f61881602b430e81f09de3185c3c6495b92b6053430d8ef08a233d840568510847f1e7411f8f9298c31e74991470d88a2179a355c61d0d551c2e385870d01bd25b64b68c61181d094601c825098c325b420c8c609fa747d48a94fb58dee2d727bcc6f715013bc677885bc9d871bdc5aa4ebf8b22460228cc9150b79145609393af0061144630d89e50b7a167c0af450f8a2a1464288850f1d7d14667f885191d8114567618fff0a2a3fca7b1c01905d5057e0af81f29ec3186c4f285bd0b86167c2ce84911ec2013c0af4f6194c612427acd25727ce068a189c40b06253d460a692949193186ca45925d028608e43fd86730cda013c2938125095120e646493628007000c41c4e45800639125f2c00317c93c5e00195e2835f000c0d74f1580065022788c00321bd3bc600195bc865b000c1964ee78006561a71ac0031c693af6001910e842b000c10a4e5f80064062723c00322d938fe001918e9c73000ca404e2d80064e7a714c0031d793286001928a8237000c08d4c7380064d3a3f8c0030fe131c600194f08693000c1a44bf3800647a25f0c00325e12d6e001913294ef000c8d548e580062392523c003148d29360018c70838f000c0e34a3d800649d2330c0030cc115b6001856c946b000c9464a2d800644da514c0031de1281e0018fb48717000c1c54a01800651a24fdc003217127de001908493db000c86d4933800624ca4f3c0031fa5278e0018f5893ab000c9b549b1800654624d5c0032ab5267600193989323000cad6498d80062fca4c3c0032ac12616001944c9307000c8104981800653724bec00328b925d6001946292d3000c9d8496380064cca4aec0032259255600192da9077000c41d494f800649924a5c00323252516001901a9273000c8d2491f8006465248dc003210d0a06001828081bf000c06f4031800600c248ac00320ad243e37a8ad491f3188446948f58ea248f2478c6f916b523a63a490f68fef000c05692571e6250fc3fb81f28d2b1a5434d872a91cf1bd465948db8dea31ca46cd0f11851228e37b8b08908f27dc63e47ad89ea20fa3cbc42d08ba2312355c40b015a50fc0f984f52881198e202861d0f2d0c4e05683128cbb278c376465787fa1002328c2e3284e4e6a2d9c00307fe06fc97a850928c510461ff88ed27e10f5ea9a90ae879f156c21e43538c22000c1fd81bf06a64a5c0a49494876b341ca7f8d2286cf000caf1895d00610d4e528836b07f606fc729938d103e51da193c3ff257d0c8e3a0824180064532113c0032a190896001827929ba1a3caf241a187fe102c596415fabb207d20aac473124d035600181492ac5019e00180ad03460d141a9861d24ae07cc5f2856b09fa5532031d21302e9000e001905b00060d5406a806303420ed2031c00300ce018c1e782ce81ab05549d2806700c60b2c00180d5078625d41e783d7128905560338063059d051e3ce8405228103e609688aa81a70d9c44f40c59c72397c3288e5a8167188ca664069844e02cc11240658c1a4a3a02cc7830e39008e4028737105500861ff93c4803f02bc0f54013843a234a007c21d0cb1000e009801f0006004c06a800f0342280406a86ab082603e44ba400f8026051c06a80d3018a01a4033806500c6091c01093a528e255bc50086d326f63e0c78b8e3f1ef21bec14d8543001d0086010801300d2018c278855d0482)) (q (ReplayFast.packedGroup 6 0x33c436e8cba81f31b7c85c86d9002644b437a8cfa8027469400e83ad06721b7400980f919d6346c0d98d6b20ba229c2e58d770b3634d40ac41b38c3616641a9410d821a06ca07cc01306720eb400e80f9044a19642e8874f0eea22c444281c7043a00848d541c7838e2bb232cc22500260ce41d6801d0ba2469466e90e1114e00842e58ce48ba31964a154321869e088a112c0f9075a089419082190c4a417420788b121d62b0a190c22500260ce436e83ad003a166430d832106a74a8c9088f81027611bc78a4321881e31f2112c0f900260ce43a783ad234a31b41128cdd06423d445de43218c4a2b3c3a7835f21c2406c45488a70d6a234c409881522c61742112c61b254604a40a688ab177903e600990cd07920eb407c41c78c4a1d3c1cd905d2036229c49f8415082e1bf435a88150b96008419085d114aa165489540f9ab82190c9d6900880270eb407c80131ad6071c1b883ff247200846bb41c7875a004c8d2822e82b3103c65340c58df234f2009c0c5075a03e419c815900262b9433e8d4c80270eb419c80f9018a05643a7801d0fc608941a98625038e004c54f41c7877a071a1a9caed17ce0874a12861f06a64eb23f1c2190c4a48f4441949d0c53103c5614219881e32720acc74f0dba469485c876f159e277c4ee8cd519ba20e43128bbd077a49840e38b4b18da48f444188c10caa194caab86f9083a106c10d9020818b05641d680f906721f8c0628d4d20ba229c2e58628818b0dc419c86dd075a0efc0628be728ca00840d6924117dd03161ff837107921d3c3908775025e22c444280210c864eb48d5829b215a53a468a8a55042e086420a86fd0aba4b2404180c48fc70dc48d28cdd28ca00840d6924119c9071e2c586250e9e4bec09488f5239e230442e93f5102a50020acc3ad067203e40e381588677103c5d541c7881e325464e86250b16475c80d415981f20ce436e83ad234a277c63689dd19aa3374312815881f30eb400e80f9038e44d457c833b0fc62fd219dd3fd1aad071e0e3833b01f20ce43a783ad003a08943f18a9f043a509430f86231d722fba3f1c3710e920ef484992fb051209e44a2868f035d08961b88775116222141128ae5043a36d4314c0211aa508961ff93fd297a0e7457941c7867603e41b8876b06721d3c1d691a5003a33543148bbd0e920ef484983fb051209e4a4f8ce5044a007401681c68c532b3c9c5802119c90cee89a80f9875a469407c822f994e062e2078cea81f30ce41d6822f0e9e1b7400e80f90676232c10e840f21c226d464a8bab115222c4a12929510be1f8c44286290c4e04a42db818b0cb600ec20a92c891972a7c1de8369252a48740a48279128a046c34794508677103c64a93fd158503e63b5874f234a00745678c6d19aa03e45de8749077a0da49309295243a04a40a4813904f2251408d833b19ca188c46584f50d1e57d219dc3690e921dac112422f86721b741d691a5045e31f42078cba845f0f2404190d7045d0ce61d690b9151232b46c191a519e20ce46b8862515c2004c57e433986720eb485c8a89195a360c8668afd234a42e4678821d21c222c44428db5004235f219cc3ad21722a246568d83234a35745778bf9077a4bec9308129171a0efc678874d14d2075457e821d21c249ec41794250df222c432d833b067218a4313957b0f8d2bbe9fe8afd15c30f248174a89875a42e48d2869493731be46a14695881e33c232cc5990c364a8c7c0813b04810eb636c90b9075a196437b86f51712293469f43ad8cb20eb468286d921721a5454489b9043a438445888851b6a2b8432a861f0c4a38ac6b34ae1937247b410e90e1116222146da86f5004234e24dcc9b915de0dc482e83ff0042354457a4a8986e22cec544821d21c222c44428db515c21d34a1286f70c4a2df49308be896770dc4544821d21c222c44428db515c21d34a12861f0dee3ae45f8926117052b869fe94bd1aa92a2637b86f51512293457046958cb2341436c91a521721a5466b8b3b19be0dc436c91a5217243841ff80211aa2339a59dd0b9234a1b6468e4695a1721b641d691a515a21b648d290b927fa1a5232cc6d9234a42e432c8ca9081e33b232cc3ad1a0a196464b49b9a3da1bd45704659a27a1d3485c86d903aa1b7c7a88bad212a464487089b9158a14342ba91ed08f222c410e8c9f1e622214417862520362cec32c8339082e47f28c8c6d9212a1bd4646513d8db2469485c8c6f212a1a5268ed1ed1a2f1bd46654c97875a1b6485c8d171a3a103c64b4d1d8db242e468e8bad24c2103c37b8b3a9a3b1b649fe90951589345e3a686d9234a42e45688c6f19ae03e434a43ad9a0a0eb485c91350792020c86b801d1a2e050c92e81a703561cec0b28235230243142a88e349a2f1b6485c8d1707fe0dc436c905d210e00846a88d549a2f1bdc37a8b7d1a6629361a782e3266d0eb668283c90106435c11790b90db20eb468e8a4d081e32a2526d0e1114e2054454885f0e9a1b6484a8c9f0c4a293468b8c969a3b0eb436c90b9077e2eb62078bac9a2f464492e4bbf8dee2e221d6c74d234a34141e4808321ae08bc36c90b9075a337a34ac6f7177e49845a643ad98de020c1e483bf177e1a5466b8747028650ec92e81a709021cdc39f859f075a0ec2117c083079200743b58169045e44f42f284b113a9) (q (ReplayFast.packedGroup 6 0x3baa2d1c6890fb6168c0184e7581b646da72ac02d092538c672a8fe7099e3f8260cc4672525225e7fb889709a6135473d48979cea135c82248238f36208c30b861d0f3650dc1aa823b2ab9219e4338e30872f306444b413d8e7e167409e83969ce318642974e518c8643aa724ce711c921ad47284e5d9ff24d9472e50eb8bc2402286fc6ef0de2025c1204ff7a046407426c8e669fe7014c2494e718d6e39c272dc4490cbd2b5654086f915a9395e72d8ff309b2134c72b4ff39cc213547fb4e5ba00e396c26b8ff2947b184493547e9947a26143f4487d90fa1dca86bd2e51496540433545d58c2628ec3cc857f10162034aef85d48e47050c3914687908a1214343829300051aae981842d02521aaa493c599124d27d604a809113ea0c42121c0350485425671f871c9a8754246a148c9819655a23fdc78507fe2322391c2390c2e102c0fa80a724ae497439187faa0fb1bd46605061829604ec51e502f9e622674aa65027825a4c6245bd3030b6e118c69b4225844a22dca87401f82f205ec21c80c70416007a112d50f02f210e41058224a0432b3c37b8a7ea03f05dc0bc811f2b153ffe1f0900a88a712fc22985ba80cf102c0334fd98eae55aa650c027194119462bc907c864f1844193463d87fa1942118c63d046128b60658a2c8d0b041490440f98d0a03e274ac08b1d2924ce2ce9384800f018400347c58f8a1bba42ac53510a90c6696e893283f71d8c0fd40e581ca0c6218fc31f23f908562d08214800b134400243ab899e0eaa650c01919413eae07791d09ea310249d94827820a209a516c0d114592806a308a009e9f1d1c3098f2b8f3249a2780c0ab278d39fe8548b329c5706ec4c04e27a04e40dc2658e7e892b014c24a4d7d929e07ba6bcc46708ca320a6b3c74928f653548f34d5583023cfa6a1d5e7199d34e648a882a8d5711743554d35a60636d48b892ea86130c249334d2988060d2c7ff4d218ea21d4c6244d1d88fe4182682caaf19f7104c5674cf988fe1ab2676c31b145d339e23c8530992f1b4c3688e1f2a35281e503898c98ff09dc48a94fb02763b9c503c46f140d31ce36c8c06918f4eb48ca479f8f3e231c636c1b718870b9c06f4bff83763b9a5f8c40b014e4f1a0e2c1c517e2181c39f8fe297e307143044bad9fc6179a544c22b230126ae3a78a88852b0a5414589aa86df35e4311920686db1cf41b6836f12c61a9a0d2c57f0f3206925c3c35505a20b3c24f83352bd92e0e30f8c72967718e471f4afd87320a2413c8af4930f1cfc1b795208733102490e83990292261a57ac40901aa261c1ca4aef818e032c11d834895db1bdc5ff4aeba95227da570c407202e0a0c1a79055062a0b2c16483d322f92a263a88753189529a623195d29373389c4c6498f85164fca4a2d17d059523d69cb913708264eb462a48f19c462ba44af48d38df6437a062c0c5170d232e5d0805c91571e648c547f18fe21b42441c115230920a6af08e2728362632384c369243917468c0871e8b97029429643af809a01440fa420393aa07d20d3cfab1f7d064e891871e82c30584099820282d70a2c79a414787860d2c0a3405da8360a340184013802601742e5901106ae29c400e89ed249e2fcc15f82b302d60eba02ec013092e0172073c08307920b4202ec0130b96469485c801d13da00b400b85d1034e220c02e8b6b022a05ac07388291dba064c0f540e78b06292ca98405d910642e400e80132836172c4f6802d002e17447168709249e234cac485511196493cac4941b022e22aca3684f105d60b0c1608edd1e563f1c7fc8f4f1d8a3f6c80280e700ba14dc0ff8318915715bc8368ba10c3e192c14d80d90df622aa469c01d13cd232e101850b01ba1c14455c2eb088120a68e284f1019654e495488289107004c2e5801d13da20e63a28683293520a638b80af2655069e00985cb003a27b404183c902c204cc0d347098d5a46ec16186a70d5a46ec39a87088fc7330437c8b428cfb2ea42078bba8cf7258c51e86a68cb34aa438b45d1803a38b423d934b071a4d1c2ba873513da283c27984e905860adc57585508b97004c1d6c76f02110ce63b58c42844b397478081851ee103e623a86a6813f15f42b580de8027004c3cc801d013e0894009809f0e8e199485c91a50026027c3a380f9225a056430983390dba103c94e8c7c86a723c467c433993722e3207cc013013e1d1c3cc91a52172007407c82258afe06964148e5f2bed03e636c86df197a103cae18c7e813f027c07c81a5002625cca0381c70026185c3cc88e9203e08949fe82278df22c4a112d3fd17b1071e5ba86f91a5106ce5a586f919910696896801281f3004c04f9407225a56da04fc0130f3203e40d2874d03661b746818d0d0c2e23a42c586dd13f227f41cd8bcd20ba229c40a85cb1a2a4ff4390812f0256008404f864518f906ce0d290b9234a03e40ac80131a4235746b8905d1152229c42f905f290e06cc6a141a581f2004c00e876b038e1b7468181a50e920ef41b4929508123f640948227131e089468a41a58dba004c5e693fd0e42069456b41c78ed642e407c8013003a35743a681c70e920ef41b483bf08123f6490e8afd130219ec6be8225a6ae48920e3cbf927fa1c8457e81a582520f240b48239034906ce3a6879926d2462c2bc86fb066e1e449a4882e82b3) (ReplayFast.packedGroup 6 0x4f41b5874d0eea22a442f80e502620fbc17486e90dce05641e98a51130e0a24161805f08ba11f623e81c70dee1bd42168b6488fb071c21689ca80bf00b4a52876d00be13ba1e9ca5d131e1d241fd8beb01ca0dac09883ef05d21ba40ac86e70df61d343ba88a910be04a448889810eea22a442f88a720be23d40e384ad0b6e1174ae74159a57615d4507847d08da279a098c0e50e920fec5f5805907a6297453494d302b20e4414482bf015e43dc38c81312655056607294d3257629449e181391222090437685050f3d039602c8a5d07f604f44c7836b07a603941f786e9095e22dc0948a51058605642468353038e56dc9674159891a0fec1b590eb06a605648208d550a26408a45bc74d0eea22a442f898106a622dc0e344af87f60dac1f786e900b20f541e98749027a43ac95d93590e1e283c98e8d67237e028c3b68bad17e503963a483fb17d6016453484af07220a2415f898721ee1c6c34780e50a921bb2257c74907f62fac09e805907a60dac87592bb07aa29449e181391222090437684af0eda4d52534c36b25761afc4888a511c5651924e5d4391a6d26060e386f50dee4c0c5b245e78dea1bdc5a045e18482463a257d5b107ba179a0a7c57508f2272a09ec059107e1c0c7b982e7027a17845288911095e112c0a745e186d60fec95d82bf056a43dc38d86d30aea460425788371fc64f344c0414f8da60af4277413d829e01641ea83fb0e921c0c41f86892b460ae487b83e91ee60ba415a813d0e3615245288a5d06d6263c9e189112b623bcc35f8d4922465614629414f80b20fec3a48703107e1a24ad182b921ee0fa47b982e9056a294438d855d057a0dac4c793c3122241b4779935508a21d3417f8cb90bc242b209eca5107f64aec99e814f027a26742dd491186d60fec95d891101a9263e1b583fb29bd261e528828904f24aec4f3496186d654aa488c2e907dd101e20383148c9b156c32648e9a11a48aa471caff08ce2b9a433ceeb10ce38923f3d2d71e5a1c5a386cbf321291b361ee91630b0b00bc8db4459858246aa02cc40900b110c62a892a9005e11548954395a5a20b042c2436d9a5a475c36e8a6881ff012483780fe85174444260415b82b610642098c6282b730042078c1080b31d245f5805882031bd457f405f8fce4244a5b40598e92016495d836b21262bf453c90eb0d1e017c35f86ed0a0a4d54080815b03c344fc3b6415b80b20dac95d8afd14f243ac347805f0dda56c438641018896114452e93d30da6078489182b7056632e478f8af1159102060df86110b4e1424304405f80b24aec02f87030e0e0204382879e810302041ab8bca80bf01641b58a7925762bf43a487032a8a017c9ac861d0a021c3c388852d0146545202fc7050e060164849836b2a8a29e452e92fb21d60a2c95d83f102b61e7c0e58357226d016652e805915fa07b430e836c80b3017c02c94d3003600b40178a5d0d7e1a3c37690df0a1204045368283069e0b74af482b10591040605782eb2b3a036487b810080b3017c52e868f00b21bb45368ae108a24c9a02cc01b005a00bc35f91b721be142428282eb2b3a032406c80af0b0e0164080439388aa1bb20f0c44b08b21b4caf486cf243a0adc15986cc820344540af95a703e1017e52e805f0202078430e81ed15fa11249db870f0a5507860f08afd06db244451041ed92c2238a0f0c05f020200bc22a8ec922560a0c1a782c88203025c2288afc80bf017c30e8101276e1c3c2968a0f012202a457e802f005a113c8958283205e1c4c0d141d795fa06363478141a83a2bd2080c09715fa140402fc05f05060d3c80b870320aa0b2202fc05f020209e48db8afd003a402a080c74907261cfc39c873d2be90396525912303e9017e072805f232a29e2072c05f0282263c04b8afd0896155452e810129ae161c891807f0355017e02f86e9202d017e04b8afd0e92017c9aa80e5227e1c0c3b640e58e921b9404b8afd00be4d541ca921d0516112c52e80e50ece04043878a5d0e26025c57e828b005e1ba438382b1179623a40c681d703c207b2080c4e908623fc2072c44b1a89017e04b8afd005e1ba400d8a5d0e921ce44c3801f0202531c1b68c1514961c4c38785830f1a1844321870717e61c0c15881f7051e412402f90331dbe3fac7ea854301c9305604b8afd089613a2080c09715fa112c2aa8a5d12da10c42c381011971301660a8419180a319a8ebc6dd0dbe35720acc6dd0dbe05648e8c41318b510c621894a0a03b32e41a95015a14a0d4a0e3c1c70dea1bdc5b04353928e0d4a218c431203a133480a4d458ec6542a22dc50908b534b66968d451abd29c63818a70a36f1a3c8954c03aa86103c2098c029443288498b4d4588c6119c6a24d2d88ca119c69651ab80fe55728cac7390ef5464657f8c738dee2a2a147cc1f18e630320f6caf102b607b4147518b97e6437a8c2cc310826330a8b1c4bd0fda0f7406e8264a27b3dcc344883f0e0656e289bcaf127c944aeab386eca1d756541f84ff7a4162bfa7adc3552021351e8b581ae95eb1404379480782420902366c2cf0d9a13ba31fc5070c7d0e6637c8d46851f3edc7ea8f3f100e3d6a13ec39904fa0a3c57a4e5b9cb6225a786c46508ce349a779d1ef0b4539d6ac684bd1cea178a72dce5b092535567868d551cf53bae77981850306)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2e242598e5b00f101fe0a4817d0c3a1dbc349946d1c2a402c8228f8301e2159c03f82c50586067473991cd1fd63e740f7945b0e062fcc16b876d036e49c40da8fd5031a16ac77b45678c3a159c32f8e5b112e02a43eb47f9803a1b7c36c84b707fe3afc5c482411c561c0c3ddcc2b0b6f104c65e44b38c3a04845c48a0f0a0216cc218cb7b15d905260be805916f613140419281218a10c409e80790db21bdc34e8b27277a2c5203cc50d1cf6411407680790f76216c2b2853520821bdc2918148886313143a687751152217c2b3801d09661e141ff92870ff210c2259c46d08ba426c30e88c90e0620fc259871b0a4638fc0fa81f1036e04a42db8c02919351b48e288c90aa2036c13245678a1a39ec82280ed00f21eec42d85670aca51ac29a86430a064102132cbf30b66099278cd085141d3bbe30e80a9222538e677780591e62553427e8e39045a3c6271cc0ad0816187492b8e3903e13c664a7883b1e270b7499b4f0d852e09648e340a3a1061bb437980a31c890f5e28183d69097212c2494ef38e7609040de86809ddb14040184eeb84ee0a1482b8ee6879f0ffc5bf873b079d38de5c48ebf1c552dee02c846486cf18445d0836696bb1404236868f29492bbe2d082448aef15dc881446588ca00745ae954b15de2fcc115892c96bb2d74adb846496bb119436f869316f62d725e7c0ad232e18742028e372bad2d7623286df0db253846128b5d18564fa45e74ed182aa263275fc1bb026607ba2a7c4fd0a9e283a755c14b093938e608b94349c6f08ec11580ad0696465c99b82dd01be13f4a1f954d0ad227dc35f94048487402c0be819d1f063b7c73d81fd04851196232879b0c3a101470a878c9c571afc37782e900613496385836a971304fc24e4b7f8a064fc2591d1ad16450dae37786ed05ce0daa1e7c61d0a064e4c72981bf038a0f3a5b6cba9174a02cc5d34a89a02644524a3c1152965240e5f2946488af31840af83050de61bbc2aa8456887f10141ec843e8b672dfc4f3447d8c3606fc2d9814b14c60192232d31f0d26101423289f506a21e6c11f89030e3e11f4aa5490395de1e6c1a8955c847f0d4411f45cb8dee2cc2232c79b06aa119495a871f08fb1c1c1aa879b080a240c544843a88cb251c1aa823f22d2229c82f879b0d26172c5b6847d1e1a119c2328c4d1a49172e1aa823f0f364a44577955c863f1e6c20185ca861710a418f907e83873aac35e8ed081574f44a9580ab12f9029698285790f32185428185cb215e14b402780a506160c1c38e948d1c72070c5f94b7f85d228025bdc79b06a2248caa591b50e0e12dc17183188b97183c28190c30e621cbc3019233272608443838bf3013e172a119d2e90af21f54119892c96472e245918b7b1d7e2dfa3f7c09b0fde4ce2712c5030c7935f62cd8245a7264a6437d954e846708cc1224d7589ea4ce257ac37715e9359e1b8952a9aab3c648b44d45a3024a0269bd0bd279534b6233939c88130f2495b41ed881207b257ac6911e391fde20587f6855f1a341574a258d1e2bd20aac59d02a9126624c8a24992f549464b45159266145265cc05920992bf630b8d7c8407516c10145118816144242ac0592385110e221885486cf2bf41b341ff83fe44ea630d39b0682142a629cfe30c95313604d93df21f5305637d8c70975b1e6c9b345d5a83217525b6c1bf14ca1ccca324afd8126025c303447d8e9a1dc4454885f08f9272e4e586f729ed2b9e11c90d70ce1212e00a89d5109518de31b850724d91fbe37d87ee95c30a9c78e4a798d061bccada844094db10141e2843f846e10fa534c73b20c216fa52ec3c3086d0ce62cc84770672122e24584770fd1294630d80170296057a157c373055d288e32595ab0ab61c724ddc3c518c1120e241847113cd263e3088f7693170ba44c64245848a2fca4c3c1f91ead1f161fe82e30f89224e44991f8930330144b684a1180d258610880de916f1bd4384c6f7163d17f659286f9186d144e305860487f70b843e243bd8ea24cb21b5c4fd01bd0c269c6947684f318440de8f5083af013418441499cf617f476f4139827231343ad8c5e82731d743af8d7480bf15cc41b405982720fec02f83bd21e60dac95d80590e924d6457e86bf0a021c3c98e81d307e104e602f83bd24c204e40eb805882730164204805f24c20ef41df92951e6a052409c82790a25075e0eb870881ff03fc165428990d2173a0b5d5272389030e061808480b3102414488b700b249840b58960876b34b41da4961a1e229ba22dc45b0061256e41b87169223120403244eb8dde1bc4347850a86d313ac7768e3703023c4a0ebc369056622ac0eb45138a2605021dbc7130dd90da61b483b691eb004c80548b780be004c144900a8f3f2fcc377445b9e2e116a0a0c241028200c22f0d0df012a09044dd80308a2703348b581752af112be98085e0880f1c2c37743d58bde41441e9c58d1a99075e2048a5d0c3a07b40eb4289877a017a141c6f5165d017e5118a5d00be0a24141834f080e307c1e98413081e1bd48ce43d3815a4f9420c959a852b1bd4631428994ba017c732415993162db209ec7030d1251f2098c6f50dee2d9a072c61d0a064cd410a405f92c20dac95d829512b6039402c83d500be29ba072c36b07f629a425783ef05d21ba40ac405f80b20f543a483fb131e) (ReplayFast.packedGroup 6 0x258c02a8a5110ce56243c187850f3641b41b38279019e1a14aeb423d832647fc12c809509064b5445c871a8327064c30b879910ce0ffc9358b7f00360154028804d075e0c9c328823d045a1e6404a83e906d22fcc92941938326096402c83b105d64b5443380c901b20374383946d1f1a1e0c2c394ed16fe390c743801715124e321d8c19302120b9c226805904b22dfc72183b11d0e006c02384590f061a5a062c13101891a5e04a86970196036c3fc91d520391a5e1938369107e12f480e445984b201645bf80470036390c173844d07fe0ebc22c86970e061fb480a469784b22dfc02380590e360afc7218e5706a5116602c8e432246152c80e444d87fe064c04a861d089a027c08481b7271a2dfa226ceef29da2dfa1b4c6e912b5064e1b487430f26219c8ff95c326b2064c16084590d2d064e02c879306d2219c3a182e726b24d9c2268683282223dc41f849f23fe4f3c7728705091e112485380d72b86541c04a819326fa50d20c9c79315aa41ec15f93ed0e3e064c0bb94a913ee23c256ac77907be275416781d72bb9064e3c9937d227e4fb400f8ad5057e064c71143698f261d0c43383ff1de20da2433c25905d64b5487f4369988601648788b7f009a014402380550036005c3c9874305ce4d9c9ac8327295220dc41f9215093e32f40b9907b057e0f6caae81051506219c1b483531762109c57384c909ae38f25d8cbb119ce306c67294af19a9339e36d8d16997b0f7c167877b0e264512621c7930e3e0afc89f4b7f84b2016414b41c5903e1cf49cd40a387fe18442818b7f1ca60714398873b20ea028a5b6c6250b164fd48b288bf1186217c4429383239d2c9e8468f2d2a2e14aa338c1430ff608e43384b238ae6339a3f7c8a9114e21c482f87ee800b03ac18d8004962b30dc2098cc895cf3dd42688e3a95c3005c72a4a69a6aa142a3dfc7bf070d298e8948a8a94a311fc53486a69477188c868930293b311fc51d49118f3646a2481d1810ff1232634189bc91731b9c374957290f71d443a78d6c90b31a0c9c9484b852e390ca0a44898c46345223ac4750912261241ec99d0a59066ea5f87fb2b82066a3fccbf30e2d1f5e798954d08ba13d491a47bb8816524a3b3c73f06e63e04503475b8d1e06ec1208ee7014e4f42386c31b11711b362b58a0684ef0dcc13b45bf8c36052c53185be8b8713f4507456b829655222b3c373054e423c13195a48a77052c488445b80ca052c09d824108b512e60aa898d090e052c2e144b3a2da4fd2236c58b0eb61caa22bc755094218947bd4431a11a1f5c297427784ee55da1fdd29927264e543409193042239121d8c051052d046e0b4876b1fd204cc09f8031023612b42f2438f86e644121b7c37115c10dae8fd852c867f40bc38786be865b0b841b342d18266080a147c61b0286102ca1d95c124ba1204237873b0b3e245422b83fa84cb029c528407d8e662faa014c0150052124c0904057814e0a1403e84810296015a121c373054e0ec20cdd43b028643342408ae6819f005c0de813328ed01e603c80ad08160bb430e8b7b0ede1a4c02c834f17e227d40d193370c7609a416e80cf0af215d42b5857d013e12dc36f87771152066c1f080851cc23f74763831d067d066e438885f13aa080c0f88129028606e427b8b6d081e090a067c079069e4cdcaa6807f8dd21c6a03cc0790afa15d430e8b7b0ede1a4c02c807f003a1b7c36c84b707fe3ed43448f730e0620fc0cd8d2505d21afc28f83e1036e07cc1c789e7107a4e3438a82d080ff2dec21880590ede3ffc03c807f0e1e38549ac407f80f24dd42bc819b079e1ddc453857d0ad615d435f84bd04ca033c03f83ff0e7a56c49a8426587fe187437686f105ce275475f8b890481033e067822906d503ce1ff943301e616ca0f1c50108da283a0cdc6891ee61c0c41f80cf05ce13f44ea40cf87fe187471b407980f244b40674149845a08f40a440cf8ede2dec03c80cf00b20f846fb95c315d9033e613807980f203cca1980cf086103ce2398501141d01fe321807f2091033e1ff937512fa262c1f7407f81e61bdc59140798d262dec03f86df28da1b6400e807903c654e43b7805907c2033c25b87bb079e1a243818e512a4a1c6c19683572476276448140cf96f61dbc349807f28da1b6403c81e300b20f84067819b0e0620fca698e292af9078e3498b7b00fe1b7c36c801d0ede016403c83e10c3a078c25b8df307fe0f3c72887bb0d123dcc38184b90ece0ba435f871b1c7e28d40db945283c72dec3b7869300fe1b7c36c805900f20f8428680cf200a3dc4078819b0e06403429d856510b221ec19487008337066c1e7828e8337190c1b79008819f2dec84d876f0d2604f45ae828f07fe00742d9828e80ff2dec3b780591ffe01e603c8229046a052403f801d28da2fcc4ea86bf0e2e13f499f80a904c901fe03c8229046a0524349819b019e2fcc38b871b1c7e01fc054933e819f18740498029019e03444258120833708a411a81490c3a020c84d84f328da402c236819b28b6275427e826482931e140f1931d012e13f4386407f97e61afc30e8693092614c450781cd09fa10c462183f280f318745bd869302921fe40be807f0b8a402c03c819705860af479f8f9d1f6e092c0ae407982921a4c03c878507fe4324366865f096d01e60a4817d0d26)) (q (ReplayFast.packedGroup 6 0x180a18cc3bb17220c6411e924f09e10c661dd8b91063213c41ccd4ed23650c6618c8cb1037e0e6432b8b908733143c18c8cb1079e0e62287c617063232c41ff83bb0f3249ac9664319863235a21ddc31919ea0eec2098d6718bd0eeeaac8319a56a178428783510f360eec65882e30e0e0c622f0c9230a1d0b6e16d83108ad7294408445138f3629921ddc3bb0832317a287cb91073218745c88f7709e10eee1dd8237078a101488f43bb8a1e1e6c1dd83f91962427440b888510c64c7c6b08b01080a0d246c39483281a4dfc6c0858908ba490c3a28d892ba21eba1ddc129077642c498f8d608a1f01645fe44f18dee3622271c23d1ee512ce6068079183d12a68f7870a893f323c2078ccc8907189489c93f488fb036c332858688cb2a7c22cc6f515290fde37b8a7a876303a453043498786316211dd1ff16fd037e1a4823b01bd0c0e11e86a8859f1644315920e85230874a9d42818b321d8ca6494fb08ee39d4a7240cf9026217c14840c3819e0a0465b80c31a1a042407b80c31a1a0a0465b8109056f1d14202879b2486493c33191ff047a29e2148c3830e525032140c4131846030c686827ba1e20422061c0c318ee103c0618693196e09ec63c86f714ba2d5213dc6f716aa03de1ed84368187030c4ab8d0f01ee344436c86f716aa0c84134915103af0d6ca9540f781ee32dc8788413184503de07b8d1107b61d0c1aa87fd275503de1be84650dee480c5aa40cf80b22f1a061c703107e423406193d5268a147402340c381861a2468690b918f2494476140c38d1223a49854015802a030a057cef520da19a2023c0f726ba02bc28591ff249e155453c871b05fa011a057d35d01ee025c3a281d70e361b9435386a90e0601540578257056e55b44c88551076213c424740af81ee075c38f87930e361b9435393b901ee075c883871b26ba1ba438f87930dca1a9c38186a9239a015450080af091e025c181827b05021e0c81d80cf00b90a061f08c0720163e9435c9555059d09ee354871f0f060a447a88280815f0c0c07b81d70e361b9435486a700aa4d742aa871f0f0647340ac80970e8a264413d80ae876303dc0eb871f0e361b943c993b90d4d02be30291932a6e07c424b80ae860703dc0eb871b26ba1b940ac86d7012e2e8402e86a883af493c0eb81590dae4d7404b88ca83c32cf437c8c8e83af1a0c354935d012e07843c2878b03ae0c0a1cbd4a3165107860f08711147905ce0ba899102e507869ae81e08607181413dc5a900b9078634191ff0dde01544ba92d483af17fc92780f70e2e1b9437480970d4e112c13d864104263dcc72f81d70e8a017415f81eb2b060784a9e427b8aa6025c71f415981ee025c3cc871f0e2e45e42aa86e50d4e1aa43e1805502b2182c2ff910b1149056659d851304f63c5a07bd1ff249e03dc13d80550a920d9c3e140058a86001207bc0f701ae042207bc0f7249e1a0c04b858323022fcc3cf9343008d03de2a491ff0f8617fc927805501ee117434185fb0c3e025c3a2820d042618e432094a909ce48fc18183b10df61c0c38786e924d64b841cb845921ca1ce41fb8405180a300c259815888b301543b6908f11ca54f42544397a47e1d1471687410e961d948d2940f072e0ad47e38fdb1d8a2bc4401439783d604a41cb80130f224204ab843b181b247fc927805508961a0c3778f8d12ea40ec9694303a49e1a0c3a2871323f61bbc181804680c30184047853d22910bfe18d886485d707d40f8811716d1097e349876f04f2007400986df1ee60bac223825f05fe01e49b042ff85fe31e4193c3ff08f90bfe2cd86cc85d71a4c13c87030ede004c5bd883f1ee6186c39b8e69029a052c09d814307c201e417585e12846096412f86d3255e0b32175c2790e06004c7348079029620fc7b9907905d61b4a13cd0b904f201643448b7b107e1c0c3b78fff219a423462786ce84f30164344916b16f61c0c41f8f7314e204f413c807905d20b8c5bd876f0d12186c19386cf264e1cdc17f856b24ba352c4c5801f07c2190c2378f2f1ffa403c0018be30b9204a485083698dea30c2193c45120f214ec4c5427980b21c0c41f8f730d12186c3b78279064e111c3698c970e6e138c38d925d25aa0f84166432789020bae12f896884f301643b7943b1ffd08f60c980470aea3bbc28d8b7e808f08f45bf804700aa064c50e823d16fe01440268279064e064c17383b10036011c02a82eb0f264fb41b4883f2375113632c84ec876302543cd83b103d606dc1a491810e0a1c5a1d8c79b045608ec48142eb847a2dfc028804d04f20b9c1ff804700aa064c04a82eb0f064cac22c938c85d709e4173823d16fe01440268193012a0bac2268059042e08f45bf8051009a09e4193801b06d220fc24182e7008e01540c98269012a127c3a683b1059e0cdc1ab86972a722f943ba946511520d6c39e88130dda1c4c287882f07022eca34bc9d5045213ce2b787f8890708f4537444d847a09e4226837105ce0ffc5bf804700aa064c04a83f108b308248c084f2889b09e4173823d16fe01440268193012a0baa1d8c05907c208a46a242eba65607ac0db91810ba20d5c3fc4279847a2dfc02392d506620b3c433823d16fe014412c82eb01b21e64064879b009a4cac12383c91cc908f60c98259012a47fc241823d1f5e064c04a825923fe) (q (ReplayFast.packedGroup 6 0x5069f68141268d1486143908888d32eec29084688a6f103c19b452188ca359c33e446588ca2fdc82d846517ee43c45dd846988262e72232cb1108ca11a2238d289021111a637b8bf488cb1dbc23294ed17ad119637c8b1088af166436642db87fa0d1416d439f8e8a1a0c1818a6507310cde19b8457249e0a1c2388b36866f0e7c02c8ba900260cdc65386f70aca2cdc454888d102614dc13483810e4e11a219bc4650a421b4c19b934508ba233409e8c9a88cb119459b86f708e2329a232c01319521d3c3b988a910be204c44685210da601645d4853704d20e04393835b08d2329c3a2827f052647fc3418d4708c914de02c8ba90a421b4c19b85370aea217c40980671e6204a422e90e28a6f32249278c468a4301645d490f11956148429b8ca70aca22a427b86f7166e0d3c13481a31ac5159600991688a6f0cdc8788cab002601645d4944319f232a4134874f0f7d148619b89b30a422944653452182520cdc2fb8d6288e30cdc37c851b191111a619b86a30dea11749ff8c88866f11a4084833688d3416c63590f10f950fde30c8686866f11a45608059194e0fdc6558c7b0dbe05145d48521025211c463586f70eee2cdc45488b324ae223441982171eb210a41348337262a4cdc39382dd0d4611743fb4471846e495c2384521a1fa1bdc13483d1166d11a663d8ca700b22ea41fb8cab0dbe1ddc454885f08d21bdc59b8145069e148413481a28a4318643bb88a9111a1bdc59b89b3262a43f439381290d4624cc22e8eeb00cd11c637b8b3688d31b4c233937e87ef329c0a290f107ed11968a68c9a88af329c6b183f787ee416c3e58c6a889b1e4c3a1906a87ef01e465541418f2611ec9a5857502810e7e8788caa8387070c771437b9b5238242658e0085cb1bd455c4113915221c48298abf081e2b2a07cc37b283d034e1728459073e2a7c0ac80d308ae0e7c54f815901a6044c3a288d70f261d8c07c907b0d064f3c81d889928361c6438f8a3513790e7e1cf886307ed0e7e069839f089a2a8a22cc2e508b211940ac847088b32a54551839f153e493c37c87fc85cb0b9454a845908d22a8c1cf9289153d11a654a849910cd0b96290817f285a2a4c54f82e508d11486551839f285a2a7a234c4c508d22a8c084839f153d11a626286190e8e1e4caa89359227a2a4c22c8a9508d239e454c88d71542128430c8155097e40c4321859b07f63e0477944698c32235c0ac87990af22a7c1cf8aa322fe397c72644598a1a116454f81090f264d9c547840f083211a45484471a7da034a234d0e91519115e1728a9f02260422172c39f05c90fde1cf8aa302260fdc30c845687ef0e7c55187930e861e3420583f685cb4fb45514113a7da2a8c1cf8a9f02264a2454b4113a7da2a8c1cf8a9f02b22a743a288d721c2044c548868323fe15ec3548471153626442098a8c82274fb4551839f153e43844888a9502b22a743a288d70d0647fc2bd86a908e22a6c4c888091005034e54b8a9d153239e42c582e511261e4c4558a9f0a421e4c262858b0eae2354468846108d611a454a922727c61bec42f93f5090645948e788c11186044c43588851462195429b80f10aca215c3ec87a3113a19e406948ab95324f8c42f88a5a55642a2449ca9915460e7c54f92ab11990b9654b8a991cf22a74549886d1162224c551839f220245a454f8aa105ca493a449c86d11864fd437d91af154242dc43ec55d27ad115e54b8a9d1526119c8d78aa108ae2a643b190f121822a342098a9090cf1bd454f4863873e4a84551439f87ee21041cf8a90908329745bd4681a026166c03281d30d0120be1fc8b7a90132a8c5bd8497153d200e37c8a7a8ffb0a1c53d47f9874a05da3f6c05917a11aa6acc86a88fbf19348c4871c8c2b397ca0541598fbe056430a87450f3215e40a4878c8fbf1a0c0ac838d0cde035ca7641598c2e1e6492787450f1a0564ae18a028f872cf42078b4e8f5f1ebc3cc83ce8f671e3439983ee8f5f140c922873127e110e621c94a708651db621c94a7203d1d2e02c8b9a8d8345f4175421f843e237c32d45ed8bda449c32943798d064e6c13f829306f21424018457b8b1a1fba271c59b065a35f49d4824088ab15ec881444d889a43c4546444d9156104c1aa8a90873f104c2078a8d1ace2a3a172c013151a3094548840d151e042c27141418e3e0b0435394b908aa1132072c32d0a060e7caa680e5015209040a082e527291aae2c686aa8b53187420580ad0b520c4a14bc74f10fa1b0200dc02f00360a5a369c6d30eda1b4c3a5839b13291d2e8788c3e8da71d2c6ab86d3092e2dca3a5cd5b0e1601e437a8d268e171c2c669874b081e324a3a5c6d31ace2dca385c6d314ba2dca369c70b187e1d2c6698c251ab21ebc6ad8b7b1aae1a0c36947af8e961db682d8cd28e972654385d0f10dee355c34186f929d6349a369c05917ba1aa413492190dba340437c838d1a4d1a5e0c894748cb347549708bea8c7322b47d588088bf744cc32145878fbe21048f5418f8a4a161c309848c808b0454022818f00b2054201ec7b3229600f22f0d48929d90eee0569013065a140c9c995db0de21cec39e872f0e6a0b7434083bb14ee0c522d4c1f305a64e82287c1bf0cad13c602c8bde865b06f42d48680814f102c18a830d014e0cb20c0c18111250eee30e954d1272) (ReplayFast.packedGroup 6 0x122e37a8b7b00f21bdc2458cc716820dd466090e102b6126e205850f198a188c2bd873d29d1122e03c86f70916038c52c448b886a131437b813d00f229641008413185d080603c8b7b21c222a445388b110e2417c4428413187225dc4bd84751866026c97590fb1b6a1bfc100897888eb143c0ad443580f2104c61a436d8e4a1a8a188c6df1a590b7e8b488b1110a1894a2788a7102a51141948fd90d9a4cec16ac49b05a90a0629d8081037e0db4129c97d07e907ee173809e83330ffc2cd8081037e352c2df897c829b1e7c03240f98c3a283c29880a91131037e3cd822b01bd03d63fc868681c739ac2cc928508160dd430d90cd01c616fc07a814d027603e40e5810905fa41dc0ff840b13ea09040cc8c7903f612cca0f41fb88961124376870f1cb90666120847505bd03d60cc808501ea07c207cd4c9219a186c95181cb0b321d8ca7284490276416c86a840b01c616fc1ba874703f61e5495e86a505be3c44131831301f24efc14040e3869e39ac0e9840b02760c4407181cb04a61e4c1ba90cd021207fc1718c79181a307c36f900a81c7186c3a380e30f360d449d5843488eb112c9cd41fb881647d41ba926b03f5032606480c70ba1115e8bd8314886b57647c94375a99211fc02c840b13ea47b43a3861b08ae0b84aed870706364804a94821486e71bd46bf431b805e1a4418d434d812a224a18dc2e111250b7e018897d05bd0bf63cd90768397166402c847506e60dd473588670396025c4ce803108a220049ad41cb88ea1cf41b983751cd6219c45583710ed6102c2cc86ed0de6025416e80311172122c2dc844908de536c9a085e50ab605c472280a106360d3439e86ed0de60bf40e5431b8c6a260a0e5c55b087a072c21a877b06e223d418d849e9173433402c847506ea39ac433859926b522ae44c86f3012a00c4239943e9133025c77648679cd6012c43348938dde565c379486788164f1a18dc6f51e410bfe075831b213e0bfa23ac4751cd51a96a2f803088eb1dac09d834f081616643a392f702960c8a0d7c74508ea1a940d7422b84563e4a1fbd4a707ee1d02431c55711412166249804f06291f6e8cd811f0fb5197e32f9517112d202650591ba90072efc6c147fd80b22fa23fcd09d066d10ae01d8cec87c31e4c9e443bda2be0cda1cfc79b073d0b96089879321761d94215905b022505ae808857f0efe540c162816b281507fe02c83e082271ff455e8ac71006044c0ac8337288a1bec94f84f50d9a2afc42c804682272b0c433811315861fe41a4811306a21e6c56188031012229c82f8ac7066e313455f831f05c9044e56187f910061ff455e8ac711ba218c19b901b0df6219c205811307760b92089cab5158e1ff455e84150c4a0e6c40488b1110a2afc08985911b6a490487d8535077a03c40ff48678dee29f2431cac310062024453905f0ffa2af456386f714fa0b940528abf28961bec96f47f98ff22b1a401cac70026200c5618b7b0855200e563924f04d2004c5528059277a034a3fec80315861ff49278047092e5622404d169158d1ff64018ac3158e1a0c3fe838d06721b745628fc122791ff64018ac30d06202455d8ac722d21ff419b857b15de2afa3fec8030ff9202640190391585200e02c8ac71006034c37b8a7d22d222a442f8813111a0b944048abb108211742338f310aea0ce2420d0e30252019c134920c90132b1c40182e50dee29f42059169114e417c46e8a5709c60cdc55f809b0df6576c25c48038db21b7c562813d06711ff60ac8ac28ff301e417243398672064c02c83390616493c13480d30ff24ef456d47f986720c2c3fc90e923fe1a0c3c985f9184a0d541ed910920de2f2a3fccac921e2104c55443399ef20ce456487f910822b6a3fcc33901ee2b2219ccf7906722b6c2078ab7121e0ff4a4443398ff20ce413486f715020c842078ab68ff31dbc34980130db231e456c810b1ef10ce602c80d30dee54bc90c8a81156e359c55442818932532419c82808ee31d443b888b1110a4ac4a22862503fa1bfc37e94e70ca51e7e1ff861b037e0f3c32b94968e9f4be486346cd8ea24ed2132c40b04c912e630d84b8863f4ba418f436f8d220dba331d16b0f3d0fde08f87f8878b4ddc1fb438f87920e3a1cac3c5298104e64d5813886db02544c5433988fe0ce21b3c79907290ade262836c84f704444cb4193861609ec18581090f26506c3a293cf249e125c06b91ff056e064c1b38c0f14f24d64aba448982525442185c30b091232ec3a7866306a50c2e69184891976208c5e6830b1a064ff425a8ad689130c2c68186cd18fa104c614837110121ebc2448d150ffa348c2b283ff29d11ff620988d88913187c3668c7d0f5e12249318d1a8617200c65d87fd061643c4691430b8d9a31f44018cbb13f227fc4fe801322d2229c45888b320be221441988090a1a1ebc68a88631a36026c37d86bf082e0c2c10b83ff1d5616ca431c6cd18fa215e3a395c290131d3c1a948038e9e1b3463e942f06a51d3e3a78cbb0d9a31f44ff8351044618ec026952b0e661cf44be939b24a21404383892308fb03ec23e8b5a8e9f1d3c3fec41318511f2e399952a8f7f14a418a474f8d9a359c63e46cd8d9a106446c46cd87c631e420791a519751a1e33e8bf708d2119424b884117e919f623480f708c919e642f88710d55)))) (q (q (ReplayFast.packedGroup 6 0x2240468fc31d5a4d54ad881db03a607347e483411f120e54054804f106e1ab40dc8a5f124a09c433e4395811a1d0c1b88765011e3f0c9aa808706de00c21a0c08d1df21d0c1b88765011e3f0c9aa80891d5a021c02681c9006206e412b867d14a618ac52295cb254623bc09686d283b3541c09141c38172048c48581c313ae1ebc37c89c6838702e4485812300b2022c047894127d6273431a923711c221cc43086f713be531445289d28247076409183cb0116023c0448ec103863d2a198c3cb1e9507660ec8331082625aa198c40f03b108860ed903e83b3266420c897083733da47e241238372048c044808d1d62070e0ed81d9207d06e6091834104420e5405c86e901121e4c8d781d50e32152437483312b3a041c017895d2a5a06e43c588370aea4a9c0e186b70d6a3a9a1cac6e927ad0d0604486e91dc2088605c86e90681048e09186e904410d069eb86eb03921e4c2fc8f628443048c05c8331011602249eb93312b3a00648d781d503923a3474e86b71d35072628f8a4a8247022c0468f44817302e4044808f1daa048c1a087bb01720e542059489011a022477481c91d0a3acc83c82211d5e172425343958dd2113409183410f7602e483c84c703920884298849f072a21fc43e86528a63129c044878f1da6172474544c7824602e404580891d321e3c74e41238f7602e4845812301b6084410682131d2a3d84ac8864282471eec1a080b90246154c3244123a1161d0c74a8123024a1d043248089011e156c2ab86891db23b340ea86b51dad12ae1e58ec0868302e4255808705c60d043ad8ee88957021c31d82e31dd206dc41d44a793a6103c4d640b9817202b425390630956271c209897b06e2207a255c6f513be207c1b880ba894f102ca4980ad093e129c50986f5092e2952253c7930116023c93f8879104a129c4cc8e4b083225049418970894f103c20990f112d5127e29b89da888301644a040b98f2602e21cac39513ae103c4d7439590de0a2e045808f24fd08860e490790e861d8c25585e914d2036c30041358dea271a05dc413131102e60ed874320d102de90b800900b202dc30b80870f2a4ab42bf8614816f1e5405b88ff0df22524043910e816f54fcaa383ff017602dc95083ff0f2a02e409a950307fe267c4d6808b0112075414584a11d9e07647a9413586b204a401140b7825a0d644828159016d02ee46786f702b223ca05cc9cd13521034877897e816f04b437b8359136902c637b815914e50026684905b093e023c045853120b6296c09a8a3f246e21dc46186990d3623ec34e89bf0162293c1ca89930eb21e44439858d110e08dc05b892d0016002449a86f7017219fc44a40b9817602e438040b78a62416c045808f14b604d451f92370d3623ec34e89bf0162293c1ca899310e61634443887711861a643ac87910df619dc5398c71073d02c6220853120b61a744df8699011e022c52d8135147e48dc438888110e621ac430858d0d3623ec21280b1001602ec05b91670eae42fc85485f329763f64a1e8129098e51cc4b282210fe6451c3ec84a7113a1aec443469d811e022c298905b14b604d451f923710f22094725849e8d3314c4220905b0c46296a09ac5310882416c34d88fb026a259452d808b011e1a6234dc4410a62416c52d808b011e01644b28635147e1a6693f8879104a392c5d689be8c6b04b486c435986b2392a298d05b0a6116fe047808923ba3aa22dcc1bf0c2210149d5873307e114c64c78a730dee24d418f86f51455127e02c896488eb26fc3d78a2b0dea418c5394441a0b6299a21ac23d08810da610e8db4828b1bd437b8b7b00f23884100816300f22dec349876f081648bc13292850ae21fd41b4814518f10da631e90dd11ca4f420a2c07904022dec205922f04ca186c7c0816304022dec03c869301c6102c9178265250a11740a287f50ae2267412086ed0df6406c2988cc284cb1cec2cf859b0b3a0c6c6308265006105165bd82010dbe01e434980e328aa1dcc454888d198e0da433b840f0d46266c0a24369840201e412f8d3e84030da410086f50869080637a849f06d2058c03c86f70d2611d425b8b510216080223ac49f10320da42c6807916f61bdc52c841308ea30ca29dcba31616143c5ea449f86d2058c03c86f70dea33dc61786df093e09a490c85b8893f2d84617840d0642320a1b4c16300f22dec37b907d00f22dec37a8b41182232cc40c858d198a143c1b4428180b22ed20b1cb7b02c601e437b86f5198e2d04608828106d31064631428fa482127c8294281850231c437d901a85032dec245816300f21bd46614163891601e42098369082601e45bd81630a760a041ff922f0b7e4f7403c828f0dea30cc555821d11f116fe03c88b685030ffc91782808a771bd40b1861b091601e45bd86f70ede14c42078c01134a2cbc147840b03fe1db4a878ab88a6330c42068c8482c7122c03c86f70a621b6437a81630a7634cc618810b0832321229dc0790dee058c36c853b210e042c695453ba0ba22a442f881300f214ec34d869d2152457c2dcc05917a514ee03c8413180114c637a8059091601e437b8a590a6214ec2098b968a77143c2058777115201e429d931524320d6c6189239186514ee3a6807916f61a64a95835b0826227c8c2858b185d14c603c8b7b02b5127e0d684f50389) (ReplayFast.packedGroup 6 0x9a4046808900021dbc238408d8002204c1c0872727b2223437b86a300262402044c9290df2287a001c0ab00020df4005881301120234001826927b202ec243848508f23c345bf81b921ba004c75a40bb8016204c0018269070e04a449983810e52021c30c80ab0b8201942cf805d0175045e27e854f0dd9000e00586190156204c00184870d5a43b408b8503017721c4045808f0175045e30c8813090e43b4438808b011e39c40258065017702c437b80b78bea2482001c00b02aa002c05b80bb0c32021c00182e90a3102ee043800305d241ca001c35d0e4e021c001822103ae3ba408b8031249e02ec0dc4221810e022c047808d1e861bcc08b824083af021c29186ad037202ec83941b984420002001c35d0e4e18640008087108a06e40eb8523000602ec110c0791311075e047808d1f160dfc77d41b981120234750837f1d0502ee0008013010e00ac57a8691055e38ac14c81d50df60a5a05bc00b1026021c1c18129108a02dc48a836f00fa000403c80ba816f002c40983830252477a055c813010e0b8c05b8a25015609a4091c1d7070102de287800b102602dc134952b0e7e0d6c39e83830f8a406205bc8130016000483180e307fa21c41c0872901621bd45088a13051e295c50c40b18116023c2fa8a548017208411081230016283405889a91c4a02dc0888a368163392c05840b7801608845068123037202c2005c2210246002c05b41d980b2076205bc08f011621c491b8821016e284c28789a31c9601644a440b7811e022c438923704fe29540dc8059016d06e6000837d0372359c03c427f9042000404780890a06389402c81eb00f202b40098ed683b30a2c03e400b8246208408880590d262524725800a8247048c92781d91042023c0458871246e09a402c8813051a09fc4a48a131c96070c244838684ff1a0c000876f29d50766091868300021dbca758a0c824709fc0ec827f0dee245c091808f011621c491b89211042392c3d7890484ff21c403e808b011e28dc50f923714aa1ebc20789b484431bd4110827f0526493c37c89288527023c0458871246e208440982690df2248402c88ff27b2392c4808021120909fe047808b10e2088491b8821052609a413f4293a49e2954287805903d509fe2868821102609fc02c829327b2392c4c4906312d50a4e438807d010e256449d80b7081a0de449e427f84fe016403e895920c60a2e207893c84ff0004110808f011621c491b882110260df472593fd07020d6c13f8a550a1e07aa13fc0010ede021c149827f20c6044c0dc81610cf60422110c821146e1be448e8059129a392c83189a883b31bdc48e41cda1c2000203ec07d0516088402c81d9117e0cc40008b7b14aa07348b48c2503aa1b7418592b51eb61bec04d8a5e866300040e685648517088403e800122124ad424b924f0516004c8ff8c2520da191c8c181d51c3a16fa145c1cd22d20002110c1cd000215940e6807d00022dec4c790591311073603e88a9039a088402c882105160cc40008b7b1042004c3cd8a650e621cbc37a83411c9609144d14341800209144a44331905e0002145c5b903d50886454805903b321c40ec931f037107ae73e8958837321c4410808b011e02dc0f58e4b037107ae43888211352392c05b41d9800220bc3cd808b011e295491b82a5146d073624b80010ede0e7a0e1c90510e2204c045808f04d20e0437c8729134617d4ac48503135d06e691b89ae816f022c04780b6826b268c1e289a8816f253491b895280fb00040dc815913be01f403c813480fb01640dc815913be000437b8565121622a4205882100fa54ac05b41b98002070c43a89df028a1bdc485805910ea277c0008d67217206e20e1c001011602340e189df028a1bdc48580591282432c6b3899883871104000876f01160234865899920c6242c37c94ed138d06e60ea8d37016d048e02c88fe81731bdc18540b79282392c4cc40b180b22532005c9a320c6287a004c7af14dd00060008009126a02c40054009800202e400480870116022404680ad05c64f447478a2517fd0026000800913d2103c4df400b8002299c02c89650246296c1458879104a002c72589be801700040058935016e359c4c941238002002c49a8475001200044f4805912ca002c49a808b011a392c1ac90cb104204a4134882d1eb228ac37a812280170bb40008a67016e264c0058a5b0116023c85c81d50eaa49fc311887711861bdc3c88a730df610d4927400b8002022c046805912ca002c4df90cb04d209c4091d24f14e5002e00083cf001502e651586f5092e29ca05bc0010012104c4f4400b8df228aa000c009016e02e40e1800102461d0c3c993590826240437c897a80030e543a1812306e21d940009355068207640dc86eb2822439c2d54001811e0224255812300020ffc11040018116023c19881cd02460dc43b281d907fe1d0c0458089000207cc74881eb0c3a0f34a9c8a6880030e543a1812306e21d949aa834103b206e437594110b560ba40438031008602a483c8837079617140058001011638cc7a483ab1e990e5609183ff010e005c01685b286834fac09141cd839a0f2c045808f01123d2c0e98ec0839b048c0dc82e906e21d943a1808701124d54375953d0062012c1e58ec48373048c05c81d900b20f2c1b883ff07ea06ec3b28743011e)) (q (ReplayFast.packedGroup 6 0x457494240738a72383c29f903d0a8e411c03980b71efd01ce01b80bd030a01ca038c539200a05f40ca81911efe14e47848037017a4662031c5430a7240b429f903d08a2151c8239005017a42342a892c3098a1b1c3628fb300c605f40ca83b11efd018e7078b6b07ee3d5c1cd84230dd23f4200cc5390a8e006482380190a7e150c2a380bf0a660bb40318e172086403481a845100e20f7484690970bae02747878111006a3b8401e8f850162290a088c45107ba425c84685d7013a3c3c04b8e171ee6098c0888017023e168a088c111111e0ae47c284271fd904467cf86af00d63ee4125829f224a1ec4adf8f85020a082c4ae82ca813b025c70b82ed022a3d947888ee11f3e0bd47f6808d8572111a038c5430a8e40d4806853f2086109405a80bf05da13142709025007601d43d8912500e204540c88f651dc202347cf82f51fda016415c8fb90e2a21941cd9456811b025c1c88e4704b2097437740718a8e14fc821900d084a0bb47878071006a3b8401e8f85020a065410587cc80e3151c05a84c50a8640d42709025007601d43dc888b209601ac7cf869f00e23fb417786e10dc63f5c3578013259501c62a38f9f016a13142a1903509c2409401d80750f62449429f9043012e403421280bf0a660ae47dc824b10ca0a7c1cd86af0aa2177403881671c7d01c6aca81ff21764a843c187851c81018e00c85471e81006629f82ed00e2018c00c8f271e7201563748f2505e20bbc74480351e35006603180710a7e006417690010dd256cc7ca8035809a072200cc06300e214fc29980191fca00d47e7809506660154082911880ab467c88c40359c1a10941788ed501f6109c7be8195041646e200cc5430a7e02ac05a80bf05da01547f580352306072428f8faf1fbe00643748f9109ae3efc910824d0f6204440468fa0806b01546f385430a7e02ac29982ed0c3e3aec01a86e90dca3efc751809d1dfe00f47b68135820a082c05884a9060229242a8409d9bce025c05a80bf022a06441c88e4728ea092412b8fa102221ef404e850d20f2023c1e34111a2ae449416c840d231901562a1853f0156187c17c84510dd2025c21286e500aa147c9ca81a7084e3a7c082820b048e101c02f83dc80ab1b9417684510dd2025c05e9079026a0bbc0888ea31b7201540d384271d3e082c5d08172821b22840ff40559dbe01540288ecb1d0648b43d887e5021a069e0ca84271d3d04366dc85eb011e3a5c1f3810c82230bb40e48faf002e373c0888f5e826b379475881c9002e069c088c195041602c48cd92fd02e9040604c8ea305e23f2ca0c922d0f621f940808efd022a1a5a080c5eb1bca06c47a2808f032a00f47b540bb85e200d4286851d1f96481491640aba0523f840558ecf05e21ba47e640ab85da072402686e91f2e0bbc7e6406380e214fc2a185390a663cec031902d060240f42a885dd200a3f9c0558e0f016f02c4372874081630e9408f919a80c740147f3902d1c1e1b1c36280b1084e3dfc0ca820b00c502c63628e0f0bae487c1d287db0157109c7bf40718e2614e479d9045084a1c4c29c90050c3e14fc81e8097065e14cc91d866b1efe01c400982ed00b20afc1e483cb1f36019410e846504e2493c6c240718a721c4c2a1902d0a7e40f480280b50a660afc7cd8039012e0cbc91d8f7f08a21c4471f88a1041e07fc7ab86e902fa06447e880711e120f9c3d887e522e100f601e95be811f56545b583a525f902361d38ec88117393c73786bd1d01022680786b91ff5021e2a6896080cb019457181010d060224032c08715a6016403282690116298c1a881a2811721d4032c065011650b457f408b810e2b4c3cd80650e8e186484c8c7280cb01940438ad329c20ce43cd808b031a023420285e10c3a1e346e794051bf9023622e91ff11c5022e0438ad300b223f40888bce80cb021c569879b00ca2bec1aa87af15ee0fe4559808b00b24f64069408b902e221432a82171edd01960438ad300ca056457f823318e5021e0438ae302021a0c043808995c61be481d8a8a810f021c20782e4810f0ffc2f08aff010e0b8c6394087a7f64642040c1290b5101f61ff81bf01021a0c354830304a501960ac8ff6801719e43eb888124e5000e31386fd0fb9000600088a9039900060e6805900ca000c00588ff00021dbc04386f70ad62562032c0650006002c438807d084a000402c8f4f08d2038c2878951051e254a032c1d9000720841be8e4b0006019448286f703d6070c927406580ca000c1be800b10420234134808909fe07aa044c00b0006019404682ed0c32208472580010e8e22bc421808700f20e6c00981cb135a09dc3a8808908ba121c23c8473122a267c10281d5164e1284827891309ba15741a7806b05fe38c2044c8211c96186443888130116023c34090ed0111023628688211c9600041be85ad10e2204c446808b011e0e1c1c093d902521c9c394896b026a004c0f586a308ba1a04044c5f5135d019600188211c960df44d186f9120a1bd424b81ea8007002c43888130116023c0558003011202341348387070204a4394806501621be42fa8a128163022c04780b6811b022400180ab001621c4409924f0c3643b404680bb016102361ff808700ca06fc040814b027625f499780308113000c055800b011a493c04480bb8dee1bd448b408d88ba) (q (ReplayFast.packedGroup 6 0x68c056826922be18ec64f411d989604742098cde822b2df408f8b7d022a04d608e8cdf21e2104c6254115822a0c6208fc6f71ae1047682d8319023e35c45bd811d1ada1bdc0a38b7c823f0c6408a849716f904763fe8319023a35c408a8b7d023e04e43ba88a91026493c134915f20c6327a08fc5651152204c927826922be074464f411d86321ff432786f716fa05141a5811d07f2327a08ec64f028a004c37b8b7d2a5e1bd413481a31a65045608a86f91a6504563b794ec82230ffc2d940a7822a044466b811f19b2029c5a193ef0d06047402c924f28360a343538bb5026a1b7465a847b0df2330209ac26919a21a0c36989cf22d248643f787e3182606bc6a1411d823a029c9f7924f2b12140c3f1411d814e1ebc3f140a7814e09a408e828719a9029e08a86d3026a1894667862319a2187c4e780a70c222a9c31f883a82a312844894135823e0d3c66c811119ae1d5408a86d3053642b437d855d0e35047e0888cd70eaa04543698135023e0f844f5855d0df644e43c8411f80b243c4609811f04d22ed45a18271249e335209ac1150da618949f68cce823f045436993ed199e1e4c5da935327c5047608e8115028a33643c987430dee1bd45a1906b1981047608e90f119b1047634993ef0aca22a44098d6718ca457c140411582b2335408a9407069e1bd413d8cc0822b05649f741118222056466a92c102221e641a7931a822301645da91af19b204440858b430dee33549df826921724ef46094111907e1c0c66c811119aa4d14ad0871b0a3a3f043f14111a1720512086ce7f1661041e64188cd190904062e58c94819f43c45968b3d0026033c2338907066e233440c86f50eee2ccc2c4858d165e22c459a8885290a0392067c059160a2cb423386f50aca2cbc4548c2710be4dfc172400180021dc2060c0010c7102fe00091d8800f000400340bd80020a8a05dc001259102de00092ee816b00043e840b180022122055c0010c5902960008830814700043e3409d80021e92008c0010021025e00087a0811f0004060407380021f22038c001106901ae00087ce80c700043d3405580021e8a028c00111690136028804d0f32004c1a491691152204c410805504e2018c035834f0642199420591f104f62fb439782d305ba25bc46d909d248e04a40d68afc80d72cfc5a9874d081e1bd49c58b2d16a2028c5ab406394ae1d1c028805504e20d2430b879920d2068402fc40f167d015602c805502fa1bd45e188a30af238e2028c01300c61bdc02f87470c2e01441f4406380be01563a3861707d21bdc02a405f809a1a4c009805900be2f1437a8bc30af2018c6aa8bc9014a140c3d7858507ad018e02c812900ce228a02fc0130dee1594a9788a909ee04b45a98d6718e90136134804d14ae1bdc009805500a345a402888a880ab01642058b0880a3204c8af81a0809b09a40be869300260164026916911521bdc584923116a501361768665069e09ec2468e011bd637dc1b382b51b5210ac6f0404b8dee2d1a01ac6f5198900ce02c94f480632dc437b8d52805704b406740198032018c02a802b0e2614fc2a180ab006240047f280b50a660bb401a809500663b5417a8f9904b2012c7be8059007a3c1c08a81911c8d012e105838a80670ccc373809501f6460c71a919f041e3df47aa804d1f3207e478381910096292c02c81151c1a05449ad8155124e10e4180803323b60e6c3578fb1098a0a82026c04d047500d617691e51f9e0bc41778ed51f32013402c8f0c806302d417680311bce1ba46f2917505e2373c01a8db8806300c43748f728063150c29f80ab00621c1c2a8816707ba025c8c04033866a1b2c961826114d500c637286e90a8614fc055806b0a66187c02f95b300a2114404b8533006600c2028c6e5026900c67df8ebb1d4656cc7b6803d1dfa045402894750062186c12b825b1f4201c4107808f24b501c67a38f0b03e2108c3c2839b0219017e37286e908a20bb428f803520f23e540478611125e4b0c1654033817a187cad9805f1dbe00cc28e85031d9648b43d880711d2e04741078d7b2b2901c68f98eb080673b7c75182ed20f217ac0478e97078e00cc76591ff245a01c43d88efd0fca06c202fc0b5017a187c1788fd5017641e40478101078e00ce27081ce8057015403180190a7e150c2a380b50a66187c8f08e1700e640d47f680332bda00aa019c547201a02f40be819503223e148c38f0e8057403404b809d1f0a041410580b1233e474c333802b2336223c0ba839b07523ee42eb80328057114404b802b002e2e844f3883720da017c8ff88a1096605bc846409d813a047408a8f5d03f23c3a04ec09d07360e9c1d283a91f7200cc39d86d1060100ce04b874106461a24375803307ba3f5c26291c0813b114404b82ed2b2a07fc0bb8f5d0ec6175c0fc8f0f1eca3c44a8240738a8e150c81a854700c6015430f853f23c200648068451020e151c04b85330e2a228495a82b9068e38fc8cf820f1f0a3d740fc8f0f032207fc4d381710aa101562a38f410a7e3ce403182ed0e2601547934071a8ea0e448e54063803214e479d853f0a8614e42a39005208e40f48168e0f08a2018c2eb85dd00e202747848073098a0f7490f83a5016256544c38f7e813b025c70782ed022a3c447cd86e50e8218cc1c480c70dd23f441798edb2962) (ReplayFast.packedGroup 6 0x9a416691bd068e02dc6ca803902e205d471f81779136156475b41758e5a1ccc0b941718b8a1ccc3988dd713e613443898ddb01da214c6ec85551c7e436c95c40b786aa02e4051874302ba030c18c816704d20b348de8357068e1ae435b817502e238fc51681770072063c7058e070e260c9410380b71c05063e44d916082ef367c2ac8daa82eb1d0c0ae8319014602e41aa80c302ce09a416691bd0e5a1ccc1dc41678e5a1ccc0b38df3237a0afc6e486b90d6e372c6ea85591c7e05ce0b883b882bb028c05c835502ba0d5c1a38743069e1e1c3a2872f0f121e043a48167003a004c0ff82cd003608f410a88930f6612ca0b3cdd3057e37da0aec0a301720d5413482cd032646f205cc355017103ee0fe9198817302e4389917701f60d1c2ba872f0e5a1cc48c081670bc6179432084ad0cb903ee8bb80b90e26028c1a7834701f60afc70a804d0e8a1cbc3a3815d02e6123428e86ec82bb05f42e287450e861d1c15b84d7013e364c6ca8167049605746c64173809a1cbc6ce84d11bf20f7437640fb809a1d143a38749059a37dc6cd801b09ae134490a94051fdd02e605c835702ea030c3a1817506323adc0bb817301f645820b9c04d0db605ca0bbc7450e8633cc2098c5c82eb3adc3a2872f0e8e45ac5f98231040203ec02680ff02e745cc6d48e11237e135470040ff809a1b7462d841319e103ee0b387450e5a1ccc3c487430e8e1cc4a9192810bc644c481584951fc612ca07bc4d91bf5030e1a787450e861d2400e932912ce374a05cc0a30e6651fa051c2b91be5002e311800a809b030c05191af0099028e0518c2b017216da061d0f1009902e682d804c8147013400b830b0f26028c3a190f1017241ac37a80c28173028c02689eb0e0e1c1405c8285069e0f8407b8793002e1d0c4e180ff24d20ff4171863b07de14a407d865908fa063c4d840ff809a028c07b90f112d902e602680170616028c35780ff01ee02e447340ff809a005c18580a30d5e43c437a80b90187104c61040b9809a43c44f5834f0f2602e43c580c3061e415437482c90a5e0f7c07f40c393d61c1c878834f07c21e4c183851f0de61cd434890d30562251205cc34f07c21efc81f40a3809a005c051804d017243c42098b1c8147013482d8b3f0172005c026405fa11a38d43448e76809b04241858175009a31e40b987cb00f20d4a026c175021202e4185804d0186187402f802902ee069c20581a1014606c428183bb0e1e55320d8c5651152217c409888d002601645e48cff1a26050639081410b5e2102051c50d02ea15944588885114e417c454887110be1aac053870b13de188c04d8db521f624fc194891903fa028a0d3c1750aca22c444288a910e2217c5a98b59167e069c5ab81af8b1a188c3cb41a7879e103c42341a18c3a41a40c9c0131c2905de0ba856500261e6c832906702ee06441a8896f01bd05de5a98b59048a15ec5ab405fa63e05dc02c805f081605e64fa817883230d147894179815a102c3a3861d02f212e48fd845682f350cc13b8ed080bf017c423417786e24dd407ac3ff07e20fbc07981b703f5030e08480b90616030c6b38930818705d40848177009a1594453905f1152204c02c83530816072c4fa80c30a220994094814b250a03d4a1095af1dc905de0ba810900b20c2c1a986f5178633dc9fe833902ee359c46d4177896a103c659404d8616013419c817706a6102c1a789bb1ace0c2c46d840f11cd05de185804d184e0ce20bac17702ea359c0bc41758fda064c616875902ea34641ae8d0b0322341c2c687ab10ba12d4a418338832705dc084830b02f219dc08583188323342c3cd817902ee0ff40848fd3061505e60bc81090616454c0c88b5f02ea102c640805917a20d7c68c8a09015a103c65f879b06a229b422b833925fe12e46834191817205e41cd8693032505e60848c7882eb05d40bbcb5f021202e20bac17719fa04240ba4177863e32fc3d795a882eb1bd41854173861612dcae18144828f0ddc997414180264e42031c27500c504e630b9068823f006c404408b98122eac6518c9515861d4c9c54047a80a216200fc3030731005e00f879302b2005c9f6811f232656ac48d40178116007c066941b0f2605643bc814113da190c02380171e2e5502045c0d7003d0226724808a803f007c3c98088824f54e48cf408990a20afc83d402d81123e9200fc7930e3e42ec39a86a70a421c649908851051a4df4a0d8059003e00b43c9932110a20a34a0d89b9024e007c3c990bb0e6a17e438f91af0d4e191c83d87192642214416193ed26fa43c4a0d852102b223244af8147027223dc2088ae8828f1e4c38f801f28361c6429094471191049e00f879321761cd42fc86a70e6e1c64990907b10a20b0c9f6937d21e2506c38f852102b20ce409381390a4a4e9c81f83ff119104e6a548aeb02f2388a093c01f0f261c7c85d87350d4e148438c932110a20a349be941b00b200b6723802d131a14843c98745091e4d64464401f8f2642ec39a85f926422144146907b26fa14848da84990ba227b409c81c1003e08f47d6401f8f2642ec29087390e6e214414693ed26fa43c400f81268273148409ac0472b11047e06680d10c9504761de8686822b04746b88115050e04749278d70823b047409a83190aca22a4409805917d204541a786f51a66))))) (q (q (q (ReplayFast.packedGroup 6 0x1b5cad586491b4217142f584fb0a8900f600380990b06010c3c08061007a3e3c38c403d80c200dc6c780431b32001c04c857f000a1cb439987890f023f8c109820d1b2210ec01e83b3056a1c6437480711b25018600c80371b3e010c6cc8007013215fc002854d098a1e1c3988da1087a17ec29e844503ee08342e284a51b22451c18e80ef00c101c619e8d96806f00dc00380990afe160c002854d0032010c3c3872d0f021cc402d85e50426198419a871880b7001c2bf80050a9a010c39987890f02314ca9b803f887600f63a28743181a058c60f4037800e02642bf8583000a153400c80430f0e1cb439987810e620aac38c8661042622ec01b85fb09de28143748de71b9e023416b8de4806f001410980190e5a1cc42f240199b4a001c00c809909c2010c3c08719000a37f46f38dc11c2a48b4075801d0f72203c18e88ad06863714212894b0d0a0cd40be83eb1bb90066021925f000a176c109800700861e042bf8a22800f369400280430e8a1d1c00380191bce37f424689f10892478c2868db91fe650146e08dbf0146373a00cc1710099001e7028019009900166d28005009a001c702801989a23852003c005009a36940b98007000a369404c87870e8a1d1c24685270892387c28680291fe650146e78db91b7e00fc01e8317104e3712003c0431bcd001600c80990aea13146f98da500b6010c3a287470e92384c6f38e0501d60c74103854300e21ec42778e15234e55940028075000e03040be8ddd006e17246e29435111e36f2055c04321f1006604c84e11bfa38540218de71b4a00ec04c80191c26081c3c0872d0e62178c02187190aea15fc26287870e8a1d1c3a480eb063a450c05582ed0a7e1c0c08f85511b9a180c34f88c68033010c04c84e10afe160c6f98da5003237a46ff8e1901d60c7491687b9101e0d0c45684251b8e065472c4019813236940218153098a081c05b803b1bce03ac18e8a2f003202aa05bc4e11bf9028e17a81808133010c92f40778e8a1d0c3a4807719e5023602180eb01c236b203bc2711781012635c83188087023403b804d0092010c04c80a30ab2448405b8d9d0e260592051c0990086012403b834f0e2602ec6cf8e030582028c06340bb808601dc04c87130092013426680c31b45026602481268087012402182bb0572366a021c09900ee02343c087e70132010c03b804d0e8a1d0c05d89f3069e0c6436f8b8c81770364024872f0dda36a4024808d00ee42346cf804d0e8a1d1c266815d0176368a04cd3f90e5e023403b908d0dd9012603b808d009242343c0883f0fcd012670a8077009a1344702404380ee013404687450e5e1cb43a3874905da010c00d82c1280a0acca2484bf02cd010e17680990092010c6d28077011a03dc70f804d02e737f40b8c4d71c2903de0218077009a03dc8c1816786f605743db8d9e82bb13242688d9c81ef36ec6d984d11b15010e16280f71b5e010c0e440f78e5e0eda024c0f70092030e1628df0809303dc04c804900ee01340618da31c06134470840f7813201241768077009a028c4e080c380ee27c403b88970099028e03b808d0f0e3b74051908d13e214aa051c2c51bde0b1403b804d099a37da024c077009a02343c387450e8e36dc0518db1091a10c42968db30896133c24980491b15028e03b804d09a636ea04cc09900ee013404687870e8a1d1c0518e150186031c218848d02ba059407b8d9c82cb135c2698da282bb1d143a380770f0e023404c80a31c2a030c0638431091a01341628ded09a6383a063c04d0f0e1d143a38e0309a613646fc80c71b3d030e7028077011a423441f8f2c814701dc02680c309a2132c2678e0f01463802061c0c3024f36a406cc2c51bed030e04c8077009a1e1c3a28747099213340618dfb1b46031e2468ae11942012441e40c380ee01342648dfd014701dc3a2872f0e8e123428e83b680ef45dc6f982c51b4a028c6e28077014637cc061808d0f0e1e240c18185018e07bc5b58dbc818f01dc0518df30186060c0468dc10f0e1e243a3874916d6251a061ce150e86019400983552379028e05180c3011a1e1c39687330e6208341058209076637d4302822d0171030e397832b02061e0448140a380ee1cbc3c08743057210bc0ff80c30656028a061c1030e5a1ccc8e981270771028e051894e80ef01dc3c080a381b6032c279407793f638fc396873300ee0f240b283b280ef0d5404184c501460ae415f817d011a030c03b8145018e03643a287330f12307c62983f11b4e377c0bd8be51b8623ac6e340778186023439987890e8601dc7f18c0c80ef1ccc3c487431b4e377c6e88c0d0072092c1f8807702f61ec46e191250539030e04687310c3e289c05cc7450e86030a051c0c701b20d5404687870e8a1d0c39880a312aa2f9430280c30171028e1aa8083014502e63a287330f121d0c6fa8fe30171030e6a48145118d028e3a287330f121d0c0d4820f07e202e2046c0a30e5a023405187450e5a1e043a38df7027a20fc22390c9009a0aec6cd84d71bda02ee28e848c817330340a28c1e8147028c05bc2c51be5028e051872d0e661d0c05c835502ba030c18c816704d20b348de80b71bc236a401c81731b520d1c71f8533145a38640bb8e090d7a386c3898325040e45cc05d8e10816f0d5405c80a30e860574061831902ce) (ReplayFast.packedGroup 6 0x38c2098c49002a199462a4015a036305460f400d80620134006805902fa02140538bbd006e307c00290e11162221445483ff002a2d2c37c8cc90c3a1ebc00c8db507d233aa01bd0e111622214453905f115221c442f8c1b214204bc0958129277a277410b8c1f26e2005400c8b4b085a09ac22f8055006e1fcc034408d88262e7a042c005010a307c1ff90e1115222c442f8871110a104c6208b250df230dcae187af0c3a315400c808b9b6a085c0594085983e43844548035002b217c2878019222e19e458a400d8062012400680310092104c00a40499a0a4ff4053803588263102018c04d104600c401a84b5263e2dec2028049150e1be456f80758c3a012e002927c80931d345bd90e1115222c444288a720be21c402280192716310451990a1009200dc3694049800a2dec620879d0c2e10649a6808a808b001428940378832188c04d90fb1b6a513c210841f1232158c05a808f109a1fac8b8927f0be2165c27c4035800a00c411f8b7b0e9a1e6c25a8a6500321dd4453905f102a00cc62a8af9271642cc36980e31ad500c64118b7b009a30945fc91011152217c0184033800a10143cd8351189a490c00c4031800a10143cd927d054a490c30e8bdf0032445c5ec40198062005c018937d008a00c401b801919ca00cc0268049006a33142b0804b19c500d600280310f2600cc02680370032029c2338acb006a305c9ac8c6906ca0164a568bb88097485c0254045806e00646728005006a006401b8c170066013403a8cdb0092029c60c8ce32b860112024c0310f2600d400c8037182e4d9c022c41918d100de82d8030806700c49f6803102d60164018905b006a190c00c8cdb19c62ee460b8625008a2b2c20c8157216a31a405383ff0c361db479e40198032001401880490f2641ac01b8032809300dc37b8059161d00de01b8045a6fa00c201bc037003300d40188413003100de37b8075006243c402294cf009200d401b861b081640fc0184037806e104c61e8291188901d69f68030808b0114024c03508262c82022c00500621e5409c403788262ab401ad0f1006301240188035006e0bb400f8044806f00d40248031006e0116672841318a100de24b8035003e2e0201ac0050062011403c8693028a19944e54031809200d40188037011a2d1a01bc0350062007c37b80848063001401b8035008a159445895c3003e00c403a86f71aee272c049804d00b221b45f78d6527fa44d4579409387fe4dbc043c5752136078c0884075803e2e0437a8b65000a1a4c1b883ff26de01142b288a910be0fbca3282e705d206ec0db809f01f2117446685b116f216243b583ed06461bac054931c806f00d4238807507fe4dbc1b8803680eb01d401a8049009600d4043808d881e2cd2043c6f700eb11c403a8085809233942078ca280eb00d41ff936f06e215ac01bc0f5139500d60248497006a33942078036806b01d424b803500ef102c02c8178806b359c01a86f5081e321a01ac049006901d600280750cca125c03b8085149a016402285651152217c409888d00262e9c19b8141192102165268ca280ef01d424b80371ace57ca03ac49700ee016403a4077808a1594454881322be4274134812900ce0124207803519c901d6024840f17710186341830311250126022805900b601d45f7804905fa01843908d528093016c02489ca80eb0114038d1a516f5018602c8bef096a0bf4579812d1aa5016e24b839e808b011469d8373092e01145c2401f8d06007a024c0050c3a4e3a022c0050c3a4e3c0228ca5081e33a2022d4ed1afe2934a7e404387fe0dc41f78c6d28c900fe2b485c2807b119c02640379ace328a00cc01718a1005602c8bbc801b01645cf4007a15628e432d40058156001c6f98005001a0af400a400d801a00142728098802b377470a872f0e5a1d0c70286d50091003601b8df3000a00f40218019057a0bb40cb817d002a37146f38dc1001a377201ec2c300090066026800700861d143a18747007e00f45c78b7708ce37f400c925e807b00546f9803707b2001c6e7803d00ed00fe0028df3006e067400a87870f1207d201bc037002b37cc00287870f1203f40cf8085002a1ea41048bf2800f38546f98005000e067c07e80430f02007400991bd04562fca01ec0431bce109c6e24007800e187c50b4037800a1e1c3c487470e921b02003cdf3006e00f401f8747000a1e1c39687890e921cc400382eb1b7e074c02286050bc638547098013017100fe00287870f121d1c3a486c1033a36fa01ec0370e8e37cc00280430f0e1d14397872d0e661e243c087490e6200f43608197087e384c15e83c90bc638540a280b901fe45042849448807b1e1c3c4812903de026426280050e5a1cc427284e70bbe3854009817b1b8238146e28e131bfa172493785430b0d00de3c387810cd900663a287472345001e0418005807a001c00280430f0e1e04398871f0e32160c00c8d1f0c822fca00cc043000e40443c087190e3e1ccc01b878907e2006400290711e0a00fa01ec733000e02642bf800500321cb4ad582130772016a01bc03d000a00dc2ff821100861e043ef403d800a00dc04980070e5e1e0436b857f2b8a15b201bc0370126001c00280430f021c7c38c85830666021a01bc72f0de5006600c8007098a001404c854d0afe00dc6cf803d0422)) (q (ReplayFast.packedGroup 6 0x1c2c04f949101f100de08d801901b205141ff936f06e2159437b80370d2603cc541862329d203d454240f38236006406c814507fe4dbc2b288b1110a22a4438885f06d2179c30e90fb1b6a188c2ae8217299a03cc053411b81b200840a240fd914e205482f88a910e2512c3158329010f16447ec90f505aa414201bc037010e0ffc06383ff0d26051437b856506e2071c1e780191aa244d45b7403787fe050c866861b28b600dc0a2814d06e203d40a2856500320dc437b86f51aa22d8a01bc1430d26066c01b408787fe021c30b861d0c2203f400c4087810e0ffc077408787fe051404380fd0042006207ec14506e215941ce8130810f05142b288a910be4dd43d780192986021c02640dda49e01f69908135003f01f400f40d1881201d611b8075006208e424580d107fe307a068c23700ea00c411c848b01a21cf4348868f183e4dd44f180fd13aa0b9c1f740d181a208dc3b78075006208d4114813d22d6198c4ea905512ba0b7411e8cb881a301d4018822901a2037425880312302431207ec0750062034406e84b1045246049e0407581fa01d207fc38f023501d689a83bf04721a1c19b856511522084409823701fe1bdc37a80750102103c66340ff847203f411b9135045d03f62b288b1110a085c00993870c3e05a43b58db52b92006203ac53716910116231804c801301146798009195e10648d28c5c801300240228cf300ea08fc07e4075808a33cc07e8d8500b22fec07f8065003201d40228cf301c6357c0a7855d124503fe02284b519e501d60228cf300ea03f60618a6e80eb01645fd8d73008a33cc1fc8c5d06ba002411f801905c61d5c6c280750df61bc427a92510cea0b3a03ac59127ea459c45f81ad10e235d40e24045a3920ffc0638074801303f40228009195d0116022817081fb011403a8cf2816b1e6c07f40098c1603f400440759b0a109453a8f2108260ffc62e8371004251941f78019035a059403a8d7322ce45bc37d8879106610a4a3c816314de085c57f82e90d7e2e244f34075884a3c842098c5d06e251940d68021003205946c2816b0ed601d486685d915fd01d62128f21082631741b89465035a06ec0db802100320ffc1f7816505ce361453a8d5f25d621e40b1883314de01d421482e9013e2bfc10b80f9171202d40884165884e1094790841318ba0dc46c28a7502c629bc07a8d5f0b1a4b8a0b1c42502ca3c8203acd5f00ea05c4657816b02c505c62078cf280eb101403a8a6e82d7193c30f86252bd63ae46b9416399e6087432a88810056058a0b3c405009505962098d6718b903fe20580fe82c701645fd41538282054c3c9816319ba1bdc0758b4482c7005c0a0c14102c6042466e416382a6058c4548821102601645db86f702ca2d120a9ccc30dea1be40a98cdc82c70504670856501310506670816319ba050402c8bb70dee45a45a288a91026208437a8cc302cb02045268c668103457c84e82690101058e24b8b450df253b4661415d8ede15aa0a9c4971689053e0968a3a8283004c36c816314e20452002c005097504e60028566824f00141b54125800a299208fc0051a8d03fe002924281fb001479540f7800a1602077c00507d103ae002906a81c3001491140d9800a570a063c00517d5030e0029402817700149ac40b9800a49a205bc00523f502d6002914e816700143c6402f800a1d02013c17f004d00b63af83a2804f02cc013802f005a2944a7084b2816702cc0a740ab81563522059c091097102ae0b188c6805f02ac01784790c32048449981110c3211e42e0873f0aee0ffca1d909b015212742b481f3036e2f9412382e72b9900be30c8479024212e40a584790c320484017811081570ffc23c85f70ae6492c09d80f903a6051a01fc59b0aa249b42ab85fa805b15d430c847923da14ac27e85012172130c406805923da186423c8121234a3cc429584fd0aee010c85c9289005a15944548813114e00fc343887b10060cdc87686450cee062a01fd289005a11e4798805923da186429590af003213d42b288a910e2204c00986cd007e43b499c403f961a1bdc5f3402d8c3211e409091ed287600fc01685f70ae62c8c25c876703ba0a9c33580ab1106428a016d1ed0c3211e40908681007e43c42ba8a0f2136078c35990b90632130c27686431a9200b439d8807027610ca016c0b3086604ec07c82a71f7a1ba413382c3005902ce39b8915054e090c7de82c30dd2099a055c15508f247b426184e880c311dc990861b145204ec18481bd00c1028e307801881330eb40184093800a19940a24031800a00c400681450cca1bd403c84130e1100de30b925d0ce208e4a1d87fb25ce1c8c39d90dd009e460c0f786f31a7219ac174812480630014018800d028a199403c85e6801b00c40068059006e306c5de875306ba024c66e9311025239aa049c031006e306c3a9804d012633ac3ba88a7102a22a4438800d01322b3c0a180a3003205346f140a38c42164482990f509ea20fc67840998b8a1dbc0be81ff0449024e018800d10ae307a047c0050cc902169b38c0880d30014a0b8854806f104c01b804d164a302c0348c4920ba22a44538871102a1be461b87af00324cec31590510f5a316a034c00d181601a487088b1110a31548668327155e0da400c4069800a00346058613253900de0028031001a) (q (ReplayFast.packedGroup 6 0x217c2628019085a36d487d92c501e2110a035c029025200c4038805b00061d3404e83ff00d6085ca12861f118e23b494b409d8006307a035c0030ede43844588885115221c442f803102520f8c9b88019015601ac21683d50bda19543ff917080e3020c88d405b8006315420984b519d500a62b288b1110a22a4438885f002204b400190b9005202742ba94e100b61874992850d098a1594454887110be004c00180ff0792020c0388e61200e3c6480180ed08ba14d43e0858f0b610276008812d013900a6008812d0052027604e8a83096a025a04ec565081e031403d83ff06e200841ce8018812f000c0d9407b800657c2014c61d02ce15944588885115221c442f8011025a04a4001802900b72be481081af081e006401082e4805318740b390b9009a00a430e850d0aca000c1ff87af0032016c07e91351ad500a61e4861d005201342b288b1031a458c03d8ff9012621b425088028127000c10c8cdc80f706341e4807502d206ac03d8a46811b1c84008408b85d2567a02dd0e111622214454887110be022a008c0030022056430b805902ce0364019c33b177900463b7801100b61e6c1aa805922b60f0c04c91b50d0e000c8708bd9114e417c019822680230164001801100fa13c45d58093000601645de8d670119024e02c868721c222c444288a910e2217c0018b130df22f643d781af003101f63b780418212493c24b851b00f9004602c86870006103c5de8943014e010424b8093176e20e400840938ede27b4084407980063a4a039c40f014d01c627a85030032231c1ea406b8032231c2f890cf07a500fe9588d30806f523c00c40118d061dbc04c838d01b9001e2cd859d0e760d3413240038dea001c01b80e30006004403c80d904be0bf40a2815300e2332c1b8806b0125000e008800700f200dc205861b01c6097c3a682fd00e227144e48c631986332c8b486771152229c458888d102a221452b8cc70c4a406c001841d08361becaed8093007e116c22e86a3256242b400080f100b243d40398bb30b261654139826d012d024e66389c500320b7c000406b8b36352a008c40f006e023c03c80930022024c19b807100f2001c01b80e3190a45a43128279191a000c20b8415028a0e6c4d088a9127e01ac88e809d08ba486c4328151000102760498079000e00dc4d282652509024e00380371ace00dc1fe8a57028901c60038693003a004c01881a50289001e01b80070125004602c8ba2800f0164003808f006d001e2b288a9014209a4038881300f200dc06a86f5000e2ecc663915f019d001e05080d50d260b1c3a680130aca22a444682690dea22cc41988b1110a21c442f881300f200dc3b7840b017e047410f80bd01ca4ff48af8381243613dc08989a106b60d8c1b0846b08c204a4008809d10b61fac0038d35042e0064308816124e207d41d79159060a462a072c40f174502fe01b840b0aca1bd403c82ed07c60dc405f8687073a14ea05fc371006e102c009856511521bd4409807927fa0e0490d872906c60d842358461004200646a894130c5e188c50a8add1a5e02fc0b48f3e81ab0284134803700f21bd42b288a910262f4c8af8d671905028605080790d261234009902300e20354053803700f20284026840f064235e206ac6930026028403c848d259e0132067c49b18c5028601b8079081601c40679407069e0c3405080a705c61bd42078c82814300dc03c834f0ede01c402c856511622214454885f10261bd405080192606039406a812d22be088c08940a180f200dc038840b069e0c5418691f101420b8c2b288a910be004c16e82151f3a1a8408390a9081e330a072c68708b20da45d940d59152217ca7c40bd88ce0db203cc03700f215944548013017a035413484f70252486c22e81910fed019e30e840b0626019c05b82e1026604fc81740d587a200da067c34f01cd031e13e839101aa5164aed40bd806e293401b840b00f209dc05e80590aca22a434989f500ee031c19680190cf2029c2078ba4818f0d3c0d18bf101d60cfc77340bd80f201c652e803780e200da02ac603003100de09a8037018e1bdc098856511622214427887110be01542ba8027017a033c2078b48819f00dc2b288b1110a02f430e9325019e006420781af014d033e07290af081e054c22e88cd014d02f630e93250dee0cdc59881af00320394857845d0219015606386f7026215944588885002600dc3b7804d00aa0cdc48380cf16562cc4271801906d20b7c08990cd1665015602c86f701f201343a68693018e1bdc098856511622214453905f115e210c009884f10be204c01b915f213a09cc136840f121a2d2485c8b4d023619dc0878055014e050423393fd0aba196c07d84de80ab2434484835f09c602f400c8a7f00aa026a0a0c76f014e530c188801901ca050205ed0cd09c6054c8d0801880ab409c9f784e30032165c6da90fb00aa107410d80bc818f04c42b288a720be1e6406381350af21d340a4866f0c3e4f843c84135806e1bdc2f3840f050504c601b8aec815f185c3cc80b30afe1754afb880b2bbe077c4f2882b254602bc39d864d0dd9046e01b86f716562d341af94ca81f3103c58340f386e205340cc813b02961dac25740378dea03640a286f70236006401b8b6707fe4dbc2b288a910be0dc4a3283ef01ea06ec0db82e705d2) (ReplayFast.packedGroup 6 0xa450740058036004400080070c360014010852f005313d4000800d250a166c00c858900fa000c04c8565115221c446385ee8043001c00081e71e51001600380010c3604840069285013200140548915054e02dc16582c9079245f2002c001001a4a1430d800702421cdc39f80050b36167c03e809900260134001852f0a9215f432188c70086389c807915502bd006e000943b000e003402685790ca229048be908d214900562cd8018802309a400380010c36048400a845500361cdc39d873f0b36006403e800d009a0004ac08003000e02642b288a7102a22a44098117008600448af8c9d29de4cec1568cac802301f40088059000600ca00dc05900fa0054010801b001a013400095810006001c30d812104d202642b288a7102a22a440993a9109610cc4c2825d025200bc1c3876917ce2fe499d86810031008600080070c3604840aa8eea802b09a40278015000e000430d81210002003404c837101ea001a00ac01100fa000c02c8033001a016400080990aca22a4409811d003201f400180070c3622c44428871070e43b409488c51cc6231a003c001002a001c071807d0051001e000861b000e03bc003801500fa00040068099217201343c28565114e20544578843002600d401f804909424cec00c859b260250c431b804f1c7e1174010855d09b5013ea0c8000809300440018694807f004404940358002003404c90b9009a000c3c28565114e20544578843002626dc64e8cad267600642cd94310c6e38fc010855d209e11749424021801a026485c8565114e417c008876f0e3a1bec3838b832aad001e00a80010ede001c20584710051001e000800d013200542b288a720be186c00880030ede008485c802917e2001c13b92850ae2267477286fb0e0a17eca9988c72aad00a60018011005201ea010c011000248bc0ae40158002003404c856507fe0dc49ba8021002a16242cf859d0b3200d401f805d249d00fe00c8003118e504a00ad37500420064000800d0132359c1ff85651162221430d80150ed650ac09c86830d1e3e8c4c6814b0b82031402794671b69005601080190002003404c8d670aca22c4442804d000600d4942803f118e0314a278014807f000400680991ace0ffc02c924f0116018201ac8570001008600680210131005604c8565009a000c07e8d30801b0034a038035002200040068d1d0006005460f403580020034008840b245e015c018c277140d00560088001001a102c9178d1d0006015c1ba8027002a0b8c6b3831b0c7a3484463898d0a0a438427586fb24910056287800d801a00440008027000606cc000802700624dd41ff800d002a031401a856506e203cc4588019110a188c1b494131506162492e4035801a00040138003082617f2018c001004e003403d8001004e003400880030053103c0d940158002009c057400d8002009c510800c80234c7c000400d82ba00060068497000100360068015000600a456786290022003400a8003006a0122014c001002a003400180110052359c0244029802a00449fe8078802b000c00a800106961e6c0928019005210dc49183c30aba15bc01890fb13a100c6201879b01664ba421d80df03ca0b6a014d1a50131005611f8000801b000424b800d00020044001840b002a15944548813104200a40468129006218740569257010219e40f9823700ea00640df822f0fa63272018c00d002a1594454885f10260f240008011006200fc2d8872900b60e0201fc0150062020c006808d02520f2401f81aa80b70d3c1349308807f005401880d1005215944588885042e08dc01f85651162221400080030a2e196c6b3822e807f000c01f8d3c8063003400a804d006202342b288a7079200d4031874d00b5018e2468ff480b7000c2318c8b002204bc095800105da000c22f84630b5e286c322824f00c500d66b3800080631594454885f1026000400880030702457c39485b108c6359c6454029811e000200ac0010062501c25a802904d200c40418003006a104c67580310002000c00a841319ba0d3c09e92cb17d900d613480010006306c2078321181100a6000801100064ef487088a9260e204c0918c08801b000424b80290002000c00680351ace3a4a01ac029000600341e480010696100c69486d3006a01d4a6c403580060034009804d0abe159445888851466353495880c11fb500a6000802907b210da014c001280e000424b800319aa1b4c01480030002125c0688d4d2036103c37d8c71192900a60018001092e00d2000c07d0052000c02d8cd5006a00a4001805b19aa2dd451980130aca22a445388b110e2417c40a888500d61b4c37c81c7081e42e408084151aba0dc43d7801906d2026c3118ae507924a946a68087000101ae014800300b6335420780d90201016e02d8031005253840e3405b800600a45ba805b192a004400983c32a5e0bdc1aa8fda80b700a406181c6805301ac008800300520124035805b006100a6684802880d700a41a4802900d601c4613809680e301ac01480710006103c59c86f9184e322a035c00300e20044035812d1586103c810407181b200a2035c5651152204c2a0801080b725cc014c08d005200c4008812d0006016c02494e11505016e0018029006204a402d807100d601d404e9371183d0276014803121c222c444288a910e2)))) (q (q (ReplayFast.packedGroup 6 0xd7c9c080048023102c07b400d801a03dc20594ed00021bdc008400da9da000437b800d0023006c008400d805e53b4004800d066e002e30e800b01d602b420580950042049c297870f0d7e011a017c02f29da00d600086f700361874018c16700f500be004802f001a15d4047954d066e1f5c04a402f8aea00c4a03802f00b6015caa6800b012900be025800900ba501ca76840b006a0014914806513ea15d430e80eb015a06440f1802f2baa0b4477340358816012c2ba861d01d602b40f681e32a9a3cc406384f5012a1174a5a81f2806300d4018804b0012018201ac03129da000437b801b00e900c6a7094ed00021bdc018801b00f500c602c840b29da15d45ae89f5069e3c0413b89850e36047c372954c8043028c2964019811a006200fd3ed0042007c003931f00c1008601093ed0211008694493ed004e0dd4031401fa1e2007caf0801f0212007c2cc89d925664c4c03380211f4e200409b8557095a026c06687e88043166400f92b308fe01643b5935b02de046445d8cf8803f00843c1877d0042186400f4021a1ce4a8c00080070276052c00f81cb031a01b478a401f8396018a00ec40f007d006e0049375003e001e03e80d90012001c061801b0061001e0048021000e002400d801f00c60dc407a801c8063002400f8062803b030c004803100420074003c413000d007600e83ff261d00c60049375003e01f200ec01d00124dd40d681b70186007c000803500621bdc014403180124dd405d801f0002187401883ff0dee008431192eb10e621dc43088c32906104c032800706e242e403887550f221bec1f786bf05ce0ba45f08111013e5754101805325b100d637b8024806302349ba80d9010e012401a80930062025c2ad95c680930ffc17383f2806b021c01a83ff028e0124a2989e68093021c0248031041a10f2024c08707fe0124081810507fe01fc1f940499c5222f400c40358116024404b4009811e0024046865680130ffc20081ad149a002401a8623021618f4638807109ea1bec3aa935f24fd00268318008806302340438098803b0164002400f803a46bc007402380ce015200ec023090e00744148bf100c5008e00e800f00620aa401187350d92263422586ec8047003c00e88290046012403484910a3a20fa034c7030d15012600780310552007470f898d0e06113c36740318046003c01887370e761664a794031803a20a430d8023001e00c42a584491c3e425c88680e3219a41bc03482cb0e2638fc8fb95bb0fe21a3475e816d036a1452018c255001d008e23f802700c61204273800f003a0d3c01182cb0552281a011c481003a31fa007c00f0046003c23f8085004e00c4007804905fa00fa024c00f08fe0022018c00f082601bc240847f0002021437a8027003a00c40244085804e018a037c00f00470424037400f801e02143c98022801f416c00780170f2602aa042c793002e003c1cd937d20de021405480ab87364d9c60f40a980060e6c9b38c06801f43c482d800e810b0f6c5c3400f8f26005c0078c1b081e0212007c00f0f26000c011c57520ee56da007c02321e2315c3c98779022a18942ae937d1562416c60e800f10fe222482f883327ea234ca3c40a1802a019c2de40238afe02a4aa3864701521dfc0119155254220143b285a50252416c02c8613003a05642bc85710fea55447239183014202ac67d8003022a104c05740ab955e000c55840a182b2193c05580b3014202d406c8c06816b000c04e8b9f18362c947678e6d1f2e094417d40b3822a000c62440ab8156104c0a940af95a23074055c15701433ccc0508e2e81530564037c07100060002026c06f00990286268804c813b1284026409b8bd6192200cc605003102663038018812f182400c40958a060062049c507003102462848018811b06fc00c408b8b4e0062043c6110031019e30680188087182c00c40338b420062017c0670345001604380330116000437b86f5000a010c526840f005d022e34194ed00861be481d8004810f012c20280050dee1be400085e10085020e37a803e8103197c026406d8dee006a035c5610099012e17e804b08060d4424b879b084a12d403280eb016601ac246806d01c207a40ed917d1e0501b61a88fdf22b6013421282ed232e3b2c16182b51cce3ea4036870c80974ba41a8879b00960b7411585d080970d443cd822b0102100c02592e917e6198c3ea86f10d1e02d430e856f0a15020697483510f36032203ec6f70001002637a800180020022032c00100c901ee00087c280f300040f0407580020e5a038c001063101ae00083b480c7000453740618002303202ec0012ae1016e0008d4e80af00046b7404f800233ba024c0011875010e0008bda807f0004666403580023502019c001178100be0008bae805300045bb402580022e2a010c001169d006e000893680270004647401180022cf2006c0011931001e0008b28800b000458b40038db60132000c00d0132001439b87350ed6000400383fb000500160028001800e000452b86730af20522002c001000a16642cd8003801a01f400180990026190c4639048800b001c000807d001a026403b8001001a02640038005090e016403e81391c8612e4003807d0002003404c80130c36000c04a8025012224ac99290df0e263a92002c001000e249c003801b000a) (ReplayFast.packedGroup 5 0x13600a80a0809701c42c5808c80871bdc01bc6af0df6010c2098005004a1c5c01b86b70d7a018c04180450f1e40da022c54b07ba0e4c25e4037800a104c37d80250e3201dc043834700961c5c03786fd0dfe00dc7c38e4f0f1e3eec48f894b04263d9c0288f22806f001420986fb0086008c02e80250e3201dc043806f00da0d7437e86ff0d62025c137826b00c6020c0268073003e01c4096874f27ee00dc022404d86ba1d5435785c5005a017c40e80891f7a227c02686310b261654058406380f61be4031409786ba0e04408881b005a023600d807280871bec2098005010a010a036c00500d900562d28014810f0b1400a407785720052025c2bf0029007600a86f7003a01dc02586f5163e009420780bb163101de00a8025003a1a4c03b80eb011901de1a786f500ee005400e8087081e3002043c02501d501de01283fd05c602e431d81db07e5017e26080cb01b6017a000c0870001016e33b802500e6016c038858b113e4f8a014c0770c3e18ac0144055a11a4a6c02a4045807a0114031400980120a5204ac0091301024e0048d04812300240ad4001aaa20002046c00927c9022e3bc8000810b27ac000408381ae000203fc009183d01f6950800080f7489c0004079a176000203bc795000101d63b0800080e700240a940718012029a037c00913c101b600489dc80d300245d940658012332a031c009199101860048cea80bb0024567405b80122b3202bc0091779014e0048cf0809f002460e404b80122c6a024c0091835011e0048b06808700245a54041801229fa01fc009168100d60048c6e806346bc000402f80122e4c5ca4029808619a2012c7930001005689f80008023000403380150b7611bc00f91b110c615440084023a6fa0002010c61b003e545c229401d8796000200dd3ed000100668788000802f187c31180870031004e01e93f68013416c000400787c20002002c0170003010400380050002007400486f5081e004a003c0010036020c002c035000e008403b80048043006c030401d80021bdc00d800700f5006e98f800480230054011400d8eae49548e7400b8b161d5c3d54005800a002c031800d0df2006c1cf807a801b0014005806300360e7c00e807880170014004800d00960014207800b007d0036009800b8dea125c00040058022012c0068073001a004402580050016103c027400b805e53b40058011800a00341f1802f29da000437b8029004a00f4008883f00e219dc01080a3006100863aa858d0c461cac1f29498802313d491a8094800b00341f1802f29da000437b80110052063489780950b1a000401e83e3227a01c433b87550e56)) (q (ReplayFast.packedGroup 4 0x1cc03e806100061d7400c88bf0f2201fc3118033002d003e3ae835d0b16055c04e83c105110036003801d0006003c0048019000a01246208023155e04b4012808b18920a4462a857f00520032007c0090032001400e80071882008c55780250056220403f804901b202ec62a8c3700d649e2003c00f000a006c003400f81b200640174007800e006400784130e95003e00480070046034c343801908262e7c5cc8b6d0dee1bec0428b02800f001c02380050dee015a003c08f0d0e001c04286fb09060232003c55d000d0026004802526cd002600c800f004e0022007c025003e01e403a800f0102021c38f400f804a01e403a80210c361cdc2dd801f001e02548194009a512024437a807e8007002400186fb003a0064042807b000a17f2001c0590826000c37d800900f6001402b86f500d1002601286af0df6020c38b8719008a01dc3c78fbc8007104c00186bd0d6e00dc33b835d07361d54357878f0742002444f88690ba60232004c0250096162400f8073002216440338055009a3cda001c413006e0d74004800300e2023401e867708d9000e01b8009000619dc1ae87550d5e007c039809d0d86224444f85890b22019c02a90328013010c01b86fb083201ec37a800918e200fa008c0730b22162c03880a10022005481985c71e7d) (q (ReplayFast.packedGroup 3 0x3400780030016003400380110006002c006803d0dee19dc3ae80230002104c0204001800e0d74395858d00010046096835d0025002e0048003001a001c008800f00120054012808b0cee1d741ae80230826016c005940710224f6c0204015804a022c00a4011804a022c0068007002e004400a40178012003c00640038012003401280050032008c00380030116024c00a8011001d00562098072802304b43ae835d0b16055c1e087e1103a21a40c48187005a17342e780e9094602943da957f007200ec2da83848007000c00280190046024a001c009001a000c007c41300e1000e003802b000a001c0068413001e) (ReplayFast.packedGroup 1 0x2c800500620064001800123a200742098003804a000c05d8031000200d400c8419009d000e001803100021bd40324003800200c402940018012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33469 : (runProg 6 (evenMask 217) (s33469,get4 s33469 0) p33469).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1.H3 := by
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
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
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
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
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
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
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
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
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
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
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2614 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3987 := (m.poolC true [11, 25] [4] 0 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4209 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4325 := (m.poolC true [26, 37] [2] 0 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4377 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4401 := (m.poolC true [28, 50] [2] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4525 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4529 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4565 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4673 := (m.poolC true [49, 50] [2] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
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
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h31 h44 h46 h54 h63 h64 h78 h84 h108 h116 h117 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u20 := (R u84 Z970 84)
  have u95 := (R u31 Z1553 31)
  have u53 := (R u117 Z2719 117)
  have u118 := (R u54 Z2772 54)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s33469 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3505,(R (R (R Z7755 u28 28) u44 44) u108 108),(R u1 Z4 1)⟩,⟨(R u31 (R u7 Z719 7) 31),Z4494,(R u31 (R u7 Z719 7) 31),(R u31 (R u7 Z719 7) 31)⟩,⟨(R u126 Z1539 126),Z5420,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2339,(R Z6622 u116 116),Z2339,Z2339⟩⟩,⟨⟨(R u84 Z186 84),Z3759,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z899,Z4772,Z899,Z899⟩,⟨Z1753,Z5530,Z1753,Z1753⟩,⟨(R u121 Z2535 121),(R Z6883 u116 116),(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u71 Z367 71),Z4195,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1105,Z4896,Z1105,Z1105⟩,⟨(R u117 Z1903 117),Z5665,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R (R Z2848 u53 53) u56 56),(R (R (R Z7133 u28 28) u44 44) u108 108),(R (R Z2848 u53 53) u56 56),(R (R Z2848 u53 53) u56 56)⟩⟩,⟨⟨Z548,Z4334,Z548,Z548⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5286,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2074,Z5830,Z2074,Z2074⟩,⟨(R u126 Z3200 126),(R (R Z7483 u44 44) u108 108),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3591,(R (R Z7812 u44 44) u108 108),(R u65 Z26 65)⟩,⟨(R Z779 u14 14),Z4532,(R Z779 u14 14),(R Z779 u14 14)⟩,⟨(R u63 (R u31 Z1572 31) 63),Z5443,(R u63 (R u31 Z1572 31) 63),(R u63 (R u31 Z1572 31) 63)⟩,⟨Z2402,(R Z6738 u28 28),Z2402,Z2402⟩⟩,⟨⟨(R u78 Z287 78),Z3837,(R u78 Z287 78),(R u78 Z287 78)⟩,⟨(R Z941 u20 20),Z4794,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1773,Z5559,Z1773,Z1773⟩,⟨(R u54 Z2579 54),Z6947,(R u54 Z2579 54),(R u54 Z2579 54)⟩⟩,⟨⟨(R u65 Z428 65),Z4223,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u7 Z1141 7),Z5214,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1955,Z5693,Z1955,Z1955⟩,⟨(R u57 Z2940 57),Z7224,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z593,Z4377,Z593,Z593⟩,⟨(R u31 Z1358 31),Z5327,(R u31 Z1358 31),(R u31 Z1358 31)⟩,⟨(R u121 Z2121 121),Z6006,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3319,(R (R Z7584 u44 44) u108 108),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3651,(R (R (R Z7838 u44 44) u108 108) u116 116),(R u1 Z44 1)⟩,⟨Z801,Z4590,Z801,Z801⟩,⟨(R u1 Z1663 1),Z5467,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2440,Z6790,Z2440,Z2440⟩⟩,⟨⟨(R u7 Z317 7),Z3883,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u84 Z1008 84),Z4819,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1816,Z5598,Z1816,Z1816⟩,⟨Z2635,(R Z6995 u28 28),Z2635,Z2635⟩⟩,⟨⟨(R u78 Z478 78),Z4263,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R Z1206 u56 56),Z5236,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u7 Z1993 7),Z5736,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R u121 Z2964 121) u125 125),(R (R Z7289 u44 44) u108 108),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z637,Z4422,Z637,Z637⟩,⟨Z1424,Z5350,Z1424,Z1424⟩,⟨Z2187,(R (R Z6218 u44 44) u108 108),Z2187,Z2187⟩,⟨Z3375,(R Z7641 u116 116),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3710,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u65 Z851 65),Z4654,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1720,Z5509,Z1720,Z1720⟩,⟨Z2489,(R (R Z6846 u28 28) u116 116),Z2489,Z2489⟩⟩,⟨⟨(R u7 Z335 7),Z3999,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u117 Z1056 117),Z4854,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1845,Z5623,Z1845,Z1845⟩,⟨(R (R Z2689 u20 20) u56 56),(R (R Z7033 u44 44) u108 108),(R (R Z2689 u20 20) u56 56),(R (R Z2689 u20 20) u56 56)⟩⟩,⟨⟨Z522,Z4296,Z522,Z522⟩,⟨(R u57 Z1244 57),Z5258,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2041,Z5781,Z2041,Z2041⟩,⟨(R u121 Z3046 121),(R Z7413 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u78 Z691 78),Z4448,(R u78 Z691 78),(R u78 Z691 78)⟩,⟨Z1443,Z5380,Z1443,Z1443⟩,⟨(R Z2237 u108 108),(R Z6442 u116 116),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3433,(R (R Z7714 u44 44) u108 108),Z3433,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3545,(R (R (R Z7763 u28 28) u44 44) u108 108),(R u1 Z13 1)⟩,⟨(R u71 Z733 71),Z4508,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u126 (R u78 Z1545 78) 126),Z5425,(R u126 (R u78 Z1545 78) 126),(R u126 (R u78 Z1545 78) 126)⟩,⟨(R Z2346 u125 125),(R Z6646 u116 116),(R Z2346 u125 125),(R Z2346 u125 125)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3764,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z904 84),Z4779,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1757,Z5535,Z1757,Z1757⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z6913 u44 44) u108 108),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨Z386,Z4201,Z386,Z386⟩,⟨Z1114,Z5196,Z1114,Z1114⟩,⟨(R u117 Z1914 117),Z5672,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u120 Z2857 120),(R (R Z7163 u44 44) u108 108),(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨(R (R Z570 u28 28) u44 44),Z4347,(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,⟨Z1317,Z5293,Z1317,Z1317⟩,⟨Z2083,Z5855,Z2083,Z2083⟩,⟨(R u126 Z3206 126),(R Z7502 u28 28),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3611,(R (R Z7819 u44 44) u108 108),(R u65 Z30 65)⟩,⟨(R u78 Z785 78),Z4546,(R u78 Z785 78),(R u78 Z785 78)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5448,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u63 Z2411 63),(R Z6754 u28 28),(R u63 Z2411 63),(R u63 Z2411 63)⟩⟩,⟨⟨(R u78 Z291 78),Z3859,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R u84 Z947 84),Z4801,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1790,Z5567,Z1790,Z1790⟩,⟨(R (R Z2608 u116 116) u118 118),Z6965,(R (R Z2608 u116 116) u118 118),(R (R Z2608 u116 116) u118 118)⟩⟩,⟨⟨Z440,Z4231,Z440,Z440⟩,⟨(R u31 (R u7 Z1149 7) 31),Z5220,(R u31 (R u7 Z1149 7) 31),(R u31 (R u7 Z1149 7) 31)⟩,⟨Z1965,Z5711,Z1965,Z1965⟩,⟨(R u57 Z2947 57),(R Z7250 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z597 u108 108),Z4383,(R Z597 u108 108),(R Z597 u108 108)⟩,⟨Z1377,Z5333,Z1377,Z1377⟩,⟨(R u121 Z2128 121),(R Z6022 u116 116),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3326,(R (R Z7608 u44 44) u108 108),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3666,(R (R (R Z7849 u44 44) u108 108) u116 116),(R u65 Z65 65)⟩,⟨Z811,Z4602,Z811,Z811⟩,⟨(R u65 Z1689 65),Z5475,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2451 u127 127),Z6811,(R Z2451 u127 127),(R Z2451 u127 127)⟩⟩,⟨⟨(R u71 Z321 71),Z3947,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R u84 Z1018 84) u116 116),Z4826,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1821,Z5602,Z1821,Z1821⟩,⟨Z2657,Z7009,Z2657,Z2657⟩⟩,⟨⟨(R u78 Z483 78),Z4271,(R u78 Z483 78),(R u78 Z483 78)⟩,⟨(R u120 Z1217 120),Z5240,(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R u71 Z2007 71),Z5753,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z7355 u28 28),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z651,Z4428,Z651,Z651⟩,⟨(R u84 Z1428 84),Z5355,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2207,Z6350,Z2207,Z2207⟩,⟨Z3384,(R Z7649 u28 28),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3718,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z864,Z4673,Z864,Z864⟩,⟨Z1729,Z5513,Z1729,Z1729⟩,⟨(R Z2501 u108 108),(R Z6861 u116 116),(R Z2501 u108 108),(R Z2501 u108 108)⟩⟩,⟨⟨(R u7 Z339 7),Z4014,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u117 Z1067 117),Z4868,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R (R Z1865 u108 108) u116 116),Z5630,(R (R Z1865 u108 108) u116 116),(R (R Z1865 u108 108) u116 116)⟩,⟨(R u117 Z2761 117),(R (R Z7049 u44 44) u108 108),(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨Z529,Z4314,Z529,Z529⟩,⟨(R u121 Z1265 121),Z5262,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2057,Z5794,Z2057,Z2057⟩,⟨(R u121 Z3059 121),(R Z7424 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u78 Z696 78),Z4463,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5385,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2241,Z6522,Z2241,Z2241⟩,⟨Z3445,(R (R Z7727 u44 44) u108 108),Z3445,Z3445⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3563,Z7797,(R u1 Z18 1)⟩,⟨(R u71 Z746 71),Z4519,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u31 Z1558 31),Z5432,(R u31 Z1558 31),(R u31 Z1558 31)⟩,⟨(R u126 (R u78 Z2384 78) 126),(R Z6682 u116 116),(R u126 (R u78 Z2384 78) 126),(R u126 (R u78 Z2384 78) 126)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3786,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z908,Z4786,Z908,Z908⟩,⟨Z1761,Z5543,Z1761,Z1761⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6922 u28 28),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u1 Z398 1),Z4208,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1126 u118 118),Z5201,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z1928,Z5678,Z1928,Z1928⟩,⟨(R u120 Z2913 120),Z7185,(R u120 Z2913 120),(R u120 Z2913 120)⟩⟩,⟨⟨Z575,Z4362,Z575,Z575⟩,⟨Z1328,Z5305,Z1328,Z1328⟩,⟨(R u57 Z2095 57),Z5970,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R Z7518 u44 44) u108 108),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3618,(R (R Z7827 u44 44) u108 108),(R u65 Z34 65)⟩,⟨Z791,Z4562,Z791,Z791⟩,⟨Z1650,Z5455,Z1650,Z1650⟩,⟨(R u63 Z2420 63),(R Z6762 u116 116),(R u63 Z2420 63),(R u63 Z2420 63)⟩⟩,⟨⟨(R u7 Z302 7),Z3863,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z969,Z4808,Z969,Z969⟩,⟨Z1796,Z5579,Z1796,Z1796⟩,⟨Z2614,(R (R Z6978 u44 44) u108 108),Z2614,Z2614⟩⟩,⟨⟨(R Z461 u14 14),Z4236,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R u71 Z1167 71),Z5225,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z1976 u118 118),Z5719,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u121 Z2952 121),Z7267,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R Z621 u14 14),Z4394,(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R Z1389 u95 95),Z5340,(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z6070,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨Z3351,(R (R Z7619 u44 44) u108 108),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3675,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u1 Z823 1),Z4622,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1698 65),Z5482,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2463,Z6817,Z2463,Z2463⟩⟩,⟨⟨(R u71 Z326 71),Z3985,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R u84 Z1022 84) u116 116),Z4833,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨Z1828,Z5609,Z1828,Z1828⟩,⟨(R Z2661 u116 116),(R Z7020 u116 116),(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨Z490,Z4279,Z490,Z490⟩,⟨(R u120 Z1223 120),Z5247,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u71 Z2016 71),Z5761,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z3021 57),(R (R Z7373 u44 44) u108 108),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u78 Z682 78),Z4434,(R u78 Z682 78),(R u78 Z682 78)⟩,⟨Z1432,Z5361,Z1432,Z1432⟩,⟨(R Z2214 u44 44),Z6390,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3390,(R (R Z7678 u44 44) u108 108),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3735,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z882,Z4686,Z882,Z882⟩,⟨Z1741,Z5519,Z1741,Z1741⟩,⟨(R Z2505 u108 108),Z6868,(R Z2505 u108 108),(R Z2505 u108 108)⟩⟩,⟨⟨(R u7 Z343 7),Z4026,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1079,Z4876,Z1079,Z1079⟩,⟨(R (R Z1869 u108 108) u116 116),Z5638,(R (R Z1869 u108 108) u116 116),(R (R Z1869 u108 108) u116 116)⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R Z7078 u44 44) u108 108),(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩⟩,⟨⟨Z538,Z4319,Z538,Z538⟩,⟨(R u121 Z1274 121),Z5269,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u120 Z2064 120),Z5802,(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z7449 u28 28) u44 44) u108 108),(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z3092 u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u78 Z702 78),Z4474,(R u78 Z702 78),(R u78 Z702 78)⟩,⟨(R (R Z1496 u95 95) u125 125),Z5392,(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z6550 u28 28),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3470,(R Z7742 u28 28),Z3470,Z3470⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3570,(R Z7801 u116 116),(R u65 Z22 65)⟩,⟨Z768,Z4527,Z768,Z768⟩,⟨(R u63 (R u31 Z1566 31) 63),Z5436,(R u63 (R u31 Z1566 31) 63),(R u63 (R u31 Z1566 31) 63)⟩,⟨(R u126 Z2391 126),(R Z6702 u116 116),(R u126 Z2391 126),(R u126 Z2391 126)⟩⟩,⟨⟨Z247,Z3824,Z247,Z247⟩,⟨Z917,Z4790,Z917,Z917⟩,⟨Z1765,Z5549,Z1765,Z1765⟩,⟨(R u54 Z2567 54),Z6929,(R u54 Z2567 54),(R u54 Z2567 54)⟩⟩,⟨⟨(R u65 Z421 65),Z4212,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u7 Z1132 7),Z5208,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1937,Z5685,Z1937,Z1937⟩,⟨(R u120 (R (R Z2926 u116 116) u118 118) 120),(R Z7200 u116 116),(R u120 (R (R Z2926 u116 116) u118 118) 120),(R u120 (R (R Z2926 u116 116) u118 118) 120)⟩⟩,⟨⟨Z583,Z4371,Z583,Z583⟩,⟨Z1340,Z5317,Z1340,Z1340⟩,⟨(R u121 Z2112 121),Z5986,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u126 (R u120 Z3304 120) 126),(R (R Z7553 u44 44) u108 108),(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3644,Z7831,(R u1 Z38 1)⟩,⟨(R u78 Z797 78),Z4570,(R u78 Z797 78),(R u78 Z797 78)⟩,⟨(R Z1655 u95 95),Z5459,(R Z1655 u95 95),(R Z1655 u95 95)⟩,⟨Z2431,(R Z6783 u28 28),Z2431,Z2431⟩⟩,⟨⟨(R u7 Z309 7),Z3875,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u84 Z1001 84),Z4815,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1808,Z5591,Z1808,Z1808⟩,⟨Z2623,Z6985,Z2623,Z2623⟩⟩,⟨⟨(R u78 Z472 78),Z4254,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1184,Z5229,Z1184,Z1184⟩,⟨(R u7 Z1986 7),Z5727,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2957 121),(R (R Z7279 u44 44) u108 108),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u78 Z629 78),Z4401,(R u78 Z629 78),(R u78 Z629 78)⟩,⟨(R Z1393 u95 95),Z5344,(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2180,(R (R Z6086 u44 44) u108 108),Z2180,Z2180⟩,⟨Z3357,(R (R Z7629 u44 44) u108 108),Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z88,Z3694,Z88,Z88⟩,⟨(R u65 Z843 65),Z4642,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1704 65),Z5492,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2479 u44 44) u64 64),(R Z6841 u28 28),(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩⟩,⟨⟨(R u71 Z330 71),Z3990,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1049 u53 53),Z4844,(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z1837,Z5615,Z1837,Z1837⟩,⟨Z2668,Z7026,Z2668,Z2668⟩⟩,⟨⟨Z514,Z4291,Z514,Z514⟩,⟨(R u120 Z1228 120),Z5251,(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R u71 Z2022 71),Z5769,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u63 (R u57 Z3031 57) 63),(R (R Z7392 u44 44) u108 108),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u78 Z686 78),Z4442,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R u84 Z1437 84),Z5367,(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨Z2232,Z6426,Z2232,Z2232⟩,⟨Z3425,(R Z7692 u28 28),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3741,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u84 Z892 84),Z4703,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1749,Z5524,Z1749,Z1749⟩,⟨(R u57 Z2516 57),(R (R Z6878 u44 44) u108 108),(R u57 Z2516 57),(R u57 Z2516 57)⟩⟩,⟨⟨(R u71 Z363 71),Z4042,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u54 Z1092 54),Z4883,(R u54 Z1092 54),(R u54 Z1092 54)⟩,⟨(R Z1894 u53 53),Z5657,(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R u62 (R u54 Z2792 54) 62),(R Z7108 u28 28),(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩⟩,⟨⟨Z544,Z4326,Z544,Z544⟩,⟨(R u121 Z1280 121),Z5277,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u120 Z2070 120),Z5818,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R (R Z3118 u108 108) u116 116),(R (R Z7470 u44 44) u108 108),(R (R Z3118 u108 108) u116 116),(R (R Z3118 u108 108) u116 116)⟩⟩,⟨⟨(R u7 Z707 7),Z4489,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u126 Z1530 126),Z5403,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2323,Z6602,Z2323,Z2323⟩,⟨Z3498,(R (R (R Z7750 u28 28) u44 44) u108 108),Z3498,Z3498⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3517,(R (R Z7757 u28 28) u116 116),(R u1 Z5 1)⟩,⟨(R u31 (R u7 Z722 7) 31),Z4495,(R u31 (R u7 Z722 7) 31),(R u31 (R u7 Z722 7) 31)⟩,⟨(R u126 Z1541 126),Z5421,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R Z2342 u125 125),Z6634,(R Z2342 u125 125),(R Z2342 u125 125)⟩⟩,⟨⟨(R u84 Z187 84),Z3760,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u84 Z901 84),Z4773,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1754,Z5532,Z1754,Z1754⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R Z6897 u44 44) u108 108),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R u71 Z368 71),Z4196,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1107,Z5193,Z1107,Z1107⟩,⟨(R u117 Z1905 117),Z5666,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u120 (R u117 Z2852 117) 120),(R (R Z7148 u44 44) u108 108),(R u120 (R u117 Z2852 117) 120),(R u120 (R u117 Z2852 117) 120)⟩⟩,⟨⟨Z551,Z4338,Z551,Z551⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5287,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u120 Z2075 120),Z5838,(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨(R u126 Z3202 126),(R (R (R Z7484 u44 44) u108 108) u116 116),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3593,(R (R (R Z7813 u44 44) u108 108) u116 116),(R u65 Z27 65)⟩,⟨(R Z780 u14 14),Z4534,(R Z780 u14 14),(R Z780 u14 14)⟩,⟨(R u31 Z1574 31),Z5445,(R u31 Z1574 31),(R u31 Z1574 31)⟩,⟨(R u63 Z2404 63),(R (R Z6744 u44 44) u108 108),(R u63 Z2404 63),(R u63 Z2404 63)⟩⟩,⟨⟨(R u78 Z288 78),Z3840,(R u78 Z288 78),(R u78 Z288 78)⟩,⟨(R Z942 u20 20),Z4797,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1782,Z5560,Z1782,Z1782⟩,⟨(R Z2584 u58 58),(R (R Z6955 u44 44) u108 108),(R Z2584 u58 58),(R Z2584 u58 58)⟩⟩,⟨⟨(R u65 Z430 65),Z4226,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u31 (R u7 Z1143 7) 31),Z5215,(R u31 (R u7 Z1143 7) 31),(R u31 (R u7 Z1143 7) 31)⟩,⟨Z1957,Z5696,Z1957,Z1957⟩,⟨(R u57 Z2941 57),(R Z7225 u116 116),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R Z594 u108 108),Z4379,(R Z594 u108 108),(R Z594 u108 108)⟩,⟨(R Z1365 u28 28),Z5329,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u121 Z2123 121),Z6010,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3321,(R Z7590 u28 28),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3656,(R (R Z7839 u44 44) u108 108),(R u65 Z62 65)⟩,⟨Z803,Z4594,Z803,Z803⟩,⟨(R u1 Z1666 1),Z5471,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2448 u127 127),(R Z6791 u116 116),(R Z2448 u127 127),(R Z2448 u127 127)⟩⟩,⟨⟨(R u71 Z318 71),Z3885,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u84 Z1010 84),Z4820,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1817,Z5599,Z1817,Z1817⟩,⟨Z2637,(R Z6996 u28 28),Z2637,Z2637⟩⟩,⟨⟨(R u78 Z479 78),Z4264,(R u78 Z479 78),(R u78 Z479 78)⟩,⟨(R (R Z1207 u20 20) u56 56),Z5237,(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨(R u7 Z1995 7),Z5738,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7337,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z638,Z4424,Z638,Z638⟩,⟨(R u84 Z1425 84),Z5352,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R Z2188 u108 108),Z6222,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3376,(R Z7646 u28 28),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3713,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u65 Z854 65),Z4655,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1723,Z5510,Z1723,Z1723⟩,⟨Z2490,Z6856,Z2490,Z2490⟩⟩,⟨⟨(R u7 Z336 7),Z4002,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u117 Z1058 117),Z4857,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1848,Z5625,Z1848,Z1848⟩,⟨(R (R Z2692 u20 20) u56 56),(R Z7036 u116 116),(R (R Z2692 u20 20) u56 56),(R (R Z2692 u20 20) u56 56)⟩⟩,⟨⟨Z523,Z4306,Z523,Z523⟩,⟨(R u57 Z1245 57),Z5259,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2048,Z5789,Z2048,Z2048⟩,⟨(R u121 Z3047 121),(R (R Z7419 u44 44) u108 108),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u78 Z692 78),Z4450,(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1447,Z5382,Z1447,Z1447⟩,⟨(R Z2238 u108 108),Z6446,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3437,(R Z7716 u116 116),Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3546,(R (R (R (R Z7764 u28 28) u44 44) u108 108) u116 116),(R u1 Z14 1)⟩,⟨(R u71 Z736 71),Z4514,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u126 (R u78 Z1546 78) 126),Z5426,(R u126 (R u78 Z1546 78) 126),(R u126 (R u78 Z1546 78) 126)⟩,⟨(R u126 Z2377 126),Z6650,(R u126 Z2377 126),(R u126 Z2377 126)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3769,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z905 84),Z4782,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1758,Z5536,Z1758,Z1758⟩,⟨(R u121 Z2547 121),Z6916,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u1 Z389 1),Z4203,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1116,Z5197,Z1116,Z1116⟩,⟨Z1919,Z5673,Z1919,Z1919⟩,⟨(R u117 Z2863 117),(R (R Z7167 u44 44) u108 108),(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),Z4348,(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨Z1322,Z5296,Z1322,Z1322⟩,⟨(R u57 Z2086 57),Z5954,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 Z3209 126),Z7506,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3613,(R Z7821 u116 116),(R u65 Z31 65)⟩,⟨(R u78 Z787 78),Z4547,(R u78 Z787 78),(R u78 Z787 78)⟩,⟨Z1643,Z5449,Z1643,Z1643⟩,⟨(R u63 Z2413 63),Z6756,(R u63 Z2413 63),(R u63 Z2413 63)⟩⟩,⟨⟨Z292,Z3860,Z292,Z292⟩,⟨(R u84 Z948 84),Z4802,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1791,Z5570,Z1791,Z1791⟩,⟨(R Z2611 u118 118),(R Z6969 u116 116),(R Z2611 u118 118),(R Z2611 u118 118)⟩⟩,⟨⟨Z450,Z4232,Z450,Z450⟩,⟨(R u71 Z1158 71),Z5222,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z1971 u118 118),Z5712,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R Z7253 u28 28) u44 44) u108 108),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R Z598 u108 108),Z4386,(R Z598 u108 108),(R Z598 u108 108)⟩,⟨Z1381,Z5334,Z1381,Z1381⟩,⟨Z2131,Z6026,Z2131,Z2131⟩,⟨Z3327,Z7609,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3668,(R (R (R Z7851 u44 44) u108 108) u116 116),(R u65 Z66 65)⟩,⟨(R u1 Z814 1),Z4603,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1692 65),Z5476,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2452 u127 127),(R (R Z6814 u44 44) u108 108),(R Z2452 u127 127),(R Z2452 u127 127)⟩⟩,⟨⟨(R u71 Z322 71),Z3955,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R u84 Z1019 84) u116 116),Z4830,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1822,Z5603,Z1822,Z1822⟩,⟨Z2658,(R (R Z7012 u44 44) u108 108),Z2658,Z2658⟩⟩,⟨⟨(R u78 Z484 78),Z4274,(R u78 Z484 78),(R u78 Z484 78)⟩,⟨(R u84 Z1219 84),Z5241,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u71 Z2010 71),Z5754,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3018,(R Z7356 u28 28),Z3018,Z3018⟩⟩,⟨⟨(R u78 Z679 78),Z4430,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R u84 Z1429 84),Z5356,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R Z2210 u44 44),Z6374,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3385,(R (R Z7663 u44 44) u108 108),Z3385,Z3385⟩⟩⟩,⟨⟨⟨Z141,Z3719,Z141,Z141⟩,⟨Z869,Z4674,Z869,Z869⟩,⟨Z1732,Z5514,Z1732,Z1732⟩,⟨(R Z2502 u108 108),Z6864,(R Z2502 u108 108),(R Z2502 u108 108)⟩⟩,⟨⟨(R u7 Z340 7),Z4018,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1070,Z4869,Z1070,Z1070⟩,⟨(R Z1866 u108 108),Z5632,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u117 Z2764 117),(R Z7051 u116 116),(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨Z531,Z4315,Z531,Z531⟩,⟨(R u121 Z1268 121),Z5263,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u120 Z2059 120),Z5796,(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨(R u121 Z3060 121),(R (R Z7430 u44 44) u108 108),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u78 Z699 78),Z4464,(R u78 Z699 78),(R u78 Z699 78)⟩,⟨Z1481,Z5388,Z1481,Z1481⟩,⟨Z2295,(R Z6526 u116 116),Z2295,Z2295⟩,⟨Z3446,(R (R (R Z7728 u44 44) u108 108) u116 116),Z3446,Z3446⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3564,Z7798,(R u65 Z19 65)⟩,⟨(R u71 Z749 71),Z4523,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u63 (R u31 Z1560 31) 63),Z5433,(R u63 (R u31 Z1560 31) 63),(R u63 (R u31 Z1560 31) 63)⟩,⟨(R u126 Z2386 126),(R (R Z6690 u44 44) u108 108),(R u126 Z2386 126),(R u126 Z2386 126)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3799,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z909,Z4787,Z909,Z909⟩,⟨Z1762,Z5544,Z1762,Z1762⟩,⟨Z2560,Z6925,Z2560,Z2560⟩⟩,⟨⟨(R u1 Z402 1),Z4209,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R Z1127 u118 118),Z5202,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u54 Z1930 54),Z5680,(R u54 Z1930 54),(R u54 Z1930 54)⟩,⟨(R u120 Z2914 120),Z7191,(R u120 Z2914 120),(R u120 Z2914 120)⟩⟩,⟨⟨Z577,Z4363,Z577,Z577⟩,⟨Z1336,Z5313,Z1336,Z1336⟩,⟨(R u57 Z2097 57),Z5974,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u126 (R u120 Z3301 120) 126),(R Z7520 u116 116),(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩⟩,⟨⟨⟨Z35,Z3619,(R (R (R Z7828 u44 44) u108 108) u116 116),Z35⟩,⟨Z794,Z4565,Z794,Z794⟩,⟨Z1651,Z5456,Z1651,Z1651⟩,⟨Z2423,(R Z6769 u28 28),Z2423,Z2423⟩⟩,⟨⟨(R u7 Z304 7),Z3864,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u84 Z997 84),Z4811,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1797,Z5587,Z1797,Z1797⟩,⟨Z2616,Z6979,Z2616,Z2616⟩⟩,⟨⟨(R u78 Z467 78),Z4246,(R u78 Z467 78),(R u78 Z467 78)⟩,⟨(R u71 Z1171 71),Z5226,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z1977,Z5720,Z1977,Z1977⟩,⟨(R u121 Z2953 121),(R (R Z7274 u44 44) u108 108),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z625,Z4396,Z625,Z625⟩,⟨(R Z1390 u95 95),Z5341,(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z6074,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨Z3352,(R (R Z7623 u44 44) u108 108),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3689,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u1 Z825 1),Z4623,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u65 Z1700 65),Z5486,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R Z6825 u44 44) u108 108),(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩⟩,⟨⟨(R u71 Z327 71),Z3986,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1023,Z4836,Z1023,Z1023⟩,⟨Z1830,Z5610,Z1830,Z1830⟩,⟨(R Z2662 u116 116),Z7021,(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨Z493,Z4283,Z493,Z493⟩,⟨(R u120 Z1224 120),Z5248,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u71 Z2018 71),Z5762,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z3022 57),(R (R Z7379 u44 44) u108 108),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u78 Z683 78),Z4435,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u84 Z1434 84),Z5363,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨Z2215,(R Z6394 u116 116),Z2215,Z2215⟩,⟨Z3415,(R (R Z7682 u44 44) u108 108),Z3415,Z3415⟩⟩⟩,⟨⟨⟨Z163,Z3737,Z163,Z163⟩,⟨Z884,Z4687,Z884,Z884⟩,⟨Z1743,Z5521,Z1743,Z1743⟩,⟨(R Z2506 u108 108),(R (R Z6870 u44 44) u108 108),(R Z2506 u108 108),(R Z2506 u108 108)⟩⟩,⟨⟨(R u7 Z344 7),Z4027,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1082,Z4877,Z1082,Z1082⟩,⟨(R (R Z1870 u108 108) u116 116),Z5641,(R (R Z1870 u108 108) u116 116),(R (R Z1870 u108 108) u116 116)⟩,⟨(R (R (R u117 Z2770 117) u118 118) u125 125),(R Z7080 u116 116),(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R u117 Z2770 117) u118 118) u125 125)⟩⟩,⟨⟨Z540,Z4320,Z540,Z540⟩,⟨(R u121 Z1276 121),Z5270,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2067,Z5805,Z2067,Z2067⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z7450 u28 28),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u78 Z703 78),Z4478,(R u78 Z703 78),(R u78 Z703 78)⟩,⟨(R (R Z1497 u95 95) u125 125),Z5395,(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩,⟨(R (R Z2319 u46 46) u61 61),(R (R (R Z6554 u28 28) u44 44) u108 108),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3471,(R Z7743 u28 28),Z3471,Z3471⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3572,Z7802,(R u65 Z23 65)⟩,⟨Z776,Z4529,Z776,Z776⟩,⟨(R u63 (R u31 Z1568 31) 63),Z5437,(R u63 (R u31 Z1568 31) 63),(R u63 (R u31 Z1568 31) 63)⟩,⟨(R u126 (R u78 Z2393 78) 126),(R Z6710 u116 116),(R u126 (R u78 Z2393 78) 126),(R u126 (R u78 Z2393 78) 126)⟩⟩,⟨⟨(R Z268 u14 14),Z3830,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z928,Z4791,Z928,Z928⟩,⟨Z1767,Z5552,Z1767,Z1767⟩,⟨(R u54 Z2572 54),(R Z6930 u116 116),(R u54 Z2572 54),(R u54 Z2572 54)⟩⟩,⟨⟨(R u65 Z422 65),Z4214,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u7 Z1135 7),Z5209,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z1946 u46 46),Z5687,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u120 (R (R Z2927 u116 116) u118 118) 120),(R (R Z7211 u44 44) u108 108),(R u120 (R (R Z2927 u116 116) u118 118) 120),(R u120 (R (R Z2927 u116 116) u118 118) 120)⟩⟩,⟨⟨Z584,Z4372,Z584,Z584⟩,⟨Z1341,Z5318,Z1341,Z1341⟩,⟨(R u121 Z2115 121),(R Z5990 u28 28),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u126 (R u120 Z3305 120) 126),(R (R Z7557 u44 44) u108 108),(R u126 (R u120 Z3305 120) 126),(R u126 (R u120 Z3305 120) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3645,(R Z7832 u116 116),(R u1 Z39 1)⟩,⟨(R u78 Z798 78),Z4571,(R u78 Z798 78),(R u78 Z798 78)⟩,⟨(R Z1656 u95 95),Z5462,(R Z1656 u95 95),(R Z1656 u95 95)⟩,⟨Z2432,Z6785,Z2432,Z2432⟩⟩,⟨⟨(R u7 Z310 7),Z3880,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u84 Z1002 84),Z4816,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1813,Z5592,Z1813,Z1813⟩,⟨Z2625,(R (R Z6988 u44 44) u108 108),Z2625,Z2625⟩⟩,⟨⟨(R u78 Z473 78),Z4255,(R u78 Z473 78),(R u78 Z473 78)⟩,⟨Z1196,Z5230,Z1196,Z1196⟩,⟨(R u7 Z1987 7),Z5730,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2961 121),(R (R Z7283 u44 44) u108 108),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u78 Z631 78),Z4403,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1421,Z5345,Z1421,Z1421⟩,⟨(R Z2183 u108 108),(R Z6094 u116 116),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3359,(R Z7630 u116 116),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3696,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u65 Z845 65),Z4643,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1706,Z5494,Z1706,Z1706⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),(R Z6843 u28 28),(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩⟩,⟨⟨(R u71 Z331 71),Z3994,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1051,Z4847,Z1051,Z1051⟩,⟨(R Z1839 u44 44),Z5617,(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨Z2669,(R (R Z7027 u44 44) u108 108),Z2669,Z2669⟩⟩,⟨⟨Z515,Z4292,Z515,Z515⟩,⟨Z1235,Z5252,Z1235,Z1235⟩,⟨(R u71 Z2023 71),Z5772,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z3032 57),(R (R (R Z7393 u44 44) u108 108) u116 116),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u78 Z687 78),Z4443,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R u84 Z1438 84),Z5371,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2233,Z6430,Z2233,Z2233⟩,⟨Z3427,(R (R (R Z7693 u28 28) u44 44) u108 108),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3756,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u84 Z894 84),Z4768,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1750,Z5525,Z1750,Z1750⟩,⟨(R u57 Z2521 57),(R (R (R Z6879 u44 44) u108 108) u116 116),(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨(R u71 Z364 71),Z4043,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u54 Z1095 54),Z4887,(R u54 Z1095 54),(R u54 Z1095 54)⟩,⟨(R Z1897 u53 53),Z5658,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨Z2825,Z7112,Z2825,Z2825⟩⟩,⟨⟨Z545,Z4327,Z545,Z545⟩,⟨Z1282,Z5278,Z1282,Z1282⟩,⟨Z2071,Z5821,Z2071,Z2071⟩,⟨(R Z3119 u116 116),Z7471,(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R u7 Z710 7),Z4490,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u126 Z1533 126),Z5406,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨Z2332,Z6610,Z2332,Z2332⟩,⟨Z3500,(R Z7751 u28 28),Z3500,Z3500⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3519,(R (R (R Z7759 u28 28) u44 44) u108 108),(R u1 Z6 1)⟩,⟨(R u7 Z723 7),Z4496,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u126 (R u78 Z1542 78) 126),Z5422,(R u126 (R u78 Z1542 78) 126),(R u126 (R u78 Z1542 78) 126)⟩,⟨(R Z2344 u125 125),(R (R Z6638 u44 44) u108 108),(R Z2344 u125 125),(R Z2344 u125 125)⟩⟩,⟨⟨Z189,Z3762,Z189,Z189⟩,⟨(R u84 Z902 84),Z4774,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1755,Z5533,Z1755,Z1755⟩,⟨(R u121 Z2541 121),Z6905,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u71 Z369 71),Z4199,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1108,Z5194,Z1108,Z1108⟩,⟨(R u117 Z1909 117),Z5667,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u120 (R u117 Z2854 117) 120),(R (R Z7154 u44 44) u108 108),(R u120 (R u117 Z2854 117) 120),(R u120 (R u117 Z2854 117) 120)⟩⟩,⟨⟨Z557,Z4342,Z557,Z557⟩,⟨(R (R Z1312 u28 28) u58 58),Z5290,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u120 Z2076 120),Z5841,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u126 Z3203 126),(R (R Z7485 u44 44) u108 108),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3596,(R (R Z7814 u44 44) u108 108),(R u65 Z28 65)⟩,⟨(R Z781 u14 14),Z4535,(R Z781 u14 14),(R Z781 u14 14)⟩,⟨Z1606,Z5446,Z1606,Z1606⟩,⟨(R u63 Z2407 63),(R Z6746 u116 116),(R u63 Z2407 63),(R u63 Z2407 63)⟩⟩,⟨⟨Z289,Z3854,Z289,Z289⟩,⟨Z943,Z4799,Z943,Z943⟩,⟨Z1787,Z5564,Z1787,Z1787⟩,⟨Z2596,(R Z6957 u116 116),Z2596,Z2596⟩⟩,⟨⟨(R u65 Z431 65),Z4227,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u31 (R u7 Z1146 7) 31),Z5216,(R u31 (R u7 Z1146 7) 31),(R u31 (R u7 Z1146 7) 31)⟩,⟨Z1961,Z5709,Z1961,Z1961⟩,⟨(R u57 Z2945 57),(R (R Z7234 u44 44) u108 108),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R Z595 u108 108),Z4380,(R Z595 u108 108),(R Z595 u108 108)⟩,⟨Z1370,Z5330,Z1370,Z1370⟩,⟨(R u121 Z2125 121),(R (R Z6014 u44 44) u108 108),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3323,(R (R (R Z7593 u28 28) u44 44) u108 108),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3658,(R (R (R Z7844 u44 44) u108 108) u116 116),(R u65 Z63 65)⟩,⟨Z804,Z4595,Z804,Z804⟩,⟨(R u1 Z1672 1),Z5473,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2449,(R (R Z6802 u44 44) u108 108),Z2449,Z2449⟩⟩,⟨⟨(R u71 Z319 71),Z3895,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u84 Z1013 84),Z4821,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1818,Z5600,Z1818,Z1818⟩,⟨Z2651,(R (R (R Z6997 u28 28) u44 44) u108 108),Z2651,Z2651⟩⟩,⟨⟨Z481,Z4266,Z481,Z481⟩,⟨(R u120 Z1212 120),Z5238,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u7 Z1996 7),Z5741,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R (R Z7339 u44 44) u108 108),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z641,Z4425,Z641,Z641⟩,⟨Z1426,Z5353,Z1426,Z1426⟩,⟨Z2189,(R (R Z6334 u44 44) u108 108),Z2189,Z2189⟩,⟨Z3378,(R Z7647 u28 28),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3715,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u65 Z856 65),Z4666,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1724,Z5511,Z1724,Z1724⟩,⟨Z2495,Z6858,Z2495,Z2495⟩⟩,⟨⟨(R u7 Z337 7),Z4006,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u117 Z1062 117),Z4862,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1851,Z5626,Z1851,Z1851⟩,⟨(R u117 Z2757 117),Z7042,(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨Z525,Z4307,Z525,Z525⟩,⟨(R u57 Z1248 57),Z5260,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2053 u56 56),Z5790,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u121 Z3048 121),Z7420,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u78 Z693 78),Z4451,(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R u31 Z1459 31),Z5383,(R u31 Z1459 31),(R u31 Z1459 31)⟩,⟨(R Z2239 u108 108),(R (R Z6478 u44 44) u108 108),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3441,(R (R Z7719 u44 44) u108 108),Z3441,Z3441⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3547,(R (R (R Z7765 u28 28) u44 44) u108 108),(R u1 Z15 1)⟩,⟨(R u71 Z740 71),Z4515,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u31 Z1554 31),Z5429,(R u31 Z1554 31),(R u31 Z1554 31)⟩,⟨(R u126 Z2380 126),(R (R Z6658 u44 44) u108 108),(R u126 Z2380 126),(R u126 Z2380 126)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3776,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z906 84),Z4784,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1759,Z5537,Z1759,Z1759⟩,⟨(R u121 Z2548 121),Z6919,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u1 Z392 1),Z4204,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1124 u118 118),Z5199,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z1924,Z5674,Z1924,Z1924⟩,⟨(R u117 Z2864 117),(R (R (R Z7168 u44 44) u108 108) u116 116),(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨Z573,Z4350,Z573,Z573⟩,⟨Z1325,Z5298,Z1325,Z1325⟩,⟨(R u57 Z2089 57),Z5962,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 (R (R Z3210 u118 118) u125 125) 126),(R (R Z7508 u44 44) u108 108),(R u126 (R (R Z3210 u118 118) u125 125) 126),(R u126 (R (R Z3210 u118 118) u125 125) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3615,(R (R Z7823 u44 44) u108 108),(R u65 Z32 65)⟩,⟨(R u78 Z788 78),Z4554,(R u78 Z788 78),(R u78 Z788 78)⟩,⟨Z1644,Z5452,Z1644,Z1644⟩,⟨(R u63 Z2415 63),Z6759,(R u63 Z2415 63),(R u63 Z2415 63)⟩⟩,⟨⟨(R u78 Z293 78),Z3861,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨(R u84 Z952 84),Z4805,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1793,Z5572,Z1793,Z1793⟩,⟨(R (R Z2612 u116 116) u118 118),(R Z6972 u28 28),(R (R Z2612 u116 116) u118 118),(R (R Z2612 u116 116) u118 118)⟩⟩,⟨⟨Z456,Z4234,Z456,Z456⟩,⟨(R u71 Z1161 71),Z5223,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z1974 u118 118),Z5715,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u121 Z2949 121),(R Z7254 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z599,Z4387,Z599,Z599⟩,⟨Z1387,Z5335,Z1387,Z1387⟩,⟨Z2136,Z6058,Z2136,Z2136⟩,⟨Z3337,(R (R Z7614 u44 44) u108 108),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3670,(R Z7852 u116 116),(R u65 Z67 65)⟩,⟨(R u1 Z817 1),Z4614,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1694 65),Z5479,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2453 u127 127),Z6815,(R Z2453 u127 127),(R Z2453 u127 127)⟩⟩,⟨⟨(R u71 Z324 71),Z3967,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R u84 Z1020 84) u116 116),Z4831,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z1824,Z5606,Z1824,Z1824⟩,⟨Z2659,Z7016,Z2659,Z2659⟩⟩,⟨⟨(R u78 Z485 78),Z4275,(R u78 Z485 78),(R u78 Z485 78)⟩,⟨(R u84 Z1220 84),Z5242,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u71 Z2012 71),Z5755,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z7357 u28 28),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u78 Z680 78),Z4431,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1430,Z5357,Z1430,Z1430⟩,⟨(R Z2212 u44 44),Z6378,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3386,(R (R Z7669 u44 44) u108 108),Z3386,Z3386⟩⟩⟩,⟨⟨⟨Z156,Z3722,Z156,Z156⟩,⟨Z873,Z4675,Z873,Z873⟩,⟨Z1739,Z5515,Z1739,Z1739⟩,⟨(R Z2503 u108 108),(R (R Z6865 u44 44) u108 108),(R Z2503 u108 108),(R Z2503 u108 108)⟩⟩,⟨⟨(R u7 Z341 7),Z4022,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1076,Z4870,Z1076,Z1076⟩,⟨(R Z1867 u116 116),Z5633,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R (R (R u117 Z2766 117) u118 118) u125 125),Z7071,(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R (R u117 Z2766 117) u118 118) u125 125)⟩⟩,⟨⟨Z532,Z4316,Z532,Z532⟩,⟨(R u121 Z1270 121),Z5266,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2061,Z5797,Z2061,Z2061⟩,⟨(R Z3069 u127 127),(R (R Z7440 u44 44) u108 108),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R u78 Z700 78),Z4470,(R u78 Z700 78),(R u78 Z700 78)⟩,⟨Z1490,Z5390,Z1490,Z1490⟩,⟨Z2310,(R Z6538 u28 28),Z2310,Z2310⟩,⟨Z3447,(R (R Z7729 u44 44) u108 108),Z3447,Z3447⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3566,(R (R Z7799 u44 44) u108 108),(R u65 Z20 65)⟩,⟨(R Z754 u95 95),Z4525,(R Z754 u95 95),(R Z754 u95 95)⟩,⟨(R u63 (R u31 Z1562 31) 63),Z5434,(R u63 (R u31 Z1562 31) 63),(R u63 (R u31 Z1562 31) 63)⟩,⟨(R u126 Z2388 126),(R (R (R Z6694 u44 44) u108 108) u116 116),(R u126 Z2388 126),(R u126 Z2388 126)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3821,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z910,Z4788,Z910,Z910⟩,⟨Z1763,Z5545,Z1763,Z1763⟩,⟨(R u54 Z2561 54),Z6926,(R u54 Z2561 54),(R u54 Z2561 54)⟩⟩,⟨⟨(R u65 Z415 65),Z4210,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1128 u118 118),Z5203,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z1931,Z5681,Z1931,Z1931⟩,⟨(R u120 Z2924 120),(R Z7192 u28 28),(R u120 Z2924 120),(R u120 Z2924 120)⟩⟩,⟨⟨Z578,Z4364,Z578,Z578⟩,⟨Z1337,Z5314,Z1337,Z1337⟩,⟨(R u57 Z2099 57),Z5978,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u126 Z3302 126),(R (R (R Z7527 u28 28) u44 44) u108 108),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3620,(R (R Z7829 u44 44) u108 108),(R u1 Z36 1)⟩,⟨(R u78 Z795 78),Z4566,(R u78 Z795 78),(R u78 Z795 78)⟩,⟨(R Z1653 u95 95),Z5457,(R Z1653 u95 95),(R Z1653 u95 95)⟩,⟨Z2428,(R (R Z6775 u44 44) u108 108),Z2428,Z2428⟩⟩,⟨⟨(R u7 Z306 7),Z3866,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u84 Z998 84),Z4813,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1799,Z5588,Z1799,Z1799⟩,⟨Z2619,(R Z6980 u116 116),Z2619,Z2619⟩⟩,⟨⟨Z469,Z4247,Z469,Z469⟩,⟨(R u71 Z1174 71),Z5227,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u7 Z1981 7),Z5725,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2955 121),Z7275,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u78 Z626 78),Z4399,(R u78 Z626 78),(R u78 Z626 78)⟩,⟨Z1391,Z5342,Z1391,Z1391⟩,⟨(R (R Z2161 u46 46) u58 58),Z6078,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3353,(R (R Z7627 u44 44) u108 108),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3690,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u1 Z827 1),Z4627,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u65 Z1701 65),Z5488,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R Z6835 u44 44) u108 108),(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩⟩,⟨⟨(R u71 Z328 71),Z3987,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1044,Z4838,Z1044,Z1044⟩,⟨Z1831,Z5611,Z1831,Z1831⟩,⟨(R Z2663 u116 116),(R (R Z7023 u44 44) u108 108),(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨Z497,Z4286,Z497,Z497⟩,⟨(R u120 (R u84 Z1226 84) 120),Z5249,(R u120 (R u84 Z1226 84) 120),(R u120 (R u84 Z1226 84) 120)⟩,⟨(R u71 Z2019 71),Z5763,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u63 (R u57 Z3029 57) 63),(R (R Z7384 u44 44) u108 108),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u78 Z684 78),Z4438,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R u84 Z1435 84),Z5365,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2226,Z6398,Z2226,Z2226⟩,⟨Z3422,(R (R (R Z7683 u44 44) u108 108) u116 116),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3738,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R Z887 u20 20),Z4688,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1744,Z5522,Z1744,Z1744⟩,⟨Z2507,(R (R Z6874 u44 44) u108 108),Z2507,Z2507⟩⟩,⟨⟨(R u71 Z361 71),Z4030,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1088,Z4878,Z1088,Z1088⟩,⟨Z1871,Z5645,Z1871,Z1871⟩,⟨(R u62 (R u54 Z2789 54) 62),(R (R Z7091 u44 44) u108 108),(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩⟩,⟨⟨Z541,Z4322,Z541,Z541⟩,⟨(R u121 Z1277 121),Z5271,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u120 Z2068 120),Z5809,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z7461,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u78 Z704 78),Z4482,(R u78 Z704 78),(R u78 Z704 78)⟩,⟨(R Z1498 u125 125),Z5397,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6558 u28 28),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3472,(R (R (R Z7744 u28 28) u44 44) u108 108),Z3472,Z3472⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3574,(R (R Z7808 u44 44) u108 108),(R u65 Z24 65)⟩,⟨Z777,Z4530,Z777,Z777⟩,⟨(R u63 (R u31 Z1569 31) 63),Z5438,(R u63 (R u31 Z1569 31) 63),(R u63 (R u31 Z1569 31) 63)⟩,⟨(R u126 (R u78 Z2394 78) 126),(R (R Z6727 u44 44) u108 108),(R u126 (R u78 Z2394 78) 126),(R u126 (R u78 Z2394 78) 126)⟩⟩,⟨⟨(R Z269 u14 14),Z3833,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R Z938 u20 20),Z4792,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1770,Z5553,Z1770,Z1770⟩,⟨(R u54 Z2573 54),Z6931,(R u54 Z2573 54),(R u54 Z2573 54)⟩⟩,⟨⟨(R u65 Z424 65),Z4215,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u31 (R u7 Z1137 7) 31),Z5210,(R u31 (R u7 Z1137 7) 31),(R u31 (R u7 Z1137 7) 31)⟩,⟨Z1951,Z5688,Z1951,Z1951⟩,⟨(R u120 (R Z2928 u118 118) 120),(R Z7217 u28 28),(R u120 (R Z2928 u118 118) 120),(R u120 (R Z2928 u118 118) 120)⟩⟩,⟨⟨Z586,Z4374,Z586,Z586⟩,⟨(R u31 Z1352 31),Z5320,(R u31 Z1352 31),(R u31 Z1352 31)⟩,⟨(R u121 Z2117 121),Z5998,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 Z3306 126),(R (R (R Z7562 u44 44) u108 108) u116 116),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3647,(R (R Z7833 u44 44) u108 108),(R u1 Z40 1)⟩,⟨(R u78 Z799 78),Z4582,(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R Z1657 u95 95),Z5465,(R Z1657 u95 95),(R Z1657 u95 95)⟩,⟨Z2434,Z6786,Z2434,Z2434⟩⟩,⟨⟨(R u7 Z315 7),Z3881,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u84 Z1004 84),Z4817,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1814,Z5593,Z1814,Z1814⟩,⟨Z2632,(R Z6990 u116 116),Z2632,Z2632⟩⟩,⟨⟨Z476,Z4259,Z476,Z476⟩,⟨(R Z1203 u20 20),Z5233,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u7 Z1990 7),Z5732,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2962 121),(R (R Z7287 u44 44) u108 108),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u78 Z632 78),Z4414,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u84 Z1422 84),Z5346,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R Z2185 u108 108),Z6102,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3372,Z7631,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3707,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u65 Z847 65),Z4650,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1712,Z5497,Z1712,Z1712⟩,⟨Z2482,(R (R (R Z6844 u28 28) u44 44) u108 108),Z2482,Z2482⟩⟩,⟨⟨(R u71 Z332 71),Z3996,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u117 Z1053 117),Z4852,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R Z1842 u44 44),Z5619,(R Z1842 u44 44),(R Z1842 u44 44)⟩,⟨Z2674,(R (R Z7031 u44 44) u108 108),Z2674,Z2674⟩⟩,⟨⟨Z518,Z4294,Z518,Z518⟩,⟨(R u57 Z1239 57),Z5253,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2030,Z5774,Z2030,Z2030⟩,⟨(R u57 Z3033 57),(R (R Z7394 u44 44) u108 108),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u78 Z689 78),Z4445,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1439,Z5375,Z1439,Z1439⟩,⟨Z2235,(R (R Z6434 u44 44) u108 108),Z2235,Z2235⟩,⟨Z3428,(R (R Z7695 u28 28) u116 116),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3757,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z895,Z4770,Z895,Z895⟩,⟨Z1751,Z5526,Z1751,Z1751⟩,⟨(R u57 Z2522 57),(R (R Z6880 u44 44) u108 108),(R u57 Z2522 57),(R u57 Z2522 57)⟩⟩,⟨⟨(R u71 Z365 71),Z4044,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1103,Z4889,Z1103,Z1103⟩,⟨(R u117 Z1900 117),Z5661,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u63 Z2842 63),(R (R Z7114 u44 44) u108 108),(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨Z546,Z4330,Z546,Z546⟩,⟨Z1288,Z5280,Z1288,Z1288⟩,⟨(R u120 Z2072 120),Z5823,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R Z3120 u108 108),(R (R Z7475 u44 44) u108 108),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u31 (R u7 Z713 7) 31),Z4491,(R u31 (R u7 Z713 7) 31),(R u31 (R u7 Z713 7) 31)⟩,⟨(R u126 Z1535 126),Z5410,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2334,(R (R Z6614 u44 44) u108 108),Z2334,Z2334⟩,⟨Z3501,(R (R Z7752 u28 28) u116 116),Z3501,Z3501⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3524,(R (R Z7761 u28 28) u116 116),(R u1 Z7 1)⟩,⟨(R u31 (R u7 Z725 7) 31),Z4506,(R u31 (R u7 Z725 7) 31),(R u31 (R u7 Z725 7) 31)⟩,⟨(R u126 Z1544 126),Z5424,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R Z2345 u125 125),Z6642,(R Z2345 u125 125),(R Z2345 u125 125)⟩⟩,⟨⟨Z194,Z3763,Z194,Z194⟩,⟨(R u84 Z903 84),Z4778,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1756,Z5534,Z1756,Z1756⟩,⟨(R u121 Z2542 121),Z6910,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u71 Z370 71),Z4200,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1110,Z5195,Z1110,Z1110⟩,⟨(R u117 Z1911 117),Z5670,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u120 (R u117 Z2855 117) 120),(R (R Z7159 u44 44) u108 108),(R u120 (R u117 Z2855 117) 120),(R u120 (R u117 Z2855 117) 120)⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z4346,(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5292,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2078,Z5845,Z2078,Z2078⟩,⟨(R u126 Z3205 126),(R Z7499 u116 116),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3609,(R Z7815 u116 116),(R u65 Z29 65)⟩,⟨(R Z784 u14 14),Z4536,(R Z784 u14 14),(R Z784 u14 14)⟩,⟨(R u31 Z1614 31),Z5447,(R u31 Z1614 31),(R u31 Z1614 31)⟩,⟨(R u63 Z2409 63),Z6753,(R u63 Z2409 63),(R u63 Z2409 63)⟩⟩,⟨⟨(R u78 Z290 78),Z3858,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R u84 Z945 84),Z4800,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1788,Z5566,Z1788,Z1788⟩,⟨(R (R Z2607 u116 116) u118 118),Z6964,(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩⟩,⟨⟨Z436,Z4230,Z436,Z436⟩,⟨(R u7 Z1148 7),Z5217,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1963,Z5710,Z1963,Z1963⟩,⟨(R u57 Z2946 57),(R (R Z7244 u44 44) u108 108),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R Z596 u108 108),Z4382,(R Z596 u108 108),(R Z596 u108 108)⟩,⟨Z1375,Z5332,Z1375,Z1375⟩,⟨(R u121 Z2126 121),Z6018,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3325,(R Z7594 u28 28),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3663,(R (R Z7845 u44 44) u108 108),(R u65 Z64 65)⟩,⟨Z809,Z4598,Z809,Z809⟩,⟨(R u1 Z1678 1),Z5474,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R Z2450 u127 127),(R Z6808 u28 28),(R Z2450 u127 127),(R Z2450 u127 127)⟩⟩,⟨⟨(R u71 Z320 71),Z3939,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u84 Z1017 84),Z4824,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1819,Z5601,Z1819,Z1819⟩,⟨Z2656,(R (R Z6999 u28 28) u116 116),Z2656,Z2656⟩⟩,⟨⟨Z482,Z4270,Z482,Z482⟩,⟨(R u120 (R u84 Z1215 84) 120),Z5239,(R u120 (R u84 Z1215 84) 120),(R u120 (R u84 Z1215 84) 120)⟩,⟨(R u7 Z1997 7),Z5745,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R (R Z7349 u44 44) u108 108),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z644,Z4427,Z644,Z644⟩,⟨Z1427,Z5354,Z1427,Z1427⟩,⟨Z2204,Z6338,Z2204,Z2204⟩,⟨Z3382,(R (R (R Z7648 u28 28) u44 44) u108 108),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3716,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z859,Z4667,Z859,Z859⟩,⟨Z1726,Z5512,Z1726,Z1726⟩,⟨Z2500,(R (R Z6859 u44 44) u108 108),Z2500,Z2500⟩⟩,⟨⟨(R u7 Z338 7),Z4010,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u117 Z1064 117),Z4866,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1857,Z5627,Z1857,Z1857⟩,⟨(R u117 Z2758 117),(R Z7043 u28 28),(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨Z526,Z4308,Z526,Z526⟩,⟨(R u57 Z1250 57),Z5261,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R Z2056 u56 56),Z5791,(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u121 Z3058 121),(R Z7421 u116 116),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u78 Z695 78),Z4462,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R u31 Z1461 31),Z5384,(R u31 Z1461 31),(R u31 Z1461 31)⟩,⟨(R Z2240 u108 108),(R (R Z6518 u44 44) u108 108),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3443,(R (R Z7723 u44 44) u108 108),Z3443,Z3443⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3550,(R (R Z7766 u28 28) u116 116),(R u1 Z17 1)⟩,⟨(R u71 Z742 71),Z4518,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u63 (R u31 Z1557 31) 63),Z5431,(R u63 (R u31 Z1557 31) 63),(R u63 (R u31 Z1557 31) 63)⟩,⟨(R u126 Z2382 126),(R (R Z6674 u44 44) u108 108),(R u126 Z2382 126),(R u126 Z2382 126)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3784,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z907,Z4785,Z907,Z907⟩,⟨Z1760,Z5540,Z1760,Z1760⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6920,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u1 Z396 1),Z4206,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R Z1125 u118 118),Z5200,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z1925,Z5675,Z1925,Z1925⟩,⟨(R u120 Z2912 120),(R (R Z7169 u44 44) u108 108),(R u120 Z2912 120),(R u120 Z2912 120)⟩⟩,⟨⟨Z574,Z4351,Z574,Z574⟩,⟨Z1326,Z5301,Z1326,Z1326⟩,⟨(R u57 Z2091 57),Z5966,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u63 (R u31 Z3231 31) 63),(R Z7510 u116 116),(R u63 (R u31 Z3231 31) 63),(R u63 (R u31 Z3231 31) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3616,(R Z7825 u116 116),(R u65 Z33 65)⟩,⟨Z790,Z4558,Z790,Z790⟩,⟨Z1649,Z5454,Z1649,Z1649⟩,⟨(R u63 Z2417 63),(R (R Z6760 u44 44) u108 108),(R u63 Z2417 63),(R u63 Z2417 63)⟩⟩,⟨⟨Z296,Z3862,Z296,Z296⟩,⟨Z958,Z4807,Z958,Z958⟩,⟨Z1794,Z5575,Z1794,Z1794⟩,⟨Z2613,Z6975,Z2613,Z2613⟩⟩,⟨⟨Z460,Z4235,Z460,Z460⟩,⟨(R u71 Z1165 71),Z5224,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z1975 u118 118),Z5718,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u121 Z2951 121),(R (R Z7255 u28 28) u116 116),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R Z620 u14 14),Z4391,(R Z620 u14 14),(R Z620 u14 14)⟩,⟨(R Z1388 u95 95),Z5338,(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨Z2145,(R Z6062 u28 28),Z2145,Z2145⟩,⟨Z3341,Z7615,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3672,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u1 Z821 1),Z4615,(R u1 Z821 1),(R u1 Z821 1)⟩,⟨(R u65 Z1695 65),Z5481,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2454,(R Z6816 u116 116),Z2454,Z2454⟩⟩,⟨⟨(R u71 Z325 71),Z3983,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R u84 Z1021 84) u116 116),Z4832,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z1825,Z5608,Z1825,Z1825⟩,⟨(R Z2660 u116 116),(R (R Z7018 u44 44) u108 108),(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨Z486,Z4278,Z486,Z486⟩,⟨(R u120 (R u84 Z1221 84) 120),Z5245,(R u120 (R u84 Z1221 84) 120),(R u120 (R u84 Z1221 84) 120)⟩,⟨(R u71 Z2013 71),Z5759,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z3020 57),(R (R (R Z7358 u28 28) u44 44) u108 108),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u78 Z681 78),Z4432,(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R u84 Z1431 84),Z5358,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R Z2213 u44 44),(R (R Z6386 u44 44) u108 108),(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3388,(R (R Z7674 u44 44) u108 108),Z3388,Z3388⟩⟩⟩,⟨⟨⟨Z159,Z3733,Z159,Z159⟩,⟨Z881,Z4676,Z881,Z881⟩,⟨Z1740,Z5516,Z1740,Z1740⟩,⟨Z2504,(R Z6867 u116 116),Z2504,Z2504⟩⟩,⟨⟨(R u7 Z342 7),Z4023,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1077,Z4871,Z1077,Z1077⟩,⟨(R (R Z1868 u108 108) u116 116),Z5636,(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,⟨(R (R (R u117 Z2767 117) u118 118) u125 125),(R Z7072 u28 28),(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R (R u117 Z2767 117) u118 118) u125 125)⟩⟩,⟨⟨Z535,Z4318,Z535,Z535⟩,⟨(R u121 Z1271 121),Z5268,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u120 Z2062 120),Z5800,(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨Z3071,(R Z7446 u28 28),Z3071,Z3071⟩⟩,⟨⟨(R u78 Z701 78),Z4473,(R u78 Z701 78),(R u78 Z701 78)⟩,⟨(R (R Z1495 u95 95) u125 125),Z5391,(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z6542 u28 28),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3469,(R Z7741 u28 28),Z3469,Z3469⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3569,Z7800,(R u65 Z21 65)⟩,⟨Z758,Z4526,Z758,Z758⟩,⟨(R u63 (R u31 Z1563 31) 63),Z5435,(R u63 (R u31 Z1563 31) 63),(R u63 (R u31 Z1563 31) 63)⟩,⟨(R u126 (R u78 Z2390 78) 126),(R (R Z6698 u44 44) u108 108),(R u126 (R u78 Z2390 78) 126),(R u126 (R u78 Z2390 78) 126)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3823,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z915,Z4789,Z915,Z915⟩,⟨Z1764,Z5546,Z1764,Z1764⟩,⟨Z2564,(R (R Z6928 u44 44) u108 108),Z2564,Z2564⟩⟩,⟨⟨(R u65 Z418 65),Z4211,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1129,Z5206,Z1129,Z1129⟩,⟨(R u54 Z1936 54),Z5682,(R u54 Z1936 54),(R u54 Z1936 54)⟩,⟨(R u120 (R (R Z2925 u116 116) u118 118) 120),(R (R Z7198 u44 44) u108 108),(R u120 (R (R Z2925 u116 116) u118 118) 120),(R u120 (R (R Z2925 u116 116) u118 118) 120)⟩⟩,⟨⟨Z580,Z4370,Z580,Z580⟩,⟨Z1339,Z5316,Z1339,Z1339⟩,⟨(R u57 Z2100 57),Z5982,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u126 Z3303 126),(R (R Z7548 u44 44) u108 108),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3642,(R Z7830 u116 116),(R u1 Z37 1)⟩,⟨(R u78 Z796 78),Z4567,(R u78 Z796 78),(R u78 Z796 78)⟩,⟨(R Z1654 u95 95),Z5458,(R Z1654 u95 95),(R Z1654 u95 95)⟩,⟨Z2429,Z6782,Z2429,Z2429⟩⟩,⟨⟨(R u7 Z308 7),Z3868,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u84 Z999 84),Z4814,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1805,Z5589,Z1805,Z1805⟩,⟨Z2620,(R Z6982 u28 28),Z2620,Z2620⟩⟩,⟨⟨Z470,Z4248,Z470,Z470⟩,⟨Z1182,Z5228,Z1182,Z1182⟩,⟨(R u7 Z1984 7),Z5726,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2956 121),(R Z7276 u116 116),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u78 Z628 78),Z4400,(R u78 Z628 78),(R u78 Z628 78)⟩,⟨(R Z1392 u95 95),Z5343,(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z6082,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨Z3355,(R (R (R Z7628 u44 44) u108 108) u116 116),Z3355,Z3355⟩⟩⟩,⟨⟨⟨Z87,Z3691,Z87,Z87⟩,⟨(R u65 Z840 65),Z4631,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1703 65),Z5489,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z6840 u28 28),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩⟩,⟨⟨(R u71 Z329 71),Z3988,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1046 u53 53),Z4843,(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1834,Z5612,Z1834,Z1834⟩,⟨(R Z2664 u116 116),(R Z7025 u116 116),(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨Z503,Z4290,Z503,Z503⟩,⟨(R u120 (R u84 Z1227 84) 120),Z5250,(R u120 (R u84 Z1227 84) 120),(R u120 (R u84 Z1227 84) 120)⟩,⟨(R u71 Z2021 71),Z5768,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u63 (R u57 Z3030 57) 63),(R (R Z7388 u44 44) u108 108),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R u78 Z685 78),Z4439,(R u78 Z685 78),(R u78 Z685 78)⟩,⟨Z1436,Z5366,Z1436,Z1436⟩,⟨Z2230,Z6422,Z2230,Z2230⟩,⟨Z3424,(R (R Z7684 u44 44) u108 108),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3739,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u84 Z891 84),Z4702,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1746,Z5523,Z1746,Z1746⟩,⟨(R u57 Z2509 57),(R Z6876 u116 116),(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u71 Z362 71),Z4031,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u54 Z1089 54),Z4881,(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨Z1893,Z5653,Z1893,Z1893⟩,⟨(R u62 (R u54 Z2790 54) 62),(R (R Z7103 u44 44) u108 108),(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩⟩,⟨⟨Z543,Z4325,Z543,Z543⟩,⟨(R u121 Z1279 121),Z5275,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2069,Z5817,Z2069,Z2069⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R Z7464 u44 44) u108 108),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z705,Z4486,Z705,Z705⟩,⟨(R (R Z1499 u95 95) u125 125),Z5401,(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩,⟨(R Z2321 u61 61),(R (R Z6562 u28 28) u116 116),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3495,(R (R Z7746 u28 28) u116 116),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3589,(R Z7810 u116 116),(R u65 Z25 65)⟩,⟨Z778,Z4531,Z778,Z778⟩,⟨(R u63 (R u31 Z1571 31) 63),Z5441,(R u63 (R u31 Z1571 31) 63),(R u63 (R u31 Z1571 31) 63)⟩,⟨Z2401,Z6737,Z2401,Z2401⟩⟩,⟨⟨Z270,Z3835,Z270,Z270⟩,⟨(R Z940 u20 20),Z4793,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1771,Z5554,Z1771,Z1771⟩,⟨Z2576,(R (R Z6942 u44 44) u108 108),Z2576,Z2576⟩⟩,⟨⟨(R u65 Z427 65),Z4218,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u7 Z1139 7),Z5211,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1954,Z5691,Z1954,Z1954⟩,⟨(R u120 (R (R Z2930 u116 116) u118 118) 120),(R (R Z7223 u44 44) u108 108),(R u120 (R (R Z2930 u116 116) u118 118) 120),(R u120 (R (R Z2930 u116 116) u118 118) 120)⟩⟩,⟨⟨Z589,Z4375,Z589,Z589⟩,⟨Z1355,Z5321,Z1355,Z1355⟩,⟨(R u121 Z2119 121),Z6002,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3318,(R (R Z7563 u44 44) u108 108),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3649,(R (R Z7837 u44 44) u108 108),(R u1 Z41 1)⟩,⟨(R u78 Z800 78),Z4583,(R u78 Z800 78),(R u78 Z800 78)⟩,⟨Z1658,Z5466,Z1658,Z1658⟩,⟨Z2438,(R (R Z6789 u44 44) u108 108),Z2438,Z2438⟩⟩,⟨⟨(R u7 Z316 7),Z3882,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u84 Z1007 84),Z4818,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1815,Z5596,Z1815,Z1815⟩,⟨Z2633,(R Z6993 u28 28),Z2633,Z2633⟩⟩,⟨⟨(R u78 Z477 78),Z4262,(R u78 Z477 78),(R u78 Z477 78)⟩,⟨(R (R Z1205 u20 20) u56 56),Z5235,(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨(R u7 Z1992 7),Z5733,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2963 121),(R (R (R Z7288 u44 44) u108 108) u116 116),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u78 Z635 78),Z4415,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1423,Z5347,Z1423,Z1423⟩,⟨(R Z2186 u108 108),(R (R Z6154 u44 44) u108 108),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3373,(R (R Z7639 u44 44) u108 108),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3708,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u65 Z849 65),Z4651,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1714,Z5501,Z1714,Z1714⟩,⟨Z2488,(R Z6845 u28 28),Z2488,Z2488⟩⟩,⟨⟨(R u71 Z333 71),Z3998,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1054,Z4853,Z1054,Z1054⟩,⟨(R Z1844 u44 44),Z5620,(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨Z2680,(R (R (R Z7032 u44 44) u108 108) u116 116),Z2680,Z2680⟩⟩,⟨⟨Z519,Z4295,Z519,Z519⟩,⟨(R u57 Z1242 57),Z5256,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2035,Z5777,Z2035,Z2035⟩,⟨(R u57 Z3034 57),(R (R Z7407 u44 44) u108 108),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u78 Z690 78),Z4447,(R u78 Z690 78),(R u78 Z690 78)⟩,⟨(R u84 Z1440 84),Z5376,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R Z2236 u108 108),Z6438,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3430,(R (R Z7708 u44 44) u108 108),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3758,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z897,Z4771,Z897,Z897⟩,⟨Z1752,Z5527,Z1752,Z1752⟩,⟨(R Z2530 u53 53),(R Z6881 u116 116),(R Z2530 u53 53),(R Z2530 u53 53)⟩⟩,⟨⟨(R u71 Z366 71),Z4191,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1104,Z4892,Z1104,Z1104⟩,⟨Z1902,Z5664,Z1902,Z1902⟩,⟨(R u63 Z2843 63),(R (R Z7124 u44 44) u108 108),(R u63 Z2843 63),(R u63 Z2843 63)⟩⟩,⟨⟨Z547,Z4331,Z547,Z547⟩,⟨Z1296,Z5285,Z1296,Z1296⟩,⟨(R u120 Z2073 120),Z5826,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R (R Z3123 u108 108) u116 116),(R (R Z7479 u44 44) u108 108),(R (R Z3123 u108 108) u116 116),(R (R Z3123 u108 108) u116 116)⟩⟩,⟨⟨(R u7 Z716 7),Z4492,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u126 (R u78 Z1536 78) 126),Z5419,(R u126 (R u78 Z1536 78) 126),(R u126 (R u78 Z1536 78) 126)⟩,⟨Z2336,Z6618,Z2336,Z2336⟩,⟨Z3503,(R Z7754 u28 28),Z3503,Z3503⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33469 ok33469)
