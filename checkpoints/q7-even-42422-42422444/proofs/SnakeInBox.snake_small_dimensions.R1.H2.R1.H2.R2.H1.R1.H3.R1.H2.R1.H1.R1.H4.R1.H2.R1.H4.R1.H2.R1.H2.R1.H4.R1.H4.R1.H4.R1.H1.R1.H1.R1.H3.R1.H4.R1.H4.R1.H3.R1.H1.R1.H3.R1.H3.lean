import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1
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
private def s23923 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1035945568885194776) (lf 90117) (lf 90117)) (node (lf 8633859947400709554314) (lf 8634112159970596012096) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 14430134467) (lf 3440941)) (node (node (lf 1302673) (lf 8412679162496524402732) (lf 1302673) (lf 1302673)) (node (lf 12550840499) (lf 1080992560946430048) (lf 12550840499) (lf 12550840499)) (lf 15504007363) (lf 3408241)) (node (node (lf 18143619751945) (lf 8855401024664405458996) (lf 18143619751945) (lf 18143619751945)) (node (lf 12819325087) (lf 936849887629803542) (lf 12819325087) (lf 12819325087)) (lf 62129856929895) (lf 1053941275965161483)) (node (node (lf 15235080355) (lf 1053968763756265526) (lf 15235080355) (lf 15235080355)) (lf 1477237857751474244) (lf 16577781975) (lf 1117018059967332363))) (node (node (node (lf 4630585349) (lf 1080989262411497496) (lf 4630585349) (lf 4630585349)) (node (lf 8707709976289488486564) (lf 8855419050058031251528) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 1761431) (lf 3391803)) (node (node (lf 5436088337) (lf 9150611975841031946284) (lf 5436088337) (lf 5436088337)) (node (lf 846777897163571348) (lf 720650714149552136) (lf 846777897163571348) (lf 846777897163571348)) (lf 129757741613220) (lf 3473785)) (node (node (lf 8043618172539877081226) (lf 9150611980239078457396) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 9445602264933595545760) (lf 7674611231267590848538) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 131407411994799) (lf 126450682740747)) (node (node (lf 125905692565667) (lf 9150485882748046737466) (lf 125905692565667) (lf 125905692565667)) (lf 14027415749) (lf 17248805055) (lf 1053936877918584856))) (node (node (node (lf 73735) (lf 837764092583657516) (lf 73735) (lf 73735)) (node (lf 12819226795) (lf 981902372954128470) (lf 12819226795) (lf 12819226795)) (lf 122060489244826) (lf 3244363)) (node (node (lf 5570256915) (lf 7084387492795500675124) (lf 5570256915) (lf 5570256915)) (node (lf 1414162721943142426) (lf 828747003226963980) (lf 1414162721943142426) (lf 1414162721943142426)) (lf 66528037642341) (lf 94561624227851)) (node (node (lf 2214846487) (lf 981890277923356726) (lf 2214846487) (lf 2214846487)) (node (lf 55530236715075) (lf 999887085186564128) (lf 55530236715075) (lf 55530236715075)) (lf 132507057660081) (lf 1035933474257109003)) (node (node (lf 15503515811) (lf 8634112156672061128762) (lf 15503515811) (lf 15503515811)) (lf 7449747535) (lf 3195139) (lf 6442893336))) (node (node (node (lf 1663115) (lf 9150422824656682041388) (lf 1663115) (lf 1663115)) (node (lf 16174686383) (lf 8486529214475047567450) (lf 16174686383) (lf 16174686383)) (lf 1004422578034032798) (lf 3457381)) (node (node (lf 1220741) (lf 8633941016587685855284) (lf 1220741) (lf 1220741)) (node (lf 1581245) (lf 675621314945531924) (lf 1581245) (lf 1581245)) (lf 129207851638955) (lf 837768490630152203)) (node (node (lf 1318945) (lf 1053959967663112246) (lf 1318945) (lf 1318945)) (node (lf 1613957) (lf 792726999885283370) (lf 1613957) (lf 1613957)) (lf 2023603) (lf 1080983766665396314)) (node (node (lf 101166882259080) (lf 8634040102376557953088) (lf 101166882259080) (lf 101166882259080)) (lf 16174948559) (lf 3162383) (lf 105559559241752)))) (node (node (node (node (lf 1204357) (lf 1026940568519524376) (lf 1204357) (lf 1204357)) (node (lf 1417261) (lf 9150666030031676768320) (lf 1417261) (lf 1417261)) (lf 1728661) (lf 3211569)) (node (node (lf 1433739) (lf 8486484153190006341676) (lf 1433739) (lf 1433739)) (node (lf 12550824083) (lf 8855473108646722584676) (lf 12550824083) (lf 12550824083)) (lf 8634112179769926238370) (lf 3506545)) (node (node (lf 1261025489527668744) (lf 8486484157588052852788) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 175926223028272) (lf 882787997316579350) (lf 175926223028272) (lf 175926223028272)) (lf 62129856897071) (lf 1116991671687872523)) (node (node (lf 1351717) (lf 1117021358502264886) (lf 1351717) (lf 1351717)) (lf 14027399365) (lf 25233924214) (lf 1117019159478976523))) (node (node (node (lf 4630683653) (lf 810742494550982700) (lf 4630683653) (lf 4630683653)) (node (lf 8707709976289488437388) (lf 1053952271081799752) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 2040023) (lf 3350935)) (node (node (lf 11879456909) (lf 9150666019036560490540) (lf 11879456909) (lf 11879456909)) (node (lf 11437512784544503578662) (lf 765686710423339016) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 16040911075) (lf 3219847)) (node (node (lf 10403094669) (lf 8855491096656953032756) (lf 10403094669) (lf 10403094669)) (node (lf 5033730115) (lf 101165405372442) (lf 5033730115) (lf 5033730115)) (lf 16040911023) (lf 136347495350283)) (node (node (lf 15369347237) (lf 8486484160886587736122) (lf 15369347237) (lf 15369347237)) (lf 13624713357) (lf 16040845503) (lf 864790088797028376))) (node (node (node (lf 9731907717) (lf 981879282806997036) (lf 9731907717) (lf 9731907717)) (node (lf 16040583343) (lf 1026938369496318038) (lf 16040583343) (lf 16040583343)) (lf 1826911) (lf 3424599)) (node (node (lf 14161191059) (lf 837768493180338228) (lf 14161191059) (lf 14161191059)) (node (lf 105015911211163) (lf 7010501415318493364236) (lf 105015911211163) (lf 105015911211163)) (lf 13282196222757368004680) (lf 900814492802809900)) (node (node (lf 6375858207) (lf 1053947873035026486) (lf 6375858207) (lf 6375858207)) (node (lf 13490495683) (lf 7453250307880231714852) (lf 13490495683) (lf 13490495683)) (lf 1085498367919390896) (lf 963880280748900424)) (node (node (lf 12416508069) (lf 7896107289032050409536) (lf 12416508069) (lf 12416508069)) (lf 14966989007) (lf 3449251) (lf 864793387331960856))) (node (node (node (lf 9887652990688889487364) (lf 8412580083304722071596) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 16174686381) (lf 8634112174264247173210) (lf 16174686381) (lf 16174686381)) (lf 6510223393) (lf 3457383)) (node (node (lf 47830433718291) (lf 8043681235024925491252) (lf 47830433718291) (lf 47830433718291)) (node (lf 1564735) (lf 6272586621870053474326) (lf 1564735) (lf 1564735)) (lf 1062978719843958954) (lf 900818886352863243)) (node (node (lf 53330676293649) (lf 1035947767908483126) (lf 53330676293649) (lf 53330676293649)) (node (lf 15503843529) (lf 909820590197129258) (lf 15503843529) (lf 15503843529)) (lf 135255098540210) (lf 125351037239303)) (node (node (lf 58827831894059) (lf 8486484164185122619456) (lf 58827831894059) (lf 58827831894059)) (lf 1080978823360086160) (lf 3227925) (lf 1080969471201902616)))) (node (node (node (node (lf 1335435) (lf 1117012562409111576) (lf 1335435) (lf 1335435)) (node (lf 26941055082509) (lf 8486466154184659615816) (lf 26941055082509) (lf 26941055082509)) (lf 1761367) (lf 3473717)) (node (node (lf 1695919) (lf 1026915279752134700) (lf 1695919) (lf 1695919)) (node (lf 169328347856916) (lf 9150666049822886068324) (lf 169328347856916) (lf 169328347856916)) (lf 1603338648727339044) (lf 3424627)) (node (node (lf 10404368998033136959498) (lf 1026919677798645812) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 106115691421857) (lf 6272631660065350516762) (lf 106115691421857) (lf 106115691421857)) (lf 16175194347) (lf 105557411676171)) (node (node (lf 29140078338053) (lf 8412580091001303466042) (lf 29140078338053) (lf 29140078338053)) (lf 12175256455500754599946) (lf 2105533) (lf 810742494416699416))) (node (node (node (lf 13221568645) (lf 7896017206044386557996) (lf 13221568645) (lf 13221568645)) (node (lf 4228243495) (lf 8634103157169387765832) (lf 4228243495) (lf 4228243495)) (lf 1794139) (lf 3473729)) (node (node (lf 14026940553) (lf 963869282075590708) (lf 14026940553) (lf 14026940553)) (node (lf 16711622837) (lf 936823496263729160) (lf 16711622837) (lf 16711622837)) (lf 16577781927) (lf 102263909990424)) (node (node (lf 12684894349) (lf 900822184887795766) (lf 12684894349) (lf 12684894349)) (node (lf 14161584323) (lf 747685506053357600) (lf 14161584323) (lf 14161584323)) (lf 62129856913457) (lf 1026922976333217803)) (node (node (lf 99517413499013) (lf 1035930175722487866) (lf 99517413499013) (lf 99517413499013)) (lf 15906513037) (lf 140753462083774) (lf 98962489376792))) (node (node (node (lf 1138699) (lf 1116987273641377836) (lf 1138699) (lf 1138699)) (node (lf 62126769446957) (lf 8486529212276024311894) (lf 62126769446957) (lf 62126769446957)) (lf 52232909938719) (lf 3318163)) (node (node (lf 7748434236364146507923) (lf 8855274923874838855732) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 855787295844155546) (lf 7010528436916257636364) (lf 855787295844155546) (lf 855787295844155546)) (lf 1630363545429098538) (lf 94567328907308)) (node (node (lf 14966595743) (lf 109957605818422) (lf 14966595743) (lf 14966595743)) (node (lf 15369543875) (lf 7010555471708161441828) (lf 15369543875) (lf 15369543875)) (lf 974947) (lf 1117002668079775816)) (node (node (lf 11879620745) (lf 8486403099391829803072) (lf 11879620745) (lf 11879620745)) (lf 16040714443) (lf 3383707) (lf 102261024309272))) (node (node (node (lf 11611021453) (lf 7896107278036934131756) (lf 11611021453) (lf 11611021453)) (node (lf 16174817457) (lf 9150639022727563657306) (lf 16174817457) (lf 16174817457)) (lf 7181475939) (lf 3391851)) (node (node (lf 47832446984211) (lf 8633977045384704884788) (lf 47832446984211) (lf 47832446984211)) (node (lf 35738356211743) (lf 828752501456273430) (lf 35738356211743) (lf 35738356211743)) (lf 15906726061) (lf 981883680853491723)) (node (node (lf 105563922088080) (lf 125351037239350) (lf 105563922088080) (lf 105563922088080)) (lf 117661570236610) (lf 8121147447) (lf 128652189450336)) (node (node (lf 102816082665643) (lf 1026926274868412480) (lf 102816082665643) (lf 102816082665643)) (lf 5839151123) (lf 3244315) (lf 1026930672914726936)))) (node (node (node (node (lf 1597603) (lf 131948912312344) (lf 1597603) (lf 1597603)) (node (lf 1351106279510409228) (lf 981894676372734024) (lf 1351106279510409228) (lf 1351106279510409228)) (lf 1540295950055694358) (lf 3408183)) (node (node (lf 3288473613) (lf 1116987273641721900) (lf 3288473613) (lf 3288473613)) (node (lf 101716973740181) (lf 6272523563778688778248) (lf 101716973740181) (lf 101716973740181)) (lf 129757741859012) (lf 3375481)) (node (node (lf 12550627475) (lf 1116991671688233012) (lf 12550627475) (lf 12550627475)) (node (lf 141300197744801) (lf 6272640667264605274138) (lf 141300197744801) (lf 141300197744801)) (lf 16175194319) (lf 119856096297014)) (node (node (lf 11611185315) (lf 900822186498523194) (lf 11611185315) (lf 11611185315)) (lf 15772246211) (lf 17249001695) (lf 963864884028997656))) (node (node (node (lf 11074183301) (lf 8486313016404165951532) (lf 11074183301) (lf 11074183301)) (node (lf 11879702695) (lf 9150620998433449492552) (lf 11879702695) (lf 11879702695)) (lf 122610245066955) (lf 3227973)) (node (node (lf 7674638256168252833928) (lf 1035926877187260468) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 34638576050203) (lf 675616916899020812) (lf 34638576050203) (lf 34638576050203)) (lf 57731273498697) (lf 9328918552)) (node (node (lf 103364831690892) (lf 1053944574500094006) (lf 103364831690892) (lf 103364831690892)) (node (lf 1859779) (lf 8781442900588476366880) (lf 1859779) (lf 1859779)) (lf 1657386792662138928) (lf 900825487919087680)) (node (node (lf 1368103) (lf 8486529196882861523002) (lf 1368103) (lf 1368103)) (lf 129756332376204) (lf 2105537) (lf 1080962874132037656))) (node (node (node (lf 614411) (lf 8412553061706957799468) (lf 614411) (lf 614411)) (node (lf 11216124835161333678096) (lf 1035947767908532314) (lf 11216124835161333678096) (lf 11216124835161333678096)) (lf 14967070927) (lf 3539297)) (node (node (lf 12147925139) (lf 8043645206227906461748) (lf 12147925139) (lf 12147925139)) (node (lf 12685107373) (lf 7010555458514021908492) (lf 12685107373) (lf 12685107373)) (lf 131407546245291) (lf 1080958476085461003)) (node (node (lf 12819095703) (lf 981902372551442486) (lf 12819095703) (lf 12819095703)) (node (lf 15369576645) (lf 6494019617145101828134) (lf 15369576645) (lf 15369576645)) (lf 679987) (lf 1026940568519524363)) (node (node (lf 101166882275492) (lf 8043744292016778559552) (lf 101166882275492) (lf 101166882275492)) (lf 1712209) (lf 3178765) (lf 1080966172666970136))) (node (node (node (lf 1417357) (lf 8855337969871575646252) (lf 1417357) (lf 1417357)) (node (lf 1466419) (lf 1080989262411497568) (lf 1466419) (lf 1466419)) (lf 15772459235) (lf 3285391)) (node (node (lf 14362591383) (lf 963869282746941492) (lf 14362591383) (lf 14362591383)) (node (lf 12953575611) (lf 7453250300183650320406) (lf 12953575611) (lf 12953575611)) (lf 1941733) (lf 98965375418420)) (node (node (lf 12013838499) (lf 1035953265466703926) (lf 12013838499) (lf 12013838499)) (lf 126458200178882) (lf 2040055) (lf 136348770959456)) (node (node (lf 102816082649251) (lf 8486529200181396406336) (lf 102816082649251) (lf 102816082649251)) (lf 1794259) (lf 3211559) (lf 1117002666804314136))))) (node (node (node (node (node (lf 286731) (lf 1053959967663112216) (lf 286731) (lf 286731)) (node (lf 8633913991695816810634) (lf 9150620994035402981440) (lf 8633913991695816810634) (lf 8633913991695816810634)) (lf 14430134419) (lf 3457325)) (node (node (lf 1433745) (lf 8634040091381441675308) (lf 1433745) (lf 1433745)) (node (lf 12148170915) (lf 1117021358502264928) (lf 12148170915) (lf 12148170915)) (lf 15504007331) (lf 3441009)) (node (node (lf 1261025489527685140) (lf 9150548929844295155764) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 864796144299262110) (lf 101165136936982) (lf 864796144299262110) (lf 864796144299262110)) (lf 62129856929871) (lf 1053941278180196404)) (node (node (lf 12013887651) (lf 1080990361923141686) (lf 12013887651) (lf 12013887651)) (lf 1646789) (lf 2039929) (lf 1117018061242564708))) (node (node (node (lf 2483134469) (lf 1117018059967332376) (lf 2483134469) (lf 2483134469)) (node (lf 8707655931444491223180) (lf 9150566955237920948296) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 14967038163) (lf 3440955)) (node (node (lf 5436219409) (lf 8855473077860397006892) (lf 5436219409) (lf 5436219409)) (node (lf 846776247694688404) (lf 828752500516749320) (lf 846776247694688404) (lf 846776247694688404)) (lf 1892455) (lf 3506553)) (node (node (lf 10805797013) (lf 8634112153373526245428) (lf 10805797013) (lf 10805797013)) (node (lf 9445602264933595480224) (lf 8191120065332397817882) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 16040943823) (lf 128649974431755)) (node (node (lf 125906229436579) (lf 963872581281824826) (lf 125906229436579) (lf 125906229436579)) (lf 15906513099) (lf 16577847519) (lf 1116987273641295896))) (node (node (node (lf 188423) (lf 864785690750533676) (lf 188423) (lf 188423)) (node (lf 16040452267) (lf 8412697199984778100822) (lf 16040452267) (lf 16040452267)) (lf 122060489179290) (lf 3178833)) (node (node (lf 10134659219) (lf 7379535397975390371892) (lf 10134659219) (lf 10134659219)) (node (lf 11584834533905444192282) (lf 7453178237092054122508) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 62129454227529) (lf 837764092583575563)) (node (node (lf 4228128799) (lf 105559559241782) (lf 4228128799) (lf 4228128799)) (node (lf 55530236715013) (lf 6272640672762163413028) (lf 55530236715013) (lf 55530236715013)) (lf 141303419117745) (lf 1053947875249963072)) (node (node (lf 15503581351) (lf 9150620990736868098106) (lf 15503581351) (lf 15503581351)) (lf 7449731147) (lf 3227907) (lf 125351036895256))) (node (node (node (lf 1155085) (lf 7379562415175108132908) (lf 1155085) (lf 1155085)) (node (lf 132504104607919) (lf 8634103167064992415834) (lf 132504104607919) (lf 132504104607919)) (lf 6510338129) (lf 3506533)) (node (node (lf 1482901) (lf 8855301945472603127860) (lf 1482901) (lf 1482901)) (node (lf 12685058221) (lf 720657311219318804) (lf 12685058221) (lf 12685058221)) (lf 1071986469458690250) (lf 837768496066019380)) (node (node (lf 35736342749209) (lf 1080981565829988406) (lf 35736342749209) (lf 35736342749209)) (node (lf 15369543813) (lf 8781442906086034505770) (lf 15369543813) (lf 15369543813)) (lf 1859795) (lf 1117012562409111559)) (node (node (lf 1400875) (lf 8855401031261475225664) (lf 1400875) (lf 1400875)) (lf 16174948553) (lf 3211535) (lf 1026926274868150296)))) (node (node (node (node (lf 1335429) (lf 1035947767908483096) (lf 1335429) (lf 1335429)) (node (lf 26941055131685) (lf 8043744296414825070664) (lf 26941055131685) (lf 26941055131685)) (lf 14161584277) (lf 3375413)) (node (node (lf 1695883) (lf 8634058105779951190060) (lf 1695883) (lf 1695883)) (node (lf 837768498751226002) (lf 9150621013826612281444) (lf 837768498751226002) (lf 837768498751226002)) (lf 1876069) (lf 3539313)) (node (node (lf 1269787) (lf 8634058110177997701172) (lf 1269787) (lf 1269787)) (node (lf 175926223028256) (lf 936831192845123606) (lf 175926223028256) (lf 175926223028256)) (lf 13503521126143398363182) (lf 1116991672963498036)) (node (node (lf 29140078338083) (lf 1117024657037197366) (lf 29140078338083) (lf 29140078338083)) (lf 114912455598217) (lf 25233924200) (lf 1117019160754192486))) (node (node (node (lf 4630814725) (lf 6862999537914772619308) (lf 4630814725) (lf 4630814725)) (node (lf 3288719403) (lf 1080973869248675912) (lf 3288719403) (lf 3288719403)) (lf 16711868617) (lf 3375425)) (node (node (lf 14026940557) (lf 837768490630168628) (lf 14026940557) (lf 14026940557)) (node (lf 11437512784544503578646) (lf 101164197412872) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 15504007335) (lf 3416479)) (node (node (lf 12684845205) (lf 9150639001836842729524) (lf 12684845205) (lf 12684845205)) (node (lf 5570601027) (lf 7453340374375221149722) (lf 5570601027) (lf 5570601027)) (lf 8855513644349823500462) (lf 981886979388424203)) (node (node (lf 12148056197) (lf 8855419042361449857082) (lf 12148056197) (lf 12148056197)) (lf 15906463885) (lf 140753999085790) (lf 900818886352863256))) (node (node (node (lf 13490004101) (lf 94564442882092) (lf 13490004101) (lf 13490004101)) (node (lf 8781505959783715651750) (lf 1053959967663194198) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 53332690034775) (lf 3490135)) (node (node (lf 10403111059) (lf 8412553066105004310580) (lf 10403111059) (lf 10403111059)) (node (lf 102816351084699) (lf 738667311682322444) (lf 102816351084699) (lf 102816351084699)) (lf 1925227) (lf 981879282806915083)) (node (node (lf 10805829787) (lf 1080969471201902646) (lf 10805829787) (lf 10805829787)) (node (lf 125907571876035) (lf 7674611236765148987428) (lf 125907571876035) (lf 125907571876035)) (lf 9445818464107209818288) (lf 981894679258415176)) (node (node (lf 12416589991) (lf 8043681241621995257920) (lf 12416589991) (lf 12416589991)) (lf 16040730831) (lf 3482023) (lf 900822184887795736))) (node (node (node (lf 9731940485) (lf 8633941012189639344172) (lf 9731940485) (lf 9731940485)) (node (lf 106114751766673) (lf 8855473103149164445786) (lf 106114751766673) (lf 106114751766673)) (lf 1585320401457250336) (lf 3178857)) (node (node (lf 30238650343447) (lf 900818887963639860) (lf 30238650343447) (lf 30238650343447)) (node (lf 35738356244535) (lf 828750302432985110) (lf 35738356244535) (lf 35738356244535)) (lf 16175177963) (lf 900818890849321012)) (node (node (lf 10625756950164884619280) (lf 1053962166686400566) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 15503909065) (lf 111063023288394) (lf 15503909065) (lf 15503909065)) (lf 2023543) (lf 125351037239307)) (node (node (lf 90067113590792198824411146) (lf 8634058116775067467840) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 1728595) (lf 3277077) (lf 1116998268757737496)))) (node (node (node (node (lf 1597579) (lf 125351037239320) (lf 1597579) (lf 1597579)) (node (lf 1351106279510458404) (lf 8634040106774604464200) (lf 1351106279510458404) (lf 1351106279510458404)) (lf 1540295950055694418) (lf 3506485)) (node (node (lf 927837191354318986) (lf 1035922479141093420) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 1387137825643986964) (lf 9150639029324633423974) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 13134550210374361710628) (lf 3506547)) (node (node (lf 10671579283) (lf 1035926877187604532) (lf 10671579283) (lf 10671579283)) (node (lf 106115691389105) (lf 6493992588950267789338) (lf 106115691389105) (lf 106115691389105)) (lf 132507192090831) (lf 117653515976715)) (node (node (lf 55528894341157) (lf 8633941019886220738618) (lf 55528894341157) (lf 55528894341157)) (lf 14698537163) (lf 1941693) (lf 837764092583575576))) (node (node (node (lf 10000375941) (lf 8043591158634331406380) (lf 10000375941) (lf 10000375941)) (node (lf 7449468967) (lf 8855464086054305038408) (lf 7449468967) (lf 7449468967)) (lf 6107586635) (lf 3506497)) (node (node (lf 11879587985) (lf 981883680853508148) (lf 11879587985) (lf 11879587985)) (node (lf 16711688377) (lf 1071931485487693832) (lf 16711688377) (lf 16711688377)) (lf 1108016365720846502) (lf 109960491499544)) (node (node (lf 12684796045) (lf 981886979388424246) (lf 12684796045) (lf 12684796045)) (node (lf 15235326147) (lf 7453250305681208459296) (lf 15235326147) (lf 15235326147)) (lf 62129856716849) (lf 1035930175722176523)) (node (node (lf 125906229502117) (lf 1053944574500405306) (lf 125906229502117) (lf 125906229502117)) (lf 15906414733) (lf 135255903944894) (lf 1026919677798285336))) (node (node (node (lf 106507) (lf 7379535393577343860780) (lf 106507) (lf 106507)) (node (lf 62126769446929) (lf 9150611998930776129622) (lf 62126769446929) (lf 62126769446929)) (lf 122610245099727) (lf 3440993)) (node (node (lf 1220629) (lf 9150422829054728552500) (lf 1220629) (lf 1220629)) (node (lf 846779546229620890) (lf 7453250294686092181516) (lf 846779546229620890) (lf 846779546229620890)) (lf 1630363545428901930) (lf 1026915279751708683)) (node (node (lf 10671579287) (lf 1026930672914726966) (lf 10671579287) (lf 10671579287)) (node (lf 1646789) (lf 792723701350400036) (lf 1646789) (lf 1646789)) (lf 974931) (lf 1026938369496236043)) (node (node (lf 12416491657) (lf 8633977051981774651456) (lf 12416491657) (lf 12416491657)) (lf 1827023) (lf 3178761) (lf 1026922976333217816))) (node (node (node (lf 11610988677) (lf 8043681230626878980140) (lf 11610988677) (lf 11610988677)) (node (lf 16174686353) (lf 9150666044325327929434) (lf 16174686353) (lf 16174686353)) (lf 7181492323) (lf 3441003)) (node (node (lf 10604437650) (lf 8855337974269622157364) (lf 10604437650) (lf 10604437650)) (node (lf 34638576148527) (lf 738672809240461334) (lf 34638576148527) (lf 34638576148527)) (lf 16175177957) (lf 981883684142137396)) (node (node (lf 2617548835) (lf 128649974775862) (lf 2617548835) (lf 2617548835)) (lf 126457663258818) (lf 7986798679) (lf 131948912312331)) (node (node (lf 102815948431523) (lf 1053947873035288640) (lf 102815948431523) (lf 102815948431523)) (lf 6107586627) (lf 3244321) (lf 1035937872303685656)))) (node (node (node (node (lf 873787397950750852) (lf 136347495694360) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 97318390292645) (lf 8412697192288196706376) (lf 97318390292645) (lf 97318390292645)) (lf 1827031) (lf 3424567)) (node (node (lf 2214731785) (lf 8486529189186280128556) (lf 2214731785) (lf 2214731785)) (node (lf 103916265447589) (lf 666607518621007880) (lf 103916265447589) (lf 103916265447589)) (lf 129757741858980) (lf 3408249)) (node (node (lf 14698111123) (lf 8486529193584326639668) (lf 14698111123) (lf 14698111123)) (node (lf 106115288670369) (lf 6494019610548032061466) (lf 106115288670369) (lf 106115288670369)) (lf 16175194287) (lf 9328918582)) (node (node (lf 12148056227) (lf 8412616119798322495546) (lf 12148056227) (lf 12148056227)) (lf 15772377291) (lf 17249001663) (lf 981879282806915096))) (node (node (node (lf 13221666949) (lf 8633886968994110799916) (lf 13221666949) (lf 13221666949)) (node (lf 12819243183) (lf 8855491107652069310536) (lf 12819243183) (lf 12819243183)) (lf 122610245066907) (lf 3342661)) (node (node (lf 1543675923) (lf 1053941275965177908) (lf 1543675923) (lf 1543675923)) (node (lf 1414164371814629418) (lf 6051225687487578062860) (lf 1414164371814629418) (lf 1414164371814629418)) (lf 66528037642343) (lf 131950724382744)) (node (node (lf 103364428988556) (lf 1080966172666970166) (lf 103364428988556) (lf 103364428988556)) (node (lf 14161633475) (lf 101165808025632) (lf 14161633475) (lf 14161633475)) (lf 1657386792661942320) (lf 105559559241739)) (node (node (lf 10846928735012479320070) (lf 8634103149472806371386) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 129755929673868) (lf 17249018097) (lf 1116991671687872536))) (node (node (node (lf 1155211) (lf 8486340038001930223660) (lf 1155211) (lf 1155211)) (node (lf 11879702701) (lf 1053962166686449754) (lf 11879702701) (lf 11879702701)) (lf 14967070879) (lf 3375461)) (node (node (lf 1220755) (lf 864790090944610356) (lf 1220755) (lf 1220755)) (node (lf 1548475) (lf 792710507210866700) (lf 1548475) (lf 1548475)) (lf 131407411962059) (lf 1116987273641295883)) (node (node (lf 14966579351) (lf 117654187327542) (lf 14966579351) (lf 14966579351)) (node (lf 13490495621) (lf 101166210678822) (lf 13490495621) (lf 13490495621)) (lf 1666396739890462770) (lf 1026940571136852058)) (node (node (lf 96768164659336) (lf 963875879816708160) (lf 96768164659336) (lf 96768164659336)) (lf 62128917192777) (lf 3195149) (lf 1116994970222805016))) (node (node (node (lf 139275) (lf 9150485875051465343020) (lf 139275) (lf 139275)) (node (lf 3691421747) (lf 1117018059967332448) (lf 3691421747) (lf 3691421747)) (lf 15369789635) (lf 3309935)) (node (node (lf 18143619768341) (lf 8412679166894570913844) (lf 18143619768341) (lf 18143619768341)) (node (lf 12953575599) (lf 828759098526138390) (lf 12953575599) (lf 12953575599)) (lf 15906676909) (lf 1026919677798285323)) (node (node (lf 15235063971) (lf 1053967664244621366) (lf 15235063971) (lf 15235063971)) (lf 1646665) (lf 16712130791) (lf 1035953265466703883)) (node (node (lf 129205167055019) (lf 8634103152771341254720) (lf 129205167055019) (lf 129205167055019)) (lf 1728707) (lf 3195179) (lf 981902372551442456))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 1117010363385823256) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8633913990596238000266) (lf 8855491103254022799424) (lf 8633913990596238000266) (lf 8633913990596238000266)) (lf 14698569923) (lf 3522861)) (node (node (lf 1695889) (lf 981879283209945132) (lf 1695889) (lf 1695889)) (node (lf 12148170899) (lf 1117024657037197408) (lf 12148170899) (lf 12148170899)) (lf 15772442819) (lf 3457393)) (node (node (lf 1261021641035644936) (lf 981883681256456244) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 1581121) (lf 1071957876451164182) (lf 1581121) (lf 1581121)) (lf 62129856929839) (lf 1080962874132037643)) (node (node (lf 15235113123) (lf 1117019159478976566) (lf 15235113123) (lf 15235113123)) (lf 1712329) (lf 206716307161192) (lf 1053968763756265483))) (node (node (node (lf 4630618117) (lf 1117021358502264856) (lf 4630618117) (lf 4630618117)) (node (lf 8707709976289488486540) (lf 1026930672914923592) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 16577716439) (lf 3473723)) (node (node (lf 9731940489) (lf 9150620983040286703660) (lf 9731940489) (lf 9731940489)) (node (lf 846777897163456660) (lf 6494001586253917896712) (lf 846777897163456660) (lf 846777897163456660)) (lf 13208400242012188368994) (lf 3539321)) (node (node (lf 10805797005) (lf 8855473082258443518004) (lf 10805797005) (lf 10805797005)) (node (lf 9445602263833815416992) (lf 7453277323980437848090) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 16040943791) (lf 128652189450294)) (node (node (lf 12148121765) (lf 8412679170193105797178) (lf 12148121765) (lf 12148121765)) (lf 14027415693) (lf 16577847487) (lf 98959670804504))) (node (node (node (lf 319495) (lf 900814488306368556) (lf 319495) (lf 319495)) (node (lf 12819226791) (lf 8855419057754612645974) (lf 12819226791) (lf 12819226791)) (lf 120410617757850) (lf 3342673)) (node (node (lf 10403094675) (lf 7896044232040197341236) (lf 10403094675) (lf 10403094675)) (node (lf 105015911276715) (lf 720652913172807692) (lf 105015911276715) (lf 105015911276715)) (lf 66527500738633) (lf 864785690750451723)) (node (node (lf 2080595991) (lf 1026926274868150326) (lf 2080595991) (lf 2080595991)) (node (lf 1459205866317692932) (lf 6494019616045590200356) (lf 1459205866317692932) (lf 1459205866317692932)) (lf 1153054011731837136) (lf 1116998268757737479)) (node (node (lf 126455515504802) (lf 9150639005135377612858) (lf 126455515504802) (lf 126455515504802)) (lf 14027448523) (lf 3260675) (lf 128649974431768))) (node (node (node (lf 9887652990688889487364) (lf 8043645201829859950636) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 12953460909) (lf 8855464095949909688410) (lf 12953460909) (lf 12953460909)) (lf 6510338081) (lf 3539301)) (node (node (lf 12147925125) (lf 9150449850652492824628) (lf 12147925125) (lf 12147925125)) (node (lf 1548469) (lf 828752501322055700) (lf 1548469) (lf 1548469)) (lf 1071986469458690218) (lf 864790088797028359)) (node (node (lf 35736342700049) (lf 119853210615862) (lf 35736342700049) (lf 35736342700049)) (node (lf 15369543813) (lf 101166479114282) (lf 15369543813) (lf 15369543813)) (lf 1859763) (lf 1117012562409111563)) (node (node (lf 58826892337187) (lf 981890278326222912) (lf 58826892337187) (lf 58826892337187)) (lf 14027399313) (lf 3293455) (lf 1035933474257109016)))) (node (node (node (node (lf 1597573) (lf 1053962166686400536) (lf 1597573) (lf 1597573)) (node (lf 26941055131661) (lf 963880277863219272) (lf 26941055131661) (lf 26941055131661)) (lf 1613973) (lf 3391797)) (node (node (lf 1433759) (lf 8855419034664868462636) (lf 1433759) (lf 1433759)) (node (lf 1482805) (lf 8855491123045232099428) (lf 1482805) (lf 1482805)) (lf 57731139264549) (lf 3359091)) (node (node (lf 50031738740763) (lf 8855419039062914973748) (lf 50031738740763) (lf 50031738740763)) (node (lf 1441187619047604256) (lf 6272613645666841002010) (lf 1441187619047604256) (lf 1441187619047604256)) (lf 13503516619794991923246) (lf 102258474139659)) (node (node (lf 55528357404707) (lf 7379562422871689527354) (lf 55528357404707) (lf 55528357404707)) (lf 14027399305) (lf 140754200477880) (lf 1117021358502264843))) (node (node (node (lf 9463472261) (lf 7084360466799689891884) (lf 9463472261) (lf 9463472261)) (node (lf 3288719399) (lf 1117002666804510792) (lf 3288719399) (lf 3288719399)) (lf 2040009) (lf 3408193)) (node (node (lf 10805715081) (lf 864790088797044788) (lf 10805715081) (lf 10805715081)) (node (lf 11437512780695877238806) (lf 882780300735184904) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 16577847527) (lf 3383707)) (node (node (lf 12684845197) (lf 9150666023434607001652) (lf 12684845197) (lf 12684845197)) (node (lf 1614019) (lf 828752502127362080) (lf 1614019) (lf 1614019)) (lf 1974385) (lf 981886982677020730)) (node (node (lf 15369412773) (lf 9150566947541339553850) (lf 15369412773) (lf 15369412773)) (lf 15906513093) (lf 140753999085758) (lf 963869282075574296))) (node (node (node (lf 13490069641) (lf 1026915279751790636) (lf 13490069641) (lf 13490069641)) (node (lf 1450033) (lf 1080981565830070358) (lf 1450033) (lf 1450033)) (lf 53332690001999) (lf 3440987)) (node (node (lf 12013756563) (lf 8486340042399976734772) (lf 12013756563) (lf 12013756563)) (node (lf 855787295844221098) (lf 6272640659568023879692) (lf 855787295844221098) (lf 855787295844221098)) (lf 61030076604459) (lf 981879286095626284)) (node (node (lf 10805829783) (lf 963880277192015926) (lf 10805829783) (lf 10805829783)) (node (lf 1614019) (lf 765702103586127908) (lf 1614019) (lf 1614019)) (lf 1153054011731607728) (lf 1026930675532202056)) (node (node (lf 12416508041) (lf 900825485033406528) (lf 12416508041) (lf 12416508041)) (lf 1695947) (lf 3514795) (lf 963872580610506776))) (node (node (node (lf 11611021453) (lf 8855301941074556616748) (lf 11611021453) (lf 11611021453)) (node (lf 132503030833297) (lf 9150621008329054142554) (lf 132503030833297) (lf 132503030833297)) (lf 1859683) (lf 3342697)) (node (node (lf 47830836387863) (lf 8412616116499787612212) (lf 47830836387863) (lf 47830836387863)) (node (lf 35738356244527) (lf 720658410730946582) (lf 35738356244527) (lf 35738356244527)) (lf 15906726117) (lf 963869282075574283)) (node (node (lf 12953329823) (lf 1080983764853276726) (lf 12953329823) (lf 12953329823)) (node (lf 15503909059) (lf 114361558171728) (lf 15503909059) (lf 15503909059)) (lf 8121147495) (lf 125353654517856)) (node (node (lf 90068884478223274941366282) (lf 8855419045659984740416) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 6107619411) (lf 3490073) (lf 981894675969933336)))) (node (node (node (node (lf 1335443) (lf 126450683084824) (lf 1335443) (lf 1335443)) (node (lf 1351106279510458380) (lf 8855401035659521736776) (lf 1351106279510458380) (lf 1351106279510458380)) (lf 12618104422856248672278) (lf 3522869)) (node (node (lf 1140957193) (lf 1053936877919010860) (lf 1140957193) (lf 1140957193)) (node (lf 169328347742228) (lf 9150666050922397696102) (lf 169328347742228) (lf 169328347742228)) (lf 1603336999258325028) (lf 3539315)) (node (node (lf 12550660251) (lf 1053941275965521972) (lf 12550660251) (lf 12550660251)) (node (lf 106115691389089) (lf 828752501724708890) (lf 106115691389089) (lf 106115691389089)) (lf 132507192090799) (lf 119852807667719)) (node (node (lf 55528357404677) (lf 7896107285733515526202) (lf 55528357404677) (lf 55528357404677)) (lf 15772278987) (lf 17181802684) (lf 864785690750451736))) (node (node (node (lf 11074117765) (lf 810742497369554988) (lf 11074117765) (lf 11074117765)) (node (lf 7449600047) (lf 9150611991234194735176) (lf 7449600047) (lf 7449600047)) (lf 6107521051) (lf 3522881)) (node (node (lf 14027071633) (lf 98962489393204) (lf 14027071633) (lf 14027071633)) (node (lf 136352328261812) (lf 6272568601973985820684) (lf 136352328261812) (lf 136352328261812)) (lf 62129454243941) (lf 6442647559)) (node (node (lf 87971266199692) (lf 102261024309302) (lf 87971266199692) (lf 87971266199692)) (node (lf 1663171) (lf 7674638256163890004000) (lf 1663171) (lf 1663171)) (lf 62129454063665) (lf 1080966172666970123)) (node (node (lf 125906229436549) (lf 1080966172667281466) (lf 125906229436549) (lf 125906229436549)) (lf 129756332376260) (lf 2105593) (lf 1035926877187244056))) (node (node (node (lf 221195) (lf 8043618180232095678508) (lf 221195) (lf 221195)) (node (lf 11215908654132681342992) (lf 9150639020528540401750) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 14967070935) (lf 3490145)) (node (node (lf 29138736029715) (lf 7379562419573154644020) (lf 29138736029715) (lf 29138736029715)) (node (lf 12953559227) (lf 765688909446594572) (lf 12953559227) (lf 12953559227)) (lf 1630361895557480490) (lf 1035922479140667403)) (node (node (lf 12819095707) (lf 1080973869248479286) (lf 12819095707) (lf 12819095707)) (node (lf 15369576645) (lf 936849888569327652) (lf 15369576645) (lf 15369576645)) (lf 974899) (lf 1035945568885194763)) (node (node (lf 12416589961) (lf 8855337980866691924032) (lf 12416589961) (lf 12416589961)) (lf 1958095) (lf 3211529) (lf 1035930175722176536))) (node (node (node (lf 1155205) (lf 900814489917128748) (lf 1155205) (lf 1155205)) (node (lf 132504104607889) (lf 1035953265466703968) (lf 132504104607889) (lf 132504104607889)) (lf 7181459523) (lf 3457387)) (node (node (lf 117658348609682) (lf 9150485879449511854132) (lf 117658348609682) (lf 117658348609682)) (node (lf 106115691405487) (lf 747680008495218710) (lf 106115691405487) (lf 106115691405487)) (lf 1974509) (lf 98962489376775)) (node (node (lf 2886000675) (lf 131948912312374) (lf 2886000675) (lf 2886000675)) (lf 126458200129730) (lf 7986798647) (lf 131950724382816)) (node (node (lf 129204227498147) (lf 1080969471202164800) (lf 129204227498147) (lf 129204227498147)) (lf 6107586579) (lf 3195173) (lf 1053952271081603096)))) (node (node (node (node (lf 872488965) (lf 1035953265466703896) (lf 872488965) (lf 872488965)) (node (lf 97318390292621) (lf 8486484168583169130568) (lf 97318390292621) (lf 97318390292621)) (lf 14967038103) (lf 3522871)) (node (node (lf 3288473609) (lf 8634103141776224976940) (lf 3288473609) (lf 3288473609)) (node (lf 101716973625493) (lf 828744803935240200) (lf 101716973625493) (lf 101716973625493)) (lf 125909249589412) (lf 3424633)) (node (node (lf 14698373275) (lf 8634103146174271488052) (lf 14698373275) (lf 14698373275)) (node (lf 141300197695649) (lf 7010528444612839030810) (lf 141300197695649) (lf 141300197695649)) (lf 16040943847) (lf 125351036895243)) (node (node (lf 15369281699) (lf 8633977048683239768122) (lf 15369281699) (lf 15369281699)) (lf 129207314768067) (lf 17248936159) (lf 94564442800152))) (node (node (node (lf 13221798021) (lf 8855247897879028072492) (lf 13221798021) (lf 13221798021)) (node (lf 16040468655) (lf 9150639012831959007304) (lf 16040468655) (lf 16040468655)) (lf 122610245001371) (lf 3424585)) (node (node (lf 1812111379) (lf 1080962874132054068) (lf 1812111379) (lf 1812111379)) (node (lf 1414164371814629402) (lf 6272586616372495335436) (lf 1414164371814629402) (lf 1414164371814629402)) (lf 62129454243913) (lf 136348770959384)) (node (node (lf 103364831641740) (lf 1116994970222805046) (lf 103364831641740) (lf 103364831641740)) (node (lf 15235375299) (lf 936836690403262496) (lf 15235375299) (lf 15235375299)) (lf 1657386792259289136) (lf 1026926274868150283)) (node (node (lf 10847144907794593103878) (lf 8855464078357723643962) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 129756332327052) (lf 17249018049) (lf 102258474139672))) (node (node (node (lf 1269899) (lf 8633913990591875072044) (lf 1269899) (lf 1269899)) (node (lf 132503030849709) (lf 1080983764853325914) (lf 132503030849709) (lf 132503030849709)) (lf 14967038159) (lf 3391845)) (node (node (lf 12147925139) (lf 8412580087702768582708) (lf 12147925139) (lf 12147925139)) (node (lf 12953559221) (lf 101164465848332) (lf 12953559221) (lf 12953559221)) (lf 131407411962027) (lf 1116987274916986924)) (node (node (lf 14966841503) (lf 1026938369496236086) (lf 14966841503) (lf 14966841503)) (node (lf 125907571875973) (lf 7010555475006696325162) (lf 125907571875973) (lf 125907571875973)) (lf 2023651) (lf 1035947767908483083)) (node (node (lf 101166211170440) (lf 8412679173491640680512) (lf 101166211170440) (lf 101166211170440)) (lf 12396644407632502259728) (lf 3293453) (lf 900825483422728216))) (node (node (node (lf 81605370723245044590002182) (lf 8043744281021662281772) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 3959857203) (lf 1053968763756265568) (lf 3959857203) (lf 3959857203)) (lf 15369789603) (lf 3342703)) (node (node (lf 13745439023113) (lf 8486466143189543338036) (lf 13745439023113) (lf 13745439023113)) (node (lf 12953575583) (lf 792716004769005590) (lf 12953575583) (lf 12953575583)) (lf 1941677) (lf 1035926877187244043)) (node (node (lf 11476983971) (lf 1080989262411497526) (lf 11476983971) (lf 11476983971)) (lf 44535120437257) (lf 2023655) (lf 1053967664244621323)) (node (node (lf 129205167022243) (lf 8855464081656258527296) (lf 129205167022243) (lf 129205167022243)) (lf 1728659) (lf 3309867) (lf 117654187327512))))) (node (node (node (node (node (lf 1138821) (lf 119853210615832) (lf 1138821) (lf 1138821)) (node (lf 8633913991695749628042) (lf 9150639008433912496192) (lf 8633913991695749628042) (lf 8633913991695749628042)) (lf 14698569875) (lf 3178801)) (node (node (lf 1302667) (lf 8412697176895033917484) (lf 1302667) (lf 1302667)) (node (lf 12550824099) (lf 8634112179761805312100) (lf 12550824099) (lf 12550824099)) (lf 15772442787) (lf 3482023)) (node (node (lf 1261025489527685128) (lf 8412697181293080428596) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 35738356162593) (lf 855766399552307222) (lf 35738356162593) (lf 35738356162593)) (lf 62129856897103) (lf 1080962875944468532)) (node (node (lf 8338730055520019054755) (lf 1080992560946430006) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 1646729) (lf 206716307161192) (lf 1080990361923141643))) (node (node (node (lf 2483200005) (lf 1117024657037197336) (lf 2483200005) (lf 2483200005)) (node (lf 8707709974640019669132) (lf 1035937872303882312) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 1761481) (lf 3522875)) (node (node (lf 10805715085) (lf 9150638997438796218412) (lf 10805715085) (lf 10805715085)) (node (lf 34638307581975) (lf 6494019600652427411464) (lf 34638307581975) (lf 34638307581975)) (lf 13208400238713586335782) (lf 3187075)) (node (node (lf 12684894363) (lf 9150620987438333214772) (lf 12684894363) (lf 12684894363)) (node (lf 1597507) (lf 909828290133966874) (lf 1597507) (lf 1597507)) (lf 16040911055) (lf 131948911968267)) (node (node (lf 11611185285) (lf 8412697184591615311930) (lf 11611185285) (lf 11611185285)) (lf 15906463941) (lf 16577716415) (lf 837768490630152216))) (node (node (node (lf 9740205138888510980100) (lf 963864884029079596) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 16040452263) (lf 9150566962934502342742) (lf 16040452263) (lf 16040452263)) (lf 794715) (lf 3359063)) (node (node (lf 12013707411) (lf 8043618184630142189620) (lf 12013707411) (lf 12013707411)) (node (lf 105015911276699) (lf 6272631652368769122316) (lf 105015911276699) (lf 105015911276699)) (lf 66528037642313) (lf 900814488306286603)) (node (node (lf 4228112411) (lf 1035933474257109046) (lf 4228112411) (lf 4228112411)) (node (lf 13490495683) (lf 7010528450110397169700) (lf 13490495683) (lf 13490495683)) (lf 1153054011731837104) (lf 1116998268757737483)) (node (node (lf 11879637157) (lf 9150666026733141884986) (lf 11879637157) (lf 11879637157)) (lf 1712335) (lf 3350935) (lf 136347495350296))) (node (node (node (lf 1206973497100812292) (lf 864785692898099244) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 11879686289) (lf 9150612001129799385178) (lf 11879686289) (lf 11879686289)) (lf 53332689952801) (lf 3359079)) (node (node (lf 30238247673875) (lf 7896107282434980642868) (lf 30238247673875) (lf 30238247673875)) (node (lf 1548461) (lf 7453250299084138692628) (lf 1548461) (lf 1548461)) (lf 1071986469458493610) (lf 864790088797028363)) (node (node (lf 53330676293657) (lf 1026940568519524406) (lf 53330676293657) (lf 53330676293657)) (node (lf 15503794371) (lf 7674755355251759988778) (lf 15503794371) (lf 15503794371)) (lf 1728691) (lf 1117012563684425818)) (node (node (lf 58827831877675) (lf 8412697187890150195264) (lf 58827831877675) (lf 58827831877675)) (lf 16174948497) (lf 3326223) (lf 1053947873035026456)))) (node (node (node (node (lf 1204363) (lf 1080983764853276696) (lf 1204363) (lf 1204363)) (node (lf 24741897609229) (lf 8412679177889687191624) (lf 24741897609229) (lf 24741897609229)) (lf 14094467220) (lf 3424565)) (node (node (lf 1695903) (lf 9150566939844758159404) (lf 1695903) (lf 1695903)) (node (lf 169328347856932) (lf 9150639028225121796196) (lf 169328347856932) (lf 169328347856932)) (lf 1603338648727339076) (lf 3391859)) (node (node (lf 10404224882845061103626) (lf 9150566944242804670516) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 175926222913568) (lf 7453205266386399789082) (lf 175926222913568) (lf 175926222913568)) (lf 132507192090855) (lf 102263909990454)) (node (node (lf 55528894275619) (lf 8043645209526441345082) (lf 55528894275619) (lf 55528894275619)) (lf 1663051) (lf 2105581) (lf 1117024657037197323))) (node (node (node (lf 10000343173) (lf 7379508371979579588652) (lf 10000343173) (lf 10000343173)) (node (lf 3154468903) (lf 8486529204579442917448) (lf 3154468903) (lf 3154468903)) (lf 16644751560) (lf 3440961)) (node (node (lf 11879456905) (lf 900818886352879668) (lf 11879456905) (lf 11879456905)) (node (lf 12953526453) (lf 909801898499457032) (lf 12953526453) (lf 12953526453)) (lf 16040911015) (lf 98965375057944)) (node (node (lf 10805747853) (lf 864793387331960886) (lf 10805747853) (lf 10805747853)) (node (lf 13624713411) (lf 738678306798600224) (lf 13624713411) (lf 13624713411)) (lf 62129856913489) (lf 102263910301754)) (node (node (lf 15369281669) (lf 1026922976333529146) (lf 15369281669) (lf 15369281669)) (lf 14027366541) (lf 140753998954686) (lf 981883680853491736))) (node (node (node (lf 109960827576452) (lf 1053936877918666796) (lf 109960827576452) (lf 109960827576452)) (node (lf 62126769446959) (lf 1117010363385905238) (lf 62126769446959) (lf 62126769446959)) (lf 52232909938767) (lf 3473755)) (node (node (lf 14161240211) (lf 8633913994989921583156) (lf 14161240211) (lf 14161240211)) (node (lf 855787295844221082) (lf 6494019602851450667020) (lf 855787295844221082) (lf 855787295844221082)) (lf 1630363545429098570) (lf 94564442800139)) (node (node (lf 12819112095) (lf 981894675969933366) (lf 12819112095) (lf 12819112095)) (node (lf 15369543875) (lf 8781415881189735350308) (lf 15369543875) (lf 15369543875)) (lf 1153054011597390000) (lf 1035937874786959432)) (node (node (lf 12416589989) (lf 8412616123096857378880) (lf 12416589989) (lf 12416589989)) (lf 14966972619) (lf 3547567) (lf 981886979388424216))) (node (node (node (lf 1187981) (lf 9150449846254446313516) (lf 1187981) (lf 1187981)) (node (lf 12953460881) (lf 8855491117547673960538) (lf 12953460881) (lf 12953460881)) (lf 6913040483) (lf 3359083)) (node (node (lf 47832447000599) (lf 8486403092794760036404) (lf 47832447000599) (lf 47832447000599)) (node (lf 35738356211759) (lf 6272631657866327261206) (lf 35738356211759) (lf 35738356211759)) (lf 1941739) (lf 981883680853491719)) (node (node (lf 12953329809) (lf 1117012562409111606) (lf 12953329809) (lf 12953329809)) (node (lf 15503909071) (lf 130854232637544) (lf 15503909071) (lf 15503909071)) (lf 8121147479) (lf 126450683084811)) (node (node (lf 90068884532267569981440010) (lf 9150566950839874437184) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (lf 5839151171) (lf 3195163) (lf 109957605818392)))) (node (node (node (node (lf 1597587) (lf 128649974775832) (lf 1597587) (lf 1597587)) (node (lf 1351104630041640972) (lf 9150548940839411433544) (lf 1351104630041640972) (lf 1351104630041640972)) (lf 1540295949585891350) (lf 3359031)) (node (node (lf 2214731789) (lf 1080958476085887020) (lf 2214731789) (lf 2214731789)) (node (lf 101716973740197) (lf 9150666053121420951658) (lf 101716973740197) (lf 101716973740197)) (lf 1603338648727093284) (lf 3252619)) (node (node (lf 14698143899) (lf 1080962874132398132) (lf 14698143899) (lf 14698143899)) (node (lf 106115691323553) (lf 7453223280784909303834) (lf 106115691323553) (lf 106115691323553)) (lf 16175194343) (lf 119852807667723)) (node (node (lf 10773348923200854310916) (lf 8043681238323460374586) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 14698504387) (lf 17249001711) (lf 900814488306286616))) (node (node (node (lf 13221601413) (lf 8412526040109193527340) (lf 13221601413) (lf 13221601413)) (node (lf 11879702699) (lf 8855473093253559795784) (lf 11879702699) (lf 11879702699)) (lf 12765570287405265141786) (lf 3547567)) (node (node (lf 14027202705) (lf 1026919677798301748) (lf 14027202705) (lf 14027202705)) (node (lf 1531963) (lf 828744804203675660) (lf 1531963) (lf 1531963)) (lf 66527500755045) (lf 6442647563)) (node (node (lf 103364831690900) (lf 1026922976333217846) (lf 103364831690900) (lf 103364831690900)) (node (lf 1728707) (lf 792721502327144480) (lf 1728707) (lf 1728707)) (lf 1657386792662138960) (lf 1116994970222805003)) (node (node (lf 8412526040113556504708) (lf 1116994970223116346) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 114362766885004) (lf 2105585) (lf 1053941275965161496))) (node (node (node (lf 352267) (lf 837764095133827116) (lf 352267) (lf 352267)) (node (lf 11216124826914795126800) (lf 1026940568519573594) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 122610245099679) (lf 3514795)) (node (node (lf 1243006692703223812) (lf 7896071253637961613364) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 12685107381) (lf 8781415867995595816972) (lf 12685107381) (lf 12685107381)) (lf 131407546245323) (lf 1053936877918584843)) (node (node (lf 14966579355) (lf 1117002666804314166) (lf 14966579355) (lf 14966579355)) (node (lf 13490495621) (lf 101166076461092) (lf 13490495621) (lf 13490495621)) (lf 811059) (lf 1026940568519524359)) (node (node (lf 828759099600830600) (lf 9150485886046581620800) (lf 828759099600830600) (lf 828759099600830600)) (lf 16040845519) (lf 3326217) (lf 1053944574500093976))) (node (node (node (lf 11610988677) (lf 8412616112101741101100) (lf 11610988677) (lf 11610988677)) (node (lf 8855301943827497320592) (lf 1053967664244621408) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 15504023779) (lf 3539307)) (node (node (lf 14362534034) (lf 8043744285419708792884) (lf 14362534034) (lf 14362534034)) (node (lf 106115691405471) (lf 6494019608349008805910) (lf 106115691405471) (lf 106115691405471)) (lf 16175177901) (lf 98962489376779)) (node (node (lf 11476967587) (lf 136347495694390) (lf 11476967587) (lf 11476967587)) (lf 126458200178888) (lf 7986667575) (lf 136347495694347)) (node (node (lf 129205167038635) (lf 1116998268757999680) (lf 129205167038635) (lf 129205167038635)) (lf 1761491) (lf 3162407) (lf 1080973869248479256)))) (node (node (node (node (lf 2483101701) (lf 1053967664244621336) (lf 2483101701) (lf 2483101701)) (node (lf 6936768500368374268044) (lf 8634058121173113978952) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 2023639) (lf 3359035)) (node (node (lf 5435957257) (lf 8855464070661142249516) (lf 5435957257) (lf 5435957257)) (node (lf 846777897163571364) (lf 675614717875765256) (lf 846777897163571364) (lf 846777897163571364)) (lf 1062975421309026468) (lf 3449251)) (node (node (lf 120409073868947) (lf 8855464075059188760628) (lf 120409073868947) (lf 120409073868947)) (node (lf 9445602264933595545776) (lf 7453250302382673575962) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 131407411994831) (lf 125353654517814)) (node (node (lf 99517413499043) (lf 8855337977568157040698) (lf 99517413499043) (lf 99517413499043)) (lf 8634058124478159274122) (lf 17248936127) (lf 1026915279751708696))) (node (node (node (lf 7231862348606289805445) (lf 9150395803058917769260) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 11745452199) (lf 9150666034429723279432) (lf 11745452199) (lf 11745452199)) (lf 122060489244874) (lf 3457353)) (node (node (lf 1812127763) (lf 1116991671687888948) (lf 1812127763) (lf 1812127763)) (node (lf 1414164371814563866) (lf 6493947545257412608012) (lf 1414164371814563866) (lf 1414164371814563866)) (lf 66527500755017) (lf 810742494416699403)) (node (node (lf 2214846491) (lf 900825483422728246) (lf 2214846491) (lf 2214846491)) (node (lf 1613893) (lf 8781587015776552484896) (lf 1613893) (lf 1613893)) (lf 132507191877809) (lf 1026926277485690944)) (node (node (lf 11745419427) (lf 9150611983537613340730) (lf 11745419427) (lf 11745419427)) (lf 5436465227) (lf 17248952513) (lf 109955995058200))) (node (node (node (lf 1400971) (lf 8855274919476792344620) (lf 1400971) (lf 1400971)) (node (lf 12953460911) (lf 1117012562409160794) (lf 12953460911) (lf 12953460911)) (lf 14967038111) (lf 3424613)) (node (node (lf 12147925125) (lf 8486367063997741006900) (lf 12147925125) (lf 12147925125)) (node (lf 12953559213) (lf 882782499758440460) (lf 12953559213) (lf 12953559213)) (lf 131407411765419) (lf 98959670804491)) (node (node (lf 8191210140627843104918) (lf 1035945568885194806) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1876165) (lf 7453277332776530870314) (lf 1876165) (lf 1876165)) (lf 2023635) (lf 1053962166686400523)) (node (node (lf 101166882275464) (lf 8486466149786613104704) (lf 101166882275464) (lf 101166882275464)) (lf 14027448521) (lf 3326221) (lf 981890277923356696))) (node (node (node (lf 1187979) (lf 963864884700430380) (lf 1187979) (lf 1187979)) (node (lf 3959873587) (lf 1117019159478976608) (lf 3959873587) (lf 3959873587)) (lf 15772475619) (lf 3375473)) (node (node (lf 18143619768329) (lf 8634040095779488186420) (lf 18143619768329) (lf 18143619768329)) (node (lf 12819325103) (lf 882806692101259286) (lf 12819325103) (lf 12819325103)) (lf 1957999) (lf 1053941275965161479)) (node (node (lf 12013854883) (lf 1117018059967332406) (lf 12013854883) (lf 12013854883)) (lf 57729259970569) (lf 2023639) (lf 1080989262411497483)) (node (node (lf 6862972516324592599178) (lf 9150611986836148224064) (lf 6862972516324592599178) (lf 6862972516324592599178)) (lf 14698602707) (lf 3391789) (lf 1026938369496236056))))))
set_option maxRecDepth 524288 in
private def p23923 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xb642ca4c6585d20c2a62dc1f709c91b56632805500a6015c2ca82e105ca0b9c16d87410dfa1b54399827d058218943018675042a0934128878718b6151a635c1f7059931a613e82c098cf016402b8c5c98cb164c02c805300ae13d427e84ef09f21e1c36a87850ef611c426a86770c0a085c10a81890326094437e874101c60abc1524c638b0a318634e867298bf169c1674c5b80b2015c27f851118b5317623884d498b7134c3c24c598afe16ca31bc059078618da62bcbb305c2024c02d813898ab0cb41c183708bb3054405a85d898a711fc2714c5188a6313e1ff843e989b13f41dd4c4b8ad205ec00d847b036d0196117817500c91a7e276869e989301e409c4c29890e30a2623c4a9095a15a2622c3f908890cde19c83370ad1310e172829e98830f1c1b94c3f8a3216aa61ec0b302e130ee612821298730f4c1bc4c378ab6173c1554c3589de13a2619cbcb061130c623c8498985f13ac2a1c51109cd15062a185410b2930662dc85ac982305741814bfd89ea2e3e2db85948d5b0bdc04946ab8476057460c46a989ea1652353c47f09d1144e28980928d3f11e4274469184fa0aea2f9c08301020c0a0f6c28f0c1a18b4184416b82d607b42f945eb8d220c0a002c0d70bd6001234bc17b036d1a561ea8b8e8d2717143054691849216aa111c57f0b55087e1118593043d1a361f1854e8d0f13bc2ca467d89f22e22325c14f062a05c22eec64b0d190cce278822483db17a406b406583da17f42ee806486630ccc198856883770264116802302e608440dd85f90bb60192034c05300d119ee2b88bfc808f0104023410f80aa043a0ddc045037507b602b81ec82230154088406580a601921c8c0590721019e029806683df015c0f7465f8d3e1a42324c69f0c9118f634f863c8c371a7c30d46578d3e197a2ffc6ab0bfd170e34b85c28bd31a5c2f446378d4e304231ac6370c69189e31b86268c2b18dc30a46058c6e181232ac6570ca9192e32b864a8ceb1a1c33a46698d0e19a231fc6870c7d198634386608b8b1ab42e2466f8d5a19ba333c6ad0ccd18a6314867c8cdb18a433646458c52191231dc6290c751946328867a8b831aa42e045f58d5217d22adc6950ab51a36349855a8b8b1a342ad40058b8a00122e1c5c3000917062e08004976b017c5da4bb180be2ec2129c05f04a52e4605a8b90840f017c10341ff80be07fa100c05f0401080e02f8202970b017c5c2420580be081226cc05f09b12e5e19a8b96985b13e42ca4c2b829a2f9a614c4850035309e10b8c258c22180e3438602863b0c742ca84f9055e06da304c2e309fa08822fdc6090bf5308e16f8b7e984313f41da4c1f85b20b4260ec5b70b61306e1f183b4970f017c5c3438b80620e2a0dec0450379306605b85d98792024a034c5d900d1305e12f80928cf3098404945eb8cf217aa345c68b0c6e18d41874c1580b601841dc4c1380be08dc049439f80c20e7a2f3c239012501f62f3807c8bc301f42f086a70ba6011a608c5e100f9303e071840e8d1f1aac347855a8bc7001403e85e30b8117f632885fc8c731a5c31c4c0d82ee08922ecc5d900f9190e03e83dd0c861782605cc07061d07ae02b81ea9813031409e46218d561882603c69d0c5d171e2e386448d3b1a7c34e45e58bca01f2602c27d05212f3e184861f979e187a601c647051d300613e828e97ff12dc5c14bfd84fa0af45fdc61f0d5a1a642c346078796024a12cc60704b12fe6356861e97ef02d40b84bf580a608440344bf38c8e161a5f8c02f17352f6e5ed85868bb71aa42ed4be58ab62f9432d4bed808a2fb25f7c07d00ce17662f086a70bb1171e03e85c70bcd2fb60ba81bc8c131aa43044beb878a024a5f4c34f093117de35385f68bdf1aa42f745e38d52178a5f3c0c301e52f96356868c8d0b017c3424b9580c22e52338c6ab0ce11a1612082028b97172c3424be386be12625e4c3d90769048602e81208c3b16dc28b85ac8b9f173c30e41819792187a0bfc17f030215a25d9c2e117652f8603783bc977b2ef430f4bdf84fa2f762c48bdb8522191e34d860d8d5618322e4c69d0b9218bc18445d18c8e174434c858897b309341844bd785ca16525eac57308252f4e069829097a305ec00d4bcf8ba218aa5e6c16706152f2e31586178d5a185a307c60f061617243174bc98d5a182a5e3c27b05212f1607782aa9787111c44346918d22156a5e0c3e70a952efe2bc85ac8bdb03342b445cd8b9a17b25dec6ad0d312eee356864697730b3c168828704012ede34f860e84c709d413180928913005400b8488976b06141218200976705bc037813884a709040ff416584a605941874bb1847e08025d7c4f906be0ed25d6c4ef17570e6c1da4ba98b6a16320bcc17902ee0b4a5d3c2cf05a6017c0bb824104012e9617c82ce97470abc16e829e84af095c2fb86a70c0d2e8616c82d2973f16e45cec2df0b292e6e056804e97330b5c140829e82f705e40bd8568972f0f341b84b95879e0e7a5c9c15108c12e461e483e88c871a9c3214b8f865a0dca1c5c0b10716013a5c6c4fd17170b9c2ca4b8985c2165226cc4d9170f090c1014b8582fa07fa5c1c58709222e0634d865d8d5619725bfc4fd0b292df62b7858896f715c42c44b7987f60ff400d4b7784a214f25bac27f05d60aea5b9c17d047e07125b8c2510425) (q (ReplayFast.packedGroup 6 0x1a6c3068bc69a0b1614681c5c50d31340623b849a99ff16fc5684cfd8c1a0a5267dc47115ad33e621e83a9026933de2388ad70b1532361fb8c8c99eb0e6c2714cf388aa331a677c4fd00f20ef2675c37b085d32be27a8544992f11542174c518c1a0a3a61fc46f091d0996132858a97af064c24b40eb89e61262073c0eb01ce178a5eac4fb0b292f2e2bc870e83db09ec0f64ba98d260a3a5b1c6d119592d7e27a8bd696bb0b9c6574b5985b6047409b46418c1a0a4231cc579175117762b985dd17a910865e5830a8467158c2b3818682a7054c21080f4814b05cc11981bc805b00b4052804e87230e441a286390c812d461ea8372969f16dc61f4b49811e02140b84b47887604825a2c2db0b292d0e200854d867a15a22a4c5490b1e153258cc39318a12c460b38af798ee162a577c139027a03140904ae9881a0ef2337c66f0c152b6608582bc95af1a6c32e848e95a30b542ca4acf8a2e2b362be85aa959315b42c24ac78aae0a4a55fc471091d2aee1ff8c9d087d2ad60a78cba8e1f0acc3874aa787360eea54cc47709311cbe14280dd05451cb606d813c8e4b140423984ce86bb0b9c27e807904490d2e1a5835d00351a9e030805f0d4d1c6e2bd870f8b7a1632371c47109221b4664b866480d3007403441b380b6017c27d81b3044d02760d282a4800f001c3978447188a1cb2003c09d000e2c4a30ec57d0c391a7e17485ac8ca3018402e8442800f001c2de85790b19174e2bd858c813b02742e94637889213fc2d8454389d6150a2e9c71b0ae20b8402d805d0276034c0718bdf0df1027604e8c4500b60174170813b01a6038c2238cef0de5142e138854e863b06b424d42658d3618346024007800e099462286cd088e1b4218dc49105731984308400f80b6017409d400785662c4c003870f055e1b8c13d805b00ba0b845bd869b0c1a33ac148400785662c4c007805b00be017415782e101e60c6c18a82b9063a001c574431d8e36027662284470e31001e15782e101e60c6c18a82b90112018402d805100be0044003831d013a142c1088ab5054e2b32285caf7054e2d6204ec1c5039a027218ec05b00be2d741088ad0813b128c0a382f30a162b4c55a8acf15aa2a64021809d095e2b5c298831c8a17128c108802315ee2a9c5b08b5f008602542578b630c6e0c742e984c7008d0c761e1850b0ca21792003c2af05c203cc18d831505720c14044806100b6017c0088007168e2d0c5778ac716922d140a382f3038a010c04c8b4d095e2d3c29882598c6e0962003c209000e0044170831d01e50ae6104806100b6001c02f801103ce1c9415c8ad90d3e2b22392c1e704120184003805f00222afc55d869f836e1a7c3928b510e052ba655e8ae916362c741538211163207245884cf1976e30025a8cb51180133be6028b518c2a1a945bd4ad9841e082c56c4abf80b60174107820b157d2b26564820d16a133b6238849096872d1c57782a7168533ae069813a978b15dc5e24c4580c201746224b1380c201743bc844719d52aee02d805f00ba2aec588820d162533ae622876699cb0b8c672426589fa0b7c02d805f04c933a627b822499cf19d431245cf8556173c2c3454380c2017c2a1426584ca0892672c1a5044d338e31086188b9f173c3524ce187d20ee266fc06100ba0ffc22240f380b6017409c400f801e021c0794cdd830606142b44cdb8b220a1c66cc569030a0b4a66bc14f012533560598cd382a2024a668c3d506ed333e11b821b199b05dc0ff4a37898a130451b4ccb897612fc25b8a3299932e042c34cc787fe1c82662c4710929330e65d809300ba0b4a630cc6109a1330629c8cbf8b961a82254cc7716f50ce6237847312f505161ea85aa821f106c19c85ab09520dca05fc145017e043a65ec4f9093132ee02f8241012532e627784e48bf703340904255807a006a0f5c22b04aa17ec0f54cb782a6032c07a4cb587a60dda64ec3cd193932ce0aa82c904820c0a658cbb70c5d32be03c813c995b11bc2484cab8cce196a654c2b10541329e0d2829e994b16f42ca4ca387fe1102650c5bb0d51327e2758594993b0cd41b94c9b8aae125264cc4f30a9d325e30a828e992b0a041694c9387f2103a648c079023a04ea647c3f9191b0d7c2074c898b7e09c42a34c8385ba1652640c2dd05411e2608e8787873611123c2c35f093d1dee311876f976e30123aec1f717411d5623c84e28e670e6c21f4721823a110237ec69b0b111b5639086230cae1a7436a85b70f0e16d43c486fd067e0d7c3bd84c10b0a154424746fd8daa1dbc223875d07f21c84311869d176e16d43c4840f01a6038c37e8c8305211c8602a80570eaa1a6c30687210ef632242b3827905820d7c399840f0502034c14886fc8e431b543aa869b0ce219743908c810eba167463387850daa16dc3c385b50f1213042c7805107360fe422284e3023611b42428487091e006c19f8c8b81c2103a644c6d519021d74390859900a20fe41af840f0ad2321e07080db190b11f423d801a8eab1b542da87890e4232043ae845516fa1d52390c72119021d72641c5550b113206223876e98ff0e6c3a0c3f9087d1c8636a85b90e82015c1fc8441023a1ccc5ba872098fb016402b84d298f7146c0494c798b1231de603830a98eb19cc34e858898e7038c1514c7184a20852637c4fd18db) (ReplayFast.packedGroup 6 0x387616d8e150036386e08c8ddc9c33111c4474e1784a2085270ac2870512006a705c2d1059e017c2b08e0a9c270f6c5bb40a7826e04ec05381709b17362c1dd40ab81560fa2708c2510611383e11b82009c1b055c6fc4db3949a2f1440c45999b660fe462286ed023a103c22280db01c21662705c5b905f22ee416882430b59256e2b7857112b5166608e8df7072e166466d801a9c13163c2d64e0781221182702c2cd09ba15a26f0c5b905f216ba6d9c2db09f238142078de1077604a46d94de189f2378424c4e0589f2158c24c4e0389e62e3a700c397003537fe143847d0ad137f60b7832297a70fac2ac8bd29b6712646d984a09bf712cc1ea83709bf302340ae8bb8953313e454c4df789f22d125e9cbd3081d37d627c835f0941085616d86010c5e0c2418782e902c20b3409e81e300c60852186c25105b618043178b710432078c03182cd027a0ba40b0830c9be7369c4b54dab84a20f6c2638d329a5f15f46974a3b8b6a36aa518ca3b0982131c5184a3b951a131451d4df184a2064c0f64de186be103c27c856508fa0cf46ee839f018a0f146f046478c8e0a52628cb830d36155c62845558aaa1b426aec5ff0d35326e44a8a77032635742c480d30d36103c32e860d067e326a6f7c90b088e24526f6c4f718d935765418d5d122937ae27a8b449bd303bc5784de7890615a26f2ca67088e29ea6accd591225378e03a8361077937860308c8b00360cbc1de8ddf8252103a6eec2d3059e09041004ddb920e111c4884dd992e2111c4b34dd789ea16dc5a24dd581a635726e9c9e7088e27c2320c589081e1a6c06986409ba30ba41684dcf89ea33fa6e6cbb70cae0a4c6e184949b970cfc2074dc9867e33226e3c47d033a126a6e2c5810ad136d66da8cc49b870cfc069840e9b830c6c14a4dbf807a00e42074da589e636926decbb71b4d142e2df850a8b9317242c34cc999922afa33cc24d0cf136ee5418db9888e29c264dcc9b051d1bf613d868f0df92ffe237856d17fd36de13d85750b892f661748bd89b6b0ae414a4db38aca2e9a6d8c9771b5222626d7c1931b37366c5bd4dad8326300e13d8c030b1119e60b0830e84e709cc33c4dab8af216aa6d4c1931b4f09ec147454d867615326d2c5bb0a89368e2af84409b3b09ec6ce4da1849a08826cfc4b7159136760c4828e9b3709ec6014d9987f20e7a6cbc57f0ad136561e283e89b273014148827b126d364622388089abb35742c44d8f81b6006a323c6470b15363626084c511e5362e1cf83c5077928f626084c31479322e1b08c8a9b130bac2544d878b6a34a26c2c015002e081c048839e98d3042c6344d8384f60a4a6c0c3e50125302e60585889aff15c42c34d7d888e24626bdc115027135e619e839e9aef16e42d54d0588e615b46824d7583021a423b7c76f0ce535ce5de86909ae30cf419784989adf06140bb849a98eb15b463a87249adb12ec5644d6b898e161254cc355153135a605a83e89acf300c2c54d65898214e26b1c447121d2d0e5a1839e9ac30f6c33886810a6d357e1ed8536980f301c1874d5d99fa1a6a6adc01b0512100c2b44d59888e24226abccb1061d35562608b829aa731a40c08c0086af0d5c1de4d079a0e2dea6a8c14b0125353e3108b749a9b06a42504d4b8352126a6a4c2430a9108fe121854682fb05f411f82069a5315e42d74d1d84ce08a25b1c4b516c5043e20f810e95af12dc56b4bf589e234a2011c02317e932460228d1c946f12dc51b468d85b632420a9c4f50d19032e06581529a7312d46564ba585aa2e925dac2811a711d562768754968f055c5a341b385c606ca567c5b7159d137626e8bb4977f16d45df4b85847e2e126a3c7311a8b015402b8c689a870f5c121809298ab0f4c20d8c549a83064c10b4d3b9a761b4c27686d69a7713ec278877c98c7034c14a46ed823a34c233bc58d09660f4c20d8c5503921272313c6f70dda1ba427a87051a76163c02a805707b613e427e84ef0df61afc38084c304a2319c37386770ce2189c340853709fe140436a857d0b5a0ba417c82bf0dc11bb627a8705085a1c2427c84ef084e1bec38086ed0982319c2b78c629a7f111c3784d3b80a6015c69d870509ee13ac27986bf0e021bec63386770c0a085269dc58f00a20164029805709de1c0469f8d3b0daa35042698c6709aa13fc37d846d0afa2b3427d84b30b5a070c5d883d302ba024c5b080a915a9350633b860500a6015c10a84fd0d7d34ee69f84ef0e0201642808d3b0e4934fe69f84f90df534fe26184c10dd210b43844d3d85f216b269dc6710d0214e269cc2d7059934de2bf8c189a6b11e4276849a9a6714f465f858a994711546514b6f84b606da5b5cb6b16de13345b24ccb898612f42638a8a947312d426184c1147128be51a8ccb145d2d1e0678b469a630fe42204d2f8ad20cc4696c48300352ec60be8bb09a5713bc242839909c534a60fb82208beb17d42fc4ad78ada11bc56b85869a4f11041cf4d258bf206f2691c43108c134862db85aa980f301c2c54d1f84a20c3a098c1310b29174616c85b50b29104e2b785d10825347602b81750b8117a62f485f09a370d7c24c8d198ac6103a68bc6a10b0934562178d1387ee103a688c4f31531343e350858a9a1b079c5ba4bed8572125a117c22f17d9342e28e8c529a1315c45f98bc69a0f))) (q (ReplayFast.packedGroup 6 0xcc41a484538afe10ba17bc19b0356006a0fcc2db023a0b4c0c282cf05ee331c2298bb303f1098e0f182c90646093461d828e83d70abc150418f8982395a051c4ff0b720c14445884904c615c4446858909821a6c35088970ce2172c0c78e7d0a6e14e405181ea986f16dc28b8acf0a8e1aac2a24bb98cc2343a5d4cdd712d92a066eb8a7294fb1a7410a47718ee2162a37ec5710df927d64bb8e111b61225e2c28771970233b22d3c86d0b4e1c82331c38f18b9197e13d84c30dc5098e28d82631bfa024a315c9f5112d041e08e83f91d15001600282db0cc503c616d811d1c15001608385990cbe25c408385990cbe27c44488a7705b6328453c82511d2e295c749891104f61db43b58769085229241f685770ee20ba418481ed0c5a18ac0c581910c2e183434782ab052211d407780f100091dc62da8e871c1a34a232fc771020e197c7498915112a0b6c6508a8112e609ec0c98b630e3629f23b8c1070cbe27cc44a82db19422a041288ba91d2624540c9877112e609ec0f68b6305d229f45df8529177204542148e869753041c32f89f3020e197c44a82db19422a04128811d1d2624540c985791d0a25cc73a8dd103d9197e214865e949b199432e86350d020c24734853893b709ec5d4465f85b63a3471f865e928710b4475486785b6005470d465f986e3a3408a8e8705d2041c748894308e220d44428867109621fc13d83ed0aee197c2e2868f0c5e182c30c830b05220aac07d879c928710b416d8ca108e2250c4fa825113b60c24316862f0cba19246768193120a22d447c87b107da15dc077841693eb25d452e8917149a064c13d83ed0d2715dc3498da693b711c412884c30612254450688eb0c5e064c754494388e2250c4f289db13ea236c4e683ed0aee064c13d84c30b8a196c6764e91986e3a3408a8e87058e0b6c7484e878b6a34a474384609c2315dc13d86929b6701d409e4c3785b63abc0838e8d1d62387c74e80d308e209e473a82d105d230dc148860d0c5a1844330860b194210b46d98943109638444ba4db38c2e11c46d98eb3110a21fc1f685770b893ace0c98ced098638444e64c37920a22d447c87b107da15dc0778c369d630b6c2bc886d081238ba757c28101c638ba756c06101253aae38d8a6a9d5309ec32f83eb1b9936f60c98dbc8cbf09ec2bb865e9cf3064c73c4ea7821604da752ccb701ee00541448ddc8e370acc38d4ea381a6040a6afc4c31abd3a861288e5c9d3f0cfc24a4e538326394a74ec2db026e029c046814f17713a3e223888a9cfb11c42684e6d84f63a2266cc447121521b666c8ddc8fd30e5c70a410785b6041c331ce0b023a10a471f464f888e20ca083c42d0b6a2d1427a85991d1e1fa4436864f0cc6041c6f9c44714c9198e223888c820f064c2238a6f101e28844b68cb102ce369c30886130cc217342148cc5148a0dfc083464f8cc62f0c1288447143620241ed8167061e18c431985cb0caa14ec327846a8cc7111c2da89e30f362124439888b02ce0f6c26184711be60cfc55f86630cca195431a846b1cda2f326f9c27b085221f42bb80ef1be618345e9868e9be7186434082ab1cd214da658cda7057233b24f1c19304a2278c1ed84c316ee1a0432e860d19da37ca4f1c7ed1cfa059c6ab486d8b6a2d142bc82db023a3a142b382791cea111416883ab05d204e409d816101a632c418547e99d1e16d45a284f50b323a744fe87e910da252c0c9827b051e182c5dd844713da10a437689e3089215dc07784189d3b3a3c21685991d2e3a7422389e69d3b111c4e589eb128221942618e9b84f63a660c986e29d2f0b6c70f85b5168a15e408e8e850ace0a1c2228397075604ec0708e1c9d1f10b42da8b4509ea16647468e931c6a376c747844711d21ebc41983db0986059c74ac2510d171a2c29e4e9385b60a04748c0e3195139ce1288b771ce60c2273ac287058a39d2747c44711b13a362bc811d07f23114745c44519160e5c70a8e849d132f34658ccb105213a1e2da8bbf07ae34a2742c2db1bba0b4c1fc8cdc9d0711641c984429d030f3c2304d8187be360273fc4b91959041e07781069cfb253c6d488729cf7059c3cf4e7984f62d8a73bc2b10c7139d65df8243040139ce2e586308cef11dc33b464f89fe112451d464d8c9a193c34e86750b0e15442684e718122090c7354e6f822a0f5c2304e6d88920ba46944e6b8b7234dc23085b09cd313fc1748bbe880310046cb4bc9871e2f22733c0370275399612885388ccf199c33f4e0b85f2382a731c477093939862798d009cbf13cc2504e5d82ce0c3a72dc57f1bc139660d784a09caf09442e44e55869e127a630cc610b0d394e613828e9a0715b42398d031ad939461aa84989c9f13e4006807506c6362a726c27b0ae20aa26fcc0871bf1338602d806100fe022c6704e4b9c2a0b320fcc18703f2024a724c05d00223772723c0b517c1391622388109c8711f40ce849e9c8304645d346f98df2387271fc57905f237845df83d708c2021c7064e3d81b6103a71dc3cf07a228ea71cc4730a02134271bc5710ade22c271ac447121938ce22388e89c630c840e783229c5f0b6c05382cf1c5b053c09b4e2b898e23ba714c929098e23c22ccc35f0b31389e16782d100be3852712c05d00be0b42711c3d7172538861fb8d969c3f01fc043817101e5) (q (ReplayFast.packedGroup 6 0x36e20fcc0a301ce0a0466c80e70502028c3818289050e159c16d811d088a0d040708e008147039c2b082790ace07e41bf865f10ce028c436495b8ac20b6c2dc82f91c1637842d6805d022a048c22e89da814711c416d82b70b720be47058de10b5a017408a845d09fe256c22380a293b70c8c11e826f0125256e0c98dcd1b36111c3418ba91abe312a436c37f10ce197c0fc80e705020be469b84ff088e373c213890d11d2357c4598cbf16f5219e679837e8cbf0dfc0fc80e719e6219c13c8567088e278c42485710cbe109c43948678502193c140844717610dfe073856106fe03c431bc5b910cd0dfe2f881f906fe111c4ed437f8be207e407382810c9e111c54041f983f21b741bf8637000a38640c9844710d91b76679863686ff18dc07382790ace001467981f906fe064c70c437f851e18443308cc5067e103c069844713de20440b3837e8c6f001431b80f11c3200140738279050218dc2b380f11ac60a2414386dc90cf0b6c17c8e0b1bc239bc2d646dd8326111c3b38dcf191629cc00d842f16c60d9c53640bf81ce159c13c847103263734339828105120a1c002859905b60adc376811d088a37e41c780f518ba079405f4637800a039c31b8e19000a1b740834637800a07e40738281050e159c2cc82db0326111c2f88a4712de322c0db88111d4a0ad46f445f181ce170e62281078ac2041a1a0c40f075204ea05fc4711b9a19cc633828f0c22182c33085c5198a0cac19f840f01c210bc15a81b7162a2bc40608043017e17c42e18021070e2a8a0fcc0e705021584002870b088e041c48740e781ce0a340fc80050b320d04541863707ee326c2b889728c6f039c0fc8341112a064c0028a83149615bc601897286870fdc433434186860fdc1a080e703f218dc425857104f6219e32f842710e9197e2628cc91b862f7231bc343068211c407381f9032636bc31b84c5170615562aa84908c6f109c4a843438682039c0fc84711cae0d0c43f8885109618ae1f686fc8687039c0c9834108e2395c14681f912b62e0c2608dd70c550d061a183408b8f1604228c569089f1204696434383f200142138a2d01ce22640c98dd712ee197c542434183f2001472b8a5f01ce11c410aca4f07da27d20f5c4f506a6306a0c6c3fb1a1d041608e82ce81cf07e443382db1c9200140738c3b1229039e16d81eb07ee169c0f58bb903f2374441a88db0dea1bdc3d888b50ae22dec34d86a10d461a9434e865d0b96173431a8dd7084e245c6c688eb04a205945bb85390a0a225c55f8341068608541e0818d06fa034c073810483d711c46d68bb903f20b6c22781eb11f216e417c83ed059a22d40f187b10ade03bc2c4869b0d3219c45dd84d10c6e10520f5c2db01c607aa227cdad177207e46e888f90ade0fb437b86f511b620d400287b116fa22d435086990d4a03bc6eb85cb177618d448b8415085e1304128816516ee14e4227845106f60c241ee82350b8d36b60fc886705b639240028e57120a30ee0718c3b05452ee60fc80051ba224620fcc44703f12e9e5dc849083f32e9c0fc82db1aab0fdc2d341f99ba207e45d38e571b6a0b6c5d282f9022a0b347088e71040236b46aa888a9b5b078c2dc84711b92212437e858907d61a6c66e86710afa39f4444850115ae36b44464dc9832636bc44b84b7098225a430e896c9b6b242c23882db174a16e417c82cd1166078c5bd869b0cba19c473e84ff0b5a157c2be8909096e1404247890d1b5b0cfc138840f02460c8a285c4f507c6142a625c427129d2e9e0fc82db1c922e9c62583f719e636b443288490f3615c413d8d9702ce2f7425480d305d2103c1668c8b069a061470e4dad99e6278e6d789411752109c4f14c4b974e07e472b89db9c22276c445884908e209ec6eb86fd17ba22341f580d30982372420749db9c22064c6258dad08e2276c1f58559081e0cfc368c6d1198936b67088d559b5a25aa4edc9db1aaa2ea2625ce111ba92ec646c88b316f61a842138dd70b9623a46c68e1312192e9e0fc8dd11cae20cc540c8d911662dec35086a51bae172c31a890d09821a4e1288b7708d20c3a186c657176e0a5414780d30aae3a7c20741f9888e07e2131c19304f61a4a0fcc0051ba20c3413181f9121e223c538819310db25bc13d828f0c2219846e7842719da29cc2618a228b4f0be42bf8e051a6d07e616d8e49023a2e9c6ee82d3176207e2131c30d1ba2001472b8a7108e2291c44782db1c9239b40c98ba50b720be408a82cd12de078c738827b1d52098c339816f09a2024c27f83d30b610dfe6da82950c22184c33085cd084e33b4084837f14450c364368dd11cda00141868e2f084e047444789ef13c62a02186c86d000a374473685a7023a223c53889ef12de291c0c984711d520c3454045a7800a0b6c169813b0b4e078c031888f12de2bae13d8e5290db3744736886705b6392400280e1056a2bac1fb886d023a223c0c9857f189638fa436c57f10d92bae00282b505b6386c7528123023a27bc408896f148e059c0778aea9cdb00144878e57823a169a71fc123023a2cb44f781671021386e069800505b60b3c17485a7121e27bc4088e6d12dd169e16d82cf07f2169a708c56f0ae22562706cb79081d374616d80e30546219c724819b03560bdc6d8cb791a1f0d342074c3b8356066c17b8b79081e) (ReplayFast.packedGroup 6 0x254023407d8286028403e4bcf8a560f5c2d746498486081a1e3c3c706ed186e5ba82eb179d15662dc8db90b5d0aae30d86490556156420b4cbf997e14f275fc2e102713af666e81fe9d7733741294eb984fe0af242fc83d180a217a75bc15b01f12af602b805515793ad600c801705160cc22efc63b0bbd3ace053814d026d3ac605681709d4b0f3419a83789a4b13cc64444a789da3a92022c4bb094d010e0218045055932466488d2483af00b40eb4eaf818603da628c15901f1155662885518aa21552628cc510b0d3ab616b82a29d5713bc6524e3f88e2198433a8e3f09213aa601e89f4989f11546274beb83f607c400245e18296017405a8bea808301042f0413f929e111c4a840bd817a04fc0884203840607fc0c284e286230c6418885949a9713c423c8d4a9d4b11e42724ea38a22151a742ce850c593a7e28884e49d3b0d4c5e94e978b9a3a8c2074e938ade2f7a748c0d319253a3623f8c5a9d170fe47374c5f8ac2157c08e872105b6317a56cc27f15b13a1e08e82db059d3a163108e7584fa0af2738c0d31cdf0d4c2074e6d86b203aa65fccbf0b0d394623c84ed1ca1395e07e80fb1541394e13e85c49c93183413e8bd30b890aa613f82eb055138fe73e818903c60882717c56908120a8a635c2d918d5387627d8d19093d316e2788c5a9c3701e46264e1989f635323c2c4f90f092fd616c8bf4804702640114aa789de2a9a694c5b51a51068627d81a08cef15ec33b4d579aae3012396c12100de1cb2135c2f9064609ac7054e1789020dc2694c5790b5609246944629805e013a286c07d0c521432653c2e3194d38462be85290b59380656785170c3a1aac2a34c37986e18726fcc4991b8e0d2a6f4c2e30b29377605a86069ba306945cc4dc98312125a63bcc770b0d31ee28c8c7a9b830e4c21f4cd5847a33526dcc2fd05f6024a18ec477063936d602d8061077536b62c8854e9ac7288c2238a2c8c83017402d807f010e19026afc2eb06112fa623d8be88bdf13cc1b28e588bab17bc2ea495b9c2a256a6aac3f907fa04824adc95b0035068623e81a1093534b66b78206998b052c0904c9b829e04d2625c01b0232389a61dc22704520974103421383ce084a5abcb5715ba083c5b24c1b87f21114095840e8cdf19bc2684c0384160c225f6c05d00be0b4a5f2c591027927d603089f4978705741674bb98b22151a31bc11b0c6d2ec611b82028b87170c1b84ba981a6191a58ac237047a1392540c23703fd29f60f382ba94eb05dc1024a4b82aa04824fac32f003521b6436883e8c1f183c14749e3822604dc0a680d093c3079c10b49db822e11024adc0db023238ba196c32d0fd121b646981e71255219e24d856508f611f415180d981b2006a3f4c283050a006a32fc65f014d1be639782a30506006a36ec0e305491ab603c83b88193031c06485688bdb17b409d465f82a204da320c171026918de20384408c5713c40fb82e700f206a411342f585ea1ab22f8c1931b81178e26284c112a9170e2c084b28b4f2fb414743f58ace322c08e83f48b3325243f380ef13c1141625b84c11249140e08e8444886722940c9892687eb159c62287e908890fce237826286ff0cb41ba4343925a130c47a434188e2133a10ac3d11d5907e625c8a9483cb0cfc56b4163898614f2083c501094903c645481931259039e25c8eaa817f2f9469c40058146166405f876d000a29ec073856704f20a0448880f112e1039e05180bf0b3237444888891000a29ec16d8dd714f2039c1fb85a712e227c42b8827b02c5039e05f8599014625c405180bf0b32395c52b8a4907da001453d856f1bae29e46e8891114ee224413d8bdd0b12340c069869d14ea15f431b8e1713e102fe0518599017e111c5318599000a028c05f8a8f05b60fe408e84450682038c48e865f1cad02fe0738447020e0a0413c8567017e028c2cc8cf31bb607e46ec40f1991615c40f240e7888e041c14082790ace039c05f80a30b3203c46ed875b1c22322c0f241078146166472b844712ce039c16d8d55017e028c2cc80e71cae15c42238dcf14ca162434d86710146166416d82f90c6e0b342be81e31c722982073c0bf014616640738107050209e42b38ddb1bb2111c0fccc8b0ae21d6c0f2ce15069a1902083c5990146039c5e18107017e166405180e71bb2111c6eb857104f6279c532816384a22f745bd80d314f9041e07380a30b3237446ed40e78b86395a05fc599014600146f28599014600143c181071cad028e00280e70502028c05f8915150622546d78972817f058c2f880bf08e2028c073827903ca212c44285710c560d0c43f41e5832636bc5d384c11bae25d20b1c0e70502028c2f880bf050e158413c856702c618dc4ad840f19160d3437c4163916a15c448286f70dea20d423888db0b121a6c35086a50ce21a3c2e586351bae10cc1f983f5122e133c62e84c104a22ddc281850503ca225c18780a10f6206540b185e2817f001405180e70502246444c81930ef211c4144828704f2159c05f8a5f1916375c00d8a85069a103c06982930c22198467684c3145a109c10a40bf800a028c0738281123222644bb82db023a33cc7058a4f0aee02fa051c0a301ce07e41bf865f088e25ac6d7888a8cbf09e42b382db023a11141a080d317ba15bc2b88cf312c10dfe05180050dba)))) (q (q (ReplayFast.packedGroup 6 0x1fc00987750ec1004e03f8c450026130426384bb0e9e1d6c223876c8e9f3b6c76a874e9db713e476d475b80261d84260875a80ff021c03f81711dcf16fc657c2e10d512c4e17280e3001d1dd622387748027004c589408b8b6e0f8c65740138116004c2168ee588520dc25f6c2d517d93b8e64a800699d3016c02f8ce89dc30fb46db4edf8116021c622842908c13b6e1aa8db49da716dc2a34de79da6379a67fc4f319fd3b5e27c8d009da70be40034ecb8112021c0038302990716fc6414de7800e374602f805d1b49307e02f805d183d369616a82d0992b017c02e82d71929310664e8c410771368600c8017051535fe1708e029af30d7c68ccd190f0935ce2be8de6989b0d341cb8c4c862304741fa8ebf06220b3a6b2c35f19de386c1e28d651af23b4a6b2c35f19de01e416c84fb0dda047409c8151173e2fda6afc2e3034a088269cc45504452e065c08d389a2f130425d881c8a0b141448d84bb123d33de2b88bf31b4d20562ab828e8147028c40a4cbb82ba32ea116c22d037932462b88c7697f711745a74bb58f76064c4114b998a36151a5c1ccd50a891f862138b508f8309f435bc1e70581143627585110b6a14342a246b589e616d46d2850d82d6151a19dc4730a0212ec63041c388fe147427240a38386206c0518ed710323b5440984a3067614343ce86b70fc21ad417182b48d6f205c28e84a31daa204c76b88190146070c40d8d6508fe13940f1850d0f3a3a343e884c10afa16e415785ad0f620ba46b98d7e8d6b0cec40b851d09463b544098ed71032028c0e1881b1aca11fc27281e30a1a1e7474687d109820c1435b86b50f82353c31646b79daa204c76b88190386206c26087b117320cec40b851d09463b544098ed71032028c0e1881b1aca11fc27281e30a1a1e7474687d104fa15f43068621180a1a4416080d305d2042c32f85b28d6b06943e08cf70ae22fea286c4c10d6a1adc76e87b1055e1f043f0857104a2161c35086a50b9618d468f8b770a720c240a180a107820bbc286433b9daa204c76b88190386206c26084cb067616e43f087c10ae2161c352863517061e74128830905d600143e84b8399220cec2dc87e10b223b5440984711dae20640e1881b09821f042b88b83031235942c3869b0c421a9431a8cf70fa219c4664833f176a30660f18c1909a92ed61108bd9176933de1758b750612078c6d04c918146070c19d85b9056930661c78e1a86773b544098ed71032070c40d84c101460cec1578c910f610cee76a88131dae20640e1881b0982028c6b2833a97331a6c2c5433b8fc2206c3e082b50ae2161c2ca869b05c60b5c310879d1a1a1f420e1ced710323b544098ee101460ac43d885b50f8209ec6b28ed51026070c19d88171d3231b43ce433b8386028c15887b10e361f8476b88191daa204c23f851d1d1a3b2c3ce81c9039609440c98b5283871c6c2da857d0676205c23f851d1da23b2c2d681c318210cee05182b10f6216d43e08d651daa204c13d8e9917161e72051c0a31dbd05d619d8439073d028e05187c08193032400d40a382ea1ec46b280a3102e147423f84e51daa204c76b881909823b6c2b881e30b0e1a6c2ff862116ea1f440fb8b990f3a06245b841758146205c28e847f1aca13940f18ed510263b5c40c84c10afa1f046bf827b1dba1a6c3ce862103ee1f4415d8b7505d230643f040c18a3a11fc0ba40a3814633dc3d840a381461e746e880c099ef3b544098ed710321304648c4710f8235fc2b8827b0d361a6466485c50c1a0cae19f8bd281833b5440984711dae206426087d101821ec43e08d7f0ae21a6c34c8cc9067e3922115c40f01a609920bac57d096503063e080a30f3a0b8c3e88ed5102611c476b8819098235942518cf70cc22afc248818900560a7c0608b9f0fc1030613f857105d6161c34d86990d4a188434786170c6a2dd475c832b0552357c11581750182324267bc5711daa204c76b88190982345a051ccf701461f440f38ee30ae21f02771c33f1daa204c2388ed7103213046b28585112e1a6c35081930ce2172c3d884d5071e0ed41ec8b771db71f842dc8c82814708242658ed50146204a67bced510263b5c40c84c119ed359627e879d09de205c2c9858f1dae206476a88130afa359477187b11dca206c2608edb03122e6414f87c10fa209e42b881e70b0a1a6c310867105761a7c73e4ee59aca18e2771cd6509fa1e7476a881303263b6c76fc6391035359627e879d09de205c76b88191daa204c6b287b11dbe3a6477184c110353b8e76a88131dae206427e879d09de205c6b287b11dbe3a64770c4c3085a1fba76fc4fd09de3b54409827d01461f426b2cd650562206a6b2ced5102613f43ce858f1dae20642be84c10b161a8435285cb0c6a0abc3f082511aca0c2434fc4ff0d3d3b760c985549db73b544098ed7103213042778771102d3b660f98ba09daf13d435c8c369dab11dc5f1c4f917c535fe6bf87c09da706a427d849a8cef16d433b8a3a9abf0a043e08d5f0fa138062db851709e638042a24cd587ae3352768c51d14753b3e2bf845f0b5d3b3615a81d89787055c5e14ecb8afa14742594ec9897a041a763c5930271002e00c801100160b6c72545db87f21e1a0b5ca3b0d562efa0a0c0bb028205aa011c5f90bb6008a762c4f909413b0e2878c529d83) (q (ReplayFast.packedGroup 6 0x197416d800509fa01e46b2891d08de32b42478189067e08a47a68659849a0f6429e46538d1a01e408e83f9189a038466d895a824f16d4093446389ee2e2a093c703173e247421688f11ad624a427a812709721962093cd6b12521aa448a844712160fe421688f108c637bc329863d170604ac09384409707103c574c33f0701196661b8922824f11242168915088e242c6b589290d52118c6f786590c6a1a2447087b702ce1c0c09383e708b631ec6328bbe88c71aa448a844712160f64231812787f213d45a089150d1223843db8167024e2e0c0998ae8970713d41fc8703081e2e0c67c4b41888a04b41dc41279a62049c5a04def8f6e3d14224874107260e5c7724d6b922a2e3441d868911c21edc0b3842d11e22e7c48e83db09863a52652c2eb1e7d2e966378004973f10b45cf447d88aa2aea075c4f906be2fa4075856308fa103c6458d8e973f245427c844712160d7c2ca8429172e306a56cc35f1c311a265cf892b1dce24a448a8447121610b417088f1194a0f6c79b8b53119e35ac34086890c4219545d2846b0892361c69882e915b222ea6b5cb9f125615e42dc8ee712521c0c29b84ff0b5616b415984591eaa36e25d2cb9f12560b842bc870302c22e94159831e974b0ba417d82fd11763ae40858e8318ad2e7e6f783f9173d10ee2b3855f1bc210ec5d24b9f973e23fc2b789150b723b9c4948f351ad60b8434d86a10d321a8c2ca86210b96185c32a8b53119e3d041ed846911e20d4c3db840f01a622ec7a8c0ef15b53d062dc89151dce24a429b853d09fe09347a8844908d605841078f410f6d3d4645d85b90b620ba417c844115b2233a7a0cb9f11fe0ba47a0426b8b720b541354f359e6a3c1a5cfc915173e160466c85b9085224ac773892919e60ffc22a8441119e16bc08582e911763d4434d86211d712e7e7ab800516a62e7a7abcee70e063d5c7ad857f0b723d4e48a8f530b5d3d6e2dc82e105f60bf418a8f590a5636e462b8d3900de30266048a4a9eb315fc0a2c45d02893d5e2bf85b905c22454381831f05f60bf47aa8093163233627aac2e104de05bc192431f8b720c7a7a9c45519b13d462b88d6a969f11645a74f4f9d4220ea7a6ccef000905d66988ca30b6e1aa42c981751e9a23c20bac3e306a605d27a6c58319d53d2e786840e9e93059c3db4f478c3a248a79dc10b08893cd679d89289ad735ac6b6858511e23cd44914f45922a11ac773816711c13d0e069868c9e8322ec79fc27f1789330666085869d4f034c7534f3392523c1c2608f329e7b0d546a64f3b9e6a38a279cc4fd09f220ec48e84c116ed3cde25e871b12453cd62608a9912392bde1748af69e6728e448e4d1186be3442798c56d15ae0cfc6cf869b1c921a62797c19316c50d3e27c8397069e0eea324c39b0b1e13a427385630b3a10fa22bc45713b5087e114821f05b219225c1cb830a9d3cb60fe8186852709f41494f2b848a071218fc31f0b5d3ca62778b449dff0be418f8de09dd713b477f468f84fe1a3a2efc4551dd5019e2e58610804b00941a285df00cd2b1e0c98ac6902b064c32e860d102a1242793c0191bf53c9613780b8883b107475b455b88de15cc2ad45a784fa169a774cdb91dd231ea791c5270b553c861aa8ec4863f16e4190831f19aa16b278fc33706e13c761228c109e3715f42d745eb8bd616ba78cc99902ce2632019c139006604da78bc039006a04ea673c1e71c710aee2688ce7057533d624c8c3108f6362a665c511145f15fc2db85ac83f328bc66581f9098a12fc54441f9999607e45484cbb89de33d20fcc48b199607e2102c01903fe08141218d2a82eb16dc2ca83bd076a2f8409983cf081e157c2b18175173232ec74f4e5982ba18726fcc4f103ee0b641134ac78cba18345638490973314442d645158b6e09845cc434b9bf2371c642834b1cb1144e28a85129e2b0b8c37c4f1386c2103a788c57112c93c3e0b08b5c99a70b9c09b4adb8b16040c2e686a295970cbc1cf420d80c20f3c669420b841a2b6c565820b15a93c361a9842e9e171fec22387fc9d03055c7404f0990ea111c4394f07924612ec4944c25984a0a3a782c4fb093d3c0e27f84a698e70b946394dc985ca15842af80e3081e0a8c19f8dc887130e242074f0189e207dc2744e478036121c0fe8db1873630d266bc1b101ca0a8a64dcdb100352d8672380b51d520ee25a9c4ef09fa00125a6c07506c20eea356c4fd0d5928e627d81a91a0108461248cd6841f0b84191420d841a2d841078b52841b08441068b4c946f055464d4a2f945e28dc51c8a3e98a70e546294ead85023ab2779c3d1047a3bca77fc479093d181e05b8606847308e40e24efd8792118277dc0cd019e12aa258c4db1a4d12ae25584b10ad1314e2778c529df316ac2ae84e28c0f08f4303400d801a013a66eccdd040d3bde65c817486f30f541bc4ef588fe32e2779c0af012509561988254813f027c0234ded8b6e37b2778c3cf02e93bbe16d813c8a9716dc0498c7b169e0f242a54eed89ee09a46af4eeb87fe1cca774c5b71d9d3b6e45a884b032625c26e2c15102e1339605886288a1b150c2864bbd87ee37123bac1e70edb094430d431d89f20c723a7c4f90e9d1d865bd8bbd16e91d6e02d805f19c91d3e1af8db480ff062468040138026016c02e8ec7026a10346da4013988a) (ReplayFast.packedGroup 6 0x4f40ed83d5016614a459c452f81963aca15fc2e501c60ba471683031eae020c0488249048a090411d81f907d224a42be8acd12460304259840f0b1e31cc1508a3108da0cfc6af864b014e06240858ec10a5e125432d8bf91d723d5415f452f9466273c51287f102ce14ba760cec113413d5e17280e31c5a0c0c04182e9014e05c46aa813d081e0ea42178741149617ec3978d97031211b47ab8ba71ac53d5e51a89cf144a2c443f84f1f9b423c7a477c8f517fe23ba7aac1e710891b2676e86c89ea7064c43d4e2d82aa38b25a0c44d1681286e2238a1a9ba3374460bc26f182d3cee1c78f3a993f16dc64f4f4f89d630da7a6c5b50e053a7e55f8ced067e062474f4f49890a100262dcc2918b506060c08da89e8f39dc4a8826311d53d1612086a89e830b9464f4f3d8216328a05fc46f0ae602fa79cc8150d013cde3cb82511c8e3b243df4f3588e23cce0f382ba8bc301e45ae8cef1c36178409d4f0786123c0e0f1824d06b93be627f83409de70b84650455b8c2a156a774c5b7171931ee2db8c7a9dcb0b847554ec985d607b2761c4ef1a153b064cd84c1133d3af627e8079044d3a8e4ea84c113ad3a7e6778e1b19ae02dc6ca46ab89d614442db85451256150c77c84e30d5615743544e9584d224aa746c57d0a3a382468540a9962a02a413b478987f21e22742c6811cc9391e3d581930fe1047e3c3811f1c8d3a0627881f70c9231b2734cc290ad1399e28e8e8c95a313bc5684e6383c63c0a495c4eb125538a628e8acc877b13bc5c4439389e21652136c47f0a3a13942c78acc84bb331409e417589f20ef206cc0df01b103d627b8079044e335c12e826d16ba04ec59c83e10d5a0e541c980f51bae05d207ac01503e63312061c0c301e9382e2398ec89bff130476e4c998b7e32626fec18919ad37be2dc8b8c9acb35941514d6b81c635aa6f4cc9f000936362808e6499cb12ec6724d6b98e635962b3840e9aa313ec5c54d4d834a31ca6a1c4111a37160c2174cf982ce11aa601c2eb18062dd2672c56d0a02330266dc0d31af133661268cd785ce01e427e8228949b11bc526849099ab038c172840f0ace0a82648c3d9197d31ee27b8de898f3140429b448f88de12d42474c6583fa0b4a625c03b1ccd30ee16a82f91c4a3bfa618cdcb092d2fee51684c315092fce6dc831e97a3138c27482431d792e967348308973f10746288d86973313e468d4b839bfe356a5a0cee91b7228ba59fc15d159928f64e384c3134128c65188a8f147a2a5a59cc05d1aa12b0e029805915852c1e5768b07060e2bf2203c407080a006a19dc56d06752cd6278848703ea1392199c2d903ee0cca04ec2e301392bde20380d095c7017c6a14adf8102023c1f44abd85aa0b32064c02f01912ab62d68cd50b5d2a0605b83e8925716dc75149298ace0fec1fe82f718e5248e2b085650965247603c84fd1b1524560fa81868bbb042c470444b87da112c2ee41a18b22164c13481a91a6a06842a3421f888e1eba0d0c5910b2606a46a68c990342087a485c2eb179923fe1758e8891e32fcc60248e19d0a0c2a467c0d31919087e1d7821e917706640d3801a90cf0bac75c43439b1a0d0a2f1c5551b36178a29acae31cae2bb2297c52f166a14c459f452f8a6a14bc59c483b88aa328c2bf85af02aa17aa3dbc51d19711c0e7948ba48e030b846fe46ff89fa3cf2354c5b717311a261718cd68ca70184779463f803a3b0229ec4eb1d3d14e61c68ce48a1313b4618444d8afe2fea1c4c4eb1d850e060298abc85db0b94433424f85b6312a0bac4f71875039e26180e682cb0b547054149887a3a02093c03917a1031e16d82e7150101a607080db089d00860108929018e049c49589150e06111c4858069159e248c25b84bf123a23c42798637069501a648a81271256052447f806916fa1a8c32a84471216008449485b7089211ac354817507f20f642c9843d1681052648a8cd90afe1a2447081271256008449485b700d2115456785af12460ba42b68c78818f2454093892b018e23fc2b78585088e242c34d865d004224a42db86a907f205d4095840f067e0d7c48e848f08de3d1c093892b0d1223841748069192222ea063c069024e24ac34488e115ee0084494857f0b6e3d4a034c9150d123d244704041849e142429c40218a5a049c495870300423c1c7148f33098215f448e847706b2398c0ce81af16f215a420780c7000a0a2a010c7b7004223fc093892b122a1a2447081670b161a8435185cb0caa109c47883db08d61124588853705d213fc62c40218082248c2be8127125615bc48a85850d4a18d434488e100d22454093892b0ade161434d80411246111c48586a10b96197434488e10e063ce45bb853d107609341738b8d00f2194c51c8229119e24740c48021092d01065c188cf024e24ac2b789150b0a1a9431a868911c20104034c3d907b623c41a98cef1e9e1eda020c68911c2049c495856f122a161435286350d46195435085cb0c7e1bfc5bb883b00f200841c088f106a633bc3db838d02ce2c440b28aad08d605241768adf089a01a2010c127125615bc48a85850d42172c34488e116ee20ec35286350d4619542e684110e020cfc677844712160fe4217838906f61edc069816716220594084846b02920bb4010844d00812e0e093892b0ade161435085cb0d36))) (q (q (ReplayFast.packedGroup 6 0x1fc40088e4718022ffc30587f317f2187461b82e909d61a440f387f48ea31d44008460f8a221512231c42f078b15fc22a85ae848b00442db875108c6211412283a785b637a2122c5b708c60f144eb824511ea28b44d0827d02ce0e9c307482f83ce39f21e2c5b708c610bc4178877107636bc1e248778b6e20ec09f482f8afe218c417887510a6059c223887710e521e61c78444908b00442db8703108a254a43bc4551946248c2d744359802079c3088d530cea10d462e4845939e28d4512899b02ce36223a8c5b716bd1bae27f865b9a7210ba32ccbcf0b59171e2be8c3a88a30fdc2e344098812037422846538afa11422fdc1e718b903460688f13003506c60ae8e070605067e171840f1aca0ff41fd81b1033e006a12ac2970356066c5bc8e0d01a209522f1c25b04ce024a229c083048e013c0ed43a79342275c175895686df15f428e85b2829b053407c401d82de05b45c98ae3023a3692008c01d00220d0e2dc8702862f11740494011803a2f2c00842bd84fa3a62124c5b9062e2ab2008c01d022610242298249003a004475f810b0226038c17080f301b6038406985b90b2a13bc6f78697085e02cc22a8c4f1a72045c58c836f0b5e0e3c1d184ff0ab20ba455d85c704f20d0c7608a31057a188c3128bb70cea30141a088ec86873c94329820b10a621ec132882e8023114c008425d9d9636e2008c01d0226048c2178ca301c605bc12480db05c216e42ca84ef081a004422e8b91076e2e546d08b428493007408982e10b7201bc097812900b6038c06d842f0afe004422f845d18ae36e42d6823d064500462bf801082270b842dc859509de003c089840f085e0ecc1d3857f027604f4627816f02da33142fd8569091205140498db91c2105162bf845d1e45044e17085b90b2a0fe41fe810f07663452087c25d027504162d78e230b5902ce5258ecf024100462dc8145021e38842ac8011051500760598f4d0166007408280051456111c3c48a20820b02cc00e8113139e275c75188631dba041446a41138166007400287890226358c26081050cb5044e51a87f110ee28941288167181615c44a941058b161a6c32e82811b9231cc0c48ba708da044c2b4401d816604144e789d71d46162c34d865d00f23a7c4e98df90666073c00e41058166041451f87f7095e23cc515816712aa07466cd857103123364605410581660d0c14686eb05b60ad46378079003a07441fa86ed0b4204120e8cd630982178c2c5824903121a8419f81c799ae172c032c65919dd007610484cb1bf20ccc73381f703a2071c0fc8b6515562d6c56e801d012a01923a6cda7178e062406985c28e730cfc5e986fc8dd728d44a9827b16f6366c2b88bdd0cf31a940c480d30c6a170a1a1c0b30cf212bc47a83430b161a6c32e80791d3e00846fc8e67031223ba33cc8ed095f0a046a640b3895e02cc2bc86790dd6275446a89cd115e218c0c9898d04fa1ce460084470c22272c301867507f2322c3a689d31d3214c623881e7042614c426846eb8cf212bc05985b50dd6267c47987f7145609f40b38b8d10f2064c30782eb12a91d363c3839b09de046c6148bd08dd719e425780b30dd61d3421486c9108a0fe43a8825103263b2418689510f7e18bc750484588521d3479b884504a2064c764813e908b21d4422820710e11d463a88874915f1b240594751908a21c410387968e9b23ac45787ab040e10a447346eb8b6a1f2c46189991e32111c4cb83f9171a214c0c98d1f061a18ba364c5b5171919e60598429084112be05980e305ca12bc32f8b4716260b940718c8b1a1e1fa465444af8af216d46c38e2d0bd510864cd89cf144a254c50787f1040f0bac0b384211e7d02ce05980130ea21d3470f8b130dd60b9c36440b38166081c50d84af17f6111c64b8a22895f1304515842f08aa111c51044ab87363b0a103c4ab145202cc10383f91ac62d1c1fc865b05ce197c069867887d309f447f42079452114c05984ab095e036c069840d085e115410383e8895f103c19f842f08aa358c21784550afe196c257824905ce11fc50f8568895712ac514c0b301c624a462a840e9437289421784551435287e32f842f02ae11542fd492382160ba44704679878a09944cb84471331196e2c5869b078a205478445c396ba19e466b43e99ac60f1476e826510a50f1671988ea840f0b9c03c8cef1c362b7c1e28bf707d22a0409c808319ae0d74090817b0bbe081a257cad7144e111c50e44ab933628d451989cf144a1fc4476858b02ce09f43528d670c6a062468f830f19b221da119c1c104650dbe5c386850b650cb628e8b868493162c34d865d157e28a42238a1e848b3d4c47a41df85ce3af2059c4530166044e1fb842e8167044c06d80e10166077c00d817f024e0ad4057c1dd015e07620efcda1066d044e05982b5081e10bc2bf8eb5022612ac2b281df0b220b9c2d585eb0b5e09240408a3704ee1f8401684af03b5077e217857f081e077c1b7832d1c5a0c0c12482450b850cb62d984af065912ae207842f0afe3ad415a81df09560cb60ee81d9006202be057804e83bf1f841b98c590122023c1814113856a05ec01e81b700360b9c27e8b5d00f22e6c09d8c4102263bec0b8826703bd0afe65b8eb281670afc17280e31252103c2178c59031a2d4462384af065a00dc01e80311896) (ReplayFast.packedGroup 6 0x35ac1768c728dbb0b9436e44818902100214ec189053a30c2152c87b05ed00ee0d5803b054917e649485f88d1f159c68786fc88132c4c06f834d19a9095612a83f18b82346a192c27f0d1e0fc40de42dd8ae2161435085cb133a2ddc1ed89ae84ab09542be82af1dc60b7418f85b9028a3bfc12e826f064a02b47718409050a0abc0f0836d05ed095600282548bf3343c06f425587ee15f458980e3081e0d3406f83f701c6103c19f82e50a5e2c4c06e858b0d3619743108255092e062437e8c7284ab038c2078b130dfa038c5898c7306620bdc12a887b021637643b4827f0bf11da64d78447134d1bf614180d91e261fa235bc283050a0a647898d0f003517e616088671341171618082ff1985170658989d0881315f41578ba3190206ac20444659ae6036220cc1c11371037623280dc83d709e4743893681bb004c06e81eb0982106425d897913a622dc246c42712ba15bc6ec83f906a60d9c645840f01a6036c5ee801b04f235ca20cc46503d6130406e89d306a6106440987b3088e341c7488808883303740f584c1097611944e989cf06a615c42c486a30b9a1a645dd8475088e1234077841901de15c420783eb082d123647d895f148511d62b885890d3224443b4876b14ee292413d8d9b1a0e009c1f7c0d5037908c666388ca837b185c0778bc5055a05cc11881bd0bf2170423a83ef0b8911964a880dc862309fc35b41eb83d6037444d846512ea261c4be8471084e24e44e988bd0b121a6c34c844706a639244b6893b000a2d4c16d86ed023a0fd403c8cef178604e418883e502e1119606e842701ba0d4c2b881eb0b121a8c2e6869917761a6c30689d3113611946838d9b17a6034c37e8c93091a37cc53c446583d615c43dc89171202111c077890d19261066069810308ca10624e9c01301ba274607189291cdd06d66838d9b01a6062468c41a381c635ac20781b50345273e21380dc937307cc0c3423384662de24c6c27f0581260e2dc82f91e3522be24c88ae92c725f425b898292bf324c0698d0692a715bc2b8895c927315bc2b88962846707cc119419f81c6067c1ad8349034a1be2111c45f0445248e2b8856d12f123566008da7126d23167668b73044107ae06e842701ba23540f548318042235c46288311a1a22c244fc4b70ffd12662b684989073158c71e8c8485db0d6c1a487e881bf037c0d5819b05d91d8601081931b36300449c435780ea0d5a06fc2e518860a9406f87e885db0b9406c87e90541068642181931289044e762836305d9037606e81130b0607e40d0855b835a37d206ec1a101ba00440d081130ec20b9425f84c509ea001470189791906156a3b0c2e309ee3bb40d2826916e6273c11444998ade15c44af40dd89ea0d7c5cc8e5f01ba126218cc2e70232093c09d8ba1026e01b418c8b49156906860d0889b0021068608984c5097e1d84010898d1172246c7018d7f03420b6c46f8839133a23323b0c4bf098e131408987611512226e1af89528ec3044c3b084bf098a0b9c70189790ae2162434d860d097e13144bc82691b3a335a3b0c01301d6001425f84c5022625e4773855b897e1314089889b150e26e44ce892284af28e400841a383462de2089ced5022600420e8c02103a220f20f4cd0710be00840e8c8e3133a23420b4ca8d12fa227c4de899d13f9044e76a88d5098e13142518a8d12fa156c08982091bde27f40b489bd1042059c0e884af123d05a65bd86a50c6a1a6430b857105d61d846c482a9061207a4117816904ad044e26288d5098e25f4546889f022627f44ce80051379044e46a84c7098a25f42b88583000a26f408980d301c62f7c48f49cf805a076a4e6c2b5005a07824d0c86913f6079c4c848ef849a13fc477499d83ce1d821bcc379187216aa01ac035007204f24cdc1e711a126364c684bb1c55263647984bf124922be79088af1731255e1af850892a713e45cc8ec501b612624a8c01309f20d2e5cc80db069521d60d7819d003512665f480130932158c2ae8874927f080411b8d4887c30f9c1f08092926309c464c492393f212fc4e741eb9d4a07aa461c8c30115115e1ff84568407080c27348ff96f215a247ac5931b5923be2c98bb891db0b9c11348eb89660f4c70b48d580262112461c4ff099e0e3c0f548af831237521a3c347076921ee08d8af690ef14a4293809290eb049c20748639d26111c0698e8b13cd214e06d8e0c8ea3034c74542938312034c149455b944a131c53c414181f60502287c50f191114861ce84e28a3f2c4c494442185ce3122122c16119a504fe28f85210125004612285790e1e108409f8245002214340024421802237b409fc751002209142bc8429084204fc6228b4f074e09cc2a5c4f50a95098e1758f3483630bac799413f9cee14342148263036204fc4e489cb11aa274449f886307da09f42ad8da8827f10a44298447027e282c10387ec90a721d45138a19141a11bc1f68f4683632b3c0d8861c84c726344618999126226544ce87cb10a6064c13d847102ce03bc6d486d104c6184c19f83eb1d2d1d4677480108a9715e42db85150a96153a1d3c45b1b0e0554698427584ea2f02122c2451dce0042122c3a7048a1fe21d3c751002216dc1d38ded0021152e1f3854a908b13d461b47f188de3cc23a8c751048a00443e587f11dd21e5a3f8c7ab0d66)) (q (ReplayFast.packedGroup 6 0x2dd46eb88ca81f315c407c41a1884e000a089c45f062d005606e8003084e0fdc2b885850d36183432e8c8b002a06240cc8ced11ba1cfc089401585ce03742c2869b0ce2160c66b8197049a004400a89fd197e0f6c4f8419784d213dc4e682288227360c46a80d3031a256a07ac26909ee075a074c1b309f6044a013c97d109a36344bc4015912e11c40de8cc88007000c00a80271a36156c45780e8804f005407a897b00062604013849901ba161435286350d3619740cf81970041067e0f2893a832f25cc3e2816712f6102c187824d01ba37f465640f587e2009c00a8d1b0006126406e85850d36183434c819f032e001407a80e8833f126406e88b70f8625e44b88b1106720ba422389671d3a341472981ea832f000c24c80dd01f30ab42c24027802a000c24c80dd0b0a1a6c32e89471292251419c8abf1102161434d865d128a33b40c48abf0ce222b422881a0802b346c001849901ba161435286350d32185c34d86210b06009c1ac855b1c320ad400281b5004220c400a860901d6074200ac0210f5220b446080ef03ce2c0c00a8b64804f346c2e0802701f203740018d1b032e001424c85850d3619c434c87511162067c46e89f110c626420cfc473055e20b44608ce71186238a0cbc49905ce387c0cf83530b0a065c46e85d513f1065e2c2869b0ce219740cb40f9804e346c001849901ba161434d860d13f603e4002886b06a624ec3b040f98e86166406e858305ce067c19282b51605009e68d8003093203742c2869b0c4219742c18475004e001439c85c1056a20741a98473000a1a6430b869b0c42037407c85f5194a232444e844701ee3adc31b88c68e73037439c8abf1106220619f893a8e73220468689a4804f11d468d800309320b9c70f819f06a6009c39c489d81de2c0a013c0dd004d175623980f8804f161434d86710cba009c23980f911ae1ecc6ed89111926059c2ea40278b0a1a6c338865d0d32009c0cbcced08e2065a39cc35301ba161434d86710cba037439c847301f2235c47d44759a36000c24c80dd0b0a1a9431a869b0c42183447f800506a624ec010840b1b4e11d444e493b8a3e303a49cc2eb162123fe68d8003093203742c286a50c6a1a6c30682e71c3e1bf40cfc2e7033d235e0cb8cec88a30cfc228447b86be13ec0d48f051c3a390c23d80e11b1d22c6239869b0c42235c44180f906be2772441c0dd000a0abc418487b9b4e1adc5e3481d81ba161434c86170d36188439c8027000a0abc2fa8ca51199009e36a881d004e246a3a8c6d511be1f9401389de8e7323f41578a5084430cec7818ce483af08841148b7303ad1bf63a680208dcb2c4c0718d4d05da027235bc18919b503e634d860d0d322f4c6db40279b36009c683401581ee03e400a808d040117560698f508aef159c37e427589ea09d212ec2f904b912c61e78ef68213158c08441a39626068a246c0b51b89113e02a8ac2867b01bc5b042ab8aee0aaa088c4f919e9042619e84b0808b15b402240eb8e9e03aa076ce251c95010e2b98e0a8007346c54c80e51a36000c07480dd0b161a6434d804301da001407a871f091903d632e8edd08e22afc4238841067e15bc72440ed85ce387c1f7848c8087039468d800301d2160c15a80dd06f6162c352863512921f144bd896101aa25cc0b38555088e0624021844e81d3160c15a80dd06f6008471b88ad11621e9445a8167088e22cc1fc8043081e0cfc1ac8cc9116d010e59d858b0d461734069812f02462b6c0848add165203a4076863f0baa0442001cd1b1532000c35b80dd01ca160c15a858b0d421a6c32e8d1b0006010c1738d071b36034c0c480f48087008402186b7800a23fa021c2e7064a2c0c01587b301de23ea015c26909ee33b471f818909fe07841c68548800700ac2b88d1b01ba162c35286350d36188434c84a31a0e366c06981890d6e0abc02183530b86324c00280031a1a1da235bcd9b0312341c06980e50b060ad406e858b0d4a18d434d8621089e0014205889d13f611d660189ba881703742c586990c2e3b74205886a889f0b9c1928b030b861662192ceaf0a5d00ae07280210ae203742c586a50c6a1a6430b869b0ce2188432e84a3089e11c455f8ced18ce11d401580051062074430486e50f520c9446046098bea32944158ea1119117d63c88d0d0f4d113e0728d1b11ba376c3a8844e88eb008406e83ef8b160ab634d86710cba11c455f8ced037b0cfc0cbc18908a1035606e897b1dba213a052c2e70b8601e40c481a7033204ec46a81191935010e39e87e313ba009e013861704f6010c1f740038f3e220401386990c2e09ec021869b0ce2035407781bd055a000c63e80a50bea065a228cc1903bd113e07280dd094622dc3d988fb1ea2059c23a440b8f4200144278883194a2172157c58b0d36183432e84710e722afa12ac0e316260abc2fc423389fa01c468e417d849a3242072c255034a05f47568281192a0b8c39780e50466194a176c5670d6d05f612a82ed0b0613f43ad817d013a329c07287e906da10ba0bec4fd0eb60b8c0d2872f02fa15f42058d6501ca0a6422784511e4e0c72205c2e30e5e0d341b087e91a5e102c78a417d834a05f40e58608863b15f443d42ed84aa06941764255863a0952494c52717e500fe03a803e91ff1874765884490f7113c47f42ed9626) (ReplayFast.packedGroup 6 0xa14141856505ca003c23a839b006d0c960e08f2c806300c420742ad864a0ab454d403785ca11ac01b810e84ef2c5413b40cb819610746984485937e079c450447b9b2a0eea203c651080e1102205c1a508d508e623784a519561242102c485040a102a0eec1e10472077223ac4ef186a0914271446b85021fa4102845686e70dcc5a88c9d0122080a22bc56508161fa2228c48508170e6461a43f1888e1e6a1f7c3db08d50e4645084c311510df651e89be8673103417682a286530ea411284e11b090c9629a810101fe2b8214ec29d153d0c5e275854e85bb11fc5de42b1993a0ed2157c3d51aed0ab672b8a9e853b2c2c1be8b08851713bc1dd4245848607fa11bc4e509ce0184614422d955e2aa42668ab282e707246fd402382e6008c1164233888e203a118ccb519a228ea115c23d0a5508860778b05160214cc57d41eb8af60ac42c641e986ca038464941e58e9e0d7c41c41d799ae077c11b8cdc837b317473e832907860e420d9cc4f19460e5c08d801a83433c34649403d99ae0d7467786ad02ee017c01e832f1d52093c31b8d84833f2b3c28b88ea832f33cc41d41698312085a07cce910c8d03d60c48d7881d32f6c35b8d9a81cb15fc2db85ae81ab161434d860d10f502966d381891e4100ae0698bda804f0e5c222401599de27d43564003802a000c013802b01ca26042ad898701ba162c34d865d12f62204247406580ca335a015c0150006009c4c380dd12921f142c586a50c6a00ac4278d1f02ce25ca015c01500061f14052894901ba162c3528635035200aa052c949004203742c586a50c6a25ec06a8555031200ae07a8972804f03ac00a800312f63ba406a802101ca067c4c04003802a00ac07280dd0ab624ec19f80030dca162c34d86a10cba172c55f80271289000e00a80dd00563ba4002855b12760cfc001858b19f603e2015c0a500560054002800307ee068406e858b0d4a18d40cb80e902d21f0c4b88ea1109903a62c586a50c6a1a6c32e8ced01d23b6c3d288291d4222f20cbc8ad01d22512052c0eb00060fdc015800501ba02942c5869b0ce2197400a80f919da03a476d87a5105222ac58881e705d239f427f8a2e81f306f46ec40e98b161a6c32e8815157e210419f822a814b00ac00a88ad10860374002892f1dba09944a280d3173100ae1738e1f08f60b9c70f80dd002a00ac2c586a50c6a1a6c30683ef116e1f0c4b881671bb20c3c126807919ae029462680db117500ae001801501ba00ac06e894b0b161a6c32e8221084e251c74f8a39128900ae173858301d225142388583056a162c5d3869b0d42062432e802b032d005607c801501ba15c42c2869b0cba000c0d9828b036603e400a80dd0ae2161435286350d36188430680030042369c5e380d303d506ce07c801501ba15c42c2869b0c4206cc072855b01c6075c4338d89021609120d9c0f9002a03742b885850d4a18d434d860d0df905f62448d9681f3005400180f902fa27ec0f280dd0ae2161434d860d036600820bec86b01ba15c42c2869b0c1a00140f2876081f303e400a8a050ae207a40be855b13f505f60728a01034a03742c2869b0cba123c19f8cd702fa33ba0f4c0150042005400182e701ba15c42c2869b0c1a27cc0f489931802111c0c489eb19ae077c11984571632304a0f4c9f301ba15c42c2869b0c1a111c5e38f4313d503e6001801501ba15c42c2869b0cba03e40f48231051703741fb855b000a0a2c40f8a77127226ea145c93b1626038c1728c8b0bf20d3414e86f8846307a400a81e581ca28042ad893b03ca27ea0f4c0f901ba15c400a85850d4a18d434d86210c1a000c010827b178e0a3c06981e903d700140f58da9180632344dd41eb912a1e84485885c83d300844358da901d627ea07ccc7b01f1075e49d84af067e26ec56b89c081f30b9c1348ce909ee03742b880150b0a1a6c30685830042369c0c48c3701f106ce4678bc6834300140d94015802a156c0d041d187b631e20d0c1a1002a001400181b387ee1d3c27c8c8d19160d7c06d8e43190a0a2c6cb41a1802a0b9c70f847a81d306a451c80e905ce03e613484f7118903d60b38cd9061d005600a80f516f61a6c310865d0dca039400180dd1276109c19f8005157e074423e8769133a0bac588889081eb0374001857101ca109c2c2869b0cba24ec19f8abf13e2111c23e89e6802b005400180f5034203742b885850d4a18d434d862101f2001400881b303a31e7c68687d2836703740d988590ed20b740b481bd8b6e20ea0d9c99d05d62f3444840f987ee03742b885850d36188432e8abf055e001419f85f5081e034c07c88351a1a232207cc0dd0ae2161435286350d3618340b384471b120c3c463882b04a220ec2db81e881eb03742b885850d36188407a88dd10d227c400284471322279c79e87c081eb03742b885850d36197455f833f07ee19c43068005081e034c5e3882d11b6230422381e711b231741c78c4e802b00540d0800305ce03742b885850d4a18d435186550d36183407c80f5037a004470f81d103661eca0e8c2e71c3e06cc48f891107b6059c67c8d89089208c46ed41bd89fa0b9c1348ce9186d03d607c82e70ae2161435286350d3618342c182b501ea387c0d9891b0442247a0d9cbc701a6029207ac5710b0a1a6c310826901ea0d740c481e319ee))))) (q (q (q (ReplayFast.packedGroup 6 0x16b427f85270902330412f81571c62072c09b803301a601a42c582810d3609e430686710a5e0a4442f899b1cf9007e2dc870305c21a1c059832317620c840038bfd05ca160c24c8107011a023c32c852b1c62072c0ea855f0ac215742d88eb71916061c0ab858b01a204e434d80d301b60ec41d5865d0a5e006c217822d0ee22afc193837b003e0d1431d85d7008e027c04d8b3c820f0b842dc83230a46305a059c5b90e060b8434382fb05fa041c24b814504ba315c2c5806f0d3604f433880d301b602cc6278d39071e13fc1a080210a5e20542b8884e892f0fdc21382e505fa0bec170847d092e0ecc60444978b723d6462b4107820e15f42dc8703020e160c17e82e50a3e35541d9853504ba10bc026c04d092d0ece1d98dde8a3f0bf417d8c570a4e10261e98d76820f0b845fe858b0d3619742dc870305fa0ba4343854f187e041c06981371aaa372a083c46f09321a84334869b0a5e041c34c86170d36183442f88150a3e22f420489008a9f1a6430b869b0a9e1ed445c88fd1e7e23322a7c6210c1a2054289885a8a6b0b8409e8ebf01b63554090853388b23702297c021102a23c442e42158122083410a85b08a470f4c1ea85b08a4311642938acc8a3f19c440a80210f4e1ee467387b4816302c45f041ad9a5632e40fe801a827f04fc0d6449780de09bc1f280b8835b13bc65c84e317d606b2087c58b0ee21a6c010865d19fa125c069833f1926043a289cc051d4e39d2258c4b1049d139e5c08ac88923124429e446b895e004208fc4af000501de0c683f91e26047a038c4ef05b207dc6fc807700e2114402d8e1501da11ac2e281a5072a139a232cdf908ca01dc70a4481890238da258c1fd01d912be288808a892b3cec62e44818ade15c424088468927142c008445f9126212c43f845f110912060c9855088db16dc18b446598d62f645fa445f88de3b82229c4eb011a0904257432b865636da20cc4b7098214144b18daf1145105e275850e88133cfc468425f84de097c6f3809287ff0b9c2f0439188fe1eda13ac5bf04e90df62b184b082130f4408443138626374200ec3d7003903460c680d08693003c76643398afa24a2197c23d08a50c960078696863b368c6bb43198c9e20d215cc2b917ad0bde6d0854c85db158c643840e80130024070810e85cb16e45c442e39c2a006c206831885af07f44ad42a788aa396a152c511094d011634c8bbb0d4219a402282a7082d0a8e0ab8092853734d406e42998a9a386a14bc3e111e90a062b4818716f109b628e84a683d70f2c1e485b0835b0e5404941ab84da3aec1b741a58a4a148c049419b8b720bec708417d8ae209fc2e740df87361e1c22185630b3a32ea06cc51109d630bc271855d0921032e28480dc819316e418a8b930b5d003e0be81eb001e0a0464a817d0926120406481a50832036475640c982fa003c1408493090203247568325000903260078c9501be0a0416b817d05ee120c720400f854a10a4204817d054a003c1ff8cdf01920a64240846481930a94007845519be324c3a080cb065e0bb4151400f81c609540be82a5001e2b3c30e845f060613d428a400f854a003c0d282e30e5e2c4c0878073034a05f41b68f14801f095415283f702fa003c1728189033606b40d5829b0906074c14b80c9177a11b4589893b084e14bc18e833f0022278c19c84950cca18141a4841b18b20c0c041864b027a0ab40318a3106fa27841c8434987ee311a19cca911142115c4ff89bf0eda25fa172c2e516260ce449d42a582fa124c0f5c5b503d50a8e17282a5054500ee01d80c082fb39dc0be82811a9a05f4002834902f9133603783ba82fb0b9407185c11626147c2ad818d0d1e3c4c37c82f7034a124c0be837389de0dca249c5c1085d12462db821d1e8a12162db8511099a1aa222bc485151d100e1e885aa86b713a42718525199905f6201817c8447088c139429f883a17aa141c2eb10c108765c386850b5903263ed88270f461f1c3f58775104902764db82eb12ed00de1ad8c92805f3adc2d7400f84aa003c0d282e3000613c43ad802f0a3a00dc249829e805f003c17181a5006e0a7c14185650ac2027412a800309e21d6c24881dd005e032422b8399069a08741dd44918a2600de0078255000613c4171875b034a1cbc1768689185200dc0e58915092100de0078255000613c43ad82ed0d12069401b81f509230b8c5bf872f05da30a400d84911c5d144e12a800f000606940ec8b73006d138622d89da899b30442d5400f8ab6003a257c51309c9129611b805f1852148400d440b867e30fa0d9ccdf03650a8663c8bc918e900ee23f851d0afa2e1413684e51e3a3822007c2550006003c17280e30dba24ec58982a10076102a249cd2b0aed003e12a8003001e16dc7a0400f801e095400185830691003e12a80030b060b94071893b0a3e2c4c2e0852f031a0cfc007842f0672177c16e8d970312066c0fc846d01a2162c085869b0d4a19743108635092612946ec88671ba511d62be851d08e912963e98991137a26bc75088588693038c75681ab03360a0464a82551276256c1a48f49085d12462cb8d2a89070724060417587b205d220cc4830831122643c83408097012c01f447588fe32e45c284b288d70b340aa82d2864b325406c847f06490a1664e869509c500de2788d5e801f) (q (ReplayFast.packedGroup 6 0x27244a6847709461e1433685d70cd617dc128800f11ce06246d386110c0618e45b8821903a607240e7822f0c7e2a92190c94d04ae003c76b88e7031233dc28e80dc84af0cac12b8a15172e0e2212bc321142e003c473825710e20ce46ff8a0e868b062476b433986562e5c3aa432b801e239c1908a1701ba0cac67b894c866f122c008432b83123b5c00843218cee004204ec09d13ed0a06667854683ff15e42da841d0502361a0dbc01f0005031e0bb832b09d6031c28a81fe818f0cac5f582db02ee017c19083e1018e045478b81b68657001453a40c79c06031c495432189ea05dc083893e836f05dc00781b6842b1e241cd8e1b04290c663ae85651e01068e1ac81a2862f0fdc1a8836517050bee78f8370857f064c13e8471021635543e08dcd0c450a7e3d181e70fb50a4e06e85868503056414f414f829e05446c34277866e0de2125cbbf1e3a28ea0b5c53f02d508f64a6861b132908ae09e822b027508e656f8efd0bd500361bb8375010a00320a5c59117ca04ec0a58eb0807f038401f423790d239ec448422d976a1e8a115c14b1879088e75283c706fe0ed210ac4f908f23bac1cd835a840b161435085cb054107ae64682931dad010e25e8042818711e465d40b981860afa035c0e11896103a024c04900d602e201bc0e1006d07860c984b904710746645895a815724b425a89268087010c0e84091954e02440558bac8087199c021403f86c200fa0ecc65d158e370c5eb41c5846e13a41e8821081bf16dc28883170d5216ac0ae83e08013037c774800881bf00242db8deb0012037c00f800309de0f8c288858301b20e840d58c8b085e103c665857f01b63aec11b41ab8abe158c248414585b613bc6f1811b096104fe2778399068d046e277834d07320ed206fc583003e000c00480df012b025421741078b6e183a06fc009003e047a059c60d0c42144a04ac5b7062e144422685430445012e0fa81de80130254245800f001213140258010812b007c001848b0b0613bc0078009083211fc15a84c50022004c1a980b104ee051404a82db027e04541808d0b1e2e0e64713409588ea000a019c3990035009604a80248013007c019800300120e6c2778b8b169a1d0406f86490b3a046c0fa84a48013007c01982e71c3e01e400184ef016611fc6858e670a3a15f41cc8009166a006c5bc80db0bd902ce2c1801f006602cc15a842f07ee322c083818917fe15546ac410783be2dcc05740b38066012e1a9838519dd01160cc81a710a622ea019c01f000600cc622810e8067007c00184ef0b0602cc16d8e1f0066012c0228d0b07220e6416b80e106c23452022c48b003e160c00182db056a01141fb857f19160c940578b7302fe3cac22880ec8097007c00184ef05b6387c0258d0b07220e641c28de305ad012e00f858300060b6c70f82b5009606245ff8d5880970d4c08380e10095041e2778b4505b6041c2b183fd07f606b42cf84b0820f13bc1a980b1168a0b6c20780db185209dc0d685250b3e165c7028287038a0762019c01f0b06000c27780b305b6387c2c582b51dba15540c481ab020e342c1c8839905ae378c01981bf95be2fda083c2db1c3e0ad408383f70afe322c0578b7302fe11444ad41ab89de109c1a98107016211fc13b8145870e0782059c01f0b16000c23a80b3003e051400140b3803e000c21380b2830f106c0d54145840a0dca059c4750165043e27783f90f120e6c64587870e66046c6148cbb0b462f42022c01f0b161a9431a86a10b96041c76e8045120a2364349890c808b126400f844711b6245c45a891311f2063c23783ed0089041e18c869b0c1a197434c845f088e2124446888908de0cac24740b38d4a18d435085cb0d32007c0598edd020e2ffc46f89130d262492083c6a50c6a1a6c3108107088e22cc4638c0311b1041e35286350d36188446d80c9916a300c46440b38632117c22388890fe2215200fc00f003d02c61f28be0803f007c06e809f89de0b9204dc3f90a6502462778091072a080c277839507960ed200fcdef003d011e058804e806703846d9402796f239a200fc5b90e06001c245801f02de00cc01384270afe0fdc69b85af19160c941978112804f00cc00f85b90e06001c24080470afa16e43818007003e00cc24080470abe322c2ae856105c22ff4343858b0d3619c40b7816d0b063c3420780d301b6048c097852f021e062404f8093004e026c1c7834118ba13fc0f18e6b04960e5c0df801a813716e40b6816f013e103c091809b088a14e4735824703b5009e5d885e70456061c73580270035027e0f5821501370edc097840e808f0b842dc86870e06162c34d86710b0616bc2d6831f09fe0f5c06481a107f2034c09184890a5d00ce00f816f0b721c0c0038db91eb2007c0b785b90e06001c6dc82e1062a00cc2be8339081100ce2dc8703003e05b40b780071b720bec2c1842f06a63604019855f081e04bc1e683b68067007c0b682fb0b721c0c0038583085e36041a9816f1b72011c1db801f024a00ca023c20d080500ce2dc8703003e05bc0038db91d060f5400f82e50b721c0c1d582e10d0e162c34c869b0d0a0c545b58021102a3a3c22f401f85c216e43438bfd01660c8c00f857f1a6e3b3c11e8bcf0a4e097a00fc5b90e060b8434380b306462ec41268321000e2ff400f857d1e36) (ReplayFast.packedGroup 6 0x35b463a869b0d420e3c32e85cb18f20f64102835318421ffc3cc819319d90766216834f01ba15bc2c286a10b960764007821f088e14dc1ec83e50d361834213835307c2100c00280dd0b0a1a842e5869b0faa0a8427c83cc880709f45e98e931a060fee06981a110150f96213842d101a0d4c0d08cef05a6034c74987d687c30d4c67743d5801e087a0ecc42d084e03742b785850d360d3c22381d9074f0c1400141d9801e087c30681d90a02202c3f281a11bde0cac06982d3003e364a0ecc00f043e183406e880d0fce0e9c1fc81a11bde0cac0ec80d305a6364a1d3c7e71bde1e821a7ca9906a603742b785850d36003c10f83a7103e20541a787a0874f003c10f80dd0ade161435085cb0d321a6c1d383cd1d26392422380d308e2324c40443cd843e197406e87d319da20540c480650f250e9e002834f9bde000a102c359084e200c27c8a99040a200217ac35901950abe1e982ae843f087c3dd834f05e9087e21687ab043e0bd612b87b2843f087c261834f0f762f2c1d3834f0f7616d434382f505b61e9a17ac3a7079a1ed43d887a504fe11bc1a787bb0d5e10a43d6844b05e90f361a787bb0b6a3b4428e84ab18a610a42308b3f177d0e9e1a787bb0f5200843d287b1085a1eac36480050f221e9c7098d0d17f219fa1a7c1b7069e12ac3da8ad7067e0d1c1a7c7af088e1ec21a3caa707f2324c094878685eb1ebc364810e850313ac14084a684e70bd455e423f89ea116c28a829684030804707823e8333122c13981df06ba069c0cc8b6f002909ce1a3826d83e20052017cc51005d095e5f1835f0e9e0bb210ac02d0c5204d20dec19b04d9065648b81950e0e09cc5c6810f1c69065612b890d042a247c01080dd04e62e3441e870311a2079c23885830b162e9c34d81950cba19c455f882f037a13fc1bd865a842b085448b835f0196162c34d85ff0e0e0bb43c2818915b220f4010800511a2079c223890d042e324c03180db069e21d2139c5b90006002448f821586be08544868257888e245a10fc7b9043e1eec00487b30656087c12b87ba843f1e9410f84f50d5e15e461b87b51256008438787a91e9a1b2465087a7070e1e4210fc27104ae087c3dd425789ea002400187b3020e095c355421f8f6213d435785b702d6151428c8273074e087a136c47709da09b4666849a86ef0b9c03c837703bd02ae28280aa878f32946718d0c877f2bc455180ff1659035e2dc8d3c817b035c2f480bc873f10c41cf439b8b76174a1cac059077e190a1c4c801113e20121c3c27f03ce11cc30d88ef03610d161a28d9a86ff084c6788600841b08342ec86ac86ef04ec0f18c6886eb09f42c582650cf2359a1b9cd3308d2301a1b8cc050c162fe413e82e703be335c0f1824d0582355c085816118910d96175836285a71e24002429d83120a6a14bc273052d07460018a0713120bac4e2417582ea270c0e882d30009074614e8a7f02ea07444e142d394fe05d44e184470f1229b20e8c2db0f1601e42238a6d023a0fe41fa8c4d05a607cc0e8417582ea0a74501898505d6003c493836386c6034c602860b0c1a2fe43168f070d210d8e03c82e716ba04ec0b085dc82eb003c493829d140622940ba8a8b08660d8c54a82511d9226121b1c00f124e05d454584331802182c5fc88a5056e0a74501898516ea34340f18a930a7a13ac2ae8515090905d60ba80eb152905d6452829d140609441af800f124e1e2c44d82ed0f0a062460086110c06172c10c8b7700c605d200ac4fd1b020d5c00a429d9bde0a7213acb410a2209d214eca7f0f16111c536810f04aa29fc2238a6d130a2a4c00289c3053a0cac545429d914a079c493827b07f211c42198dcd0c4619cc24a831081ef03bc006c37b001a0dfc1ba83c7002e03dc14e435b86b20bb424e4351800a0c0a19cc8db122e094441a42779c4209da055c0ab1241080e277820285270b7c14941c98afe35da074c0e9147e0ce400880dd1a6a06244aa85710b121a6c3068da703910ce619b801101d228fc19c8d3500050d1e0fe81f300090ce6074800f11e628fc0c48cf712a90cde008832b8b7219f216fc3631dd6393a149c4f9190a3954127423d9aea30120b9c4770af605ca074c0e9133e16d40e7cdf7002103a6515857912aa1c3c3fb89d5040e10a407441c9801e23ca074c1cf129a08f44e48337141e072450885750526265416f887101d228541958a171a4a13fc2888a1301ba11cc0f38c60865708f45e589c881d308f44e480e91796285a074c1c9142215d413d8337141e12ec07442df847a27242dc8337141e0b7c5ea4293847a272416a85b9066e30b4507423d847a0a4c438432183ce19bc602423d8642284c1048337141e08f40e48a1108e60c143a4894d000609ec50b86b509fe06c40028994847b0c845098337141e07245088a15052621c41288ce5142e16d46fb829310e20c84509899503ce08f2149c3210392284419c86150d4a0cac50b856d05250ce619b8a0f09f60c841828339132a000c2e88a1686730cdc50781a919b63012195c337141e13ec2da8b8a847b2854128823c86430cdc4ab8a0e84af0e84284422f902a3a120e7c00f11cd07260088321142e28e44388d11142a2534245825709fe128c007871b11ce27240e484c91cca1a0430683451b4d072651c88711a2228541908a170e36))) (q (ReplayFast.packedGroup 6 0x37ac0644041922624446cf86a50c6a1a842e58ad7067e12dc2b686f50dee245c0c780411cca2ddc68f850707b201f4050864509de0f741bd82b0838f06f4489856d106a071c23c84ed0f0a0b940c488db018e245c25d82058b0e1a6c35085ff0b9607fe5b88e631cc9031e06382a4838f06f448988350042001405281e70676245c6bf8002837b3b54004891081af14742be80d70379066617085b90e020c8c0a88876828f1ad428d8579169e16d427c8595052e08fc2f78dc7022e101a006c4bd001900a60c9847104fa079c6008d530da2184430580290c0619d45fc8d410426134426a8691013208d41e1814717dd05363f081039b423d22079c82f0d3e29f2052c0d5014a39440e340a581aa03cc05289ae81e7003c46481b7029a26da052c0f3126a003c46480d50ae203742c3869b0c1a0292079c42d136d035607989b7038e266400788c9126a15c408189b1097e0352081c00f068a2322079c1c71daa03cc4da8429020503ce0e385bb09e610a45f480f30331071e0e389b7001226ba0e3c9af001e23240a6c14d03331f4412b89af136210a421689990972268c49a80f71331053649a8639085a26640cc814d0312120c65889b283330dec2bd84c3136a10a40b9c71b159e187428b8f1d11d5053638d87d1126a16d40ff84291346003c07788c915e6064c5c68856820724d42168999134626c425e80f70fa103ce2e981731a0102fe428828310dd027625d84bf01d10096216800f0346071c04e8a5f121e29cc012816102ce27bc2dc82e105ca13f4081832b0e061a1c447861114ce26b453880bf0c0619d40a640bf885a243c0c4819301e6299a012c42d013a003c4878025111e02fc0e38a730206184430686030cea18b468f89ef0b720cac170870314ce1a1c4d68a71029b14c415e4103885a003c487888f017e369c4b740bf8312064c7908a66804b10b40e3809d14e6109c52381a306a637bc4f780bf02060b645238767001e0dec56c8cef00f22474533838d002e0c9c0cc8c49029a25bc15a80ef156e2bfc0128a9c820710b42138a4714be040c0d140bf9bde27bc52f80bf020708b44d640bf801e243c733807112de05d40c4827b16c618ac533409d817e37bc22380bf053e071c216800f1232109c52781a3013a0d4c6778bf7011a0ffc06982050c26173408180ef12ed08160078919178e25da05fc29f038e10b40078d7d017e111c542889913ee347c316860d040a25da05fc5b9085a003c6be81c7088e1c0c05f429f885a003c6be8447053d03ce1ac84a1093a164c07982ec853f05840e3809c828b069462d409d885a1de4007814505ce37bc56c8b5d189227dc53d80db033226dc04e8362833304540cc4145885a1de45428899017e001438185b913ee09441198a7b03260a7c1c28144853f0ba40f689768467394400240bf885a2a1405f82571bc902fe21689b704fa22642138a4f07da064c05f8175046611d45414233832610d20e3c42d084e08cc14f82a1149e0fb40e389768543111c119429f801e35f2119c42d0b6e37ac0d1842714be291c65789ad13de08b6103896e840b10b43bc8da71b5206241ad8a7a838f109c2168a4f09ea0f8c60a8bfd186e29fc17381c711320fcc53d41a383463ba4051842d1036391421680a30346003c35e81c710460fe45fe859305b61384102835307c62eac41241a3814610b435e83530346208c1768cbc834710b40d18353001e028c40d8e45068e209422d822d000a0812116c45b05ce386c6778def00f210f45fb8138840b087c3ed827d08e20fe424587a3053e08b415f8dcd088a19cc33141a3814610b40d18825040a31fc4084205885a028c0ecc4471035068e21680a31036068c1c787411c89068e21684270146206c0d1844710221bb40d080d303b1068e21680a3104e1c940ba857d001e087c0d18a9905d2208c1a08c5d09fe35dc3f582050fb60d8c14f4205885a028c40d86ed1c890766007821f0ede1f6a0d1c72502ea15f454c85b31df2208a051c20501460764004882105ea0d6435d81a305da087c3c281891752324c1194205840a0bd406e837b08d508161ea8ee70012000c2c582050d361a943e187e30c4218d467b85b71dd237ac3cf8c030fa50766051881903b208140048812840b11e473641d9814620640db88130d72071e279834a8147109c0e387fd16fa1a842e581d901ba205c0518c7518f20f6410281b7102508161c78bae83b3071c2138e511026028c26087fd16fa1a6c2738189001e087c40a87f10f3a01c43e841c783b208140e38e51001e345c10f855519ee1f0a0e3c42d040a076421381891a6a071c2c58b7d0711071e0c481c703b234d41a983471b21071e0c48353085a003c0ec821f040a109c15081c710021f54749844707f5071e0ec800f0542130410f869b102a1fc43c981c70d410a86260800f043e1a6c40a801f054201c43ca42a18982003c10f869b102a0a841a383f0854313045fa824d06e5081600781d91ca20a84102847f084e14742be8009096606e410f856f0b0a1a6430b834f05d239343e1434f9d1a0dbc0a484470bb62022150c20503b2130417a87c3001e030410f81b907062df434d86990c1a185c72682e906de11245e98412840b076421384ab1e15076621381d9040a200454c81b70ffd081621381d9001e087c40180dd0ada) (q (ReplayFast.packedGroup 6 0x741b2874680f70074000874700aa015c03d87370c36354c128818903261e3c3c08e611a6a1b543c683871c0501ee10480010eee001422387890ec9000600e8f4d0d92014402a8057001e15e42da80011c7601ec05c8d87147604240928b230be60bdc1088b0d0152366469340a98702015402b84d70a220e940548b211636119c39d86cf04a21dca092c4df043902e603d80010d9216d42bc80b9025a2efc092805700aa2c741c084d70d52136c09883a501522c345908b1b060e11a439d412587023bc4092412d80f61b2400080b9070216a41be85b5024b0eac1d485950266103a05cce3b0b6a15e410e84df177e057475d84390846118203dc00100f610a40a4407b9b0e34a40aa8302800315e4364807b0002016402b81bd02ee060c0968129024a05542148d55081e02e475d83af15f22b9c0a08b32830705dc36485b50af2015402c8057163e0874120820300b2015402b8b1f0d9205dc129818503060cb42da857904ed05de36481bd0b6a15e4007805500b2015c5df81f5163e2cac10e824509b213743548177026202a458b8b0f164a0c1c36286e7032635bc39e41f5977e361c36481bd0b6a01ec000805900ae04b4094812502ae2d1c2ca84d915ce2ccc214840f01720ebc57c814196ce11a40a041bd8b6a15e402c805300ae2b4c227821d037a361c5df8b4709b213745e841bd80a6016402b8ad31966113a0bdc75d03ee0a2416883010289053600786e68207219c36f401d820600740a684470ec905360078447029905ce3bd8d44829b1bc402a8057029a1cac6a28d530c4618940c48bb70cea301406982e11d5635e43af8c670eb105362de8702828f003c384401d9796003c384801d0e6e3514312860300a6015c19587811a8237bc36d401d8b720b5417c843b054e04742818c5f0e42138416885ad15c6007426f826a82072f2c3bb40cd837a10ba014c0290641029e10f8c050121012e03c847b19dd011617381b309e20b94022804b00f208aa025c04b05ce06cc27882e51c3e09bc081857f07ee038406d8129028e049c0fa88ec80970b9c0d984f105ca387c13781030afe0fdc03580a701b6051c093804a814f15fc00780a70cbe38b41b7814d0b65011617381b309e20b9470f826f020615fc1fb85df19ae322c03c817b008a006c206813b019a05cc6cb4103801e040a137c1b309e20b940d981f709e215fc21382e707ee01c42288c9f02f636fc670895a836715fc1fb826f19e6322c0eb817b036509be77484271bde09bc5a481bf09fa01e41dc8acb19dd09be137827304ea3ba42bf842707ee2b7c5ae842106ba335c06d812702420d34165829884eb3ba42138273016e13f403c8b5d081a11ea139cb5d081a33ba137c2e71bde387a114c4f7171d073e6068228831f006c70a8ed880670184019417387ee103c17380790c822d7464d89e317ee30f40c783b8828f387c00d40ad8b7209bc380404f857236a2018cbf1015a00c4027412b829e3ac207cce51000503b608c84511e5230a427780ed0b3e139206fc8150c5a1a043494091814a00ac09587d70a1a04ac3eb802b0b6a05cc06f812b0fae1f643c980f907b6051c0158ee50f92384c22386830f9e18f4574809081bf1f6406f87d502561f5c01581471dca394436487c9001e1f4c3c9821f04a2064c526417385ce0e4a06fc12b0fae00ac28e871b01bd04ae0b9812b0fa905ce0b982570fa505ce015814702e61f64364879304e6197434081cf04e909ce676800f0326087a0e7c1470056384c38d87c882e71ac4422412b839e128c015812b0f9a10ac23e412b850205cc2028017003200ac3588397088a326c216812b01f23284139428187f2322a139c0430fb105ce01585790822128c2da8378828f00ac358800f043e05cc3e9842d01f20a043ea84bd0fb210a405287bd0f9a09ec13987d708e6112c0a387ce850305cc76a87d282e700ac0b987d9098609d621680f882e700ac214827501f212e43ea857b02e509d6216802a84e71434015424b801e0ad2015c7db005600243e940a38ae208fa015c7db001e087c3de827b0ae20d7c01580a2847f2edc34e8da7053a161a0f4c1a3085d073e22387ce81f303e400841a983121e1207cc0f90fea11e435987ef088e1e143f681a9021d03e607c84cb0d66003c10f801103d21f743df827b039e03a435a8e0115b213fc3f9879708e606c400287ca839f07a43ee80f9002216d43df800f043e08fc0c481a90f2e094476481cf0f9508fe6fa801083d32f2c07cc3d50022132c3fc80dd01f21fb422387ee81f307a40f2835f01f21e12051c35f01463452064c241019108b634682d2838f2fb413941bd8a8609d2026c16f009902260448452820f13ac08341b7832a24b20c7c4fd0651017e02f82d681f3062407c402b819600aa03ec2811a69010603e89110082002448c40df84960302064c6a917b2037a020c6c9008101f656c8041808224644a180c9031e244c47c821f00fa245c25e80f7116901f602089190a1a01f20c7c07d008224642868041123201f428e8bbf05d216d4714871b11b60ce445a841b043e23e40778309055618ba064c0410852246203ec07d000a029203ec0210082246441a88b51796236c10f83c7085223e2020c1c7122206dc0de8913038e24446cf86a50c6a1a6c3108bff003e236c41a80410b6e) (ReplayFast.packedGroup 6 0x74393803f0d3601fc0008b7d0e2601441748cca80a3007401f872700fe01dc3168309049a24aa00ec001007e1a6c2b8858700fe014436a84bf00e211ac02a807f0c5601fc03d801d095e1b1a03dc07f001e041c1f186e8803b000401f869b0ae2161c00e829a80e3000401f869b00a21b546cf807f001e1dfc0ca8d4b1a6a1b6400ec18900390146000803f00aa186403f805100e2003c733851d0182065436c81b9038201ec726877f05d213b476b81af0eaa35c4127407180fe01447a74055800201dc02a870d007e1a6c2b885870c5a01fc038830905d202a439a85b70a22187403e86d51b3e1cc2054c00100ee0154386803f0d3615c42c3807f060a130425d87310daa28e401d407180fe01dc000824d12561cd412884c10d86352c3984055807e1a6c30c807f000201dc02b80710ae20aa430d85870372093402a800f1256030438284bb0da9015602b800100ee01c402a8d53031200fc2b8861b049a186415481b9060a160c1a44071807e1a6c000858b001e1b7c02b80551aa60624000829b029900fe00780a9031200fc05c807100fd02e6310807700aa042408140a9817201fc01f860d0c5602a205cc6210c1a01dc02a80c4807f003c06180b9007e17fc000812d018e1b6436984c10b0e15c436040c780ee014c02b8c710e0a064c3bf40c38bfe01fc23c87850312003c061860d0249031606288671a8a05a2062c0c50dc102e6063862100fe02e406b82db193d031e03f8479018e1e12054c0010012050201fc00f026604c401f85ff00ee014c02b86bf18e21c14000800901521bea099c131007e01fc00780411d0234fa098c03f0c4201dc02a800f0207040c370403f807e0a34084c62100fe04240c480b91a6a04ca084c6211a8a1834062cda70e1900fe306803f0312369c02cc257029900fe03f84ef00ee0c1402c8b4501c201d40a5803e80b30144306813100fe13bc02c8019002e34ac1cc834d004e0ed4256841f070a088a02cc10904f605cc028807f00b207f46c7405984f601fc028817700b2060c1c080c518521e140a6405980fe014402a805900ae2c7c61a80c51851060e03f83a91dd605360a6800082ef09ec0b9c0011af20536004871c8213042430685ff00fe014414880d31af205342b18b7903fa01fc03b800100a6015c00486d318e214f43bf414d8c1a01dc000829101a6014403f83050b06103c0a681fd003605cc1d4824b00aa016408c8b2682e7014403f81fd00360154029817302322b020b9c077060a00042c1824a829b183414880d3081e014403f814d07020b6c076414d80fe014402a805900ae0ea458f8c35023230a2098c56704f20a44069818d1e263852084c0770d4a18d4306807f00a207dc228846500fe01dc0c48295051e034c13c8c6b05d23c3c18540d7801e04ca03fc001074e01de03f8077029a000203bc001021201dc098801f0b0e131c06b801100022df42138752803b014c02b801c81af000403b81310b0e12ec36a8a3901ad04c60008571026205a600786de826300042b686d50ade15c42a981310212015402c805702d21c5c389870d13060be42248d37086e13fc28e80dd0c9a1c8a0b4cd450c462edc000856d0daa15bc2b88109003e1c4c0f5871c8263000403f8131029b1c9c03b8b7a8263000403b81311ada1b52098c13102120a9c0008109003e01dc76a814796fa1d4a098c109001e04c431382e482630004084801f00ee04c45bd871c826301fc0008ad9026215c406b87351a8a08fc31140d780ee0424000858701ba12ec06b86d48263015402b870d02e61adc6a9407f821201fc27985bf02620164029805715b224c46e38147029a080456a83a516d1053608482711255051e00084f301ba032c23c8417050901fe0008109003e04c403b80110e3a15c403f80dd097e13ac28786d48263142c084407f8b0e000203bc1090d3601dc03f8131001e18840a3801f0001051e6e7813282831c746d386fa8267351c37d41318002007c3bf407f801e01fc34d860d19fe1c1443d872680ff1a6c310860d00aa015c007807f1a8a263436f407f801e000402c80570e6a1b8438684f31b4e062476289310a2a34d414d8d2d07422da203bc69b0212000400f807700fe16e41048d3b173901fe338805900ae135471c8c7d0aae1b5427f8001003e188402a80570b7215f42d682e905f20b0c6a8873080ef000400f869b0ce2188402a805700ee38e463e86d509fe01fc38e86d3062216e42be8d3d0e6101fe33880571c721b5427c825500fe04b630685ff0186049609286c08187014c02b821680ef000400f869b0c1a17fc029805700ee1c8c3be86d7001e00845e386b7042d01de000801f00ee1b4c23c878501861b2c22386ce824b369c35f40c388f2030c6d88243199a16e4568407780ee003c09240778002007c34d85ff00a6015c10b8189025a04c434d85ff00ae014c10b81890c423514000801f0c1a014469a871d0e622f1c0698076826334d43ac412d888e34d43b541258002007c34d85ff00a6015c37d81691a6904260a687110002000c029805702121b1403d873d08f2028c30081a9042d042605c8ad90e7902e6004800081530b6c701407b80a6015c575401d984e369a000c0010e5200040a380010eee014403d86db003a1cdc223876500f21a34626811d01c2036c0c7401d8002)))) (q (q (ReplayFast.packedGroup 6 0x2c1c03d80ef11ed00be3cd884901ee21f2014c00d0a1a0194017814f01022f2c364801106f6003c0ae830102b228ec27f8071097211bc000879b1092215401480d3042a0ab2014c6c9001e20cc5e5886507d22212000c00100fe236474d89ea80030004459871512d600a4499407f80f60084463827f036101ee0c9831b1b4d01c648489e9135229a4444896904fa098a032ce59159d00be0aa81571b0d00ae2bc819e80470034532880f12da16d452e8429065637dc52289ed040e26aa006c6c900460034008802b09861e6c01787df04a22054117862d174900be0088429100e1fec38d880b00863b94406402387aa00362da800f001a008c21488f71846003c41982b305c2003c2bc8c3b118e1bcc2da831f05d222cc79f827f0c3218843438a7d0041008e006802b001e236400884c30b6a010402a8251171a20ca006c639056610a4011802b0022130c2da8579001a29044ec895904f600bc03280fd020a0ba4744400d8022008c01584c3001a00441ed802f01fe03bc4a0868b04a21b24424402f80220f6c2da8579005e0dec5858f4d04710036008802b06f627944b2800d1e9a1b2423a80d5110a0f1c52d400d92ca03bc0068a5880b3276407b8940804700ac00884c306f60acc02c802d0256074c0ea81cd08522e7c0328071004603bc4b281671281008e5798af515722bf401184a3001901c65768ac5165e2cc459b80ef037501962da84290af200441bd8a4113b20f6c0b3868b167a094411c8c6f10f9016615980110056130c1bd8429173e2a7c03280ef148201644ec406586f625944a0805987b6059c55881bf154100ae4078429148a00444b6805913da039c015405994ba081c7a689aa8057003c4868a5d04f616d45c68f4d111a26ac74c820714de3b944f640118056016412b80250021016603280591afe124a032c05901d2003c486801f12da29941aa81b480b3019402c800f01d624344d580e904fa2a641aa8a6b019615b45ed858701a61a6c30680f51801016602c82d90452016403286ff01d1016602c80658022047c0048a6480b3375c11980e8805700ac56c802b00b237bc038806513ce01ec0228a4280f72df434d86a50c1a18d43a6896680cb004426080710aaa06242c586a10b960d4c032407786ee187c2e1405980b20094511402b80b201dc03d802b144608cc03f4097984a2dc203fc059111e27bc128876300f601c4533819312de09ec6d48df11e5e184430682e905e20bbc0ba86030cea172c3168b710432347c0f1809700fe13fc28e853b14e211c42678469072901fe2be85ad0b1e070c002402b80ee01ec038807f0056026c07c8dff13ce000c4b384cb0a3a024425d8a60813737fc00184cb01f2279c4b38251012212ec530836b0182290c1b48ef50372078c04e82e9013631c46ae8b7c813b30cc726409b80c615f4746836f0b5a05245c9859102710246000857104a237fc3ab82b719ee17246848587198232fc0c5823505e2034c34d86a5078217fc31a8d1f02c202842f285fd03de31c40318eee805701c4296874b0022272c128809101ba027414d894f09da11e450e8189033a06bc0f6857d0a3a342c17485b31ae200ac5cb4091939609441b98a1880ff01c44398009110e0bd479081af033a062403f85870d36183414a80d30d9a0d64706407f8ae2212203dc05900e201ec048807f111e299c4d689ef03260944764896e81230164038807b00fe02446ff89e704a2026c4f3837314ad026e06e84bb00762982048c009110d01fe790818900fe223c4d689ef04a20dfc7288a7080ff0624048807f10a902460488e51131e094406e8373014902460c4807f9802185435282f50b1501ee03888731396265c128807b03123b244a7407d840a0dcc788407b80a6004203bc07100b20cdc195807b14ce01dc03e807f101101de06e84bb00ee298203fc96704f615c42dc8d090b0e034c34c86171776109c52180ef178a0ba42d78449082a0fac737407d8abe15ac2be896714c209ec25d8e7117b501ee00f896f04f6223c0c987670b7236a45b186110c1605d433a8bf90afa01dc53880f3135a0be42e38de102ca16b41eb81570626066203bc57d0b72147406085ad1dea0be45c2407180b2003c4878077065601c203bc00f00b2243c474807b11b201dc12888330dfe0024483407b801e130425d89071532242203bc059001e243c03b8571116501de000800f00b2243c2c386a50c6a32fc66083c111b21bbc18783090142050c11a84690c8501c600f890680b310b402bc257002101561ed81670d15014e16f81e50f0901462dc819b0a42024a01fc3c9054500ae2128d5a803b00740ec8810803b00fc00e802a807f00fc411800f043e323c0698c050c162fe4007821f06be0d1c0f488251946011408587c10f4500fe007821f003a024404d83f90d7a322c270803f0e821ccc6988637072e209415f801b0f460b9c27e80790bc6073a01fc45503d1007637683f50e0616847434001807e1a6c03f800100aa007402c85710b0e12ec26386d500a2014c7338a990d8d014e028801d0002016401f869b0ae2161c25d86d50982015403f8e670da5014600e800100b200fc34d85710b0e12ec36a84c709820144008836b028d01460008077007e016400e869b001e014c02b8c710c0215c42c384c700fe028c72886e8803b) (q (ReplayFast.packedGroup 6 0xee02b801f001e008c45b8059056e018400184bf007625e2030c057003e000c0078023116e016415b8971109a36ac4be81ab01b213ac38f858b04ca1a940698635081e30dc1d4892300c209341d0846c80c314441848c0b05d205846658c1d029204d202ccee912fa01842638375126d008e00f858300460164175842f008a08dc25440598046346c022889110b233cc005402d888e043c00040238ae2007c2c185890d36188410480031a360fdc2bf80531916008c2bf83f704960824008841d00b207e4057817f16e607740168b5680b3144469040539b7e0c92011c4ef0046150c670402387ee322c2ef857f004638847a48e69090e036c4ad80d10216219c3b4402387ee322c00884ef0afe159420d8285193a345414584e309d22f44094812f058a057c038401189de15fc1fb86a706da0b7470a81868017111c000c2570016008c008800113cd008e005842900b2015c77282570e363bcc000802314ae290c531804314c100a625e80568023095c02984cb0052002c00089670022221c52b8005134e0bac686861f1799014e005800100fe002c000825714c610a4014800b000216d45218a57040e3ca44d340298016000412b880880231b24005c00b0012004401480eb12cd0046014800b01d6019c0018543002201dc7a78a608023002c00884bf001200a400580670006327c16d85711dd203ac007890713ce221c4d3827d19ee0bac0be8bdb032219ec63b80fb017602f2014c0290016019c00140298052014c03b8a64805300a403bc009001500a603e80770016014c007806713ce241c04089a70052221c12889670ae20bac2e44081801e241c03389e70996002c02d88870122259a03ec07d001501de005807700fb131c00840778312014c007800b0012259c67b890680a7003c033800b00ee27b446c8053031225040418cf680ef02044b6808100162b64029818900ee2124005825100f9020e2638e5100ad02060058ad9001e15c4008805303120204263820519ee20ca040c00b00a606246cd890c80cf007c005406385b605b46bd400b80220dec005888f008a10ba005c01100c6375c539870314be0f6c2dc89ef001e163c487876704a2019c533889b06be0bb47098e730d16127c34082e902c206242ff860d18c6002a033c4c31e72058a031c00f121e00444d6827d00ce29cc2db80eb1dd213d4533888f05ca064c4f78c010c22182c30686610cea2fe43168e7f02ea15f403180f314e1019e007890f135a019c4478def13de0d944b7402980520dc2033c01100ce299c2618a5f001e243c4d6827d01be3a644f7809f14e1019e52f89ad001e243c008876715b2226c1af84f906560bb4447849f13de06247098067180101fe12b896680ef131c17a805680c70e442be84ef0d4e032430e400b85b604f409b8b5900c60464638821903c60624005829280e71e141af81af033a214c43a407189de069426f84cc80db0a1c6324061805e016e0fb82db09e2016c113833304ce069c036831900c205ea036c1f705b613c402d8227034e0ccc133805d00e1016e16d805b00da01cc0bd8071823204540a2405986f60042026c18903fd00c613d8096805f000c00fc32b005e16e400782e1003e00c4046808f05fa05b4026857d0d0e2ff429580590b62034c0ab8136809b003c00f803102da00bc170808f0102021c2ac8157009a04da018c00f003e027c01780dd0b0600c42af857f1bb2376c68480d31e9500c6007801f005e00c4026c0d300b100c62dc8def013e00140038071049200bc02682af012636e42d68105048e109c68983f700620d8419281da80e300bc6f7809f000a0b845778071026e048406783b305c901c6069800f003e00bc02ccdd91a0e376a026c2e102de1cb45d940498b5e0f5c2d6402f809211541a1832b001e027c06e801f12a6161434d860d009a058401780d3014e364c45b8f5111f50136024845b08b2097c2dc820f0092116412e84550b06013421740498b720ef46f785b917120d0c00f83f9087e0e5c299800700b2045c31b8583074613d41d58c1700e236e40268049039210ba038c5b9078a083c091802e80930d0c5c3832b001e16e429982e101ba020c380816f0a56169409e804901a6049c2c586530d3609e4105860d052220da02cc5b908820c74221855f07a216bc5d98db8805f160c0d0402b86a60eda014c0d300ed004e16d84b0801b153419883ba800310a400686c900262f2c28682610002361c0148350800300441bd800d1796004c01585b5001e1b242868edf02d613d42a28deb09fe01c425c846f000200ba015c39b03962b3c20d802a8027003c00986f300b2152c00640138022004c25c807f0d92026c0c98429005d026e3648011002612e4006850d0136222c65888488137004400984b9001a11bc02c807b0e32152a009c07f001e242400986c91112064c006850d12d232c4534407f80b2003456785170a9210a477e4013801a004c2a5805997961b240068011001e01942868029177e13fc02c84b9000a01c202cc00d00ca1434364800f00b2242453488891d3625a202cc00d00ca00a45df84ff0b6a3b3c3648011001e00bc02c88b312b215cc0f0405980221b2400680650b6a00a4767802f08de003c02c807b043d016600886c9001a01942da80291d9e00bc2378d8702b6053c5e5800f00b2) (ReplayFast.packedGroup 6 0x86c60f802e801b00fc0f981f1183e013c26584fd00f2335c01b80250afe003400c845d002e044a006c07909fa07cc60f82db084200d4165800d049d005e2ec833d0772005c1cf402599ae00dc0f88c1f009e132c0128019041a05440428d228033006401e4025884200942174019971a13f40f981f1183e004c05a805b004a0064025405b80260b6c16785610b6637740018ade806f13f40f981f1183e0b6c03182cf08423c5c144833d041a00da01fc35d05b60b342b082d1022a307c12d85e304ce00fc2d983d10c0e1ab201fc03f079e1ab2027c05b004100ee0ef800d117500de01b803b009e063a045c07d0be206da02ac09f00aa002a02bc3db00ad02262618056810310c40904001888a000203fc39d0001018e08e8000809f1014000402580ba0092017c003005d00fe02e803e805b013c1048041012200b2027c1b70082008403184ff0a02027c2be804f1aee111c0018c970001013e04181b7041202740408041009e000c02b807f1c25018e104809d004206dc04080630106013c732807f8d02353c03f406380820cac02780030016015c6b08e7c809f000c02b889b0986002a013c04f00dd004e6eb80128037111c03b4013802610a400d8013085a08c2009c013004212bc0668013004212bc04a80630026008406c81ab095e150c1f383a1085e15fc665848501121594243840f1916036c013406380263a5401040139dce004a028c19318021844305867517f209f407940138b6e004c03784470002000c0cb842e8027004c0318257014a006c04f852d011601dc03a80a100a1022e005808b011e002c23980a7000236f4045819303ce09f430086230ce63504109831114fa39f42fd8099021a0bcc12c40a7832609f41fc8dcd0c4619cc1888f3b0bf5022e0c08d0c80c7003c12b800b0026029400d809f08e6132c020807f00b20274041827f16ea06c4311862509fe195c33a8447011617ec5fe800100ae0e3c60d84b90815004e052800f0036027c04080690026095c005401380c611cc03d84b9002502962db8269014a054c02b40a5808a33aa051c27d04f6018a032c4550001006e30e8065003608ec1388dd70605006e27a85171da5002e005801a803b002c00e40a1801602fa04fc00b02e90276005886c8137002c0784097801628f2048c00b0e15023e0058744811b002c4fb408780162822041c00b11c9020600588d280ff002c45f407d801622a203bc00b113101d6005886e80e3002c542406f801625da034c00b10c1019e00589c680c7002c49e40618016262a02cc00b107d015625c80568043002c0108a0700b20152010c00b0b720b845418059138a003c010832b171a2ff400d88a7152e064c6008611088e172c001800100ae28c41ed86eb0a6d01660058dbb023a0014210800b000a37b454b870319e6295408e822d001626242dc8c2b1a62116c2ce801d091a092c61e822080ab01640058a8301d62a5c0018ad91136015c453825100aa007202cc00b138a003c010801b1506016422382e90002000c03085b7152e28c406f88a7036610ba030c00308c501660058a83001e0084028c02b0087002c2238001003a328c0b385dc8077110400040378c6e0002005c003001500ce1fc8000805f335c27e8c6d05b2077c0f9801919de02dc2a0804a80330d3400c4025822a046403c82e709fa0d740e7826c803f10fc000401b9bca00ac01289ff001e24842188cf308aa328c53d89bf0216007c17480e515220114450801d00363a8200fc01f11c100ae001842e804b003c6f7802505a626fa012ca7b0006015c7738a91056e0fe417089210f06043c2dc84e10a66097c5478457004a05bc380806f05d204f4069823c804b16e43c180511b7205d41e2804314a5006e53d80010036007e0b388228037006c0078920803718cc32a862d0c4229ec4df820904fa0fe4001805707de112469887330216115c160401986c20b8a00ac579001e0bea009c057000710b40014009888e0102001c2570346000c0158001084e004c00f800912a6162434c8617088e02944f88a49194a25c2009c02b0049000e015801301c6000a009c35316a602c46da8703081e06342b183fd002a383400c8079000a004c2cf81ac803336d416d813d1b16004c0fe81c4802b0d4c2078567031a2d4c05882db06ae01d46d983df1b1604ec08a8b3902e207ec0e3400386a62d4c6da802b01b6038400c801b000601e40028385027d000e1a98b531b6a00ac00c80e101b60eec0198111000a00bc00a806300060092017cb5305b62fac0ef8b6f04490066070835316a636d416d8019005e362c0fe80ed00d900be16d8079025201b4002402b805600bc1fc83531926311401b80db07ea194a017c03b00562a6401781a3001e15f41b383531926034c1fc8c45084e00dc06d84e100d2006c093865302fe075c13c84b309fe14a443b8d8100de0edc1c78059052220fc49088d310da22fc010890308e20aec1e382e9015a239202cc02f0c22182c33a861700b20d0422b84d280b300bc52a8989178a0ba405681d08057109c02c8ea5070a00aa02cc3f906a6324c0948445084e3a9201dc353068d008e1af874f05da01cc08d8d2b08a22b7c038400b84ae002400f8003004627c46a189dd001612ac23e4023801e008c45b805712e201644268dab12fa16dc01d8deb126d))) (q (q (ReplayFast.packedGroup 4 0x4c00e800100162b7c0df8017165a2a8c1df810117ce2b92003c01908522db4007800500160fdc022800119160b84009857f05ca16e4277821d0036003404d805900ee01a400382e9062a02cc340853709fe07242238064800f16e42bf84290002001c0018d37015a3b3c024832f0125006e0108b4b013a028c37140198852003c1258b55000210a4002800b008a005e006805900ee01a403a80a100850036009819300590026020802700ed0016646874f085237d401c80e303ca00040398da108010006000800d09de0012000c00d000a004c00782e50032070c68580011ca20cd45cb801700bd0006006800500020024006800b03c60014000801b0326111c038808d006201ba00dc00d000a006c0004019801a001417280010036003400282e50032004c012800b1ca2008a012c09f001a00140008013088e01c473c806e80030b6c70f806300660004036806b00fe256a00cc09f001a003c17282db1c3e00140098059036e01040418251005615fc00e8e5d02ce18b431885ff0b960064055842700ae1a2a00cc479062e109c77580290099005e1fb8c8a801b003427e8079171a166c00b805d02320b24163803a802f0b6c03c813b084213f4006830105fe0be400b8e1f005e036c04981790679005e210800d05f22d22006c03f001a) (ReplayFast.packedGroup 3 0x3c0db8061008a026c18686230002022403e800f036e11d404b802100a234342dc8086800f0114002800707ee15fc0294007801e0114214800500260034003800b000600040048057013606dc2d38066801b004c0038429000a002c00183f7067e344c0698c8b008a0034238846f0042004404f400d8116015c03b804100f601ba003c00f000e004c00682e500060eb41d883a31a26036c00b8d6917220f2c0e4401780062b7c214800107ee005a006c4290006001c1fb8013000200341d683b10746344c56f81bf01b6005e763808100ca007a006c3f71916001c001800d0716011a006c4290496000c0028007008a)) (q (ReplayFast.packedGroup 1 0x2600180010011001e29383d3000d001600a800480173d34002400984620012003ca3b000b00ac000c01308520014001800700aa1604005808907ee) (ReplayFast.packedGroup 0 0xb0012000c00080070009))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23923 : (runProg 6 (evenMask 217) (s23923,get4 s23923 0) p23923).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1.H3 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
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
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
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
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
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
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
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
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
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
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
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
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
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
  have Z3569 := (m.bitC 25 4 (by decide))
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
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4261 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4281 := (m.poolC true [25, 44] [2] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4337 := (m.poolC true [26, 44] [2] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4625 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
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
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h64 h76 h78 h84 h91 h99 h102 h106 h108 h112 h116 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u20 := (R u84 Z970 84)
  have u35 := (R u99 Z1765 99)
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u63 := (R u127 Z3211 127)
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s23923 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4871 u76 76),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1072,Z5643,Z1072,Z1072⟩,(R u121 Z2123 121),Z3530⟩,⟨⟨(R u71 Z320 71),Z5279,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u121 Z1268 121),(R Z5847 u112 112),(R u121 Z1268 121),(R u121 Z1268 121)⟩,(R u121 Z2547 121),Z3827⟩,⟨⟨Z557,Z5387,Z557,Z557⟩,⟨(R u127 Z1595 127),(R Z7252 u28 28),(R u127 Z1595 127),(R u127 Z1595 127)⟩,Z2826,Z4299⟩,⟨⟨(R u65 Z853 65),(R Z5499 u91 91),(R u65 Z853 65),(R u65 Z853 65)⟩,(R (R Z1839 u35 35) u44 44),(R u121 Z3058 121),Z4687⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4891 u76 76),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1124,Z5684,Z1124,Z1124⟩,(R u108 (R u99 Z2224 99) 108),Z3591⟩,⟨⟨(R u7 Z343 7),Z5301,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1337 u122 122),(R Z6791 u116 116),(R Z1337 u122 122),(R Z1337 u122 122)⟩,(R (R Z2612 u116 116) u122 122),Z3862⟩,⟨⟨Z651,Z5406,Z651,Z651⟩,⟨Z1655,Z7338,Z1655,Z1655⟩,Z2864,(R Z4351 u91 91)⟩,⟨⟨Z897,Z5530,Z897,Z897⟩,(R u102 Z1951 102),(R u127 Z3247 127),(R Z4780 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5208 u91 91),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u71 Z1169 71),(R Z5789 u112 112),(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R (R Z2344 u110 110) u125 125),Z3665⟩,⟨⟨(R u1 Z405 1),Z5327,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z6922 u28 28),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,Z2677,(R Z4195 u91 91)⟩,⟨⟨(R u7 Z710 7),(R Z5435 u91 91),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1715,(R Z7486 u116 116),Z1715,Z1715⟩,Z2920,Z4451⟩,⟨⟨(R u84 Z947 84),Z5577,(R u84 Z947 84),(R u84 Z947 84)⟩,(R u7 Z1987 7),Z3319,(R (R (R Z4806 u76 76) u91 91) u112 112)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z5233,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u84 Z1215 84),Z5823,(R u84 Z1215 84),(R u84 Z1215 84)⟩,(R Z2449 u112 112),Z3780⟩,⟨⟨(R u106 (R u78 Z484 78) 106),Z5348,(R u106 (R u78 Z484 78) 106),(R u106 (R u78 Z484 78) 106)⟩,⟨(R u126 (R u78 Z1542 78) 126),(R Z7051 u116 116),(R u126 (R u78 Z1542 78) 126),(R u126 (R u78 Z1542 78) 126)⟩,Z2764,Z4259⟩,⟨⟨Z758,(R Z5477 u91 91),Z758,Z758⟩,⟨(R u106 (R u102 Z1756 102) 106),(R Z7641 u116 116),(R u106 (R u102 Z1756 102) 106),(R u106 (R u102 Z1756 102) 106)⟩,(R u121 Z2957 121),Z4640⟩,⟨⟨(R (R u84 Z1022 84) u116 116),Z5621,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,(R u102 Z2059 102),Z3382,(R (R Z4831 u76 76) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4877 u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1076,Z5650,Z1076,Z1076⟩,(R u108 (R u106 Z2166 106) 108),Z3546⟩,⟨⟨(R u71 Z325 71),Z5287,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u121 Z1280 121),Z5854,(R u121 Z1280 121),(R u121 Z1280 121)⟩,Z2556,Z3831⟩,⟨⟨(R (R Z572 u28 28) u44 44),Z5392,(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z7270 u116 116),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,Z2832,Z4307⟩,⟨⟨Z864,(R Z5504 u91 91),Z864,Z864⟩,(R u108 Z1855 108),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z4703⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5193 u91 91),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1128,(R Z5689 u112 112),Z1128,Z1128⟩,(R u108 (R u106 Z2271 106) 108),Z3613⟩,⟨⟨(R u71 Z363 71),Z5310,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1363 u28 28),(R Z6827 u116 116),(R Z1363 u28 28),(R Z1363 u28 28)⟩,(R u99 Z2651 99),Z3868⟩,⟨⟨(R u78 Z683 78),Z5412,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u1 Z1666 1),(R (R Z7360 u28 28) u116 116),(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u127 Z2869 127),(R Z4363 u91 91)⟩,⟨⟨(R u84 Z903 84),Z5561,(R u84 Z903 84),(R u84 Z903 84)⟩,(R u102 Z1957 102),(R u127 Z3257 127),(R Z4786 u76 76)⟩⟩,⟨⟨⟨(R u84 Z179 84),(R Z5214 u91 91),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u71 Z1175 71),(R Z5796 u112 112),(R u71 Z1175 71),(R u71 Z1175 71)⟩,Z2401,Z3719⟩,⟨⟨(R u65 Z422 65),(R Z5333 u112 112),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1487,Z6950,Z1487,Z1487⟩,(R Z2690 u20 20),Z4208⟩,⟨⟨(R u7 Z725 7),(R Z5439 u91 91),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u106 Z1740 106),Z7506,(R u106 Z1740 106),(R u106 Z1740 106)⟩,(R Z2927 u116 116),Z4480⟩,⟨⟨(R u84 Z998 84),Z5589,(R u84 Z998 84),(R u84 Z998 84)⟩,(R u71 Z2012 71),Z3333,(R Z4813 u76 76)⟩⟩,⟨⟨⟨(R Z270 u38 38),Z5241,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u84 Z1221 84),Z5828,(R u84 Z1221 84),(R u84 Z1221 84)⟩,(R u46 Z2469 46),Z3789⟩,⟨⟨Z497,Z5355,Z497,Z497⟩,⟨Z1553,Z7176,Z1553,Z1553⟩,(R Z2770 u125 125),Z4267⟩,⟨⟨Z778,(R Z5483 u91 91),Z778,Z778⟩,⟨(R u99 Z1797 99),(R Z7676 u116 116),(R u99 Z1797 99),(R u99 Z1797 99)⟩,(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z4649 u112 112)⟩,⟨⟨Z1038,Z5627,Z1038,Z1038⟩,(R Z2081 u112 112),Z3415,(R Z4835 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4881 u76 76),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1088,Z5675,Z1088,Z1088⟩,Z2189,Z3568⟩,⟨⟨(R u71 Z332 71),(R Z5292 u112 112),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5860,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,(R (R Z2582 u54 54) u58 58),Z3837⟩,⟨⟨(R Z621 u14 14),(R Z5397 u112 112),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1635,Z7308,Z1635,Z1635⟩,(R u127 Z2853 127),(R Z4319 u91 91)⟩,⟨⟨Z881,Z5515,Z881,Z881⟩,(R Z1893 u38 38),(R u126 Z3203 126),(R Z4768 u76 76)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5199,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u7 Z1146 7),Z5694,(R u7 Z1146 7),(R u7 Z1146 7)⟩,Z2295,Z3617⟩,⟨⟨(R u71 Z367 71),(R Z5318 u91 91),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u84 Z1435 84),(R Z6876 u116 116),(R u84 Z1435 84),(R u84 Z1435 84)⟩,(R u99 Z2659 99),(R Z3996 u76 76)⟩,⟨⟨(R u78 Z692 78),(R Z5419 u91 91),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R u65 Z1694 65),(R Z7421 u116 116),(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2885,Z4399⟩,⟨⟨Z907,(R Z5567 u112 112),Z907,Z907⟩,(R u102 Z1966 102),(R u127 (R Z3261 u125 125) 127),(R (R Z4792 u76 76) u112 112)⟩⟩,⟨⟨⟨Z194,(R Z5220 u91 91),Z194,Z194⟩,⟨Z1197,Z5802,Z1197,Z1197⟩,Z2414,Z3756⟩,⟨⟨Z436,Z5337,Z436,Z436⟩,⟨(R Z1497 u125 125),Z6973,(R Z1497 u125 125),(R Z1497 u125 125)⟩,(R (R Z2741 u54 54) u61 61),(R Z4228 u112 112)⟩,⟨⟨(R u71 Z740 71),(R (R Z5447 u91 91) u112 112),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u106 Z1746 106),Z7513,(R u106 Z1746 106),(R u106 Z1746 106)⟩,(R u57 Z2939 57),Z4508⟩,⟨⟨(R u84 Z1008 84),Z5593,(R u84 Z1008 84),(R u84 Z1008 84)⟩,(R u71 Z2019 71),Z3341,(R (R Z4819 u76 76) u112 112)⟩⟩,⟨⟨⟨(R u102 Z289 102),Z5249,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R u84 Z1226 84),Z5833,(R u84 Z1226 84),(R u84 Z1226 84)⟩,(R u57 Z2512 57),Z3803⟩,⟨⟨Z509,Z5359,Z509,Z509⟩,⟨Z1559,(R Z7205 u28 28),Z1559,Z1559⟩,(R u126 Z2807 126),Z4283⟩,⟨⟨(R (R Z809 u76 76) u112 112),(R (R Z5488 u91 91) u112 112),(R (R Z809 u76 76) u112 112),(R (R Z809 u76 76) u112 112)⟩,(R u99 (R Z1813 u67 67) 99),(R u57 Z3022 57),(R Z4660 u112 112)⟩,⟨⟨Z1051,(R Z5632 u112 112),Z1051,Z1051⟩,(R u57 Z2099 57),Z3445,(R Z4843 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z4886 u76 76) u112 112),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5680 u112 112),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,(R (R Z2214 u35 35) u44 44),Z3574⟩,⟨⟨(R u7 Z337 7),(R Z5296 u112 112),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1317,Z6719,Z1317,Z1317⟩,(R (R Z2607 u116 116) u122 122),Z3858⟩,⟨⟨(R u78 Z631 78),(R Z5401 u112 112),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1642,Z7320,Z1642,Z1642⟩,(R u127 Z2859 127),(R Z4340 u91 91)⟩,⟨⟨(R u84 Z891 84),(R Z5525 u112 112),(R u84 Z891 84),(R u84 Z891 84)⟩,(R u102 Z1903 102),(R u127 Z3243 127),(R Z4775 u76 76)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5203,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u71 Z1161 71),Z5700,(R u71 Z1161 71),(R u71 Z1161 71)⟩,Z2332,Z3635⟩,⟨⟨Z386,(R Z5322 u91 91),Z386,Z386⟩,⟨Z1461,(R Z6915 u116 116),Z1461,Z1461⟩,Z2669,(R (R Z4024 u76 76) u112 112)⟩,⟨⟨(R (R u78 Z702 78) u110 110),(R Z5427 u91 91),(R (R u78 Z702 78) u110 110),(R (R u78 Z702 78) u110 110)⟩,⟨(R u99 (R u65 Z1701 65) 99),Z7443,(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,(R (R Z2900 u54 54) u64 64),Z4424⟩,⟨⟨Z917,Z5572,Z917,Z917⟩,(R (R u102 Z1974 102) u110 110),(R u127 (R u126 Z3294 126) 127),(R Z4796 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z5229,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1207 u20 20),(R Z5818 u112 112),(R Z1207 u20 20),(R Z1207 u20 20)⟩,(R u127 Z2441 127),Z3764⟩,⟨⟨(R u78 Z472 78),Z5344,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R u126 Z1535 126),Z6983,(R u126 Z1535 126),(R u126 Z1535 126)⟩,Z2749,Z4243⟩,⟨⟨(R u71 Z748 71),(R Z5473 u91 91),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u106 Z1752 106),Z7567,(R u106 Z1752 106),(R u106 Z1752 106)⟩,(R u57 Z2947 57),Z4627⟩,⟨⟨(R (R u84 Z1018 84) u116 116),Z5617,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,Z2030,Z3372,(R Z4823 u76 76)⟩⟩,⟨⟨⟨(R u102 (R u78 Z293 78) 102),Z5255,(R u102 (R u78 Z293 78) 102),(R u102 (R u78 Z293 78) 102)⟩,⟨Z1235,(R Z5840 u112 112),Z1235,Z1235⟩,(R u121 Z2538 121),Z3823⟩,⟨⟨(R (R (R Z544 u67 67) u76 76) u91 91),(R Z5383 u112 112),(R (R (R Z544 u67 67) u76 76) u91 91),(R (R (R Z544 u67 67) u76 76) u91 91)⟩,⟨(R u127 Z1583 127),Z7232,(R u127 Z1583 127),(R u127 Z1583 127)⟩,(R u126 (R u102 Z2815 102) 126),(R Z4288 u112 112)⟩,⟨⟨(R u65 Z845 65),(R Z5494 u91 91),(R u65 Z845 65),(R u65 Z845 65)⟩,(R u99 (R Z1817 u67 67) 99),(R u127 (R u121 Z3045 121) 127),(R Z4668 u112 112)⟩,⟨⟨Z1060,Z5638,Z1060,Z1060⟩,(R u121 (R u106 Z2115 106) 121),Z3500,(R Z4847 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R Z4872 u76 76),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1073,Z5645,Z1073,Z1073⟩,(R u121 Z2125 121),Z3531⟩,⟨⟨(R u71 Z321 71),Z5281,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u121 Z1270 121),(R Z5848 u112 112),(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R u121 Z2548 121),Z3828⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z5388,(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨(R Z1600 u91 91),(R (R Z7255 u28 28) u116 116),(R Z1600 u91 91),(R Z1600 u91 91)⟩,Z2828,Z4300⟩,⟨⟨(R u65 Z854 65),(R Z5500 u91 91),(R u65 Z854 65),(R u65 Z854 65)⟩,(R u108 (R u99 Z1846 99) 108),Z3071,Z4688⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4892 u76 76),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1125,Z5685,Z1125,Z1125⟩,(R u99 Z2226 99),Z3593⟩,⟨⟨(R u7 Z344 7),Z5304,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1339 u122 122),(R Z6796 u28 28),(R Z1339 u122 122),(R Z1339 u122 122)⟩,Z2613,Z3863⟩,⟨⟨(R u78 Z679 78),Z5408,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1656,Z7340,Z1656,Z1656⟩,(R u127 Z2865 127),(R Z4355 u91 91)⟩,⟨⟨Z899,(R Z5552 u112 112),Z899,Z899⟩,(R u102 Z1953 102),(R u127 Z3254 127),(R Z4782 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5209 u91 91),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u71 Z1171 71),Z5790,(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R (R Z2345 u110 110) u125 125),Z3689⟩,⟨⟨(R u65 Z415 65),Z5328,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1473 u61 61),Z6926,(R Z1473 u61 61),(R Z1473 u61 61)⟩,Z2678,Z4199⟩,⟨⟨(R u7 Z713 7),(R (R Z5436 u91 91) u112 112),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1728,Z7489,Z1728,Z1728⟩,Z2924,Z4456⟩,⟨⟨(R u84 Z950 84),Z5579,(R u84 Z950 84),(R u84 Z950 84)⟩,(R u7 Z1993 7),Z3321,(R (R Z4807 u76 76) u91 91)⟩⟩,⟨⟨⟨Z247,Z5235,Z247,Z247⟩,⟨Z1217,Z5824,Z1217,Z1217⟩,(R u46 Z2456 46),Z3782⟩,⟨⟨(R u106 (R u78 Z485 78) 106),Z5349,(R u106 (R u78 Z485 78) 106),(R u106 (R u78 Z485 78) 106)⟩,⟨(R u126 Z1544 126),(R Z7080 u116 116),(R u126 Z1544 126),(R u126 Z1544 126)⟩,(R Z2766 u125 125),Z4260⟩,⟨⟨Z764,(R Z5478 u91 91),Z764,Z764⟩,⟨(R u102 Z1757 102),Z7642,(R u102 Z1757 102),(R u102 Z1757 102)⟩,(R u121 Z2961 121),Z4641⟩,⟨⟨Z1023,Z5622,Z1023,Z1023⟩,(R u102 Z2068 102),Z3384,(R Z4832 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4878 u76 76),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1077,Z5672,Z1077,Z1077⟩,(R u106 Z2171 106),Z3563⟩,⟨⟨(R u71 Z326 71),Z5288,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1282 u91 91),Z5855,(R Z1282 u91 91),(R Z1282 u91 91)⟩,Z2560,Z3832⟩,⟨⟨Z599,Z5393,Z599,Z599⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z7285 u116 116),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,(R Z2850 u63 63),Z4308⟩,⟨⟨Z869,(R Z5506 u91 91),Z869,Z869⟩,Z1857,(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),Z4704⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5194,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u7 Z1132 7),(R Z5690 u112 112),(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R u108 Z2276 108),Z3614⟩,⟨⟨(R u71 Z364 71),(R Z5313 u91 91),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1364 u28 28),(R (R Z6846 u28 28) u116 116),(R Z1364 u28 28),(R Z1364 u28 28)⟩,(R u99 Z2655 99),Z3875⟩,⟨⟨(R u78 Z684 78),Z5413,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R u1 Z1668 1),Z7364,(R u1 Z1668 1),(R u1 Z1668 1)⟩,Z2874,Z4391⟩,⟨⟨(R u84 Z904 84),Z5563,(R u84 Z904 84),(R u84 Z904 84)⟩,(R u102 Z1960 102),(R u127 (R Z3258 u125 125) 127),(R Z4787 u76 76)⟩⟩,⟨⟨⟨(R u84 Z183 84),(R (R Z5215 u91 91) u112 112),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1177,(R Z5798 u112 112),Z1177,Z1177⟩,Z2402,Z3722⟩,⟨⟨(R u65 Z424 65),Z5334,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1490,(R Z6957 u116 116),Z1490,Z1490⟩,Z2719,Z4223⟩,⟨⟨(R u71 Z733 71),(R Z5440 u91 91),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1741,Z7507,Z1741,Z1741⟩,Z2928,Z4484⟩,⟨⟨(R u84 Z1001 84),Z5590,(R u84 Z1001 84),(R u84 Z1001 84)⟩,(R u71 Z2013 71),Z3335,(R Z4814 u76 76)⟩⟩,⟨⟨⟨(R u102 Z286 102),Z5243,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨Z1222,Z5829,Z1222,Z1222⟩,(R (R Z2479 u44 44) u64 64),Z3793⟩,⟨⟨Z499,(R Z5356 u112 112),Z499,Z499⟩,⟨Z1554,(R Z7192 u28 28),Z1554,Z1554⟩,(R u126 Z2800 126),Z4268⟩,⟨⟨(R Z780 u14 14),(R Z5484 u91 91),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨(R u99 Z1799 99),(R (R Z7757 u28 28) u116 116),(R u99 Z1799 99),(R u99 Z1799 99)⟩,Z3018,(R Z4651 u112 112)⟩,⟨⟨Z1044,Z5628,Z1044,Z1044⟩,Z2083,Z3417,(R Z4836 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4883 u76 76) u112 112),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z1098 u30 30) u54 54),Z5676,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,(R (R Z2210 u35 35) u44 44),Z3569⟩,⟨⟨(R u71 (R Z333 u67 67) 71),(R Z5293 u112 112),(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨(R (R Z1312 u28 28) u58 58),Z5864,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,(R Z2584 u58 58),Z3840⟩,⟨⟨(R u78 Z626 78),(R Z5398 u112 112),(R u78 Z626 78),(R u78 Z626 78)⟩,⟨Z1637,Z7309,Z1637,Z1637⟩,Z2854,(R Z4335 u91 91)⟩,⟨⟨Z882,Z5517,Z882,Z882⟩,(R u102 Z1899 102),(R u126 Z3208 126),(R Z4770 u76 76)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5200,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u7 Z1148 7),Z5695,(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R u46 Z2300 46),Z3618⟩,⟨⟨(R u71 Z368 71),(R Z5319 u91 91),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u84 Z1438 84),(R Z6883 u116 116),(R u84 Z1438 84),(R u84 Z1438 84)⟩,(R Z2661 u116 116),(R Z4004 u76 76)⟩,⟨⟨(R u78 Z695 78),(R Z5423 u91 91),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R u65 Z1695 65),Z7428,(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2888,Z4403⟩,⟨⟨Z908,(R Z5568 u112 112),Z908,Z908⟩,(R u102 Z1969 102),(R u127 (R Z3263 u125 125) 127),(R Z4793 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z5223,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1202,Z5805,Z1202,Z1202⟩,Z2438,Z3760⟩,⟨⟨Z440,Z5338,Z440,Z440⟩,⟨(R Z1498 u125 125),Z6976,(R Z1498 u125 125),(R Z1498 u125 125)⟩,(R (R Z2743 u54 54) u61 61),Z4231⟩,⟨⟨(R u71 Z742 71),(R Z5448 u91 91),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u106 (R u102 Z1749 102) 106),(R Z7520 u116 116),(R u106 (R u102 Z1749 102) 106),(R u106 (R u102 Z1749 102) 106)⟩,(R u57 Z2940 57),Z4599⟩,⟨⟨(R u84 Z1010 84),Z5594,(R u84 Z1010 84),(R u84 Z1010 84)⟩,(R u99 (R u71 Z2021 71) 99),Z3351,(R Z4820 u76 76)⟩⟩,⟨⟨⟨(R u78 Z290 78),Z5250,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R u84 Z1227 84),Z5835,(R u84 Z1227 84),(R u84 Z1227 84)⟩,(R u57 Z2518 57),Z3805⟩,⟨⟨(R (R (R Z540 u67 67) u76 76) u91 91),Z5360,(R (R (R Z540 u67 67) u76 76) u91 91),(R (R (R Z540 u67 67) u76 76) u91 91)⟩,⟨Z1564,(R Z7213 u116 116),Z1564,Z1564⟩,(R u126 Z2809 126),Z4284⟩,⟨⟨(R u1 Z814 1),(R (R Z5490 u91 91) u112 112),(R u1 Z814 1),(R u1 Z814 1)⟩,(R u99 (R Z1814 u67 67) 99),(R u57 Z3032 57),(R Z4663 u112 112)⟩,⟨⟨Z1054,(R Z5634 u112 112),Z1054,Z1054⟩,(R u57 Z2100 57),Z3471,(R Z4844 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u67 67),(R (R Z4887 u76 76) u112 112),(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨Z1103,Z5681,Z1103,Z1103⟩,(R u108 (R u99 Z2220 99) 108),Z3575⟩,⟨⟨(R u7 Z339 7),Z5298,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1325,(R Z6746 u116 116),Z1325,Z1325⟩,(R (R Z2608 u116 116) u122 122),Z3859⟩,⟨⟨(R u78 Z632 78),Z5403,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1649,Z7332,Z1649,Z1649⟩,(R u127 Z2860 127),(R (R Z4344 u91 91) u112 112)⟩,⟨⟨(R u84 Z892 84),Z5526,(R u84 Z892 84),(R u84 Z892 84)⟩,(R u102 Z1905 102),(R u127 Z3244 127),(R Z4776 u76 76)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5204,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u71 Z1163 71),Z5702,(R u71 Z1163 71),(R u71 Z1163 71)⟩,Z2334,Z3641⟩,⟨⟨(R u1 Z389 1),(R Z5323 u91 91),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1469 u30 30) u61 61),Z6918,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,Z2671,(R Z4040 u76 76)⟩,⟨⟨(R (R u78 Z703 78) u110 110),(R Z5428 u91 91),(R (R u78 Z703 78) u110 110),(R (R u78 Z703 78) u110 110)⟩,⟨(R u65 Z1703 65),(R (R Z7451 u28 28) u116 116),(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R (R Z2902 u54 54) u64 64),(R Z4443 u112 112)⟩,⟨⟨(R Z938 u20 20),Z5573,(R Z938 u20 20),(R Z938 u20 20)⟩,(R (R u102 Z1975 102) u110 110),(R u126 Z3301 126),(R Z4797 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z5230,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u84 Z1209 84),(R Z5819 u112 112),(R u84 Z1209 84),(R u84 Z1209 84)⟩,(R u127 Z2443 127),Z3775⟩,⟨⟨(R u106 (R u78 Z473 78) 106),(R Z5345 u112 112),(R u106 (R u78 Z473 78) 106),(R u106 (R u78 Z473 78) 106)⟩,⟨(R u126 (R u78 Z1536 78) 126),(R Z6990 u116 116),(R u126 (R u78 Z1536 78) 126),(R u126 (R u78 Z1536 78) 126)⟩,Z2757,Z4247⟩,⟨⟨(R u71 Z749 71),(R (R Z5474 u91 91) u112 112),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u106 Z1753 106),(R (R Z7595 u28 28) u116 116),(R u106 Z1753 106),(R u106 Z1753 106)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),Z4628⟩,⟨⟨(R (R u84 Z1019 84) u116 116),(R Z5618 u112 112),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,Z2047,Z3373,(R Z4824 u76 76)⟩⟩,⟨⟨⟨(R u7 Z302 7),Z5256,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u57 Z1239 57),(R Z5841 u112 112),(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R u121 Z2541 121),Z3824⟩,⟨⟨Z547,Z5384,Z547,Z547⟩,⟨(R u127 Z1588 127),(R Z7238 u28 28),(R u127 Z1588 127),(R u127 Z1588 127)⟩,(R u126 Z2816 126),Z4291⟩,⟨⟨(R u65 Z847 65),(R Z5495 u91 91),(R u65 Z847 65),(R u65 Z847 65)⟩,Z1818,(R u121 Z3046 121),Z4675⟩,⟨⟨Z1064,Z5639,Z1064,Z1064⟩,(R u121 (R u106 Z2117 106) 121),Z3519,(R Z4868 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z4874 u76 76),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1074,Z5647,Z1074,Z1074⟩,(R u121 Z2126 121),Z3534⟩,⟨⟨(R u71 Z322 71),(R Z5285 u112 112),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u121 Z1271 121),(R Z5850 u112 112),(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R u121 Z2550 121),Z3829⟩,⟨⟨(R (R Z570 u28 28) u44 44),(R Z5390 u112 112),(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,⟨Z1606,(R Z7256 u28 28),Z1606,Z1606⟩,Z2829,Z4303⟩,⟨⟨(R u65 Z856 65),(R Z5501 u91 91),(R u65 Z856 65),(R u65 Z856 65)⟩,(R u108 (R u99 Z1849 99) 108),(R (R (R Z3092 u44 44) u58 58) u64 64),Z4695⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4899 u76 76),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1126,(R Z5687 u112 112),Z1126,Z1126⟩,(R u99 Z2232 99),Z3594⟩,⟨⟨(R u71 Z361 71),Z5305,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1340 u122 122),Z6807,(R Z1340 u122 122),(R Z1340 u122 122)⟩,(R Z2634 u35 35),Z3864⟩,⟨⟨(R u78 Z680 78),Z5409,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1658,Z7347,Z1658,Z1658⟩,(R u127 Z2866 127),(R Z4356 u91 91)⟩,⟨⟨(R u84 Z901 84),Z5553,(R u84 Z901 84),(R u84 Z901 84)⟩,(R u102 Z1954 102),(R u127 Z3255 127),(R (R Z4784 u76 76) u91 91)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5210 u91 91),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u71 Z1172 71),Z5793,(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R (R Z2346 u110 110) u125 125),Z3696⟩,⟨⟨(R u65 Z418 65),Z5331,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1484,(R Z6944 u116 116),Z1484,Z1484⟩,Z2680,Z4203⟩,⟨⟨(R u7 Z716 7),(R Z5437 u91 91),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R Z1734 u38 38) u42 42),Z7501,(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,(R Z2925 u116 116),Z4461⟩,⟨⟨(R (R Z969 u67 67) u91 91),Z5582,(R (R Z969 u67 67) u91 91),(R (R Z969 u67 67) u91 91)⟩,(R u71 Z2007 71),Z3323,(R (R Z4809 u76 76) u91 91)⟩⟩,⟨⟨⟨(R Z268 u14 14),Z5239,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R u84 Z1219 84),Z5825,(R u84 Z1219 84),(R u84 Z1219 84)⟩,(R u46 Z2458 46),Z3783⟩,⟨⟨(R u106 Z486 106),Z5350,(R u106 Z486 106),(R u106 Z486 106)⟩,⟨(R u126 (R u78 Z1545 78) 126),(R Z7085 u28 28),(R u126 (R u78 Z1545 78) 126),(R u126 (R u78 Z1545 78) 126)⟩,(R Z2767 u125 125),Z4261⟩,⟨⟨Z775,(R (R Z5481 u91 91) u112 112),Z775,Z775⟩,⟨(R u106 Z1758 106),(R (R Z7650 u28 28) u116 116),(R u106 Z1758 106),(R u106 Z1758 106)⟩,(R u121 Z2962 121),Z4643⟩,⟨⟨Z1030,(R Z5625 u112 112),Z1030,Z1030⟩,(R u102 Z2069 102),Z3388,(R Z4833 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4879 u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1079,(R Z5673 u112 112),Z1079,Z1079⟩,(R u108 (R u106 Z2177 106) 108),Z3564⟩,⟨⟨(R u71 Z330 71),Z5289,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1288,Z5857,Z1288,Z1288⟩,Z2564,Z3833⟩,⟨⟨Z615,Z5394,Z615,Z615⟩,⟨(R (R Z1630 u30 30) u64 64),Z7295,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,(R Z2851 u63 63),(R Z4315 u91 91)⟩,⟨⟨Z871,Z5509,Z871,Z871⟩,(R u108 Z1862 108),(R (R Z3119 u116 116) u122 122),Z4715⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5195,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u7 Z1135 7),(R Z5691 u112 112),(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R u108 (R u106 Z2282 106) 108),Z3615⟩,⟨⟨(R u71 Z365 71),(R Z5314 u91 91),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R Z1365 u28 28),(R Z6861 u116 116),(R Z1365 u28 28),(R Z1365 u28 28)⟩,(R u99 Z2656 99),Z3881⟩,⟨⟨(R u78 Z686 78),Z5415,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R u99 (R u65 Z1689 65) 99),(R Z7401 u28 28),(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,Z2878,Z4392⟩,⟨⟨(R u84 Z905 84),Z5564,(R u84 Z905 84),(R u84 Z905 84)⟩,(R u102 Z1962 102),(R u127 (R Z3259 u125 125) 127),(R Z4790 u76 76)⟩⟩,⟨⟨⟨(R u84 Z186 84),(R Z5216 u91 91),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1182,(R Z5799 u112 112),Z1182,Z1182⟩,Z2406,Z3737⟩,⟨⟨(R u65 Z430 65),Z5335,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1495 u125 125),Z6959,(R Z1495 u125 125),(R Z1495 u125 125)⟩,Z2735,Z4224⟩,⟨⟨(R u71 Z736 71),(R Z5445 u91 91),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u106 (R u102 Z1743 102) 106),(R Z7510 u116 116),(R u106 (R u102 Z1743 102) 106),(R u106 (R u102 Z1743 102) 106)⟩,(R Z2929 u116 116),Z4492⟩,⟨⟨(R u84 Z1004 84),(R Z5591 u112 112),(R u84 Z1004 84),(R u84 Z1004 84)⟩,(R u99 (R u71 Z2016 71) 99),Z3337,(R Z4817 u76 76)⟩⟩,⟨⟨⟨(R u78 Z287 78),Z5244,(R u78 Z287 78),(R u78 Z287 78)⟩,⟨Z1224,Z5830,Z1224,Z1224⟩,Z2507,Z3800⟩,⟨⟨Z500,Z5357,Z500,Z500⟩,⟨Z1555,(R Z7200 u116 116),Z1555,Z1555⟩,(R u126 Z2803 126),Z4279⟩,⟨⟨(R u78 Z787 78),(R Z5485 u91 91),(R u78 Z787 78),(R u78 Z787 78)⟩,⟨(R u99 Z1805 99),(R (R Z7761 u28 28) u116 116),(R u99 Z1805 99),(R u99 Z1805 99)⟩,(R u57 Z3020 57),(R Z4652 u112 112)⟩,⟨⟨Z1046,Z5629,Z1046,Z1046⟩,(R u57 Z2095 57),Z3437,(R Z4841 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4884 u76 76) u112 112),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z1100 u30 30) u54 54),Z5677,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,(R Z2212 u44 44),Z3570⟩,⟨⟨(R u7 Z335 7),(R Z5294 u112 112),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5866,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,(R (R Z2585 u54 54) u58 58),Z3841⟩,⟨⟨(R u78 Z628 78),(R Z5399 u112 112),(R u78 Z628 78),(R u78 Z628 78)⟩,⟨Z1638,(R Z7310 u28 28),Z1638,Z1638⟩,Z2855,(R Z4337 u91 91)⟩,⟨⟨Z883,Z5523,Z883,Z883⟩,(R u102 Z1900 102),(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126),(R Z4771 u76 76)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5201 u112 112),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u7 Z1149 7),Z5696,(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R u46 Z2304 46),Z3619⟩,⟨⟨(R u71 Z369 71),(R (R Z5320 u91 91) u112 112),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R (R Z1443 u76 76) u91 91),Z6905,(R (R Z1443 u76 76) u91 91),(R (R Z1443 u76 76) u91 91)⟩,Z2667,(R (R Z4021 u76 76) u112 112)⟩,⟨⟨(R (R u78 Z700 78) u110 110),(R (R Z5424 u91 91) u112 112),(R (R u78 Z700 78) u110 110),(R (R u78 Z700 78) u110 110)⟩,⟨(R u99 (R u65 Z1698 65) 99),Z7439,(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,Z2897,Z4411⟩,⟨⟨Z910,(R Z5569 u112 112),Z910,Z910⟩,(R (R u102 Z1971 102) u110 110),(R u127 (R u126 Z3291 126) 127),(R Z4794 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z5227,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1203 u20 20),Z5812,(R Z1203 u20 20),(R Z1203 u20 20)⟩,(R u127 Z2439 127),Z3762⟩,⟨⟨Z443,Z5340,Z443,Z443⟩,⟨(R u126 Z1530 126),(R Z6980 u116 116),(R u126 Z1530 126),(R u126 Z1530 126)⟩,(R (R Z2744 u54 54) u61 61),Z4235⟩,⟨⟨(R u71 Z745 71),(R Z5451 u91 91),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u102 Z1750 102),(R Z7526 u28 28),(R u102 Z1750 102),(R u102 Z1750 102)⟩,(R u57 Z2941 57),Z4603⟩,⟨⟨(R u84 Z1013 84),Z5595,(R u84 Z1013 84),(R u84 Z1013 84)⟩,(R u99 (R u71 Z2022 71) 99),Z3352,(R Z4821 u76 76)⟩⟩,⟨⟨⟨(R u102 (R u78 Z291 78) 102),(R Z5251 u112 112),(R u102 (R u78 Z291 78) 102),(R u102 (R u78 Z291 78) 102)⟩,⟨Z1228,(R Z5838 u112 112),Z1228,Z1228⟩,(R u57 Z2524 57),Z3806⟩,⟨⟨(R (R Z541 u67 67) u76 76),Z5361,(R (R Z541 u67 67) u76 76),(R (R Z541 u67 67) u76 76)⟩,⟨Z1581,(R Z7225 u116 116),Z1581,Z1581⟩,(R u126 (R u102 Z2812 102) 126),(R Z4285 u112 112)⟩,⟨⟨(R u1 Z823 1),(R (R Z5491 u91 91) u112 112),(R u1 Z823 1),(R u1 Z823 1)⟩,(R u99 (R Z1815 u67 67) 99),(R u57 Z3033 57),(R Z4664 u112 112)⟩,⟨⟨Z1056,(R Z5635 u112 112),Z1056,Z1056⟩,(R u57 Z2102 57),Z3489,(R Z4845 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z4889 u76 76),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1105,Z5682,Z1105,Z1105⟩,(R u108 Z2222 108),Z3579⟩,⟨⟨(R u7 Z340 7),Z5299,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1328,(R Z6754 u28 28),Z1328,Z1328⟩,(R (R Z2610 u116 116) u122 122),Z3860⟩,⟨⟨(R u78 Z635 78),Z5404,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1651,Z7334,Z1651,Z1651⟩,(R u127 Z2862 127),(R Z4347 u91 91)⟩,⟨⟨(R u84 Z894 84),Z5528,(R u84 Z894 84),(R u84 Z894 84)⟩,Z1914,(R u127 Z3245 127),(R (R Z4777 u76 76) u112 112)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5205,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u71 Z1165 71),Z5703,(R u71 Z1165 71),(R u71 Z1165 71)⟩,Z2336,Z3654⟩,⟨⟨(R u1 Z392 1),(R Z5324 u91 91),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1470 u30 30) u61 61),Z6920,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,Z2672,(R Z4044 u76 76)⟩,⟨⟨(R (R u78 Z704 78) u110 110),(R Z5429 u91 91),(R (R u78 Z704 78) u110 110),(R (R u78 Z704 78) u110 110)⟩,⟨(R u65 Z1704 65),(R Z7481 u116 116),(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R (R Z2904 u54 54) u64 64),Z4447⟩,⟨⟨(R Z940 u20 20),Z5574,(R Z940 u20 20),(R Z940 u20 20)⟩,(R (R u102 Z1976 102) u110 110),(R u126 Z3303 126),(R (R Z4799 u76 76) u91 91)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z5231,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1212,(R Z5820 u112 112),Z1212,Z1212⟩,(R u127 Z2444 127),Z3776⟩,⟨⟨(R u106 Z476 106),Z5346,(R u106 Z476 106),(R u106 Z476 106)⟩,⟨(R u126 Z1539 126),(R (R Z6999 u28 28) u116 116),(R u126 Z1539 126),(R u126 Z1539 126)⟩,Z2758,Z4248⟩,⟨⟨(R u71 Z751 71),(R Z5475 u91 91),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1754,Z7634,Z1754,Z1754⟩,(R u121 Z2955 121),Z4631⟩,⟨⟨(R (R u84 Z1020 84) u116 116),Z5619,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,(R Z2052 u38 38),Z3378,(R Z4826 u76 76)⟩⟩,⟨⟨⟨(R u7 Z317 7),Z5277,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u57 Z1242 57),(R Z5843 u112 112),(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R u121 Z2542 121),Z3825⟩,⟨⟨Z548,Z5385,Z548,Z548⟩,⟨(R u127 Z1589 127),(R Z7246 u116 116),(R u127 Z1589 127),(R u127 Z1589 127)⟩,(R u126 (R u102 Z2818 102) 126),Z4295⟩,⟨⟨(R u65 Z849 65),(R Z5496 u91 91),(R u65 Z849 65),(R u65 Z849 65)⟩,Z1831,(R u127 (R u121 Z3055 121) 127),Z4679⟩,⟨⟨Z1067,Z5640,Z1067,Z1067⟩,(R u121 (R u106 Z2119 106) 121),Z3524,(R (R Z4869 u76 76) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4876 u76 76) u112 112),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1075,Z5648,Z1075,Z1075⟩,(R u121 Z2128 121),Z3545⟩,⟨⟨(R u71 Z324 71),Z5286,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u121 Z1279 121),Z5853,(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R u121 Z2551 121),Z3830⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z5391,(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨Z1614,(R Z7263 u116 116),Z1614,Z1614⟩,Z2831,Z4304⟩,⟨⟨Z859,(R Z5503 u91 91),Z859,Z859⟩,(R u108 (R u99 Z1853 99) 108),(R (R (R Z3093 u28 28) u58 58) u64 64),Z4699⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4901 u76 76),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1127,(R Z5688 u112 112),Z1127,Z1127⟩,(R u108 (R u106 Z2270 106) 108),Z3596⟩,⟨⟨(R u71 Z362 71),Z5308,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1358,Z6818,Z1358,Z1358⟩,(R Z2637 u35 35),Z3866⟩,⟨⟨(R u78 Z681 78),Z5410,(R u78 Z681 78),(R u78 Z681 78)⟩,⟨Z1659,(R Z7356 u28 28),Z1659,Z1659⟩,(R u127 Z2868 127),(R Z4359 u91 91)⟩,⟨⟨(R u84 Z902 84),Z5560,(R u84 Z902 84),(R u84 Z902 84)⟩,(R u102 Z1956 102),(R u127 Z3256 127),(R Z4785 u76 76)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z5213 u91 91),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u71 Z1174 71),Z5794,(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R u62 (R u46 Z2351 46) 62),Z3716⟩,⟨⟨(R u65 Z421 65),Z5332,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1485,Z6947,Z1485,Z1485⟩,Z2683,Z4207⟩,⟨⟨(R u7 Z719 7),(R Z5438 u91 91),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u102 Z1739 102),Z7503,(R u102 Z1739 102),(R u102 Z1739 102)⟩,(R Z2926 u116 116),Z4463⟩,⟨⟨(R u84 Z997 84),Z5584,(R u84 Z997 84),(R u84 Z997 84)⟩,(R u99 (R u71 Z2010 71) 99),Z3328,(R (R Z4811 u76 76) u91 91)⟩⟩,⟨⟨⟨(R (R Z269 u14 14) u38 38),(R Z5240 u112 112),(R (R Z269 u14 14) u38 38),(R (R Z269 u14 14) u38 38)⟩,⟨(R u84 Z1220 84),Z5826,(R u84 Z1220 84),(R u84 Z1220 84)⟩,Z2463,Z3784⟩,⟨⟨Z496,Z5354,Z496,Z496⟩,⟨(R u126 (R u78 Z1546 78) 126),Z7112,(R u126 (R u78 Z1546 78) 126),(R u126 (R u78 Z1546 78) 126)⟩,(R Z2769 u125 125),Z4263⟩,⟨⟨Z777,(R Z5482 u91 91),Z777,Z777⟩,⟨(R u99 Z1794 99),Z7673,(R u99 Z1794 99),(R u99 Z1794 99)⟩,(R u121 Z2963 121),Z4644⟩,⟨⟨Z1032,Z5626,Z1032,Z1032⟩,(R u102 Z2072 102),Z3390,(R Z4834 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4880 u76 76),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1082,Z5674,Z1082,Z1082⟩,(R (R (R u106 Z2187 106) u110 110) u122 122),Z3566⟩,⟨⟨(R u71 Z331 71),Z5290,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5858,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,(R (R Z2581 u54 54) u58 58),Z3835⟩,⟨⟨(R Z620 u14 14),Z5395,(R Z620 u14 14),(R Z620 u14 14)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z7301,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,Z2852,(R Z4316 u91 91)⟩,⟨⟨Z873,Z5513,Z873,Z873⟩,Z1871,(R u126 Z3201 126),Z4723⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5196,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u7 Z1141 7),Z5693,(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R (R u108 (R Z2293 u76 76) 108) u112 112),Z3616⟩,⟨⟨(R u71 Z366 71),(R Z5315 u91 91),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u84 Z1431 84),(R Z6872 u116 116),(R u84 Z1431 84),(R u84 Z1431 84)⟩,(R u99 Z2658 99),(R Z3988 u76 76)⟩,⟨⟨(R u78 Z689 78),(R Z5418 u91 91),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u65 Z1692 65),(R Z7409 u116 116),(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2884,(R Z4396 u112 112)⟩,⟨⟨(R u84 Z906 84),(R Z5566 u112 112),(R u84 Z906 84),(R u84 Z906 84)⟩,(R u102 Z1963 102),(R u127 (R Z3260 u125 125) 127),(R Z4791 u76 76)⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u76 76),(R Z5218 u91 91),(R (R Z189 u67 67) u76 76),(R (R Z189 u67 67) u76 76)⟩,⟨Z1191,(R Z5800 u112 112),Z1191,Z1191⟩,Z2412,Z3738⟩,⟨⟨(R u65 Z431 65),Z5336,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1496 u125 125),Z6971,(R Z1496 u125 125),(R Z1496 u125 125)⟩,(R (R Z2740 u54 54) u61 61),(R Z4227 u112 112)⟩,⟨⟨(R u71 Z739 71),(R Z5446 u91 91),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u102 Z1744 102),Z7511,(R u102 Z1744 102),(R u102 Z1744 102)⟩,(R Z2930 u116 116),Z4496⟩,⟨⟨(R u84 Z1007 84),Z5592,(R u84 Z1007 84),(R u84 Z1007 84)⟩,(R u71 Z2018 71),Z3339,(R Z4818 u76 76)⟩⟩,⟨⟨⟨(R u102 (R u78 Z288 78) 102),Z5245,(R u102 (R u78 Z288 78) 102),(R u102 (R u78 Z288 78) 102)⟩,⟨(R u84 Z1225 84),Z5832,(R u84 Z1225 84),(R u84 Z1225 84)⟩,(R u57 Z2509 57),Z3801⟩,⟨⟨Z503,Z5358,Z503,Z503⟩,⟨Z1558,Z7203,Z1558,Z1558⟩,(R u126 (R u102 Z2806 102) 126),Z4281⟩,⟨⟨(R u78 Z798 78),(R Z5486 u91 91),(R u78 Z798 78),(R u78 Z798 78)⟩,⟨(R u99 Z1808 99),(R (R Z7768 u28 28) u116 116),(R u99 Z1808 99),(R u99 Z1808 99)⟩,(R u57 Z3021 57),(R Z4655 u112 112)⟩,⟨⟨Z1049,Z5630,Z1049,Z1049⟩,(R u57 Z2097 57),Z3443,(R (R Z4842 u76 76) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z4885 u76 76) u112 112),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5678,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,(R (R Z2213 u35 35) u44 44),Z3572⟩,⟨⟨(R u7 Z336 7),(R Z5295 u112 112),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1316,Z5869,Z1316,Z1316⟩,(R (R Z2586 u54 54) u58 58),Z3854⟩,⟨⟨(R u78 Z629 78),(R Z5400 u112 112),(R u78 Z629 78),(R u78 Z629 78)⟩,⟨Z1640,Z7314,Z1640,Z1640⟩,(R u127 Z2856 127),(R Z4339 u91 91)⟩,⟨⟨(R Z887 u20 20),Z5524,(R Z887 u20 20),(R Z887 u20 20)⟩,(R u102 Z1902 102),(R u127 Z3242 127),(R Z4772 u76 76)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5202,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u71 Z1158 71),Z5699,(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R Z2321 u61 61),Z3620⟩,⟨⟨(R u71 Z370 71),(R Z5321 u91 91),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1447,(R Z6907 u28 28),Z1447,Z1447⟩,Z2668,(R (R Z4023 u76 76) u112 112)⟩,⟨⟨(R (R u78 Z701 78) u110 110),(R Z5425 u91 91),(R (R u78 Z701 78) u110 110),(R (R u78 Z701 78) u110 110)⟩,⟨(R u99 (R u65 Z1700 65) 99),(R Z7442 u116 116),(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,(R (R Z2899 u54 54) u64 64),Z4415⟩,⟨⟨Z915,(R Z5570 u112 112),Z915,Z915⟩,(R (R u102 Z1972 102) u110 110),(R u127 (R u126 Z3292 126) 127),(R Z4795 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5228 u112 112),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1205 u20 20),(R Z5817 u112 112),(R Z1205 u20 20),(R Z1205 u20 20)⟩,Z2440,Z3763⟩,⟨⟨(R (R Z462 u14 14) u42 42),Z5343,(R (R Z462 u14 14) u42 42),(R (R Z462 u14 14) u42 42)⟩,⟨(R u126 Z1533 126),Z6981,(R u126 Z1533 126),(R u126 Z1533 126)⟩,Z2748,Z4239⟩,⟨⟨(R u71 Z746 71),(R Z5452 u91 91),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u102 Z1751 102),(R (R Z7529 u28 28) u116 116),(R u102 Z1751 102),(R u102 Z1751 102)⟩,(R u57 Z2946 57),Z4625⟩,⟨⟨(R u84 Z1017 84),Z5596,(R u84 Z1017 84),(R u84 Z1017 84)⟩,(R u71 Z2023 71),Z3359,(R Z4822 u76 76)⟩⟩,⟨⟨⟨(R u102 Z292 102),Z5252,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1232,(R Z5839 u112 112),Z1232,Z1232⟩,(R u121 Z2535 121),Z3809⟩,⟨⟨(R (R (R Z543 u67 67) u76 76) u91 91),Z5382,(R (R (R Z543 u67 67) u76 76) u91 91),(R (R (R Z543 u67 67) u76 76) u91 91)⟩,⟨Z1582,Z7227,Z1582,Z1582⟩,(R u126 Z2813 126),(R Z4287 u112 112)⟩,⟨⟨(R u65 Z843 65),(R (R Z5492 u91 91) u112 112),(R u65 Z843 65),(R u65 Z843 65)⟩,(R u99 (R Z1816 u67 67) 99),(R u57 Z3034 57),(R Z4667 u112 112)⟩,⟨⟨Z1058,(R Z5636 u112 112),Z1058,Z1058⟩,(R u121 (R u106 Z2112 106) 121),Z3498,(R Z4846 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z4890 u76 76),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1123,Z5683,Z1123,Z1123⟩,(R u108 (R u99 Z2223 99) 108),Z3589⟩,⟨⟨(R u7 Z341 7),Z5300,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1336 u122 122),(R Z6762 u116 116),(R Z1336 u122 122),(R Z1336 u122 122)⟩,(R Z2611 u122 122),Z3861⟩,⟨⟨Z644,Z5405,Z644,Z644⟩,⟨Z1654,Z7337,Z1654,Z1654⟩,Z2863,(R Z4348 u91 91)⟩,⟨⟨Z895,Z5529,Z895,Z895⟩,Z1923,(R u127 Z3246 127),(R Z4778 u76 76)⟩⟩,⟨⟨⟨Z87,Z5206,Z87,Z87⟩,⟨(R u71 Z1167 71),Z5705,(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R (R Z2342 u110 110) u125 125),Z3656⟩,⟨⟨(R u1 Z398 1),(R Z5325 u91 91),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1471 u30 30) u61 61),Z6921,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,Z2674,Z4191⟩,⟨⟨(R u7 Z707 7),(R Z5431 u91 91),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1712,Z7482,Z1712,Z1712⟩,Z2914,Z4448⟩,⟨⟨(R u84 Z944 84),Z5575,(R u84 Z944 84),(R u84 Z944 84)⟩,(R u7 Z1981 7),(R u126 Z3305 126),(R (R Z4801 u76 76) u91 91)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z5232,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u84 Z1213 84),(R Z5821 u112 112),(R u84 Z1213 84),(R u84 Z1213 84)⟩,(R u127 Z2446 127),Z3778⟩,⟨⟨(R u78 Z483 78),Z5347,(R u78 Z483 78),(R u78 Z483 78)⟩,⟨(R u126 Z1541 126),(R Z7014 u116 116),(R u126 Z1541 126),(R u126 Z1541 126)⟩,Z2761,(R Z4255 u91 91)⟩,⟨⟨Z754,(R Z5476 u91 91),Z754,Z754⟩,⟨(R u106 (R u102 Z1755 102) 106),Z7637,(R u106 (R u102 Z1755 102) 106),(R u106 (R u102 Z1755 102) 106)⟩,(R u121 Z2956 121),Z4635⟩,⟨⟨(R (R u84 Z1021 84) u116 116),Z5620,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,(R u102 Z2057 102),Z3380,(R Z4830 u76 76)⟩⟩,⟨⟨⟨(R u71 Z318 71),(R Z5278 u112 112),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u57 Z1248 57),(R Z5845 u112 112),(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R u121 Z2544 121),Z3826⟩,⟨⟨Z551,Z5386,Z551,Z551⟩,⟨(R u127 Z1594 127),(R Z7249 u28 28),(R u127 Z1594 127),(R u127 Z1594 127)⟩,Z2825,Z4297⟩,⟨⟨(R u65 Z851 65),(R Z5497 u91 91),(R u65 Z851 65),(R u65 Z851 65)⟩,Z1834,(R u127 (R u121 Z3056 121) 127),Z4683⟩,⟨⟨Z1070,Z5641,Z1070,Z1070⟩,(R u121 Z2121 121),Z3528,(R Z4870 u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23923 ok23923)
