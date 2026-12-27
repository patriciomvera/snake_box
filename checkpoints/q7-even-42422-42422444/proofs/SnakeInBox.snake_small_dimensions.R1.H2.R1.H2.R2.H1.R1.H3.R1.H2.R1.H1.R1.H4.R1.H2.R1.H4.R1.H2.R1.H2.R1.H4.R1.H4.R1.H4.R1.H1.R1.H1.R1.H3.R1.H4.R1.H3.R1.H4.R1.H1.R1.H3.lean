import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H4_R1_H1_R1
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
private def s40180 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391845) (lf 127556636950548) (lf 57349)) (node (lf 15235063971) (lf 9329164384) (lf 15235063971) (lf 15235063971)) (node (lf 35738356162593) (lf 1035922479141093420) (lf 35738356162593) (lf 35738356162593)) (node (lf 15906726061) (lf 136347898544228) (lf 15906726061) (lf 15906726061))) (node (node (lf 253969) (lf 83571943997464) (lf 909828290133966874) (lf 253969)) (node (lf 1044936280432214152) (lf 810731504266543128) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 1053962173398212746) (lf 98964503035956) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 811059) (lf 7674566185375712411656) (lf 811059) (lf 811059))) (node (node (lf 47830836387863) (lf 981883683873701940) (lf 855785095410728998) (lf 47830836387863)) (node (lf 62126769446929) (lf 7895981168451274506268) (lf 62126769446929) (lf 62126769446929)) (node (lf 14430036119) (lf 963875880085143616) (lf 14430036119) (lf 14430036119)) (node (lf 3514795) (lf 127552744226828) (lf 3514795) (lf 3514795))) (node (node (lf 846764701413228684) (lf 117657073008712) (lf 1044946176975650878) (lf 846764701413228684)) (node (lf 9076626847213796245654) (lf 981870489130188828) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15772442787) (lf 8634058128869695373398) (lf 15772442787) (lf 15772442787)) (node (lf 3211569) (lf 8781541968785162420236) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1204363) (lf 3260783) (lf 7674566193072293806102) (lf 1204363)) (node (lf 10773348927598900822020) (lf 1080990361923141643) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 106115288670369) (lf 7896026217641687826484) (lf 106115288670369) (lf 106115288670369)) (node (lf 69826438291535) (lf 7305541231908302716936) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 1302663) (lf 1116976279800709144) (lf 1044925284241145888) (lf 1302663)) (node (lf 24741897609229) (lf 8633941001194523066392) (lf 24741897609229) (lf 24741897609229)) (node (lf 6375989323) (lf 8855301946572114755638) (lf 6375989323) (lf 6375989323)) (node (lf 7986798647) (lf 1044926382142177288) (lf 7986798647) (lf 7986798647))) (node (node (lf 7896026205551489900678) (lf 1080962875676033076) (lf 8191291208715307974694) (lf 7896026205551489900678)) (node (lf 16174817457) (lf 8486313007608072929308) (lf 16174817457) (lf 16174817457)) (node (lf 52232909905995) (lf 1116998268757999680) (lf 52232909905995) (lf 52232909905995)) (node (lf 3211535) (lf 7453178237092054122508) (lf 3211535) (lf 3211535))) (node (node (lf 12819112095) (lf 131950724382792) (lf 12819112095) (lf 12819112095)) (node (lf 12953526425) (lf 9150638988642703196188) (lf 12953526425) (lf 12953526425)) (node (lf 108203214782563297027211302) (lf 8855473100950141190230) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3244351) (lf 747682203089190932) (lf 3244351) (lf 3244351)))) (node (node (node (lf 1237127) (lf 3375481) (lf 7305703369191469744150) (lf 1237127)) (node (lf 12282290339) (lf 702645109585575960) (lf 12282290339) (lf 12282290339)) (node (lf 47833655337027) (lf 963869282075738164) (lf 47833655337027) (lf 47833655337027)) (node (lf 1080995317913600174) (lf 999873890375335944) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 5436088337) (lf 85771235917852) (lf 909828290536620064) (lf 5436088337)) (node (lf 8707655931444491223180) (lf 8634040080386325397528) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1712209) (lf 963870384271835190) (lf 1712209) (lf 1712209)) (node (lf 17249018089) (lf 936849886690279432) (lf 17249018089) (lf 17249018089))) (node (node (lf 12416458905) (lf 100064887046198) (lf 936849889374634032) (lf 12416458905)) (node (lf 1466531) (lf 864776895194464284) (lf 1466531) (lf 1466531)) (node (lf 53332690001951) (lf 1117010363385823304) (lf 53332690001951) (lf 53332690001951)) (node (lf 3490073) (lf 1044925282898968588) (lf 3490073) (lf 3490073))) (node (node (lf 53328528777233) (lf 119855827910746) (lf 53328528777233) (lf 53328528777233)) (node (lf 104465551409306) (lf 8486322023603420708908) (lf 104465551409306) (lf 104465551409306)) (node (lf 135805189808295) (lf 8634112174264247173210) (lf 135805189808295) (lf 135805189808295)) (node (lf 3342663) (lf 936838887815544852) (lf 3342663) (lf 3342663)))) (node (node (node (lf 614411) (lf 3539327) (lf 8191291199919214952470) (lf 614411)) (node (lf 15637733513) (lf 774702705502683160) (lf 15637733513) (lf 15637733513)) (node (lf 44535120453641) (lf 981883681256456244) (lf 44535120453641) (lf 44535120453641)) (node (lf 132507057856721) (lf 8781325793804024987656) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 3422724115) (lf 981879286095626284) (lf 1044926384021225508) (lf 3422724115)) (node (lf 11879702695) (lf 1035911484024848408) (lf 11879702695) (lf 11879702695)) (node (lf 5839151123) (lf 100064014663734) (lf 5839151123) (lf 5839151123)) (node (lf 17248952513) (lf 1044957168468213768) (lf 17248952513) (lf 17248952513))) (node (node (lf 8043492070650799079562) (lf 981890277923356683) (lf 1071961177267748926) (lf 8043492070650799079562)) (node (lf 65424633159703) (lf 1116978477548503068) (lf 65424633159703) (lf 65424633159703)) (node (lf 1004422578034032798) (lf 128649974808648) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3162407) (lf 828759097855049740) (lf 3162407) (lf 3162407))) (node (node (lf 7084274890716363292816) (lf 119856096591962) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 69823350956063) (lf 94566456295468) (lf 69823350956063) (lf 69823350956063)) (node (lf 1630363545429098538) (lf 1080990361923141728) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3342675) (lf 909823886718533652) (lf 3342675) (lf 3342675))))) (node (node (node (node (lf 548869) (lf 3539301) (lf 1071967769371164692) (lf 548869)) (node (lf 12013887651) (lf 128649974808587) (lf 12013887651) (lf 12013887651)) (node (lf 175926222913568) (lf 94566456492076) (lf 175926222913568) (lf 175926222913568)) (node (lf 1957999) (lf 9150666053121420951658) (lf 1957999) (lf 1957999))) (node (node (lf 385055) (lf 981868290710913048) (lf 7453376403172240179226) (lf 385055)) (node (lf 10994736874783047434250) (lf 819738701508034584) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 1663117) (lf 8855491096656953032756) (lf 1663117) (lf 1663117)) (node (lf 2023603) (lf 828752500516749320) (lf 2023603) (lf 2023603))) (node (node (lf 84022336846697872777953286) (lf 98965106982964) (lf 999900283486847014) (lf 84022336846697872777953286)) (node (lf 11879702701) (lf 8486276978811053899804) (lf 11879702701) (lf 11879702701)) (node (lf 135804653068439) (lf 963875881829974080) (lf 135804653068439) (lf 135804653068439)) (node (lf 3211529) (lf 6051207673089068548108) (lf 3211529) (lf 3211529))) (node (node (lf 2214846491) (lf 9060483144) (lf 1044946177512521798) (lf 2214846491)) (node (lf 12416639157) (lf 1080949679992864796) (lf 12416639157) (lf 12416639157)) (node (lf 195719848542244) (lf 117654455844950) (lf 195719848542244) (lf 195719848542244)) (node (lf 3375413) (lf 8191291194421656813580) (lf 3375413) (lf 3375413)))) (node (node (node (lf 872488965) (lf 3375473) (lf 6493992586751244533782) (lf 872488965)) (node (lf 12148121765) (lf 126452293746699) (lf 12148121765) (lf 12148121765)) (node (lf 7121298999747529801888) (lf 8486322028001467220020) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 110621361578709332299202606) (lf 1044912088490803208) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 1695903) (lf 810733698323546123) (lf 7674593220167616217120) (lf 1695903)) (node (lf 1351104630041640972) (lf 963853888912949272) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 7449862223) (lf 100062001168438) (lf 7449862223) (lf 7449862223)) (node (lf 16712130743) (lf 7305676339897124077576) (lf 16712130743) (lf 16712130743))) (node (node (lf 13745439023113) (lf 98964502642699) (lf 891813892698193962) (lf 13745439023113)) (node (lf 1466419) (lf 810733703289798684) (lf 1466419) (lf 1466419)) (node (lf 14899962058) (lf 1080969471202197568) (lf 14899962058) (lf 14899962058)) (node (lf 3326223) (lf 6125039685380314759180) (lf 3326223) (lf 3326223))) (node (node (lf 14966579355) (lf 981902375571374166) (lf 14966579355) (lf 14966579355)) (node (lf 12819341483) (lf 1116978477951549468) (lf 12819341483) (lf 12819341483)) (node (lf 135805726957799) (lf 1117010363788755030) (lf 135805726957799) (lf 135805726957799)) (node (lf 3375425) (lf 127553683800084) (lf 3375425) (lf 3375425)))) (node (node (node (lf 40133852209157) (lf 3473785) (lf 909828289865531414) (lf 40133852209157)) (node (lf 15503646887) (lf 702645111464624152) (lf 15503646887) (lf 15503646887)) (node (lf 56630687899719) (lf 1035926877187407924) (lf 56630687899719) (lf 56630687899719)) (node (lf 62129856716849) (lf 5903633718300100444168) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 11879456909) (lf 1053928081825431563) (lf 1071957877122252832) (lf 11879456909)) (node (lf 1433647) (lf 981868288362102808) (lf 1433647) (lf 1433647)) (node (lf 62128917192777) (lf 8634058111277509328950) (lf 62128917192777) (lf 62128917192777)) (node (lf 2105581) (lf 7305766411889671651336) (lf 2105581) (lf 2105581))) (node (node (lf 10404098780955983101962) (lf 1080963975187660854) (lf 7674737344151785357360) (lf 10404098780955983101962)) (node (lf 169328347856932) (lf 864776897073512476) (lf 169328347856932) (lf 169328347856932)) (node (lf 69825364451407) (lf 1035947767908483144) (lf 69825364451407) (lf 69825364451407)) (node (lf 3277083) (lf 7305658327697637818380) (lf 3277083) (lf 3277083))) (node (node (lf 87045020344130017658339344) (lf 119855827943514) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 1548445) (lf 864785691287486508) (lf 1548445) (lf 1548445)) (node (lf 9076843046387410583718) (lf 8855491117547673960538) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3162443) (lf 101166210138132) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1663115) (lf 117656804573195) (lf 1071984264730230806) (lf 1663115)) (node (lf 12416491657) (lf 9150359763266782461976) (lf 12416491657) (lf 12416491657)) (node (lf 180325276262408) (lf 8855419039062914973748) (lf 180325276262408) (lf 180325276262408)) (node (lf 141303419314353) (lf 7305604282303086018568) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 5570224147) (lf 94567328907308) (lf 1044931881579446308) (lf 5570224147)) (node (lf 12819226795) (lf 83571340247064) (lf 12819226795) (lf 12819226795)) (node (lf 52232641470487) (lf 9150666024534118629430) (lf 52232641470487) (lf 52232641470487)) (node (lf 3195139) (lf 693631310173995020) (lf 3195139) (lf 3195139))) (node (node (lf 15944730714125) (lf 105559827677195) (lf 127556637884486) (lf 15944730714125)) (node (lf 101717107957911) (lf 963856088875843612) (lf 101717107957911) (lf 101717107957911)) (node (lf 6510223393) (lf 1053968763756265544) (lf 6510223393) (lf 6510223393)) (node (lf 3309863) (lf 855785093665898508) (lf 3309863) (lf 3309863))) (node (node (lf 864779649745617040) (lf 9328951392) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 11732696719620923834398) (lf 8486466138791496826924) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 130307900137643) (lf 1117021358502264928) (lf 130307900137643) (lf 130307900137643)) (node (lf 3490135) (lf 104465953177620) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 286731) (lf 3457383) (lf 130857453862932) (lf 286731)) (node (lf 29140078338083) (lf 131948912345099) (lf 29140078338083) (lf 29140078338083)) (node (lf 106115691389089) (lf 8855473077860397006892) (lf 106115691389089) (lf 106115691389089)) (node (lf 62129856897071) (lf 5534653800828964536328) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 1187979) (lf 83569326358539) (lf 6125057710773940551712) (lf 1187979)) (node (lf 15772000427) (lf 8855256894083166552088) (lf 15772000427) (lf 15772000427)) (node (lf 1941645) (lf 1080962875072053300) (lf 1941645) (lf 1941645)) (node (lf 8523817079) (lf 6272640657369000624136) (lf 8523817079) (lf 8523817079))) (node (node (lf 100615582834835) (lf 98962757812235) (lf 1044939578295173158) (lf 100615582834835)) (node (lf 132504104607919) (lf 774704906270769180) (lf 132504104607919) (lf 132504104607919)) (node (lf 1761433) (lf 8634058116775067467840) (lf 1761433) (lf 1761433)) (node (lf 3326217) (lf 7305586270103599759372) (lf 3326217) (lf 3326217))) (node (node (lf 2080595991) (lf 9328951368) (lf 1044957172628963398) (lf 2080595991)) (node (lf 12416639129) (lf 1053928081826021404) (lf 12416639129) (lf 12416639129)) (node (lf 61029808365639) (lf 1117010363385905238) (lf 61029808365639) (lf 61029808365639)) (node (lf 3506485) (lf 765694402843820052) (lf 3506485) (lf 3506485)))) (node (node (node (lf 2483134469) (lf 3482023) (lf 1044925283570057238) (lf 2483134469)) (node (lf 56628540137507) (lf 1117021358502264843) (lf 56628540137507) (lf 56628540137507)) (node (lf 9445602264933327044768) (lf 864790089333997620) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 132507192090799) (lf 738665108095533064) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1140957193) (lf 85766739034123) (lf 7453250305681208459296) (lf 1140957193)) (node (lf 103915460059301) (lf 1035911484024619032) (lf 103915460059301) (lf 103915460059301)) (node (lf 16040730831) (lf 1080963973643829302) (lf 16040730831) (lf 16040730831)) (node (lf 1117028512710705334) (lf 7305703361494888349704) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 1261025489527685128) (lf 864791188308672523) (lf 127555698245674) (lf 1261025489527685128)) (node (lf 3691405347) (lf 8043600157037493141532) (lf 3691405347) (lf 3691405347)) (node (lf 794715) (lf 1035933475868033088) (lf 794715) (lf 794715)) (node (lf 3277077) (lf 7305631306099873546252) (lf 3277077) (lf 3277077))) (node (node (lf 8191210140627843104918) (lf 117656804687958) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 12819259563) (lf 810742497637990444) (lf 12819259563) (lf 12819259563)) (node (lf 135805324288167) (lf 1080983764853325914) (lf 135805324288167) (lf 135805324288167)) (node (lf 3522881) (lf 101165807435796) (lf 3522881) (lf 3522881)))) (node (node (node (lf 9740205138888510980100) (lf 3219847) (lf 1071957876451164182) (lf 9740205138888510980100)) (node (lf 12416508069) (lf 9150287705672744402968) (lf 12416508069) (lf 12416508069)) (node (lf 98531217821735768226848774) (lf 98964502806580) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 202317723467824) (lf 6493929528659879837704) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 14026940553) (lf 1116978477548142603) (lf 1044943975939096608) (lf 14026940553)) (node (lf 7449485359) (lf 9150566928849641881624) (lf 7449485359) (lf 7449485359)) (node (lf 12396716465226540187664) (lf 100062269800502) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 69826438225983) (lf 7674737322161552801800) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 10671595675) (lf 100064887291958) (lf 1044946176036126768) (lf 10671595675)) (node (lf 103366442524850) (lf 9150449837458353291292) (lf 103366442524850) (lf 103366442524850)) (node (lf 105785658228184424664121374) (lf 119855223881800) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3178785) (lf 6494019602851450667020) (lf 3178785) (lf 3178785))) (node (node (lf 87046201075363972785569808) (lf 1053962166686400523) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 12685058221) (lf 8855301941074556616748) (lf 12685058221) (lf 12685058221)) (node (lf 16175145191) (lf 1080983765792981082) (lf 16175145191) (lf 16175145191)) (node (lf 3293515) (lf 127554489204756) (lf 3293515) (lf 3293515)))) (node (node (node (lf 9887652990688889487364) (lf 702645113813434392) (lf 1044923084815204378) (lf 9887652990688889487364)) (node (lf 15637881009) (lf 7896017195049270280216) (lf 15637881009) (lf 15637881009)) (node (lf 12175256455500754599946) (lf 1035926877187604532) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 9445818464107210014896) (lf 6051252706886319079432) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 97866870866067) (lf 1035922479140667403) (lf 7305766427282834440228) (lf 97866870866067)) (node (lf 16040583343) (lf 1053925884144992280) (lf 16040583343) (lf 16040583343)) (node (lf 12618104422856248672326) (lf 105559559307328) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3285391) (lf 765688905285664780) (lf 3285391) (lf 3285391))) (node (node (lf 1946329101) (lf 1080969472745799744) (lf 999913478834339920) (lf 1946329101)) (node (lf 101717107859607) (lf 9150548916650155622428) (lf 101717107859607) (lf 101717107859607)) (node (lf 7181475939) (lf 1117021358502264904) (lf 7181475939) (lf 7181475939)) (node (lf 3244331) (lf 999900281742016524) (lf 3244331) (lf 3244331))) (node (node (lf 2885984291) (lf 128649974775819) (lf 2885984291) (lf 2885984291)) (node (lf 12953575599) (lf 981879283209945132) (lf 12953575599) (lf 12953575599)) (node (lf 129207851638955) (lf 136347898544224) (lf 129207851638955) (lf 129207851638955)) (node (lf 3277151) (lf 122058139484180) (lf 3277151) (lf 3277151))))) (node (node (node (node (lf 548899) (lf 3441003) (lf 6125039690877872898070) (lf 548899)) (node (lf 55528894275589) (lf 9060728932) (lf 55528894275589) (lf 55528894275589)) (node (lf 141300197744801) (lf 1080958477025542188) (lf 141300197744801) (lf 141300197744801)) (node (lf 61030076833871) (lf 6272523563778688778248) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 1695889) (lf 1035911484024225803) (lf 7010501426313609642016) (lf 1695889)) (node (lf 8633859947400709554314) (lf 8043645190834743672856) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 5436465223) (lf 864791190456238134) (lf 5436465223) (lf 5436465223)) (node (lf 8523800679) (lf 7305658325498614562824) (lf 8523800679) (lf 8523800679))) (node (node (lf 118209782145171) (lf 1053941277911760948) (lf 1044943976341749798) (lf 118209782145171)) (node (lf 106114751766673) (lf 7896017197248293535772) (lf 106114751766673) (lf 106114751766673)) (node (lf 6376087635) (lf 105559827939392) (lf 6376087635) (lf 6376087635)) (node (lf 3260685) (lf 6051225687487578062860) (lf 3260685) (lf 3260685))) (node (node (lf 6375596055) (lf 128651921014856) (lf 1044957173300052048) (lf 6375596055)) (node (lf 106115288703129) (lf 8634112140179386712092) (lf 106115288703129) (lf 106115288703129)) (node (lf 65427854647335) (lf 1080981565830103126) (lf 65427854647335) (lf 65427854647335)) (node (lf 3424567) (lf 936831191234035732) (lf 3424567) (lf 3424567)))) (node (node (node (lf 188423) (lf 3424627) (lf 1044926383081701398) (lf 188423)) (node (lf 10847144912192639614982) (lf 136347898544139) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 6644359235) (lf 8486367063997741006900) (lf 6644359235) (lf 6644359235)) (node (lf 131407411994799) (lf 855758700151996424) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 2214731785) (lf 85770967449628) (lf 7674638256163890004000) (lf 2214731785)) (node (lf 103915728511117) (lf 83571340017688) (lf 103915728511117) (lf 103915728511117)) (node (lf 14966972615) (lf 963870382527004726) (lf 14966972615) (lf 14966972615)) (node (lf 25233924214) (lf 1044931879700398088) (lf 25233924214) (lf 25233924214))) (node (node (lf 10805780631) (lf 963870384875814966) (lf 7674755355251759988778) (lf 10805780631)) (node (lf 12148170899) (lf 8633895967397272535068) (lf 12148170899) (lf 12148170899)) (node (lf 1826911) (lf 117654455763016) (lf 1826911) (lf 1826911)) (node (lf 3277079) (lf 6272631652368769122316) (lf 3277079) (lf 3277079))) (node (node (lf 53330676293663) (lf 1035945571368353878) (lf 53330676293663) (lf 53330676293663)) (node (lf 104466222563498) (lf 819749695013699628) (lf 104466222563498) (lf 104466222563498)) (node (lf 127008828350631) (lf 1053962166686482522) (lf 127008828350631) (lf 127008828350631)) (node (lf 3211591) (lf 127554086502420) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1138699) (lf 3408255) (lf 8191246163922941165590) (lf 1138699)) (node (lf 11879637129) (lf 774702703623634968) (lf 11879637129) (lf 11879637129)) (node (lf 126457663250566) (lf 8486466143189543338036) (lf 126457663250566) (lf 126457663250566)) (node (lf 132507192074417) (lf 7453160220494521352200) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 7674638256168252833928) (lf 864785690750451723) (lf 1044957170078826528) (lf 7674638256168252833928)) (node (lf 4228243495) (lf 1053925882802733080) (lf 4228243495) (lf 4228243495)) (node (lf 16174948497) (lf 100064014630966) (lf 16174948497) (lf 16174948497)) (node (lf 1720444884026638398) (lf 8191264170624869285896) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 14698127515) (lf 105562444988480) (lf 909831590682116158) (lf 14698127515)) (node (lf 1499191) (lf 85768618442780) (lf 1499191) (lf 1499191)) (node (lf 1004422578034032798) (lf 131948912312392) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3326241) (lf 7453250294686092181516) (lf 3326241) (lf 3326241))) (node (node (lf 88521223381137) (lf 1117012563684425818) (lf 88521223381137) (lf 88521223381137)) (node (lf 35738356211759) (lf 94564711465004) (lf 35738356211759) (lf 35738356211759)) (node (lf 1925227) (lf 131948912345184) (lf 1925227) (lf 1925227)) (node (lf 3244369) (lf 909820588183601172) (lf 3244369) (lf 3244369)))) (node (node (node (lf 11611021453) (lf 810731505138958360) (lf 7453250302382673575962) (lf 11611021453)) (node (lf 1044936280432230564) (lf 8486313005409049673752) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 14698537163) (lf 98964503003188) (lf 14698537163) (lf 14698537163)) (node (lf 9445818463007429755056) (lf 828750301493461000) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 10182836929063844724740) (lf 864790088797028363) (lf 1044949473765752868) (lf 10182836929063844724740)) (node (lf 62126769446959) (lf 6641602571436743295004) (lf 62126769446959) (lf 62126769446959)) (node (lf 14967038151) (lf 1080969471201968192) (lf 14967038151) (lf 14967038151)) (node (lf 3350935) (lf 891789696731086860) (lf 3350935) (lf 3350935))) (node (node (lf 103914386186381) (lf 105561572507659) (lf 130857454469230) (lf 103914386186381)) (node (lf 135802505322647) (lf 8486484144393913319452) (lf 135802505322647) (lf 135802505322647)) (node (lf 7181459523) (lf 136347898544200) (lf 7181459523) (lf 7181459523)) (node (lf 3440941) (lf 7453340366678639755276) (lf 3440941) (lf 3440941))) (node (node (lf 6644097059) (lf 136347495694347) (lf 6644097059) (lf 6644097059)) (node (lf 12819292335) (lf 8855419034664868462636) (lf 12819292335) (lf 12819292335)) (node (lf 1062978719843958954) (lf 126452293746788) (lf 1062978719843958954) (lf 1062978719843958954)) (node (lf 3440993) (lf 127556100014100) (lf 3440993) (lf 3440993)))))) (node (node (node (node (node (lf 90117) (lf 3424613) (lf 1071965570347876372) (lf 90117)) (node (lf 11476983971) (lf 126452897726564) (lf 11476983971) (lf 11476983971)) (node (lf 175926223028272) (lf 1053936877919010860) (lf 175926223028272) (lf 175926223028272)) (node (lf 1974509) (lf 9150639029324633423974) (lf 1974509) (lf 1974509))) (node (node (lf 647185) (lf 83567715745803) (lf 936849887898239002) (lf 647185)) (node (lf 1400875) (lf 819738699897421848) (lf 1400875) (lf 1400875)) (node (lf 1712331) (lf 8634112153373526245428) (lf 1712331) (lf 1712331)) (node (lf 679987) (lf 8191075019440519381000) (lf 679987) (lf 679987))) (node (node (lf 47832447000599) (lf 981883680853491723) (lf 891813892429758502) (lf 47832447000599)) (node (lf 11215908654132681342992) (lf 8043555121041219354652) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 16577650839) (lf 8486466149786613104704) (lf 16577650839) (lf 16577650839)) (node (lf 3547567) (lf 1071933684510261260) (lf 3547567) (lf 3547567))) (node (node (lf 103364630364300) (lf 119855827861576) (lf 1044957172092092478) (lf 103364630364300)) (node (lf 9076653869361651826838) (lf 85768618639388) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 128658297348258) (lf 8855419057754612645974) (lf 128658297348258) (lf 128658297348258)) (node (lf 3244337) (lf 8191264172823892541452) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1335435) (lf 3285391) (lf 8191075027137100775446) (lf 1335435)) (node (lf 10773348927599370608644) (lf 1117019160485757030) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 141300197695665) (lf 8043600170231632674868) (lf 141300197695665) (lf 141300197695665)) (node (lf 69826438291503) (lf 7453115184498247565320) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1433735) (lf 83571944439832) (lf 6494001599448057430048) (lf 1433735)) (node (lf 26941055082509) (lf 8855301930079440338968) (lf 26941055082509) (lf 26941055082509)) (node (lf 7449731147) (lf 864791192469504054) (lf 7449731147) (lf 7449731147)) (node (lf 7986667575) (lf 8781397851398063046664) (lf 7986667575) (lf 7986667575))) (node (node (lf 7896026205551422750854) (lf 1080962874132037643) (lf 1044957170481479718) (lf 7896026205551422750854)) (node (lf 16174686353) (lf 8633886960198017777692) (lf 16174686353) (lf 16174686353)) (node (lf 52232909840411) (lf 105561572769856) (lf 52232909840411) (lf 52232909840411)) (node (lf 3244303) (lf 1044919785340747788) (lf 3244303) (lf 3244303))) (node (node (lf 14966595743) (lf 136348502523976) (lf 14966595743) (lf 14966595743)) (node (lf 16711688377) (lf 1053928083168247836) (lf 16711688377) (lf 16711688377)) (node (lf 131407277777123) (lf 1035945570495938646) (lf 131407277777123) (lf 131407277777123)) (node (lf 3309887) (lf 101165404733460) (lf 3309887) (lf 3309887)))) (node (node (node (lf 1368199) (lf 3408249) (lf 7674638250666331865110) (lf 1368199)) (node (lf 15503515811) (lf 7895909108658213191704) (lf 15503515811) (lf 15503515811)) (node (lf 56629748359235) (lf 981883680853655604) (lf 56629748359235) (lf 56629748359235)) (node (lf 1080995317645164718) (lf 127552475791368) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 5436219409) (lf 1035913685262712860) (lf 936849888300892192) (lf 5436219409)) (node (lf 8707709976289488486540) (lf 8855401009271242670104) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 53331750412361) (lf 981884780768084022) (lf 53331750412361) (lf 53331750412361)) (node (lf 17249018041) (lf 999900281473581064) (lf 17249018041) (lf 17249018041))) (node (node (lf 12416393353) (lf 100064887078966) (lf 999900284157935664) (lf 12416393353)) (node (lf 1466515) (lf 7896071240443822080028) (lf 1466515) (lf 1466515)) (node (lf 69825498701903) (lf 117656200593480) (lf 69825498701903) (lf 69825498701903)) (node (lf 3162395) (lf 8781388846397831544844) (lf 3162395) (lf 3162395))) (node (node (lf 53330676293661) (lf 119853210615819) (lf 53330676293661) (lf 53330676293661)) (node (lf 1581245) (lf 8633895976193365557292) (lf 1581245) (lf 1581245)) (node (lf 9076870068535266394310) (lf 8855473103149164445786) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3424585) (lf 127554354970644) (lf 3424585) (lf 3424585)))) (node (node (node (lf 1155211) (lf 83571943604235) (lf 1044949472826228758) (lf 1155211)) (node (lf 12416589989) (lf 8486276976612030644248) (lf 12416589989) (lf 12416589989)) (node (lf 180325276262470) (lf 981883681524891700) (lf 180325276262470) (lf 180325276262470)) (node (lf 132507057856689) (lf 5903651732698609958920) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 5570207763) (lf 94564442800135) (lf 7453250307880231714852) (lf 5570207763)) (node (lf 12819243183) (lf 1053925882802765848) (lf 12819243183) (lf 12819243183)) (node (lf 6107586627) (lf 9150620988537844842550) (lf 6107586627) (lf 6107586627)) (node (lf 141303889133760) (lf 8781650052977196253192) (lf 141303889133760) (lf 141303889133760))) (node (node (lf 1286173) (lf 981890281211904064) (lf 909835988728627270) (lf 1286173)) (node (lf 11437512784544503578662) (lf 85770363273244) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 6510338129) (lf 131948912345160) (lf 6510338129) (lf 6510338129)) (node (lf 3211559) (lf 7305703363693911605260) (lf 3211559) (lf 3211559))) (node (node (lf 725166411895472272) (lf 6711672839) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 69823216672815) (lf 8043744281021662281772) (lf 69823216672815) (lf 69823216672815)) (node (lf 1630363545428901930) (lf 1117019159478976608) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 3359063) (lf 936845484885409812) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 286727) (lf 3359079) (lf 127557308121108) (lf 286727)) (node (lf 15235113123) (lf 128652189450340) (lf 15235113123) (lf 15235113123)) (node (lf 106115691421881) (lf 1053936877919043628) (lf 106115691421881) (lf 106115691421881)) (node (lf 62129856929895) (lf 1117021358905032810) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 647199) (lf 981868287690473483) (lf 7674737332057157451802) (lf 647199)) (node (lf 11745468587) (lf 819738701776470040) (lf 11745468587) (lf 11745468587)) (node (lf 15906463885) (lf 9150639001836842729524) (lf 15906463885) (lf 15906463885)) (node (lf 1859763) (lf 7453223270889304653832) (lf 1859763) (lf 1859763))) (node (node (lf 84023517438318590189256710) (lf 98962489376779) (lf 127555698212902) (lf 84023517438318590189256710)) (node (lf 132503030849709) (lf 8633850931400998748188) (lf 132503030849709) (lf 132503030849709)) (node (lf 135804116066455) (lf 981890278326222912) (lf 135804116066455) (lf 135804116066455)) (node (lf 3227913) (lf 6124994649384040972300) (lf 3227913) (lf 3227913))) (node (node (lf 2214846487) (lf 9328918600) (lf 8781560015069509140550) (lf 2214846487)) (node (lf 12953526455) (lf 1116978477548699676) (lf 12953526455) (lf 12953526455)) (node (lf 195719848542244) (lf 1035945568885276758) (lf 195719848542244) (lf 195719848542244)) (node (lf 3391797) (lf 1044949472155140108) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1409359877) (lf 3408241) (lf 828752501456273430) (lf 1409359877)) (node (lf 98967590576290) (lf 1080992562489983082) (lf 98967590576290) (lf 98967590576290)) (node (lf 9445602264933595545776) (lf 8633895980591412068404) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 110621361574202983892762670) (lf 675614712372822024) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 1695919) (lf 819740903416971292) (lf 1044926383752790048) (lf 1695919)) (node (lf 1351106279510409228) (lf 981868287690866712) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 14027448523) (lf 100062269603894) (lf 14027448523) (lf 14027448523)) (node (lf 16577781975) (lf 7453250292487068925960) (lf 16577781975) (lf 16577781975))) (node (node (lf 18143619768329) (lf 98965375664180) (lf 909828291207708714) (lf 18143619768329)) (node (lf 3691421747) (lf 7084369465202851627036) (lf 3691421747) (lf 3691421747)) (node (lf 14899962010) (lf 1116998268758032448) (lf 14899962010) (lf 14899962010)) (node (lf 3178773) (lf 6272613637970259607564) (lf 3178773) (lf 3178773))) (node (node (lf 12819095703) (lf 981902372551442443) (lf 12819095703) (lf 12819095703)) (node (lf 12819341467) (lf 810742495758942252) (lf 12819341467) (lf 12819341467)) (node (lf 131407277777095) (lf 119853479100506) (lf 131407277777095) (lf 131407277777095)) (node (lf 3408193) (lf 738678302235164692) (lf 3408193) (lf 3408193)))) (node (node (node (lf 40133852274697) (lf 3506553) (lf 936849887629803542) (lf 40133852274697)) (node (lf 127005875298467) (lf 8486204919017992585240) (lf 127005875298467) (lf 127005875298467)) (node (lf 98530627489893313900199942) (lf 1053941275965325364) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 202317723713616) (lf 6051207670890045292552) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 14026940557) (lf 1080949681536499740) (lf 7305766425083811184672) (lf 14026940557)) (node (lf 3288719403) (lf 8486484142194890063896) (lf 3288719403) (lf 3288719403)) (node (lf 53331750363153) (lf 8855419040162426601526) (lf 53331750363153) (lf 53331750363153)) (node (lf 2105533) (lf 8191210127429340741640) (lf 2105533) (lf 2105533))) (node (node (lf 85232590831888008332066826) (lf 1116992772206690358) (lf 8191246178216592326704) (lf 85232590831888008332066826)) (node (lf 169328347856916) (lf 8486367050803601473564) (lf 169328347856916) (lf 169328347856916)) (node (lf 69825364451359) (lf 1053962166686400584) (lf 69825364451359) (lf 69825364451359)) (node (lf 3293467) (lf 7453232280287582666764) (lf 3293467) (lf 3293467))) (node (node (lf 87046200935750735069642768) (lf 119853479051275) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 12953559221) (lf 8043645201829859950636) (lf 12953559221) (lf 12953559221)) (node (lf 9076870068535266164902) (lf 9150639022727563657306) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3195211) (lf 891803990382395412) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1155085) (lf 9060483083) (lf 6051252716781923729434) (lf 1155085)) (node (lf 15637880997) (lf 774702707247513624) (lf 15637880997) (lf 15637880997)) (node (lf 1663051) (lf 9150566944242804670516) (lf 1663051) (lf 1663051)) (node (lf 132506789224625) (lf 8191047997842755108872) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 10403111059) (lf 94564711235591) (lf 936849888569327652) (lf 10403111059)) (node (lf 16040452267) (lf 8855473066865280729112) (lf 16040452267) (lf 16040452267)) (node (lf 47834326425623) (lf 1080963974583681078) (lf 47834326425623) (lf 47834326425623)) (node (lf 3219847) (lf 720652908340871180) (lf 3219847) (lf 3219847))) (node (node (lf 18143888187405) (lf 105562445217856) (lf 1071965575314260038) (lf 18143888187405)) (node (lf 105015777091751) (lf 8486466129995403804700) (lf 105015777091751) (lf 105015777091751)) (node (lf 1585320401457250336) (lf 1080990361923141704) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3326247) (lf 891813890684928012) (lf 3326247) (lf 3326247))) (node (node (lf 864779649611399312) (lf 126452897726560) (lf 864779649611399312) (lf 864779649611399312)) (node (lf 96114251527134608588390430) (lf 8634040091381441675308) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 131407411962059) (lf 128651317035104) (lf 131407411962059) (lf 131407411962059)) (node (lf 3391835) (lf 108863999754260) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 548875) (lf 3539303) (lf 7305604289999667413014) (lf 548875)) (node (lf 55528894275619) (lf 131950724382820) (lf 55528894275619) (lf 55528894275619)) (node (lf 141300197744825) (lf 1035922480751755308) (lf 141300197744825) (lf 141300197744825)) (node (lf 69826572574799) (lf 5682227753418909384712) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 1187975) (lf 83572212629528) (lf 6272631663363885400096) (lf 1187975)) (node (lf 11745452195) (lf 819738703521300504) (lf 11745452195) (lf 11745452195)) (node (lf 129756332376204) (lf 1116991672091082804) (lf 129756332376204) (lf 129756332376204)) (node (lf 8121147495) (lf 6494001586253917896712) (lf 8121147495) (lf 8121147495))) (node (node (lf 100615985504407) (lf 98965375451188) (lf 7453376409769309945894) (lf 100615985504407)) (node (lf 12953460909) (lf 6715425576528734748700) (lf 12953460909) (lf 12953460909)) (node (lf 2039961) (lf 8855419045659984740416) (lf 2039961) (lf 2039961)) (node (lf 3178765) (lf 7674521151578461880332) (lf 3178765) (lf 3178765))) (node (node (lf 4228112411) (lf 126452897726536) (lf 1071984267951456326) (lf 4228112411)) (node (lf 16711622839) (lf 1080949679992897564) (lf 16711622839) (lf 16711622839)) (node (lf 61029808365607) (lf 117656200675414) (lf 61029808365607) (lf 61029808365607)) (node (lf 3522869) (lf 101165136265236) (lf 3522869) (lf 3522869)))) (node (node (node (lf 2483200005) (lf 3539313) (lf 828753600967917590) (lf 2483200005)) (node (lf 56628540203047) (lf 128651317035019) (lf 56628540203047) (lf 56628540203047)) (node (lf 9445602263833815416992) (lf 8043645206227906461748) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 132507192058063) (lf 747672307484491784) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 2214731789) (lf 981870486713761803) (lf 1044928582776078368) (lf 2214731789)) (node (lf 95119232770189) (lf 1053925882802536472) (lf 95119232770189) (lf 95119232770189)) (node (lf 13893198023) (lf 100064014434358) (lf 13893198023) (lf 13893198023)) (node (lf 2039929) (lf 7453277314084833198088) (lf 2039929) (lf 2039929))) (node (node (lf 1261025489527668744) (lf 864791193341919286) (lf 7453376411968333201450) (lf 1261025489527668744)) (node (lf 12282405043) (lf 819740900531290140) (lf 12282405043) (lf 12282405043)) (node (lf 745501) (lf 8855491103254022799424) (lf 745501) (lf 745501)) (node (lf 3162391) (lf 7453205258689818394636) (lf 3162391) (lf 3162391))) (node (node (lf 1318945) (lf 117654455762955) (lf 1318945) (lf 1318945)) (node (lf 12819259547) (lf 8855247897879028072492) (lf 12819259547) (lf 12819259547)) (node (lf 128108608413863) (lf 1117012562409160794) (lf 128108608413863) (lf 128108608413863)) (node (lf 3547567) (lf 891800691847462932) (lf 3547567) (lf 3547567)))) (node (node (node (lf 9740205143287027277830) (lf 3416479) (lf 7305766419586253045782) (lf 9740205143287027277830)) (node (lf 11208532105) (lf 702645113209454616) (lf 11208532105) (lf 11208532105)) (node (lf 98531217821735768159698950) (lf 8043744285419708792884) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 132507192107241) (lf 828744803935240200) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 11879587985) (lf 85770362912779) (lf 7674755349754201849888) (lf 11879587985)) (node (lf 3154468903) (lf 981868290106933272) (lf 3154468903) (lf 3154468903)) (node (lf 12396716473473078771728) (lf 1053942375477149750) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 1720444884563640414) (lf 8191246156226359771144) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 120407194837147) (lf 105557948628999) (lf 1044949474571059248) (lf 120407194837147)) (node (lf 101167217918116) (lf 864776898818342940) (lf 101167217918116) (lf 101167217918116)) (node (lf 122610245099727) (lf 6711672904) (lf 122610245099727) (lf 122610245099727)) (node (lf 3211553) (lf 828755799320117260) (lf 3211553) (lf 3211553))) (node (node (lf 88521357631641) (lf 1080983766665396314) (lf 88521357631641) (lf 88521357631641)) (node (lf 12685058205) (lf 963864884029227052) (lf 12685058205) (lf 12685058205)) (node (lf 16712016103) (lf 1117012562812010586) (lf 16712016103) (lf 16712016103)) (node (lf 3342667) (lf 1071947978161569812) (lf 3342667) (lf 3342667)))) (node (node (node (lf 9887652997286160605194) (lf 702645114081869848) (lf 7453223280784909303834) (lf 9887652997286160605194)) (node (lf 15637815433) (lf 8043591147639215128600) (lf 15637815433) (lf 15637815433)) (node (lf 12175328513094792527882) (lf 1053941275965521972) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 8892402629997261095088) (lf 6125039683181291503624) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 29139004465171) (lf 1053936877918584843) (lf 7674737337554715590692) (lf 29139004465171)) (node (lf 8781505959783715651750) (lf 9150666008041444212760) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 12618104422856248672278) (lf 105559827742784) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3293443) (lf 792710503452540940) (lf 3293443) (lf 3293443))) (node (node (lf 10477894764999764770828) (lf 1080969471201902603) (lf 127557308973136) (lf 10477894764999764770828)) (node (lf 135802102669463) (lf 963856090620674076) (lf 135802102669463) (lf 135802102669463)) (node (lf 6778806339) (lf 128651317035080) (lf 6778806339) (lf 6778806339)) (node (lf 3309867) (lf 127555697999884) (lf 3309867) (lf 3309867))) (node (node (lf 6644080675) (lf 131950455947360) (lf 6644080675) (lf 6644080675)) (node (lf 12953575583) (lf 981879283478380588) (lf 12953575583) (lf 12953575583)) (node (lf 1071986469458690250) (lf 1053968763756265572) (lf 1071986469458690250) (lf 1071986469458690250)) (node (lf 3318163) (lf 15570763796) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3457387) (lf 6493974572352735019030) (lf 77978150488493595035746308)) (node (lf 10773132750418740527108) (lf 8456536075) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 106115557171377) (lf 1116987274044571692) (lf 106115557171377) (lf 106115557171377)) (node (lf 61030076833839) (lf 6493884492663606050824) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 1302667) (lf 1053925884748972056) (lf 7305649331493499338784) (lf 1302667)) (node (lf 1417261) (lf 864774697781821464) (lf 1417261) (lf 1417261)) (node (lf 6376005711) (lf 864791190724673590) (lf 6376005711) (lf 6376005711)) (node (lf 8523800663) (lf 7453232278088559411208) (lf 8523800663) (lf 8523800663))) (node (node (lf 6715326495144419672198) (lf 1053941275965161483) (lf 7674755353052736733222) (lf 6715326495144419672198)) (node (lf 132504104607917) (lf 8043591149838238384156) (lf 132504104607917) (lf 132504104607917)) (node (lf 6376087627) (lf 1035933474257371200) (lf 6376087627) (lf 6376087627)) (node (lf 3293453) (lf 6272586616372495335436) (lf 3293453) (lf 3293453))) (node (node (lf 6375858207) (lf 131948912115719) (lf 1071984269562069086) (lf 6375858207)) (node (lf 136902151184565) (lf 9150620974244193681436) (lf 136902151184565) (lf 136902151184565)) (node (lf 13208400242012121219142) (lf 1117010363385938006) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3473719) (lf 999881586956746772) (lf 3473719) (lf 3473719)))) (node (node (node (lf 319495) (lf 3473779) (lf 828755799991205910) (lf 319495)) (node (lf 10847144912193109417990) (lf 6346382606463792283672) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 5570650179) (lf 8633941016587685855284) (lf 5570650179) (lf 5570650179)) (node (lf 1080995317913796814) (lf 891787497707831304) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 3288473609) (lf 85768349646859) (lf 1044931881311010848) (lf 3288473609)) (node (lf 103915460010125) (lf 8043744270026546003992) (lf 103915460010125) (lf 103915460010125)) (node (lf 16040714439) (lf 8486466144289054965814) (lf 16040714439) (lf 16040714439)) (node (lf 3080313) (lf 855785093397463048) (lf 3080313) (lf 3080313))) (node (node (lf 10268893321) (lf 981884780365135883) (lf 8781559999676346351658) (lf 10268893321)) (node (lf 1499315) (lf 8855256896282189807644) (lf 1499315) (lf 1499315)) (node (lf 53332690034775) (lf 1035945568885194824) (lf 53332690034775) (lf 53332690034775)) (node (lf 3293463) (lf 7010501415318493364236) (lf 3293463) (lf 3293463))) (node (node (lf 35736342732825) (lf 1080981567373705302) (lf 35736342732825) (lf 35736342732825)) (node (lf 104466222563482) (lf 8043600165833586163756) (lf 104466222563482) (lf 104466222563482)) (node (lf 135805726941383) (lf 1080983764853358682) (lf 135805726941383) (lf 135805726941383)) (node (lf 3227975) (lf 1071944679626637332) (lf 3227975) (lf 3227975)))) (node (node (node (lf 106507) (lf 3441023) (lf 1044943975268007958) (lf 106507)) (node (lf 15637815463) (lf 7895981166252251250712) (lf 15637815463) (lf 15637815463)) (node (lf 126458200121478) (lf 8634040095779488186420) (lf 126458200121478) (lf 126458200121478)) (node (lf 141303419363537) (lf 7674521149379438624776) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 1204243) (lf 94567060275244) (lf 1071984265401319456) (lf 1204243)) (node (lf 7449468967) (lf 1080947480969609240) (lf 7449468967) (lf 7449468967)) (node (lf 131955422773392) (lf 1053942375477182518) (lf 131955422773392) (lf 131955422773392)) (node (lf 14093884494345342271550) (lf 1044946173351772168) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 10671579283) (lf 963875882433953856) (lf 936853188446388286) (lf 10671579283)) (node (lf 34638307680279) (lf 1035913683047874588) (lf 34638307680279) (lf 34638307680279)) (node (lf 122610177982622) (lf 136347495694408) (lf 122610177982622) (lf 122610177982622)) (node (lf 3178789) (lf 7674611223571009454092) (lf 3178789) (lf 3178789))) (node (node (lf 106113677893785) (lf 119855223881735) (lf 106113677893785) (lf 106113677893785)) (node (lf 35738356211743) (lf 1035922479140896812) (lf 35738356211743) (lf 35738356211743)) (node (lf 61030076801099) (lf 136347495727200) (lf 61030076801099) (lf 61030076801099)) (node (lf 3260753) (lf 127554757672980) (lf 3260753) (lf 3260753)))) (node (node (node (lf 11611119757) (lf 819738704125280280) (lf 7305703371390492999706) (lf 11611119757)) (node (lf 1044931881714614408) (lf 8633886957998994522136) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 15772278987) (lf 1035926877187637300) (lf 15772278987) (lf 15772278987)) (node (lf 974947) (lf 7010483398720960593928) (lf 974947) (lf 974947))) (node (node (lf 1237015) (lf 98965106786356) (lf 828755801064947750) (lf 1237015)) (node (lf 35737416605713) (lf 6715389547731715719196) (lf 35737416605713) (lf 35737416605713)) (node (lf 16577716439) (lf 105561572573248) (lf 16577716439) (lf 16577716439)) (node (lf 3416479) (lf 909804095509004300) (lf 3416479) (lf 3416479))) (node (node (lf 103914654638221) (lf 117653516124167) (lf 7453376422963449479230) (lf 103914654638221)) (node (lf 7010591510958326464662) (lf 8634058096983858167836) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 7181459491) (lf 981902372954128470) (lf 7181459491) (lf 7181459491)) (node (lf 3457325) (lf 7674737324360576057356) (lf 3457325) (lf 3457325))) (node (node (lf 11208532131) (lf 136348770959456) (lf 11208532131) (lf 11208532131)) (node (lf 12819292319) (lf 9150566939844758159404) (lf 12819292319) (lf 12819292319)) (node (lf 1071985919098699946) (lf 1080992560946430052) (lf 1071985919098699946) (lf 1071985919098699946)) (node (lf 3490145) (lf 909835981346619412) (lf 3490145) (lf 3490145)))))) (node (node (node (node (node (lf 155653) (lf 3457381) (lf 936859778536783892) (lf 155653)) (node (lf 12013854883) (lf 126450683117579) (lf 12013854883) (lf 12013854883)) (node (lf 175926223028256) (lf 1080958476085887020) (lf 175926223028256) (lf 175926223028256)) (node (lf 16175177901) (lf 9150666050922397696102) (lf 16175177901) (lf 16175177901))) (node (node (lf 385035) (lf 83572212432920) (lf 999900282681540634) (lf 385035)) (node (lf 10994466657705893576714) (lf 7896026202248525037592) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 14027415693) (lf 8855473082258443518004) (lf 14027415693) (lf 14027415693)) (node (lf 1666396739890462770) (lf 1044923083607244808) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 47832446984211) (lf 981883684142137396) (lf 909828290939273254) (lf 47832446984211)) (node (lf 11216124826914795126800) (lf 774704904257503260) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 135804653068487) (lf 8634040102376557953088) (lf 135804653068487) (lf 135804653068487)) (node (lf 3383707) (lf 5682272791614206427148) (lf 3383707) (lf 3383707))) (node (node (lf 103364831715468) (lf 119852807815179) (lf 7674755370644922777670) (lf 103364831715468)) (node (lf 9076653868811560468630) (lf 1035913683048071196) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 23891583074) (lf 9150566962934502342742) (lf 23891583074) (lf 23891583074)) (node (lf 3260721) (lf 1044946173620207628) (lf 3260721) (lf 3260721)))) (node (node (node (lf 1335443) (lf 3309935) (lf 1044923084546768918) (lf 1335443)) (node (lf 11611185315) (lf 1117019159478976523) (lf 11611185315) (lf 11611185315)) (node (lf 141300197695649) (lf 819754094670823476) (lf 141300197695649) (lf 141300197695649)) (node (lf 110620845065368920025317422) (lf 7674476113383164837896) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1695879) (lf 83571339624459) (lf 828753601639006240) (lf 1695879)) (node (lf 1351106279510458404) (lf 9150449835259330035736) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 6375989319) (lf 963870381587365942) (lf 6375989319) (lf 6375989319)) (node (lf 16712130791) (lf 6494019600652427411464) (lf 16712130791) (lf 16712130791))) (node (node (lf 1253401) (lf 1080962875944468532) (lf 7305703380186586021930) (lf 1253401)) (node (lf 132504104607889) (lf 8855247889082935050268) (lf 132504104607889) (lf 132504104607889)) (node (lf 12765570287405265141786) (lf 1035933474257403968) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3260687) (lf 8781343810401557757964) (lf 3260687) (lf 3260687))) (node (node (lf 10671579287) (lf 9060728904) (lf 10671579287) (lf 10671579287)) (node (lf 16711622809) (lf 9150666010240467468316) (lf 16711622809) (lf 16711622809)) (node (lf 128108608643271) (lf 8855491115348650704982) (lf 128108608643271) (lf 128108608643271)) (node (lf 3326271) (lf 891797393312530452) (lf 3326271) (lf 3326271)))) (node (node (node (lf 1630343) (lf 3424633) (lf 855785094336987158) (lf 1630343)) (node (lf 12282355879) (lf 8043483061248158040088) (lf 12282355879) (lf 12282355879)) (node (lf 47834058006599) (lf 98962489540660) (lf 47834058006599) (lf 47834058006599)) (node (lf 1076488969238724782) (lf 1071931485487005704) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 9731940489) (lf 1035913683047514123) (lf 999900283084193824) (lf 9731940489)) (node (lf 8707709974640019669132) (lf 963853891597418520) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 62127843434569) (lf 981884781036519478) (lf 62127843434569) (lf 62127843434569)) (node (lf 16712016057) (lf 127555697967112) (lf 16712016057) (lf 16712016057))) (node (node (lf 828750302635278472) (lf 1035927978913873974) (lf 127555698294832) (lf 828750302635278472)) (node (lf 1482805) (lf 8043645193033766928412) (lf 1482805) (lf 1482805)) (node (lf 69825498701855) (lf 119853210615880) (lf 69825498701855) (lf 69825498701855)) (node (lf 3195163) (lf 6494001588452941152268) (lf 3195163) (lf 3195163))) (node (node (lf 53330676293657) (lf 119856096346202) (lf 53330676293657) (lf 53330676293657)) (node (lf 1548469) (lf 8855256905078282829868) (lf 1548469) (lf 1548469)) (node (lf 9076870068535266394278) (lf 9150621008329054142554) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3457353) (lf 765703198936973332) (lf 3457353) (lf 3457353)))) (node (node (node (lf 1269899) (lf 100064618266635) (lf 1044957169407737878) (lf 1269899)) (node (lf 11879620745) (lf 8633850929201975492632) (lf 11879620745) (lf 11879620745)) (node (lf 180324806475784) (lf 8486484157588052852788) (lf 180324806475784) (lf 180324806475784)) (node (lf 132507057660081) (lf 6125012661583527231496) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1812127763) (lf 94567060471852) (lf 1044928583044513828) (lf 1812127763)) (node (lf 16040468655) (lf 1080947480969642008) (lf 16040468655) (lf 16040468655)) (node (lf 12470404365078690807826) (lf 1035927978309894198) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 3162371) (lf 1071984263790706696) (lf 3162371) (lf 3162371))) (node (node (lf 18143888236565) (lf 105562176749632) (lf 936857586492899398) (lf 18143888236565)) (node (lf 11437512784544503578646) (lf 8043744272225569259548) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 6510338081) (lf 136347495727176) (lf 6510338081) (lf 6510338081)) (node (lf 3227943) (lf 8191147079233580695564) (lf 3227943) (lf 3227943))) (node (node (lf 864779649745649816) (lf 9060515936) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 69823216672799) (lf 963864884700430380) (lf 69823216672799) (lf 69823216672799)) (node (lf 1630361895557480490) (lf 126452293746784) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3408215) (lf 127555160375316) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 548871) (lf 3408231) (lf 1071971067906097172) (lf 548871)) (node (lf 8338730055520019054755) (lf 131948912345095) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 106115691421873) (lf 94566456524844) (lf 106115691421873) (lf 106115691421873)) (node (lf 69826572574827) (lf 1117024657439916144) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 647215) (lf 981868290979348504) (lf 8191246166121964421146) (lf 647215)) (node (lf 129204361732267) (lf 8486322012608304431128) (lf 129204361732267) (lf 129204361732267)) (node (lf 1941713) (lf 1053941277307781172) (lf 1941713) (lf 1941713)) (node (lf 16510632114) (lf 7674584199774221926408) (lf 16510632114) (lf 16510632114))) (node (node (lf 84023517546408279848181766) (lf 98965375418420) (lf 1071957877524906022) (lf 84023517546408279848181766)) (node (lf 12953460911) (lf 8855211860285916020764) (lf 12953460911) (lf 12953460911)) (node (lf 1108007568553853078) (lf 981890278594658368) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 3260681) (lf 6272568601973985820684) (lf 3260681) (lf 3260681))) (node (node (lf 4228128799) (lf 9060515912) (lf 1044949476047454278) (lf 4228128799)) (node (lf 106115288719513) (lf 85770363469852) (lf 106115288719513) (lf 106115288719513)) (node (lf 23891583012) (lf 1053959967663194198) (lf 23891583012) (lf 23891583012)) (node (lf 3424565) (lf 1044957168736649228) (lf 3424565) (lf 3424565)))) (node (node (node (lf 2483101701) (lf 3441009) (lf 7305649325995941199894) (lf 2483101701)) (node (lf 1368103) (lf 1080992560946429963) (lf 1368103) (lf 1368103)) (node (lf 9445602264933595545760) (lf 8855256909476329340980) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 132507192090855) (lf 693629111150739464) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 7600842271574581133446) (lf 864776894657298443) (lf 828755800662294560) (lf 7600842271574581133446)) (node (lf 97318390292645) (lf 83569326751768) (lf 97318390292645) (lf 97318390292645)) (node (lf 14027448519) (lf 1035927976699035702) (lf 14027448519) (lf 14027448519)) (node (lf 16577781943) (lf 8191120055436793167880) (lf 16577781943) (lf 16577781943))) (node (node (lf 18143619751945) (lf 864791188308672519) (lf 936849888971980842) (lf 18143619751945)) (node (lf 3557187619) (lf 819740898920677404) (lf 3557187619) (lf 3557187619)) (node (lf 122060489179290) (lf 105561572802624) (lf 122060489179290) (lf 122060489179290)) (node (lf 3195157) (lf 6493974566855176880140) (lf 3195157) (lf 3195157))) (node (node (lf 14966579351) (lf 117656804655190) (lf 14966579351) (lf 14966579351)) (node (lf 12685041819) (lf 8043591158634331406380) (lf 12685041819) (lf 12685041819)) (node (lf 131407277777063) (lf 1035947767908532314) (lf 131407277777063) (lf 131407277777063)) (node (lf 3440961) (lf 747685501624123412) (lf 3440961) (lf 3440961)))) (node (node (node (lf 9739988966106397196292) (lf 3539321) (lf 999900282413105174) (lf 9739988966106397196292)) (node (lf 8486322024707295297670) (lf 8633778871607937433624) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 98531217785703672605851654) (lf 1080962874132201524) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 202317723713584) (lf 6124994647185017716744) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 10805715081) (lf 1080949679992307723) (lf 1044939577892519968) (lf 10805715081)) (node (lf 3288719399) (lf 8634058094784834912280) (lf 3288719399) (lf 3288719399)) (node (lf 62127843385361) (lf 9150566945342316298294) (lf 62127843385361) (lf 62127843385361)) (node (lf 1941693) (lf 1044939576281907208) (lf 1941693) (lf 1941693))) (node (node (lf 10404368998033136959498) (lf 1116992771199516683) (lf 1044943977012838448) (lf 10404368998033136959498)) (node (lf 169328347742228) (lf 8633941003393546321948) (lf 169328347742228) (lf 169328347742228)) (node (lf 69825364418639) (lf 1080983764853276744) (lf 69825364418639) (lf 69825364418639)) (node (lf 3326235) (lf 1044926382410612748) (lf 3326235) (lf 3326235))) (node (node (lf 87046201075363972919820312) (lf 119856096378970) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 12953559213) (lf 864785692898099244) (lf 12953559213) (lf 12953559213)) (node (lf 9076870067985174806694) (lf 1053962168028708954) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3244363) (lf 909818389160312852) (lf 3244363) (lf 3244363)))) (node (node (node (lf 80999653353768227677749252) (lf 131950455947275) (lf 828750302701420570) (lf 80999653353768227677749252)) (node (lf 15637717129) (lf 7084360455804573614104) (lf 15637717129) (lf 15637717129)) (node (lf 58829174300739) (lf 981883683269722164) (lf 58829174300739) (lf 58829174300739)) (node (lf 141303419117745) (lf 1044919785072312328) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 12013723795) (lf 94564711235595) (lf 999900283352629284) (lf 12013723795)) (node (lf 12819226791) (lf 1035911485635477528) (lf 12819226791) (lf 12819226791)) (node (lf 52232641372183) (lf 963875879145504832) (lf 52232641372183) (lf 52232641372183)) (node (lf 3227907) (lf 738667307118788620) (lf 3227907) (lf 3227907))) (node (node (lf 2214830101) (lf 1035933474257109003) (lf 936859785516154954) (lf 2214830101)) (node (lf 105015777091735) (lf 8634040082585348653084) (lf 105015777091735) (lf 105015777091735)) (node (lf 1859683) (lf 126452293746760) (lf 1859683) (lf 1859683)) (node (lf 3162411) (lf 909828289194442764) (lf 3162411) (lf 3162411))) (node (node (lf 1335331) (lf 126450683084811) (lf 1335331) (lf 1335331)) (node (lf 11732696719070564040734) (lf 8855401020266358947884) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 131407411962027) (lf 1117024657037197408) (lf 131407411962027) (lf 131407411962027)) (node (lf 3277149) (lf 111063023042580) (lf 3277149) (lf 3277149))))) (node (node (node (node (lf 286739) (lf 3359083) (lf 7674539171474529533974) (lf 286739)) (node (lf 29140078338053) (lf 136348502524004) (lf 29140078338053) (lf 29140078338053)) (node (lf 106115691323553) (lf 8855491092258906521644) (lf 106115691323553) (lf 106115691323553)) (node (lf 69826572574767) (lf 5903588682303826657288) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1302673) (lf 83571944226840) (lf 6493992592248802672672) (lf 1302673)) (node (lf 15772016811) (lf 864774696171208728) (lf 15772016811) (lf 15772016811)) (node (lf 1695823) (lf 864791188845625398) (lf 1695823) (lf 1695823)) (node (lf 8121147479) (lf 828753600028393480) (lf 8121147479) (lf 8121147479))) (node (node (lf 118209782161559) (lf 1035926877187244043) (lf 7674737338654227218470) (lf 118209782161559)) (node (lf 11879686289) (lf 7084360458003596869660) (lf 11879686289) (lf 11879686289)) (node (lf 16644751512) (lf 9150566950839874437184) (lf 16644751512) (lf 16644751512)) (node (lf 3195149) (lf 1044917586317459468) (lf 3195149) (lf 3195149))) (node (node (lf 6375596059) (lf 126450682888203) (lf 8191291228506517274698) (lf 6375596059)) (node (lf 136901614297241) (lf 1116978477548732444) (lf 136901614297241) (lf 136901614297241)) (node (lf 56631493189671) (lf 1035945568885309526) (lf 56631493189671) (lf 56631493189671)) (node (lf 3359031) (lf 891795194289242132) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1105927) (lf 3359091) (lf 7305658333195195957270) (lf 1105927)) (node (lf 10846928735012479320070) (lf 1117024658043895920) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 5033746499) (lf 864790090944610356) (lf 5033746499) (lf 5033746499)) (node (lf 132507192058031) (lf 792708304429285384) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 3288473613) (lf 981870490002604060) (lf 828759099197227040) (lf 3288473613)) (node (lf 130303739125901) (lf 1080947480969412632) (lf 130303739125901) (lf 130303739125901)) (node (lf 14966972619) (lf 8043744286519220420662) (lf 14966972619) (lf 14966972619)) (node (lf 25233924214) (lf 7674638242969750470664) (lf 25233924214) (lf 25233924214))) (node (node (lf 88520954929289) (lf 100064618414134) (lf 7674737340853250474026) (lf 88520954929289)) (node (lf 1482931) (lf 819740900799725596) (lf 1482931) (lf 1482931)) (node (lf 794653) (lf 981902372551442504) (lf 794653) (lf 794653)) (node (lf 3211543) (lf 7674566187574735667212) (lf 3211543) (lf 3211543))) (node (node (lf 35736342749213) (lf 1035945568885194759) (lf 35736342749213) (lf 35736342749213)) (node (lf 12819194011) (lf 810742499382820908) (lf 12819194011) (lf 12819194011)) (node (lf 131407143526599) (lf 119855223930970) (lf 131407143526599) (lf 131407143526599)) (node (lf 3457347) (lf 909815090625380372) (lf 3457347) (lf 3457347)))) (node (node (node (lf 10268844169) (lf 3359103) (lf 7453376400973216923670) (lf 10268844169)) (node (lf 15637733541) (lf 6641602569237720039448) (lf 15637733541) (lf 15637733541)) (node (lf 127008023109831) (lf 963869282746941492) (lf 127008023109831) (lf 127008023109831)) (node (lf 141303419363561) (lf 7010438362724686807048) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 14027071633) (lf 810742494416699403) (lf 1044946174962384928) (lf 14027071633)) (node (lf 4228243499) (lf 83569595383832) (lf 4228243499) (lf 4228243499)) (node (lf 101553901350691461298454544) (lf 1080963973644025910) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 1720444884563640382) (lf 1044943974328483848) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 10537361555) (lf 105562176553024) (lf 1044957171152568368) (lf 10537361555)) (node (lf 103366241173668) (lf 963856087936204828) (lf 103366241173668) (lf 103366241173668)) (node (lf 122610245099679) (lf 126450683084872) (lf 122610245099679) (lf 122610245099679)) (node (lf 3244321) (lf 7010528436916257636364) (lf 3244321) (lf 3244321))) (node (node (lf 106113677910173) (lf 1117012563415990362) (lf 106113677910173) (lf 106113677910173)) (node (lf 12684992669) (lf 981879282807144492) (lf 12684992669) (lf 12684992669)) (node (lf 16712081641) (lf 126450683117664) (lf 16712081641) (lf 16712081641)) (node (lf 3178833) (lf 792726996127137812) (lf 3178833) (lf 3178833)))) (node (node (node (lf 95118293082253) (lf 774702707851493400) (lf 828753601236353050) (lf 95118293082253)) (node (lf 15637880969) (lf 810731502253277208) (lf 15637880969) (lf 15637880969)) (node (lf 12175328519692063694858) (lf 1080962874132398132) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 9445818464107209818288) (lf 6272613635771236352008) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 29139004497941) (lf 1116987274648551468) (lf 8191246171619522560036) (lf 29139004497941)) (node (lf 1450033) (lf 1080947481909264408) (lf 1450033) (lf 1450033)) (node (lf 12618104419007622332438) (lf 1035933474257174592) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3318163) (lf 101164465160204) (lf 3318163) (lf 3318163))) (node (node (lf 88521223397517) (lf 1116998269764829248) (lf 127558248497246) (lf 88521223397517)) (node (lf 105015642841239) (lf 981870487116922908) (lf 105015642841239) (lf 105015642841239)) (node (lf 7181492323) (lf 1117024657037197384) (lf 7181492323) (lf 7181492323)) (node (lf 3375405) (lf 1071957875780075532) (lf 3375405) (lf 3375405))) (node (node (lf 2886000675) (lf 131948912312331) (lf 2886000675) (lf 2886000675)) (node (lf 106115691372719) (lf 8486484153190006341676) (lf 106115691372719) (lf 106115691372719)) (node (lf 1071986469458690218) (lf 1080990361923141732) (lf 1071986469458690218) (lf 1071986469458690218)) (node (lf 3342687) (lf 130854232637460) (lf 3342687) (lf 3342687))))) (node (node (node (node (lf 1204359) (lf 3539307) (lf 828750302432985110) (lf 1204359)) (node (lf 10773348927599370608674) (lf 9329164388) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 106115557171361) (lf 7084369478396991160372) (lf 106115557171361) (lf 106115557171361)) (node (lf 69826438324303) (lf 828739306377019400) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1433739) (lf 1080947482513244184) (lf 7674584212968361459744) (lf 1433739)) (node (lf 26941055131685) (lf 864774698050256920) (lf 26941055131685) (lf 26941055131685)) (node (lf 7449747535) (lf 8486367065097252634678) (lf 7449747535) (lf 7449747535)) (node (lf 8523800631) (lf 7674593206973476683784) (lf 8523800631) (lf 8523800631))) (node (node (lf 7895918115861830975622) (lf 1053941278180196404) (lf 1044946175365038118) (lf 7895918115861830975622)) (node (lf 132503030833297) (lf 810733701276532764) (lf 132503030833297) (lf 132503030833297)) (node (lf 6107586635) (lf 1053947873035288640) (lf 6107586635) (lf 6107586635)) (node (lf 3326221) (lf 828747003226963980) (lf 3326221) (lf 3326221))) (node (node (lf 10805829787) (lf 131950455947336) (lf 10805829787) (lf 10805829787)) (node (lf 12416622745) (lf 1035913684658733084) (lf 12416622745) (lf 12416622745)) (node (lf 13208400242012121219110) (lf 117656200708182) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3522871) (lf 127553415331860) (lf 3522871) (lf 3522871)))) (node (node (node (lf 581639) (lf 3506547) (lf 7453250300183650320406) (lf 581639)) (node (lf 88859811120685952352403462) (lf 6641530511643681980440) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 11880144581317376917571) (lf 8855301945472603127860) (lf 11880144581317376917571) (lf 11880144581317376917571)) (node (lf 1080995317913796782) (lf 909801896485748744) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 5435957257) (lf 85770967482396) (lf 855785095008075808) (lf 5435957257)) (node (lf 6936768500368374268044) (lf 963853889584152600) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 16040845519) (lf 8634040096878999814198) (lf 16040845519) (lf 16040845519)) (node (lf 16712130793) (lf 891813890416492552) (lf 16712130793) (lf 16712130793))) (node (node (lf 12416393367) (lf 100064618610742) (lf 891813893100847152) (lf 12416393367)) (node (lf 12282388643) (lf 9150404801462079504412) (lf 12282388643) (lf 12282388643)) (node (lf 69825498701915) (lf 1053959967663112264) (lf 69825498701915) (lf 69825498701915)) (node (lf 3326231) (lf 7453223273088327909388) (lf 3326231) (lf 3326231))) (node (node (lf 53328528777241) (lf 117656804900950) (lf 53328528777241) (lf 53328528777241)) (node (lf 104466222497946) (lf 819749696624312364) (lf 104466222497946) (lf 104466222497946)) (node (lf 135805726941351) (lf 1117012562409193562) (lf 135805726941351) (lf 135805726941351)) (node (lf 3260743) (lf 101166075904020) (lf 3260743) (lf 3260743)))) (node (node (node (lf 221195) (lf 3473791) (lf 7674755344256643710998) (lf 221195)) (node (lf 12416508041) (lf 8043555118842196099096) (lf 12416508041) (lf 12416508041)) (node (lf 1035945575865442438) (lf 8855401024664405458996) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 141303419363505) (lf 8191029983444245594120) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 1543675923) (lf 963864884028997643) (lf 828753601907441700) (lf 1543675923)) (node (lf 7449600047) (lf 1116976278525444120) (lf 7449600047) (lf 7449600047)) (node (lf 6107619411) (lf 1080963973644058678) (lf 6107619411) (lf 6107619411)) (node (lf 17249018097) (lf 8191291192222633558024) (lf 17249018097) (lf 17249018097))) (node (node (lf 14698143899) (lf 963875879145439243) (lf 999903583229689918) (lf 14698143899)) (node (lf 30239992635415) (lf 1053928081825792028) (lf 30239992635415) (lf 30239992635415)) (node (lf 122610177917086) (lf 8456503368) (lf 122610177917086) (lf 122610177917086)) (node (lf 3195173) (lf 8191120057635816423436) (lf 3195173) (lf 3195173))) (node (node (lf 106113677893777) (lf 119855828156506) (lf 106113677893777) (lf 106113677893777)) (node (lf 69823350956087) (lf 1053936877918814252) (lf 69823350956087) (lf 69823350956087)) (node (lf 61030076604459) (lf 8456536160) (lf 61030076604459) (lf 61030076604459)) (node (lf 3293521) (lf 101166881308692) (lf 3293521) (lf 3293521)))) (node (node (node (lf 774704907479523466) (lf 864774700399067160) (lf 855785094605422618) (lf 774704907479523466)) (node (lf 1044936279761125512) (lf 8855247886883911794712) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 15772377291) (lf 1053941275965554740) (lf 15772377291) (lf 15772377291)) (node (lf 974899) (lf 7305631303900850290696) (lf 974899) (lf 974899))) (node (node (lf 30238247673875) (lf 98960878764043) (lf 828759099599880230) (lf 30238247673875)) (node (lf 62126769446957) (lf 7084324429206577840156) (lf 62126769446957) (lf 62126769446957)) (node (lf 14967038103) (lf 8043744292016778559552) (lf 14967038103) (lf 14967038103)) (node (lf 3449251) (lf 936825693675880460) (lf 3449251) (lf 3449251))) (node (node (lf 87971467575436) (lf 117656804573256) (lf 7674737351848366751806) (lf 87971467575436)) (node (lf 9076653869361651925158) (lf 8855419025868775440412) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15772475619) (lf 981902373222563926) (lf 15772475619) (lf 15772475619)) (node (lf 3522861) (lf 8191246158425383026700) (lf 3522861) (lf 3522861))) (node (node (lf 11476967587) (lf 9060728928) (lf 11476967587) (lf 11476967587)) (node (lf 864796144030826654) (lf 981879285223211052) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 16175177963) (lf 128651317035108) (lf 16175177963) (lf 16175177963)) (node (lf 3514795) (lf 936857579513495572) (lf 3514795) (lf 3514795)))))) (node (node (node (node (node (lf 286725) (lf 3506533) (lf 127556905418772) (lf 286725)) (node (lf 15235080355) (lf 126453166162020) (lf 15235080355) (lf 15235080355)) (node (lf 1441187619047604256) (lf 1116987273641721900) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 1941677) (lf 1117019159881777254) (lf 1941677) (lf 1941677))) (node (node (lf 385031) (lf 963853892201398296) (lf 127555698114586) (lf 385031)) (node (lf 90068884478223274941366282) (lf 8043600154838469885976) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1941707) (lf 1035926878798266420) (lf 1941707) (lf 1941707)) (node (lf 2023651) (lf 8781370829800298774536) (lf 2023651) (lf 2023651))) (node (node (lf 47832447049751) (lf 98962489376775) (lf 936849888703545382) (lf 47832447049751)) (node (lf 11216124835161333678096) (lf 774704904525938716) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 122609976533143) (lf 8855401031261475225664) (lf 122609976533143) (lf 122609976533143)) (node (lf 3178761) (lf 5903633720499123699724) (lf 3178761) (lf 3178761))) (node (node (lf 1302559) (lf 6443040775) (lf 8191264204709729747014) (lf 1302559)) (node (lf 106115288719541) (lf 1053928081825988636) (lf 106115288719541) (lf 106115288719541)) (node (lf 195719848542244) (lf 981902374967394390) (lf 195719848542244) (lf 195719848542244)) (node (lf 3309873) (lf 8781559983183671934988) (lf 3309873) (lf 3309873)))) (node (node (node (lf 89070240874630) (lf 3342703) (lf 6125057705276382412822) (lf 89070240874630)) (node (lf 12148056227) (lf 1117019160754192486) (lf 12148056227) (lf 12148056227)) (node (lf 141300197630113) (lf 819754094939258932) (lf 141300197630113) (lf 141300197630113)) (node (lf 110621361578709332567638062) (lf 8190984947447971807240) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 1433759) (lf 774704900767711243) (lf 7305658338692754096160) (lf 1433759)) (node (lf 1351106279510458380) (lf 864774699795087384) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 7449731143) (lf 981884780365283382) (lf 7449731143) (lf 7449731143)) (node (lf 16712130775) (lf 828755799051681800) (lf 16712130775) (lf 16712130775))) (node (node (lf 18143619768341) (lf 1116991672695062580) (lf 1044931881982099498) (lf 18143619768341)) (node (lf 8855301943827497320592) (lf 9150395794262824747036) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 122610245001371) (lf 1053947873035321408) (lf 122610245001371) (lf 122610245001371)) (node (lf 3293455) (lf 6051252709085342334988) (lf 3293455) (lf 3293455))) (node (node (lf 12819095707) (lf 9329164360) (lf 12819095707) (lf 12819095707)) (node (lf 9150449853405433594008) (lf 1080949680932519964) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 128108608643239) (lf 1080981566769725526) (lf 128108608643239) (lf 128108608643239)) (node (lf 3350935) (lf 909811792090447892) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1122313) (lf 3449251) (lf 891813891356016662) (lf 1122313)) (node (lf 15503581351) (lf 702645111196188696) (lf 15503581351) (lf 15503581351)) (node (lf 56630151028807) (lf 98962757976116) (lf 56630151028807) (lf 56630151028807)) (node (lf 1974385) (lf 5682272789415183171592) (lf 1974385) (lf 1974385))) (node (node (lf 10805715085) (lf 1053928083772227612) (lf 127555698163744) (lf 10805715085)) (node (lf 8707709976289488437388) (lf 981868288093667352) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 62128917192783) (lf 8486484158687564480566) (lf 62128917192783) (lf 62128917192783)) (node (lf 1153058410315186360) (lf 1071957875511640072) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 1269787) (lf 1053942377691824182) (lf 7305766433879904206896) (lf 1269787)) (node (lf 29140480991253) (lf 864776896805077020) (lf 29140480991253) (lf 29140480991253)) (node (lf 69825364451415) (lf 119853479051336) (lf 69825364451415) (lf 69825364451415)) (node (lf 3244315) (lf 828753600296828940) (lf 3244315) (lf 3244315))) (node (node (lf 53330676293649) (lf 119853479051271) (lf 53330676293649) (lf 53330676293649)) (node (lf 1548461) (lf 819749698637578284) (lf 1548461) (lf 1548461)) (node (lf 8781695141208057757862) (lf 1035947769519194202) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3490121) (lf 792724797103849492) (lf 3490121) (lf 3490121)))) (node (node (node (lf 1400971) (lf 9060286475) (lf 8781650060673777647638) (lf 1400971)) (node (lf 15637815461) (lf 8855211858086892765208) (lf 15637815461) (lf 15637815461)) (node (lf 1477224663142154248) (lf 8634058110177997701172) (lf 1477224663142154248) (lf 1477224663142154248)) (node (lf 141303419314385) (lf 828747002958528520) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 3422740499) (lf 94564442800139) (lf 7674638258362913259556) (lf 3422740499)) (node (lf 11745452199) (lf 1116976278525476888) (lf 11745452199) (lf 11745452199)) (node (lf 1761367) (lf 8855491097756464660534) (lf 1761367) (lf 1761367)) (node (lf 3187075) (lf 675616911396077580) (lf 3187075) (lf 3187075))) (node (node (lf 18143888236557) (lf 105559559241739) (lf 999907981276201030) (lf 18143888236557)) (node (lf 11437512780695877238806) (lf 963856088607408156) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 53332689952801) (lf 8456536136) (lf 53332689952801) (lf 53332689952801)) (node (lf 3260711) (lf 1044931879968833548) (lf 3260711) (lf 3260711))) (node (node (lf 864779649745649808) (lf 6711672843) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 11732417495893667069982) (lf 963864884968865836) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 131407546245347) (lf 1080992560946430048) (lf 131407546245347) (lf 131407546245347)) (node (lf 3424599) (lf 1071953475719790612) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 155659) (lf 3424615) (lf 127558247759892) (lf 155659)) (node (lf 1351717) (lf 131950455947364) (lf 1351717) (lf 1351717)) (node (lf 106115691389105) (lf 8634112148975479734316) (lf 106115691389105) (lf 106115691389105)) (node (lf 69826572574823) (lf 630578715964833800) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 81605370723245044590002182) (lf 83571944194072) (lf 1044943975536443418) (lf 81605370723245044590002182)) (node (lf 11611234467) (lf 8633895965198249279512) (lf 11611234467) (lf 11611234467)) (node (lf 1712269) (lf 9150666023434607001652) (lf 1712269) (lf 1712269)) (node (lf 2023543) (lf 1044925282630533128) (lf 2023543) (lf 2023543))) (node (node (lf 84023517546408279781031942) (lf 98962757812231) (lf 7305766428382346068006) (lf 84023517546408279781031942)) (node (lf 16174686383) (lf 9150359765465805717532) (lf 16174686383) (lf 16174686383)) (node (lf 2040023) (lf 8486484164185122619456) (lf 2040023) (lf 2040023)) (node (lf 3293449) (lf 828744804203675660) (lf 3293449) (lf 3293449))) (node (node (lf 6375612447) (lf 6711476235) (lf 8781587036667273412678) (lf 6375612447)) (node (lf 136902151184567) (lf 1035913683048103964) (lf 136902151184567) (lf 136902151184567)) (node (lf 1892455) (lf 1080981565830070358) (lf 1892455) (lf 1892455)) (node (lf 3473717) (lf 747680004065902612) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1409392645) (lf 3457393) (lf 7674584207470803320854) (lf 1409392645)) (node (lf 30239724199971) (lf 1117021359509012586) (lf 30239724199971) (lf 30239724199971)) (node (lf 9445602264933595480224) (lf 819754096684089396) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 132507192090831) (lf 720650709317615624) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 1187857) (lf 85770967253020) (lf 7305676353091263610912) (lf 1187857)) (node (lf 97318390292621) (lf 83569595187224) (lf 97318390292621) (lf 97318390292621)) (node (lf 14966989007) (lf 1053942375476953142) (lf 14966989007) (lf 14966989007)) (node (lf 16577650871) (lf 828759097586614280) (lf 16577650871) (lf 16577650871))) (node (node (lf 1261025489527685140) (lf 864791193073483830) (lf 999900283755282474) (lf 1261025489527685140)) (node (lf 3557187603) (lf 7896026204447548293148) (lf 3557187603) (lf 3557187603)) (node (lf 14698496154) (lf 8634112159970596012096) (lf 14698496154) (lf 14698496154)) (node (lf 3227925) (lf 828750301761896460) (lf 3227925) (lf 3227925))) (node (node (lf 14966841503) (lf 117654187327499) (lf 14966841503) (lf 14966841503)) (node (lf 12684976283) (lf 810742497369554988) (lf 12684976283) (lf 12684976283)) (node (lf 135805324288199) (lf 1053962166686449754) (lf 135805324288199) (lf 135805324288199)) (node (lf 3473729) (lf 765699900402040852) (lf 3473729) (lf 3473729)))) (node (node (node (lf 79791760533807327459983364) (lf 3187075) (lf 127555698081814) (lf 79791760533807327459983364)) (node (lf 11879637157) (lf 8855139800492854706200) (lf 11879637157) (lf 11879637157)) (node (lf 98531217821732469624815622) (lf 1116991671688036404) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1657386792661942320) (lf 6272568599774962565128) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 11879456905) (lf 1116978478555529244) (lf 8191246169420499304480) (lf 11879456905)) (node (lf 4228259887) (lf 8855419023669752184856) (lf 4228259887) (lf 4228259887)) (node (lf 12396644407632502259728) (lf 981884782781349942) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 17181802684) (lf 7453376393276635529224) (lf 17181802684) (lf 17181802684))) (node (node (lf 87421711769747) (lf 100064618856502) (lf 7674755358550294872112) (lf 87421711769747)) (node (lf 846777897163571364) (lf 8855301932278463594524) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 105784551419033653416149022) (lf 1117012562409111624) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3440925) (lf 8781397853597086302220) (lf 3440925) (lf 3440925))) (node (node (lf 87046201075363972919787536) (lf 1035947767908483083) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 12953559197) (lf 864785693166534700) (lf 12953559197) (lf 12953559197)) (node (lf 136905372803303) (lf 9150666044325327929434) (lf 136905372803303) (lf 136905372803303)) (node (lf 3260747) (lf 936839987327189012) (lf 3260747) (lf 3260747)))) (node (node (node (lf 9887580933094851559428) (lf 136348502523915) (lf 7305631313796454940698) (lf 9887580933094851559428)) (node (lf 12416589961) (lf 810731500642664472) (lf 12416589961) (lf 12416589961)) (node (lf 58829979607107) (lf 98962758172724) (lf 58829979607107) (lf 58829979607107)) (node (lf 9445818464107210014928) (lf 8781343808202534502408) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 12013756563) (lf 94567328940076) (lf 127555698196516) (lf 12013756563)) (node (lf 16040452263) (lf 9150638986443679940632) (lf 16040452263) (lf 16040452263)) (node (lf 65426780905495) (lf 981890277923422272) (lf 65426780905495) (lf 65426780905495)) (node (lf 3260675) (lf 747674506507747340) (lf 3260675) (lf 3260675))) (node (node (lf 2214830093) (lf 1053947873035026443) (lf 127556906319946) (lf 2214830093)) (node (lf 135802505339063) (lf 8855401011470265925660) (lf 135802505339063) (lf 135802505339063)) (node (lf 6913040483) (lf 1080992560946430024) (lf 6913040483) (lf 6913040483)) (node (lf 3195179) (lf 936849886958714892) (lf 3195179) (lf 3195179))) (node (node (lf 2617548835) (lf 128651921014880) (lf 2617548835) (lf 2617548835)) (node (lf 12953575607) (lf 963864886713696300) (lf 12953575607) (lf 12953575607)) (node (lf 131407411765419) (lf 131949851967584) (lf 131407411765419) (lf 131407411765419)) (node (lf 3293533) (lf 114361557975060) (lf 3293533) (lf 3293533))))) (node (node (node (node (lf 548883) (lf 3391851) (lf 6051252714582900473878) (lf 548883)) (node (lf 55528894341157) (lf 8456536071) (lf 55528894341157) (lf 55528894341157)) (node (lf 141300197744817) (lf 1053936879261270060) (lf 141300197744817) (lf 141300197744817)) (node (lf 69826438324327) (lf 6124949611188743929864) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 1433745) (lf 1035911486239457304) (lf 828752502127362080) (lf 1433745)) (node (lf 15771984035) (lf 7896071238244798824472) (lf 15771984035) (lf 15771984035)) (node (lf 5436465227) (lf 8043645207327418089526) (lf 5436465227) (lf 5436465227)) (node (lf 8121147447) (lf 7010510420318724866056) (lf 8121147447) (lf 8121147447))) (node (node (lf 100615985488019) (lf 1053941275965161479) (lf 8191246172719034187814) (lf 100615985488019)) (node (lf 16174686381) (lf 810733699665920028) (lf 16174686381) (lf 16174686381)) (node (lf 1794139) (lf 981890280339488832) (lf 1794139) (lf 1794139)) (node (lf 3244301) (lf 8781325796003048243212) (lf 3244301) (lf 3244301))) (node (node (lf 4228112407) (lf 128649974579207) (lf 1044949476315889738) (lf 4228112407)) (node (lf 12953526453) (lf 85770363502620) (lf 12953526453) (lf 12953526453)) (node (lf 61029808136231) (lf 1053959967663226966) (lf 61029808136231) (lf 61029808136231)) (node (lf 3408183) (lf 909809593067159572) (lf 3408183) (lf 3408183)))) (node (node (node (lf 73735) (lf 3391859) (lf 7674593214670058078230) (lf 73735)) (node (lf 10847144907794593103878) (lf 1117024657037197323) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 5570617411) (lf 864790091213045812) (lf 5570617411) (lf 5570617411)) (node (lf 131407411994831) (lf 101164196724744) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 5435957261) (lf 85768349646855) (lf 7305703374689027883040) (lf 5435957261)) (node (lf 97318390243469) (lf 1116976278525247512) (lf 97318390243469) (lf 97318390243469)) (node (lf 16040714443) (lf 963870382258569270) (lf 16040714443) (lf 16040714443)) (node (lf 25233924214) (lf 8191147077034557440008) (lf 25233924214) (lf 25233924214))) (node (node (lf 101715631349911) (lf 100064886849590) (lf 1044943976610185258) (lf 101715631349911)) (node (lf 12148170915) (lf 8486322014807327686684) (lf 12148170915) (lf 12148170915)) (node (lf 191321466421276) (lf 117654187327560) (lf 191321466421276) (lf 191321466421276)) (node (lf 3227927) (lf 1044923083875680268) (lf 3227927) (lf 3227927))) (node (node (lf 53328528793625) (lf 1035945568885194763) (lf 53328528793625) (lf 53328528793625)) (node (lf 12013887643) (lf 7084369473998944649260) (lf 12013887643) (lf 12013887643)) (node (lf 131407143526567) (lf 1035947767908565082) (lf 131407143526567) (lf 131407143526567)) (node (lf 3162439) (lf 936836688792256532) (lf 3162439) (lf 3162439)))) (node (node (node (lf 83572548509830) (lf 3383707) (lf 7674737329858134196246) (lf 83572548509830)) (node (lf 12416589991) (lf 7084324427007554584600) (lf 12416589991) (lf 12416589991)) (node (lf 117661570228358) (lf 963869283015376948) (lf 117661570228358) (lf 117661570228358)) (node (lf 132507192074449) (lf 7305586267904576503816) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 14027202705) (lf 819749693805658123) (lf 1044949473497317408) (lf 14027202705)) (node (lf 7449468971) (lf 1035911484024815640) (lf 7449468971) (lf 7449468971)) (node (lf 16174948559) (lf 1116992771199860790) (lf 16174948559) (lf 16174948559)) (node (lf 1720444884563509310) (lf 7674755336560062316552) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 120407060603027) (lf 105557948629003) (lf 891817192172601406) (lf 120407060603027)) (node (lf 103366442524836) (lf 85768350007324) (lf 103366442524836) (lf 103366442524836)) (node (lf 122610177982670) (lf 128649974775880) (lf 122610177982670) (lf 122610177982670)) (node (lf 3277089) (lf 7305676342096147333132) (lf 3277089) (lf 3277089))) (node (node (lf 106113677910169) (lf 1117012562409111563) (lf 106113677910169) (lf 106113677910169)) (node (lf 1564735) (lf 94564443029548) (lf 1564735) (lf 1564735)) (node (lf 136355549880550) (lf 128649974808672) (lf 136355549880550) (lf 136355549880550)) (node (lf 3211601) (lf 101166478606356) (lf 3211601) (lf 3211601)))) (node (node (node (lf 10537279629) (lf 810731504870522904) (lf 7305658335394219212826) (lf 10537279629)) (node (lf 828759099600830600) (lf 810731502521712664) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 99740291233317385788735498) (lf 1116991671688233012) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 9445818464106941382832) (lf 6493974564656153624584) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 10182728842672787832836) (lf 1116987273641295883) (lf 1044943976207532068) (lf 10182728842672787832836)) (node (lf 35737416622125) (lf 1116976278928293912) (lf 35737416622125) (lf 35737416622125)) (node (lf 12618104422856248573974) (lf 1053947873035092032) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 3326211) (lf 855760899175251980) (lf 3326211) (lf 3326211))) (node (node (lf 103914654638235) (lf 105562176995392) (lf 1071978769453793374) (lf 103914654638235)) (node (lf 105015642742935) (lf 981870487385358364) (lf 105015642742935) (lf 105015642742935)) (node (lf 6913024067) (lf 131949851967560) (lf 6913024067) (lf 6913024067)) (node (lf 3391789) (lf 7305766414088694906892) (lf 3391789) (lf 3391789))) (node (node (lf 3422871587) (lf 136348502524000) (lf 3422871587) (lf 3422871587)) (node (lf 106115691372703) (lf 8634058105779951190060) (lf 106115691372703) (lf 106115691372703)) (node (lf 1071986469458493610) (lf 1117019159478976612) (lf 1071986469458493610) (lf 1071986469458493610)) (node (lf 3408225) (lf 936853181466918932) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 1335431) (lf 3162479) (lf 7305631311597431685142) (lf 1335431)) (node (lf 10773348923200854310916) (lf 1053968763756265483) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 106115557105825) (lf 819754093060210740) (lf 106115557105825) (lf 106115557105825)) (node (lf 69826438324271) (lf 7010393326728413020168) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 1695883) (lf 1116976279532273688) (lf 8191093047033168429088) (lf 1695883)) (node (lf 26941055131661) (lf 8486367048604578218008) (lf 26941055131661) (lf 26941055131661)) (node (lf 5302214727) (lf 8633941017687197483062) (lf 5302214727) (lf 5302214727)) (node (lf 7986798679) (lf 8191102041038283653128) (lf 7986798679) (lf 7986798679))) (node (node (lf 7896026202252887867526) (lf 1080962874132037639) (lf 8781559997477323096102) (lf 7896026202252887867526)) (node (lf 12953460881) (lf 810733701544968220) (lf 12953460881) (lf 12953460881)) (node (lf 6107521051) (lf 1080969471202164800) (lf 6107521051) (lf 6107521051)) (node (lf 3162383) (lf 7305604284502109274124) (lf 3162383) (lf 3162383))) (node (node (lf 10805829783) (lf 131948912115723) (lf 10805829783) (lf 10805829783)) (node (lf 16711622837) (lf 8855491083462813499420) (lf 16711622837) (lf 16711622837)) (node (lf 13208400238163494748198) (lf 8634112172065223917654) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3162431) (lf 1071939182068416532) (lf 3162431) (lf 3162431)))) (node (node (node (lf 1122439) (lf 3252619) (lf 828759098526138390) (lf 1122439)) (node (lf 11745419427) (lf 6715317487938654404632) (lf 11745419427) (lf 11745419427)) (node (lf 1630279) (lf 864790092957876276) (lf 1630279) (lf 1630279)) (node (lf 8855513644349823500462) (lf 936823494652624904) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 3288604689) (lf 85768618082315) (lf 891813892027105312) (lf 3288604689)) (node (lf 8707709976289488486564) (lf 963853889852588056) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 8781650092566125297862) (lf 8855401025763917086774) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16712130745) (lf 909828288926007304) (lf 16712130745) (lf 16712130745))) (node (node (lf 10805780617) (lf 100062001020939) (lf 909828291610361904) (lf 10805780617)) (node (lf 12282388627) (lf 819740902544556060) (lf 12282388627) (lf 12282388627)) (node (lf 69825498701911) (lf 1080981565829988424) (lf 69825498701911) (lf 69825498701911)) (node (lf 3408153) (lf 7674584201973245181964) (lf 3408153) (lf 3408153))) (node (node (lf 35736342732817) (lf 117656200593419) (lf 35736342732817) (lf 35736342732817)) (node (lf 103366039781530) (lf 819749696892747820) (lf 103366039781530) (lf 103366039781530)) (node (lf 131407143297191) (lf 119855223963738) (lf 131407143297191) (lf 131407143297191)) (node (lf 3293511) (lf 891802890870751252) (lf 3293511) (lf 3293511)))) (node (node (node (lf 352267) (lf 3506559) (lf 1044946174291296278) (lf 352267)) (node (lf 15637880999) (lf 774702705234247704) (lf 15637880999) (lf 15637880999)) (node (lf 1035945575865442438) (lf 963869284760207412) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 132507191877809) (lf 1044917586049024008) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1812111379) (lf 981879285827190828) (lf 7305658340891777351716) (lf 1812111379)) (node (lf 11879702699) (lf 83571340214296) (lf 11879702699) (lf 11879702699)) (node (lf 5839151171) (lf 1116992771199893558) (lf 5839151171) (lf 5839151171)) (node (lf 17249018049) (lf 1044949471886704648) (lf 17249018049) (lf 17249018049))) (node (node (lf 14698111123) (lf 963875882702389312) (lf 127556101013566) (lf 14698111123)) (node (lf 34638307581975) (lf 1080949679992668188) (lf 34638307581975) (lf 34638307581975)) (node (lf 122609909481630) (lf 126450683117640) (lf 122609909481630) (lf 122609909481630)) (node (lf 3227941) (lf 1044928581433901068) (lf 3227941) (lf 3227941))) (node (node (lf 106113677861009) (lf 119855223881739) (lf 106113677861009) (lf 106113677861009)) (node (lf 69823350956079) (lf 1080958476085690412) (lf 69823350956079) (lf 69823350956079)) (node (lf 1630363545429098570) (lf 1053968763756265568) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3342673) (lf 891809487940616212) (lf 3342673) (lf 3342673)))) (node (node (node (lf 139271) (lf 83567715745799) (lf 891813891624452122) (lf 139271)) (node (lf 1044936280432230536) (lf 9150395792063801491480) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 129207314800843) (lf 1080962874132430900) (lf 129207314800843) (lf 129207314800843)) (node (lf 811091) (lf 7453205256490795139080) (lf 811091) (lf 811091))) (node (node (lf 30238650343447) (lf 98965375221812) (lf 7305703377987562766374) (lf 30238650343447)) (node (lf 62125695672337) (lf 774704902646890524) (lf 62125695672337) (lf 62125695672337)) (node (lf 16577650887) (lf 963875879816708160) (lf 16577650887) (lf 16577650887)) (node (lf 3482023) (lf 999876089398591500) (lf 3482023) (lf 3482023))) (node (node (lf 103364831715482) (lf 117653516124171) (lf 1044943977952362558) (lf 103364831715482)) (node (lf 9076653869361651925142) (lf 9150566931048665137180) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15504007331) (lf 8486484176279750525014) (lf 15504007331) (lf 15504007331)) (node (lf 3178801) (lf 1044943974596919308) (lf 3178801) (lf 3178801))) (node (node (lf 12013838499) (lf 8456503307) (lf 12013838499) (lf 12013838499)) (node (lf 1581121) (lf 94564711661612) (lf 1581121) (lf 1581121)) (node (lf 1941739) (lf 131949851967588) (lf 1941739) (lf 1941739)) (node (lf 3375461) (lf 999907975236206612) (lf 3375461) (lf 3375461)))))))
set_option maxRecDepth 524288 in
private def p40180 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x191211bc03b046d023e392808ea4ef02cc93b530181ae12b405652ff81ae4bf625780aca59f006c9678716a4af495c038430d861a02b297dc30f01591cc64118730a5f3118497047338e66213c39580f6a58b017c942471f811e4b1438f52f78f6e1c1a97ac03700c21be496852f390661ecc3d88408a5e31d143dc52ef87220df2976c4e70ac1117602185b308b9497621a8721811e497439052eb80c601a424952c7886a4b1a974cdcd1b5e14fc6c0525ba4b6023a918c2d324614b9e3dc87cb90a21f2a18ec31d0159497642887cb08e11eee047925d02151c8e047871f0e46213c41f87070f76013c004844aa5bf023c38f8723109e20fc38387bb25be112a240c06909014b963ea84cea5c7010c17080aca5b3064c02e92d8a5c3192426852df8012014296ec40116814b6e1af9240a5b303941af9284a5af00a403852d58e161dc2968c497006e10d496852d3806e4b46230844c8e531ca404752cf907e1bb2966c6d107d94b2e047871f109e1c1c02852c9806e04ac08552c78bba11da952c56725494b1642787d509a14b0e38f808ea583118426752bfa46608da41bc853106e1a1295cc03725714af63858782a57702e4029c03700a54ae6016804ca56f04ac05c82cd24814ad601b9250a56710041835241806e49a43f98769046a00540039240a4d300dc387873b24d1496e92d823a87d71b441f55243811e490c0e752b18e6e1d1a378c01b011e1bc437447738fe61dca957c2e50c894ab605584daa55701040d684fd02391d2e0c9805d0e954aa60fe82c28f831e9c3e0474b87ce05243d187f30e95495e92b808ea54f1c840475249811e49240a451c5811e471426752a5811e13548e2d1c50e3d4a8e172866ea5434a1c0e4529f8e161c5a142c05f05091c6e3ef87a70e390ade3b987f30e3501f603180c9056e01f294ec8450f591bd637a87dea5371fcc37947eb90a61faa422c84710891c9e393808e90bf1fa43fe885ea533049c1a55293841e4a4a911d22306914a5e34d853f0dad4a562988deaa5270d243c987b3109a46a2948c69124fd4a3e25880aca51b0314609528b808206ac1b6811aa513023c378876e8edb213c3b64765907e1d92943c7550e1720fc385478b80761e2a942c039011e4974087528380b60a8c0385281869249fe91186b68f1700ac02646fb8df6083c3c583488e2b214438a522da45a0c1293ed1ad0ffd48e634292390ffd49be02f803b03ea49bc143876324f721443b7525ba4b61d9293cc03b24dd49de0c48167011e01bc92bc71f109e1c4a609c06300f92c265848b21042e2e3a608cc130ec3183460846f98f821bd604786f90e511b9e3b087690dce1bd438387bf24ad49d6391808ea4af495c0285273907e1eea938c7690fe61efa937c1f5046d49b621a84ed08a549ae06a81e8a4d301340028108a4cf01b418192658e2a498e4288780a4c301a492fc4ab0159496692c808e8e6f20fc39b525d8e6e496e41f8722a4b31c948ee81088f0f1bd43c352578012113292ac84f0e65494e01c802d017204ac928c04d2457023c91587068e93208c3a4523da47a1d82927c1910211493642787608e8b21443a247b7909e1eda925c14b011e49263a286f190a21c82375c14b0e8a1d2437586f10e421f3c047800d08e1491e3a881caa48b07240479243a4561d4239cc73910461d9a920c109009a48fe399923d909e1c1a91dc8510e5948e642b8834a3a701a48e952378dea1da291ac859102f214c40b52338ed2023c37a8726a46307d411a522f860648b6047877f2457213c38f51af87261b1a417c85d0c9a1bfe37f882e8f3b1a448d747038e061e728fbc3cf23ed215634892270e0b1c1442a52298d261ad2913c6910dad489635c834b2447210c910c8530f151bf642286fd0f5a100a382c70510821ae290fc2f50805487634f844909e10cce1998350a4371b742ea86c6a4331a4435c521783fe009a90ac69d0dad484e0e28404a4231ea43cac8570f29483e055855ea41b070c202520b81560ff2903c3c5240d1e363c684050dfa1eb2904c85510ae1e22903c39d24054816195834aa4070cd41a8518f8c1e11248c7483982060d923a0c8390d091c063808740a4031bf43cc83648fc7215c3f151ff87760ef41a08298a3f747ec3464325908e1e32188c325062202b28fec6530d9d47ee0128582a3f3082c1758298a3ef077403b8180a3eb040c27951f385ce0a628f8c6d30c96215442b8828a3df211442387f8a3db1a741ee8362a3d70eec1df806703fa0ba414c51e98a0e03c28f3c069096612028f2c761109e1dfa8f1c3c7077d1e7e427879ea3c3026405481e2a3bf1ef48eec8230e71116622c91db8b4a16bc34651d9878a0cd41a751d7813e029401341ff83fe080434651d5808a12cc22b51d3896a12028e8c4bd0159473e25791cd834615628e5c0cd007e04fc02b41eb812602840f341e583d602540f251c9895e136a8e3c0d3064d471642787d4a38712bc26d80950ab94706256855b808a11622abc55b0152155a8dfc1a3095e15728dec03f01a2015a8ddc4ad08ad46e61ea86cea36f0f3c36751b58d6e161c8d9c8431003214c40051b18c0e1b3a8d7c6b70daa21048d6c85710a946ae34a86b8a3531a5c35c51a78d72469633e8348a3470bf432851a184060b9c126519f85fa0a928cec44908c5) (ReplayFast.packedGroup 6 0x4f6630393d7878e1b3a9eac77d05514f4e14885f4a7a30a441dc53cf83fa0a6248ac06100be4f12478c6cd00c2016c02f86030c0e17fc51088f1143e28142b885e5103a1df415482a7041e085c17e891512da0e5c1ab53cd8d6a4f2e4228818a7930c4c21553c7908a1ae29e2c5710bc94f0e01d87bf24e648dc9e0d275002208da9dfc06109461ff29dec063018e02b2375c5230dd54eee06a81e6a5ef113497b8050a5fb068c06a92fca77300e4276883523be043a9dbd2550e254ed62be85f2a7670b3c200872708620f9a9d8d2f7009d4ebe9d78e7f01623cca9d7c0b90166388a9d6c5530a514eae2be8640a75310040c692a0a74f065c1af8108a74b13f409153638a0e4d8a3b4c769046d4e8e0d081e8a32b06bc2af518780f606028c2c581004d16ee2dd849b094a46122ddd1950932461a2dac5b50b761a329d0c5830d19499e9339278a73f0b8c19352498f82112a16ac05f05aa4922944c05f05aa4a229cec14103d1107e213841f0d9d103620684170d9d4e6e09e92aaa73307bc95c923da47a08d29cbc4b908bd4e5624d87fca72701040d580ac8837106c36752c3a586013a9c8c13703c14e3e17283270cbb180c32e86cea71b17fc2fc537d87fa0f249be538b86264a32982c0412609199633686650d9d4e26058802900994e1e28b814ca70b19ac26d538381ca05229c0c19302914dfe1ac83fca6fb0cec1df537b87e602b29bcc2e3035e4bfa9bbc6030d9d4dd60d791d0a6e7190c32093718afa17e29b7c62f01594ca60d5804126514db60e5806f0e2a1d4a9b5c4bd05811f861bc83750d1910f621e87e0a3a30bc48e853698afa17229b3c5fd0bf14a1e94381caa6cb13e49b1c4b908ad4bd615092f4a6c34b0c026535f869248843d584028ddf042c8ee86ee8cc3199c33086cea6bb14bc2b0535b8e0e4c729acc4130d9d4cf6165933d26394d5e27c8456a67b4cf4383535589da043a923c7fd248d4d4e1e4817ea6a306bc969534f83961cbc3aa534d82164ac40a5534b8fde189a9a4c4fd02414d1e07b87310ddd4d162fc858104554cf60fa933ca6870ffc1fe53418a62052a99fc58f08bd4cf63b68288a67707fc11553398e16014299bc29b18264cd60b180f68e5b00ac39653338f6a1e22160c2f10c850af616086cd05790aee06382bb266305ec609525b8bfe1b3a3f4d25b0fad1a163f48684a65f1c2c026530980564c06396804ca5f3180416152f5806207c403682b7050d1cbe39780f6a47f48fc02652d98f62101296bc1950ff94b4e17883fca5931e543c452c7859a495e05a80310546495a961c709257f1c5403752b78a02117a959c50108ad0e0e3b2823486f70dec3448382a4df49c4226526d86b207d491892678ec6496e93d82888dd70184375525780b6499a929c05b24ad215e01d92be90a700ec92d4459808a1162428c0c325f1213e24f92f48dcf00f437348478316494a41fc2cf256520f603092c690770b6496c4835894249b2418c18b2611209e0229300904b062c964482383164ada40fc49925a5206e02d92d6902b0b4c9374051806e0142026c0370099013e01b804e829301740a44235807608d2038c05b00e10a1e02f8286829701740a5414d80ba0532227c03d089d113601e844c80db016c036447380c211ca225c03d0895114e01e845288a300f42284239807608e211ec03b047908ee01d823a821f00e4087410b8072042a086c0390219042601c810888e30184238447580c211d2037c05b00dd01ce02d80728513017c144447780c211da3a0c8470e81203e423880e8fcf211c3f347c3908e1f0a3ccc8470f31200e42388028eef214c3bb46ed907e1bb23afc83f0ebd1cbe41f872e8ffb213c96146e5909e1b923e4c84f103d1ece42787c88f631ecc3d847938f661e4a3bec7b30ef91fee3fe87fa8fd31ff43f447c78ffa1f1a21ec83108792046418881a901720c440847c590621f12402c83110091ed642b87b48feb215c40a47a790ae202a272c7a709c91fce3d388268fe31e9c3fa47df8f4e1f7a3f7c7f310491bde41186f68fdb208c3f8475790461d5a374c8510dd11d76428875c8d0b20f434247e190761a123dac8350d0914de3f785368def1fb429b44e58fc2139221ec7b50879006e37b801a8de71bcc00d46ef8dde006a376c6ed00351ba6374801a8dcb1b9400d52a1817200dc9505231807648c2927c0e50072493a992c18926491176256845ca65b0f1490151f980ce47e28f9c06723e546ee02291baa65703548e4424d8086093214cc0670531046e020811a8243010409041238082048a02bc03f00ad047e020811e823b010408e416180ca058222dc04508b5115e0228456a343010c8d0532985e24a3a993c041033e04dc08d52a1a5420132992c05d01be05940a453238dc61b3a990c02b0f1702ec3c5872d8e12214439680f6a63f0aa43c7877b90621dea98ec0bb0f154c6e1cb822aa633181c15f531788024352931c0ed07811dbe931876ea62b0f348d853138a62072a988c65709b54c3e0d181e288bf011422f530d8e6e1e82985c3c707791e8e297855c88631fcc3d1442988621b2c214529b8a7e2f8a3e9c7a70fa51d0e4278742a46748cc11e476980364a6c3b4524588024912984c0dd024e0422983c06503524bfa982c19f01594c0e08880f0a5134a24144472585d6)) (q (ReplayFast.packedGroup 6 0x54dc01f8e78aa6f54dc095812d1f2554de7d88129203954b611e8739021d54ae094904aaa4b549409280a1012654b4a9495252a5a54dc36186c5007e54ac76e9539aa621b3aa9bc6c5024a00fca9a8ee12a5754ac09590d8aa5b549409280a5012601048b884db2a621b7436795352a5a413409590c4aa6b0284049953383d20f3c0f15531814a024c30184daaa5f028404981e903c60f3c052866109b554b601f8ec2aa5701048325529874607a2765c041007e39741af8ecaaa4f3b0c82681291fe1466e89191910b2e466aa92c50f2a1a1b1405280a10086157c884950d2a4a0284052855f0d8a01148b894f922ce165c8bb5525aa1a1b1405280a10126144c44b85cf09b6143c2af9170aa1b144ca865521808a459aa86c0a50142223ca86951d2a4252bc353855f2a4714c429a888927ce21c2a90c87b1146029405180a110fa0ff41ee915d2a3f143c2af551d80860104a8dc6a92a330cec1c0550d91461afca86551787ba4854a8ac4032a271ec4430550d808600fc1cf94c3072621dc43e887b06560f7434e86d710b2218491087b1069254342015511803e181c1154a1f87aa287aa87c3c902b205faa86c20f05ea09eaa85c0412a1304ac0968f9caa0f262444081c512a954161af90ccaa0704ac0968f98aa030f1436754ff86760e12a7ec045008200fc8238ebd025642faa7dc8971102112444354f9814a024c98854f78bba0a22a7ac70d0f7a11842258009009d53ce16688568dcf1b9c11b54f1867653be1e383baa9db07bca75c2db046d4ce626793390fb153a60628056a9cf475c2ad54e58976156aa71c0a9013204e40f454e18c6e15f42e154df8132025c32254dd81a610540f354db85a202d493a47d188e618943f787d0a9b3503460954d78a460532966c19b05ba4b32a6ac03903321c9aa69c0c702ea304a33bc2d3047919ce33986c90ced4eb60cb810ea69b11e49d64815832203940b2812726990bfe03085dd03ea215c11b88150ed60bfc3f98624a7b74f6c35d54d18fea1e22510c3c31441533e020811d004202b2a66c84310021612a65c3c30d9d5326357868ca98f15c42c254c5834250daa61c3a3295d5306364847b092552fe3068571282a177aa5ec3d50c0e01ec16154bb87ba10129b8c06900ce4dc2a5cc42b296f0bd432654b5a1f644142ee910ca967200c41654b18d4a52be36f86c6a95b15c42c393efa7de2022a55c06900ca14b2a54c6a50d8d529e8d686d48bf717e42fd85fd0c85529630486d49f473ec47d181671de9528e37084daa943161ca4fc8050f1d52761e6806300ce0c6ca49549b865603d41a5549980c601940c15497894618a43f7872690731a8c41c45a38b461a32a4ac6ff0c95524e30282c2a9231a5ca485201a402216aa47d48f06c952461b286b9291f1c0c426548d89b6124aa45c06900ca14baa15c0292856013aa44c06300ca0602a43c74110b519fe33d867f09e15216104820b0d19520e346820b077d520602f82cb0e4d51fe01d81ef0dc951f625184350b2e114aa3dc59708a151e607287baa8ef14ac240547580c212843fe547385b2066c93a5471816a02fc70a421b83de086aa37c6990da951b6069946b834202b2a34c0d328cf068c05654658976117aa31c4210822451aa30c4050f561eb4910945f908a469aa2ec6030ce1516e2b891b4a8b316348d9d1b30d6d515e2b8858aa8ab1934a29c6ff109151469ed91a8a89f15bc2ba8cdaa7634ec4225544d81aa031c77e4fd3859a0b447e9544b853a0a12a22c41103425112a24c52308e1511e1ac8411028206840f49445812e0ff2a21c1a128830b8c1fe538383224e0aa1fc72f0e2d4cbe9978716a87b4a7c036543ba47e042a9ddc0b100524eec0b1806ea87302f495c543780ce0ba405654358bfe17d2a19c4831df550c606e80e51dd150be3748708a85b0134a15c7090e2a206a3ddc0390f754b5696a8284a8530a7ca13c1f505095096356868ca847026404b8640a8430c641e6860700f20b0a3b7c2cb06061dbc1424287859607c414e8286a4cb4994182541f8c920c1aa0ec1a501d6048aa0dc4f9272d5066259855a9f373e6c27c8f94a7e30f4c1a853df8bc228a61eb8283077128961d9937c94430fbc19d83b88a93152430e86d2943f01ec0c24a058ade161a4f6c59d139f1e9c3ff49b7873e0d421a7c229069d0e661cc8350932b1b7c367496d8c1a1b52478c3d7252d1fde9f887f727be273a3fbc3c90fed231617483fc91331b749bb47f7918a289451489ed11e21b3c36f86dd0a26143c502896d1442265444c89b70992071434d853f23e215ac304860d0fee287c400847d0b0a15b42f954178bfa1b3aa0ac5852827200c40c54118dba1b3aa07c6810b154fbe3c98348918b28a4462884324312316502881727de23144f6540d87921b3a462c5310a6a273c9fa88c4a81705642975409866a0efaa03c5470a49501619a8354a8070e641ab540180f605640c153ff8d5e14329fec6af06fd4fee37083210ce14fe629c86d2a7ef0cac1ee83648eeb1fd43ba53f582b24fce23e852ea7e3231429a89eca7df245450f41158d5e04541bf53ed8522478a9f5c60d0bc54fa61eb83baa7cf056429553e58d9a1b2c33753e38dc20c8421953e18dc21b3a9efc53113d94f7623e8528863b0c2c18e53dba53a1012153c2fd054d) (q (ReplayFast.packedGroup 6 0x52442008e48820b0bfc2649023072225241d08971088228d435d884d0f62210c9108461008600fc0828e7306be1012082c125099221b401a8a0f07420e741c88971124225240e1832b020a0d2c1a4803304264d1a098c94509920bfc23084c3099604c4aa641b7882207a2098d02310da28d435d884b0e0204c471685148263010c020803f1c9a04c40db85d704e209ac2c78e511cba392a716d023146a1aec4258701108620047168569026539760f794f29c5b139c436803501ba175c507858d0b0a163caa94945a046132417f8a350d76210c40084610142024c01f95431d8a556c7218a0f124e5534093952103d210942c294cb0ae228aa493c0a5014214442af42ff88c2130c01f82ff1d8a118401f8e432a86541c273955b014a02840498511128a1b840f48926928b550ca83803f08c21444301955b1c86139c05280a10d9e54d4493d521024e1574230803f1c86556caa180a10126249ca9081412a6a07a4a9d84250d9d249e0c5851701ba20540858e6d0e6a149c3e5956b1db50bfe23084c30996132481180a50142010401f8035124e1b2c37086550cd20bfc7168e6f128a157c7618e5d1d6e145409281410a52390474180dd03163a8c7658ee305a24962765c0a301420d641fe8eca9d4700fc02d84891c4d251626584c308c2249c37086550cd2132436582ff1c5a2514737c5170142024c0218041007e00d474a8e9f1c9a3a8c749852705a23a6c030843508e21f4c394818b273a39ca4a2c9450a4e39ba4a2c0a301420114020803f1dc614342cb86af0d560ff476589449cdf139c2888e6e9d5b018492e4e6f8a2e0284049803f03d215a47438e7f086a51f4735d2e708e138b626484cb0986118449386cb0dc2195433482ff014a0284295855f09ce145c0508093008200fc01a851103d239ac73782db1c5a39247158e4701be059402e8189249538b6735803f1d5a398c716818b01ba049ca7d4ead8146028401f803500ba03940c8883b28f24a9c942874506b2052c1fe81bd1cf539be020803f1cc239bc72288151d0d39ae0218041007e39347328e33102a39ca17fd023014a02840218041007e00d42ae8ec31d3e39747718eb705b6165c17f8e6b00ba064495387290e8a1f043f986250bb2120476c947d09ce14540a08e41264a3a0a17fc03f00860294050855d1d3e3b8c2cb82db008239748118035003a0584ab68515024a05040c28e411d06122406e818b1db2018417f92591d5a0ed4765556d807e010c74f8ee30b2e0114020956d1d96143435786ab128955b605080a3008a01049ff83fcaad710d42385567832251e250ac0a1003a50340b049278c061b3c1e4956691eb23d44938217142955a69108348aacf408c29a88cf0d76210c45e88010ba2230cab2c56f0b09384e7098e1502d2398a709c16b02ca384a901c2170b19232e23094fd2406232cab1c6e10c06532a465c461007e53f490180411ca638dc06e84c30992408c01a8a350d76210c2eb8a0f1002163c465851509ce16142c6955383e610e4019801b0f82114a465c041007e05140ed85351195480e01f80411ca638dc06e8ec300863a5426184cb0992408c01a9561240628d44b8889d0d76051442681b30f6210140cb835f05b24962901d561008600fc74a92032aa555860508093024a07a4a615553807e01047298e3701ba0284049950709ce1444a7d81e9031639e2a83c0a50142157aa1fd43f00dd53f601f805b00c238742448ebea9f71eec434851110c5480e16d82cd1d8e196475750238142024ca92920320461b14a83850f0a2607a4a7e94c32a9a173ca7d54fd8a261b14a7e9552aaab555449e497192ca13244b85507aa0e144c4405507a0461af43628043008254640509203012604940f490230d8a54940228043008200fc01a88672a0e24d485f90a51cf2407424c835f017a03fc08190bd25a6432416d86f928f5408e2879022aabb00fc762550d807e390a811d50d2aba408cab08103126a0e4ca8e5561aaba25f2811d55d0142480c049950d024a07a4a8380a5014201042af9022a5ef006400392f6aabf157c741555d81425494052855f2a85556e020803f1cbd548601f8e849457180c2ff8a2aa4070e8c90186df2a4a144c44095532a4155661e6831b0865554e2ea954d110154ee301954ca987010401f953aa4070104a6186c50086480c1f7837aa407530c36295252aa6480c23080450082555e82381291fd5480e28794c30d8a1b7c49a897d02062634aab83cf0d9e480c47d80412a22181c815821711b5555e4c481250142024c02081e3115e06f480e55538a1e530caa989352aae25f2aa9c50f29861b14a928045007e554c26495592aae25242e7894508923af2aabc1032aad55662ea89baaaaf1b14020803f1ca5554e49e9553135955562648948aaa7010401f81031ca503f607f80fd0de1530ea6195518d520e3ca5754c38dbe530c1d19520aa87011401f955123215486a92803f0d8e550ca90955188c23b82aa7c46122cd530e49a954f0082530c1d195432099553e081897d0d4e530aaa6c88f09922272aa5d2b90e0e08cc3fe535f86564d7aaa4d3330691551e9f78a04aa8b0f5c1c25543814a0284353855ea75717249d585caaa831a64a9fc60f23e1549605280a12a3e5492a9dd5372a7638dc020803f2a7b049c729553b8082) (ReplayFast.packedGroup 6 0x186471684610142024c02180411f323fbc7e78211111e04ac7db81e908220e2c7fb835f1279084676c83a104e23b3c7f1413382ce21c207ed0230c3200fc7208f970a22139c27d803f008638cc0208e2b1c6e028401a886b111e27dc37c8e3f2a1a12640fc8fa11f5a3e7c3938e450f0e48dc21b859908861ad44258701026609c471a826b1c6203f40f78965046a10041ac92d31c7103f6435803507fe0e2c1cb8303127a2424108821501f910de435843713d53eb60508093007e03040618e2f1c6a10840f44fa1808200fc71580a10126065c0c58e39036e38ba21bc03f1c6e07e40218e33008238ac01a8f9f086e391419485a28873016c0308e0f091238f20fcc03f008638cc16682711c6907de0fc81f70f6910de93a927308a6005c21c8437250a0d847cd4f9f8b2e0b6c93a927308a6005c21c8437250a0d841ae8f9b8d6a1ed44204f97807e541c7204619814a028404980450086010401f8035112e18648118e3f1c7638dc7158e4109b61be40a08e2f031614442ac85170906123c71e8e0f00c2127c21a950d08e202cc33594f90fa638d47e987289f231ef493991dd24ea003c08546f9814a024ca9884db007e010c71980411c56011471d80350a2a139c3fc8e2f0906123c0c58e3d1c1e018424f80b32a1a19aca7c8e351c8a3f4c37c947c9f1f011401f8ed49efb1aec44f49758d7611a43e3884a8b2b233c0e1897481cf0b3401a92a70e4e53cc37492370b32165407380e9046a1ed407e88410d6a227a771c05d24ed39be30187f89cd711c43e5876294470b6496d4a038a6a233a4ddc6e129951fe6765953527c11f46a9a93e103d118664dd88972046029404980430c321fe48058fd1201e136ca988483091e191c8038f0100c2127c21a8029016221bc735901105b6165c3e88a230bb61aec42188010b0a280a735c0411f3a010c7e88a2f8cbe196c7f286cf059a23d47518fb891eb00d4a85818b24a121be21a849f014a02842c7855f0aba139c28b8e6b08a51fe630c85cb808a40022e3c5cb0d0e171a30cc9bb112e408c0528093008a23d47fe84db29f2400c73780451ffa19ac7ef80bb1dc6174451186190ff21f0c231461990de010c0228fcb05b601047ca856b108e14c4251861913aa3fec23e8a2e9dc700b402180451f960b6c0208f951ffa00d435d884b0ff615ac095818b0a6a4ae43838709277e1c547fd806f090a3be2737c0451cdd23d64dd88971c5a23d476cc26b1f8123d675b80431f9e00b40208f9920460b3476783ff1db23b8c1cb88f49dc71aec42587fb0ad6540c0c5853525413b661ff80bb0536181c1e683030d9e1e0c212870b1f6e540c0264ecf80863f3c16680bb03de01047cc80a11d963edca81818b10464ae496d83590e0e3fdc92692d3046e165c8064ecb8142024c9ce4eb784e23f8a716c0a50126136ca7c866b0c8e120c2478e2d0cc13a8e0a095349c5b02840498043008200d41e483c70786079c7168fad1f8e3e3c7e68eef0172062c7e98061093e00a49299277053e3e841d78fc49c5b010401a8e2d1f3e3f9c7dd90091e0602ec166812b0316018424f802924a138b6020803f006a129c75193af1f6a3e5c7f08efb0256062c02d80291c593a8e2cb82db094e028c0208035003e018421a87d10bb2177414c8f911de23f547d78029016204ac0c58e2d809a1c2ca6d49bb912e02940518093008a010c00f8fef1fd63f2426d86471fe6120ca7c8fed0cc23fd424f843505b6165c3e885d90bba3f5c1e3829891371984332827e912f0114082889b1fd6226c0228105007e3af402090470086440c26584c9014204a401580dd13761c1c384870f24aa1c5491d8787274e455c7168f6b1d46225c0a2933529b9225e082803f008a226c75e8041208e04a444b4ea38082011482380dd007e3af401581290086440c049913d059a4cdc1824e2d807e011475e802b014201bc40d816302d605a485f907f076a5374894829f227926ee01f80451d7a00ac02090470252013244dc105008a010444d8e2d20b1226e44d8105014a028402289bb0abe3ffa737c26b1f7d26ee2658105026226ec0a081250142011400e802b01ba38b48678e6d1efa39bc0b18165211a122429481609cdf010c0229117005603dc398870d25724c7487a8263229539b60b5943e9c5b226ca834a3582c64c02515ca2b20de05a47984a2b82d6059478f49bb9136408c28a489b820a04c444d80411456283c09284c9137528ae096812b1f35283e0228041203e04a47d949bba04602840498971aa6a07a421286cf1293180c5158a35141e25162b88921a99a1aea44dc511112f1324811889f113a54ec35d886d9086200443648958d221b4a436c531111222542c2856d0ae215bc44d88970c5a205623e85f28263041401f80451da621b426184cb014a02840988125028238ec73e88151197139c2af4815807e01140208e57031603740218e99014a02843dd82d305b23aa4764855d0a2e0ed440a8e6890db00fc02280a50142018402e8ecf1cd20bfe293855c82630114082803f00863a640208e570986132c81180a10126145427385691cfa078c0f484111d92065c1af82d9107639a40ba8e211c76016c06e9284820b251446584c905fe25148118a3508c2010401f81310a2205044dd83a1073a09c41c88971124225240828e510656)))) (q (q (ReplayFast.packedGroup 6 0x4d6a72bc0a50126136c02280430cc24462710c0a50126136c2ca80fd091e395c3358647025a02e40158045009a1c1c384870f0e861c543c38e691ec620fc7bb83ab1c41395e247859501fa04b405c802b008a3dfc722d32f1cd138869928f1e8b2b00fc02280411cae03f475e85951c8a39f40c580dd024e042c39b87550e6a3adc76880c11d52072c0b1816b1d323882754c567112d3a66060803f008a010472b818b01ba049c085873b0f0e47740218e99012600d4609829b1db23aa476982af09921314758886b059a023a76cc03f008a010472b818b01ba049c085873524f6010c74c82d3284d3ade01f80451cfa3b640178eb69db31c5401f80451cd23ada769c09318260a6c0218045007e3a641578eb1059a02fc1824e6982d639a2764c0930566304a75bc48f1c413a9602f81f50dd139be0178e69816601ba722c045007e010472b80dd02823b2ca9a84251c8a54e47684e459d9600fc02280411cae1044764819700863a642108eb1059a0d7c72280c31cde4a1441d805b1cd205d47104e6f8282130c2628e6f13e539160a08e3f8142024c0f14e3d82c638ee1e38c129c6b05ac9b6494b805e22260598e6c8b2b03f401f80451d7a02940498889028239f471a84c109b638ec7c786c508ce1f1442486610d760e440218045007e3a640208e5712960d7c764840b0792165271dc03f008a3b5471a84c1008a00fc75e86c508ce27dc3e2869510921ad271ac03f008a3b4407e8ebd1112050473e8e350ace010c022803f1d32010472b8ebd014602841c883a107fa24f41af8ec89c6b011401f84e7014a02842af8ed29113139c01f80450082395c05080930a2a408c4448ed11c6a54a473e4e35824e159c447488989ce011401f8515204614e40208e57014a024c26d95310ff239f4093888f0a76222424185289c6709c473b4e31876a399a717c04500861aac2e44e2b859a38aa716d4530c9538ae1698ea492e30d7c4114949825623d6943804c90d31c1c02647f18f8a227c37ac8490d7510e62a787f10e79108e1ac885283f3010401f818f03323922099c043007e3a740608e7281fb07e401f813301fa010421184ed1c563e647168f9c884707e407e8133094a21a4021804108721bd43628e2d1f323f3c0cc84231dfa1224802843504e23f8c03082cd017600d47cb9275024a012493980e708a600541189284884738b447a8eb68837108c20d48f5816200a40218fcf006a111c76c46f58872129405280930086010401a900b1fa23e742468483091e136c0cc90071e02018421a802901621bd4a3e90110cbe3f941668f9711ea04943fc8fb88deb02c403080431fa2028c01a801f0f7249cc3e5871524ea11cc40d82d30bb20a6c14c8fda887300fc25280411c7e38ac21c8483091e066471e8e0f1c86029404984db007e010c719803529f219ac7228e3528fa49cca6d44cd8dea134a0fcc13308c221a401f8e4303f21b1407e80411c5613b40cc80431c6612944a489710c8e13342eb858f04d64f0c718845303de004c42b4971807e390c0fc80411c56066401a89f30c0625c471780c109a61f54a3a87fd1c7a016c2448e0e92e305043fc494990d204cc01f84611c861b1407e80a10126159c26489491c5e05040f48425299504ce43480fd0142024c02281331ffa40043628e3b0ace13247d9814112e138ee022803f1c7640047d686c500823e540cc849b017a010c7e580351f4a49d439487650fbe134c32385d70b1e09ac11b81ef1f7d3ebe0f782349f5b010c0228fcb059a09c47ef4fa5808a016c0308ef909123fea7d0c60f0b35285602280410d0e14324e0c60f07ba51ba108c0a1003a0f240b04133891a21a407e8539014a024c26d84830a5228542888133135a27042a389fc826703f429c8869014a024c241848d09b614a42478133142a14442608fa113aa084435d4fa18a7a3e4e29d89bc942b01140208f95007e38ec3fc8fb302562224447853d114504ce02280411f2a00fc71d86c30a261b3c50a9535026604ac7d948699f4200fc07e80a50126011402180411c6e3fac7c98fc9094a06642768ff31f4a3ec426d952f0cd6049428888691fb93e960218fc900823e4c01f8e37014a024c01a81b3025605144318f97270a3f727d0c045007e3e7e71b8feb08c23fba434c4a5006a066427688691f2f02ec16687fd0f761c1c002804c9d9f165ca764e9183ea215a720c217069a527c2c64e3985a649e2517c0bb008a010c86f8f49005a27ae151942c90df065c96d4447859a07bc151925300e2111c38b8765046d1be6021803f059a0b2c748467f8d2e49fc902461982b20cec1dd45cba186118485f459987aa239221bc6af29fd03f607e8045007e38ec8008feb00823e540218fcb0c3202840498437111e04ac7d9826b04e2078ca9a81e91f7e3f7c0b183ff084a4b1c36784911df110de30c80fd008a00fc71d84371ffa40047f586c513ee21ac05e80431f9600d40928511135a279434a86b51086210440087e30cfe13c42c484df09c200b40f7942f257104ce0228fa51f6605f40998ef8886f186407e85cb0982029404984db0ba227ac81189f70d261ad4108c8490f8a118a07ec619014a024c021804101fa1184108900b1fe63f447ce900f10d6136ca988483091e401c780849f10de00a405889eb0b2e28bc808421181fa) (q (ReplayFast.packedGroup 6 0x105451a81e68af3010402290470086440c01a837b22ae0b641af886524b1131694e86ba887b165407e8041008a086c8238129005601f411091650a72225c493888e8443011405280a10126123c26d94f91ed6191c335916b0162013489e82d10e121c3c38a8787060e0ffc9dd421b81fa165403e843d008a01040a0846d098a1b1413582210252012c82b9041205a1cb4829821b1e2238fc2bc817501be404a10dc041008a010c0949035028200ac049803500b60a8c3fc816301ea4c3c10d90590ebe126ca3947f9854607bc16692570aee0ffc38b875f0eca086c11a834506b20e9a2bcc041008a010c81a82cd08da415c0a080351c7e05d42bc90130e9201740c9808f092e122482a4579808201140b181752702404a2bbc2a300d908862ca80fd00fa10f4022846d098a1b140a0802b008215e405e804d0e0e49542bb8221208203749d394631d951e2e0cc81088aef011423684c504d610f4015804321fe01040228043206a02f40a08863006a0134383872d221e0b3c0cb87fd092e28bc2449112844302f444f8863036600ac0228041059a4c7438387090e1e4954926875d0f0e09ac3c583590d2e1ad4424884d10161ec43fc886f03de08dc110905301ba51fc2bb859b080a507a110d24d059a07bc11b8863008a010401a835f10ee166c2bb856f28fe087c11080df054603cc8098f1102ea21c243bd41f093a0f6c3fe486f808a010481690f101ba4e9a3fcc0a1012610440f083a7079250123c5c045008221ec9cc823507160e24816801510fa21dc9d394608af303f42ca807d008a11b426286c50282227c21e8043222a452423182cd01761f14424826b0d6a43cc34b9398898b10f426281290af21cb62088eca8af313140228043223246348a6917f059a02f443744c5808a010482d44c385fa1022236c0a501260504a9887f909b510f62108eca80fb011403e90bf087a42dc022827121a110f607e8045008201f480f80dd0086429c2ca8a0f263a0b34383876d24aa4e9c865843d08da3cc451583b5285242ba236c0fd0b2a01f402290bf087a058c020901f01ba283c02190a7263a1c1c92a93a721961c3c3c382cd0176024c609829b06060ffc8688043008a429c507846d04d6426a236c0a301424dfc9cc443d808a010480f80dd141e010c99090a680fb03f42ca802b008a010c020812d1c4201f421e846d0112062c0c69047206a415c8208ea9263a416c38387090d8a493491d80f7002a038411a949113ed11b62ca80fd025a00ac0228043008211b488a9057229203743c5446d8b2a03f409680b900563aa447a443d80fa165405c80fd00560114020843d1d5211b44a4904688db10f4754859500fa03f405c802b12920114020827120b510f603e8e210b2a03f4020804520ae037409680b926110d8605c804c86bb0374096872c80fb38842ca80fd025a02e40498045008601040b1816b02ca0d7488a90571ef6422c0c58c1305360d8403e82af21e644d495c81ef05a64b521b0c041008a415c021911522923e3c98e92db0e0e45f43b683b5284e44d21aec0fd02d6058c2ca812d017201140498043008200d472b835d208e40d4788905b1826122414d827120aa41047c78061092e4c74383870f0ffa1e1c0da830286bb058c07e85951cae05ac71d80450126010c1ae91031e92446460982710912124487f911300c2125c1b08ec9076a437c88782cf108d0d86138826b057d0d760c580fd01ba058c2ca8e5702d604b405c802b008a00d42618f6b1efe09c47b18f8f263a208c96d87070e120d841ae8f7724aa0ed44128f5700be4cf475287fd09be11b42bc843c898738ec2ca80fd0126304c261807d055e3b4c0228f1f091209c426290f7226e018471e4f1f892e1224262c04504e24622261c18b025a02e40228f8f09123e542618f1f092e4622261cf8f0126304c303818b025a02e402286cf1f2a3c7c261849d092e13148c5865513e53e5602f806122660ed496d917a9f1f011416682d905a6451c1da91249e3f062c0968e7d817200ac01a92509caf059409680b9008a010c0208035145641dc83f9013211e062c244908904e2018424b907b263a0b349154e3d85a6211a4a4c18b129138ee710859501fa04b405c802b008a3b4c73e8e3d00d605ac71d8e571d52422c02687070e864e0a76ccea9117138f67108ed31cfa165407e812d017200ac0228041009a1c1c38687430eae3b6471e9057211605949c14e3d8b2a03f409680b9005601343838743008a01047548e3d264a404a71ec0b90056024c0c58e3d12913b667108ed31cfa165407e812d0172011471d8a2b1ef6062c75481ca9cfb165407e812d0172011402181791c76062c73e8f491efe09c47b183ab059a4b6c7bb4ed39c42165407e812d008a010401f9165028a3ade754888e9cfb03f40b581791c76062c2ca812d017200ac02280431cae3aa488a83af075644d48be82d325b5395e0c580b9129138ee07e80450082415c7888ea91cad05e604981791c75395e0b583c91171388602280411c42062c0c4818d2026414c1d58e210316010402280a50126136c330905a9c43165407e80a50126136c7108e571cfa01143308665025a00ac7bf914d1d6339a474cd29f263939f6052809309b654c424280450d9e1984332865b23260b6c09680b9008a00d48c4914d277e) (ReplayFast.packedGroup 6 0x110422281eb0abe3e343358f64857308bc03e80fd024a062c05c802b0086123c24182b91e9a44740b58e69093e10d438987190f661d5c989847085730294049848309b6062c05c802b01ba010ca7c866b0cd20ae415d8f448573010c33180b900560ae473e4669894e127c88f466380b601847a542b980860b447368f4e845f01f407e802b01f20504092822f01720ae4331804d08c2010c06e80a501421c1c92a87b3087a209489084e70882111424485592236145c2384663817200ac331804d0cd200d41ae8461005603743839255104a11042448271229e439c030947e8cd302e4230802b01ba00d487c804d03de1c1c3849255091220948cb844100c21ba2331c03506ba1184135826322a50d760c580b901ba4c7416687070e1649549268825089211149e042b988c20d7415c826b1f150d7606e82b90172118405280a11e7e4ae43839255087a20944658f88857302e401582b8857705ac98042b9809a05ac1ae421b80b6086a117c4610056037402180352152435c1178f3500b602c4135909d043707bc10d92b9088250ba117c22f04d64272117c043215200ac01a81ef091209c486990b900c210d4a17931c843707bc02d80b125721c1c92a924d28fe042c2218089046d04162b5843d0a6a1cca07cc0fd01f2530c092803f00fa01040828e5308c20ae4a95410581f25584021803f01f203f40948e95024a530c15c8ec104363a240f7822f01f203f409494fd01ba530c092807d0142024c01f803503c6058c0828491090e387475f80b700de10d496742b9814a028404995310fa2136a10dc0f92ac203e407e81292aba00fc10d8e1d016e01f424c822f00863a5406e80a3003e0ffc08286070bfe121c14c8ebf04ce3a9c715843505723abc14f87810605041607c94c3024a54d49f08043007e03e407e81291d2a530c09280412a6a1b3c20c81048437010c01f80f901fa04a474a94c3024a02840498041043508be021803f01f203f40948e95298604940508093008200bc0198e1d1d12086e15d848f09221b3c76081e908321b84082c37b1d760d7caaa40f980fa03f4020803f01f2394c06e821b1d821264aae8105033213b43968eaf0cc600fc07c80fd0082394c06e821b1d8201f424c8105033213b43968eaf0cd21cd491d822f007e010472980dd00863a54050809301ee058c0f381e3082a14441bd8ebb06be24e2396c03f0082394c0218e95059a030ca7e87ba820b03e401f807d04363b040218041020a408c4fb872d127a0dec1eb85788e5b408c4fb803f0082394c0218e9506be15e2334c0f9007e01f410d8ec101fa010472980dd00863a549d3843d020a408c4fb857990aa27f2117c0f9007e086c760955d00fa126407e80411ca603740218e950146028401a81451cf2218c0c580c11d5215e439b93a71062042c75d8359088208bc04787572686073a117c863007e010472980dd00863a5401a82cd045e3abc37686638066099c7444579807e0104729818b00863a5401a875524ea072c16c82d302ca3aec7188ea6843703f401f804101f2394c06e80431d2a01f40528093091e387401784831d7e127c21a84db05721cd49d3821b1d76064473383ab11350ae602d8043007e3a540518035003e1f2c38a86e91d4a11cc0f78ea70bb23a2414c829b055a01c405a8eae843703e401f80fd0082394c03e80dd014a028408584e709da157c76141eb805e016c06e818b1cd202cc38b87130e6e1bb43fe822f021103e603e846101f202c40f59173091e3dca0f5c0f9017602c403e846103d645042478f6083d70294049938501f202e4058807d08c2024c0228f6f0b9607ac33186690d9e0ae499841eb808a01f423080f901623dbc05c85cb0146024c248841f064e01ec0f540f981fa00ac026807d08c203f401580a30086010401a801f0e0e1c243d9871501f2442c827917301ba120c247916f1ee6127c21a847300e23a942ec829b053244c207cc70724aa1c2403e846101fa010c020821b0af2412c88380dd274e456c07c80fd00fa118438a802b090e12247b7806f02c607ac2cac419299503e607e807d08c2010482580dd0086441c384923b0e0e00ac01a916d00c210d4a3f8ea521d644b407b80f902c60d147649511092515e610d87090e2a1c1c3e480fd005601f405280a30126010c020801f091e15e48198f0f09b653e424186470cd641440389049207e129c2cb82d10c4a177414d85d9053240ea2bcc7092476029404984db0cd6198407e80dd0056010c01f801f01ee03e40b1834503d60f341158276844313b4443421b844200fc07e8041028a218c38392550e1201f4230802b008600d4861904b220e20c40c580dd02161104222821b0dd1088601f80fd00820514384871500fa118401580a50126123426d888f091e15e411085392a4a21b47be4579a03a39a47874221807e03f4020814510c61c1c92a807d01ba0884862843d833213b4085422181fa037438392550e1200ac03e8043006a2094418818b088213b422286e92212086e11787fc80fb011410d91690b2a086c02280fd005601f40209047025208848b280bd01ba010c8818035087a459c0cc849b0af21cb489e82cd263a1c1c3fe805f00ba44a41da907e8e5b086c2ca80fd00820114823812901ba00ac03e822122ca02f421e91670332126c2bc80a10126))) (q (ReplayFast.packedGroup 6 0x3c248138eb1205104ce0998093008200fc01a81791826391c244817b01be3964724843503121bc2099c041007e017c02e8e4f075e391a082c2712085039e09980f901fa039c0f586c5020a049c44f897501f207ac362813301fa0414093818b01ba00ac05c851509ce50ea082c0f903d61b1409980fd00fa039c110821b020a1fc4234410581fa00ac07e807d01f204cc07381eb0442086c3628104844303e40f586c501ce04cc03e80fd044200ac0948105820a47bc7be422181f207ac073813308da09ac01f8e8d00863a740508093045e54d476581e30d9e09c41ff81631d6a4b1c2488e24820b0374082888e8437010c01f8035025239cc740848f04e2385473b802f28e20e0a0f5c0e701f203f40f5821b025200fc76f846d1d09086e099807d0436143c1109022843704cc0f580e7111e3df442587fb0ad614e4a9141eb81ce04cc07e80dd024e062c0f585151efa139c424810b0f8a4774386846900560d820f5c1eb0aca408a0f5c0fd024e04cc44741318e0a1b4a073c0fd01ce049c0998eb681cf01f424c8461026603e401f81eb0882548470a82711cee122473f8061086a198c03e8461007e010c73982cd018603e4a9086c5093204cc07e80dd006607bca3f821b01ce1f5432381990262134a220cecb2a6a08bc2088421008600fc36786030922121c70b8e291c36387c71186c50bae030c166819706be01842c78852843700fc0218e73006a175c2c7826b0ed239c20f5c07d026603f407c802f043602dc24c84610142024c021803f006a007c2208ecb03c654d4117842102c61b3c301953b0c0e01bc98d871724e607ac36285d70a2a163c273838b08a6555421a80ff1d363acc2238e8a83d702dc2308043007e00d47508eb903d63a3a220c03f08c2548403584c10926180c13884411ced086e07e807d01f204cc05b802f08c2010c01f8487043654d4739952104e209ac73b8e71059a110415192830c8e499210dc0b708c21b3c117952104e209ac01f8e77008639cc03580351ce20b1c10d444188c2548401f80431ce602dc01a954d070707ac331422f884a3b2a10dc2a310ea07ae0f782cd2506111c38b80ff070504ce03e80fd01f2086c22081eb093213040a08043007e08bc0998e731d363a847548061099609c474944cb807e010c0a08e730316049406e84cb02161eec39b82cf0df21d5474b81cb02ca0ed473244cb807e010c05280a109ce13b42af8e9e857705b40e5422f8a2208ba15cc6fd0d7508be03e80fd01f2086c22081eb0932050409280dd007e08bc73f952100c20ae444b84cb033213b43dd82cd1c650ae607c8141043601f401f80a5014226b4276955e845f03f403e80f9043611040f58ea9135a112427684ef00fa03f407c821b088207ac754902313ee1ad442687b110d603040c58499024a037401a89e5057208bc72e94588573408c4fb82d90af108be060818b09320aec92c81cf06be100a0f5c141024a00fc28881eb045e19a476b8e81057202fc399476983de1da215cc0dd007e0ae4399ceb504e23b7a15cc18b086a127c03080a5014200fc01a82cd088a0ae427687cb0e663b72334c125028214440f5822f01ba0294050803f006a123c7118e1500c2127c21a86690316386c05f82cd088a0ae427687cb1c4e1cce3968470845f010c01f8e9d091e385a0f5c0dd008600fc01781eb111239ca0f5c06b014a0284049803f006a07ac7408e7f09b6127c21a87d1045e39dca3887330332557a3e8c2cd05b639dc32f8e868e6700d40f5802f00d6016c06e803f24b20ae41af87151d4a39ec0378e75076a384a0f5c02f00b603740c580b303d639a2396c5170ab119a601f848f0e591106241821b01f2050409280fd01ba01f4021803f006a122433487330fa21fe474e8e81031605ac0598e6f03d71c5c38a87370572042c046844103d51fe607e802f043603e40a08125016e09c4a90818b1d5238d23e8c21b01f200fc3964733807e016c396c2711c5119a62448483043603e40a0803f0cd2016c7128e151d5221aa334c4890906086c07c814100fa03f4050803f003a19a47408e771c2a1264a9080c30e5a06640c88e831cc6149c108818502c11cb6017803f008639cc166803524a60a8c33146698912120c10d80f90282049407e80dd00fa0284021803f006a00740c586691c4a385c70d849901823aa41668445057613b40e58e2702c6384c387c52702c119a60c5821b024a03f406e807d008600fc01a802f02d602cc7378e350e2a3aa415c8e9d059a3ad2331c26b1ce111160c580bf0f750ae639a82b9254d0d76142877329010aee3aa87510e6e1ff415cc445021508be01f82711d09086e117848f057203f401580f902820494021821b21563ca413580b1212209c44f590a284370ae403e80fd005603e406e82bb0282049401a82711e6e02c410d826321410aee15c822f01f2050403e80fd057602c405d8f2c8577120c0a08125014a024c1ae82bb0c8e136a1aec02b01ba00d479690bb043609ac84a42bb8056037498e82cd0e0e1c3c3c3830505763cdc799826b00c210d4a3f8f268577037498e870724aa4e9c3848715005600d410d806f053e05a415d826b20e243341da90b28577426484983b520d50ae6117807d01fa049415c848f017200ac91f80a50126136c01a835d01ba028421e882509ce) (q (ReplayFast.packedGroup 6 0xcec1f783ba9e231ab44384f0b8dba12ac25b85d50cdd3c2603e89349e0f0cac7834e7187ba39c2783c20f06913b7e0af852a9dbb173c72d4e779cee323276cd2d910c13b5e66791a91ba53b4e2988d169d9f0cec1fd83b8931301f44c44ecb8656488a764c31d057e3ade11280269d6b1a942e64eb3838606ec56a4eb18d561732719c3cd1c653abe034802702aa060a70dce1b16913aa605483fc9d4f070c5264ea58a7e35f2751c691278d3a7e1e689949d3b206440194c69d3701f44d24e9980fa268a4aac07d12a93a5e1ee94509d2701f44cc4e8d82be0a3c0134e8b9cde31da744c69d07ba1b520e9c1d301593a1e12485c69d0705440c04e81814a120273fc60f0f3939f61bf8e7b834a03ac0b04e7787ba30aa73ac0d509b539ce91186ba9ce31e349024e6f8a6231aa736c819108a1aea734c82b0c953996264864a9cc71a6430786d29cc304fc0f14e5b8d4a170a72ccc3107ba307a72bc60d0c2e35aa6f0c60d0c2e3782262c4c5081139562a395169ca3009c727c3430d1939362988c649c97185c0984e4982324ffa723c0c30e3d3916204929d0d6d38f605381e89c7711242cd4e358c1a04c2719c313058d15e62bc8d6e9c6346b47124e2b8c1a1e72714d3eb0c1a389e408885d0da93896307946e9c47067405644478636111a710c60f026123ee03e88fa9c3f4f2c9144e1d8d2246d270dc1bd1539385e03e88ae9c2b4f2c9f54e1389921942708c1c5147928d61758670945f06740f34a2b862a0b1a507c2eb0c8127ce3488697185d27b605e933893d706b49d242d583260b524e8c19325110e0e25b838283d702fc0f549ad8d323e824bac0bd29e9259601d9472929306649dc4851893a2142427c0bd109d1fc634587f08aef018c2bb41f98c0207e249ec0312505249e01d8ea491fb0654a6b48f5894e51ea472c2e328d9232e0d1855e91871374a0348b98792500241fc0bf107d20f624f883c906b00f441a422f835208ba387c1a90e1d03f606480fc913f00bc734489b8dc2556244bc0bb28e10e661e58398911f0f7490a4831807220c240dc0b110351fe619a87f8911317b48fc47759112016c02f88e713ce1dd44f8481d80b6017c46488a7103a22fa444c8e7042e279a443c13923c121f62cb866890f712f443bc2eb015921d629889d0903b245410b93d510391dd61548775122921c619d837c90df242c47e8603124613242ff89111236245440b882b0c961834494486d8d361b4a435c5311205218e415864c8ff30f141dc47238e46000c00993b08fe30eec1e083c723f11f463fe801308951da634585c88ebb1944a2986ba8e6702ec3344705836615aa37cc41127451b9e19a83c5077519de25b82eb0bde18fa334d2f70dcd198e25e81af0ab918f60fa86768c771abc356845a8b3315e46b6860b1ae515e6307860d1ad10ab61df82ad23d50bfe01482fe8aef00fc06291d089df07bc16c823489971a34236c57f004d04c63488130888f1b8433a444187fa0f0c1df44218b5653921c1c5ef28ed0d8610191f285ff02c4a1e804c845f12d417f422181d64a2a10dc1ab07f907ee0fd824c842318ec055863c83f30a4415f41798ade281430789ec82674ac40a641058eba1d8a07ec2af182503e6349856f299a1ada073c59729d501f6020803f01ce03e403e80a10126010c08280fd026639347248141045e3b2c0f183ff0842058caad8e5104d6392c36792c709223842099c041014a024c0bc8461026601048108491045e1b3a099c041014a024c099817989b611b433090248267118402080a10126010c81b902120c63c4c0a0826b1d96078c138902f07fe058c963904281fb041402080e701f201f407e8043036604cc0158461025a05e40c281f9206e418c78982711cd23a6482141f9808202940498045008654c426d86cf0cc2196c78a903920d2171c0b58597118505e6247812d0172118402080a50142010c01a903720c61224138905d2086018424f8435059a4c7438387b30ffa11c40c785170aba4182099c0fd01ce010401f81791c2205ac0d98105014a024c0c28ed91cb6136c01f8041026505e601f80e70082041407e81791cb63aa40fc816d117107e601f80e70082010c72680f900fa04140bc8e5b2ab61b141388e51059a3aa44fb886b0182126405280a3092201ec36788e503f227cc32482fd1cc22594209826b1caa190c725818d0b1e39720fcc86b018206cc01a8647099a27f40fc817b831a21520bcc03f0082029404984db0267198472f410581f23a8c020803f01ce01f407e81051c9204cc72d848f0906384472c802f02d6127c21a8e690e261d0c3d984710a2e084472380df03120522099c03f01ce01040218e4d01f201f407e84992ab63aa4060826b1c9600cc0f782711ca20b340bd8e1102f204cc72383d502ca22e20bdcea901fa05ac15185991db104167518041005611840bd906304d640bc810950301724ae438387090e2a04149268041008640dc0f782cd046e110c0f58f1302f2405402e80df28fd07ae0b5857682f700ac02080a50126010c26d846d0c8e123c0bd9019204a3c1c138826b0162406c80b82a3059a4994941417b8082123c01580b9025a05ec7228f1482f7123c138826b29f205ec09680b90056010c020804d0e0e1c2492687151cd23c2c7678f1682f704b401580430082) (ReplayFast.packedGroup 6 0x92c7268fb6a06b0d841dc4e4d8792120405480ab2ac63a04034846b20c241548378e4d206a15c41419415278941be2b894151e2d39367268c70a0d706e47db8e8109123aba830cc6d0a6231e282ec3c91d020cec82b815520b301a40135057877e0eec1748298a0ab318c2988c6e9f6f092c0dc8e879d0e2c742998c609d0f14c429a8b1a8497558c1254b5199a214c4662424b849606e47438b511f6e01ec829ce811d5e0a3c7e84fb7a04e15c4829853117fa085c8da91e70d261a5434b8dc71b0e3edc66750538ae2302410b91b523ce1a4c34a86971bca364c66c8fb786763924a6484810afe475a5a8d027171a14c45c0424b9d0e06e412590528dfb2d142988b468497092c1e38e811f6e01ec5a885311b7e1a44757828f068252f41dc86b905ea0f5c37e4b5180f60f1c74080691d5e120414780ab01522d42125cfb70496414e68c90438a623432125ce8123ce11ac8218531091236fc2408eaf0d2212dc35c900d1086331440b8f171b6e15fc356824aa0930ceca64504387923a0403484891bba120405580a91d5e2d441b080a901321a441e486b9030a060c42681b329c607a41da87b1297605041bd8cd096a3377481a8b508497092c2e64eaf87923aba81ac0250682132c1dc86ad07f93ede5bb853117053a1e74381b91f6d40be1eb83bc9f6f15c429985351b6a1a447db857108d640bc14193cd278940be18b8603078e0afc814c20f23693ede5f88f99842e46d2743c1b91d0d2dc62a38d8896a3375430b8b71108246b43ce8fd51d120f5c5a88ec98d160ee2743c5330a6a36aa5b8d2291ba92d466d58cd10a8e0ceca648d888373558c0dc4b3d9006162a467cd210a6a2d420dcd3e71d9206e459390291d0e4f9c2358b0f042e15c47db93e700d22ea49f3861717362e2c5878217119e2d4476f90350f56216459e851503ca294435581c5080a1b4490b909e967b233c2888b710a7e223c59e833b20113a1e76481b927ce2c9c8148535180e348410b857108d63e6440c85df0a6a18246f886171bc6085c29a90350e7e1eac743851515ba1aac07a81bb025e39c420280fb19ae0f5c19d902e9d0f14d428891d5208652ec7438cd6a087085c2b8816d203140a69f38b95972a14d46ed4f999006515a15bc2b700e106e676493e720523e640dc8b4915fa15c410b8587100a212490c8b5283733b2481493e71f3220744a281b88c3b2004a6341b9a7ce2e0c9f381b90d721a445cb41b9a7ce2c1c70b8edf00d211ac421884d102e1ec482181b90ada15d45c78b97201a009c59a8341284906e62ef85e505ae0a742048b97038e15940e281b9201a3c5c30e8a4910a62cd45c7839104924422821c81724423b7c9f3806908d63c9c1a48b3506522e5c78b9009171d3e6629a8f99128a34627ccc9451f314106355868ca07740d481bc8430d753e6676490290a6a2ffc7cc90370cf61a042ba86b91baa210c42692210f6237741a5816d01ea1014a5d8ad507ae33441c88f10a06f11ac35d8843109a205c3d885df0bca0a7420484031bba06ec36883dd1e2e2b546688dd5072217448ba4f999f3219ec34092809f3314d42358e730d760cac421884d19a2488440b8f99069a177c2f2829f02da03d4a308ad509120e446ee86d11ee140d64009456a05f09241c2502d8cfa39ca814d02927ce2ca48138b1ea05314d46378c79204f15c4a669218a043090c2bf820ca02f09247be4ec98a56057476f93e700d218141e38479202e408429a88cf1d91408623c8605078e057403489f71d914066a50834c964f31dc29a8b26a02f14ac76f93e708f218141e3815d00d2405c29a8e171d1a0c740139019057e15c4810501788f218141e3815d00d2405c2b889891d1a0c7401382bf2043083c0ff868f2369405e23c815d00d227947469016a03f2c5429a8c349d933a34764501b86760fe41dc50198c0a0f1c03488bd1d91405e30283c700d22794764501587ba0cac8d48e972922210c420884d0316488440b87950f623c9c2ef91ed08061874809c0bf1cb940462029513242940361ee91a91d2e21042b291ad2429402635684caa00f070ca5d5005828e4fa2801c5d507460c8413c4fff8c2e3c5c91a946e9ffb0cec354868c9ff714f47f244478c0a111a7fbc6fd0d6d3a1e2e88e869feb085c7f6c3dd26bd3f9e8d994c69e7f0bd479f4e1f9c3e3c5a7f2cf17246a3f527f1cde91fc314c46e54fdf83b606127edc53116f53f5ea0783489fab185c34c86d29f370cac7cd4f1184923c427e9c32523493f4618b94bc9f9f2f1c5f7810314d53f3614c83b89f97031c6094fc7a9a20d227e2c33b14420fbc354838f06c20df27e0c53f0da53efe354838f06f93ec62248fb09f7715c410b8fb78bbe504ca2b4fb19f621ae27dac7a710813ec6424880b0b353eb610b8fa58ade1a4c8da4fa1864619e27ccc7b10efa1e4c2048f9905553e761eb921e9f3305ac1a64f95864210aa7c7d2a30cf13e2ea8a8e889f134abc33c4f7d86763dde35683809ecb029c0f04f6399ae3ca46034f61842e3b2e76591a89e9f085c7a6c32b25013d2e19180ac9e9303243394f318dba3cc27a2c361071621c279fc1b308113cd619192fa9e67070c0dd8a749e631aa42ea91ae9e5b09249774f29842e3c9e19583489e3f0f0c4ca4f178aea185c2ef4f158d8e095c3384f138786))))) (q (q (q (ReplayFast.packedGroup 6 0x85c94153af8a7a14fc55d53a78a62344a887c53d221d4e961e4817f2252029c0d091fe9c4f389c9cec5710bc14e1617e9516a70714c463347618c2e1d829c0c159079242bc353948b27ce14e4811913526694dfe32787b10ad2101a9b6c21724060aa43be8808a15f05641e4852f27ce11e4857855ea6b70e8c21653438a6236ea99ec53117f14ce61959337842e52b2979d2f30ca126de1e48335136d4c8699084028e7f488439f5335a906415a998c32b2a8d4cbe04c855ea6431bfc3d7531f838a297298ec4bd0ab14c6e1ce93f0a19718348694e1fa196387a989c81910b6445a984c8431082205c8d69116a5f70f2419a91f9004e45ec05183fd0ff14bde1d193e2a5b714fc73152d9874a1b1a96ac60d1d1123161df88c507754b3e34c8d3aa58f0bf432647a78f4e20a2958c2fb05ee023a957c60b1bc94a8e4158829102e46b436986d90cf64f7a950c60d0d3a1b4a94ad0cf28a648a2949c2430b914a260e28408a50f0bf47fb5283a63e0d2293fc32b0d2e0d8a93cc693190d49de20287ab24423c9c666853119ad42be04d90aea4cb12d42af525d80c601a4048809f2919492e2408492a45701f44405223a26a0ee2149c01f041a0a4c0564e2d8c1a38b28bdd17b229547e6032802320ad47ce34886970d2633928f7c11d06f547864868909229547462ba860b0bc1308634b8695184146ce2988c68a31b462c636853b18bd462e29f853d18a545f62988c42a2f7028c14c46b186f61ac28b6c3c922520eec8b5c1a102fd456e1dd83bd00ce44d28a9c06500ce0ef28a7c091013607a4a44514b879244d4013914982aa415a8a3c151023944f604c8558a26f14c45fd513586820d0c01351318992468a894c17f0306031c0f4512598063474890c2fd0805447e16f8298a23b1a5434b8cb6a237183444a511995a214446c251178aea185c9ef946ea22b06cc21451138d221834878864aa21f14fc67e4f2d8d5a3cb287fc32b252543d6a8a86d4a1e70fbc19d838510e20e3408e486d8a8e21b2878d3c71059439e30688431082205c8d693eb0a36225286fc60d0c95434ea2a9218a19f183c32550cba43221048d6851b1fa942e62e485c5216f12ec22b50af814e06bc8ff4e2d899238b490c502f8a622ff22bdc283205d152629f813086bb183434e92190f3a210c424884107c60f9440b86ff235a4fac2ef864d0c9615242bd80c306b90e56354833b07920ee41dd836102a205541ca50a98c1a1a6c36a50a78c1a177c33d86d49e8b0fbc51086af1e89428e2e994b0a13f0bf4264875ca13b009c1a084caa13711244d6509989921a64307853f23e1425610b90938d222992848c4c92929423e081905d87464132757c2fd1d03085c9af4a65a43246d442186812ad128666018dd70373085ca2c92030cfa4fba0dac1b5037229940da8a1903723f6c0da8a190372417250cca1900f6180c0da83c71d023abc1478225058928660dc81b51432423682e8fdb8a6a3f6a82ecdaf0a662e1a50cca19252a373250cca191fc61a4484685311b7214c4ab18d11201a332419d905d20ee03e46e0508d9806375c10b86b9108641ae40092211fad3fee8d688f094cb319c2988c72949b2f0ca4d8a64918f336ca4d8ae2836b4f9c0dc81b516461afe29a8c72836b06d430193e70372558c36e93d71dbe01a47fd88c7170e2e8c5c88b0b169a085c287851316da0794526853f038a427c86286bf242d3feeab186030dba4f5c29a86dd1a3a37ac6eb8c03042e3cc466983dd1e4e4d7c3c482f5235a3a242ea8f0b8c1219c2749c60527ad3a3629a8b38836b06e4ab193e70a563a4c23c8edf00d206d4244802706823a348298ffb1e1641dc8358ba18a6a2e82835c535169a403459c4e8d8c0605741e3831d1d1a0b0a0dad5631d2634746f58de918e6375c5c386910d6e21043ca91ad13e201a401381ed068203e46ef907719a60cac74b8e89111e47b40da81bf09520b6c42b50538a6a2c8a7fdc53517453c2e29a8b9917222c2c5d0856f0d323e62125cba30a6a37aa0dcc24b143206e2752c53d1d4928663018f0b0901092e29581b90dba180c36783ad1dbe01a41258a190d4a23ec2654fbb8a6a2ca21cac38510e20e5408e4fb387ba4a5a125c1b927ce14ac36e86030d9e0eb49eb95631dbe01a42358483049628642e786a527ca132c3048e171f7601f4738c53517ad28660dc84830dba180c36784790baa3e249f249b181ea06ec738424b80d226c412586a50995092e23594190a1e092c6a98d891baa112468c8b830a26079456a80f503763eca4d8c50f204628644f2853f13613a2e36e85cf0c6a171c1708670849714d45c78b69172e14fc7f241b9849606e4745906b1ff601ec0dc90529ff741ac12581b91ff541ee6668d1507ba374a7fdd5631ff641bc2b8907aa11714f4447507ba0f614c46908c071be2335c844c3dd042e0cac34e8b3d1e4e216c3c486d70a321ed283dcccd17f636cc68a8dd30d3a085c1ee8b3d0f5a216ca5d85650dad3fee235833b20ba41dc7fd83c908d641ec1eb83b905064f1440c880328ae085c5fd8531180d41ee83d85311be23ffc6f1507b9b8a3ffc6e94ffb9b7a38046ed8ffb1bed41de356857f0d1941be6de85311bb541ae12581b91c993ede2a3853d1b2139367268db30a662e2a726c5310a6a2dfa125c1b920d6) (ReplayFast.packedGroup 6 0xe4487690351da64a5a82ec32f0a2940d61eb83b903fa08aa6f0cfc7065e3e2c1e483bb215e0f5c6358bfb1b9636146f09296a05f3e2c197902f09ce40d40ac8c6b17f6345488c907b042e071493b50358a2245b2817cfc71f160cbc817815918d62fec68a8ccd1b0a085c29f93b8a05f0f241dd916b11893f1e19783c91f8e3f14357902f26693f1e1978fc70a2240bc8b64fc7865e3e2c7e3902f065e0f241df8183215e0a0c0358bfb199a0cac941502f82b2374a7e3c32f19253f1619790af1ba53e6e2aa88c49f170f241a8839707920d548f5815106a24524113838925f53d8e34a869719693a061e486b9108620041aa820f28ad395611380269bd70bc417685c685270f240ac83bf04160eec1f993e70aa647dc1494de7a46a17826f2c6e110d9370e38d84ce8deb201437a4d8d818619246c1c2d12459360634b8f9a996f335c6c08f6290db180ca064407880a4a748d54395865652b2197c32f080e0e5428983c92702143c6d58fc519a22b546c485572512040c6ee854720b90e56203832f1a320f2444c8dd9270236ac4368cd10a1e0e524dbd4a710510e5619784071bae37743068bff05fa36241ca85470d360f5ca8a86da90db0cbc2038d1917fe0f2444c8dd905fa375c6ee87e787ba18347c5432f8fce3f14203832f136e31cc6018cd30656085caa38ffb1bbd1f9e2878407065e0f2460189b718e634749c088991bce37ac6d782171b1a1a6c2a393b919a60e541eb86d710c21ec489246f3811e1fb42a746d9867640d4438432f8a1e0cba1cdc32b2a910cbe1e49381065e3f142b8840711320e6c36c87e710da1bcc5d7486d880e0cbc7e2839b10da32dc62a832b042e551c7fd8d8a90db101c9c0832f1f8a0f2444c839b0ae21b643f3869b0a8e21b410b908f1ff62aea436c4070ae24e041978fc507920e6c36c88990fce151c2ab8c2518ea1834289928914ea040c7fd821120cd1f9e2b8816318c22fc46bd8cc31b62085c34d832b0c1a1bdc59e87cf1032216c2ef92a1069215343c4847108761ed2379cbe5177a40bc60246d99b6a370c604439b87920e6c197446fa22e36b2197c407136e4e042b883c9113221b419d839507f60f5c8548e552292379474087750db2238c5f28c050d3613742a3860d0dae360c42c88611002205c41b87b10bbe0cbc196846f28ae086437984030ee60be414246d9842e1b646c7869b09ba151c36b885910b6218491087e70f62144c56d8405069a049c27946d9842e183476986d90daa146c33e8fc7214d3a065d78c751d020bf4a8a4de5879222646048c791bde085c17e8de4a2930f2401291489bcb144c08e84030f5620045028de50726405a854cbcd1a46342c67f8c351a3e085c34d85470c1a423e76986d29d0331e462a90a918e939566308bf1211e378610b8ed290db22642b892af10da2ebc6048bf117ca30145de860d09ba3a2499e885a90db15c46f082fd1d024ccc3068e55042e3b4c744886d196d39566128e5518a94cce2b88dc399b2364c6e18c789d0331846618e651d014abe6918d0b19fe30d468f8c99205f1a6c26e8547205d423e6bd8db1215236d2732ccc307ba36d26f0ccd51b6231d46c78dc3842e0cac26e86a326663c9a6c0c6a306564cca5f1cc2518f24a8463a4abb9bc24abc6f744078a1e0f242038fc5157642bc9df8ea50aae144c944853116a235f48478ac89577101c7e283c9268642bc2ab85311576360466485130a7e4a248478acc9577101c7329343215e155c2988fc515762f8c65a82170656551c7fd8d7e95770f2444c853f0a623f146e18bbb1996085c7698aba9b8714fc1e48fc50a264a242988dc3042e423c52e4dc38a7e15c42988b3d10b62aec7ea8ffb1b854d0e73284071f8a42bc2988bfd199e085c19595471ff6371a99ec32b0d461d02998c217266139961e49343267a42bc8c688990a62319c6348abb0c1a217437f8e6518854d0e99e90af20c14cf620383c907370cd41cd8350a05f0cac81752a38f8e201a944d41d023e0094851c34320ad40bea4392a09ff70e8c8514ed3a4fa515a55dd2a11575360e9ce92350db1101e28783c911324e042039343080e4e041e48899277e410c2988ea507922fcc6dc8d7d05fa183434d93850da60cec1ca886125460f5c9bf4abb9576360465a860d072a0f5c36c4abb8d364a5c36983d70c1a0e5466444078a260f2444c93811da6101c99e929b0a622f8c5fb869b0c1a1b4c327c61d10b1101e7699381079222648178531080e4e9c5678d83038a26dc63482172772332c1ca83d71db24a5a203c53105fa4a247fd8d811576183432781c50d3a32d41ca83d70db2544c2034ffba5120bf4298869b2776193c6338acd042e07149dc840919921ea47fd83948c9f14c430686d310ba218437f87b10c9e13242b4840707ae0f741ca8ca6a7770bf429883c9278e2b340e293bb1a954f1e19a82fd0c1a4a8c369864f10c215a43d884c2a5130bf4298853f0ac63604306864f10661ec494453a78a7a14fc6c1528985fa4a249d7502f8792226488793a70a6234448178859100226dc619821728ad4f060aa8065066a132a817ccfd1a221a6c30686d29da74e0481783c911323b4c2988ad31ba2071417e93bb1aa14e16752853116a24e146dd53bf8a6236fa9ddc4c925e54a6e29e929aa773223c9048f26a507)) (q (ReplayFast.packedGroup 6 0xe541cd833b120227bc2c5853119923d845fb49ef872a0cbc2c58fe092030e541cd83350b164e0a1cac39b06760e542c589010a62409c7c5490187360cd419d83951202162c29890611846558c8d48c691886212430690908af71ae44218841102e46b49e2857b244d24064f7839507360cec19488df120214c450c82171ec20d249488cce93df0e541cd833b13de42bc5f28c530a623d3c5fe4c538a623d8c8334be587360cd44f790af072a14c47ca49ef872a0e6c19d90af13de14c47b1902f14332eec5e5900d17f927be85783950736240619d83350a623f5c83043959202162c1cd833b065e44dc10b8531072a3332480c39b066a0cbc737858b879205642c5852e91bf0f24288914f02b24e922c5c48903050e6e2c588df143224044f78f45073615c446f858b15762ef459ec6971fcd2aee10b8f611c3a33624f7c39b0ae2237c48082930b1645244f78a211e260a0c1b0815121e61a3c3568abb17ca2fc46048c010a8e185c6f386d2957724041cd858b11be0a4c4f78a2106c24524789815121e61ab414182170ae2558c55d85e11bc220624f7c571167a2f945f889ef17792cf610b911d28b50e6e46f832f180e2404149858b18a637c47a28cd70d3a085c6d9857107362cf428c9563254237b2629c58b11be0cbc603821712020a4c6d98d9109ba314c66b86a30735314e46f832f12020a4c6d9858b180e085c8a48a211e260d840a88df121e63edc3568de3140a49f47ea49018b16237c4808a19865e28646f449019202409c46f8c09120215c4816858a93df13746c049018b16237c1978c07042e27dc8a483c923f224046f0881910b637c488b8de312131aac2654901865e237c4ea8db30b16364426e8571196e162c19788df180e085c6f88fb71b221a6c1e4890120ba0e4436c83d71da61b5a480c6ad1bc24c4c6f1485f8afe4a4a07dc6ad01f5162e46f9149079247e42c58c7307920d544f78e548b17242414988df1202162c42f86910792314c35c88431082205c8d6911718e21aac346857f23c1314e6308c550a8e38d4ab18c7485270a4c85749099202237c42f89d5186a2ebc2c59149079247e43488c610ae20f2435c88431082213440b91ad0f62445c6388909184a0f7444784030a36179414e91b49213242480440fb8fc646b426e854709e61b5c07d954493ab0f240ac90af266a1abc7cd49018b16217c3488e8090bf237c63c88df22920f248fc835513fa39522c5c8df065e31dc46f832f07920d441cb8d210b164c6c56e458b87920d548f58159065e237c6d98df11bd2162c6c884dd1f6e0d443fa838919ad1fd634d8103111e217c279458b87920d54107857113ee162c3ff91ad0fea445c6f186ab2781237e29888de8eb31f7c3ac48df9202314c6e0829313aa237c5fb8dcd042e1a447a68f451991237e6298dc11e8a237a37ac6f50b0d237e4808c531b820a4c1e489d523f23e2c34890671776237c8d488431082205c8d691171f5a2fd27c5cbfd199e1a5c833490198a637047a28f8b18a637041498c67079231b448089d523f2308c8d488431082205c8d6911718ca3eb6355868d0afe452a7ccc2cf018648ba6e0cc5313aa3e2c8a490af1f3237047e34e4b87160fbc36c4dc19e9e2884789836102a243cc3568e4b17ee3eb46e04e4b8d22516c10b929b1c962fd283bc38b1dad3d3e3488f4f0d22419c94d8e352ac62fe2833c21728b53f1e7c589d518a642bc7cc8fc717f93d3e7a78bf69f33319c7cacc6d231a38d4ab18c689daf1b847ca439b8ae20e6a751d2971d46216a629c9d51f160f248fc8ed718a61abc288933502b241dc84786911f322fdc5e58a5d0d72210c420884d102e46b43d891172426419c5fa4f998d2253242b68f98a11f0f246298ed70d5e4cd40ac8f8b13aa41dca64856d17fa40b610b902d236941de1e486af266a056428891f91866319c53981c518da1a4435c88431082213440b91ad0f62445c2028c6520cf0f5c83b917b0771314e76b89d522920f248338691215e314c94d8bf70d72210c4208817235a445c9138bf507ae1ab412483bb070a4bbc8a34c5398a6085c833909313a9419e8578bfd215e314c4ea8fc7842e37346c385710d2a46d2629ced713aa3e2c1e491f91f8e42bc4808c672316314c42091ad1faa319481ad0772295314e8d58c529daf275476b9035211e3e6c84a906694cb085c532508fa06a275476b8691215e40bc833cbcb201a2eea817c21728b640ba81aced713aa3e2c81a8f9b1fad40d676b89d51f1642bc7ebcc33201a308a76bc9d51fae3b5c7cd8bfd1f363d846674ed79fae0cbc8578bfd199e3ca43c9884d1dad40be7b18f4f9e9e33227ebcf8b1f8e31b47cdc3c927ce05647cd4fc79f1642bc6364fc585fa468c2b484089bc3200c1928fd693ab14c41978f8b13aa37841498c6b17f6372c10b83951e8a3332149c3c923f205648f59057077e0d841494de193aa0cbc7c59149079242bc5fd8dcb1b0a15c47e28c6b042e14fc6f081511f8e3334510828306c243cc3568dc50c2e379c7ea4fc78ae22cf49508de51b9d37861dd83d7167a4a5a4eac32f1f1645241e491f91f8e40bc6f086af266a05646358bfb1b96275410b94570ffe46b43fa91172012371259ecb3d10b537867e3832f1bc205646c2853f1f1631ac5fd82170aae372c81783c920ba) (q (ReplayFast.packedGroup 6 0xa5414580faa4bf067403280d524bd4b2e06192e0a46700dc96551618b66156a879c49f086a112a507c0df0312052a4eec19926a9272644f93b7106125de2f78a0e929f0bd44e4492f808200fc9df41c78176014201ac8fb27624f1c9c28035038e1acc7848865872214520fbc3d70b91071e9c293b1278e00d44c491ab108246b474d8fb3038e0e844aa41c7a7824ec201ac989235621048d6807d014a02842af803513ba269201ac03513120284021801d038e43cc4a741c7a35621048d6807d0086010494b83d706f624d201ac9892356210434a80a50142157c0228043008200d49f18977274a21944a7892f0262215482691672212071c16e84a707c213ac9d981f7246525de4c491ab108246b442192210d2a010c020803f13ba25dc793820f2ac2228c0a281b322c239124eec0430a7e277494b53e380860104a8c53df8afa4a4a9eac69b24024a5a4eec9dd2211071e42687b110961fec0e3856b01861022279c0dd09c213ca8b0c2f504ed256e4ad83dd1271455e8b0859722ad4f4e0ac93d187920eea937c4a703de49ba9c2d385131214c403e8982a79b1b84a0b53c780fa25f29c2c0a5270a02842af898900fa4f9c29a88aea7831acc28a53bf83b605129ddc5630c954ece2cb813093bb01041af904c935326244ee853f0a7a26a29d8c98900fa3a6481193af92fa14fc4d253a5927214fc4a75385a70a1a9c74c53858d5601f44c9938180fa03e44c6537f8dc24dda9bec53910a94dee878864ca68704a40938e84a67b1a2c3438380a66713b49135313a73a083c14182bea5f71814370831b0ce11726022804300821ab42e4868b07094bbe1e393d0a5930bd421552afa5260a4476452938c024f4a0bcc69902f107ae01781ea92eb12644ba5277824e49da2ddc5390b75429e2fe90a6a5230f4c1ab4577835e15da0fcc3c703f124f605a893ca51300ecaa5528380c2525a92cc03924b149e60c693b29f2300e47c852718b2e51f4938823aa4df165c93780e6a4ef062c80a52358ece1c340268007046d489e095897508c247744128017000a4ec21e8c05d2acd0d3e1e8834ea3f30f548d851f581ea48928f0c2e528d13e267c4866ea31714f490a51838d9619e28bdc11907012fde03280630122026c5fb515582220e028a5c30f0c6219ca8a4c3c900ca019c04d809d26fa454a8a3c6ad049242e289ed1cb030944de3a287088b7b16f434645c98d5a17227cad1351f2a009a892c0971c7939be7db8e6f1b65447626b94c0a233009c0aa915aa15f055407850a9a9be19d21b9c3730d1938dea9b8e792a7a38da853c62d0be9424e0328067077d42463658184a11f15741179067835e0eea82ec4af0abd40d60ab852aa05f0b7c17285f4a05b0f5c3ce5019834a04723d2c1a501d6046a375c1930dd5189e31387f30f49405606e810aa013032433c45bb894216ea802c38106fa06ac08e478d8f1a0d227fac09522793f86932852e8c8b0bc4322414f829e05fc0cf80f09faf1a749fb4fc7992e14f464c45cb8b9639e27d6cf2725924fda7cbc1530a553e561e4815501e205fc09c916c9f271a44a4792189f171ab47a6868c9ec700ac0274f4f89f607fa19bc3370672009a7a6c33d067e009a7a2c6450ce53a0601d8f969cdf14fc6c24e6982ae14ba64ec2db017a4e624fecc9f0c2e32724eec9fd1f26277271dd1552306100486c4e2d8a7204c270fc07b0925379e9d78ac70a8e2af26e0cad31a4314ec5624723807a1c8a65bc79910b5076635481d898a7026405481e883b30cfc1be41d383b2074a5fbc1e902f927460fa89d097cb01d40c04be38d6e486493c4abb87e24dea18cc3d500ea0c641614a198c1a47c23bac77512d927ee1eb896c93ef085c80c49ef87ba1e72152c2171bc21de415248db80fa236a17fc2a305fd133632484cc93cb025c04a83fc93ab522c89a49c9841e09da480c5710bbd237e02b827e8a43151c290477594524e722edce730d021bd22bdc3dd0805148626e91f487370bf47fa435d8c1638ea1adc8011cd10cbe17e90f485270f7476c8e8881f70d741cd89e513d244d41ae839b1bae0cbc6ed89e513d245241498dab1bba03ec70f89091ba903ee1ae832f0736376c6ee8691052636ac1e48d890d72151c3488843108246b407d90050dad03ee8d68dd7102e445c6ea87e30fd61a4426e8547118613cc36b88950bb60f5c41b83b906b60d8407d8cd087370d741cd85310b1636e2149c29313a90e6e298839b06ba162c2bd439b86ba0e6c14985312ac636ec2908d471c5a36fa1cdc35d11be0e6c3ba48df8a420d741e491f90a6227546868dbf13921a4480686b9198a210c4208817235a445c81a8db68eeb14c42bdc9cd139244d2290c35d065e162c837439b91be42ba1caca2908050d76197839b066a0cec1ca835d18e637a46018f6119a50d762bd8901072a0e6c19d858b0eea27bc4718bbd17e230241ae956318090d762b88d811c6a14841ae47758ae21dd44f78bbd17e230245e68d8107ba14747ff901493df15c455d457b920215c41ca839b06760cd41948c2518f21a5c2bd8c6113de1ae44218841106e46b428c956317c527be6128697186a1ae41ee8843108220dc8d68519244d15ee1ca839b066a240419d8c250d2e31e41e4815927ce14bc29c846b0af524061978395073627dc4fd9134872b) (ReplayFast.packedGroup 6 0x7e275ac57d1d693d2e2ae948b01591e8e3d184af0a1e547c2ab81a927e526a634d92ce8f4717f436e866f0c5e3e3c33c89a90f46408c0d48f4aa0474fcc81148318e6e20c2811c50f0aad26a64d490230a722624022804100fa14349d749a9a04614e435393dd135155ce124827ea927008c115956d292555c6034806726cd5186031806528c117eea4e80672ac203ec34590a70bf555b6011956ca9270f54a49556f818650baa3dd47b111d55b618b822aaad31b2c8a7556780c6019c36486cb058955861e19092aabf0c5c33853718c024dc22e1c6890d16170aa49c06300ce524a9b9d3730bed55760948fe89f5706ec07a8faaaab70cec849555980ce019419d91e2aaab1b348ad47698d121da22fdc09f013a01a403385fa8f4701a404f809b00ca1e8a9e4c3cd27914c2e03380652615554e03380652a970f0c1de540980ce01941e29408a5e34bc447e55498c06124a948c229252155163029410aa871a547f3520baa861b8c2af86a92415550e35386e2aa7b0f1c15782e3077e069c056553b970214d46da5539892611aca5f46fd8dfa14d42998d0aaa6f076c50f5535878e54bc1479222aa5f009c0af915aaa5705644ea94610b2a0eeaa94c2af2519549617885f4aa474a7c40d5521940a1674107822d04ed5466116859caa2b14e49ee551381ba066408555118a4e4732a86c1591e2513961488a208037139400d5239a47216121a8c3511719542e1668236aa0f006411b55038e121c5444f54ff8932133aa7ec197202953ee08d8025049953e61ee9200a9eb03240c24de78c6a19c26e0cde71b822b7aa76c6ad07093b4e769896ca9d71804a6ec57d0be9536e885904f06be457aa6bc3a32791534617a9312a99b13e48ea54b9851e478aa59c0bb2571478625e91e0a35f1aa48d754b1897a12d49da50678352419a92bc401059e495aa57c6cd030152b6011801f0792488a181c3032571529e19d815f2605225629e8894a69f03740c5934ea91b18342f05479a85e4e72a36c4bd28d9429e2be90a6a8e75234a3994788cb3196433b5497893a4b2aa4ac7630e2a24f2a47c62d276952360b5947890fb129c43e548981620142a43c4ad08bd520e1c5824904f151eea8994baa6d319049b48642a8f33cbc0b28f1ca8e705a48364fa99f723c040b38fa8a8e305ac0b49070a1e343c4328546d85e21902a31c0e5021551861e78180a57b145c0b04303a57a0c0a921c2cf2485515621a849f0899514e014804ea87b11ac294543b835a048278dc05f00ba3c6aa17c1f1053a1dbaa16c1271de950a60d6856096972e1452581c51695509e53a8a710a7e2a02894d129033e05fa80cc0eb2031509606681e8a83f0484a03c09500ad4fa6259845ea5ef004c5a9c01910ad2a5e29f8a43952e07140e18a42952f2a5c0de8b4294a7294c6918aa7037a2d4a529ca53171a06ec56f4a53838a070c52952c9895218aa8dac03900760d9a801d4e904ed3b5e39b86ed09be4052730c1ab02412d1e1e1852b0a5e12d455d915a93f70f141aa48b7a90e1b5a431c5ff13291b6e3078a0527c620041eb882b2971168632594b30b090d465a385a10d9a0d444fd86db171622dc4318b88916f0e8c19085d525ee3b5c14081a1019a3982431c3a3170a1b34364860f116e0bd41898b050bfe2e0c5c391b510c522de1d1842b07ae389442e900317051b6e4fd8b85168e16841a886031712183c45d88b717061b6c1c5879d284e48a459983e507c6501a36dcb830c062e2435986da93f716843018b470b420d444fd51d9a83e25b28dac80127d2515a4fdcffb17161a444fd8397163a2e0c5328607160927ee5c48ffb17061b6e5c586910d9a1b2490c8841235a1b6c58283130c0210ac4fd8b868db72e2c3488a6523b10d465a3820f17060d445c28ffb17161a448da85710bfe2e1a1a8c6cd0d921a642b792c91712181419085fd160a2e1c30b9427284a10ac5c583d706a217547988b1d295e2ccc353832b16ce1b6c1a454278d320e5c1d18b1d14ca2e2a964c56f0d32183c50293e310020f5c8da882b171619341d192c886a31b342ea94af0d120d42a12ca05100a212490c541f87ae4b22a0ac24928271ab49fbc57d0b893e6624d819b1f31075e0eb83f708514fbe1eb822d06f94f96405885ca00715bc40285848b432d1c9f2884310922104400880b0dfe46b49fb8ffb07461b7c5c28699170615bca0985a11712183c7128a050c9a0f5c17a842b079a4fba2d0cffb170a1b7c1d183210baa400c33894af045a182435385a116ae11245b35413a7ca210c5c18ffb170a2004a07c20f14094fde9fb8b82a80b0c4c0fc53f7968e2e2c34893f7160a299458e9401872e4cb29fbcb472ac62e245c593e5108246b442486ff108620041e68313280250149fb5407908246b442486ff0c9622549d9864ca80b1834989540185361a445a388bb116e083c2c394570ada2e1c148929314421824599864b112a1b549ffc64d03360f8c9d953f783f22e1a9f7cb0527d3085c8ecd1d916391b6e3c491ad0f2a1ed436d84e906c94f9690c8f1f17154f8e712927d14094efe1c681db08510e1e1c38332a767030c24d922ea62715c440288112626161a217c3cd06361b8421749bb8c0a26ea9d8c04122b603ac0134fad8d3a3eb29d2c59722d11cce1668732a4031a749009214a6ab)))) (q (q (ReplayFast.packedGroup 6 0x3bc2a03c19b026e0db477b52a5831e4a92413c49d094e128c77e8ef91df601a44135311893a0b7493a4373867e0dca947c2e5251d3e4609c926a90773e442254629a46e18f22d4d33f0b523bf4960883b1df2564477780a91e02156c22b93650b1e16ac27385011dfe3c0c7738e810c520b6c11e83d11dee069c77452c1817a4cfa41dc5a91dfa20ec773819f1dd6030424c81a51dd201740c395911dde00ec0d58ef705b21ff43ea81ad1dfe159c98892c11c1d4c4641d8ee70276501a41dc5a91dfa1264ac88eef030e20ec77580c1262213b477f81af03523bdc774943105b20d7c02e9259024a04aca038e0eaaf73c0413a942ca62316a477e883b1dd612640609227267d20ee2d48efd0932564477794fb033a068c0d08e0f1dd23bfc77b80bd09da20ea927d5af1c1d16a62d48f009d031294abd8ef88b533a042d48e0e9d03493c77b81a10356069c7758ee728623a0477c931123ba209427391baa6233c049278ef7035e3bfcad481a703423bac05c8e811df255ec774805d2b223bbc01d81870e1a4ae47769311011d55ee25484211e054c46ac88eef059a57d2740d24f1dee069c774805d03423bac05c81af1dfe06ac77394312b523c04ac88eef030e1294276843d1d024774779870d257257f2927cf012bb6493c773819f1dd602e40d28ee900ba06b477f8f010152025426d95911dde0b6401d81870c8e195c41f8f032af61dfa927cf0101520254927862926223c0a927d5911dde0d7c16c8f012bf6493c77580b912e24e64afc55fd84ce3bb2afdc73b246e5644777835f1e02061c51184ef017657e677695f584ce3bcaaf8c65f09b556a60d081ab1dd604ac773550781764cfea7d8e0ea49f067c0ce8ee7249e3ba23f9d5a91ded18a6afb8f01006e1fcc775819f033a068c0d08ee71dd23bfc77b95911dea3bbcafa82712be218a23f9cf011dea1fcc12f8eee8fe702a409295f71e0204ac7738ef50d8a4acc77c80b9030e00dc0d58ef705ba0694774805d24ea1d9493987f3267e139c28a533faa0e114a3f9c58f0b2e4adc77c462985ba1b4402e818701521ca441d87f309ce13b4314933f1df157de25384a909463be477f94cd1df557d605480950c8e09c4779864909b63bf2af9d5dd1c1d57c605d8ef2abdf02ecaef5591ab223c02af6c2d12bbd57ae12b8ef4abd3578c95a55e7817a48caaf2c1ab0245578e01695beabc3034c98255df9e02096c77955dd84ba3bd2aedcef32bb309c477a552d9e06192424e80c30b1e0b2405584e725663b9c01c8197047a3bbc1738ef129021fbc31486d12ba508f60cb803906be479493a92850eca005411e51e5801e0044a96471f8c92030c16482ed05d23bbc77895991dda38e48f2871eabaf017c0fa94f29c8f192472355d59e06129c2548ef92ba713e477f55d1ab96073aae7c0ed0d1957362079350ab97049409595c982363b9aa25c2cb289556ce27384ed2b65571e176802501de571c34694c90d560932ae3c02505da16dcad4824cab8b16b478055c38a0e3bfa952c49b254957060d785ef26b956fe77a82511dd9565eacb8eecab7b005c00c810b0e7208daa3ed47d286556ee3de87bf23ba48dc08595b9802a08daacfc03f019e02b2abfc18d059e1ff23f4c499092e127477c8efb1e061fa49f452ab82724aaa1b8cef506e23b9aa7dc5a91e01121e04c959f00ad0ddead6803d1de6030c01680510e0e1edc92683771dde0b340f7959d046a3c0c1ac84bd096e3bfc77d947521e606640ca84e71dce50747744377ab5a3bcc061802d00a21c443ef87070f6e1254243858f2b263c0c25e84b71dfe3bec03090f309ce13b4773813929f640641bb8ee91dee064cabf55b7853a3bc2243c49501864b4477d84b71e06192424384d4ab6b0334a268e0f2b5a00b4ad855b382463b9aad8c0bd00a156be1378ef4ab5b11848e58e0e8e3f0a74182454186e23bd2243c461094e207c96884510e3e3bec2a084871dfd56ae09d91bcab530dac77a55a7a3aa3be2ad2c03b0e52215c3e9801908ed3a4602f8e90ab47061c0c7818b1dfe3b9c25784fd0abd21a611d8853249a000c4345599ab3a5662ad0c01901cd567e0a18ef4ab3b030c16d846110f9566e02f805d1de2415e1da8ee88c4b0b3401d88570e4e48b40f681f50fde0a6c778862507520ed42ec83b120ad5666707959784d23bd23f4c5ab1e011f261e481848113022477b8193045e3ba2044c4b5010202249b586450c8e17642f784d10fd23bc2243c4990f920b4432484990c4a17640c391d3090e149c77481930312064477b8eeb1dce0bb42ca837707f94b2e09b8ef48e3f004c16886490186126401e871e8f931f243ea92caab273bcc16880c308c221f477795932b2b094477a55939de6118424c80c31dda00b402887110fbe4b2aac8c25f1de9563e0d59349a692563609e8ef4826f56347759327026e03ac77481931dee10444f286f8ab1b0624774958b827a1e922d4c2751de9168e2d485a2ab13159c8564fa3a8e63e8a27fc4ff0d19561e0fd8280ab0b46a467055838ade167aa82c3c72a095606285868caaff0b3c919557d82560432abdc4a90ff950ae058942aaadb55b41625579834e03c2abbc6a527ef18b49fb55758f763e44a8fc017089554168f181a707714ebe812950521554b3e34585ed0881408e18b8f8f841e) (q (ReplayFast.packedGroup 6 0x23c3a484411df20c4477d80ed01b63a44778814d0a2e12042f8868d0a163c042d7845e88830c4477d82891e06008400e85a9026e02b405781c11dee1704777803b01d63ba402e808501b6165c25384411dd6062404787270aa24f0c42b87490fde3bfca3b80190bb2114c31585470299110605794fb289a0de6ad6887d1c1d0c461448f030946008400e85a9026e02b405785c11dde00ec0758ee900ba03b404280db06223be41bc91e908823bfa1bcc2891e06128c2358021003a16a409b80ad015e170477780eb1dd2021406d850326ba3bfa188c2891e06170477785970ac10a262d481c11dee170477780eb01da02142db85d905121a342f692cf24da3bc2144c1370f0a190c32385a901d603b40e08ef70b6e17ac77d8021003a02b40578ee9010a036c1bc828907fa0ffc1888ef3060e1e043a288fd1dfe1424ae047858b5203ac07681c11dee16dc2f58efb0b1e16d42b08ef88bd717ac2f782890d1916de09b81c11dee03b432285a31e011586010801d0b5204dc05680af03823bdc2e08eef01d63ba404280db093e140c77f855103123baca7d944d2b5a19a4707455180ba214c1ac958e8a0700ec02e8441832a023c3a488fc85130de42204137826e070477b85a925823bf4a7d8e0f017602e47798eeb082a3e4209bc1c11dee0a2477a836d026d0a2624a85c11dde00ec0758ee900ba0214047872724ea1d2491b927305123c0c28184b309563be477e85972b42026440f8e0f0a3f04ec02b450381d63ba402e8085092a1704777803b011e1d241448f0324ea49cc04c81c11dee036c77d88fd1dfe12e42578ef91dfa165c9688e0f2b1e044402b428981b6140a0e0c0eb1dd2036c0e085510e920a24281c4bd096e16da144c5510e92070421180eb1dd2064c1eb85c11dde01740768085004a16a4281858f0b6a3be41448ef10fe6147c2ec85ef1dfe3bec25285232b490a260c9808501b607d47488e39029a127c3b185171df649ec24085d90511147e3f985ed0bde1a3429785608a07008400e85a9015a15443a481c1084603ac77481930b823bbc07680db0f0a140c28f8efb0f9e4e1c8e9451f81d63ba40c985510e92036c28f814c8ac314242b045038382108c0758ee90b823bbc0768021003a16a405687850aa21d2406d8eff0a063ba4a3b87cf807617642f789d11de11e163c28eff094a128477c8efb28ca56a4ac047858f0a3be424c8efd09b2190a3c2c50728c915460e0842301d63ba40c985c11dde00ec02e80ed010a023c3e78eff0aa2126424b8ef91df6141c2da93e88aa303b40e080eb1dd2064c02e80850b823bbc01d8423011e008400e85a9092a02b43e78eff0f0a1d9c1eb80251dfa513497f8eeb1de6100418386470aa23be424f8efb0c86163c71c8ef10bde1fca3e7c4a51df215462da94e48847007401085a9015e4b0405684b11df907060758ee903260f5c2e08eef01da021406d801d004200942d48f03084602bc96080ad1dfa12b425784ab1df23bfc77d85970da2148c0e088210f9e4b2441e85d90fe63bc20e0d2c11dfa12bc77f84ab1df6148c04187490fda052c2a881630382221c77544239e0603ac77481930b823bbc01d805d010a508ca58927524e6108c27385011df2165c5a98452884703ac774805d010a064c2e08eef007652c439387ef08463bfc978859708b63be2978c6d1010a4b242ec92f0884752c49cb8ef91dea108c09e943a88471704777859701d63ba402e80850326108aa58c0ed01d612a425384a31dfe3be477d91e927d1508e78185c11dde00ec07585a90b1e508c35592f129621254254855f1dfd52c62ec858f1e063ba40c983d700ba021400e8727011e1fbc3a4862b0da23bfcad79555296156be0c980db0b524e1c2b052f181d63ba40c983d70b823bbc0768085004a4bc2a11c58f1e0603ac774819307ae170477780ed010a0094346857d25e31fcc7788e91249f03b407584a9093a129c77f8efd1df247a48dd47f3a9de0a622e0c54101da009412687f31df216e62dc85c10d191fce0768025049a0e0c78180eb1dd2021492795dd1c1e57bc3f981951dfe12bc77e928babd6564a3f9c3832bba383c78184a7007a01743f9928aa49f57cc010801d0b5202b405780ed004a09341c18f03094e00f40758ee900ba02143f9924f2517578c928524f804200742d480ad032a062477f8eeb289a51a4ac947f38b52049409086ab0d1a169c78040858592493c7818025010a1fccae2824c8fe70214af58ef3059e1fca927d5ed010916f62ff93b48b6f3bfc281c8fd1df511de230933e870716dc2de4087a9de0d841e040858592007401080250b523bbc16d82cd05a63c0c7798ef1010a02b40438299063a508a043ceef05a63bc416c8ef7076a008400e9135010a0b6c78180250bda021c77f95c11ca2142407840879dde0b4c77882db1e0617bc77d85d905b23bdc1da8ee9011a036c29188fd0e9a1f4c23a40859dde0b6c78184b71df612ec77c8435097a3bfc00e82d31de20b3477982d91dee0234043808501b6008489a83b507523ba429188fd0e8e1d343e984770bb20ab477681ef0dda00b492742218a7216a4110836d25163ba409080db01da139c28085031df21a3423083831df64bc4879438384420e0c77995a91e060b6c12b8eeeab5312dc2f5947687070b441658f030706) (ReplayFast.packedGroup 6 0xde216fc2891df20b9c7778597081e3bfc08784230bd604dc7738085003a00842d9818b1dd653ec97e8e0f2b3a3bf2087c5eb05ce3bbc1448ef9026e3b9c042810f09563c0c2cb823d1dee0b8c1748ef31de21c7c71c8efd0ed61f04a3e410f815617ac1738eef081e3bfc1448ef9026e3b9c06d80812582541c77e8ef3083a0b9416f810f1e063bc439d85970c5112ae2f582e71dde04dc773808501b60bc41758ef71de2065c1af92c4870709b470742e7881e3bfc1c182e71de20bbc781805f010a0b847799507026e3b9c01c82ed1dee065c39487d30c4a49d439b80ab01b616a42558eeb25da1eec412942d04ba383a312c5611dd20a2477c85170a4e20f477d44ab87060b9c778805f010a0b847799507026e3b9c01c82ed1dee065c39487d305de3c0c055840f1dfe158477482891df212ac27385c3239a3bec28b883c895753ec707838305c23bcca8381371dce0bb477b819705ce3bc402f82ef1e06025c2078eff0ac23ba41448ef9010a036c3dd8125261e564c0ab91bf1df90e0e2078eff0ac23ba407781371dce021406d801d004200942d484230bd612ac78183830b6e12f412680ad06b24a140cb8ef72b8e057c7fa44ab89565774707828925163be22f5c4e7081e3bfc2b08ee902be155a2e1c4b52a2112ae2078eff0846158477482891df204dc7738039010a007401085a91dfa4bf42578eeb015a062c0688e0f025612ac27385590a2e149c7568efa895704dc773808501b61eec03094328847007401085a9015e4b0405684af1df9103e2078411ab223bba207c40f1dd6104477982891df2108c7818597026e3b9c0428ef5095602e42e144ab833213b42d9440f88463c0c2088ef30ac23ba41448ef9026e3b9c06d8155081e0b8c77b835f259a4c344ee440f88223bcc06982891df2108c7818597026e3b9c0cc84ed0ac23ba4042801d0b5217ac96084ab1dfa0d7c92f8ef71dea3bec207883503c20494add45eb85123be42118f030b2e04dc773819909da02142d9442388223bcc09b8ee703320a2477c84ed0ac23ba404280db0b520b9421185b70f764a142f5812506be3bac77b841501a605540f045b78ac216dc77445eb88223bcc1728423026e3b9c0cc82891df213b404280db0f7604aca1685c384de383a208c411267d17062cb85b28823541c09b8ee703320a2477c84ed0ac23ba404285b30b2e3c0c78084110b6f017c0308ef11df612dc2f7815f0901104609b8ee7010a066477a82891df213b42b08ee901de036c3dd9285024a04ac1ac835f1dd61b1477b8411074e09ac4fd45b3a7864bdc22945618042007409b8147226a03c2255c2891df204dc77380db003a00842d480af258202b477e84af09563bfc4a48efa8aa3170c078450b8b663c02284c19926ca3bfa144cf01051216bc2d28e4e8a073bdca1b8ef0883b04dc773801d004216a420e42898512156a20ed37901ae3bdc971835f1ddd0a261448359026e3b9c04280db004a02ac04c8495097212cc256824d1dfe3bec77e8eef03320184960835f1dee3bd420e87bb024a015c37c8e0f02563baa20ec4e708b50a2609b8ee7010a036c1448495097212cc2568eff1df63bf40cc806125824a14273845b051212e477f81371dce12540cc84ad1dfa4b0404284b31df6018401c8727246e163c78085b304763bba144d33f05123bcc2818efd08ae139c2ad81371dce036c2d484f91dfe066408791dd0a1204940958ef51dd6513493584db083a10949bb4509aa0e163c09b8ee7010a48d477785b90b7e03bc7818ee909520f42144c5031dfa115c00e80210b520a2406b928f2ba9140e22b95d32582156c2c7845709ce04dc773808501b6066424d928500ba47947748eef01de16e2188d1611e01014618880508883071c188c00704690a2609b8ee701b60a2417082e305be3bbc77b8ef108ae156c273858f275a1ce431e4289826e3b9c04280db003a00842d480ad2b3e02bc0698e0f1dd604ac0c5925900ba3ba407784591e01091eaf58eee838312e42598eff0a463bea0c9c35f046904de09b81931e060bac17880eb24c5064e09b81931de603ac17182df24c5064e0e08ef903263bbc09b80ab048e4ada0e0c1931dde53ec707803701d63ba409b82ed1dee0b9c7789507012e036c2d484a705aa058c0e083ff08023bac9c88ef48383541ca1795be8327541c0c98137015603ac774805d03823bfc25482891c1e110477c85092a0e0c42220d5070b2e0c4672e95968513064c01d80eb1dd20174042927524e61c9c91b85a905123be42cb80e710a60064003835908a64944273812502410a2609b80ab256507060e0849d094e3bf477c850723750706a83819301d63ba402e8085026e02ac2d481c11df2165c4298359269107062838456832704dc055809701d63ba4076801d004206540c481931dfe3bac77b937529f623941768f031c1e3bcc77782891df2567477e84fd090614bca14413781d63ba4076813708823be40e081951dfe0a26283845f23b63c020e0c021003a16a409b80ad0a063baca2682891e0657847798649093a02bc0e08ef70b823bbc0758ee900ba0c44312450385123c0c92785028623110477c83111df6163c28093e88a0703ac7748189026e110477c85030a13163c2ad45038b823bbc01d80eb1dd201740428021003a16a409b80ad015e))) (q (ReplayFast.packedGroup 6 0xed411a8ee9002a07040a64289826e564477782cd2a0e53ec707803700a23be42598efb09723bfca3a877f047a3bf425d8f030c920c1c1ff883f1dea3bac0a08c5283eb08ec0288ef9026e564477782cd29f6383ca83803703ea3a44a40858f0ee65064a728efb29ee3c0a11ec28900a23be4207823d1df63c0c0288ef9095a16a402282e7070650dc77885dd2b223bbc0fa8137059a499a173c23d1df601840288ef9095a08ec02281372b223bbc16695070b52104c74882e70a05104e0288ef9081f163c8e042e7847604dcac88eef059a53ec7079507006e00742d4885710a6001c1ac835f24a20b9c77343839dee12b42d4819703363b9c77f85070abd08f60288ef92832163cac880511df204dc1c18ef704763bbc166950723aa139c11e85011dcd0e0e0288ef9095a08ec02281372b223bbca8385a9286e3bc48dd94190b1e575c28094cd1dce066477f423b892a014477c80450b5257dc781823b1dfe126c2508efd1df64984a0c863509b508ee02881b7a6ca3be2028c01d0b520144045840f087e139c080d58d0239014600e85a908ee01441ac81011dce048c08d84fd02720dc477f410188ee01441c18ef70b52062c7758ef5028206da07fc359003a16a409280ff2b91014623b80511dfa04dcac88eef059a0a24781823b020249c4a194101824a00742d484e70202104a11dd5911dde014477e841d29f6383c09b82cd04764934383876b0f8211dca83801d0b52013400495a308a63bac273808d1dce066477f84af119511deac88eef00a23bf420e8137059a53ec7079507003a16a4207843f09ce048c08e8359024a21a220ec597083910fe23b849f087e3bea23bc0511dfa04dcac88eef059a541c2e0841c887f01442418efc881f014477e840f083b0a24781440f826e56447778ee700a23bf416695070b52129c2e084e709da417477f4051887e04dcac88eef059a53ec70795070b525674028846109323c0c334858f1e02103c778806705d602b40208ee7083a219c211c0370ffa49d491992df0e0e1d940038053020608d220ec19708463bda207d5911dde53ec7078137059a1264a8384610cd23c042c7959d1e0610fc028801d081e3bdc178841d08463b9c9c980651dd206540c48eff25563baa211c19103323ba477f936b0caa194c1d586ce883b564477781f500be1264a7d8e0f08c204dc1669507006e00742d487fd24ea4b7c383876509ce014c11a81250206104a207d5911dde07d402f849929f6383c2308137059a541c01b801d0b52103c3fe927525be1c1c3b284e700a608d4092835f08270474773440f893253ec7078461026e564477782cd2a0e00742d481971dce0e0c11a876b249a1c1c0e380530012049408e84e724910e0e0cb8ee706b24b2a1bccef5280e06647734137826e3bca1bbc4612b610b9e092811a82670b4493a40519df23bbc0288eed06ee3c0cace933e80a30b3401e92c1092a00742d495991e0612dc25e8efb1dfe018421a847702661c9c3fe9275246e1c1c9398f01089656cc1ac8051070504ce00e85a9031e06647758ee729f604cc70790f30f7e1f0491b871100a6014409282e686ef0b3417a84b71df612f477f847700c24b0424a80ab0b52121c707802d06ee48cc1b8c18f1dd50c0e095837085d327ac77f42e786b2046a144cf01026e3bcc77a828904be3bbc13580d11c1e3bb416f8eeb0cae12c436282e706060ba477c43038b56156a174c2e90b1e175a174c1ef059a541c00e85a9046e493438392b9024a04acae58ee706da047477b84e7031a16ca173c01d1d023bfc041939b1dcd0a261448f0085bf0354144c6570962136a09bd5d91e0104ce00e85a909ce023609c811c81131804163408581ae4a3a041ceeb1c1e04ac041808b011a021402180891dde3bcc77a81331dee57341ac92408267020c0458043021f288c7774085821e16a404282e525fd043e00e802300d23bec780849f1df216aca7340898b52010c0228eef1df225c424f8ef71df608bc08740859dd6383c77980851dde022414483591dd6383c04584950b52157c2ae813709ce145ca188ee9026655f2144cef70802383c0958083011a56547808eed0b5a0c0c8d095b6826f12542d481370abd02267758e0f092a16a42af8089026f08bc77d849f09f23be2044c5a9021d021604285a9104625c477a83591dee4d442098089021f50c4774808b092a157c33184e70a2e04cc4124089892a16a405683b3045e3bec24f8ef90abe14142da868d2996179ca6f408585de0bc477789711ded00761448ef90ac23ba400e84a5093e3bfc1178efa803b158477481371dce021406d801d004216a42078eff0bd6043c16f8f030b6e12f405680891dfa513498380d11dd63bcc707812b08890226087840f1dfe0b7c78185b7084617ac1448ef9026e3b9c04280db01123bac0c592270f7655ec7074089821e0b7c78185b7081e3bfc21185eb05ce3bbc1448ef9026e3b9c01c8085003a0084a7d91e12b5a383c77992df01121efc3e092370e22110407f805281130a2477c82e71dde56b4010801d05be3c0c2078eff23c23bcca7d8e0f0e66163c09b8ee7010a00e42f5810f084616dc96f90f308963bec00c808885bf043c2078eff003a158477482df1de64c1c77e82891df20b9c7778597084617ac09b8ee7010a16cc0c58eeb29f6) (q (ReplayFast.packedGroup 6 0x1d343a487d30e3211c4004806e8117022c89382a121d1022e151829f21c9020e172865f064d0146060939480930f2c1c340198422190c25b85f8802b0f2488c401181724cca007c47b0b7900162088ef5000a0b3477982711e010016028800f002a3be4002944d0fd2126cae94005801e53ec024805101b2004477d8eeb002a3be400c8ee71c1e020c77780050e0e495492691d52832139c2c795b91049004600c8ee729f6128c2508010800b3bac0418eef00323b9ca7d8e0f0256012402880d9001e005477c80af009a00148e091bb0b1e139c91a91dd1049020eadf80191dce53ec707812b00923bcc02880af25721c1c3b6808300a63bc2041c083001e005477c850b23410126041800f011600647738051015e025ca7d8e0f0b52035c06988271dfa3bac781849b009204ac77f8eef1dea57345118ef68107003c1ac80831dde03fc24d8eff002a3be427c87e881ff0064773805129f6383c77e944d01ae3bac4118ef281070d6400a8ef9011600647738051015e53ec70795951dda012477e944d1dd604ac95c870724aa0434273845d1e01012600a8ef90936127477f8f030b7e506a00ac0191dce0144a7d8499094e129477e944d00233c0c0418efe801f0054777800f00323b9c02894fb1c1e00440958ef51dd60daca22401d866a27ea008c049003a1c1c3b680191dce0644774800f002a3bbcacd80111de60ed477895bf00a707c4a254049801e0054777959b00a202bca7d95e91c1d0056a7d8e0f00a63bb40f78051015e003c0248707249a08d407f876d002a3bcca258ef1046e0064773959b076a4a240c88ee881ff014c77681ef00921c1c9268235001e014405794fb1c1e00dc07f959b0ff901260298eed03de53ec707802d001e00647738051015e0264026812b1dea3baca2680d306ee3bcc77c804908ae156c273858f29e6511c8f240539dea09ac780404980321424773401d80a20064773818b1dd651340cc8eff015e53ec70780532b5a06da00ac00f2b36004600c8ee700a2034c775818b01ae3bf4057809929f6383c01b87fd24a21c1c00280530f761184273823a801f00647738051015e53ec7078ef7032e003c77980d31dd604ac08795df001f014405794fb1c1e00dc00c8ee71dee065c00792750eca1cdc3fe870701320044777835f1446214c2208193026e163c024801506ee4eb477c84e708bd0046a7d8e0f2bc6004400c8ee71dee065ca7d8e0f006e0144057800f0ffa1c1c00e85a924a2572c7758ef504a20404776400f80a2024c00e805f00c23bc477d800f1dda07f482c400f80c23bec007801100323b9c77b805103823bacac88eef06be13bc3b3924d23ba1c1c9d695b509ce569a0e0d4fb1c1e017477480611df6003c00180191dce065c02880af003a16a4095840127524ae40b187070e1a1c3c3cf92550eae3bfc41295d10a7e0fa2008c011082104060288099020104de02880af29f6383c01b8efd289a035c77592791de50406ada83111df1004600c8ee71dee065c02880af29f6383c511835900323b9c77b819700a202bc04c94fb1c1e04ac775944d01a63bcc08084571df211842118003002248f40e34101803208b421b401980a202bca7d8e0f006e00742d4810109ce006406b80d31dfa3bac09b87b704420704ae583031dea3bbc1b685011dee3be40c682d908c21f420e0c137249a014400c810103820d6435781f51dde0c549188ef1067608f416d8f0311121a3211ec1f51dde04dc92681c106b248c4778805100320404357822101a63bac05794fb1c1e00dc9cc82351dda004413187fd10e2062482b422180a2006406b8efd0202126424d95c31df107d62a081c18032091c08081c1026e1edc028801901a63bac06b8efd0202139c05794fb1c1e0074230849911ea43cc2288f031df6163c78086591de20b4c391818f05d104de00c82470e0e014400c80d31dd6035c77e810109ce02bca7d8e0f0a0213f477c8eff08c212640c7805303ea049416c8ef504423bda00cc10103823bcc11e8eef059a040427382890e0e1edc926813705ce107411b8019089d0b9e08084e705121c1c3db81371de608f477782cd29f60144926801d1dfa036424c844b003208d41ac93271de904de14487071de608f477782cd0202139ca7d8e0f08c23bf420e84fd026e3bfa144c01d0b520a24ac6811a85133bcc11e8eef0202139c1ac828909fa3bfa144c2cd29f6383c02884a503ea063c775944d2b5a0ddc220800924921daa0fac051015e53ec70780370b66107477e846103e908f600e85a92b1a150408d41f5a5be000c1bb4137894a1edc02880af29f6383c01b845108a61184009944d06e21ff2080c01d0b520402028c0511df204dc0fa84b906f23bfa0fac1f500a208ee22b8ef883eb04dc0288ef903ea3b9c0cc95d283eb01440e0c5011df105363ec84ce826f07d47788067047a3bf411d80511df2011409b95911dde0b34a7d8e0f2a0e00dc2d4814d24ea018477d84b3286e02b477b82eb038254b48ea41c180a23be403094191df505360fa8ef100ce08f477e80511df2011409b85a9029a156ca1b80ad08ae3bdc175952c829b1d94a7d8e0f006e04dca83823b2b223bbc16680511df212cc77d8061254e1d1425c8eff28ea1dfc11e8efd09763c0c324830707fe02ac0fa8ef10b520a2477b83fd06b2) (ReplayFast.packedGroup 6 0x2a426d4ef198f2151c62a4b7196e23772777c53d0a76350a776c3c307713bae91493cb23a13ba68bc93a522153b9e24e8e469db344d44624ead8afa13fa753c02b017204b40264e9180be0b2c93a4e8181ae136a3a6c7730e9939de02f805b1ead39c633c84930192387a727ced91c49387e60984929c1f11f42de4e0d867e4c0a705c5810419382634c853d0dad18a631484049b1b14cc6344d458baa1e8a69acb83191b14cc6d54b85970a14cc6d64c8b9e9a009c2c094c8991351c479b81651e45320e202929d243131ce6398b2898fb04640784c738a6631b2633c4a905a2063c0df922c98b703c42364c4b9f7631e261dd1ad28dd30ae7dc934320492d4e29a8b20964731bc58f81c3186d064e0f7949503251efe3df8d1d170e06ec56c4a7b95b62a8c0e18a4e94472d040e28b56941f03b4af244f189ba151c2784a038d2e1a4466049fb8a22115c022809f226927ae34a86911b0d27767378dd28e7f454c8ff410d81aa04321f5c19b07d51afe34c873e8c4b189435f45418baa15020c9c2d90325274634d8fc093930f34a6b49b78d26560a4bbc49f2ad51d2606b874892e3173cabb408381ae020a4a4c19f1f2102360cf808c923b0e74948491b840208aa48cc0b128a5245e014948891eb12dc4bb488782ca283a0ebc38d03ad21de2fe948e90d3016c78d4867807e485a42bc4b5211d214e19f868c907b12746c648358d2a3ec2413c33527e1148634d8520904b34d46a8853f1a8910e621c9014904747548dd8492897717cc2fc84bb10ed2086ac3827e903f0644a3143eb85ba0faa3e9c52723a50bae17585ef279d1efe3df81bd038a2d323dfcea715411e160da85288e671b8c9ec47058c0a46e235fd1f901f518563cc83628aa314fc382417b8aa2316c646869b18e614fc0bd86148aa3143c6458c730aa2185635f8b2327ce4e0a2a8c539191a1a440bdc55109ce155c646817b1912185464587bf187631cc301873316461c143c2461598e6139c6468ea30a6a207c591417b8aa205ec2738515189631cc2648a7b09ce323430a855f097a12e4257918f19063fec61d8c53038a1fa230acc4b18e613243238095034606b40d791c90fd218543e98c2a8fd3435c36290c28c2b31cc0e281bd18762c8c36f838f079e10b20bdcc4b0fd23224092855118e6323448b891b02f6144c645417b89923a8c8d581311096184c30a85350ff61d742b580bf02f649123f4c55109ce155c63987e920a61754410481587aa55123f4c55109ce155c3f488150d7e2c8c410cc731916323475184e7103f1efc61d82a11ced205636e92d88fd3154434484e70aae1afc11d8b228aa3316c2a8851114f51c160e1947a8aa3154438287bf8dc231cc29a9377079e2c8a382c7050aa231cc6468c3b038a1efc40a8c8a8f7f07143df87e8902b32347988c2b1cee40423f4c1c5243204c442586090ff619cc260856a8e0b15442e887e90baa322a217c447085e130438247e9990648a442188012aca31f22a8cc890fd2320c62d8c73191a312c26491f10c12184c30a8c8918e6312c26489171236246448e85310a6a319c591851114f615442e98c8b10aa4864424884b0dfe1fec328856b038a063405f922f0fe70a6c07d45518a221aac27c885f0b8e009c124856102ae15423f4cc73191a55042648c4a8fa7040c82586c520c5021e1be837f1cf6021a3e8c60f0d321c7a3e7c60f0e3d0436258810c8f7f0bd472247859e6230aa188c3cd0dc20c423c0c2172a8d1dce3b98e050c2e38223b9c60d0c1e380a3a6ce071c1a182c7054749896257c239fc5750c2e16720bdc18f02f51cee2aa8f968e670f24a0847298ade398c9f289ac86b718341ad94c68e4717e42f982eb0c851c7e4db864a85d3183c174471981a607a2387c22d05ea09e237cc60f1c4a4f942ce436782060d9a334c10308b9197e14b820c8cb34294819812b1d29194e176824c8c7b14cc5ea46359ce22bfa315ce310ffd18a690883628c4b17fca0645eb8ade216442d8801101e54822eec8550aca4f6a2e0c21720d516fe2b6867b294a17d22dbd18526cd16d67e190a11e82272481845b389fa40622d0c5a102b2198a2d6c07d1d321e744d245ab8932489a2d4c18b039516861e481808ac313f4a1d45418dba557a285c6932501142604b8f648a0f174c8d745058c1a4e72281c4a1289112ae048809b03cd121e3928645077111de3008e9e88bb03d4097873f240911462fc84890589113e7378df0888317fc40a443f8b0207d221bc60105220f1c162442b9e4e482474444238c5a4f7a18dc6e10c0a0c6c33c441d8c624dba209c3cb280510460dd93da881f4c8432643e986c253b21e9c069096a519a045c08b1ece3d0414e8f5e870f1b24366842a8707412c7f781291d810de629d8da686e336c49d38dd086d711ec07d4355955614c45564311863610aa183c6df2aa23efc12d842a86072f5c2988bd485d315bc2d042e7865647d2169c60b0c950a8619d823a85130f4c1aa4251860253ca11dc3c90475091e05f922c847b1804a7582bf0c1252da11dd3e72816419c93242378c020a442fc4221804e160414b81f588fa4e320e3ca03131107062ff860701f506de0658c12826f181c70f41338d161a1c1be410f8936066c3fe410d85e251aa080c0bf026503fe0b592568013126c05b85230296)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x19a60de8668a0b30bd40fc50579ab214d45af50538376130a822cb410a6a33c281dcb2d0a6a32a2818c0f1004d40961848315015940466b28c471d9632aa7fac19f0241078604c80a903c13e467c88d589f8714c46774fc19e4e3efe1078f3e9f630cd42d64f958a62329a7c8c5311a993e2e62281b917ad3d8619b931a9e7f287c79f8be49e9b45f46224f4b9aaa14c46a44f35a07605ea6a7c5311a9d101e1ea84069e1309f413c8efd819e015a76cd0192251313e6278fa518912d860d3916a861b0c7c186487b8a6a2d8200fc01f10f5388e00f8e2298b7007c62d4c8b803e322a75bc01f1d6d3b2600f8ed88977007c25d410d803e0432758c01f1e690f4e00f83d288db007c2364909803e242220ec01f08393a6600f92609cf3007ca9e4e55803e54d2729c01f1f15394600f952e9c7f007ca954e2f803e3d2a70bc01f1ca10c3600f830c968f007c9114abb803e2d1a00ac01f0029074e00f81d2942b007c7ca49d5803e41624dec01f15750cde00f8336934b007c7a649a3803e27524cec01f1ca9266600f91349327007c8ad498d803e4272265c01f0995262600f94c49307007ca34497d803e50da472c01f11c90c7600f831c92b7007c9de494f803e4bf249ac01f26e923ee00f92fe815b007c0564027803e009a46dc817101922f680c837e869f0cd41ce834e915f021494945cda3aa1732451c36d1cc1227614182f5297922061e788628b6f181c74f45418a62354a219c31317c9101e303807b05890f2e37f94d10c990e6603d8182872f18142a0435d878e0e6216cc01f27e6057c23e83b50b6d08861488ec9046d071e0e383b527e5071e2ff847d03ea17dc2be936a814b20ac96340a3803e4fcc0af822081271a34042c01f230901f603a8efa808717fca654041803e180477d8291046e17dc3459505010900d6ae7811c803f00d400f850f278d00d62738034807f15d41ae401f9d32028c00f8313007e0e5c1c5807d11b623ec49a8f61131900fe74c801f01460c840e382f5007e2274440954d0ca220b44229219114500fe03e801f014600fc20a94c2807f010401f8043008b3bf482240439d320104021837b126a1a5c00f80a3064226740528e8105ea011401f8093208e40cc729904b05b202f443e937a81270104021837b126a007c0518407007e0d7c32c84270c4900d601a94010145007e051801f079e22ba00fc01f0796028c049807d1d3248ac47d8e170d760e2c42189352442526a049c01f1c7e253a00fc01f0866024c203c4071311024e05181db012510ce1d080a28127028c1e780a50126528c21943cb81460f2c457c01f0146029404984db2a624f821abd3b30c9502861078be4803f007c74c807d01460e2c49a8697074248ac1cb88fb05ce22bc0508be5131a3d8446d40a1814601f41c58935072e43fc47d401f808a010c020803f1d3222f42888357270a143413b894f0142024c00f953303c608ac03d8137045e060a1abc0a307960d5c107804900fa24d44c689558d2e516245ec515038f071c05141d19cf23b0c2b38ec0839b04ac791408183a202040e64619879218622e4c499089507de01489ec8147028c03e88bd073e07dc2e48992917b07dc03e8993117a172603e9381134507de05181f71d320e7c45e45ad84520a220fbc07d03ee17244be85d1133a011402189a50b5a18243068eb10afa26622e4c1f700fa011402185c70c1217247178a150a7204c44d245c9808601142e38609137a1e741eb85c912b507de03e895503ee26924aac9830b5b1acc03e8955008601044d285ad13de3c224c1c07d0ba226748d58841235a18244d2860d1f2226642a3857d0882260a7c8c07d12aa010c0208855111e3c261eb8935067653b20fbc043008a171c304807d12aa27bc3ce81f712693b6e1ea82be9d371a4c74d4eb5862e2f9274dc60b26f5391617a8be587aa01ec30382c68bd7020402744078a6a385a051c95501463a6403e8043008217ac1bd83d7129e06cc5f28511080d2f964a780a1012607a2203c40712f9253e020803f129d17ae03e893501463a644aa8041007e17ac0d9894f828a38dc91545eb8bd64cb447d45eb8d2e1ae44219221008600fc1958349129e3912051d51d0146175478480a312aa00fc74d869d00fa26744c68be51d12217437f864d05ea174c2f5899297cb011402186090c1e18344c98eb5133124e62b784490b0a273c4d648bd8a1e00d2051c0a301420ff403e88bd126924be34b937a917b010c02094da882707745f243b7852e0efa1ccc29127da0ef4345833b035e4b4c9494339876e1a320e3c1c70a2200d20e3c3a107960e64209940906660ce410785130a2239544978989038e24e435a8edb117924e634a869712713b6e42188010b1922f629a88bc8b77182421540118b763b6c8cb918921aa004482f4f6796ea2d9c2a38b8c9c4701947114ef1a31a3bc46304f658276507a41dc51100ad004eaba801310753c8602d80611e41280e1e383b88e371a545014497892e133c38d80709e83127432484d49e47436c868859721550a7635b8843102e4dec14e85e09e3708dc25b92929e070bd47c74f0199f22d7c0e18d58910f221c89b8ea69dff026404a84fb0abd3bf6aae8eba9df70f1c14892f89df3057c078487b80ce21ea77bc05d25ad3bd605d803705a2129c9284ef3812a) (ReplayFast.packedGroup 6 0x493629891c98a6a2dda646cc8d2391209e1ce8826a493300c29a8b0aa48b2bec29a8bbc9d1b3a3466949558c1a432c4aa948ca3b31834415885923b219324a0c8ab0a6a2502915c2432455490665b896c93a318344e85119a232362291ecad50a6a292291ac6c90d960afa918ca2d122a2842917c1211cc2067c216522b851e0832913cb1f0a6a31ba911cb890a6636c259ac5351669485e3068df8a17b2ba454583dd153919062588640a0fb069c9694ea58a6a2b7a5b8cea516e13fa60aa80269d7741f48ac8ebb22ba42f47f488878a46221a851c15d0a5d264e1e38b4713260a2c0ad80ac9e03057c8514ef986863be20fdc321050209fc0fd82ef05da3c024c4c3d502aa00540c191e302fe03c403a841929c62622783cf0717c9352688d8d4927d54846a74827aa4130e9ca748280a3ff2d245c1900d172d47d629a8d18a3d32cd429a8cd0a3cb375c29a8b90a3c31a4436a51d18f121e548f651cd8cde46ec2e3461f87ba27bc42a861f235221343d889ef09523a5c2bd818f048d472607d8b828c67267400e44558c6611542e351af81320c9a8cbc1d30309463629a8c74a30b0cec88b440b88164d62089c11307f60dea18dcb4b0376070c56b410da5f60c6c0868310a307136426b80aca2ab026405481e6a26b0c5c0fc51198a6a2da2874ceed1c3d41de29a8b1ea05b14d45b54fdf862e3e2e14894bc9e9b0f0c1f790769e070f3c7ef4b7196e236aa780c6e1070e19c21f4c33b07de03ec1f44eed812a4cba1f4cf13144239ec1f44e7d8d9a460a71ac0f51ecd360e14782be9abf0fe41fd80ac9a9b157c0d4852e8ed314043b44d4b8ce646f413d4d498a7250f2641c53516c5313e29a8b9697b3346429a8b4894cb1e0c182499f86760fbc73e8f1293370cfc8aa492fa0320e12429c3ef07163c421abc53517250c66429900484a30f1c95741bf837e24bc1ab82510632409c5ee909502f50c661288357037e24bc4cd83190a6a3e2a4cdc99b212a4fd47a6499b9f1614c49fa8bd486332c5c84a8afe837f0c640df9056915f14d46ac41bf86320d5c88c8849125e06fc1e188af0c0e0f2c5ae85351aad22be457899b16b614d46aa499b852250849ef93710c6e263e4de89991dd922be42486ff108620043078a051e06193218cc357125e06fc1e18319204e355c298860700f638fc6a54319837e0d5c49783190522180492e8407115e083c2ed8c4e930b083ca024955aade192a18cd371063124be4aa81bf06ae32ac497898501f524be497895596b2254e29a8d52925f358c49792188633180414893df0632254a497c841125e46b46b0860d254214e44aa49859aa614c49fa8d4692ab354c44a93e71a8d24be4c8860105220c644978d5f27be254e31b8639137a02b40a8954a925f21048d68e630a724f9c89a8d46915f3e6c1488609205a1fe21abc1bf1ace32cc34b825118a206e45f085db041e0c4c0fc8fe71ae50946a0081bfa30a09441ab91370d2e4864420884d235a1e543d888af125e267c4cd8cf9189a2d7c1ee8e89111e29947eb94bb080612a40cc81bf1b0524be8229219109a1ec44208795235a210c910869707ba3a2444789c112da320c2018609095243a40c78ecb240a49fc0b688b1202522be6b1892f19e50d5e1289045230a09441ab9219109a1ec44578f01297522be90c884d0f620f7442a85390f3a1824307860d190615ec2b282fd12a63b7c29488af08fa2f72457d409115e355a4a9c9530c7b18f457f495392a614cc6a493df1a95254e5ad93df16b924be1ee92190f3a2134304860f0c1a1ec46af8d610af64f7c17e8bd886af44dc128c955131e46340b191850d2e47241288cf912ae254c6189095179247341f283e306ae33dc14885db041e101a1abd0952432212437f860d1c6a0d5c4974251a43221048d6869707ba3a2444784a904a2267c4cd8d4d189a152c5328ff719060b441234251a43221048d6888f1d1212a430483dd109a1ec43ca8697138225b48748ecb235e3f5c7fb927f042626140cc8250a1d3465c8748baaa39305641e486972432210c40b91c919f230c484a8bc9239a0f5ca0583bd08d60a0c14893c519ed473690c8841235a1e74712896d0c1233d49ef8cf6a39321048d6888f237f14e49f351afa43221048d683dd23161e5442192210d2e176c7fb92051fae320c10c8301024e4d3a8cbcc4927be05ea4aac3350512083c4c7895523093e6e19a8f9aa31f08a45f24f9ba7da0554457498fa31a461467983dd131e351c9be93e6931f46148c68f9b131e358a808c609041e10aa4c7ccf3188e0f744c78697202248643ce88551fee320c42086130c1e152c809879524fd3e6e8c6918519e60f747cd8d47226a21528c6d1850d2e359c67d9119109a1ec48c68c5103723b2c7df8be0a30b40ec6558cb1230a32ca7cdc3351f3608ea8c2d18f183e48642ed90951092083c5dc86ff17ca4614a5b518f8d22463619a8289041e51628c4c20f1c894616304860f0c1a32b49ef8caea2fb18b49fd516b904a14f42a38d36a2c3040c9ea515b8206151c900513796c614d46ae51358a7a354a894c57d03e9449e6af8d610c12383a1e5c60d0795446635b92190d2e32ca874c2fd0af5439631b86390159427631b94e109664ed22e6c5cd2769423e0dd845ca0c714d45a0505f8a6a3112555c5331555)) (q (ReplayFast.packedGroup 6 0x10441ed882723d225042b886f5066e083c1ce835287b70f6c1a780fb12590f6e1a784110d76210c40088c707b61aec42687b1123a3f9c45c8b50923b1a542888f3f184232e437dc20f0bb50f6e35d88431002531c64d434f869e0f6c37d91e50d2e1adc421880124be007237dcb23069f0f6c1a7817b01f647940dc9248869f1bec1a784108df70f6c48e84110df62db434b817b06564894846816d1dea51425b6c5110d2e1adc42091ad16d924761ed86970822323435b8843109a48843d88fc1123a05ea646c3db1a3a0f6c6468d330d2e1ad442192210822247467b817b099243c417a8f06991b0f6c208891d1d6a43fc0bd42c580ce018c16243db87b614442084b3d8c0a019c031956d05850f6e1ed920708212c8e41384108c3f363459243db8c3e1a5c70886b7109a1ec42088125167a2514646911907b631fc5d88b2309850f6e0df86970d6e21343d888410f2a212437f87c5108648841958ecb240a041c01983db170637647598bfe991b03ec59ecb3d191a31bc83b85311172318a646ce110822187c59e8125191a06fc34b86b7108648849028ecb00660cac420879510921bfc3e29119020e0f6c5c1853302da36ac9ed8ef587ae39521edc535172622fc264875d08c6192c77a8468820f0f6c08383648c3f187c7088945244e1a5c35b8843244248147cc8b8302da3a5c6ee4f998a6a47fa487d05f162d187e70880fb0c8e0a6c30f820f1d69187e34b8ecb28b62444487861f19013846708894517b1360e18b8eb70c0a0f1c6c14e1385ea384a708c6970d6a210c4008e11298e3462708cb3d01f622e48214c8d8d2e1adc42687b1108648847e04ba3837a2f32578c9f50a6a2332526c1bb169d26768c68b248a17474c0da413793aa04da208c4110a163a34208850b193e2a3c66986bb109a1ec490983d70a623324498c9a327a524b68f4924503724a12285c4110a161aec4218801118f531c8f447f98506101a285c50b1f6203ea285c0fb078e453c28586bb109a1ec4708450b8536104449689310a16328435d884910821bfc8d68ca30c1a432c715911b1f32192a373c2cf2765142e1e38c9b0ae21acc52686f48823104428588c7191a2bc43df81e5133a1a5c35a884d0f621acc20283d70dce1fe43d291a10bae4eba578cc8d118e104434b86b5108648840bd87bf1d2e2e8ca4d8af0991b03ec7d888c708221a5c35a884d0f62210c9109270918f104437d88c701f52d364009564918f104468e853111723442285c411118e323428580fa918f231c208899d1a5e03e469348c78a1610440bd80fb118d142e5a6850b082232363df8e9704952d3618b918f078e1a5c20886b510864884359817b1e4e293610792091499142e208850b0df732345a6450b88221a5c35a88430d66142c4ce817b06560f1c37d92088a17104418b83c71a5e463c359817b149a0cac107850aa03f4a647eb500389920b4a526c3a7200516b60e28e4508111046208901f0b5a2cf4526501f8b5a2cf45ec45ad81f616b459e8fb1149b292474b889d972e14d46ee45ad8d2e3f9c5ec896b0b59104644e8a4d01f62cf480f8b1f082229da80fc6970d6a210c9108a491d2e48f4a4d8b969c2f29d429a8a3c949b1a5c35a88432442293454e80fb2515293634b86b51086488407d901f1e52481452b80f515f922769e086970d6a21343d8884324421acc1d3889d149a2cf470b8b1f14ee06eca5d8c809c2f181c1e386b31e4e083c515805703ca292486384090d9e4a4417a95670d560afc93694851c2d4a4680185d6949b22741e386970d6a21343d8914f1c21227634b86b51086200444e8a4d298e2a72526c6970d6a210c9108a4d25154a3e3039322a51730dca4d8b48913b227434b86b510862004945820f044a515c4b58a14a5170f1c3598be524120bd47f38d29219634b2904c3170c0a174490482c6913b0f1c34b86b51086200435983a7251e4a2c44e94c71a494a3e8019493044a2852945d4c71a51400e18b860520054a26170824ca50b2c4c29a8c24a50314cc64b527fa05a362a68dc1bd1a3549ee1138fe8913b3bac44e8e9aa4f3083c801c2bf058e468480152719f8205ea0a7c11f024203b40a745ad866e16b2759c16d0985386e29a8cd2969f2d3c0e28b88949329247598e1b1a31264e0108992837f1acc0df4f9ba8123e6a209c3cd08253d060618f4089e31a6c27845ab817216aa110c3c70441272636f89c89e4301747904a0f86ea283a76bc0e91dad0c1e1c783069577522c55d4ee785a23b9a73cc0631cf10b9e34b82e6a41702fcabf4051831e0142004c1950011454e0d7920a9ca3522c728487d85b621f2799d153276139569858e54968f454c5a3403f8d3e00fa708c3d51e7e01ec1128fe9030515ce2b9858494932d2452481c517052c767998e111639104620883dd1901293630e8842918f1aec4219221149a06e44638b90949b2934585526d8502169c13b4b6d96722db45d18fb3170d26764ce926784520072515c60700f228aa932c6b30dc5498e90c83cb10914986a7482c68713332c2988cd486670e24199499da40e267292fc20f0b19495e2998cce933b1acc4ce8514991b14d468e499d8d5650241e28335266a410435d884310020074927899d02be3232928d53b0a6214cc5c651e7a3ce474c286524f8ada1612646c0fb191a) (q (ReplayFast.packedGroup 6 0x486442486ff1086205c400829d16162c342b8895528ad0a7690c884310021a4484a817b164a15c414e9456960b18249ef41c788fa071c110423d803a08f21a9c3530a6a499a11ed1d3047a3a1c0dc8ecb041e50144a3c9470a6214cc582494797e214d45814389980a14d4586423da3a6558c90c88490dfe0ffc922829b079a0e2474385db041e2e1411e8946a4cf14c45984b85a43221048d688490dfe202c2b790cf1c4a183c73189ad0ac6434c0cd803d127e1b9a4a3c9471709491692290951d0d474e90c8841235a1a4423e92670a5214e436b91d30261499e933857d1c59499eab185ff2432210c400924f0e452f0690c8841235a30a40dc8bc51cc62f02021c6e10085497e92681b91c5a2eea926cc231c5b11049ee86091c5930a66168c2318525454731463985224f7c31c83b8a45714fc5b24c3b940a30ec3ff5223a5de3e740fc52178afa394a309cecb065627bc7eb857b07ba223c8f686130332404ca28521198de2b545c1949b19a145f62fe85d122f9426e2b7909aa4130c842e894829b07008c6c1431b8afe0c6a76bc0391dad465ea4c9196a40f007499d520381824a9271fc3c91c7d0c6e1a0922a85b30ffc18d41c785b2071c9ee51ff80ca266273cc0c91cf108f6148823ca3fb180414892932a0a439400c51eba31622548e9c3d70c1209428d7c2831a914686a4f9202899b0b44266492f867624bc1dd4497816e125a8c7c3b51ca9197e120865e8c671abc319431187160c4236cc33b07860fbc36c918f0d0e53228c7c33b07860fbc51083610c65392e1e18e4a931326644c48026a2db0a5c50a50cd819e0b1a834c47d046d11461e3829108a1417ea9193888e4711f422087230bda12c470f40e783de52540734439833210e273ed1831cf9410ea0c94e50bed17362be85cc9f4311ec0564f0b83fe4e8262dc68b18b534d69268d349ddf488c732c5350a622df2199c25522f100761e2833300392c3e5878535180d37b67d0827a974b024402b489b8a5606b4708465d8892088a1bbcded174900b601683768c67226c1dd441d883a17d2318d3e327de05e2144c1c5051112de11684878ade16721cfc4bd0e450e7630792c6851306ec582422994be14d451d422785ea3c2a0d5c535167d04ae7328d0a803b499c00e9401265a0e7419a9409051249ec8b6401da31e500400e812b066a0f1424380a9045212dc25e80251ddd04ae0d59401265a0e7c095801d0c620f1419a83b90bfa17bc14b86cf0cb6387c4f28e511c9906aea00812b0bfa0f148c791f30d7221048d688430eee007419a8631077217bc14b91a105061824367865d0caa196c0d584931c3e083c03589e51ca21bf492882a91d1249120d5c27b251a124a00ed32d073e500400e839d078a0cd40d586331df2417a00ec12b0bfa410ca00932d073a0f1419a81ab2812007411382630ce6120c2f985f7010a0a54818815b2305410e996826b00393fe69a6847d0e453f36ab7864c83571e9446281ab077537b629a8dec9ddf14a477743b987720ff41dc81a7077d30ae3d2817e845302ac4e78fcc82574cb40958269003904ae996839f28021b8c312932d073e500437183c5073a463c2eb8335003a08a492d833723d61e940f282110e9a436c77290690256410c5284c21985630847214ecd9d9a43340968ff8a31f4cb41ce839f066a463c7d880fb193e14528c7c335078a4cb41cf9401073a145464f83370c66007411491eb02be3932319d4090c654636a3294870cdd45ae5b48449171d45562948dc09f4346f47d080568bcf16042f350e98f4a15842954ea9a0ba43a272fd1551ce9179e04285e700ce2e824e7c0ab1d51161e2fe9410844715bc2cd89cf0b0d087662988ca800f087400382229cb7174c72d45ed812e026432145e7842202142f685e7013a397a172c2e5064d446632a91fc8c2b1a7436a861510b543fe140928904f92dc65b88dbf0a62377282fc3371c99410e56e81c315493f866f18b9b8a6a2e6a7daca510a6a2b727ccc0ab235d3d8654c853d15353c1e0538095064d3bbe0b088c49d1b0c6c54f4e6f8e9a45da72fcba123ae190a72bc60b242d38467f0852a93bb3b14863812b209d113e737844f13ba14ec6d44de98a6237126c6c5ff003115ae264856a9ae717fc68ed25d0109334e27d868c89ff169427f4c2baa1230aa65ec6790ce2136426b82f1265255e40564cb98bfa19e264fc57d208130869a18e5e913740641bd410d821a226a2cccc211d2915e62cc8578991b06fc55b4c21a20611848834019803217d25d0c5f50bee01a4042410da93a04321afd15d209a0d7c8844825a2d620947778d5c928300ac01480048b3316644a04b6d8c1a1c7a591c1ef292a542a1bccec522e611848b4437186f20dc24a3c535166d250672b8d76925b175c8bc43719b1e37bc2a3837086f34e9c1bc8370923b553c8b848c7974237a22bcc5791ae5209e7da86b68deb1a4414ec60d053910462368e52869f18141a743db97ca52f40fe806700290d3e18b82490ba248441634337869e0cdc746834f066e10441ed851119790f6e19b834f07b6339c6698c9f0d2a1ad4421884910021bfc65784c90ca2468c66d82f5178602842c643db882214441a78337128e104465e86950d6a210c4008cdb0b1a083c75a8bc3042e3d840bd4353966614cc6614337869e) (ReplayFast.packedGroup 6 0x384c2b54c73833a1c62614c6af18511be634c86f898cf354c2248dd498c30cfc63e4c4b84223e0261fd0cf0ac6398a46dc8db0bc119468c184928ad7486442587fb10aa19442b544bb896612ea61bcc37038a29da5b3c1bb16cd22f619d88bd077530e6354850f05da08aa20ecd670a7a351a1fcc60f1bf90c5629a934080eb0cec18b86051df64bbc9f6829100ea0fec615841c80fb0cec97793ed07f230ac8fe831500f930ae0aa808498530cfc8bd430786760fbc1e18306980707648f745e7a03238422a5c5ff0a96179c00f41ff867a09040ff94851c15152e2ff854b0bcf4fcc0ab85e68cbb085c32e4bcda02e226e80c889a86331aa4124857d06760c625e3c33b25dd2cfe3568249167d2f065f0821718a12e1e5c39002976b14fc3944b9fa4fa55925c3c7a7007d0b962f682e4803f4f7422081f527e63bb40d4801e873f17fc9ee847d073d2d861248f768cbf0cec32f4b3f8ba24fda595c5fd08392c8613e8281048a2bee19391c729e922ae33284928587019c03182c28cab0a3ca56414582223834517814487e70fbc43842ed804a0cf4120900483a706ac31c914907920074455865509b20cdc35981d3074e198433288df04960bb457d41d3835622ac32a81d30cb621b20e9c1ab0c720cdc45586552292135c24183c90bfe17cc2fb935503a60fcc0424b118792092a32ac1ab0c720cdc4558b110c720cdc45581ab10da452432a8a1522da1604a1a4b11a2962bee1e49149133245b41dc4af9851a52f255dc22b03fa4d124f9c155077d0e7e1cf85f292a34b9ca2a492b8dc647e248fd29f122d242e0aa8ba0827f04fc50f48ab8c721acc37183370bfe50340d5464f9d8a417c7b94639803a0a7230fc64f12d90fce0aa817e853b06ac6f2829d0c0e0fcc92e81ab053a181c03d83cf0306107ca5e8be503fa3fa21f9c1ab143e0a760d5829d079e03ec0e085952aa6092a14ec1ab079e518414e851107e617fc9e689990496327c61583f10c3e00641da817e8c3f42bc042454b8bfe3fe21f9c0fb03550a760d583cf28c20a7412580fa853b06aca3083d70c72187c07d898507e615f42a586bb23ee0ed442194350c121e7414e9061065652442e08fce8c7306aca3083cf1e0605fc5b080770c3e03ecab181551ae6152a30fc1ab079e05fc1da80fb2ac605541f88d731b19184ea1a8297004d152e87283898bfe50d42f993551f41092e125801482371e9408d834327a10a7614e8c2e835700740d54247a2fe165c888423d878e16fc31c83431d6d06ae12381ab066e152c11e83891d96083c2df8aba871306ac19b82470a9608f434b81ab0d6e06e442687b1066e3b2c33f820f0b7e0e2429a816d29762f322dfc3c7052207e421b806313322d1c4e78e78871306e434b86b7109a1ec44208795235a0e2457e423d8d2e1adc42687b1108246b430985bf192224ac61f823d176a071c639423d8d6e212437f884310024b1c11e8609249e11022dfc6970d6e21343d88841235a17fc30f8291121614cc455857b07ba0bd42df902903f1242e14d8c3d1246247c447857b1d12319ca5d461f8d2e1adc42687b1108246b430f85331156223c2bd853905fa4f745d648ab986611f42948e2d0a7215f47318c388c3f30f4447853927ba187a309cb1516522c942bd8e8913820bf43048b2127be2be22a5c1ab066e152c0dc861311562f1c4a881c724ad22ae0d5854b0372184c45583372432210c42692210f62242c4f985db02da083c82c840893e70d2c1a683291267083c911490b848e06ac19b85331776497c23e85290afa14e45e048ab866e2edc49981c72501184e0d581b9066e2cac57d8b3f115648642ed884d041e1ec4483454b848e06ac19b89f3185e2c4c35b8841235a14cc926857d18510e2658888a7161a27043094247871206ac19b8b87048e108c8f986b7108221348d687b1173e0f5c485854b241a3fdc17a81f9041e3b2c5988b3f1c122cda2a5c389170e06ac123890b066e2e7c1eb842323e61adc42192211806152c6514c0390aa443c29e8fc7168a526c2888f60921706ac19b8b9f07ae108c8f9890b1fee0bd40fc820f1d960d4a5cfc291078e4bbc8ff83bc92170cdc64c854ba0463b2a123c647066e27cc35b8841109a46b42118c4b0f62091c2a58337186647ac60e4247848e30d2483c9992445152e29a8b1321162c6a123c29b18c2241c4858c2518e23a24447857b2976188c310854b048d2e1e0d5838916160cda5c2d515111d255614883b8871306ac19b838912aa08f44c2d48b01450e260d58337130a251c1c48336930b42547438389a9164fcc716815f0109092e14b8b46847b06e463941ab803a08f412586970355092e7f3824a835706ac66c424b847a092c1c4823d189626142ed4b0ba916071a1c4c389047a2aee0dc8955981214d45884389847a312a14ec1b9178d08f63488fe7003a0a741e68607047a05ec1c48e1b1d96083c846831314562aec8c782be8ca30f5c88a4389847a05ec14e8b392ac62e7c5c381bf079a181c90c88490dfe03e42648b990ca214c417a8b7b1d96083c515831b057e39441da8aba853b0074ab1921910921bfc421881710020ffc585829d0ae2515c4aa8388853b2c2c14e823d0a6a300a585c23d2ac60a7490c88431002425429a817b0ae2515c37a8c74853b0ffc11e9563003a)))) (q (q (ReplayFast.packedGroup 6 0x25fc4bd8981194a0f74195842b1d123ffc109821910b2488441b92050a3a038c21d801a93030f1c1cd8d43135234ec19d89811a824c2435b4981878e0e6c6a189a91a7615bc79886a9072634fc4c0885d0c0e0f2a4c0c33b0c2e25b488b83d7103221c440795189203350c1cd8d3b0ade38746a08f310d520e4c3188d3e8dd70e6c6a189a91a7615bc4808d41212a2f4c3759029226924066a1890119da1bac2fe8f310dba175465283dd13022f4c10b842b044e4d7a4c0d13520220e5a375cd43120233b41cd8d3b1a7e183c0528bd313020bd4375864d178e20a41eb8e30814b17040524981873634ec6a1860f03f2083c21593e3194a249e1eb8bc69203350c1cd8d3b078624046a086df0746010c69f86db041e085c5e984e50dd607e2480cd43068a0a7484a84e517a50e6e480839b1ff633b21cdc90113020e6c652801d08d90e6e4938d3f1a8634e41cd86090b1e25fc4bd8b55180700746204b559d1221843d8885b0f32216491083dd08560cac9028fd708061014109821923da4a640c5927701ba0be439a95bd0dd124be1c98f109203350c4938901073618246a081bf04921ab43ce83d706760f1c796892e924f24046a18d39073618243168d3d124e35043488b210f3a1adc1eb8843102e4e74554c2830676280a493c9011a6e14d440a8b549203350c69c839b0c122f4c00e8c41042e2404652842b19da18e47fd8d4092032f4c00e8c411a72350c4c090951a8211b61c9851303610e6e1cd8d411a72074c4808d3f167e11b2480c39b1a820074620890117a606e469c490188da1804323839b1a8211b40df86ad0492173243bc57d10ee475476e439b88da34e46a186a50afa007462085d31ff6396c2e28ced23aa09249da8877194a180469f839b17a511b62368d411a7a34e48138d4288db34f400e8c410b1e26047fd8ced1a8634e42b88aa91a7e1834236820f043230e4652832b0d3a0f7496a8c031c4e216471c9221102e20dc3b19205120210ec071892698731a942e98393049206c413e85c502764cf2236cd431ff633b435285d3003a31044c0842b194a0e4c12481b10b8a266c2364aa99a863fec352801d1882486c7988397074a2aa46528ced136203ec5aa4c038d3a49041b14bcd9c323d5c2308f5a8f1703743c549419282013a5a5c99907810b361668fae85b304945a582d91a352d3e65c8f44949b2d3c0de8a4d1a3d288e2ed8f349243288c5908bcd0ada24825e6c5d12092451a590c639066d288e59f81d2923b3afc76185231ccd237e36e886c912f07f400e822a90fb2e7c73147c98bfe41a43914237a7da1a2c11b46eb852218041e383090626006434583b88c5749543db84ed094a547c21e45cb98a617b471e8642894f2b7c54483dd15350e065218abc86330614639818285cb314c73a4245944606f40dd8cf083b3067c2f341b1836214540ec8319179a141c36586c90ba63c2461c8eb7067e3ddc80c82ad04fe237ca7491bd0132492a0ecc1b103b20914a7485152396015c0c2817d012a0eac601424583b206c464c82e529d21454354824504ca0cec77d8f0a85cb145461c82458a2a09142ab81e529d21aa41768f311e12015c3608273012a02bc60183d706763ff480283810ada160c06d90190bb2496c7d184a707521bac5248a53169e2d2c315858483b332640d8851503b20b941ea8ed92a350b967988c3904ee3c1c6018719273e03243e441d983b206c428a86a905da009c4d28dfd070240649f641d98362145422d81d9048b226ca8d41d98aae32640f285150d520bb40d88f31240e009c13b81d905c60b9419380d70b96209443e41b183623cc428a41b1848a06c21bcc1972465091628a86a90482326430388970d8e1b2c50a824504b2094c93042458492145444b845b19321aa41208b21123a0de41228eb71bfa123c2418040848b092422d83791de6090428a86a90d8e1b2c122828114563a0474c845b06f2475c24780411bf924760f2891c9643145435480a31bfa009a48ec557218e20947618ff1025a0d5244bc24904b6095428a86a90482009c0fc8dfc8b97155c0f285cb1f3e294c4448ef11b822a5c71a4889923a3b0a0d8c5150d5232640d886c7111253a444b88bd8d9642440c1819d2849225e12485151932079444494e90d521b1c36586c9048208b48de8057004e26942498eed01b637f4346847d0ada22f41eb84a7218e294c44b8b4f0df22d2a44bc1bb0df9129e6e084a69113145464c88890d521b1c36592071641222664c81e5048208ac354824908b609141208281064e032406b8eed06f2009c06d8dfd014620947618ff1218a04b425346eba16a425c8568f2f05964bd2253cff11ee2252c86241b18482326450a82490bae3ff412d8261048a090464c85830bae028c2ab85ff03ca3ff42b6845b004e1b0406d86cf03620a0c44483a90be20ebc75d84a700d606dc37585cb104a4312375ca490b0a202437e8eef128e1df415344a783ca124c7d184c1094e29245298b4b05d23bba253d0b5217e41b486290c12192225c16784a70dd506c62ff81b1182612242f685f6836317fc0d884930bee382e2588642836311ec24180d9015a357c08b815b036137f619f91fa90fb3b0c862910922ee459c05c887c889f08442ab844f1cdd3636012822a99330c1c28a4c7d9ece494429e922a8ad7) (q (ReplayFast.packedGroup 6 0x2bc02d800d206600e40cc91c4801b032c88391090936035400690a5019a07dc74a42879d2a00a40659107093603544f6400d80b6032c88391090936035404b828709ce13fc3d98051006e00040068e95019e43f48ea9105092e11cc14d82a3053e176486e93cf21f513fe06a80cb220e02bc9724287a212063c02d80cb220e126c06a80af238a0354280897a81ab442c06a80990ab6115c27f8091133103560659107015e166488180cf018a033401e849921fa3d1c852910b00b618fc38987150062443416892a700a206240c5910901a341d4819813b0b6500c606790fd007a032c8838499019a42940628f4700b618fc389920b22021ecc0689109006244144bb85170cc500c606790fd019a42940628f4700b6482c880828721f600c406a4481827640ca068c0cf21fa03147a380cb220e0334852863f0e3a1f7c24c80af0ace063c269864701a10a1e2f783b10b46537a018c0310eda016c065910701320b2c1438ee300a2176483a91090a4e120231fc93d01ab09b486e40d18196441c24c803d01aa44140628f4700b6033485280cf21fa02bc13690dd00620a8c068871300e10346057920b0ffa440416590fb01a219da06ac0c51e8e016c06690a5019e43f40659107093200f40578099012e10d413690dd006224f4151871324a61ecc90582cb08e6440487d85d90c7e03461d885a28197032c0688f471d2a1ea49c480d5214a032c7a395031f911f261da90748f53034406a875c8f4301c414f8773876a43ea3b8c89f1f911d768528e950e9b04b47e4472380f654e4260835a8aa70f5c49742279fda089c215454b8d420f7430790f48a1318349dd911a86bb05641ae44c58eba15a426245059cd2009a227c15727e5111e9fa80fa885b18345f294bd041e0a0c2828e271fa62062213c2fd1fd907867588e7c81e307842848e23260a03c2209ca4d14f50b6616c8e8c87e3043c97243e78282079200cc0191fc10d761ae93e6863f198c42b85f6803300646f1853127ea371200cc0fb0032378c1e48a270a6237140ac89a3077e0a3c50a4019aac60062186d183088d00667f08019063e0c346f1828b079a0ef40ac8de8861b0c7c1e6830d02a207548c3430d863e289c6f185311b8a05642098e1127ce154c05640199bee0fc418f8a27061a180414880190d16478c6158fe0861b3814703830d19c61a741eb83ff1c061dcc1c4c96d10ba1bfc7138ed31f9a2db2199c15f004d0c7e7f08de30a6237146f2854b01f50c361c58113061a1abc7898f4d1bc6113c0ac8b9a861b0c340898f4d06763c4c1f7838b06fa1d3410893c906261b242148de3063e0ccc719431f82ea2e6a186c1131c950a764aa92ef05e23e6a132ce5918a1096e22d812504b63fd4a0f90d1200204b476a425b8d8a416a102c23f040a0ee212cc6051db5093e61a8c7505fa2eba117c22f04e6096413290ef221649bc8bc422f9d8e165c762825b1d29077e674829d19b9076628b8556833703ec089c113067655841f78b1082270e2c1f781d9070e10a4089838b067655844298f4d14420a5427281df0be6066c4a78493018e08ba0efce0b0bda08ba0ecc1d9063e044c1e1833b2ac2288414a84e503be419c47d822f8bfe387a0efc38b1e260fbc8ba825b06f6077c73d41d987860764213925a83bf044c1c588531e9a066c3e441d98a720c7c089838b0786214c7a68a21052a13941f7842d0d92066c2f98e0b1c3d066e3438529133d044e1c588531e9a28842728f1307de0ffc2f485f111ea1dc411781df049e0764213830d03360764127838b0676558478983ef0225066e1ac825b04b245e48af90c71d8a1c8c0cd92cd017239ec21889dd24d2413a186c35922ba45dc87690c5031a0b741f387a10eca3ebc884825b22e907661278f1306760e2c510829507de0762127c33b144217c41f7824f277e532464c424f9e26054419d956114423d3447a85f1063e0e220efca21052e3c4c0ef815513a9077e789833b0716288414a83ef049e076621481d927fa32640ef847b1c45076651085f106760a547898e7b299211fc0ec81df1c45093e1c5833b2ac23c4c1f7824f02270fcc1bd81131cf611fc1864771944217a4a65462785ba12a496686d10c4d18ce0ee80ac87e70fbc1e1833b0c660fca387d2790db51476107870e850b22bc5af851d1aea1dc467c9401050a06fa3b8c51d07fe1b8c3b8451d9ab2144c55a87f919f214746bb92130f5246b494b83648a3b35dc28e8cb107ba33e43fcc6df0ee3189482b46eb87ae272228ec3d70726144c19d86a906fe143c44d8f9087371a741b18cb724290d96287801a850b35dc34886b710860d941428d6a86cb35dc6b18c4d212a2f7c4d083650afa01ec5e38f1b1df6239450f43659aee1a446b18fe71add0a166b18d77189a42545ef88170b1e15bc14285791ade38742f0820f0ff10a166b1856f1aee313484a8bdf10020a141078588850b01ec21b42238c2e30ea00dcc03003634e2086c3a30219006e3758d3d00362f4c10b822326723292111c33b1201006e3758d3d003633b44c08d3d194a2c846a089c907ae088a086c5d50219088e195829b073634ec6a18617135215bc4bf897b0daa389c7ff885910b620dc3cc843b06ca0d8c074823104660a143b892730dda43cc10c822280371bac69e839b1a76350c30b89a90ade) (ReplayFast.packedGroup 6 0x442a004c0092066004c0b3400980263a5400484c10b3201448528f47024a01c2039d1cb214901c60cf800300e1002602890a500e63f247a38125203241d40b4819f023a036c9b191d52212002488240739e8e130402890a5024a000c02b8e950a0216640cf8071805256c43848715016e01bc0b181e280ab023481940518e9a3a54009c125001b015c001c00d00a23d1c062875d00a23d1c0628e95019243f40099109001a4294065910701aa02bc02a800321f5015601b818f09363a4438592ba800701447a380c51d2a00dc06490fd0026442400690a5031e032c88385670936000c3458689015e0ce41d8907522020174200924280a33f2406591070026442400690a50ace126c06a80af005e05ac6e1806e801b004c8848099012a025c4ad80d31e8e43f47e4800d0e8e014414f9075032a05a406f814880a3003438b8095012e02644ad8f47019a3a5401480af00e100367e48095012e02644ad8f47019a3a540099109000603543858919025240cc0189103001a0142018c0ed0a020232009c003002601cc85280ef01aa032c88380af00623a5406780c521fa3d1c02d9365220600f424c812300aa3f240be802f053e01b4389814d0ffa440416885a12219015603990a500623a540628f470246033c009800301aa07dc5079033018e015452041f7a1fa4294880842925b9048e0b58fc881df06340c59101141e40ca018c073214a048c819818b008e0acc01b80030196441c05793652206126414380c921fa00c43858e9121f608240fb806100ba441483a80ef13a907de001804700e642949b29103050e032487e8037024640cc0c580cb220e126405782b300621c2c74890fb03ee0ec488041f7808e01cc852936522060a1c06490fd0196441c24c82b3006e482c38381f68247011c159803700e64294009800301aa032c88380af012a283c076812322020cf47e4802b26ca013c881870709320a1c06489d521fa0b2e882806124150ace039801300061a2c3448095024a00d432c40738026000c3458689012a033474a82b3024a00d403990328567024404c8097130643f404a895b1e8e033474a80d512321c2438a80030d1250ac49e829b240e437214fc0030d161a2414f82b28027032c883801309324d9488142b3867243ea0fbce950063035495d401389ce000c0659107006213e427e91032066031c0098e9512ea477440f83b320e9004e06391030006035405780cf019a43f4852818b00260b2c1d890fa818f059c06680c72149059e74a807382523f22018d1010122026404b8031214a260c87e82cf00e63d1c0668e950052016c06a80af09fa0de48194031a202139c06a80af031a00c474a80cf21fa0b3c27c84fd220640cc00980c7824e3f22018c0cb0062441a039c0cb220e03140638e95214a00c627c81f72205000e15980cf21fa059c7a380cb220e01cc88180d50006437449e871d0fbe525c88680312215000e1598003013202540488eed09f613f47a788672062057c2ae42b382ce3d1c03991031d2a032c883849901aa02bc48b80290e121c4438a87df00de14d426742879e8e3a5406591070932035405782b30fb2133c0658569220d059e06a80c5018e3a54852875d2576032c88380732206126406a80af0e0e1c443ef816709a107de27384fd0b5640ca0b3c7b7000601cc06280c7214a032487e8e950196441c8818499007a03543238649221a0534880936b0b1e4b442449104829b0f5c200920b0852255a039c09926ae000e04c8003001a440c22c910a805b115c7569418801b44240069105012a025c04c80cb220e159c852895b1e8e016c0668e95006e034c87e849b01aa00b414d82a3053e437487d82eb279e44342ec82d10c923b9c428854526961f72016c095012e026406591070ace42944ad8f47019a3a5406a891f1035003606591070ace429406990fd012a025c04c895b1e8e033474a849b01aa10d4006881b0e2e1c4c93987b321e614ec238400d81aa025c14d82a3053e437487d93cf0bb211cc24b87cc800744240019103001a3d1c01690a500a30334143402d80b600f40659107093603540578051005a032c883849b029a3a5406790fd059e0b2c88090fb03ee1f5c3e5871500e6441421a85030f9101ce05780970bde24f486e93cf05360ed40b38072805b443401690fd01a642940678e95029b032c883849b01aa02bc0a682b381aa1c2c3a6891880a30144972402d80b600f406591070936035405782d10c923d0490187d70faa429438a810f1dee033488090751d2a00a43d0400d8006440c01e910901aa032c88380c9018e43f48528489220a0184006910d05a21924901400da212441403080c7214a063c06490fd018a3a5401e80cb220e035401690fb0596213c0069202805b44140628e950196441c26a802d0566225a016ce95005a437226ac0cb220e126c06a80af0e0e1c443db87df25a21354006c58f0c8e17b2001d109001a000a24bc70b122d059e0b39074801b032c883849b03ee1f5c38a800d21fa032406984971e8d0036168800c892f1dc4852400da216108488640038196441c884849b001a3d1c06280c703ee3a5401b90a50196441c24d80d5015e1f540018ef7024a196483a8501203107de06a80cb220e02bc2674003806e1f643ea870b00a2000c027400d8196441c884849b01aa))) (q (ReplayFast.packedGroup 6 0x3d1c01491070ace030400b91050942063c00481092066051c0858149221a0b4416b90fd21f6052c07e864702c6134c3ac81ca821703440698f472206042c2cc814d827653a2085c017220a10d4385927301a2441c0608fc9001217240858f631d29052628090b6828f034401491070ace03040c78539002e3f2400487550396058c0b290750a5239ea084c0d10052441c2b380c1031e3f24004814721fa0424323814b221a052439b8755057505267e480dd005200240a4414b859203440698f4700060b7416b910121f60abc248840d064d04267e480dd01a200a488385670182005c88284a1031e002426987d90fb61cdc3ab9277021210f40e784e706b2440c1ff83d908ae273c88041479f92037401480d1220e159c0608017220a12840c7806100121334886814709a61f6439b8149a4ee10f427390b72205051e7e480dd0052034488385670182063c00482f92216073c210875522061cdc21e410b8052052400640ef8cd6195c07740d182ce005c88280290942063c0308fc9001256ac74a802b0172034483a81a5256a019400182c9015a12c488682dd05ae1dcc88040ff8a0246ea068ce951f92005c8828887005102de2478f468053442400b910500c23f240049365220600f424f8435016e00a488380d30b3203047a380d1221653a4139826d027643f486e90330066037407f91010aee4434168864924b2111437886a3089213ac19881f3116e4a0a07fc0c1002e441403080ff0992038641f920b0efd00a688484af0006136c00b910526ca440c21a849f1f92123c7a3816b113e1c4c3d984730052042c02b4029802e442c33586570cc200a4a5a82b1112d02de8848fc9001202dc74a802b0172013c384871501c2123c0a640e180123f2488480b71d2a00ac05c804f0e221f7c383874326ca440c88380d31e8e0384819818b053e051a070d10901a63d1c031910703d2006c9b29103002e441424f843500123f2405b8e95005602e402787070f6e113434f87110fbe00f40308003035a051c0c4818d20ea44040758935221a164401381ed0dca0384071868509e5051e0318017220a127c21a87b7089a00f403080030ffa0b2405684bd221a184426840b783d24d948818fc9008e03441599107016e059483a81a9002e44142ab855f0a2e12f44bb822f12a102de15980d31e8e441c06080d103d2005c88293652206127c01e81b300c2051c83a81a9029612f488680b705a2391a0a5c0630182005c8828435093e00f403080030ab202b428b82c90e41051e00180570276441c7e4903301ba011c00b9105093e00f40a3814b045e15dc88081f705aa54a487d414ba8aa1ee43a281d90295051e0a39352845f005c8828435007a0184886822f1dce43f2069cfc902d6034a159c00300ae04ec0b3c48f02ce3d1a068c189031603420f4d3652206005c8828fc909ce13f487981e920650a7e0d4932520e90a1e6a6855683d3477c93b40559f92036c06e805482473a5405bd0fd04e6442a00bcfc9001212247a3801723aa440c241910701a602dc0b58169214a41d48e58e950b322504383808d206618ac2e19108811b03ac046410b8276059a069c10b1f92034c06e90330006147a085ce951f92441c05b802f00124d82069d107016e3f240178009287d032e28a89fb0d1901c67e4800909ce1404a89903280533a5486e800905fe43f200bc4e71f92002400b80cb299a140488490330332405439a91dd0e2a1c3448c8e952396042a00bc123002e034c74a401783d200a400b90a480533f240b58028802f139c88181e9016e00247e4802f009e1c443ef84990e0e1edc2258017050e40cc09c8070850f00244ba91dd093201a47e480030b5653f421e90a5220244241e9893505c6443497090fc81a712247a381e922061264273800300ae3f2400491cb02764294819889f0316034c38941e98982139c7e480030b3212248e580571e8e429409d889f20661c5c39b9276819753348ea8003221207a441d80ca83d3475427384b3090612248838f47016e126c0ca85012065065602d8fc90012000c06e81990f76405416487351c461c54085c89f2149032e74a91d509ce3f24015800920ea120c244910702163d1c05b903302d2032c03741679f9205ac017800920660374397816682fb1b742e894a882cf3f2438b889e829b227c7a340ff9f92002407f84011e8e073c24482cb0ea1052627684808247120c883410b8a021662077d10d05a243f2069c7b724aa112c00b810a8053030400480292585032e9db881e80a30cac8e89204802700242ab8dc12211002602890a50006049400491070026078c0f295631de5004e02890a50012441c0098e951f9204a48198949079e004c74a8fc9025240cc065812503060fcc3d240cf8dbe1892065c009091e441a004c0cf0196440c01e800900a24294092800303c607940c3819d034606841ff90752212440402e80d3251a4e2c14d86e721f9034e02890a50006049406781e3033e059c81940cf8196440c24c8009098201448528125000605d47e49075019e3a542cc8129005640cc0cf81e901de034a06ac19f01a903be02890a5024a067c0ca910901ab13f42f3855681a73a5402e84910b2a107c88090fd059e579a067c009024a53a2065c009024a53a474a8051214a3f2409490330a0200c422d80c7a3b6) (q (ReplayFast.packedGroup 6 0x9c06a865b0cda460c82e823f1e9e14446a540d58196111c3018e1f29be0352069c0251e01034606486e10d96032c0da948b08fa11e43e980d301a1035630184d91e92124a069c55508fa1f4c4cc93350d5e2312068d19513320eea064c603281a034406580c9112e03fa064c0d10c06540406580d3019211e43e980d50ba21b3c0828f0b112e03ba082c6892675035606980c901a2032c30195010fa611e406a86cf01de4cea06ac1fd01a9032606980cb01a2180ca8080c901b2135c1158f4f050d0326065948b01a2180c2e8826704aa1b3c851852f112e0eac064865705e6460a069c6032a021e12068c0d301a203fea4593f3087e0cca06cc6031ce1034606880cb0c0603eca4580d906460c3c70f90a32305036630180d101b2522c33886792146460c177827904f6050c6f640c98c06124c0648e1e81b3174406880cb0c06036424994d90193032485440d981a2034c32b866b0ba2522c26b86032a021e1436790a30a5e0a1c8c183ad07560bcc11f858319a5034606986032a0201a423c81b50a4e1b3c07780d9068240845a580d1035e3ac408240ef836a01a43018689078206bc75880ef01a219d427d905c81b3180c0699501036a149c367847900d2036407781af169503be2e8860303c23ac46f340d98b0601a44cc868c81a7032c069847d08f2180c07780d926ee0ea407f85d108f211f43018725020b120c33a40ff8baa17441b08067223e3ac41389485035a155435840ef8196034c23e860301b2035423c846b01de19e43378f890c120bd4105820901960d8414180ff2082157a07fc0cb088e14e483381af035a15541e283c329da42e419b868f0d4a03fc3698859118e205c2f140ff9836324c1528e0081df120c06940d9aa0206d206ac299223e28d2069c6030d9e0ebc29740cb862e0f1ca4580cb0a5e034c98c815f1d6d034e065948b0a5e057c06940cb878e180c3678317019601a475b923501a70a3c01340cb917211f406584790a4e01a41e38603004a0d0c7289067077e25f418e807909b20b1c9bb86e11d92034c8ca86af02320364785826904a63df2069c34320ce1b8476494a703c9032ea558529038e00740da40c78c0e1c8a05ec60d071102de00e8c2c816b132450c40b3816602d485d40b19fce05ea046c11302f501be037899d124a324463a8071236501ce371862480e3113c0428e2c80df3244348817b1fce31fa027c3ff000f0cdc1ac817b0d22486442188491082200440b880b235a29dca2b8571000e29e430b86bf28de3f542cd8f1709de129421a851b1cd5001e0bd800714aa4864421880114ee515c2b886f514fa248453b4007a432210c400817b009e001ca2b8a76809f15c453b4007841e0a6c1e3833706764864424880b1086205c1ac817b14da013c1eb83df14060a0ca468a7d00aa29e430b86bf273a3ebc082800680ab0f1c1a7404fa43221048d6869102f625b43ce8a7d0c2e0d3c53c404da3c21784018c3d7155100a634988270b39008e011806700d208ac30085f8802f2cec3078b368027083caa3400d87ba43d2004cf2924421eac34e832b0f121ed43ca908908563fb47d693b923da52ec16d82fb033213a425485650de5000e001800d09ce115c85b845b0052429402a80090062031a004c0030972442427391bb220e12542c79033001206640398e95017a443401b8017220a018487d94b505ae535495387ef0f964b242a384748013000c25c9109206606640398e95017a443401b8017220a018400487070e161d0c9889101076a23f483a400980e63a5405e8fc900560024026400d802600340398e95220e02f47e4802b000600249b29109247e01c2009c0032216116c2d785a50ba6032a006c003001a03fc819400d8006123c7a384ad002e44148858421221a128c0398e95001a034c884400d80e63a540588fc9005600240cc8195202a41d439a8169257d000e01490a5009e003400181352379000e006808d02c600a4852804f033e3f240018e950056442c09c926b05be54cc1ff910d0026123c7a3848d00de03540c185950e2644243d291010f3e0d641f54013816202da006c00d005242948e58598801b441c00680bd0186048a006c029214a013c0048fc9002e4414009910321e61f043888f631d2a04d4006408d80524294027819f000604e40f1401389ce00a4852804f033e04e40468e110025013e0278073805201ca068c4bd0c89013e8199103002e44147e480091d2a00ac02780ef01a243ca077c04f1f923a54015903301ba005c8829103086a127c01e8029214a0184004859922160b7c88680d32212066421e86ef0e6a1cf40f687cb0f8211cc22985d9296a186c3dd80bb016243f47a382af223d034e7e480dd0052429400b910500c20024001932b091e123433080ef1e8e02c43dd83d1032e41d488081770b2a28ba027ce952066440c01490a509ce13b488481a3009e41742cc404f805242940d18fc90056005c8829103086a127c0048109220e02f402787070e221edc3d987df28aa25dc23980d309a104268818029214a005c8828009239e145c24789771e8e1f34385891881a7182c28b931d221903463de87c123ba1c442f59014805303440698f47005200e401b9033029a3a52014c02901a2441c2b380c1002e4414250818f00c23f24004810902da491a084c0d101a6) (ReplayFast.packedGroup 6 0x6e4424820f14b20f543028317069e4c4c30b8ab0855f2adc55c92191092210437f91ad0a122ab2100cab7110621fc52082af050a2ae490c860d2196212429a879d02620b3c37f82010c950abe52080c9155507ce31681f28557044c36c42a58b02197a14fd5711655034607680d084cf00946c1425b844a0c6a12ac06f191d003e31b800e84a7008465e424f80ce45b211fd5591ca508be3008450820f1a8c083422382260fa2105d1610d061fd2100c0c309360fc20dfc1bf0192088a0dfc1bf195608046798d67050a088c105850f1aca1a4435b88431082205c8d68113144246bc6b0420b8446359c142801b0d36082c6b286b7108246b46a98d670a92274496d9126844715046a3420b837e32ac1008cf328022644289838f029506fe0df820b12a62d648df81be841710746a941bf840233cc1118359037e35946b382850786082c3c491ad2542218c6b0420b840233cca008c4716b20d640df8d652936082a111c20119e60d640df80cf1ac908066a98201037e3594655801d188e0cac6b383dd0a1e006c8b0820b8a262aba100c3ff0676354c4c885310a6a351c5ac861902b24f9c1e4862522a60efca428a1483fb15a438f41f7807e31dc01881e118ea31bc7a68638807f00fc01841e183c200c463b81470c7231ba0a3c14702f600c427280f883c3051c0bd80f908ee00c20a3c03101f2051c2db8c76828f31bc07c8031079a181c9318c78807f1b7c0a3403198de30d463c803f184a0f7434e81a518ea00c430f817a806303e44868031038e3a1a018c03118e2069463a803f184a31e461a80f9052253aca5e860905ea20bc744403f98f207840bd81a518ea183407c8607186a31bc063803f078e498c2878c7683c331e40fb81e118ee00c4638857d1ff907860188c7101f22c143ce41a5834a31dc01881e118e1069636e8147a7b203e2018c14718ee069407c858f028e31dc5f1884d0f62210c40b8c79186a00c40bd80f9067631bc4998fa4806315d430b85e100621e720a3cc79028e31d461a81fd184a27045cf8c6e83fb31bc0a38c7518f2183c61a80f9173e38940fb817b018e143c01f41479e62051a0fbc92701f1051e2ea850f188a31542248c250b1e051a0f1c3c712a9073e350860f03c5065e40784b681f303e463b850f188a073c6388c55089231bc0f68c75032e243463c872901463bc20a3c14703ed07b607c8c770baa07b20fbc51314e907b60e78c71188a03e463b81970f4617f436e850f18aa4634224919127ba3bc20e7c19701f231dc0f681cf03e71a9436e89710bfa173c78a41cf839e30d463c81ed032e15f407c8c770ba6505461283dd0d3a1a942e2822d049e545c20187ad0f320d8c2208329193e3bc20f6c1cf186a31e40cb80f918ee2ebc304862d18ea093c9638829106646b43d88e89184a154c20141e98c1200320e7c0f91ff631da0cbc19718ea05ec07c8c77039e30940f48ffb186a093c3f38c7883d331bc0cb8c7501f231dc6388c79188a143c49c8c5483c70f7419741cf81f231dc2898393121a052a0cbc0fb039d03e60cb8c7101f231ba0d2c1d318dd065e63781d3032e06940f0c92118dd073e0648e86832f2ebc63786b30afa2cfc63a8197186a31e4348928707ae41244328f108353009464541a598ea05ec429824f219631e20cbc0ef18ed00fe1ff864718f200fc63b86e321a64f64127403f98aa31e434d8e87188a065c01f85df08d614a429c86d310b21874637403f8d362064408880f10ba00fc36a855318e1065e2b88c6e82e31b2c57d416f832e085c17e82ab02de05c41a6416fa4421eac0b784c2832f085c3bc877b064a1ebc759834c832b0c4c18388531e9a0fbc1c584290bae472c140418998420db476641778a5e01e423c8d5e82d31b147f7416790ca45a20a6c6950d6a212440587c5108620042b78449106a46742c489b7193a11920a5c50f03610526ab2880110561ffc8d6860f1c4a0ba473189c127fd051e081825b08b645a20a1c60f21a504e607a8b8a826b14c456e41238192142a085c01d000d013629a8a44800f013453e8a8114de001c53a84c9021629e435285d3024629c4a13869b016a47c40bd86090bfe15f484e84571cb5048e28780068217001c2878a810d3229bc0268a7d14ea1324a13953e8213183c84d81058f4e192a026c04d1c2d013e3168876809b237c003ca7f14ee1acc0828007020a1acc590804d14f205ec2b8804f14fa2a0470e820f2411013e0278a55079a2a04082817b0c0e498a027c6b30536013c5404105950229d443c85350a6228f40388a72800f2a040038a7e809b05ec2b88a7f164248a44218841102e46b4540804f0c2e013207fc2831441013e53f804f14da18e407f838b0db103fe53f804f01de29b2027ca7f009e2614539853114e903be089863881ab0f1c8c240d186d2047a065c57511b6166a064c0cb01921b2ca4580a301a626642238603003a1e14068906701aa242475440d58192522c051801d0f0a14e406880cb0dc2111c36580d3004e266436e860301aa199c2498e1f00d63f2c04b8eed01de4124288856d041608045a383d701fe1aec42a884314a620049ed85851a5903fe00c88cf164e2c3c4638b951f6a085c1118fab175103be19b83b905062c9c587936d17290356064948b0146007406889990d961e1483380cb01a6))))) (q (q (q (ReplayFast.packedGroup 6 0x741aa83610a26143c1bc89c31276240c4ef83691356222c195916086f30de41c483dd0a6200fc4d788910656456a1c4c53113fd0de6298893e86d324ec1ee89de830745648608401227d010602080fb03060a5c02c8a1486cb144c021418386aa0e4c19d83c9077e018402d805f22563d4c42b8175225e017c030912b00b63d4c242818313fe270c2a3850f135d0d5602080fb06ca1aa41c9835486cb0164199c15907920ccc39d8ec886c3010407d836127ea25821b0c53112cd0d5619d83c900ba01840ac9081077e17c43464183ab1244b209bc60f0c1628ca020c07b07aa060c312807b00b6017c02083b50d863d4a020c65502aa01ec1aa813707aa226424181c100b2018402d805f09263d64790804105160ed43208f791f0e470c7c186d11466286c74e891486ab01ec0ac834f87aa143c0d1c1810a56068c708433f803a23e2159c33f05660d3c29889d6869f0074298834f0a1e26aa1a7c9030a26222c36f8307127619a431288b2867f0acc4fc89c3067e0f3c29988ba867f270c4ca8533038222ea159c33f069e0acc2898890869f049400e830707861b7c030805f056600fc4ff893f0a1e226c36789af02060d3c45d85ff293627c43c7860310224fac4fa434f80ba016c0ac940b09163c12159c01d07861b7c367886f0a6a16dc0e082b2867f0cfc518833511a20f3c51c80fb2a1a253434e834f137628da1a7c15914720174030805b00be191c3068e2907ae01eca0583bd11ea3c9219fc33527ea234219ac53513f10ace2ff881c846f527418f422185221804110823720fa17da14ec335053902c60dc82b301620a6c00e81f70a62111c63642b381620acc0dc801d165102c600e833f01de425434880b0867f0acc19f90952432212442686ff0f62007458a81f71d0e3f140648b24867f452414d80fb067e074c0d4c1a914290cfe00e829b212a452407d83331de2215419ec3d716210cce4cc823a856706e429a82b286631b842fe91b6865f14d4454431f80ce01a404e809f26e50bfe1e382ff073103168e58057018a061217fc2ff00ca0f1c0aa860700f6287c013841f05890bfe0328511078e181c03d8a1506320b12163d1cb07050b1695482c68233009c4cc94b880f302e405f8eb8804701e4162833b00461abc78540798676532435782c5078e46c417f824902320e143038c2908160084287802318b60cbc0af81a71852046401086070d5e0f1c8f3901b0dc6460c24980791abe09ac22a42ff878e181c19d890925d60b0c332925c858b14441628331063e09241c58f08858b181c1e382c5063e0cec35782ff057e132c124832e85ff0f1c367850f05fd0cc6303831f078e0b1419882bf067653242d386af099609c46144331878e0b1418f833b2992169c484832f8d5e046463083b507090c7e287833b00461abc1e38607299246c42c19485040e0afc17f841b082e04ca011c31b067a0cfc1e3860100460b14013431da9d2433402b402386361a2c00e8023134a0c6e30083c72992327c2c0909305222f1c82180271c9218041e3829116160c7a17fc3170dc50be61c593fc85e7195407d42ef937a0eea175c0d10d190b8e04b92ac85bf468479442d78206002216ac01d18b10b2e35685cc8593007403742bb803a0952159c01d03ed0a261448a3b14ae070c52f428985122e8c57e42b1a8ae05ea12cc155010a17fc5a3907d0be908062e087ab10563f12086c01d074d010e1c9801d029500365cf8e24801306fc0048a95021a2acc00680430509002600e825904022adc55c810d15660034142888310fe001c1598a5903e62ac42b7800905610ace006828504022adc36e810d156617f49eb42b19e622a0a12cc00d050a0434559820f003a001c10b825884030034100810b1572083c142810d1566425412cd13514b1080600e85db000d0036085800d156e191c0df8ab9243221343d8909514b232342ed820f001a2adc0868ab301de0cec9118a94801b003410083071505080655c8359001a1b7c0868ab307463fec558820114b218041e683130e1e06fa100c00d1ff62ac4a00800706561e040df400d952a080455c83dd003a001c441887f037e3abc00681491561003654a801d000e080455c83dd037e3abc52c800d05ea043455993df202207e2006c10d15661a742a5800d160a2ac2100ca83003a0aca086c2010bb206fc55c82b104b20ffc7fd810d13922ac42bc828507ae1a641c44259957208041648259148214d4556425990fe220c00e8007157206fc2b88a95057608641098259050a0b2c54182d507ae18641aa42d5803a001c55c81bf152a0964142860d056243d417a842c859718341ee92d506561a7442c88612442205c41b87b1240a177c21d80e3080a05b49a342598576083c55c8a95003a001c15881bf04023cc418b8397150618241ee869d1d12389c42c8861050648843d88259240a10140b68a4085772a541588ab9003a001c10082bb050a3cc41cb85bb15050b2634d83648577080454a801d000e2ae4306842b15060ace1c9888502950ac60df8571157200740038201110621fc52c821705622a540048a831e620a1430680a48563007400381bf042e2ae410086df07463fec55882b1050a0f0c36d42b184020f0c44c42018402042a157c20f0329080615782850402176455b81bf157248642b88b211c3a) (ReplayFast.packedGroup 6 0x27ac0a691ab2a86371c42188491b9a200437f860128b216142b9821304322cfc1c882490d0237441658003244a182411c864b0ec61d9c26486e901e61bda03ac01d18d901b609e82ea80c3540c753405f8022062c06e92770f761cd439b87150eaa01b417b81c880933a8476a85971dc901060208aa5009237947da40499f6a2b9c0248af315ee2bbc02ec0c701f501267da804911422b742988ad100b711f42278d73073e007c4848505041207d202cc011029101260208aa50dc217f48db8fb48083010409a8ad08083032400e800715ce2bcc0208a5102de29a41e383ff251d01061e480c907fe1b8c9fa91b101f500b603c80b31e6d00460209037003a00b4008808d0082012490c86b706761a5418d89be80930164107802d011a01241ff85be80b30044910804124321adc8d28928805b007401680110eee0234020805900b648a435b87f70d2e1a542be88d72092237202dc04900b6017c1538923042e284202cc77702ee00449108041234e2352016c011008201d4020922912421fda008c01d005a004446a804101622442016c011011a01241ff801d00620cbc1ae886a802304641a2808d00b6017c2ff80111576225c2448f5f04d63d4a008c0590092266408c87eb0eee200404685d900ba018402d805f005a1a04341832b010a028c0088005068e162479e8f1911da272c2f783b5054e14947a186271e750046042805d00c200442448fa7068e41ca042c0850912018402f90e3068e3f62042c05b00be3ce41a38004805b012402080591332046404683ff0d66021414b8027005a12240498011206204f40868c610a29004602c808d052e009c2448093091e0a542ff804900c20ebca6983b502aa03ac609928d01fa033404c92170ab60044343838504be454498b918080230264046804900c21a342f98eff0c8644640088e3a8127012402e80612102534c1da815501fa060a016c059011a0a5c01382950082266402e806100b6024c7b68f1d0bde17c423d802d076a056c0758f750d1a02b47b58f691e1e3bfc7b886d109da05040e98a1a828341244df409380b2023414b8027009201044cc83ff0d66024c8188f21027a17c41b9810c812701640468297004e2664030805b076a055407580cd01261a341c285f104be3e12066c04103a622fc29a89e681271a1c02086b320922192042c04900b2266408c8841011a0ffc02d805f02e63d4c43480850792055412c824b06de024a042c08d00b6018402f8f5908f6012402c8999005a028c24188691ea60334042802702c208340d3819d04ae3d5479584011ea1033602f805b10d239ec7868e771eb601247a9922106960ffc0ad82751e56079c0668141179a3864094800884eb017c02d8f5304ea139c27685591eb909d602d805f0b56386413a8f5e82e702342ff804100b20174030805f0912123c83c938d2272534c2b6857d010a42c43fb904302aa03ac3499133251a40f43da8eab09d616aa08cc049109a1ec4910808d00b2241c0468059038e012402082910c020ffc030805f041e0d341a4832927da4bbc1eb8405080606cc17a8a1f1df639ec24485f7225640f411086090722049c3ce88a4811b023402081191cda245208cc173023228b20b9ca330c8e010402483ff0d66016c02f921910861ddc15388f30c0e27c43718535281a2322046c08d1411046606482ae811b010473681191422010402483ff066e02342b6867b0d6e210c3f5805d00c2286c06489cb118641244d9408d80c2017c2f24075a432286a024c17300ea210c40b80492ac6010450880ef2461012603a8049008218e4421881700c2017c04693eb143505de02d805f0551023602086391412010431c808d13960164051408d8a62279a024c0411086205c03a8177122a01240dc801d01190abe43a89f0809301d44218177102e245415980490082044c0bd82af0bb50cd60118c988567010407788f282ef044c50481198232286a03ac33f00ea236402081b912d10466020806100be385490c4075823201d44b9804100c2017c0bb88431082205c8d6897927d625bc5e383d70f3a38941aa41778082046435b86950046257208cc96903a6010203ac04102ee25a40e980b111b20464456805900e905de4b781731086205c48a896882e71aec020411981920462020c041056605dc29a8966823314cc4b04041808204640bb853511cd010619a851302ee0d8402085351121010600e804102e60cbc0fb417382ee06ec19a805d00b603d40b9874f064a526c29a89f51e6224fa1b0c17700b6017c153877b0f5e14d4829889082ef01040bb88b3056622b445d8119114e016c02f88b101922334153877d106644c20bbc0410a6222ea08cc17702320d8429989c286c3010445d81778232010429a853111650466020811911a6046429a89fe82330d8408c4137803a069208cc36902320cd41e393d90566016402e805b004a0d0c0af8e5120ce23140bb86c31e3904661b4833527b20f1c44c82b300b2018402f83790232395429383b528da454c89d898d026e1fda1b4c3c7066a226476f837900b20da43478699131a1fda1bcc04115e10da60208369119214d44f8436980c2017c77a8e28866b010419a88d086c301640e34355960a1fda020c04113f20d5447b85311172275a1aac29b008227e407d853127ea275a020c2b30082)) (q (ReplayFast.packedGroup 6 0x20aa082c56f0c1e1a640f687290b36126c08241ed89321294aa041438ade183ca378e4f081e1f4442d885d017e050c2b4880f0ed626b43ef94fe821f15bc30786990df216741ef880b101e21744168e630c9619342b1849b0602133c3ea8987021d065e14982850c1e065c19780bd00e23c7c0cb8293050a07b464a833b00e21aa40df8393042e18c2197c0a5037d065e05e80711e3e0074618869903da0a4c142860f05fa43d41eb8c1f067606fc03886a9050a183c34c92c7072620b40cb837c852707b40388f310dba21b481d41ed83da06fc00e80bd00e24cc419741ed803a01c40df81cf050a1b742b780f303da185c0bd94170792243a0f6c1bf0ade03cc00e8071039e0a14289800905360a4c0e281ec86ab144c038432f9e3e30c205ec01d017a1b243038625162e14d407c40bd837e181c1978be1017a33ec3648355050a05bc3128b6286ab1b3444c8070865f181c05e86cd065e2f2410b85ff0c0633dc142860d266e515c194867d10060cfa197c0710d9a0cbc44c8284865f181c19781c10c690cbe052816f0c0e18342ff80fb16b909d630780a4817b181c05e807128021b3413a886302f509d6366827500e23fec05e81bf10c632bc5ee93311ad102f605e9563050902f605e8275280206fc6288cb306564cdc3038be0817b06fc13a832f28020ffc0388ffb195a312434e832b266e02f43758bda865f1b3436480710d320e8c30e91d884eb0c1c038c1bf065e01c435d884d0f62210c00e8355050a09d4303861d1446355c107853516ba01ec79f8e3319ed09d635d8841235a212437f80b117ba09d42848bd686ab0cbc058807106aa03ec31a4355865e01c4590801d0046006c34a8a23041e3f9c6ab85351d6a2d72038c32f037e0d54142801d06ba176c10783690dc606fc05886bb109a1ec42ff925d24b60dbc1b9807107aa0c0a1b9c3c70c690dbe67d8be11aba3cfc641436981de06fa1b0d53706690d7647f8c5103c2243c298807118850d56197835506ba0cbc00e81bf121e176c10791350c690d761978355065e0d740df430b86162be21aec9210d7621048d680ef27ea452458883d7049e3f445f08bd717b638245ea4355816206fa1a3c9c103390cfe40c885b0ee90cbe6ad887b065e0a140df8d79067e01746b8433f9ab64fd46a7432f9ab603246a7431b80ce01a49c642f786820eda09cc13903ed077e31c86b3244e077c5c982e715c90bce29a81f685d7026c04f855e85ab086c79942cd89ae12fa157c0c910ae06d2113cd95055e006435d88431002089c166831724fe2f9403d820f28ae3bec6cf42cd9b42362c00e8c590566340c15780190bb6083c11384c50a6a0bd45f28b6a855f144c157801d13720b2e1c981b0855f368c1578d8a833b3a2444784a907ba0cac3d887930e06100c2028f2723da02fc0c7819c855f32ec0e980190566340c00e8c59044e0b2c1578d9f25aa368429a881516d50b2e1598d03044e216443092210f623f048038b6a855f0acc68183dd170a462c6bf422785aa0acc68182271b422fa46ca82011b15089e6d18d950596007462c8be9042e17547988cbb044e367c2b882b31a063ca491087ab0f1246b49dc90892976159415742278dba0acc68185fd044e368a165cd9517d2006400e81b918b10ace6c5902d019e365400c80b117d20f340e9838b0626368c0898f4d07de367c6d0838724c50abe4da8da3111e0f74a5d8e890952100c05f818f05a208320bbc0c3093605320a1c6990c1e15bc402880b140a0b342ce40298c1e15bc1ac86bb005238840a18fa50f3a2124166880b0dfe1d944d690cf0932030c0bb42a99a5a38ac693418d84923cb480c94ec8183063424e80c107da10c40a64275837e02c45f0426b91d202c44f440e1864a517a008c01101c1097e00886ee8497004492342398022404a080c0110201043e008810e841b0044379420980223b5a0fac0110de1079e00893b28393004441e41c380224ac20cec0111cb9060e008947e82ef00444b2417380221eea047c011011d058600887fc829f004493a414d80221c9a0a4c0110dd90506008922c827b004442341358046145208cd4dd003104365e5931f17e103f634f865c81e7085c066d4a11e4d02ce05981bd0376342a059ca9903862b1a049c53516c902366348bf9037236ea00ac2f3002901e603c8d5080eb01d46df808d03722ff2046cdbf1b6a176c0468d17041e49445f282f5062e13146e8408d8bb6083c0ca8638810b45143a4917280f301e46e98513011901e6046808506b2007463680791b7d021635980851b7d023600e8c6d15a602346e980931a2e02cc5c080f50d76210c910949b069a333c107838b032a0aaa059c0931a2e02346e9801d18da02cc1078dbf037210cc5fe40b3811a374c00e80b318d9024e0468dd3003a2b4c6368db524a2024c10780b38d7639cc4218681100216246df40939b7e06e435d8bfd109a1ec42d6408d8166345c04680930dba3742059cdb50a1e361c00e8ad318da3fecab18dc71ba22e1c6e68c99199e19a44408b80812736d42878d8715a6007463683ff011a37447988ccf0cd221b45c0408d8a1e007463689e1008636d42648d1715a607143238d87199e040c3348b810792053c31286c320960b9480e408583a6374a03cc011024a276c66785131ba606e45fe80231b0e) (q (ReplayFast.packedGroup 6 0x4dca78401382620294043803f1a1600740fb801300f226c42898ac6826314d40094087810e0d4a052c013010e024c0bb803f00e9004e043803f1662004c03a8b7e8027021c598803f168a2df45ba801316f601e41ee81ab25a9004e0438b7d00f2007458d8b31065600fc5a288b507ba2ddc7578b03047a16fc0098b78810f00fc00e813100f23bbc0b78b1b16fe2d140c6808716f62f1c581892f16f2183c0528b76810f2dfc35485d902a60cec043418d82de04c477783d7031a2dec03c803f16fe2dd45a2850f16ca27440d5c8610f62484c2898a44832f143c5b2418d82de2dd477783d7007e2d1445a8079242e2de434c860f03fa393a0b7c1311dde05bc19d85351b662fc4354818d1dde14d46d58131138a36cc03c83d7032e36bc90b800d1b59065e2878d7b0d36187a0c6d4ef1cf60e4c1bf416f803a0bcc01f86fd0a6a05bc6d541778a6a36ca0a9c39316fd04de0c68b78826300fc359801d0dc604c409b808d037e1bf44a3816f1a6904de01f86b30e6504c600e8b1b16ee06e49ec8b02807f00fc09b8e4d0d7601e44218841102e46b4098815306760f0c089822308de36ba0a9c131026e00fc72686bb00f2054c6d88607079a21240898daf079634d20a9c131138a00fc09b8e4d0d7621048d6807906220f5c1fb83f523c218241864131826e393435d884b0ff601e40cb81770bb207b442a813107ae1824217815282ef065c1e681ab02ee07cc1b893cd25d107ce0cb81371c9a1aec42587fb00f2215409883d70c1210bc0bb8e6483db06ac29a8c7c832f04dc726801d037e251c09b8e4d032e01e20dfcbad0162318a0d5c01d1d0e04dc7268079007e008c4a38197a12a34d20bbc03f06760fbc7898e7b05f214d401f8113026e393435d8841235a01e45b289d116f504de183803f809a00fa049c535198501360d591c91b5500fe72685130a1e013401f8078809b024c6bd403f8aae1b7c00e803f0a7e01346118177000d013601f853f0aae1b7c026813701ea2cc40bbc10307860e8c917904c826f14fc0048ffb07462b2c224845b22cd0136026853f0d36002429a8b31020648143c487e309ee112409b403f8dbe007401f8b7519862b1c195949b02061e2422e8795036620e41eb83c326b5054e846860d1ddd04de7fd8b7880eb0d640d58bd9003a01d442191a880eb04dc1ac81ab190201d419b92211e4e083c2df407586b206ac09b8b9702a614cc03a41538d2e0d640d58337026e2e5c60680c90bfe37fc17e86b721e24dec42184c10c121ddc299807508fa17dc249828300d60a9a09bc359066e06ac34b8137003a1adc420884d235a067458f8533170a318a09bc35903560f7434b83370d6e2154420884d235a1ec409b90070a7a2e145bb41378d2e1adc42687b107ba39fc5c194bb026e05b433f4137826e3762087c53119a1041e05f818f028104166ea80b1180101c603886170c1637fa05ecdf31cae37d2038c3f91bf5006e146902f25f100260048105017a0cec00d80710a6a3d2c5ad850f047502f603880090a26141c365955b0085006e4c5800906ca01c2004c071021e3fec0048cf120c600244ac8cf106663f0a004c01d003631446598d5d00e214d45b180bd1e4e488429887ab00f2144c004921307ae24c205ec01b021e0ffc6ae853516c606fc4d38bc104b6285200dc071017a054c00d8b57003a00fc4d88292803701c428780bd00e2054c00e803f0656065c0b189870036041c0bb81be820f0f743cb87ab10b247b441c81070806223c74482db017e15341254177817a01c40a983dd003a00fc195922102ee480429c93e71049065e0a980bd07ba01c420287ab0f5a48843cc801d007e3f5c0df817780e23ca45eb82ff0a260b5c00d4153817a0d5400481c528f614fc122801a817b02f4654903b0a620f5417f81ed194d02f605e8285126e32a41ff8bb9003a06fc60f816f165a0ccc7ca40bd817a01c408781f301f640ea05ecca900e202f429a8b2d07aa50420a1c1c528f5043e05e8071048a006c0a981432802144c004940d021d050e0828d6d048a006c6568d5519ea3ecc43087b100e20f740a14153820a35b46aa8245003601c465686df19ea0f747d988610f62050e9098292821f04146248cad1aaa19a45ad4105820a043c03886df017a46dc89b410f820a043c0a180790a6235720a1c9a719f6163c05e80711aba14d45b1807b23720f5440a8513069e002402d815302ae07141088579004e1b0c16287192191043e08291371aba14c42238078820b05dc0828197017a01c400e8bab183e1aa47988393050a06fc74f8c3102860f5c438822d021d05de0828197017a01c41ac801d1e3e05dc1328c31050a1f44727856903c109162878070820b04141958197017a01c41228f1f02ee2f2414283dd1382393c42c81b324420d2c0b68aff2a1e0c0a122c105032e05dc1228285017a01c478f832b06b206fcaa380c7041e01642df8996848b02f403882851e3e411403883dd1c9e0914149c513001104160cb80bd00e23c7c0bb8285020a2f2464a83c719e2008c29a8531168233bc0f6c07b02b2068a0bbc0bd00e21b7474994110792032431e41058c1e06fc087803b02860f841ef81052a8e281419687ff100208d48d6882b246e398c32581770c99041608283df07c200ec30784ef0eca053c180864d169a) (ReplayFast.packedGroup 6 0x1c778814280d701ac03ec51300b901ae046806b00fa038403c810d00b90236046806b80fa03840e2806b00f2085c09580b501fa080466540fd868a004c02e83ff01fa04c628383932ad2052a07ec06b00fa04c407081c500f2085c09b812b00ba02d407e89d3008504de070806b040204c603e80e100f20174046810d86560f748b0850f1af903860708daa81fb01ac03c8ccb04ea331a070c06b042e01e405a8db1084e330c02e89c5008502d602e88df002502360468cc480d701ac00982ff01fa01f408681c5002601ac1ea807900ba0024070820f025632d434d853f2a8a332c2649099016a47c46638b05199104ae19583dd0f190386009806b07aa0ffc070410d80d601f41ff80131af603f4661812b065620e43cb879924421eb47e040fd80ba0ffc009806b07aa453c02140e180f60c645f2406b80f20ffc5f8810d01264a6ca3d8bbb11c201aa049c50f00b901f65638ac900fa297402e8013079222641008ace80fb223402e801300f201ec40a8093159a3bec21b82f5041e3fb403e8a86812701740098079102a2b3c0638ac8811b017428989cd00d7010c02ec079011a36ac02e809300d60234686900d1989023602e81d300d701ac19d805d0d7621048d68843102e004c1ea80e1222e1a440468fe71b6d0236009808d0c0a0cecaac80e10bb2017407e8dab05fe35f42ab8ea307ae280ca78828b02a201ec7d881b50ca103f602e8921011901ae07085d900d5038607080fd00d6017400983c90162024c5e58bf12ab60cf42ee40fd8026024c1e4955b1b7206a40098dab00ba35f419e8ea281c3004c043808c816701ec1ea9417061644748cb8134810f0f5400e8b3d1fbe021c312408d8166017404686bb1086200400e817b298e318a059c05d011a01e434880b31b923f9c6dd40b380ba01e43488093002602cc1ea808d066e1aec42687b1108a038407e8db91f7e176a07ec05d0d76004c05980790d2221048d690cb12da0bd41eb83da81c33434688860d06760cfa059c06b011b017400e80b3011a02cc4e9801300fa02cc6dd81d300b902ce02e80b303a6004c049805d016603f40dc80e11796258c03e40e180ba02cc07e81b900f2486442091ad109a0d1c0708bbb005204c45fa40e180ba01e490c884d0f62038479f801281fb017403c9219108246b400e8093186604dc0a98c2313de270430480fc82a701e409b801d120a01f4009413781260074619805d243221343d888490dfe2eb417e839d0af631940988c22816701e44e6805d00264864420884d235a04dc03e80b2826f017490c884d0f62212437f80931a1a2fcc17e839d0af636dc66281318afa1ab408cc33b0d190386107805d0126046407085db1a19038602e80131d96176c4e68cc50d76038442187790f5a48841a48329079201f45f9919f1452448208cc20f00ba007463189051f4a31942be8e5300ba074c6628ecb18c503f69ef8c648167004c1ea8cc50126343403c829d13820674631409380260f3c02e8093139a556c0e9409380ba004c04980b3062603f431c83ef277e0cd207ec05d00f203f490c8841235a024c05980131b6e36e47ea82ff16e103f604980b306263e2c00940b380ba01ac0778db700f2486442486ff1b5602cc6dd8e210ac6433a059c06b0662004a049c09300d601744298639012636e466289c700f20ffc14d80a5137636ea052d219108246b442486ff0d2225b486590df25420f941f181e681270174429863922fa36ec03c921910921bfc6d589990012327c5b88515074215aa035c0fb0025017603c801300ba373c3018de513b236f40498fdf17f60074635821700d6285412780250b02429c2fa8c8b003218246c280fd001101ae6358d1500d636ca049c01300ba373c02689d901f6021e03d8603079226644c48fb1055e22ac162406b999a41ec19593b90aca1e3202ecdbd00d6200402e85850b1a15b41078087045e2fea02ec01300f201746e54087842e0292035c82b0c8e276400983c9009a1b24043809300d601ec2448bfb01f602cc9c6899913e63472059c28326da029600e8c6a812702cc02686c90026191c03c89d92a72372c08c94c101260a5405680a50dc5024e03c804d0d9202cca9c8dcb2982046421b8bfb13b2024c963898f1a290466026864700261b8c1e481dd030902ce03c84c10906437c32582e91b9618242de8018814b0f240ea8e82812718243078118810f0134364801307922164415807913b2021c5fd80fb112e2c444cc83d7077e38940aa80191742182436a92c70d3a34544298ccc810f0134364807913b2004c03d80c71b960a4477d82f5133219349f68609121501363128012807f07e41e382910b7e3b3c8124013803a3a1c02680131e620294043804d00f200fc5ba8b31148a0cac1ee9161032d00fe04980a5007e02cc03c8087009a26c4a3d850f1b81035605f8140814b144c0264087807e1bf2026c03f0dfa021c6d9804d00f200fc19b8daf0d76210c42091ad102e20040098dab0162515c5f880d5041e36b418b85d1049209e41c88054809b021c6d980131b56013405886bb17e2210c42688010f620cec2119223281e36b2043ce4d010e01e402686bb108246b429a8b7701622c0c0118bc711e22d92043c03f066e1aec42091ad1086205c19d80790a6a177469a8fdb07ae02c458180d50046)))) (q (q (ReplayFast.packedGroup 6 0x8fc5cc85351bbd01b64a2802903a6176c107806b2ab2003c35d884d0f62210c910880105ea00fc2c295650ada1a041a5823f173206540b684091a5d00fe30393d7080e0a3c4c4400f80521bec0e986bb10862004035800f2ab200fc9278f1a806311ec31782cc801f01ac1e6937f00d6074c19a806b079a0c4c98c828d0c0e074c515838b0d6608dc2ec86bb108620041ac81d7015a125423d800f0bae0a048b7857308e6472c09d87cd1fe6431c418904e80530074014806d00620032036c06b0052181c35980c900f100c629880308053074c0358361003a01ac0e9956300de0f343038147005205ec9318fba8053074c00e956300de051c7dd802916a615f4716801280d702c431c8f4d016218e4429806b016218e435d884300da030c60c88170ec203fc9ce406d818602c403580ef182901ae06180b10c720414036885300d501b605880c30c721aec42486ff020a01b4084864b10a63042036c0b1018618e435d884310020ffc2c78a0500da01aa085c5290019042606180b10c7203f44298c00820b03bc05840fd89920022061c0b10c721aec42185c1018603f400e811302f618343058853190d03f635d88430b820b22061c6bb1086170435982bb0162007431c86bb10921bfc326864b0186210c2e0881710020ffc089817b28f20ac207cc52b001902c605880fd020a09ac07c80a3128d03e60e980fd020a09ac00e80f90bb6083c1528a14820b14c44c2800c81fb03ec0588945249103868378b9501fa38046cd81051a56376c070853f19be51ec0d9950e820b111c02ed53700b903f617f80fb27ea41ba070d06f01c20fec0ac8e1081c3186483740c7816a031c1e386070d9e008caac86e314423c4c14180e1001a057c28a838d0822395c108892c81c314c46ed8d891bba439c8d540d38a623622063c023003a556423640b59bb2004c6ec802305420d5a052c5a70b621a32050d20704f5024e5b48b2f26622c02046c0c90019016e046805b001902362988cfe80b7016c0648d0680b733fc02d85350a622d0c042c4470019016e6808cff0c8e257c29a85311686003468480c700b63412040d149142901f6351836680f31b8c9eb4075856604146fa89d11bf101b635d88490dfe3bac1698e9b03e2030c3b7406b981e30546058029182d01360e9804d00d6326c03a8d190b16004a035c04d00f201ac50e807500da3772035c079009a00741ee8081065601f474b867f292221044268127235a1e54035408187ba00c47518e9718ae144461b4079809a334459a8cd1128601b6199801280d719fc765803306561a5c8da87b11d2e27bc1ee88551f2606742bd91ed09520b440c78593046202fc0a782091b01013631c804d16a2500431c806b00f20134006807d10821f8c42192210a6227a456a8ddd2422148407d8de51b1237644cc8c9f162204141eb8e7e809b01e487486b30a2a18e4a00807d108246b442486ff10864884a45806b009a111c77c80c91332484403681df121214d461f8b8e80fb4864ac240798c7201e444e85110e3618e4026806b00f201f404086b9108246b442486ff1086205c765820f29160f0c06480a31332034c8f29117004e021429a8509172502166ec8dd51a920a0c81040818c7247a203ec6391a6a01e6092806b009a18e41ff8163079e076c288817f283a0e84223800d16e2155c03c904d218a3b2c33f803301ba03dc91d87530a62020203cc639021d01b66708b9705ce2ba2035c3130c720a6c02683ff00d633446ee89e32ac637640528ecb1f1e375a035c0130c0e01e41e68313058601ac31c89bb00d901e60358639189d01b600485351726132488981c7172101ae02683130c0e01ec5f2820f00d601b42988e3f001901b6189829b0c720ffc66889e313763bec6ec80a51bad01ae31c8ecb19c1017617f8514809b18e4a008c270d2e00240268c7f0d6a212437f8c8103c2132488992950c9605ec63d86091c1e4152026d4010c7226ec0fb804d0a6a03ec58f404d866241da009c531001b004c026800d001202d468984c91a15004e026800d002602d4689401380ba01340068d0d00f2004c64b806b1a1e1a940498cfd06b634442be807d1532040c2e98d0b0aae443c8ba806d20c901ae02e8079009a002400681090a1e33f2026c05d0dbe0132009c05d060e00340498cfd00ba0e4c354921b1a26004c68780091a16426403c401380ba00740428012801b00740358c63003a01ac0468c2300ba0ffc009800d18ca02162898130801b01ac0468c2300ba3cc4634808505fa2eb417a80790026003411680a102f10036035808d184601747988c69072601e4006805d0d520382042c06b011a308c02e8f3118d20e4c3548079010a319434c860f0c9a20b4414880f235a121ca37822d01c30f5c438408580ba3cc463480790492174c04286090c1a504c0bd408580ba3cc463481e10ba60e4c00484c9010a45e2046c0e1002603ec00e806b011a31a403c80e1175a0bf434e81e900d60234634807901c22eb40e78c6507fe17fc009824f29b9006e303823d1e364a4c00d864281c303841a08343002601ac046801d18d201e41ac83ff018e05ec4ea822081c3004c03d806b011a0074634835900f20ffc063817b03c60c2477d408d81c2049402e806b07fe00740d2850f01190386035807d0215023603c806b003a) (q (ReplayFast.packedGroup 6 0x41348a1915d210a0d7c07282cf0e950246043836a80db021c07d8131079201d4089818100ee021c03a899900d901d68a485fb063e03ea006c07500d2024404d809d013e38bc0064075810e03ec098811500ea020a098c3c926aa0efc1de868b2a4904561e4817f010e03ec088811383aa18ca088c3c9293201bc17b8a14821b0ad4a574087810e0432087c3c9077e0ef40d78a24801b01bc006410d85fe01ec4958f030a2904261ea828f058a3e74a5641058152026404f84ba81ff573c08f40f1a1ae43440518e8481df412c09390c281c3144c8de40d3891a3a2c8c140c98a7e0f7410540c7844e37e46ea8c7b15c2349429f832b020653e2061c3a303f50306051917280d712bc396404d80d6011c29d804c817b01e40da40b580f20032004c465001102ce23180088163119c00440ad88860022051c4610011012e0258008811b1124004400d8a5a0032041c52f0019020623c800c80f311f4006407588fe0032038c15d001901be0ac800c80db0f0c17740278406009a033c4152885018e3018252808300e412f40278482081200fc31b0c25004e0fb80130a7214f400cd3dd0019004e12a81f700121324aa080190afa14c4006912927e6007c35583388023004c0048067001e0324037801d00da26140088027008218342b8835b0b0a52fc26487ff101211ac03891ad0f2614a41a585390cfa1b4a013c067019201bc0098985002218340078571001214441ad8585297e13243ff846b00c646b4294869b27f1008e09195488027011c29a802680230044011873300250046064801080e74f9c006400f801e0382038c00f02710106007804080df003c1bb4019801e0062036c00f164d01ae0078fb680cf003c7264063801e364202ec00f180d01560078cd6809b003c6d44047801e37c2014c00f1925009e0078ba88047008c02e80128047003c4634013801e03ec46340119fc6003e0078011002601aa008c00900da003c008801300462d245838b93213e2e0a011c06d001e14cc006802723ea003c01185351bb1009e008800f0a6a2ffa011d48b009a1aec42687b110921bfc00782fd2242130c96383d70376028c0118a1700dd008e026833b001e432c0388f2d15c5004602680232782011c026833b004e0e440928011041e1aec42192210046002400e800f03ee36241a683490d2a1a04341832d00523adc6ea811116c1011e29a802700220134009800f170614c400694a71d6d009e02683910022083c35d88432442004c036801d001e019403188c112260d34255947280234f640269567134a004435682490996009c1c8899a804f00440269567242e092436586bb109a1ec4011860700da003c02a831d004e406405a94f107ae0db4154921f04ed009e036804d2ace269400986cb1456004435684cb01e2181c18e8e530492003c5b08c5b29da0f5c1da82bf05ea09c415c81891539004603a804d2ace269400986cb14561aec42487c50046002400786b30c8e0c5c98c85150722009c02391cb02761194234803d22d6019c8638499228a3fcc0b28011210e0ed48af4067809a09841bd828f076a40c2013c391002601b413b8241028a009a009c0670fe601e40078067009a004c4f48bff00e6031a009c06701f601e4033801280e701ec30383d505fe01cc18b8557058a068c0ab8026802701340078013018d01e6036800f00ce282c03c8c0b142a089401f407980ce1fca039c06700f24f9c0068073001e034a039c04d0106139c03686b30102451c2e880728103020c2bf806d0101020e033806d001e020c5038dd51bf2152403880fb04ce2852041c4e708b60024224808309ce0134359886522cd020e02686bb10921f14004919d09821acc273845b089202f42eb860325d626942328047001e020c0338b71206a1a342948f971e16009c10384791d62219413b4083809a1abc041808d0192155a046c08d010602b41e48660815b02b4041860300ce0134357863b0012007497580b10362222409f80fa815b020c02686af001e03245b8408d8106013431d80ad0c12013435786bb108246b4004800f016602f42248d891b3a225404640bd809a1acc0b340b3809a1ab4357800f044e37e42a48dd4815b003c026863b0d5a1abc3448067015a3754298823b001902b602686af015a002400780b122d211246ce86171b2d02c602686af0d662192056c04d0d6621948bc407180e202f2041c6b300da01ca033c04d00ce1a1c357863b0792003c00f8b710aae17fc026800900da1acc36786e327820e448ba91190cce17cc44484892279019e02686b300ce0a6c1ea807b2932485c05985d7026a04941c8813f0c9d019e02681ff003a08ac033806d1429019e2ff86bb10921bfc036800f00ce0084031896b11de4bac5d084c10106468c0458657142501e617f80fa80eb4994036d56300da0c4c03a82ff009a0fbc9df8c9880eb0134036800f0226031c8f2406d801e0f0c03c804d0d760e2c08983ef1442214c19d884310820aac1418817235a04548f28075222e3bac036407983360132037c3590d76212442686ff0f624b1c8d184c322420b74060406d974e14d46f7406b819234d2009c0c9002500a635d88410fc621244058359089248742cd859f09ea0b6c11a87390f15003e0e9806b001e00a435d88431002176c107894500da2f942c295650ada) (ReplayFast.packedGroup 6 0x164a20402780b2009a0e3c05905c9013e027800c838301642e541bf80b2129a0dec059117906e602c83808367016485e41af80b22fda0d5c0591e0d06a602c89ce834b486c00641a380b21efa0cfc0591491067602c841283370e5c00641978a0e00320cac7a30019064602c8a96831b0164529418980b2290a0c2c05913c9060602c8c5282ff01644fe41799d1600320bbc059043505d602c938e82df1aa400641698d4e00320b3c6a50019059636e800c82c70164693405b80b2016a0afc05912d5057602c8b1482b30164694415780b20c9a0aac05907f9054e02c81e482a3016454e414b80b22a8a0a4c0591535051e02c8aa0828b0164553414380b230f209fc0591a6504ee02c8a9e827301645db413780b2307209ac059193504be02c8ca0825b1b14006411d8d8e0032087c059179d043602c8bd08213016468f40ef80b2328a072c0591a61037e02c8d2281bb1b0400640af8d860032056c00d00561b14805405f80b23e6202ec05904390056588801480ab01649d14043801a0e4c1d2958b0ac203e2015c00d0a2600aa017c00d0d4a171c6f593688057003402c810901de45940098fef01ca015435e802f1d8200ac0218c5303ca44940b180ad011a2b5c02e908301be03dc39587310e861c3402f904b03220c5202fc05903ca2fdc8928c5301ca007402f40ad80b207945fb8163224a314c7f7802b00260074072805d2106037c07b872b0e624954386881f2096017e0cf95e11db200d48a083d5123652cc875405d82c6004c072901902ea388c8258f6f015e0374a1f404380b20424077916500260394861804302c60e0404682d8808700bc76090c301723fbc01580e50086420c06f93008087039400990c3005e3b0405c8fef0056406402e904a805f003402a810901de459401e80131fde2e94a74826d04e6472c7b7826121d64504861802f0086000c0f5941f03de2c8c38b904b015a03740a44055821203bc8b280131fde039400d805529d2015c8e58efd1ede02bc77690c3228200bc0b5917101f212940439019011a017c825410980ea45ca02ac0e500f20152077c01323aa0394a0d915522e1039607283830026003407790c3033e049408e8ff50042010a077c0e51d8204b47f740e5a39603940778fee81cb0034287800d024a2e94021941e815702a404c80ab095e0392037c587001900fe02c801300de01cc041804d021e12d4465810c801f0034289800d00b2003c0098d93003a07dc6918adf1e623364081908f11320f245c6400f803a07dc0978ddd1402003c1078217007e3022007c0591a4637bc500858d20d620243d583c9133228540e0800f181201ec084412f971a046c02c800d05e6004c5298ea501ea14d46c98a01026e1e44380812f020604d209bc00d1402526c09ac2cb19b104c6009845a8237144c006411587260032089cf310019030e6448fa881831a6434d8226812700340be918d22d1016600683a3001a1b7c98a800d00b2123478f405981260164089800d1ff6144c36f80c114ce175419086731972030ca6f805681830304a0080132ac62f145f68c05176619a45864059801a024c7fd8113001a03042898229001a0304a008513002601645ff8bb1177e2c1c3348be680b304544718c01181201645de4115801a03f48b98169022a3fd42b0941f0fd204b40e84093801a0c1c0494113860e0032049c00d0226558ca0080131ff6116c06085130126046c0988b25016e321462e81bd011a040c85f8ff5208d04c60988cdd172619a46cc413185be390407a8b3a823707dc66a82df1bb104560068169058e03ba049c00d0226045435e940100263fec22d80c107fe046c1a880fd22ca481c8758b09011a024c58c411b85e603d47f78feb1c8203f46338d88822b558ca0080c107fe3fcc08a813101ea046c0fb413186a2046e07e9172822b04545c98b3b05be2c9208ac0f505e5044e00680c10a2650040038ffb247a044c5259331147d044e29a82df151104160128d8d21fd030e0068ffb0baa030a072ce990215033e00991ba819304a482d40c1819e003204ec3c707920a22048cc5d187a32440648c2c810f2b5c576853f044d01e603b8d2115bd01de2a3853d157901d62e9800c80db1754006405d81ba4c0202ac1d922e100660098079050e0062026c0a7241d011e04680b28063028caab4029923a028c8b3907f0a46458a00dc0c11d89004614880110d1618042fc831f078e122400d4011852218040f192ef2a0a51041788efb091217da006c00d0021007e195869d0c51004e009850f0019004e2878010801f0bf43d8877d0121003600781c1010e01d407d800d035201b2006c00f0c4a0704371800d010e03ec0ec801f08b600c40e0800f0c4a1b8c043807501f60f24014858105ee0a5c0a882592036004c14f4029810e003c0e080751429007e007862503821b8c043807501f645b4853401380ee465c28a400f810e066c07d801d1bca070402681551a3a007c304800f002600a2007c087038201d400680fb00ba003c10b8de10a62216c02380550d3a0cf436a4091872a467a02ec08700ba18943648531001901b61e48a15049e096417b400d80de0032026c3c900da05fc04383c90d9e02440548f1307fe03ec09882f7001a058c20c81db083e10941dd811b0d121a2c08285f30c6e12f4126850d009a))) (q (ReplayFast.packedGroup 6 0x7c1b1839b031e1e6c3cc880b0f5a167c201803d01a9010e0b2805b023600740cd806d000e2b0455f8a5b0bfa085c33882f51fd9000e021800280cb0774001405d81a2000a02ac8a30005011e12e8002808b09bc001403584ae000a018c263000500be1348002805704b40014029815e000a013c1672755008672180a32001006e0d08154801f045400140058ade00141098219017e003c10b83dd06561a7400d803b236a18543cb860f106e0c143c385650a3214da00dc0bf000a063c1958141011e27043ab856510b2216c0e592210f32407a007c18f06561a7425485431d12216442d9221106e1e649028fd7024e08243aa85a8800b15bc1ee832b0d3a4ee4447839b240222dca3d8213042e086442c803b0466062c05f9221240a4a6410487550f06053c0e58305098e5502001c11b000a000c1248f7d0006001412481970d9601d4007827d2ae605f4010801b0fc20dd4aad857d055a406407585011d6e017c017402182fa000c04d81171d6e06aa00dc00302de0dec1be81330ed200d200ac05b037206245b3400f8236004c001801d174a06c2002c0130236000c08980150056000c0b7801d05da00140d8800f00ca00840348ba529ce00a200ac003003a123492e81b0801f000c00e80f900ca06c2002c003003a0bac0d84003823600140be8003003a01b40d281691eca048408f8105014e0c5c41040058026046c0018121023e029c01280ed002a0014052824c800b000c09080a9023e398404a8005001e000c08f8e61024202a404a8993003a363413b40158006047c0128121014e005436581da802b000c09080a9023e04740b380a71cc202540028821001f264c0d5400580263d94001c00f00f60074009811b0006001c002801501ba006c01380c7044e2bac09d8ad70aa2080452591f914c5009e00d802715ca2b540d980fd0fa1009e06080310ade03cc01393d914bd009e2b780f307ba009c56180fd0f9d009e04685510a7e2ed4527951727724624533401b95222a140138a8a802b0014001811b0026003c03d80150062006c5488a85004f2a340138a888063016c09d814b0292009e0468bb48037000c002811b00f6003c00e800700260f74062915f0a72021c03b81a9058203e40f28ee90756009a00ac00f003a046c001800700260052002c01d0236000c0038013001e01b40028015957e2a2c0a88ad50a7e0312002c06d000a007408d8003000e004c03d801515ae2af4544856f011a03cc0498a5e802b431c0b2811b0036005443681d68037431c2b29174802b059408d8013283645a4046886d0311001608d8153035e015400a40038236003c03d800300aa001401580130236060422f805d03aa00c400d81c12396549c02286d11d8d006e009845f023605940368b4f0646015c00d81e6800b046c0a981c702ca21b2001c11b1c6e46f4001904f218e049c7f94003802601ec08d8e3708b653a4036826104e609b4001804701a6001485a8f2f212e015c07385ed2191034e08d94e91e1e40fc815805701ce17b4828400580561264093818b0026046c22d80571fba3ef400285ed030a455c11c4047a08e42fc0938fea801f037c069807b001e011c09281c501ca139c0468103021201b486380ef22d104260078ceb01fa00aca4381c7217d039607280131b39039608480df01a6011c07280130ade003c0e28cc11b4e0cac07980fd2a8e2fbc29a92f3041e39145b9410981a6003c02381c5024a039406f816500da06940b48cc11b3a15bc079904f218e3f3c3828152808f011c08d80131589011e072800f01be139c046811b15d22a4c2b780f314d6024c57a80fd008d024e0b2806d0c0a024a072c0df01a601ec00e8c2f01ca003c00e81c50206004c62f4103824a139c0468103208e4074077c18108bd039608d800681bf037c03d811b15d9037e069807b19ca037c009822681bf003c0e2801d190e049427381030cd240745ce805d209a078c03940d381a6004c02d40d381a6046c0a24047808e4a8cab240d381de01ec08184e701ca037c298808d03ca411a062c32b07ba4ee4a8b851d073501ee0b38075023a1b240be925d0212004c062807b1046034c4c440c58236004c0b38075023a1b2c0be80c500ae04ac02f815702ea0b8422b85c6818b059c03a811d02361b2c0be8097018a05c4095c075003a09fc14082430455035e06b81568213042403a817d025600ac0e98ef30026046c82e90c722ea06440c6412b81fa046c0a9819d218d042608d80751fe601d400e81f702ce04740848a8901ea2ccc82781291d8a53a40de4109801e042400e81f70d3a04ac0a48893037e2b54757861f14be077c56c412b80ea003c00e81f70d3a0cac009904f0206049c02d812b07ba083c314822d1e110426009801d03ee05f466a810915b6363c0f4832b1362040c900915b171214e40394005a9d20014136827304c23ef47ee8193000507a608483dd19a9009e013865283cf015c75e4055830a01520f2d1d5272e042a0aec2f302b9078e29d8547001d034e0b3807510bd0276015812d21f1016602c809c8123016404840c780b2031a006c0d300190386070800c8223016408841e19a8a0032008c0590021077e02c823c83bb01641f341db80b20b520ebc05905b1075602c912483a7016472f417d82fa00320e8c059051105c602c8170839f) (q (ReplayFast.packedGroup 6 0x117c005802b0052006400a81d70d3e023487b8f7f229a0a8c0e8805901120af474981a30506067430580ca8033000401794e90026005c22f8011005600a486890bb21423cdc02b8047012e42ac5a780e70c86436a00bc0010132001608d80568003004c22d811b000200440158013002e03c40ec800500f2078c610801500aa017480c93d0802f005c779811b0002006c00b800100263bcc03580290c4a046c008802b0906006400a81d7033e06340ce81e310f9006e009806b00521894008802b20324af461080db091e01e47c690d91296403a00bc11b0262006c009800103b200440159019002e436400480788037004c22d811b002600040ec80110056005c07884830033436486a852320e1005e009800103b200a4436802b002a075c0f1808d2321000600d810b0906004c00d810b27d2005c008802b01e2046c00a81d7011a122400080ad1da201847bd4001802600ac08d801b02164fa400880f1002e063407c9019184200140c88a4703ae000400a808d003e0074010816b003202f42448c4a803f006c040810a8037005c008802b0026006c25c80ab097a03c408d8015031a075c04680012325006e29c80130036007c041855f00264fa423583c5002e0044015801902463bcc08d80f1031a075c7f281a2803f004c00f401b8026006c00fc0710abd006e01486cf0026020c0269195077a17a49ec873e802f00a4a06803f010900460058064801f2c740ae400b80521892004c02b1841001e79b90ab21762c8c8504005a3323b8405191908007022c0e8400180560004007860f0006185c6738cdd000a00445e24005800215bc007860f000602dc30b8ce702362a442c789f70b8203d43f28017002632fc04684f10221000e00e800f0236000c00086170b1e18240b2800502f6001c2fe81950cde19c48e0803523361b4412380671e4601bc0dd83c916250016304819b001e046c0008617000a2a3c66d944f178627dc07a80fb16710016000800f0c12059400186210c46163c2fe81950cde19c48e082f5061e011401a804923361b441238403039e05dc03387ab030e488401b8f23017205340b092370e0e3a9c1a6813d1f5e40e2001c0010c1e163c3048003001e00740bf8137025e17f40b2819b0ce204d409c8031006a085c870859721ed000e000860f0b1e1824007817f025e05942fe91c10cdd000600e80050002183c0a1861702f617f40b283590b1e18240f0806d0cde19c48e0803523361b440018246800b004c000801d0236001c1ac860f000a02440fb40058002007430b817b07ba0d642c7860902ca17f40f0806d0ce2463401a82472336000e0e781a703ee14f405a40018056000400285970016007c2b7858f0026016c26e84df09c255940668807101208640c187c70f261c1c90281e50012006c00180c8803f15bc19586992471006e05994390011002e002803b001600042b7832b0c42183c311869907ba01a47eb807b00ea1eac41b84e9002600f2002c0010656188c00d83dd23da014400f87970f3248843d68f27080605b4002401b8002002c2b7832b0c2e183c34c858f0c12004c02d808d0b3e203440988370e0613741b1807d0da2006c0f29191032a046c0a3401b87ae04fc128810c80174cc4000c3590c2e183c2c78609000205640b181650bfa01b4338866f02360c3c022803502a2002c2cb8195238201248c886d1048e05dc00d81cd20b5002e00086090c1e056430b816300da046c0a881650bfa19c401a8045061e00c4337815f0c42188c8708ea100161b4489188fb129e06b4855813d2071002e1ac911102ee006c610400180020cac310860f0c461a6430480390076164c11880431fae012c19287411e4e481410a800b2a2e01cc274819901d24054020873509c648ec07b8535087101cea8b84e90a7226c403b851900e501de0098b688017000430486990c46183c310803900960c9479382150076164c11880431fae0cac3a080e9240a0bd417d807728f614e40cc84e90a3205cc03989b100162e4a03bc18b25320824080404b8d32188c31080010076164c11880431fae0f743d6885b080a100c44782fb031e0cac2b2804b240a1e243da84e90a320832025c12702da092a021c3dd06561e5c3818799244220dc43087ad1e4e4814071888f080a100c10a818f05f6070c0fa87ed09be138c2b2854e80730f7419591ed003e0e6c3cc87ad08060bd42b28dd900170594036945c8003183c304800102b2066c08740018656183c311869907ba010c01c8001001601fc8da8fad0f32087c3d6875f14ca100a021c60f00860f7419586210c461a6403491ed1fae08c42cb807b033201d43d587ad24421f0c1a58f270066087c3ad925502c24054025800880eb101403a840280870cac310860f0c461a64304804300ed01eea3d80752a2d010e1ee811b03362984475804280ef046c1ee8a0d15ca010e0348838807b016c34c83dd26620cac30b86210c1e188c304803d0076165c0348fd700ee100c3d587ad24421f0c1a5807b00860594094819b00da2fac2fe866f098202c203dc05b1b4a2fb4300811b158626c45b78029237101de310805b0d320f7499886230c1e00f401d80691fae01d4a3d8199028202ec20281c90f5a1f0c2cb80b080eb062c06a40698e061e6443087ad0dae10140838402807b15bc19583dd0d32) (ReplayFast.packedGroup 4 0x13000602a422b80030152029c000802b000a001c01a8026800f001400980290002013c005802b003a4f643018123006a03643a491cc800b000c04d8029005600040b38013000a013c301898d133219c40ad868d00c61fc2002c02927b200ac00280110002059c0018ef301e2003c04a80a70016046c0098c13002a074404594850532067c2be821705be046407f85b4800b000c04a80048007046c0048ba5000200a40158167023626644c6802500124f6490394e9008a1a342be8057012e0a6400180470b1e00440034009801a00040b3802b00524f6490380090016046c00880f1033e003c0e88217013a43dc0518e8e801b00040b3802b00524f6408d8013001a115c04f809900be266402b85b9014100560008167240d000e005802b0236000a006c009001a004c000804f003a008a006c009001600ac01493d90c06402460940098016123c000802b01c2046c009801d019e005482e804f036a042c00884d70c061364006801b02f2533c061800910e50056015800102ce002c014811b00220b8c9ec920701ae06dc070848d005a49744c68999004a1a342be8299011607447dc90bb21423cdc8598033056e014a007c00b023600740074001823600048de8045000200bca748013002e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40180 : (runProg 6 (evenMask 217) (s40180,get4 s40180 0) p40180).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H4_R1_H1_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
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
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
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
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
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
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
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
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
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
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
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
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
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
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4001 := (m.poolC true [11, 35] [2] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4225 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4317 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4479 := (m.poolC true [35, 42] [4] 0 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4497 := (m.poolC true [35, 52] [2] 0 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4501 := (m.poolC true [35, 55] [2] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4601 := (m.poolC true [42, 50] [2] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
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
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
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
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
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
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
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
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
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
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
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
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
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
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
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
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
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
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h52 h64 h84 h93 h98 h102 h106 h108 h112 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u29 := (R u93 Z1447 93)
  have u34 := (R u98 Z1712 98)
  have u97 := (R u106 (R u102 (R u98 Z1743 98) 102) 106)
  have u100 := (R u106 (R u102 (R u98 Z1749 98) 102) 106)
  have u114 := (R u106 (R u102 (R u98 Z1755 98) 102) 106)
  have u66 := (R u106 (R u102 (R u98 Z1756 98) 102) 106)
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u105 := (R u108 (R u106 (R u98 Z2164 98) 106) 108)
  have u110 := (R u108 (R u106 (R u98 Z2173 98) 106) 108)
  have u74 := (R u108 (R u106 (R u98 Z2177 98) 106) 108)
  have u44 := (R u108 Z2242 108)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s40180 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3776,(R (R Z7156 u52 52) u74 74),(R u1 Z3 1)⟩,⟨(R u65 Z847 65),(R (R Z4672 u112 112) u127 127),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1614,(R Z5293 u112 112),Z1614,Z1614⟩,⟨(R u126 Z2807 126),(R (R Z5862 u114 114) u127 127),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4002 u100 100),(R Z7356 u28 28),(R u7 Z304 7)⟩,⟨(R u84 Z1022 84),(R Z4798 u127 127),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R Z1923 u97 97),(R (R Z5407 u114 114) u127 127),(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨(R u57 Z2946 57),Z6788,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z500,Z4282,(R Z7588 u28 28),Z500⟩,⟨Z1202,Z4928,Z1202,Z1202⟩,⟨(R u108 Z2224 108),(R Z5619 u114 114),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3337,(R (R Z6899 u52 52) u74 74),Z3337,Z3337⟩⟩,⟨⟨(R Z702 u110 110),(R Z4480 u100 100),(R Z7785 u52 52),(R Z702 u110 110)⟩,⟨Z1391,(R Z5035 u127 127),Z1391,Z1391⟩,⟨(R u121 Z2551 121),Z5792,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3546,Z7021,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3822,Z7197,(R u65 Z28 65)⟩,⟨(R Z888 u20 20),Z4699,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1649,Z5318,Z1649,Z1649⟩,⟨Z2842,Z6724,Z2842,Z2842⟩⟩,⟨⟨(R u71 Z327 71),Z4044,(R Z7409 u52 52),(R u71 Z327 71)⟩,⟨Z1082,Z4834,Z1082,Z1082⟩,⟨(R u7 Z1992 7),Z5440,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z3033 57),(R Z6816 u52 52),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z544,Z4302,Z7624,Z544⟩,⟨(R u84 Z1226 84),Z4947,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2306,(R Z5636 u112 112),Z2306,Z2306⟩,⟨Z3384,Z6926,Z3384,Z3384⟩⟩,⟨⟨(R u71 Z739 71),(R Z4504 u100 100),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u84 Z1437 84),Z5052,(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨Z2639,Z5808,Z2639,Z2639⟩,⟨Z3609,(R Z7055 u74 74),Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3858,Z7241,(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z945 84),(R Z4739 u100 100),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1767,(R Z5354 u100 100),Z1767,Z1767⟩,⟨(R Z2875 u127 127),(R Z6745 u74 74),(R Z2875 u127 127),(R Z2875 u127 127)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4100 u114 114),(R Z7447 u28 28),(R u7 Z343 7)⟩,⟨Z1125,Z4872,Z1125,Z1125⟩,⟨Z2030,(R Z5480 u127 127),Z2030,Z2030⟩,⟨(R u108 Z3114 108),(R Z6843 u28 28),(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R u108 Z591 108),(R Z4344 u112 112),(R Z7692 u28 28),(R u108 Z591 108)⟩,⟨(R u121 (R u93 Z1279 93) 121),(R Z4979 u100 100),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨Z2408,(R Z5678 u100 100),Z2408,Z2408⟩,⟨Z3437,(R Z6957 u52 52),Z3437,Z3437⟩⟩,⟨⟨Z773,(R Z4622 u112 112),Z773,Z773⟩,⟨(R (R u93 Z1499 93) u125 125),Z5217,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨Z2659,Z5828,Z2659,Z2659⟩,⟨Z3651,(R Z7090 u74 74),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3886,Z7284,(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z1006 84),(R Z4778 u114 114),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z1825,(R Z5390 u112 112),Z1825,Z1825⟩,⟨Z2916,Z6763,Z2916,Z2916⟩⟩,⟨⟨(R u1 Z395 1),Z4224,(R Z7499 u52 52),(R u1 Z395 1)⟩,⟨(R u71 Z1161 71),(R Z4889 u114 114),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u57 Z2099 57),(R (R Z5498 u114 114) u127 127),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u126 Z3305 126),(R Z6881 u52 52),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨Z647,Z4439,(R Z7740 u28 28),Z647⟩,⟨Z1361,(R Z5000 u100 100),Z1361,Z1361⟩,⟨(R Z2453 u127 127),(R (R Z5694 u100 100) u114 114),(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3498,(R Z6982 u28 28),Z3498,Z3498⟩⟩,⟨⟨Z805,(R Z4648 u127 127),Z805,Z805⟩,⟨Z1563,(R (R Z5257 u100 100) u127 127),Z1563,Z1563⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z5844 u112 112),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3706,(R Z7122 u74 74),Z3706,Z3706⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3783,(R Z7162 u74 74),(R u1 Z7 1)⟩,⟨(R u65 Z854 65),(R Z4679 u114 114),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z5297 u112 112) u127 127),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2825,Z5869,Z2825,Z2825⟩⟩,⟨⟨(R u7 Z314 7),Z4018,Z7377,(R u7 Z314 7)⟩,⟨(R Z1049 u29 29),(R Z4806 u112 112),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R u102 (R u98 Z1957 98) 102),Z5412,(R u102 (R u98 Z1957 98) 102),(R u102 (R u98 Z1957 98) 102)⟩,⟨(R u121 Z2957 121),(R Z6796 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z514,(R Z4286 u112 112),(R Z7594 u28 28),Z514⟩,⟨(R u84 Z1209 84),Z4932,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2234,(R Z5624 u127 127),Z2234,Z2234⟩,⟨Z3352,Z6903,Z3352,Z3352⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4486 u100 100) u112 112),(R Z7821 u52 52),(R u7 Z707 7)⟩,⟨(R u84 Z1422 84),(R Z5039 u112 112),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R (R (R Z2584 u34 34) u52 52) u58 58),(R (R Z5796 u112 112) u114 114),(R (R (R Z2584 u34 34) u52 52) u58 58),(R (R (R Z2584 u34 34) u52 52) u58 58)⟩,⟨Z3563,Z7028,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3826,Z7204,(R u1 Z36 1)⟩,⟨(R u84 Z901 84),(R Z4707 u127 127),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1653,Z5322,Z1653,Z1653⟩,⟨Z2850,(R Z6729 u52 52),Z2850,Z2850⟩⟩,⟨⟨(R u71 Z331 71),Z4059,Z7418,(R u71 Z331 71)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z4840 u100 100),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u7 Z1997 7),(R (R Z5447 u100 100) u112 112),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z3048 121),Z6822,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z548,(R Z4311 u127 127),(R Z7645 u28 28),Z548⟩,⟨Z1235,(R Z4951 u127 127),Z1235,Z1235⟩,⟨(R (R (R Z2342 u105 105) u110 110) u125 125),(R Z5640 u114 114),(R (R (R Z2342 u105 105) u110 110) u125 125),(R (R (R Z2342 u105 105) u110 110) u125 125)⟩,⟨Z3390,Z6933,Z3390,Z3390⟩⟩,⟨⟨(R u71 Z746 71),Z4590,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u93 Z1475 93),(R Z5056 u127 127),(R u93 Z1475 93),(R u93 Z1475 93)⟩,⟨Z2644,(R Z5816 u127 127),Z2644,Z2644⟩,⟨Z3614,(R (R Z7066 u52 52) u74 74),Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z156,Z3862,(R Z7251 u28 28),Z156⟩,⟨(R u84 Z952 84),(R Z4745 u114 114),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1773,(R Z5358 u100 100),Z1773,Z1773⟩,⟨Z2888,Z6749,Z2888,Z2888⟩⟩,⟨⟨(R u71 Z363 71),Z4107,(R Z7452 u28 28),(R u71 Z363 71)⟩,⟨Z1129,(R Z4877 u114 114),Z1129,Z1129⟩,⟨Z2047,Z5484,Z2047,Z2047⟩,⟨(R u126 Z3201 126),Z6849,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R Z620 u29 29),Z4358,Z7713,(R Z620 u29 29)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z4985 u114 114),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2415,(R Z5682 u100 100),Z2415,Z2415⟩,⟨Z3446,Z6964,Z3446,Z3446⟩⟩,⟨⟨Z779,(R Z4626 u114 114),Z779,Z779⟩,⟨(R u126 (R u93 Z1536 93) 126),(R Z5235 u100 100),(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨Z2663,Z5832,Z2663,Z2663⟩,⟨Z3661,(R (R Z7097 u28 28) u74 74),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z3939,(R Z7292 u52 52),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u84 Z1010 84),Z4782,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R (R (R Z1844 u34 34) u44 44) u52 52),Z5394,(R (R (R Z1844 u34 34) u44 44) u52 52),(R (R (R Z1844 u34 34) u44 44) u52 52)⟩,⟨Z2922,Z6772,Z2922,Z2922⟩⟩,⟨⟨(R u1 Z402 1),(R Z4228 u112 112),(R Z7520 u52 52),(R u1 Z402 1)⟩,⟨(R u71 Z1169 71),(R (R Z4893 u114 114) u127 127),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2202,Z5506,Z2202,Z2202⟩,⟨Z3319,(R Z6885 u74 74),Z3319,Z3319⟩⟩,⟨⟨Z657,(R Z4447 u114 114),(R (R Z7752 u28 28) u52 52),Z657⟩,⟨Z1370,(R Z5023 u114 114),Z1370,Z1370⟩,⟨(R u46 Z2469 46),(R Z5698 u100 100),(R u46 Z2469 46),(R u46 Z2469 46)⟩,⟨Z3505,(R Z6992 u28 28),Z3505,Z3505⟩⟩,⟨⟨(R Z809 u112 112),(R (R Z4652 u112 112) u114 114),(R Z809 u112 112),(R Z809 u112 112)⟩,⟨(R Z1577 u29 29),Z5280,(R Z1577 u29 29),(R Z1577 u29 29)⟩,⟨Z2755,(R Z5848 u112 112),Z2755,Z2755⟩,⟨Z3722,(R (R Z7128 u28 28) u74 74),Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3789,(R (R Z7172 u52 52) u74 74),(R u1 Z13 1)⟩,⟨Z869,(R Z4683 u114 114),Z869,Z869⟩,⟨Z1638,Z5304,Z1638,Z1638⟩,⟨Z2832,Z6714,Z2832,Z2832⟩⟩,⟨⟨(R u71 Z318 71),(R Z4023 u112 112),Z7398,(R u71 Z318 71)⟩,⟨(R u93 Z1058 93),Z4810,(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨(R u102 (R u98 Z1969 98) 102),(R Z5416 u127 127),(R u102 (R u98 Z1969 98) 102),(R u102 (R u98 Z1969 98) 102)⟩,⟨(R u57 Z3019 57),Z6806,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z522,(R Z4291 u114 114),(R Z7603 u52 52),Z522⟩,⟨Z1217,(R Z4936 u127 127),Z1217,Z1217⟩,⟨(R u108 (R u106 Z2272 106) 108),Z5628,(R u108 (R u106 Z2272 106) 108),(R u108 (R u106 Z2272 106) 108)⟩,⟨Z3359,Z6910,Z3359,Z3359⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4492 u100 100) u114 114),(R Z7830 u52 52),(R u7 Z716 7)⟩,⟨(R u84 Z1428 84),(R Z5043 u114 114),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2625,(R Z5800 u112 112),Z2625,Z2625⟩,⟨Z3569,(R Z7041 u74 74),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3830,(R Z7213 u52 52),(R u1 Z41 1)⟩,⟨Z932,Z4715,Z932,Z932⟩,⟨Z1657,(R Z5340 u100 100),Z1657,Z1657⟩,⟨Z2855,(R Z6734 u74 74),Z2855,Z2855⟩⟩,⟨⟨(R u7 Z335 7),(R Z4075 u100 100),Z7428,(R u7 Z335 7)⟩,⟨Z1107,(R Z4844 u100 100),Z1107,Z1107⟩,⟨(R u71 Z2013 71),(R Z5451 u100 100),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R Z3069 u127 127),Z6832,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z4319,(R (R Z7650 u28 28) u52 52),(R (R Z571 u28 28) u44 44)⟩,⟨(R u57 Z1250 57),Z4958,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u62 (R u46 Z2351 46) 62),(R Z5646 u127 127),(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3417,Z6939,Z3417,Z3417⟩⟩,⟨⟨Z754,(R Z4598 u114 114),Z754,Z754⟩,⟨(R u93 Z1484 93),(R Z5202 u114 114),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2648,(R Z5820 u112 112),Z2648,Z2648⟩,⟨Z3619,(R (R Z7072 u28 28) u74 74),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3868,(R Z7256 u28 28),(R Z164 u20 20)⟩,⟨(R u84 Z998 84),Z4749,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1790,(R (R Z5362 u100 100) u127 127),Z1790,Z1790⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z6753,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z367 71),Z4115,(R Z7472 u52 52),(R u71 Z367 71)⟩,⟨(R u7 Z1139 7),Z4881,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2053 u38 38),(R (R Z5488 u112 112) u114 114),(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨Z3231,Z6864,Z3231,Z3231⟩⟩,⟨⟨(R u93 Z628 93),(R Z4368 u127 127),(R Z7721 u52 52),(R u93 Z628 93)⟩,⟨(R (R Z1337 u74 74) u122 122),Z4989,(R (R Z1337 u74 74) u122 122),(R (R Z1337 u74 74) u122 122)⟩,⟨Z2425,(R (R Z5686 u100 100) u127 127),Z2425,Z2425⟩,⟨Z3469,Z6971,Z3469,Z3469⟩⟩,⟨⟨Z784,Z4635,Z784,Z784⟩,⟨(R u126 Z1544 126),Z5244,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u84 Z2699 84),(R Z5836 u127 127),(R u84 Z2699 84),(R u84 Z2699 84)⟩,⟨Z3668,(R (R Z7105 u52 52) u74 74),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R Z270 u38 38),Z3974,(R Z7305 u52 52),(R Z270 u38 38)⟩,⟨(R u84 Z1014 84),Z4790,(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨(R Z1893 u38 38),(R Z5398 u112 112),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2926,Z6779,Z2926,Z2926⟩⟩,⟨⟨(R (R Z436 u74 74) u105 105),Z4235,Z7532,(R (R Z436 u74 74) u105 105)⟩,⟨(R u71 Z1175 71),(R Z4900 u127 127),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2210 u44 44),(R (R Z5591 u100 100) u112 112),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3324,(R Z6889 u74 74),Z3324,Z3324⟩⟩,⟨⟨(R u46 Z670 46),Z4458,(R Z7760 u28 28),(R u46 Z670 46)⟩,⟨Z1375,Z5027,Z1375,Z1375⟩,⟨(R u57 Z2512 57),(R Z5703 u100 100),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3521,(R Z6998 u28 28),Z3521,Z3521⟩⟩,⟨⟨(R u1 Z817 1),(R Z4659 u112 112),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u93 Z1581 93),(R Z5285 u112 112),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2764,(R (R Z5852 u112 112) u127 127),Z2764,Z2764⟩,⟨Z3754,(R (R Z7134 u28 28) u74 74),Z3754,Z3754⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3805,Z7189,(R u1 Z17 1)⟩,⟨Z884,(R (R Z4690 u114 114) u127 127),Z884,Z884⟩,⟨Z1642,(R Z5311 u127 127),Z1642,Z1642⟩,⟨Z2837,Z6719,Z2837,Z2837⟩⟩,⟨⟨(R u71 Z322 71),Z4031,Z7402,(R u71 Z322 71)⟩,⟨Z1072,Z4830,Z1072,Z1072⟩,⟨(R u7 Z1984 7),(R Z5436 u112 112),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z3029 57),Z6811,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z535,Z4298,(R Z7616 u52 52),Z535⟩,⟨Z1222,Z4943,Z1222,Z1222⟩,⟨(R u46 Z2296 46),(R (R Z5632 u112 112) u114 114),(R u46 Z2296 46),(R u46 Z2296 46)⟩,⟨Z3376,Z6918,Z3376,Z3376⟩⟩,⟨⟨(R u7 Z723 7),(R Z4498 u100 100),(R Z7846 u52 52),(R u7 Z723 7)⟩,⟨Z1432,Z5047,Z1432,Z1432⟩,⟨Z2633,(R Z5804 u114 114),Z2633,Z2633⟩,⟨Z3575,(R Z7048 u74 74),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3837,(R Z7225 u52 52),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z941 u20 20),(R Z4731 u127 127),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u1 Z1675 1),Z5347,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2864,(R Z6739 u74 74),Z2864,Z2864⟩⟩,⟨⟨(R u7 Z339 7),(R Z4094 u112 112),Z7439,(R u7 Z339 7)⟩,⟨Z1116,(R (R Z4848 u100 100) u127 127),Z1116,Z1116⟩,⟨(R u71 Z2021 71),(R Z5475 u114 114),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R Z6837 u52 52),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u108 Z579 108),Z4334,Z7673,(R u108 Z579 108)⟩,⟨(R u121 Z1271 121),Z4962,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2401,(R (R Z5674 u100 100) u114 114),Z2401,Z2401⟩,⟨Z3427,Z6947,Z3427,Z3427⟩⟩,⟨⟨Z768,Z4604,Z768,Z768⟩,⟨(R (R u93 Z1495 93) u125 125),(R Z5210 u100 100),(R (R u93 Z1495 93) u125 125),(R (R u93 Z1495 93) u125 125)⟩,⟨Z2655,(R Z5824 u114 114),Z2655,Z2655⟩,⟨Z3644,(R (R Z7080 u52 52) u74 74),Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z194,Z3882,Z7275,Z194⟩,⟨(R u84 Z1002 84),(R Z4772 u100 100),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R (R Z1814 u97 97) u100 100),Z5385,(R (R Z1814 u97 97) u100 100),(R (R Z1814 u97 97) u100 100)⟩,⟨Z2911,Z6758,Z2911,Z2911⟩⟩,⟨⟨Z386,Z4203,(R Z7486 u52 52),Z386⟩,⟨(R u7 Z1146 7),(R Z4885 u112 112),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u102 Z2072 102),(R (R Z5493 u112 112) u127 127),(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨(R (R Z3235 u61 61) u64 64),Z6871,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R u93 Z635 93),(R Z4424 u100 100),(R Z7735 u28 28),(R u93 Z635 93)⟩,⟨Z1341,(R (R Z4996 u100 100) u114 114),Z1341,Z1341⟩,⟨(R Z2449 u112 112),(R (R Z5690 u100 100) u112 112),(R Z2449 u112 112),(R Z2449 u112 112)⟩,⟨Z3475,Z6976,Z3475,Z3475⟩⟩,⟨⟨Z795,Z4644,Z795,Z795⟩,⟨Z1558,(R (R Z5252 u100 100) u114 114),Z1558,Z1558⟩,⟨Z2719,(R (R Z5840 u112 112) u114 114),Z2719,Z2719⟩,⟨Z3691,(R Z7112 u74 74),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u102 Z289 102),Z3988,Z7337,(R u102 Z289 102)⟩,⟨(R u84 Z1018 84),Z4794,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u102 Z1899 102),(R (R Z5402 u112 112) u127 127),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2930,(R Z6783 u28 28),Z2930,Z2930⟩⟩,⟨⟨(R Z464 u42 42),Z4263,(R Z7559 u52 52),(R Z464 u42 42)⟩,⟨Z1191,Z4921,Z1191,Z1191⟩,⟨(R u108 Z2220 108),(R Z5595 u100 100),(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨Z3328,(R Z6894 u74 74),Z3328,Z3328⟩⟩,⟨⟨Z686,(R Z4467 u127 127),(R (R Z7768 u28 28) u52 52),Z686⟩,⟨Z1386,Z5031,Z1386,Z1386⟩,⟨(R u57 Z2524 57),(R (R Z5707 u100 100) u127 127),(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3530,Z7003,Z3530,Z3530⟩⟩,⟨⟨(R u1 Z827 1),(R Z4667 u112 112),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u93 Z1590 93),Z5289,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R Z2770 u125 125),(R (R Z5856 u114 114) u127 127),(R Z2770 u125 125),(R Z2770 u125 125)⟩,⟨Z3760,(R (R Z7143 u52 52) u74 74),Z3760,Z3760⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3778,(R Z7157 u74 74),(R u1 Z4 1)⟩,⟨(R u65 Z849 65),(R Z4674 u114 114),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5294 u112 112),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u126 (R u102 Z2812 102) 126),Z5864,(R u126 (R u102 Z2812 102) 126),(R u126 (R u102 Z2812 102) 126)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4003 u100 100),(R Z7357 u28 28),(R u7 Z306 7)⟩,⟨Z1023,(R Z4801 u100 100),Z1023,Z1023⟩,⟨(R u102 (R u98 Z1951 98) 102),Z5408,(R u102 (R u98 Z1951 98) 102),(R u102 (R u98 Z1951 98) 102)⟩,⟨(R u57 Z2947 57),Z6790,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z503,Z4283,(R Z7590 u28 28),Z503⟩,⟨(R Z1203 u20 20),Z4929,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u108 Z2225 108),Z5620,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z3339,(R Z6900 u74 74),Z3339,Z3339⟩⟩,⟨⟨(R (R Z703 u74 74) u110 110),(R Z4482 u100 100),(R Z7794 u52 52),(R (R Z703 u74 74) u110 110)⟩,⟨Z1392,(R (R Z5036 u112 112) u114 114),Z1392,Z1392⟩,⟨(R (R Z2556 u97 97) u114 114),Z5793,(R (R Z2556 u97 97) u114 114),(R (R Z2556 u97 97) u114 114)⟩,⟨Z3547,Z7024,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3823,Z7199,(R u65 Z29 65)⟩,⟨(R Z890 u20 20),Z4702,(R Z890 u20 20),(R Z890 u20 20)⟩,⟨Z1650,Z5319,Z1650,Z1650⟩,⟨Z2843,Z6725,Z2843,Z2843⟩⟩,⟨⟨(R u71 Z328 71),(R Z4046 u127 127),Z7412,(R u71 Z328 71)⟩,⟨Z1088,Z4835,Z1088,Z1088⟩,⟨(R u7 Z1993 7),(R Z5442 u127 127),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z3034 57),Z6817,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z545,Z4303,(R Z7630 u52 52),Z545⟩,⟨(R u84 Z1227 84),Z4948,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2310,(R (R Z5637 u112 112) u127 127),Z2310,Z2310⟩,⟨Z3385,(R Z6930 u52 52),Z3385,Z3385⟩⟩,⟨⟨(R u71 Z740 71),(R Z4506 u100 100),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u84 Z1438 84),(R Z5053 u127 127),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2640,(R Z5810 u127 127),Z2640,Z2640⟩,⟨Z3611,(R (R Z7058 u28 28) u74 74),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3859,Z7243,(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z947 84),Z4742,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1768,(R Z5355 u100 100),Z1768,Z1768⟩,⟨(R Z2876 u127 127),(R (R Z6746 u52 52) u74 74),(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u7 Z344 7),Z4102,(R Z7448 u28 28),(R u7 Z344 7)⟩,⟨Z1126,Z4873,Z1126,Z1126⟩,⟨Z2035,(R Z5481 u112 112),Z2035,Z2035⟩,⟨(R u108 Z3116 108),(R Z6845 u28 28),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u108 Z592 108),(R Z4348 u114 114),(R Z7694 u28 28),(R u108 Z592 108)⟩,⟨(R u121 (R u93 Z1280 93) 121),Z4982,(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨Z2409,(R (R Z5679 u100 100) u127 127),Z2409,Z2409⟩,⟨Z3441,Z6958,Z3441,Z3441⟩⟩,⟨⟨Z774,(R Z4623 u112 112),Z774,Z774⟩,⟨(R u126 (R u93 Z1530 93) 126),Z5218,(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨Z2660,Z5829,Z2660,Z2660⟩,⟨Z3654,(R (R Z7093 u52 52) u74 74),Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3895,(R Z7285 u52 52),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u84 Z1007 84),Z4779,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R (R (R Z1839 u34 34) u44 44) u52 52),(R Z5391 u114 114),(R (R (R Z1839 u34 34) u44 44) u52 52),(R (R (R Z1839 u34 34) u44 44) u52 52)⟩,⟨Z2917,Z6764,Z2917,Z2917⟩⟩,⟨⟨(R u1 Z396 1),(R Z4225 u112 112),Z7506,(R u1 Z396 1)⟩,⟨(R u71 Z1163 71),(R Z4890 u114 114),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u57 Z2100 57),Z5501,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R (R Z3315 u112 112) u127 127),Z6882,(R (R Z3315 u112 112) u127 127),(R (R Z3315 u112 112) u127 127)⟩⟩,⟨⟨Z652,Z4440,(R Z7748 u28 28),Z652⟩,⟨(R Z1363 u28 28),(R (R Z5001 u100 100) u127 127),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u46 Z2456 46),(R (R Z5695 u100 100) u114 114),(R u46 Z2456 46),(R u46 Z2456 46)⟩,⟨Z3500,Z6985,Z3500,Z3500⟩⟩,⟨⟨(R Z806 u112 112),(R (R Z4649 u112 112) u114 114),(R Z806 u112 112),(R Z806 u112 112)⟩,⟨Z1571,Z5277,Z1571,Z1571⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z5845 u112 112),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨Z3716,(R Z7123 u74 74),Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3784,(R (R Z7165 u52 52) u74 74),(R u1 Z10 1)⟩,⟨(R u65 Z856 65),(R Z4680 u114 114),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1633,(R Z5299 u114 114),Z1633,Z1633⟩,⟨Z2826,(R Z5871 u127 127),Z2826,Z2826⟩⟩,⟨⟨(R u7 Z315 7),Z4019,Z7378,(R u7 Z315 7)⟩,⟨(R u93 Z1051 93),(R Z4807 u114 114),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R u102 Z1960 102),Z5413,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u121 Z2962 121),Z6800,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z515,(R Z4287 u112 112),(R (R Z7595 u28 28) u52 52),Z515⟩,⟨Z1212,Z4933,Z1212,Z1212⟩,⟨Z2235,(R Z5625 u112 112),Z2235,Z2235⟩,⟨Z3353,Z6904,Z3353,Z3353⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4488 u100 100) u112 112),Z7822,(R u7 Z710 7)⟩,⟨(R u84 Z1425 84),(R Z5040 u112 112),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R (R (R Z2585 u34 34) u54 54) u58 58),(R Z5797 u112 112),(R (R (R Z2585 u34 34) u54 54) u58 58),(R (R (R Z2585 u34 34) u54 54) u58 58)⟩,⟨Z3564,(R Z7029 u52 52),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3827,(R Z7205 u28 28),(R u1 Z37 1)⟩,⟨(R (R Z915 u66 66) u114 114),Z4710,(R (R Z915 u66 66) u114 114),(R (R Z915 u66 66) u114 114)⟩,⟨Z1654,Z5323,Z1654,Z1654⟩,⟨Z2851,(R Z6731 u74 74),Z2851,Z2851⟩⟩,⟨⟨(R u71 Z332 71),Z4064,(R Z7421 u52 52),(R u71 Z332 71)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z4841 u100 100),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u71 Z2007 71),(R (R Z5448 u100 100) u114 114),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z3058 121),Z6823,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z551,(R Z4312 u127 127),(R Z7646 u28 28),Z551⟩,⟨(R u57 Z1239 57),Z4953,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R (R Z2344 u105 105) u110 110) u125 125),(R Z5641 u114 114),(R (R (R Z2344 u105 105) u110 110) u125 125),(R (R (R Z2344 u105 105) u110 110) u125 125)⟩,⟨Z3412,Z6934,Z3412,Z3412⟩⟩,⟨⟨(R u71 Z748 71),Z4591,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u93 Z1476 93),(R Z5196 u100 100),(R u93 Z1476 93),(R u93 Z1476 93)⟩,⟨Z2645,(R (R Z5817 u112 112) u114 114),Z2645,Z2645⟩,⟨Z3615,(R Z7068 u74 74),Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z159,Z3863,(R Z7252 u28 28),Z159⟩,⟨Z958,Z4746,Z958,Z958⟩,⟨Z1787,(R Z5359 u100 100),Z1787,Z1787⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),Z6750,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z364 71),Z4110,Z7454,(R u71 Z364 71)⟩,⟨(R u7 Z1132 7),Z4878,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2048,Z5485,Z2048,Z2048⟩,⟨(R u126 Z3203 126),Z6853,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z621,Z4362,Z7715,Z621⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z4986,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2417,(R Z5683 u100 100),Z2417,Z2417⟩,⟨Z3447,Z6965,Z3447,Z3447⟩⟩,⟨⟨Z780,(R Z4627 u114 114),Z780,Z780⟩,⟨(R u126 Z1539 126),Z5239,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2664,Z5833,Z2664,Z2664⟩,⟨Z3663,(R Z7100 u74 74),Z3663,Z3663⟩⟩⟩,⟨⟨⟨Z247,(R Z3947 u112 112),Z7293,Z247⟩,⟨(R u84 Z1011 84),(R Z4783 u127 127),(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨Z1871,Z5395,Z1871,Z1871⟩,⟨Z2923,Z6776,Z2923,Z2923⟩⟩,⟨⟨(R u65 Z424 65),(R Z4229 u114 114),(R Z7526 u28 28),(R u65 Z424 65)⟩,⟨(R u71 Z1171 71),Z4895,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2204,(R Z5507 u127 127),Z2204,Z2204⟩,⟨Z3320,(R Z6886 u74 74),Z3320,Z3320⟩⟩,⟨⟨Z663,(R Z4448 u114 114),(R Z7753 u28 28),Z663⟩,⟨Z1372,Z5024,Z1372,Z1372⟩,⟨(R (R Z2479 u44 44) u64 64),(R Z5699 u100 100),(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,⟨Z3506,(R Z6994 u28 28),Z3506,Z3506⟩⟩,⟨⟨(R Z810 u112 112),(R Z4654 u112 112),(R Z810 u112 112),(R Z810 u112 112)⟩,⟨Z1578,Z5281,Z1578,Z1578⟩,⟨Z2757,(R (R Z5849 u112 112) u127 127),Z2757,Z2757⟩,⟨Z3735,(R (R Z7130 u28 28) u74 74),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3792,Z7181,(R u1 Z14 1)⟩,⟨Z873,(R Z4684 u114 114),Z873,Z873⟩,⟨Z1639,(R Z5306 u127 127),Z1639,Z1639⟩,⟨Z2833,Z6715,Z2833,Z2833⟩⟩,⟨⟨(R u71 Z319 71),(R Z4024 u112 112),Z7399,(R u71 Z319 71)⟩,⟨(R u93 Z1060 93),(R Z4812 u127 127),(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨(R (R u102 Z1974 102) u110 110),(R Z5417 u127 127),(R (R u102 Z1974 102) u110 110),(R (R u102 Z1974 102) u110 110)⟩,⟨(R u57 Z3020 57),Z6807,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z525,(R Z4292 u114 114),Z7612,Z525⟩,⟨(R u84 Z1219 84),Z4937,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u108 (R u106 Z2284 106) 108),Z5629,(R u108 (R u106 Z2284 106) 108),(R u108 (R u106 Z2284 106) 108)⟩,⟨Z3372,Z6912,Z3372,Z3372⟩⟩,⟨⟨(R u7 Z719 7),(R Z4494 u100 100),(R Z7832 u52 52),(R u7 Z719 7)⟩,⟨(R u84 Z1429 84),(R Z5044 u114 114),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2626,(R (R Z5801 u112 112) u127 127),Z2626,Z2626⟩,⟨Z3570,(R (R Z7043 u28 28) u74 74),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3832,(R Z7217 u28 28),(R u1 Z43 1)⟩,⟨Z935,(R Z4719 u127 127),Z935,Z935⟩,⟨Z1658,Z5344,Z1658,Z1658⟩,⟨Z2857,(R Z6735 u74 74),Z2857,Z2857⟩⟩,⟨⟨(R u7 Z336 7),Z4091,(R Z7432 u52 52),(R u7 Z336 7)⟩,⟨Z1108,(R Z4845 u100 100),Z1108,Z1108⟩,⟨(R u71 Z2016 71),(R (R Z5453 u100 100) u127 127),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3071,Z6833,Z3071,Z3071⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),Z4320,Z7667,(R (R Z572 u28 28) u44 44)⟩,⟨(R u121 Z1265 121),(R Z4959 u112 112),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u62 (R u46 Z2358 46) 62),Z5647,(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,⟨Z3422,Z6940,Z3422,Z3422⟩⟩,⟨⟨Z758,(R Z4599 u114 114),Z758,Z758⟩,⟨(R u93 Z1485 93),Z5205,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2649,(R Z5821 u112 112),Z2649,Z2649⟩,⟨Z3620,(R Z7075 u74 74),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3875,Z7258,(R Z166 u20 20)⟩,⟨(R u84 Z999 84),(R Z4750 u127 127),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1791,Z5382,Z1791,Z1791⟩,⟨Z2905,(R Z6754 u28 28),Z2905,Z2905⟩⟩,⟨⟨(R u71 Z368 71),(R Z4119 u127 127),Z7474,(R u71 Z368 71)⟩,⟨(R u7 Z1141 7),(R Z4882 u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2054 u38 38),(R Z5490 u112 112),(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨(R (R Z3232 u61 61) u64 64),Z6866,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z629,(R Z4421 u100 100),(R Z7725 u52 52),Z629⟩,⟨(R (R Z1338 u74 74) u122 122),(R Z4990 u127 127),(R (R Z1338 u74 74) u122 122),(R (R Z1338 u74 74) u122 122)⟩,⟨Z2438,(R (R (R Z5687 u100 100) u112 112) u114 114),Z2438,Z2438⟩,⟨Z3470,(R Z6972 u28 28),Z3470,Z3470⟩⟩,⟨⟨Z785,Z4640,Z785,Z785⟩,⟨(R u126 Z1545 126),(R Z5249 u100 100),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u84 Z2701 84),(R Z5837 u127 127),(R u84 Z2701 84),(R u84 Z2701 84)⟩,⟨Z3670,(R Z7106 u74 74),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R Z271 u38 38),Z3976,Z7314,(R Z271 u38 38)⟩,⟨(R u84 Z1015 84),Z4791,(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨(R Z1894 u38 38),(R Z5399 u112 112),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2927,Z6780,Z2927,Z2927⟩⟩,⟨⟨Z446,Z4239,Z7547,Z446⟩,⟨Z1177,Z4901,Z1177,Z1177⟩,⟨(R Z2212 u44 44),(R (R Z5592 u100 100) u114 114),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3325,(R Z6890 u74 74),Z3325,Z3325⟩⟩,⟨⟨(R Z673 u30 30),Z4459,(R (R Z7761 u28 28) u52 52),(R Z673 u30 30)⟩,⟨Z1377,(R Z5028 u127 127),Z1377,Z1377⟩,⟨(R u57 Z2515 57),(R (R Z5704 u100 100) u127 127),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3524,(R (R Z6999 u28 28) u52 52),Z3524,Z3524⟩⟩,⟨⟨(R u1 Z821 1),(R Z4662 u112 112),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨(R u93 Z1582 93),(R Z5286 u114 114),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R Z2766 u125 125),(R Z5853 u114 114),(R Z2766 u125 125),(R Z2766 u125 125)⟩,⟨Z3756,(R (R (R Z7135 u28 28) u52 52) u74 74),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3806,Z7191,(R u1 Z18 1)⟩,⟨(R Z885 u20 20),(R (R Z4691 u114 114) u127 127),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1643,(R Z5312 u127 127),Z1643,Z1643⟩,⟨Z2838,Z6720,Z2838,Z2838⟩⟩,⟨⟨(R u71 Z324 71),Z4034,Z7404,(R u71 Z324 71)⟩,⟨Z1076,(R Z4831 u112 112),Z1076,Z1076⟩,⟨(R u7 Z1986 7),(R Z5437 u114 114),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z3030 57),Z6812,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z540,Z4299,Z7618,Z540⟩,⟨Z1223,Z4944,Z1223,Z1223⟩,⟨(R u46 Z2297 46),(R Z5633 u112 112),(R u46 Z2297 46),(R u46 Z2297 46)⟩,⟨Z3378,Z6920,Z3378,Z3378⟩⟩,⟨⟨(R u7 Z725 7),(R Z4501 u100 100),(R Z7852 u52 52),(R u7 Z725 7)⟩,⟨Z1433,Z5049,Z1433,Z1433⟩,⟨(R Z2634 u52 52),(R Z5805 u114 114),(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3577,(R Z7050 u74 74),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3839,(R Z7228 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z942 u20 20),Z4734,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u1 Z1677 1),Z5348,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R Z2872 u127 127),(R Z6741 u74 74),(R Z2872 u127 127),(R Z2872 u127 127)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4095 u112 112),(R Z7442 u52 52),(R u7 Z340 7)⟩,⟨Z1119,Z4868,Z1119,Z1119⟩,⟨(R u71 Z2022 71),Z5476,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R Z6839 u28 28),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u108 Z581 108),Z4339,Z7677,(R u108 Z581 108)⟩,⟨(R u121 (R u93 Z1274 93) 121),Z4963,(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨Z2402,(R Z5675 u100 100),Z2402,Z2402⟩,⟨Z3428,Z6950,Z3428,Z3428⟩⟩,⟨⟨Z770,Z4610,Z770,Z770⟩,⟨(R (R u93 Z1496 93) u125 125),Z5214,(R (R u93 Z1496 93) u125 125),(R (R u93 Z1496 93) u125 125)⟩,⟨Z2656,(R Z5825 u114 114),Z2656,Z2656⟩,⟨Z3645,(R Z7081 u74 74),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3883,(R Z7276 u52 52),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z1003 84),Z4775,(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨(R (R Z1815 u97 97) u100 100),Z5386,(R (R Z1815 u97 97) u100 100),(R (R Z1815 u97 97) u100 100)⟩,⟨Z2912,Z6759,Z2912,Z2912⟩⟩,⟨⟨Z387,(R Z4206 u100 100),(R Z7488 u52 52),Z387⟩,⟨(R u7 Z1148 7),(R Z4886 u112 112),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R Z2081 u100 100) u112 112),(R Z5495 u114 114),(R (R Z2081 u100 100) u112 112),(R (R Z2081 u100 100) u112 112)⟩,⟨(R Z3237 u61 61),(R Z6872 u52 52),(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨(R u93 Z637 93),Z4434,(R Z7736 u28 28),(R u93 Z637 93)⟩,⟨Z1353,(R Z4997 u100 100),Z1353,Z1353⟩,⟨(R (R Z2450 u112 112) u127 127),(R (R Z5691 u100 100) u112 112),(R (R Z2450 u112 112) u127 127),(R (R Z2450 u112 112) u127 127)⟩,⟨Z3488,Z6977,Z3488,Z3488⟩⟩,⟨⟨Z796,(R Z4645 u127 127),Z796,Z796⟩,⟨Z1559,(R Z5253 u100 100),Z1559,Z1559⟩,⟨Z2731,(R (R Z5841 u112 112) u114 114),Z2731,Z2731⟩,⟨Z3692,(R (R Z7116 u52 52) u74 74),Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u102 Z293 102),Z3990,Z7346,(R u102 Z293 102)⟩,⟨(R u84 Z1019 84),Z4795,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u102 Z1900 102),(R Z5403 u114 114),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u57 Z2939 57),Z6784,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z493,(R Z4266 u100 100),(R Z7568 u28 28),Z493⟩,⟨Z1196,Z4922,Z1196,Z1196⟩,⟨(R u108 Z2221 108),(R (R Z5597 u100 100) u127 127),(R u108 Z2221 108),(R u108 Z2221 108)⟩,⟨Z3331,(R Z6895 u74 74),Z3331,Z3331⟩⟩,⟨⟨Z692,(R Z4477 u100 100),Z7776,Z692⟩,⟨Z1388,Z5032,Z1388,Z1388⟩,⟨(R u57 Z2525 57),(R Z5789 u112 112),(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3531,Z7017,Z3531,Z3531⟩⟩,⟨⟨(R u65 Z840 65),(R Z4668 u112 112),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u93 Z1591 93),Z5290,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R Z2771 u125 125),(R Z5857 u114 114),(R Z2771 u125 125),(R Z2771 u125 125)⟩,⟨Z3762,(R Z7152 u74 74),Z3762,Z3762⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3780,(R Z7158 u74 74),(R u1 Z5 1)⟩,⟨(R u65 Z851 65),(R Z4675 u114 114),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5295 u112 112),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u126 Z2813 126),Z5866,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4004 u100 100),(R Z7359 u28 28),(R u7 Z309 7)⟩,⟨(R Z1044 u29 29),Z4804,(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R u102 Z1954 102),Z5409,(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z6791 u52 52),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z509,Z4284,(R Z7591 u28 28),Z509⟩,⟨(R Z1205 u20 20),(R Z4930 u112 112),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2232,Z5621,Z2232,Z2232⟩,⟨Z3341,Z6901,Z3341,Z3341⟩⟩,⟨⟨(R (R Z704 u74 74) u110 110),(R Z4483 u100 100),Z7818,(R (R Z704 u74 74) u110 110)⟩,⟨Z1393,(R Z5037 u112 112),Z1393,Z1393⟩,⟨(R (R (R (R Z2581 u34 34) u52 52) u54 54) u58 58),Z5794,(R (R (R (R Z2581 u34 34) u52 52) u54 54) u58 58),(R (R (R (R Z2581 u34 34) u52 52) u54 54) u58 58)⟩,⟨Z3548,(R Z7025 u52 52),Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3824,(R Z7200 u52 52),(R u65 Z31 65)⟩,⟨(R u84 Z891 84),Z4703,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1651,(R Z5320 u112 112),Z1651,Z1651⟩,⟨Z2848,Z6726,Z2848,Z2848⟩⟩,⟨⟨(R u71 Z329 71),(R Z4047 u127 127),(R Z7413 u28 28),(R u71 Z329 71)⟩,⟨(R (R Z1098 u30 30) u54 54),Z4836,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u7 Z1995 7),(R Z5445 u100 100),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z3046 121),Z6818,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z546,Z4304,Z7636,Z546⟩,⟨Z1228,Z4949,Z1228,Z1228⟩,⟨(R Z2321 u61 61),(R Z5638 u114 114),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3386,Z6931,Z3386,Z3386⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4510 u100 100) u127 127),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u84 Z1440 84),Z5054,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨Z2642,Z5811,Z2642,Z2642⟩,⟨Z3612,(R Z7061 u74 74),Z3612,Z3612⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3860,(R Z7248 u28 28),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z948 84),Z4743,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1770,(R (R Z5356 u100 100) u112 112),Z1770,Z1770⟩,⟨(R Z2877 u127 127),(R Z6747 u74 74),(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨(R u71 Z361 71),Z4103,(R Z7450 u28 28),(R u71 Z361 71)⟩,⟨Z1127,(R Z4875 u127 127),Z1127,Z1127⟩,⟨Z2036,(R Z5482 u114 114),Z2036,Z2036⟩,⟨(R u108 Z3117 108),(R (R Z6846 u28 28) u52 52),(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R Z593 u74 74),Z4350,(R (R Z7695 u28 28) u52 52),(R Z593 u74 74)⟩,⟨Z1288,Z4983,Z1288,Z1288⟩,⟨Z2411,(R (R Z5680 u100 100) u112 112),Z2411,Z2411⟩,⟨Z3443,Z6960,Z3443,Z3443⟩⟩,⟨⟨Z777,(R Z4624 u112 112),Z777,Z777⟩,⟨(R u126 (R u93 Z1533 93) 126),Z5219,(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨Z2661,Z5830,Z2661,Z2661⟩,⟨Z3656,(R Z7095 u74 74),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z3915,(R Z7290 u52 52),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u84 Z1008 84),Z4780,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R (R (R Z1842 u34 34) u44 44) u52 52),Z5392,(R (R (R Z1842 u34 34) u44 44) u52 52),(R (R (R Z1842 u34 34) u44 44) u52 52)⟩,⟨Z2920,Z6766,Z2920,Z2920⟩⟩,⟨⟨(R u1 Z398 1),(R Z4226 u112 112),(R Z7510 u52 52),(R u1 Z398 1)⟩,⟨(R u71 Z1165 71),(R Z4891 u114 114),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2105 u42 42),(R Z5502 u127 127),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨Z3317,(R Z6883 u52 52),Z3317,Z3317⟩⟩,⟨⟨Z653,(R Z4442 u112 112),(R Z7749 u28 28),Z653⟩,⟨(R Z1364 u28 28),Z5021,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u46 Z2458 46),(R (R Z5696 u100 100) u114 114),(R u46 Z2458 46),(R u46 Z2458 46)⟩,⟨Z3501,Z6989,Z3501,Z3501⟩⟩,⟨⟨(R Z807 u112 112),(R (R Z4650 u112 112) u114 114),(R Z807 u112 112),(R Z807 u112 112)⟩,⟨Z1572,(R Z5278 u112 112),Z1572,Z1572⟩,⟨(R (R Z2744 u54 54) u61 61),(R (R Z5846 u112 112) u127 127),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3718,(R (R Z7126 u52 52) u74 74),Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3786,(R Z7166 u74 74),(R u1 Z11 1)⟩,⟨Z859,(R Z4681 u114 114),Z859,Z859⟩,⟨Z1634,(R (R Z5302 u114 114) u127 127),Z1634,Z1634⟩,⟨Z2827,(R Z5872 u127 127),Z2827,Z2827⟩⟩,⟨⟨(R u7 Z316 7),Z4020,Z7380,(R u7 Z316 7)⟩,⟨Z1053,Z4808,Z1053,Z1053⟩,⟨(R u102 (R u98 Z1962 98) 102),(R Z5414 u127 127),(R u102 (R u98 Z1962 98) 102),(R u102 (R u98 Z1962 98) 102)⟩,⟨(R (R (R u121 (R Z2964 u105 105) 121) u122 122) u125 125),Z6801,(R (R (R u121 (R Z2964 u105 105) 121) u122 122) u125 125),(R (R (R u121 (R Z2964 u105 105) 121) u122 122) u125 125)⟩⟩,⟨⟨Z518,(R Z4288 u112 112),(R Z7596 u28 28),Z518⟩,⟨(R u84 Z1213 84),Z4934,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R Z2241 u105 105),(R Z5626 u114 114),(R Z2241 u105 105),(R Z2241 u105 105)⟩,⟨Z3355,Z6905,Z3355,Z3355⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z4490 u100 100) u114 114),(R Z7825 u52 52),(R u7 Z713 7)⟩,⟨Z1426,(R (R Z5041 u112 112) u127 127),Z1426,Z1426⟩,⟨(R (R (R (R Z2586 u34 34) u52 52) u54 54) u58 58),(R Z5798 u112 112),(R (R (R (R Z2586 u34 34) u52 52) u54 54) u58 58),(R (R (R (R Z2586 u34 34) u52 52) u54 54) u58 58)⟩,⟨Z3566,(R Z7034 u52 52),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3828,Z7208,(R u1 Z38 1)⟩,⟨Z917,Z4711,Z917,Z917⟩,⟨Z1655,Z5324,Z1655,Z1655⟩,⟨Z2852,(R Z6732 u74 74),Z2852,Z2852⟩⟩,⟨⟨(R u71 Z333 71),Z4071,(R Z7424 u28 28),(R u71 Z333 71)⟩,⟨Z1103,(R (R Z4842 u100 100) u112 112),Z1103,Z1103⟩,⟨(R u71 Z2010 71),(R Z5449 u100 100),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u121 Z3059 121),Z6826,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z557,Z4317,(R Z7647 u28 28),Z557⟩,⟨(R u57 Z1244 57),(R Z4954 u100 100),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R (R Z2345 u110 110) u125 125),(R (R Z5642 u114 114) u127 127),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3413,Z6935,Z3413,Z3413⟩⟩,⟨⟨(R u71 Z749 71),(R Z4594 u112 112),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u93 Z1479 93),Z5200,(R u93 Z1479 93),(R u93 Z1479 93)⟩,⟨Z2646,(R Z5818 u112 112),Z2646,Z2646⟩,⟨Z3616,(R Z7069 u74 74),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3864,(R Z7254 u28 28),(R Z162 u20 20)⟩,⟨Z969,Z4747,Z969,Z969⟩,⟨Z1788,(R Z5360 u100 100),Z1788,Z1788⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z6751,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z365 71),Z4111,(R Z7459 u52 52),(R u71 Z365 71)⟩,⟨(R u7 Z1135 7),Z4879,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2049,Z5486,Z2049,Z2049⟩,⟨(R u126 Z3208 126),(R Z6854 u52 52),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R Z625 u29 29),Z4363,(R Z7716 u52 52),(R Z625 u29 29)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z4987,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2418,(R Z5684 u100 100),Z2418,Z2418⟩,⟨Z3449,(R Z6969 u52 52),Z3449,Z3449⟩⟩,⟨⟨Z781,(R Z4628 u114 114),Z781,Z781⟩,⟨(R u126 Z1541 126),(R Z5240 u112 112),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2665,(R Z5834 u127 127),Z2665,Z2665⟩,⟨Z3665,(R Z7101 u74 74),Z3665,Z3665⟩⟩⟩,⟨⟨⟨Z268,Z3963,(R Z7297 u28 28),Z268⟩,⟨(R u84 Z1012 84),Z4786,(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨Z1883,(R Z5396 u127 127),Z1883,Z1883⟩,⟨Z2924,(R Z6777 u52 52),Z2924,Z2924⟩⟩,⟨⟨(R u65 Z427 65),(R Z4231 u114 114),(R Z7528 u28 28),(R u65 Z427 65)⟩,⟨(R u71 Z1172 71),(R Z4897 u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2207,(R Z5589 u100 100),Z2207,Z2207⟩,⟨Z3321,(R Z6887 u74 74),Z3321,Z3321⟩⟩,⟨⟨(R u46 Z665 46),Z4451,(R Z7754 u28 28),(R u46 Z665 46)⟩,⟨Z1373,Z5025,Z1373,Z1373⟩,⟨Z2507,(R (R Z5701 u100 100) u127 127),Z2507,Z2507⟩,⟨Z3517,(R Z6995 u28 28),Z3517,Z3517⟩⟩,⟨⟨Z811,(R Z4655 u112 112),Z811,Z811⟩,⟨(R Z1579 u29 29),Z5282,(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨Z2758,(R Z5850 u112 112),Z2758,Z2758⟩,⟨Z3746,(R (R Z7131 u28 28) u74 74),Z3746,Z3746⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3801,Z7183,(R u1 Z15 1)⟩,⟨Z881,(R Z4686 u114 114),Z881,Z881⟩,⟨Z1640,Z5307,Z1640,Z1640⟩,⟨Z2834,Z6716,Z2834,Z2834⟩⟩,⟨⟨(R u71 Z320 71),(R Z4026 u114 114),Z7400,(R u71 Z320 71)⟩,⟨(R u93 Z1064 93),(R Z4826 u100 100),(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨Z1977,(R Z5431 u100 100),Z1977,Z1977⟩,⟨(R u57 Z3021 57),(R Z6808 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z529,Z4295,Z7613,Z529⟩,⟨(R u84 Z1220 84),Z4939,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R (R u108 (R Z2293 u100 100) 108) u112 112),Z5630,(R (R u108 (R Z2293 u100 100) 108) u112 112),(R (R u108 (R Z2293 u100 100) 108) u112 112)⟩,⟨Z3373,(R Z6915 u52 52),Z3373,Z3373⟩⟩,⟨⟨(R u7 Z720 7),(R Z4495 u100 100),Z7834,(R u7 Z720 7)⟩,⟨Z1430,(R Z5045 u114 114),Z1430,Z1430⟩,⟨Z2629,(R Z5802 u114 114),Z2629,Z2629⟩,⟨Z3572,(R Z7046 u74 74),Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z88,Z3833,Z7220,Z88⟩,⟨(R Z938 u20 20),Z4722,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u1 Z1672 1),(R Z5345 u112 112),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2858,(R Z6737 u74 74),Z2858,Z2858⟩⟩,⟨⟨(R u7 Z337 7),Z4092,(R Z7434 u28 28),(R u7 Z337 7)⟩,⟨Z1112,(R Z4846 u100 100),Z1112,Z1112⟩,⟨(R u71 Z2018 71),Z5473,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),Z6834,(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z577,(R Z4322 u100 100),Z7668,Z577⟩,⟨(R u121 (R u93 Z1268 93) 121),(R Z4960 u114 114),(R u121 (R u93 Z1268 93) 121),(R u121 (R u93 Z1268 93) 121)⟩,⟨(R u62 (R u46 Z2364 46) 62),(R Z5672 u100 100),(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨Z3424,Z6941,Z3424,Z3424⟩⟩,⟨⟨Z761,Z4601,Z761,Z761⟩,⟨(R u93 Z1487 93),(R Z5207 u127 127),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2651,(R (R Z5822 u112 112) u127 127),Z2651,Z2651⟩,⟨Z3627,(R Z7076 u74 74),Z3627,Z3627⟩⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3880,Z7272,(R u84 Z184 84)⟩,⟨(R u84 Z1000 84),Z4768,(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨Z1808,(R Z5383 u112 112),Z1808,Z1808⟩,⟨Z2909,Z6755,Z2909,Z2909⟩⟩,⟨⟨(R u71 Z369 71),Z4191,(R Z7477 u52 52),(R u71 Z369 71)⟩,⟨(R u7 Z1143 7),(R (R Z4883 u112 112) u114 114),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2055,(R Z5491 u112 112),Z2055,Z2055⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z6867 u52 52),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u93 Z631 93),(R Z4422 u100 100),(R Z7730 u52 52),(R u93 Z631 93)⟩,⟨(R (R Z1339 u74 74) u122 122),(R Z4993 u100 100),(R (R Z1339 u74 74) u122 122),(R (R Z1339 u74 74) u122 122)⟩,⟨Z2440,(R (R Z5688 u100 100) u112 112),Z2440,Z2440⟩,⟨Z3471,Z6973,Z3471,Z3471⟩⟩,⟨⟨Z787,Z4642,Z787,Z787⟩,⟨(R u126 Z1546 126),(R Z5250 u100 100),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u84 Z2710 84),(R (R Z5838 u112 112) u114 114),(R u84 Z2710 84),(R u84 Z2710 84)⟩,⟨Z3689,(R Z7107 u74 74),Z3689,Z3689⟩⟩⟩,⟨⟨⟨Z287,Z3982,(R Z7322 u28 28),Z287⟩,⟨(R u84 Z1016 84),(R Z4792 u112 112),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R Z1895 u38 38),(R Z5400 u112 112),(R Z1895 u38 38),(R Z1895 u38 38)⟩,⟨Z2928,Z6781,Z2928,Z2928⟩⟩,⟨⟨Z452,Z4246,Z7549,Z452⟩,⟨Z1182,(R Z4902 u127 127),Z1182,Z1182⟩,⟨(R Z2213 u44 44),(R Z5593 u100 100),(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3326,(R (R Z6891 u28 28) u74 74),Z3326,Z3326⟩⟩,⟨⟨Z680,Z4462,(R (R Z7766 u28 28) u52 52),Z680⟩,⟨Z1379,(R Z5029 u112 112),Z1379,Z1379⟩,⟨(R u57 Z2518 57),(R Z5705 u100 100),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3527,(R Z7000 u28 28),Z3527,Z3527⟩⟩,⟨⟨(R u1 Z823 1),(R Z4663 u112 112),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1584,Z5287,Z1584,Z1584⟩,⟨(R Z2767 u125 125),(R Z5854 u114 114),(R Z2767 u125 125),(R Z2767 u125 125)⟩,⟨Z3757,(R (R Z7136 u28 28) u74 74),Z3757,Z3757⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3809,(R Z7192 u28 28),(R u65 Z25 65)⟩,⟨(R Z886 u20 20),(R (R Z4692 u114 114) u127 127),(R Z886 u20 20),(R Z886 u20 20)⟩,⟨Z1644,Z5314,Z1644,Z1644⟩,⟨Z2839,(R Z6721 u28 28),Z2839,Z2839⟩⟩,⟨⟨(R u71 Z325 71),Z4038,Z7406,(R u71 Z325 71)⟩,⟨Z1077,(R Z4832 u114 114),Z1077,Z1077⟩,⟨(R u7 Z1987 7),Z5438,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z3031 57),Z6813,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z541,Z4300,(R Z7621 u52 52),Z541⟩,⟨Z1224,(R Z4945 u112 112),Z1224,Z1224⟩,⟨(R u46 Z2300 46),(R Z5634 u112 112),(R u46 Z2300 46),(R u46 Z2300 46)⟩,⟨Z3380,(R Z6922 u28 28),Z3380,Z3380⟩⟩,⟨⟨(R u71 Z733 71),(R Z4502 u100 100),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u84 Z1434 84),(R Z5050 u127 127),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R Z2635 u52 52),(R (R Z5806 u114 114) u127 127),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3579,(R (R Z7051 u52 52) u74 74),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3840,Z7232,(R u7 (R u1 Z101 1) 7)⟩,⟨Z943,Z4735,Z943,Z943⟩,⟨(R Z1680 u34 34),Z5349,(R Z1680 u34 34),(R Z1680 u34 34)⟩,⟨(R Z2873 u127 127),(R Z6742 u74 74),(R Z2873 u127 127),(R Z2873 u127 127)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4098 u114 114),(R Z7444 u28 28),(R u7 Z341 7)⟩,⟨Z1123,(R Z4869 u112 112),Z1123,Z1123⟩,⟨(R u71 Z2023 71),Z5477,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u108 Z3105 108),(R Z6841 u28 28),(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R u108 Z582 108),(R Z4342 u112 112),(R Z7690 u28 28),(R u108 Z582 108)⟩,⟨(R u121 Z1276 121),Z4964,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2404,(R Z5676 u100 100),Z2404,Z2404⟩,⟨Z3430,Z6953,Z3430,Z3430⟩⟩,⟨⟨Z771,(R Z4618 u127 127),Z771,Z771⟩,⟨(R (R u93 Z1497 93) u125 125),(R Z5215 u112 112),(R (R u93 Z1497 93) u125 125),(R (R u93 Z1497 93) u125 125)⟩,⟨Z2657,(R Z5826 u114 114),Z2657,Z2657⟩,⟨Z3647,(R (R Z7085 u28 28) u74 74),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3884,Z7278,(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z1004 84),Z4776,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R Z1816 u100 100),Z5387,(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨Z2913,Z6761,Z2913,Z2913⟩⟩,⟨⟨(R u1 Z389 1),Z4219,(R Z7491 u28 28),(R u1 Z389 1)⟩,⟨(R u7 Z1149 7),(R Z4887 u112 112),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u57 Z2095 57),(R Z5496 u114 114),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 Z3301 126),Z6875,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨(R u93 Z641 93),Z4435,(R Z7738 u28 28),(R u93 Z641 93)⟩,⟨Z1355,(R Z4998 u100 100),Z1355,Z1355⟩,⟨(R (R Z2451 u112 112) u127 127),(R (R (R Z5692 u100 100) u112 112) u127 127),(R (R Z2451 u112 112) u127 127),(R (R Z2451 u112 112) u127 127)⟩,⟨Z3489,Z6979,Z3489,Z3489⟩⟩,⟨⟨Z798,(R Z4646 u127 127),Z798,Z798⟩,⟨Z1560,(R Z5254 u100 100),Z1560,Z1560⟩,⟨Z2735,(R (R (R Z5842 u112 112) u114 114) u127 127),Z2735,Z2735⟩,⟨Z3694,(R (R Z7118 u28 28) u74 74),Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R Z294 u66 66),Z3998,(R Z7353 u28 28),(R Z294 u66 66)⟩,⟨(R u84 Z1020 84),Z4796,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R u102 Z1905 102),(R Z5404 u114 114),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u57 Z2941 57),Z6786,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z496,(R Z4267 u100 100),(R Z7578 u28 28),Z496⟩,⟨Z1197,Z4924,Z1197,Z1197⟩,⟨(R u108 Z2222 108),Z5617,(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨Z3333,(R Z6896 u74 74),Z3333,Z3333⟩⟩,⟨⟨(R (R Z700 u74 74) u110 110),(R Z4478 u100 100),Z7777,(R (R Z700 u74 74) u110 110)⟩,⟨Z1389,Z5033,Z1389,Z1389⟩,⟨(R u121 Z2544 121),(R Z5790 u114 114),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3534,Z7019,Z3534,Z3534⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4670 u112 112) u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1604 u127 127),(R Z5291 u127 127),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u126 Z2800 126),(R (R Z5859 u114 114) u127 127),(R u126 Z2800 126),(R u126 Z2800 126)⟩,⟨Z3763,(R Z7153 u74 74),Z3763,Z3763⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3782,(R (R Z7161 u52 52) u74 74),(R u1 Z6 1)⟩,⟨(R u65 Z853 65),(R Z4676 u114 114),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R Z1630 u30 30) u64 64),(R Z5296 u112 112),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R u126 (R u102 Z2818 102) 126),(R Z5868 u127 127),(R u126 (R u102 Z2818 102) 126),(R u126 (R u102 Z2818 102) 126)⟩⟩,⟨⟨(R u7 Z312 7),Z4014,(R (R Z7360 u28 28) u52 52),(R u7 Z312 7)⟩,⟨Z1046,Z4805,Z1046,Z1046⟩,⟨(R u102 (R u98 Z1956 98) 102),(R Z5411 u127 127),(R u102 (R u98 Z1956 98) 102),(R u102 (R u98 Z1956 98) 102)⟩,⟨(R u121 Z2955 121),Z6792,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z512,(R Z4285 u112 112),(R Z7592 u28 28),Z512⟩,⟨(R Z1207 u20 20),(R Z4931 u114 114),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2233,Z5622,Z2233,Z2233⟩,⟨Z3351,Z6902,Z3351,Z3351⟩⟩,⟨⟨Z705,(R (R Z4485 u100 100) u112 112),Z7820,Z705⟩,⟨Z1421,(R Z5038 u112 112),Z1421,Z1421⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z5795 u127 127),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3550,Z7026,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3825,Z7202,(R (R (R u65 Z34 65) u66 66) u97 97)⟩,⟨(R u84 Z892 84),Z4704,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1652,(R Z5321 u114 114),Z1652,Z1652⟩,⟨Z2849,Z6728,Z2849,Z2849⟩⟩,⟨⟨(R u71 Z330 71),Z4055,Z7416,(R u71 Z330 71)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z4837 u127 127),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u7 Z1996 7),(R Z5446 u100 100),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z3047 121),(R Z6819 u28 28),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z547,Z4306,(R Z7641 u52 52),Z547⟩,⟨Z1232,Z4950,Z1232,Z1232⟩,⟨Z2336,(R Z5639 u114 114),Z2336,Z2336⟩,⟨Z3388,Z6932,Z3388,Z3388⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4512 u100 100) u127 127),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1443,(R Z5055 u127 127),Z1443,Z1443⟩,⟨Z2643,(R Z5815 u127 127),Z2643,Z2643⟩,⟨Z3613,(R Z7062 u74 74),Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z141,Z3861,(R Z7250 u28 28),Z141⟩,⟨(R u84 Z950 84),(R Z4744 u112 112),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1771,(R (R Z5357 u100 100) u114 114),Z1771,Z1771⟩,⟨Z2878,Z6748,Z2878,Z2878⟩⟩,⟨⟨(R u71 Z362 71),Z4106,(R (R Z7451 u28 28) u52 52),(R u71 Z362 71)⟩,⟨Z1128,(R Z4876 u112 112),Z1128,Z1128⟩,⟨Z2038,Z5483,Z2038,Z2038⟩,⟨(R Z3119 u122 122),(R Z6847 u28 28),(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨Z599,Z4356,Z7698,Z599⟩,⟨Z1296,(R Z4984 u112 112),Z1296,Z1296⟩,⟨Z2413,(R (R Z5681 u100 100) u114 114),Z2413,Z2413⟩,⟨Z3445,(R Z6961 u28 28),Z3445,Z3445⟩⟩,⟨⟨Z778,(R Z4625 u114 114),Z778,Z778⟩,⟨(R u126 (R u93 Z1535 93) 126),(R Z5221 u127 127),(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨Z2662,(R Z5831 u127 127),Z2662,Z2662⟩,⟨Z3658,(R Z7096 u74 74),Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z3927 u100 100),Z7291,(R u71 (R u65 Z232 65) 71)⟩,⟨(R u84 Z1009 84),Z4781,(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨(R (R Z1843 u44 44) u52 52),Z5393,(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,⟨Z2921,(R Z6769 u28 28),Z2921,Z2921⟩⟩,⟨⟨(R u1 Z401 1),(R Z4227 u112 112),Z7517,(R u1 Z401 1)⟩,⟨(R u71 Z1167 71),(R Z4892 u114 114),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2189,Z5503,Z2189,Z2189⟩,⟨Z3318,(R Z6884 u74 74),Z3318,Z3318⟩⟩,⟨⟨Z654,(R Z4443 u112 112),(R Z7751 u28 28),Z654⟩,⟨(R Z1365 u28 28),(R Z5022 u112 112),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2463,(R (R (R Z5697 u100 100) u114 114) u127 127),Z2463,Z2463⟩,⟨Z3503,(R Z6990 u52 52),Z3503,Z3503⟩⟩,⟨⟨(R Z808 u112 112),(R (R Z4651 u112 112) u114 114),(R Z808 u112 112),(R Z808 u112 112)⟩,⟨(R Z1574 u29 29),(R Z5279 u114 114),(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨Z2746,(R Z5847 u112 112),Z2746,Z2746⟩,⟨Z3719,(R Z7127 u74 74),Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3787,(R (R Z7170 u52 52) u74 74),(R u1 Z12 1)⟩,⟨Z864,(R Z4682 u114 114),Z864,Z864⟩,⟨Z1637,Z5303,Z1637,Z1637⟩,⟨Z2830,(R Z6713 u74 74),Z2830,Z2830⟩⟩,⟨⟨(R u7 Z317 7),(R Z4022 u112 112),(R Z7381 u52 52),(R u7 Z317 7)⟩,⟨(R u93 Z1054 93),Z4809,(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R u102 (R u98 Z1963 98) 102),Z5415,(R u102 (R u98 Z1963 98) 102),(R u102 (R u98 Z1963 98) 102)⟩,⟨Z3018,(R Z6804 u52 52),Z3018,Z3018⟩⟩,⟨⟨Z519,(R Z4289 u114 114),Z7598,Z519⟩,⟨(R u84 Z1215 84),Z4935,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u108 (R u106 Z2271 106) 108),Z5627,(R u108 (R u106 Z2271 106) 108),(R u108 (R u106 Z2271 106) 108)⟩,⟨Z3357,(R Z6907 u28 28),Z3357,Z3357⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4491 u100 100) u114 114),Z7826,(R u7 Z714 7)⟩,⟨Z1427,(R Z5042 u114 114),Z1427,Z1427⟩,⟨Z2613,(R Z5799 u112 112),Z2613,Z2613⟩,⟨Z3568,(R Z7040 u74 74),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3829,Z7210,(R u1 Z40 1)⟩,⟨Z928,Z4714,Z928,Z928⟩,⟨Z1656,(R Z5326 u127 127),Z1656,Z1656⟩,⟨Z2854,(R Z6733 u74 74),Z2854,Z2854⟩⟩,⟨⟨Z334,(R Z4074 u100 100),Z7427,Z334⟩,⟨Z1105,(R (R Z4843 u100 100) u114 114),Z1105,Z1105⟩,⟨(R u71 Z2012 71),(R Z5450 u100 100),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z3060 121),(R Z6829 u28 28),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z4318,(R Z7649 u28 28),(R (R Z569 u28 28) u44 44)⟩,⟨(R u57 Z1245 57),Z4957,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R (R (R Z2346 u105 105) u110 110) u125 125),Z5643,(R (R (R Z2346 u105 105) u110 110) u125 125),(R (R (R Z2346 u105 105) u110 110) u125 125)⟩,⟨Z3415,(R Z6936 u28 28),Z3415,Z3415⟩⟩,⟨⟨(R u71 Z751 71),(R Z4595 u112 112),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u93 Z1481 93),(R Z5201 u112 112),(R u93 Z1481 93),(R u93 Z1481 93)⟩,⟨Z2647,(R Z5819 u112 112),Z2647,Z2647⟩,⟨Z3617,(R Z7070 u74 74),Z3617,Z3617⟩⟩⟩,⟨⟨⟨Z163,Z3866,(R (R Z7255 u28 28) u52 52),Z163⟩,⟨(R u84 Z997 84),Z4748,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1789,(R Z5361 u100 100),Z1789,Z1789⟩,⟨(R (R Z2902 u54 54) u64 64),Z6752,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z366 71),Z4114,Z7471,(R u71 Z366 71)⟩,⟨(R u7 Z1137 7),Z4880,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2052 u38 38),(R Z5487 u127 127),(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126),Z6863,(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126),(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126)⟩⟩,⟨⟨Z626,(R Z4366 u127 127),Z7718,Z626⟩,⟨(R Z1336 u122 122),Z4988,(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨Z2423,(R Z5685 u100 100),Z2423,Z2423⟩,⟨Z3454,Z6970,Z3454,Z3454⟩⟩,⟨⟨Z783,Z4631,Z783,Z783⟩,⟨(R u126 Z1542 126),(R Z5241 u114 114),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2697,Z5835,Z2697,Z2697⟩,⟨Z3666,(R Z7102 u74 74),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R Z269 u38 38),Z3967,Z7300,(R Z269 u38 38)⟩,⟨(R u84 Z1013 84),(R Z4787 u100 100),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1888,(R (R Z5397 u112 112) u114 114),Z1888,Z1888⟩,⟨Z2925,Z6778,Z2925,Z2925⟩⟩,⟨⟨(R u65 Z430 65),(R Z4232 u114 114),(R (R Z7529 u28 28) u52 52),(R u65 Z430 65)⟩,⟨(R u71 Z1174 71),Z4899,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2209,(R Z5590 u100 100),Z2209,Z2209⟩,⟨Z3323,(R Z6888 u74 74),Z3323,Z3323⟩⟩,⟨⟨(R u46 Z667 46),Z4455,(R (R Z7757 u28 28) u52 52),(R u46 Z667 46)⟩,⟨Z1374,Z5026,Z1374,Z1374⟩,⟨(R u57 Z2509 57),(R Z5702 u100 100),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3519,(R Z6996 u28 28),Z3519,Z3519⟩⟩,⟨⟨(R u1 Z814 1),(R Z4658 u112 112),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u93 Z1580 93),(R Z5284 u127 127),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2761,(R (R Z5851 u112 112) u127 127),Z2761,Z2761⟩,⟨Z3747,(R (R Z7132 u28 28) u74 74),Z3747,Z3747⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3803,Z7188,(R u1 Z16 1)⟩,⟨Z882,(R (R Z4689 u114 114) u127 127),Z882,Z882⟩,⟨Z1641,(R Z5309 u127 127),Z1641,Z1641⟩,⟨Z2836,Z6718,Z2836,Z2836⟩⟩,⟨⟨(R u71 Z321 71),Z4030,(R Z7401 u28 28),(R u71 Z321 71)⟩,⟨(R u93 Z1067 93),Z4829,(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨(R u7 Z1981 7),Z5435,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z3022 57),Z6809,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z531,Z4297,Z7615,Z531⟩,⟨(R u84 Z1221 84),(R Z4940 u100 100),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2295,(R Z5631 u127 127),Z2295,Z2295⟩,⟨Z3375,Z6916,Z3375,Z3375⟩⟩,⟨⟨(R u7 Z722 7),(R Z4497 u100 100),(R Z7835 u52 52),(R u7 Z722 7)⟩,⟨(R u84 Z1431 84),(R (R Z5046 u114 114) u127 127),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2632,(R Z5803 u114 114),Z2632,Z2632⟩,⟨Z3574,(R Z7047 u74 74),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3835,Z7222,(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z940 u20 20),Z4723,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u1 Z1674 1),(R Z5346 u114 114),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2863,(R (R Z6738 u28 28) u74 74),Z2863,Z2863⟩⟩,⟨⟨(R u7 Z338 7),(R Z4093 u112 112),Z7437,(R u7 Z338 7)⟩,⟨Z1114,(R Z4847 u100 100),Z1114,Z1114⟩,⟨(R u71 Z2019 71),(R Z5474 u112 112),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z6836,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z578,(R Z4324 u100 100),(R Z7671 u52 52),Z578⟩,⟨(R u121 Z1270 121),Z4961,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u46 (R (R Z2370 u38 38) u42 42) 46),(R (R Z5673 u100 100) u112 112),(R u46 (R (R Z2370 u38 38) u42 42) 46),(R u46 (R (R Z2370 u38 38) u42 42) 46)⟩,⟨Z3425,(R Z6944 u52 52),Z3425,Z3425⟩⟩,⟨⟨Z765,Z4603,Z765,Z765⟩,⟨(R u93 Z1490 93),Z5209,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2652,(R Z5823 u114 114),Z2652,Z2652⟩,⟨Z3642,(R Z7077 u74 74),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u100 100),Z3881,Z7273,(R (R Z189 u66 66) u100 100)⟩,⟨(R u84 Z1001 84),Z4771,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R (R Z1813 u97 97) u100 100),(R Z5384 u114 114),(R (R Z1813 u97 97) u100 100),(R (R Z1813 u97 97) u100 100)⟩,⟨Z2910,Z6757,Z2910,Z2910⟩⟩,⟨⟨(R u71 Z370 71),Z4195,(R Z7481 u52 52),(R u71 Z370 71)⟩,⟨(R u7 Z1145 7),(R Z4884 u112 112),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u102 Z2059 102),(R Z5492 u112 112),(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨(R (R Z3234 u61 61) u64 64),Z6869,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z632,(R Z4423 u100 100),(R Z7734 u28 28),Z632⟩,⟨(R (R Z1340 u74 74) u122 122),(R (R Z4995 u100 100) u112 112),(R (R Z1340 u74 74) u122 122),(R (R Z1340 u74 74) u122 122)⟩,⟨(R (R Z2448 u112 112) u127 127),(R (R Z5689 u100 100) u112 112),(R (R Z2448 u112 112) u127 127),(R (R Z2448 u112 112) u127 127)⟩,⟨Z3472,Z6975,Z3472,Z3472⟩⟩,⟨⟨Z790,Z4643,Z790,Z790⟩,⟨Z1553,(R (R Z5251 u100 100) u112 112),Z1553,Z1553⟩,⟨(R (R Z2713 u100 100) u114 114),(R (R Z5839 u112 112) u114 114),(R (R Z2713 u100 100) u114 114),(R (R Z2713 u100 100) u114 114)⟩,⟨Z3690,(R (R Z7108 u28 28) u74 74),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u102 Z288 102),Z3986,Z7325,(R u102 Z288 102)⟩,⟨(R u84 Z1017 84),(R Z4793 u114 114),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1897,(R Z5401 u112 112),Z1897,Z1897⟩,⟨Z2929,Z6782,Z2929,Z2929⟩⟩,⟨⟨(R Z462 u42 42),Z4247,(R Z7550 u52 52),(R Z462 u42 42)⟩,⟨Z1184,(R Z4903 u127 127),Z1184,Z1184⟩,⟨(R Z2214 u44 44),(R Z5594 u100 100),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3327,(R Z6892 u74 74),Z3327,Z3327⟩⟩,⟨⟨Z681,(R Z4466 u127 127),(R Z7767 u28 28),Z681⟩,⟨Z1384,(R Z5030 u114 114),Z1384,Z1384⟩,⟨(R u57 Z2521 57),(R (R Z5706 u100 100) u127 127),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3528,Z7002,Z3528,Z3528⟩⟩,⟨⟨(R u1 Z825 1),(R Z4666 u112 112),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1585,Z5288,Z1585,Z1585⟩,⟨(R Z2769 u125 125),(R Z5855 u114 114),(R Z2769 u125 125),(R Z2769 u125 125)⟩,⟨Z3759,(R Z7140 u74 74),Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3818,Z7195,(R u65 Z26 65)⟩,⟨(R Z887 u20 20),Z4695,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1646,(R Z5315 u100 100),Z1646,Z1646⟩,⟨Z2840,Z6722,Z2840,Z2840⟩⟩,⟨⟨(R u71 Z326 71),Z4042,Z7408,(R u71 Z326 71)⟩,⟨Z1079,Z4833,Z1079,Z1079⟩,⟨(R u7 Z1990 7),Z5439,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z3032 57),Z6815,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z543,Z4301,Z7622,Z543⟩,⟨(R u84 Z1225 84),(R Z4946 u114 114),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u46 Z2304 46),(R Z5635 u112 112),(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3382,Z6925,Z3382,Z3382⟩⟩,⟨⟨(R u71 Z736 71),(R Z4503 u100 100),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u84 Z1435 84),Z5051,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R Z2637 u52 52),Z5807,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3606,(R Z7052 u74 74),Z3606,Z3606⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3854,(R Z7238 u28 28),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z944 84),Z4736,(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1765,(R Z5351 u127 127),Z1765,Z1765⟩,⟨Z2874,(R Z6743 u74 74),Z2874,Z2874⟩⟩,⟨⟨(R u7 Z342 7),(R Z4099 u114 114),(R Z7446 u28 28),(R u7 Z342 7)⟩,⟨Z1124,(R Z4870 u114 114),Z1124,Z1124⟩,⟨Z2024,Z5478,Z2024,Z2024⟩,⟨(R u108 Z3107 108),(R Z6842 u28 28),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u108 Z590 108),(R Z4343 u112 112),(R Z7691 u28 28),(R u108 Z590 108)⟩,⟨(R u121 Z1277 121),(R Z4965 u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2407,(R Z5677 u100 100),Z2407,Z2407⟩,⟨Z3433,Z6954,Z3433,Z3433⟩⟩,⟨⟨Z772,(R Z4619 u127 127),Z772,Z772⟩,⟨(R (R u93 Z1498 93) u125 125),(R Z5216 u114 114),(R (R u93 Z1498 93) u125 125),(R (R u93 Z1498 93) u125 125)⟩,⟨Z2658,(R (R Z5827 u114 114) u127 127),Z2658,Z2658⟩,⟨Z3649,(R Z7088 u74 74),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3885,(R Z7281 u52 52),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z1005 84),(R Z4777 u112 112),(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨(R Z1817 u97 97),(R Z5389 u127 127),(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨Z2914,(R Z6762 u52 52),Z2914,Z2914⟩⟩,⟨⟨(R u1 Z392 1),Z4222,Z7494,(R u1 Z392 1)⟩,⟨(R u71 Z1158 71),(R (R Z4888 u112 112) u127 127),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u57 Z2097 57),(R Z5497 u114 114),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u126 Z3303 126),(R Z6876 u52 52),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u93 Z644 93),Z4436,(R (R Z7739 u28 28) u52 52),(R u93 Z644 93)⟩,⟨Z1358,(R Z4999 u100 100),Z1358,Z1358⟩,⟨(R (R Z2452 u112 112) u127 127),(R (R Z5693 u100 100) u114 114),(R (R Z2452 u112 112) u127 127),(R (R Z2452 u112 112) u127 127)⟩,⟨Z3491,(R Z6980 u52 52),Z3491,Z3491⟩⟩,⟨⟨Z801,(R Z4647 u127 127),Z801,Z801⟩,⟨Z1562,(R Z5255 u100 100),Z1562,Z1562⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z5843 u112 112),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3696,(R Z7121 u74 74),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u7 Z303 7),(R Z4001 u100 100),(R Z7355 u28 28),(R u7 Z303 7)⟩,⟨(R u84 Z1021 84),Z4797,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1911,(R Z5405 u114 114),Z1911,Z1911⟩,⟨(R u57 Z2945 57),Z6787,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z499,(R Z4268 u100 100),Z7581,Z499⟩,⟨Z1198,(R Z4925 u100 100),Z1198,Z1198⟩,⟨(R u108 Z2223 108),(R Z5618 u112 112),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3335,(R Z6898 u74 74),Z3335,Z3335⟩⟩,⟨⟨(R (R Z701 u74 74) u110 110),(R Z4479 u100 100),(R Z7780 u52 52),(R (R Z701 u74 74) u110 110)⟩,⟨Z1390,Z5034,Z1390,Z1390⟩,⟨(R u121 Z2548 121),Z5791,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3545,(R Z7020 u52 52),Z3545,Z3545⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4671 u112 112) u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1606,(R (R Z5292 u112 112) u114 114),Z1606,Z1606⟩,⟨(R u126 (R u102 Z2806 102) 126),(R (R Z5861 u114 114) u127 127),(R u126 (R u102 Z2806 102) 126),(R u126 (R u102 Z2806 102) 126)⟩,⟨Z3775,(R Z7155 u74 74),Z3775,Z3775⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40180 ok40180)
