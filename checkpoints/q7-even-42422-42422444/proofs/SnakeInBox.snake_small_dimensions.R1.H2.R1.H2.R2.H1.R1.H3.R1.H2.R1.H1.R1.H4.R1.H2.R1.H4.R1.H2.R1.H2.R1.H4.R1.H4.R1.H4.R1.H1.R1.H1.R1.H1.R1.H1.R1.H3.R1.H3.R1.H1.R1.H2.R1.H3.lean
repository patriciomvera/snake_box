import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1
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
private def s22903 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1026922976333217803) (lf 155653) (lf 155653)) (node (lf 8633913991695816810634) (lf 1116987273641361452) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 1728659) (lf 7969669054559328321544) (lf 1728659) (lf 1728659)) (lf 140204243140798)) (node (node (lf 1400971) (lf 1053936877918584856) (lf 1400971) (lf 1400971)) (node (lf 105015777091751) (lf 8412670160794827784246) (lf 105015777091751) (lf 105015777091751)) (node (lf 14899888330) (lf 972878683977744396) (lf 14899888330) (lf 14899888330)) (lf 3391797)) (node (node (lf 10000416900) (lf 11543429164) (lf 10000416900) (lf 10000416900)) (node (lf 7084410014100092207262) (lf 1144042956669141078) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 16040878279) (lf 8560036930209727168534) (lf 16040878279) (lf 16040878279)) (lf 3375481)) (node (node (lf 105563922088080) (lf 139653010145376) (lf 105563922088080) (lf 105563922088080)) (node (lf 57729259987013) (lf 1103500666699710496) (lf 57729259987013) (lf 57729259987013)) (node (lf 811059) (lf 1044926379995037734) (lf 811059) (lf 811059)) (lf 15033491552))) (node (node (node (lf 1335435) (lf 1053952273028038728) (lf 1335435) (lf 1335435)) (node (lf 12684992653) (lf 9150611975841031946284) (lf 12684992653) (lf 12684992653)) (node (lf 1098997070630109332) (lf 828752500516749320) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 3227913)) (node (node (lf 1187975) (lf 1026922976333217816) (lf 1187975) (lf 1187975)) (node (lf 136352328261814) (lf 8412616123096857378880) (lf 136352328261814) (lf 136352328261814)) (node (lf 1843297) (lf 720657309608706068) (lf 1843297) (lf 1843297)) (lf 3375425)) (node (node (lf 18143619768341) (lf 17046683700) (lf 18143619768341) (lf 18143619768341)) (node (lf 12953559201) (lf 1103473177297993736) (lf 12953559201) (lf 12953559201)) (node (lf 57731139051561) (lf 828752501724708890) (lf 57731139051561) (lf 57731139051561)) (lf 3359103)) (node (node (lf 12013854883) (lf 102258474123304) (lf 12013854883) (lf 12013854883)) (node (lf 57730333745161) (lf 134701583564842) (lf 57730333745161) (lf 57730333745161)) (node (lf 958565) (lf 999917876880851032) (lf 958565) (lf 958565)) (lf 5771689995))) (node (node (node (lf 13221568645) (lf 1053965467167572064) (lf 13221568645) (lf 13221568645)) (node (lf 12819226791) (lf 1008916274136809524) (lf 12819226791) (lf 12819226791)) (node (lf 53332287348821) (lf 1044936277747367944) (lf 53332287348821) (lf 53332287348821)) (lf 3195157)) (node (node (lf 2214731789) (lf 1053958868151468056) (lf 2214731789) (lf 2214731789)) (node (lf 102816351084699) (lf 1117002666804428872) (lf 102816351084699) (lf 102816351084699)) (node (lf 15101264032) (lf 8560145015501272629268) (lf 15101264032) (lf 15101264032)) (lf 3424597)) (node (node (lf 10404224882845061103626) (lf 128655343566906) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 1613893) (lf 134702523580428) (lf 1613893) (lf 1613893)) (node (lf 131407411962059) (lf 891813892027105312) (lf 131407411962059) (lf 131407411962059)) (lf 94567060045848)) (node (node (lf 94569074278532) (lf 1008908577555300392) (lf 94569074278532) (lf 94569074278532)) (node (lf 15772278987) (lf 1103500669249847366) (lf 15772278987) (lf 15772278987)) (node (lf 2089207) (lf 999917870841004112) (lf 2089207) (lf 2089207)) (lf 105562176487476))) (node (node (node (lf 1122313) (lf 13422362648) (lf 1122313) (lf 1122313)) (node (lf 12282388643) (lf 1117018059967332404) (lf 12282388643) (lf 12282388643)) (node (lf 66526963769417) (lf 999873890375827464) (lf 66526963769417) (lf 66526963769417)) (lf 3244321)) (node (node (lf 10403094675) (lf 12214255656) (lf 10403094675) (lf 10403094675)) (node (lf 69823216705591) (lf 1144030862041071700) (lf 69823216705591) (lf 69823216705591)) (node (lf 59930430971941) (lf 6051252714582900473878) (lf 59930430971941) (lf 59930430971941)) (lf 3424613)) (node (node (lf 12819112095) (lf 136352864600136) (lf 12819112095) (lf 12819112095)) (node (lf 14295801989) (lf 81372115501076) (lf 14295801989) (lf 14295801989)) (node (lf 1958063) (lf 828755800930730020) (lf 1958063) (lf 1958063)) (lf 11543085067)) (node (node (lf 57727112241189) (lf 1053958868151468072) (lf 57727112241189) (lf 57727112241189)) (node (lf 14966972619) (lf 7010429355525432049672) (lf 14966972619) (lf 14966972619)) (lf 1007675) (lf 837769595309211702)))) (node (node (node (node (lf 548883) (lf 1144016568389681163) (lf 548883) (lf 548883)) (node (lf 59926403915789) (lf 9371765739143089799212) (lf 59926403915789) (lf 59926403915789)) (node (lf 48933972254741) (lf 7305604282303086018568) (lf 48933972254741) (lf 48933972254741)) (lf 3195139)) (node (node (lf 1206973497100812292) (lf 116553870114840) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 105015642841255) (lf 1144014369366655030) (lf 105015642841255) (lf 105015642841255)) (node (lf 6510321749) (lf 828744804740546580) (lf 6510321749) (lf 6510321749)) (lf 3522869)) (node (node (lf 14228299908) (lf 136350985551916) (lf 14228299908) (lf 14228299908)) (node (lf 9371810785588483047582) (lf 9150639028225121796196) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 16577847463) (lf 999900282413105174) (lf 16577847463) (lf 16577847463)) (lf 3473785)) (node (node (lf 1008911880453079184) (lf 136355146301546) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 44535120453641) (lf 134702523777060) (lf 44535120453641) (lf 44535120453641)) (node (lf 2007267) (lf 891817192172601406) (lf 2007267) (lf 2007267)) (lf 15704580202))) (node (node (node (lf 1597603) (lf 116557292945492) (lf 1597603) (lf 1597603)) (node (lf 4228243499) (lf 900819985864507444) (lf 4228243499) (lf 4228243499)) (node (lf 52232775721031) (lf 8560027915313891016712) (lf 52232775721031) (lf 52232775721031)) (lf 3178765)) (node (node (lf 1302667) (lf 1008911876090232856) (lf 1302667) (lf 1302667)) (node (lf 16644571321) (lf 1116998268757917760) (lf 16644571321) (lf 16644571321)) (node (lf 53332690018337) (lf 6125057704176870785044) (lf 53332690018337) (lf 53332690018337)) (lf 3522881)) (node (node (lf 48930482233367) (lf 116560447045686) (lf 48930482233367) (lf 48930482233367)) (node (lf 4765294659) (lf 1103490769484300296) (lf 4765294659) (lf 4765294659)) (node (lf 15638241481) (lf 972878684917268506) (lf 15638241481) (lf 15638241481)) (lf 3473791)) (node (node (lf 8338730055520019054755) (lf 136347495333928) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 119310502109321) (lf 16443179088) (lf 119310502109321) (lf 119310502109321)) (node (lf 2007269) (lf 7969885257028256448574) (lf 2007269) (lf 2007269)) (lf 125351036780555))) (node (node (node (lf 11074183301) (lf 1144037459110920203) (lf 11074183301) (lf 11074183301)) (node (lf 1581231) (lf 116554004594740) (lf 1581231) (lf 1581231)) (node (lf 53332287348809) (lf 8560145008904202862600) (lf 53332287348809) (lf 53332287348809)) (lf 3211543)) (node (node (lf 5436088337) (lf 125351037157400) (lf 5436088337) (lf 5436088337)) (node (lf 846779546229620890) (lf 9150593976835685220424) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 1876195) (lf 891794095449096212) (lf 1876195) (lf 1876195)) (lf 3359063)) (node (node (lf 837756402512576650) (lf 116561118134336) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 117111478853827) (lf 134699570298892) (lf 117111478853827) (lf 117111478853827)) (node (lf 129207784521898) (lf 7305793446681575456800) (lf 129207784521898) (lf 129207784521898)) (lf 105562176487448)) (node (node (lf 125355869642884) (lf 1008911876090232872) (lf 125355869642884) (lf 125355869642884)) (node (lf 13557596300) (lf 134705744511056) (lf 13557596300) (lf 13557596300)) (lf 13872496543863466164312) (lf 116557561364532))) (node (node (node (lf 79791760605864921497911300) (lf 15301640216) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 29140480991253) (lf 7379535399074901999670) (lf 29140480991253) (lf 29140480991253)) (node (lf 123709622493385) (lf 8781623031379431981064) (lf 123709622493385) (lf 123709622493385)) (lf 3260711)) (node (node (lf 12013723795) (lf 704552) (lf 12013723795) (lf 12013723795)) (node (lf 140200686117051) (lf 9371954912317672259668) (lf 140200686117051) (lf 140200686117051)) (node (lf 107598678076773038304280612) (lf 7305631311597431685142) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3359083)) (node (node (lf 14966579355) (lf 125358553464916) (lf 14966579355) (lf 14966579355)) (node (lf 1630279) (lf 720658412006014998) (lf 1630279) (lf 1630279)) (node (lf 140203773485263) (lf 1044936279626416164) (lf 140203773485263) (lf 140203773485263)) (lf 12214255627)) (node (node (lf 1333122667058085896) (lf 125351037157416) (lf 1333122667058085896) (lf 1333122667058085896)) (node (lf 16040845519) (lf 666607517010395144) (lf 16040845519) (lf 16040845519)) (lf 893021) (lf 100064618528822)))) (node (node (node (node (lf 1138821) (lf 1008911878707740736) (lf 1138821) (lf 1138821)) (node (lf 1351139264859242508) (lf 8412616112101741101100) (lf 1351139264859242508) (lf 1351139264859242508)) (node (lf 102762974708232082422267924) (lf 828750301493461000) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 3326211)) (node (node (lf 11610988677) (lf 136347495333912) (lf 11610988677) (lf 11610988677)) (node (lf 7010591510958326464662) (lf 8412580091001303466042) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 69825498701911) (lf 7969669061156398088212) (lf 69825498701911) (lf 69825498701911)) (lf 3522871)) (node (node (lf 47832447000599) (lf 12885426228) (lf 47832447000599) (lf 47832447000599)) (node (lf 21475368992) (lf 134704670924888) (lf 21475368992) (lf 21475368992)) (node (lf 1108016365787955366) (lf 8191246163922941165590) (lf 1108016365787955366) (lf 1108016365787955366)) (lf 3219847)) (node (node (lf 2886000675) (lf 819749693805658152) (lf 2886000675) (lf 2886000675)) (node (lf 48933703852101) (lf 134701180911652) (lf 48933703852101) (lf 48933703852101)) (node (lf 2023635) (lf 108863999836230) (lf 2023635) (lf 2023635)) (lf 17046757502))) (node (node (node (lf 1409359877) (lf 1144030862645379156) (lf 1409359877) (lf 1409359877)) (node (lf 7449600047) (lf 900822184887795764) (lf 7449600047) (lf 7449600047)) (node (lf 47834326425623) (lf 7969741112153366380552) (lf 47834326425623) (lf 47834326425623)) (lf 3326221)) (node (node (lf 1433735) (lf 109956934729752) (lf 1433735) (lf 1433735)) (node (lf 11585104751532957843482) (lf 8265096218100487585864) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 12986944728738600517712) (lf 7305658332095684329492) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3293511)) (node (node (lf 48929945329673) (lf 128655075131446) (lf 48929945329673) (lf 48929945329673)) (node (lf 6644359235) (lf 1103509461182251016) (lf 6644359235) (lf 6644359235)) (node (lf 16712016101) (lf 7969732118148251156512) (lf 16712016101) (lf 16712016101)) (lf 9060024331)) (node (node (lf 29140078370853) (lf 900819985864507432) (lf 29140078370853) (lf 29140078370853)) (node (lf 1044945627757707400) (lf 134705745166440) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 8121147479) (lf 8560181070686570725444) (lf 8121147479) (lf 8121147479)) (lf 94567060111404))) (node (node (node (lf 73735) (lf 1144042956669141003) (lf 73735) (lf 73735)) (node (lf 1581201) (lf 1144030862041055284) (lf 1581201) (lf 1581201)) (node (lf 48934106505241) (lf 8560172030501967134728) (lf 48934106505241) (lf 48934106505241)) (lf 3408153)) (node (node (lf 10805715081) (lf 1026943867054456856) (lf 10805715081) (lf 10805715081)) (node (lf 12953559213) (lf 9371972920119112007752) (lf 12953559213) (lf 12953559213)) (node (lf 1925347) (lf 8781541973183208931348) (lf 1925347) (lf 1925347)) (lf 3318163)) (node (node (lf 4228128799) (lf 128655746220096) (lf 4228128799) (lf 4228128799)) (node (lf 125908377182403) (lf 1103469879568367636) (lf 125908377182403) (lf 125908377182403)) (node (lf 1957999) (lf 7969885240535582031904) (lf 1957999) (lf 1957999)) (lf 123154362794008)) (node (node (lf 10846892702916925472774) (lf 109956934729768) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 1695823) (lf 6124949611188743929864) (lf 1695823) (lf 1695823)) (lf 136905775325369) (lf 123154362794036))) (node (node (node (lf 109960827576454) (lf 94560953106456) (lf 109960827576454) (lf 109960827576454)) (node (lf 1387172460461588500) (lf 8412580088802280210486) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 1117015867454554312) (lf 5903633720499123699724) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 3457321)) (node (node (lf 7748434236364146507923) (lf 16643981352) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 140200686117023) (lf 9372062998708729348180) (lf 140200686117023) (lf 140200686117023)) (node (lf 128108474179749) (lf 8560009908611962896406) (lf 128108474179749) (lf 128108474179749)) (lf 3539307)) (node (node (lf 1318945) (lf 15033172054) (lf 1318945) (lf 1318945)) (node (lf 12027664488512367419398) (lf 1103509462121775126) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 1007735) (lf 1044925280483409956) (lf 1007735) (lf 1007735)) (lf 12886007872)) (node (node (lf 90067113590792198824411146) (lf 1117015860944044072) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1728595) (lf 8781316786604770230280) (lf 1728595) (lf 1728595)) (lf 69826438225983) (lf 1144014369970962486)))) (node (node (node (node (lf 1204359) (lf 954873081225707592) (lf 1204359) (lf 1204359)) (node (lf 103915460059301) (lf 9150539918246993887276) (lf 103915460059301) (lf 103915460059301)) (node (lf 119311307530389) (lf 720650712538939400) (lf 119311307530389) (lf 119311307530389)) (lf 3547567)) (node (node (lf 385055) (lf 1026920777309929496) (lf 385055) (lf 385055)) (node (lf 9076653869361651826838) (lf 8634031091878768312378) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 140202833862863) (lf 6125039689778361270292) (lf 140202833862863) (lf 140202833862863)) (lf 3473723)) (node (node (lf 100615985488019) (lf 15033172020) (lf 100615985488019) (lf 100615985488019)) (node (lf 106115691389089) (lf 666607519896076296) (lf 106115691389089) (lf 106115691389089)) (node (lf 1108016365385072806) (lf 8191327228716233981974) (lf 1108016365385072806) (lf 1108016365385072806)) (lf 3441021)) (node (node (lf 11476967587) (lf 1053936877918584872) (lf 11476967587) (lf 11476967587)) (node (lf 57729259970569) (lf 134701315129382) (lf 57729259970569) (lf 57729259970569)) (node (lf 1728691) (lf 111063023091786) (lf 1728691) (lf 1728691)) (lf 105562176487464))) (node (node (node (lf 4630683653) (lf 139647037456470) (lf 4630683653) (lf 4630683653)) (node (lf 1958063) (lf 1116994970222805044) (lf 1958063) (lf 1958063)) (node (lf 103367511432038939215151174) (lf 891813890416492552) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3260687)) (node (node (lf 1695919) (lf 1117002666804314136) (lf 1695919) (lf 1695919)) (node (lf 103916399648939) (lf 9371900862525073948744) (lf 103916399648939) (lf 103916399648939)) (node (lf 123710025179297) (lf 891813891221798932) (lf 123710025179297) (lf 123710025179297)) (lf 3244369)) (node (node (lf 1269787) (lf 109963645616186) (lf 1269787) (lf 1269787)) (node (lf 15235326147) (lf 1103466580496564236) (lf 15235326147) (lf 15235326147)) (node (lf 109412288176133265261609002) (lf 747685504442744864) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (lf 9060401163)) (node (node (lf 55528894341157) (lf 1116992771199516712) (lf 55528894341157) (lf 55528894341157)) (node (lf 1695947) (lf 1103509464806129726) (lf 1695947) (lf 1695947)) (node (lf 7986667575) (lf 1044943972181082182) (lf 7986667575) (lf 7986667575)) (lf 1026915282100977708))) (node (node (node (lf 1122439) (lf 426008) (lf 1122439) (lf 1122439)) (node (lf 3959857203) (lf 1026943867054456884) (lf 3959857203) (lf 3959857203)) (node (lf 53332287332377) (lf 8560181037701221892104) (lf 53332287332377) (lf 53332287332377)) (lf 3195163)) (node (node (lf 1812111379) (lf 1144039658134208536) (lf 1812111379) (lf 1812111379)) (node (lf 35738356244527) (lf 1008922871206690900) (lf 35738356244527) (lf 35738356244527)) (node (lf 15772442787) (lf 1071938082557263892) (lf 15772442787) (lf 15772442787)) (lf 3514795)) (node (node (lf 6375596055) (lf 13422477384) (lf 6375596055) (lf 6375596055)) (node (lf 125908377215173) (lf 134702523645972) (lf 125908377215173) (lf 125908377215173)) (node (lf 16040943823) (lf 1044923081460154400) (lf 16040943823) (lf 16040943823)) (lf 1105960)) (node (node (lf 12282290339) (lf 1144024264971190312) (lf 12282290339) (lf 12282290339)) (node (lf 6375989323) (lf 5903624711100845686792) (lf 6375989323) (lf 6375989323)) (lf 1121531563521802424) (lf 136348502523956))) (node (node (node (lf 352267) (lf 94561490010136) (lf 352267) (lf 352267)) (node (lf 65424633159703) (lf 8412616117599299239990) (lf 65424633159703) (lf 65424633159703)) (node (lf 136354476007624) (lf 6125057699778824273932) (lf 136354476007624) (lf 136354476007624)) (lf 3440941)) (node (node (lf 29138736029701) (lf 102266124582956) (lf 29138736029701) (lf 29138736029701)) (node (lf 140200551866543) (lf 1144037459110920278) (lf 140200551866543) (lf 140200551866543)) (node (lf 1099005867796758692) (lf 7969732112650693017622) (lf 1099005867796758692) (lf 1099005867796758692)) (lf 3359091)) (node (node (lf 10625756950164884619280) (lf 17046683734) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 927851487757353094) (lf 1103486373048336416) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 1007715) (lf 999900283486847014) (lf 1007715) (lf 1007715)) (lf 14228185172)) (node (node (lf 102816082649251) (lf 819749693805723692) (lf 102816082649251) (lf 102816082649251)) (node (lf 1745107) (lf 828744803935240200) (lf 1745107) (lf 1745107)) (lf 140204310388959) (lf 102260353220615))))) (node (node (node (node (node (lf 286725) (lf 1053944574500093963) (lf 286725) (lf 286725)) (node (lf 8633913991695749628042) (lf 1144008871808237612) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1744981) (lf 8191029983444245594120) (lf 1744981) (lf 1744981)) (lf 140203706269886)) (node (node (lf 1663115) (lf 1116987273641295896) (lf 1663115) (lf 1663115)) (node (lf 105015777091735) (lf 9150539923744552026166) (lf 105015777091735) (lf 105015777091735)) (node (lf 14899888282) (lf 5903633724897170210836) (lf 14899888282) (lf 14899888282)) (lf 3424565)) (node (node (lf 14228299922) (lf 123156845821996) (lf 14228299922) (lf 14228299922)) (node (lf 9371810785588751548590) (lf 1144050653250650198) (lf 9371810785588751548590) (lf 9371810785588751548590)) (node (lf 16040878247) (lf 891813891356016662) (lf 16040878247) (lf 16040878247)) (lf 3408249)) (node (node (lf 123156108132496) (lf 128658162139236) (lf 123156108132496) (lf 123156108132496)) (node (lf 40136939708425) (lf 972865488697360416) (lf 40136939708425) (lf 40136939708425)) (node (lf 679987) (lf 8191327237512327004198) (lf 679987) (lf 679987)) (lf 15033171979))) (node (node (node (lf 1597579) (lf 1117002667811340360) (lf 1597579) (lf 1597579)) (node (lf 103915460010125) (lf 9371972904725949218860) (lf 103915460010125) (lf 103915460010125)) (node (lf 9002984002601856041108) (lf 7305649318299359805448) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3260681)) (node (node (lf 1302673) (lf 1144016568389681176) (lf 1302673) (lf 1302673)) (node (lf 136352328261814) (lf 8633977051981774651456) (lf 136352328261814) (lf 136352328261814)) (node (lf 53332690051153) (lf 7969714097152671875092) (lf 53332690051153) (lf 53332690051153)) (lf 3408193)) (node (node (lf 13745439023113) (lf 102266795671606) (lf 13745439023113) (lf 13745439023113)) (node (lf 12953526433) (lf 1103475376321282056) (lf 12953526433) (lf 12953526433)) (node (lf 66527500509225) (lf 738675006653104154) (lf 66527500509225) (lf 66527500509225)) (lf 3383707)) (node (node (lf 15235080355) (lf 105557411659816) (lf 15235080355) (lf 15235080355)) (node (lf 99135754527527676485861384) (lf 134702926594110) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 958549) (lf 1044953873154637912) (lf 958549) (lf 958549)) (lf 123154362794024))) (node (node (node (lf 10000375941) (lf 1053965465221333003) (lf 10000375941) (lf 10000375941)) (node (lf 16040452263) (lf 1026930672914726964) (lf 16040452263) (lf 16040452263)) (node (lf 48934106603593) (lf 7305766411889671651336) (lf 48934106603593) (lf 48934106603593)) (lf 3227925)) (node (node (lf 5435957261) (lf 1117009263874179096) (lf 5435957261) (lf 5435957261)) (node (lf 855787295844221098) (lf 1144024264971305032) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 1859683) (lf 7305793440084505690132) (lf 1859683) (lf 1859683)) (lf 3473749)) (node (node (lf 102815008776339) (lf 136351925076026) (lf 102815008776339) (lf 102815008776339)) (node (lf 55530236715075) (lf 1103486371706159116) (lf 55530236715075) (lf 55530236715075)) (node (lf 130857656139978) (lf 972878685319921696) (lf 130857656139978) (lf 130857656139978)) (lf 9060122648)) (node (node (lf 125355869642914) (lf 1053944574500093992) (lf 125355869642914) (lf 125355869642914)) (node (lf 15772246211) (lf 1103509465343000646) (lf 15772246211) (lf 15772246211)) (node (lf 17114783927) (lf 1044953867785797712) (lf 17114783927) (lf 17114783927)) (lf 109960223064116))) (node (node (node (lf 40134926082057) (lf 14227767320) (lf 40134926082057) (lf 40134926082057)) (node (lf 12282388627) (lf 1144039658134208564) (lf 12282388627) (lf 12282388627)) (node (lf 53332287234073) (lf 1044909887320621064) (lf 53332287234073) (lf 53332287234073)) (lf 3277089)) (node (node (lf 12013707411) (lf 12885426216) (lf 12013707411) (lf 12013707411)) (node (lf 69823216705583) (lf 8412724220483030745172) (lf 69823216705583) (lf 69823216705583)) (node (lf 57731139018789) (lf 6125039690877872898070) (lf 57731139018789) (lf 57731139018789)) (lf 3457381)) (node (node (lf 14966595743) (lf 139651399532616) (lf 14966595743) (lf 14966595743)) (node (lf 15369543813) (lf 1103503964429336596) (lf 15369543813) (lf 15369543813)) (node (lf 17114718415) (lf 855785095276511268) (lf 17114718415) (lf 17114718415)) (lf 1105972)) (node (node (lf 57727112241161) (lf 1117009263874179112) (lf 57727112241161) (lf 57727112241161)) (node (lf 16040714443) (lf 7231790284410349322248) (lf 16040714443) (lf 16040714443)) (lf 1007725) (lf 864791193073483830)))) (node (node (node (node (lf 548899) (lf 900825487650652224) (lf 548899) (lf 548899)) (node (lf 1351104630041640972) (lf 7822320301741961707564) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 51132995510293) (lf 7969687068957837836296) (lf 51132995510293) (lf 51132995510293)) (lf 3227907)) (node (node (lf 1206988890263601156) (lf 5771788312) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 100617327796375) (lf 8634103147273783115830) (lf 100617327796375) (lf 100617327796375)) (node (lf 191321466445908) (lf 7231799298206673846292) (lf 191321466445908) (lf 191321466445908)) (lf 3359031)) (node (node (lf 1237015) (lf 139649520484396) (lf 1237015) (lf 1237015)) (node (lf 1581121) (lf 9371999957110039068772) (lf 1581121) (lf 1581121)) (node (lf 16040648871) (lf 882787995705966614) (lf 16040648871) (lf 16040648871)) (lf 3506553)) (node (node (lf 123158188531856) (lf 139653681234026) (lf 123158188531856) (lf 123158188531856)) (node (lf 57730333745223) (lf 101166076616740) (lf 57730333745223) (lf 57730333745223)) (node (lf 2007251) (lf 972881985465417790) (lf 2007251) (lf 2007251)) (lf 15704342539))) (node (node (node (lf 7158066364012550996100) (lf 1008922873824018516) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 7449468971) (lf 100061329932340) (lf 7449468971) (lf 7449468971)) (node (lf 52232775720983) (lf 828753600028393480) (lf 52232775720983) (lf 52232775720983)) (lf 3195149)) (node (node (lf 1433739) (lf 1026926274868150296) (lf 1433739) (lf 1433739)) (node (lf 1531963) (lf 9371972915721065496640) (lf 1531963) (lf 1531963)) (node (lf 53332689952801) (lf 828752501322055700) (lf 53332689952801) (lf 53332689952801)) (lf 3547567)) (node (node (lf 48929945346057) (lf 12214517814) (lf 48929945346057) (lf 48929945346057)) (node (lf 5570601027) (lf 134699301863432) (lf 5570601027) (lf 5570601027)) (node (lf 2040041) (lf 828752502127362080) (lf 2040041) (lf 2040041)) (lf 3506559)) (node (node (lf 1351717) (lf 139646432870440) (lf 1351717) (lf 1351717)) (node (lf 128106595131529) (lf 134704671424600) (lf 128106595131529) (lf 128106595131529)) (node (lf 2007253) (lf 972881979022901310) (lf 2007253) (lf 2007253)) (lf 136348502523944))) (node (node (node (lf 13221666949) (lf 1117018060974129252) (lf 13221666949) (lf 13221666949)) (node (lf 12953428113) (lf 1008922871206674484) (lf 12953428113) (lf 12953428113)) (node (lf 66526963769431) (lf 7305793433487435923464) (lf 66526963769431) (lf 66526963769431)) (lf 3227927)) (node (node (lf 9731940489) (lf 128649974693912) (lf 9731940489) (lf 9731940489)) (node (lf 855786745484361882) (lf 9371954905720602493000) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 15772459235) (lf 7969885233938512265236) (lf 15772459235) (lf 15772459235)) (lf 3424599)) (node (node (lf 1302559) (lf 12885606464) (lf 1302559) (lf 1302559)) (node (lf 125907571876035) (lf 1103503963892465676) (lf 125907571876035) (lf 125907571876035)) (node (lf 7315742821) (lf 882793493264105504) (lf 7315742821) (lf 7315742821)) (lf 109960223064088)) (node (node (lf 1368103) (lf 1026926274868150312) (lf 1368103) (lf 1368103)) (node (lf 1654924) (lf 1103503968992739416) (lf 1654924) (lf 1654924)) (lf 1693419988264583272) (lf 9060401204))) (node (node (node (lf 79174032212100) (lf 15704342552) (lf 79174032212100) (lf 79174032212100)) (node (lf 1387172460461703204) (lf 8264979114614571089974) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 136904298930389) (lf 8560289124092278980616) (lf 136904298930389) (lf 136904298930389)) (lf 3309863)) (node (node (lf 14161207443) (lf 15033172008) (lf 14161207443) (lf 14161207443)) (node (lf 106115691372703) (lf 9150611997831264501844) (lf 106115691372703) (lf 106115691372703)) (node (lf 107598678058756990325784612) (lf 720658409120333846) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (lf 3391851)) (node (node (lf 12819095703) (lf 128657088397396) (lf 12819095703) (lf 12819095703)) (node (lf 47833655337027) (lf 134702523662358) (lf 47833655337027) (lf 47833655337027)) (node (lf 140203773485231) (lf 1071957877390688292) (lf 140203773485231) (lf 140203773485231)) (lf 12483354682)) (node (node (lf 1333122667058069512) (lf 139646433148968) (lf 1333122667058069512) (lf 1333122667058069512)) (node (lf 1513254010252492816) (lf 7969660047360073564168) (lf 1513254010252492816) (lf 1513254010252492816)) (lf 1711434936395595868) (lf 1008906381149601846)))) (node (node (node (node (lf 1204357) (lf 1026926277217255488) (lf 1204357) (lf 1204357)) (node (lf 11611234469) (lf 8633977040986658373676) (lf 11611234469) (lf 11611234469)) (node (lf 102762974726246480931749908) (lf 7010483398720960593928) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 3350935)) (node (node (lf 774698310208405636) (lf 139646432870424) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 9076653869361651925158) (lf 9150449853951027707962) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15101321423) (lf 8191029990041315360788) (lf 15101321423) (lf 15101321423)) (lf 3359035)) (node (node (lf 84022336846697872777953286) (lf 13422362676) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 106115691421881) (lf 1103458883646619656) (lf 106115691421881) (lf 106115691421881)) (node (lf 1071984269831225510) (lf 8560181045397803286550) (lf 1071984269831225510) (lf 1071984269831225510)) (lf 3375485)) (node (node (lf 3422871587) (lf 954857684640038952) (lf 3422871587) (lf 3422871587)) (node (lf 57729796874309) (lf 1103500666968145956) (lf 57729796874309) (lf 57729796874309)) (node (lf 2023603) (lf 972886383511928902) (lf 2023603) (lf 2023603)) (lf 9060122664))) (node (node (node (lf 2483101701) (lf 123154362794070) (lf 2483101701) (lf 2483101701)) (node (lf 1433771) (lf 102260353220660) (lf 1433771) (lf 1433771)) (node (lf 65427317907527) (lf 8191102041038283653128) (lf 65427317907527) (lf 65427317907527)) (lf 3162383)) (node (node (lf 1695879) (lf 1008916274136809496) (lf 1695879) (lf 1695879)) (node (lf 11585104749883086422042) (lf 8412670170690432434248) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 12986944728738600517664) (lf 747678907372978196) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3342663)) (node (node (lf 48930482233353) (lf 136351656640566) (lf 48930482233353) (lf 48930482233353)) (node (lf 13356277955) (lf 1103512759717183496) (lf 13356277955) (lf 13356277955)) (node (lf 15638241481) (lf 8191093047033168429088) (lf 15638241481) (lf 15638241481)) (lf 100064618266635)) (node (node (lf 55528357437477) (lf 954863182198259752) (lf 55528357437477) (lf 55528357437477)) (node (lf 1044953874296258696) (lf 134706147819630) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 8121147447) (lf 972885277557784644) (lf 8121147447) (lf 8121147447)) (lf 94563771711499))) (node (node (node (lf 188423) (lf 1144050653854679160) (lf 188423) (lf 188423)) (node (lf 105564794618000) (lf 123151745466420) (lf 105564794618000) (lf 105564794618000)) (node (lf 66526426882073) (lf 891787498379329544) (lf 66526426882073) (lf 66526426882073)) (lf 3424537)) (node (node (lf 1187977) (lf 1053965465221333016) (lf 1187977) (lf 1187977)) (node (lf 105565801365676) (lf 9150639012831959007304) (lf 105565801365676) (lf 105565801365676)) (node (lf 1859779) (lf 972858889278717972) (lf 1859779) (lf 1859779)) (lf 3408225)) (node (node (lf 6375612447) (lf 136352327729216) (lf 6375612447) (lf 6375612447)) (node (lf 14295834821) (lf 1103472078591655956) (lf 14295834821) (lf 14295834821)) (node (lf 1648386740299874350) (lf 8191246169420499304480) (lf 1648386740299874350) (lf 1648386740299874350)) (lf 125353386082328)) (node (node (lf 10846928731713944436742) (lf 1008916274136809512) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 5436465223) (lf 7969624018563054534664) (lf 5436465223) (lf 5436465223)) (lf 136904835801273) (lf 125353386082356))) (node (node (node (lf 1138699) (lf 3489988632) (lf 1138699) (lf 1138699)) (node (lf 1499191) (lf 9150449851752004452406) (lf 1499191) (lf 1499191)) (node (lf 123159866671304) (lf 6051252709085342334988) (lf 123159866671304) (lf 123159866671304)) (lf 3244331)) (node (node (lf 1220629) (lf 17046683688) (lf 1220629) (lf 1220629)) (node (lf 105015911309487) (lf 1026943867054456918) (lf 105015911309487) (lf 105015911309487)) (node (lf 1099005867797004484) (lf 8781370837496880168982) (lf 1099005867797004484) (lf 1099005867797004484)) (lf 3285391)) (node (node (lf 53330676293657) (lf 15301640278) (lf 53330676293657) (lf 53330676293657)) (node (lf 12027664488512300269574) (lf 1103472079396962336) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 974947) (lf 891813892429758502) (lf 974947) (lf 974947)) (lf 12885426187)) (node (node (lf 102816082665643) (lf 1117018059967332392) (lf 102816082665643) (lf 102816082665643)) (node (lf 5839167571) (lf 5903633718300100444168) (lf 5839167571) (lf 5839167571)) (lf 14093884496544902529118) (lf 1144014369366392843)))) (node (node (node (node (lf 1335431) (lf 109960223178824) (lf 1335431) (lf 1335431)) (node (lf 95119232770189) (lf 1008900880974135340) (lf 95119232770189) (lf 95119232770189)) (node (lf 117112149942421) (lf 7969714090555602108424) (lf 117112149942421) (lf 117112149942421)) (lf 3383707)) (node (node (lf 647199) (lf 1053942375476805656) (lf 647199) (lf 647199)) (node (lf 9076653868811560468630) (lf 9371972912422530613306) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 17114587343) (lf 828750302298767380) (lf 17114587343) (lf 17114587343)) (lf 3522875)) (node (node (lf 819742003734659206) (lf 15301640244) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12953575585) (lf 1103464381204840456) (lf 12953575585) (lf 12953575585)) (node (lf 1908841) (lf 8560262110191096102934) (lf 1908841) (lf 1908841)) (lf 3473789)) (node (node (lf 12013838499) (lf 1116987273641295912) (lf 12013838499) (lf 12013838499)) (node (lf 57730333810761) (lf 1103509463195516966) (lf 57730333810761) (lf 57730333810761)) (node (lf 1108019663920054450) (lf 118759604551760) (lf 1108019663920054450) (lf 1108019663920054450)) (lf 109960223064104))) (node (node (node (lf 9463472261) (lf 139646433148939) (lf 9463472261) (lf 9463472261)) (node (lf 11745452199) (lf 1026926274868150324) (lf 11745452199) (lf 11745452199)) (node (lf 103367511432038939215151126) (lf 101164197216264) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3293455)) (node (node (lf 7600842271574581133446) (lf 1144024264971190296) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 103916399648923) (lf 1008916274136924232) (lf 103916399648923) (lf 103916399648923)) (node (lf 15101313240) (lf 101165002522644) (lf 15101313240) (lf 15101313240)) (lf 3342673)) (node (node (lf 10404224882845061103626) (lf 116560715481146) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 13624729795) (lf 1103469879031496716) (lf 13624729795) (lf 13624729795)) (node (lf 109412288176133265261412394) (lf 8191102054232423186464) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (lf 1105944)) (node (node (lf 55528894275589) (lf 1144014369366392872) (lf 55528894275589) (lf 55528894275589)) (node (lf 15772278987) (lf 134703328395332) (lf 15772278987) (lf 15772278987)) (node (lf 17114800375) (lf 8191327255104513048646) (lf 17114800375) (lf 17114800375)) (lf 1026915279751708683))) (node (node (node (lf 1237127) (lf 12214255640) (lf 1237127) (lf 1237127)) (node (lf 3557187603) (lf 1053965465221333044) (lf 3557187603) (lf 3557187603)) (node (lf 66526426865737) (lf 7969903241739952013320) (lf 66526426865737) (lf 66526426865737)) (lf 3277083)) (node (node (lf 5570207763) (lf 1144042956669141016) (lf 5570207763) (lf 5570207763)) (node (lf 69823350956091) (lf 1026937269984608340) (lf 69823350956091) (lf 69823350956091)) (node (lf 1876069) (lf 8191327227616722354196) (lf 1876069) (lf 1876069)) (lf 3539297)) (node (node (lf 6375858207) (lf 123158724870216) (lf 6375858207) (lf 6375858207)) (node (lf 117111478853765) (lf 1103486372243030036) (lf 117111478853765) (lf 117111478853765)) (node (lf 16040943791) (lf 8560289137286418513952) (lf 16040943791) (lf 16040943791)) (lf 327691)) (node (node (lf 12282355879) (lf 116554004594728) (lf 12282355879) (lf 12282355879)) (node (lf 6375989319) (lf 6051198663690790535176) (lf 6375989319) (lf 6375989319)) (lf 1121530463204868280) (lf 139647037456436))) (node (node (node (lf 614411) (lf 954857684640038936) (lf 614411) (lf 614411)) (node (lf 11437512784544503578646) (lf 9371846809433940754486) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1117015867454554312) (lf 828752500785184780) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 3457325)) (node (node (lf 46732801155093) (lf 105564659515436) (lf 46732801155093) (lf 46732801155093)) (node (lf 140200551866527) (lf 1053967664244621398) (lf 140200551866527) (lf 140200551866527)) (node (lf 15638225063) (lf 8560027923010472411158) (lf 15638225063) (lf 15638225063)) (lf 3391859)) (node (node (lf 87046201075363972919787536) (lf 125359358771296) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 1646665) (lf 1103489671583268896) (lf 1646665) (lf 1646665)) (node (lf 1007699) (lf 1044936279760633894) (lf 1007699) (lf 1007699)) (lf 14227767307)) (node (node (lf 129205167022243) (lf 94563771777068) (lf 129205167022243) (lf 129205167022243)) (node (lf 14295916739) (lf 7231799291609604079624) (lf 14295916739) (lf 14295916739)) (lf 140203773386943) (lf 102263641784378))))) (node (node (node (node (node (lf 548869) (lf 1116994971229945914) (lf 548869) (lf 548869)) (node (lf 1417261) (lf 8412535047308448284716) (lf 1417261) (lf 1417261)) (node (lf 46734814781461) (lf 8559964864919107715080) (lf 46734814781461) (lf 46734814781461)) (lf 3162371)) (node (node (lf 1155085) (lf 100059182432280) (lf 1155085) (lf 1155085)) (node (lf 101717107859607) (lf 1026920777310191670) (lf 101717107859607) (lf 101717107859607)) (node (lf 14899822746) (lf 6051207677487115059220) (lf 14899822746) (lf 14899822746)) (lf 3473717)) (node (node (lf 116558232961156) (lf 125355869110316) (lf 116558232961156) (lf 116558232961156)) (node (lf 9371810785588751548574) (lf 9150612004428334268512) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 15235342503) (lf 101165136740374) (lf 15235342503) (lf 15235342503)) (lf 3424633)) (node (node (lf 123158188531870) (lf 136354743648356) (lf 123158188531870) (lf 123158188531870)) (node (lf 48933703852103) (lf 1103503965234642976) (lf 48933703852103) (lf 48933703852103)) (node (lf 111830139851395718072385586) (lf 101166478917674) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 15301927012))) (node (node (node (lf 1335443) (lf 1144024265575612488) (lf 1335443) (lf 1335443)) (node (lf 846771849111306380) (lf 9150638997438796218412) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1098995421161226388) (lf 738665111048454152) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3293449)) (node (node (lf 1433745) (lf 954868679756480536) (lf 1433745) (lf 1433745)) (node (lf 16644513974) (lf 954868679890862144) (lf 16644513974) (lf 16644513974)) (node (lf 53332690051105) (lf 8191075026037589147668) (lf 53332690051105) (lf 53332690051105)) (lf 3440961)) (node (node (lf 48929945346069) (lf 105565330604086) (lf 48929945346069) (lf 48929945346069)) (node (lf 869299194305118368) (lf 134702523547656) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 1908965) (lf 8560027925209495666714) (lf 1908965) (lf 1908965)) (lf 3408255)) (node (node (lf 12013887651) (lf 123151745187880) (lf 12013887651) (lf 12013887651)) (node (lf 119310502125765) (lf 134703463465030) (lf 119310502125765) (lf 119310502125765)) (node (lf 958517) (lf 1071975470918910040) (lf 958517) (lf 958517)) (lf 123151745089547))) (node (node (node (lf 11074117765) (lf 1117015861950873696) (lf 11074117765) (lf 11074117765)) (node (lf 16040583343) (lf 1117002666804314164) (lf 16040583343) (lf 16040583343)) (node (lf 66526426882133) (lf 855758701360300040) (lf 66526426882133) (lf 66526426882133)) (lf 3277077)) (node (node (lf 2214731785) (lf 1144030862041055256) (lf 2214731785) (lf 2214731785)) (node (lf 855787295844221082) (lf 8412724213885960978504) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 7181475939) (lf 882786896194338836) (lf 7181475939) (lf 7181475939)) (lf 3490133)) (node (node (lf 12550660251) (lf 139650460008506) (lf 12550660251) (lf 12550660251)) (node (lf 55531042054213) (lf 1103489670241091596) (lf 55531042054213) (lf 55531042054213)) (node (lf 130857656139946) (lf 999900283084193824) (lf 130857656139946) (lf 130857656139946)) (lf 100064618266648)) (node (node (lf 125355399856260) (lf 1144016568389681192) (lf 125355399856260) (lf 125355399856260)) (node (lf 13624713357) (lf 1103512763877933126) (lf 13624713357) (lf 13624713357)) (node (lf 2023607) (lf 8560289168072744091736) (lf 2023607) (lf 2023607)) (lf 109960491499572))) (node (node (node (lf 79790579942186610048679940) (lf 704536) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 12550824099) (lf 1144042956669141044) (lf 12550824099) (lf 12550824099)) (node (lf 66526963769369) (lf 8191327221019652587528) (lf 66526963769369) (lf 66526963769369)) (lf 3162407)) (node (node (lf 14161191059) (lf 13422362664) (lf 14161191059) (lf 14161191059)) (node (lf 96114251522628260181950494) (lf 8634085149367948017748) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 59930162274341) (lf 828750302432985110) (lf 59930162274341) (lf 59930162274341)) (lf 3506533)) (node (node (lf 10671579287) (lf 14227783764) (lf 10671579287) (lf 10671579287)) (node (lf 125908377182341) (lf 1103509461987557396) (lf 125908377182341) (lf 125908377182341)) (node (lf 17114718383) (lf 891813892295540772) (lf 17114718383) (lf 17114718383)) (lf 425995)) (node (node (lf 57727112224777) (lf 1144030862041055272) (lf 57727112224777) (lf 57727112224777)) (node (lf 14966972615) (lf 7305577260705321746440) (lf 14966972615) (lf 14966972615)) (lf 1007709) (lf 900819990092513334)))) (node (node (node (node (lf 77978150488493595035746308) (lf 954868683179196480) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1351139264859291684) (lf 900814489246040108) (lf 1351139264859291684) (lf 1351139264859291684)) (node (lf 102762974726248130400632900) (lf 6051252706886319079432) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 3260675)) (node (node (lf 9731940485) (lf 123151745187864) (lf 9731940485) (lf 9731940485)) (node (lf 105015642742935) (lf 9371972910223507357750) (lf 105015642742935) (lf 105015642742935)) (node (lf 1826911) (lf 7305586274501646270484) (lf 1826911) (lf 1826911)) (lf 3408183)) (node (node (lf 47830433718291) (lf 12214255668) (lf 47830433718291) (lf 47830433718291)) (node (lf 21475369022) (lf 9372063007504822370404) (lf 21475369022) (lf 21475369022)) (node (lf 16577519783) (lf 891795194960723990) (lf 16577519783) (lf 16577519783)) (lf 3539321)) (node (node (lf 2617548835) (lf 139654620758136) (lf 2617548835) (lf 2617548835)) (node (lf 48933166964745) (lf 1103489671851704356) (lf 48933166964745) (lf 48933166964745)) (node (lf 2007219) (lf 891820490707484740) (lf 2007219) (lf 2007219)) (lf 16644104312))) (node (node (node (lf 1089541) (lf 1026937269984591883) (lf 1089541) (lf 1089541)) (node (lf 4228243495) (lf 1026920777309929524) (lf 4228243495) (lf 4228243495)) (node (lf 48934106488855) (lf 7305658325498614562824) (lf 48934106488855) (lf 48934106488855)) (lf 3244301)) (node (node (lf 1695883) (lf 1116998268757737496) (lf 1695883) (lf 1695883)) (node (lf 11585104751532957909034) (lf 9372062987713613070400) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 53332555735073) (lf 738671708118220820) (lf 53332555735073) (lf 53332555735073)) (lf 3162439)) (node (node (lf 18143619751945) (lf 123157516910646) (lf 18143619751945) (lf 18143619751945)) (node (lf 5033746499) (lf 1103500665089097736) (lf 5033746499) (lf 5033746499)) (node (lf 1908937) (lf 7305649331493499338784) (lf 1908937) (lf 1908937)) (lf 3539327)) (node (node (lf 29139809902627) (lf 837769590141796392) (lf 29139809902627) (lf 29139809902627)) (node (lf 1044953874296258756) (lf 134705074077790) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 2023543) (lf 891820483728162884) (lf 2023543) (lf 2023543)) (lf 139647037456424))) (node (node (node (lf 13221798021) (lf 1144039658738401380) (lf 13221798021) (lf 13221798021)) (node (lf 1581229) (lf 1026937269984591924) (lf 1581229) (lf 1581229)) (node (lf 53332287348761) (lf 882780299124572168) (lf 53332287348761) (lf 53332287348761)) (lf 3277079)) (node (node (lf 10805715085) (lf 136347495612440) (lf 10805715085) (lf 10805715085)) (node (lf 12953559227) (lf 8634103157169387765832) (lf 12953559227) (lf 12953559227)) (node (lf 15369789635) (lf 8191246162823429537812) (lf 15369789635) (lf 15369789635)) (lf 3490135)) (node (node (lf 2214846491) (lf 123158187999296) (lf 2214846491) (lf 2214846491)) (node (lf 14295802051) (lf 1103509461450686476) (lf 14295802051) (lf 14295802051)) (node (lf 7315742765) (lf 8560172043696106668064) (lf 7315742765) (lf 7315742765)) (lf 116557292929048)) (node (node (lf 30239724216359) (lf 1144019866924613672) (lf 30239724216359) (lf 30239724216359)) (node (lf 13557596300) (lf 5460866824533992112136) (lf 13557596300) (lf 13557596300)) (lf 1693419988264583256) (lf 5771788299))) (node (node (node (lf 900799099506311300) (lf 16643981336) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1387172460461703188) (lf 8412553067204515938358) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 136903762026697) (lf 7305577262904345001996) (lf 136903762026697) (lf 136903762026697)) (lf 3326247)) (node (node (lf 12013756563) (lf 15301640232) (lf 12013756563) (lf 12013756563)) (node (lf 140200686117047) (lf 9150639019429028773972) (lf 140200686117047) (lf 140200686117047)) (node (lf 107598678076771388835266596) (lf 7969714098252183502870) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3441003)) (node (node (lf 14966579351) (lf 136353669906516) (lf 14966579351) (lf 14966579351)) (node (lf 47834058006599) (lf 101165137092630) (lf 47834058006599) (lf 47834058006599)) (node (lf 1958121) (lf 972867685371740196) (lf 1958121) (lf 1958121)) (lf 12482723851)) (node (node (lf 1400875) (lf 1026943867054456872) (lf 1400875) (lf 1400875)) (node (lf 1513262256791076880) (lf 8191020976244990836744) (lf 1513262256791076880) (lf 1513262256791076880)) (lf 2007229) (lf 1026920777309929483)))) (node (node (node (node (lf 1335429) (lf 1116998269764829248) (lf 1335429) (lf 1335429)) (node (lf 12684992683) (lf 954857684774584364) (lf 12684992683) (lf 12684992683)) (node (lf 102762974726248130400518164) (lf 7231844327605877866504) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 3449251)) (node (node (lf 139275) (lf 954863182198259736) (lf 139275) (lf 139275)) (node (lf 9076653869361651925142) (lf 7822320309438543102010) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 17114603743) (lf 8559964871516177481748) (lf 17114603743) (lf 17114603743)) (lf 3391803)) (node (node (lf 84023517438318590189256710) (lf 14227767348) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12953575613) (lf 666607519493423112) (lf 12953575613) (lf 12953575613)) (node (lf 1108013066850189478) (lf 972859988790345750) (lf 1108013066850189478) (lf 1108013066850189478)) (lf 3391869)) (node (node (lf 6644097059) (lf 1008900880973791272) (lf 6644097059) (lf 6644097059)) (node (lf 44535120437257) (lf 1103509463061299236) (lf 44535120437257) (lf 44535120437257)) (node (lf 1859795) (lf 999907981276201030) (lf 1859795) (lf 1859795)) (lf 100064618266664))) (node (node (node (lf 1409392645) (lf 125351037157387) (lf 1409392645) (lf 1409392645)) (node (lf 1433767) (lf 1026922976333217844) (lf 1433767) (lf 1433767)) (node (lf 52232641372183) (lf 8560036922513145774088) (lf 52232641372183) (lf 52232641372183)) (lf 3211535)) (node (node (lf 1433759) (lf 1026930672914726936) (lf 1433759) (lf 1433759)) (node (lf 105016045559979) (lf 8634031099575349706824) (lf 105016045559979) (lf 105016045559979)) (node (lf 12986944728738332016672) (lf 8191102047635353419796) (lf 12986944728738332016672) (lf 12986944728738332016672)) (lf 3457353)) (node (node (lf 10330573015638421454868) (lf 139650191573046) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 13624713411) (lf 1103463281961631756) (lf 13624713411) (lf 13624713411)) (node (lf 16712016073) (lf 8560027928508030550048) (lf 16712016073) (lf 16712016073)) (lf 105562176487435)) (node (node (lf 29139809902597) (lf 1026920777309929512) (lf 29139809902597) (lf 29139809902597)) (node (lf 1044953874296242312) (lf 134702925742142) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 8523800663) (lf 1044942872669454404) (lf 8523800663) (lf 8523800663)) (lf 1008900880973791239))) (node (node (node (lf 319495) (lf 327704) (lf 319495) (lf 319495)) (node (lf 1466419) (lf 136347495612468) (lf 1466419) (lf 1466419)) (node (lf 53332287332425) (lf 7969885227341442498568) (lf 53332287332425) (lf 53332287332425)) (lf 3522841)) (node (node (lf 1319057) (lf 1117015860944044056) (lf 1319057) (lf 1319057)) (node (lf 1564735) (lf 9371999941716876279880) (lf 1564735) (lf 1564735)) (node (lf 1859747) (lf 999880487445594132) (lf 1859747) (lf 1859747)) (lf 3440993)) (node (node (lf 2080595991) (lf 139650862661696) (lf 2080595991) (lf 2080595991)) (node (lf 15369576645) (lf 738671711003901972) (lf 15369576645) (lf 15369576645)) (node (lf 1958123) (lf 8560181050895361425440) (lf 1958123) (lf 1958123)) (lf 136348502523928)) (node (node (lf 10846928735012546469894) (lf 1026930672914726952) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 6376005711) (lf 8559919828922833928200) (lf 6376005711) (lf 6376005711)) (lf 1121531563521933528) (lf 125351036878859))) (node (node (node (lf 106507) (lf 116553870016536) (lf 106507) (lf 106507)) (node (lf 30239992635415) (lf 7822320307239519846454) (lf 30239992635415) (lf 30239992635415)) (node (lf 136354476007636) (lf 7305631306099873546252) (lf 136354476007636) (lf 136354476007636)) (lf 3375405)) (node (node (lf 29138736029715) (lf 11543150636) (lf 29138736029715) (lf 29138736029715)) (node (lf 105015911309471) (lf 1053965465221333078) (lf 105015911309471) (lf 105015911309471)) (node (lf 1099005867797004452) (lf 6125057705276382412822) (lf 1099005867797004452) (lf 1099005867797004452)) (lf 3309935)) (node (node (lf 53330676293649) (lf 15704342614) (lf 53330676293649) (lf 53330676293649)) (node (lf 13490512067) (lf 1103473178908606496) (lf 13490512067) (lf 13490512067)) (node (lf 974931) (lf 101166210482214) (lf 974931) (lf 974931)) (lf 13422878792)) (node (node (lf 102815948431523) (lf 1144039658134208552) (lf 102815948431523) (lf 102815948431523)) (node (lf 5839151171) (lf 6051207670890045292552) (lf 5839151171) (lf 5839151171)) (lf 14093884496544902529086) (lf 864793392096739386)))) (node (node (node (node (lf 1597575) (lf 1008916276754251848) (lf 1597575) (lf 1597575)) (node (lf 12684992677) (lf 1116987273641639980) (lf 12684992677) (lf 12684992677)) (node (lf 119311307415701) (lf 8191075019440519381000) (lf 119311307415701) (lf 119311307415701)) (lf 3178761)) (node (node (lf 81605370723245044590002182) (lf 1116992771199516696) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 136902151184567) (lf 9371999934020294885434) (lf 136902151184567) (lf 136902151184567)) (node (lf 17114587295) (lf 7010483405318030360596) (lf 17114587295) (lf 17114587295)) (lf 3162431)) (node (node (lf 86871553228934) (lf 15704342580) (lf 86871553228934) (lf 86871553228934)) (node (lf 12953559225) (lf 1103469878763061256) (lf 12953559225) (lf 12953559225)) (node (lf 66527500738633) (lf 8560289131788860375062) (lf 66527500738633) (lf 66527500738633)) (lf 3506557)) (node (node (lf 15235063971) (lf 1144008871808172072) (lf 15235063971) (lf 15235063971)) (node (lf 48933703852041) (lf 134702523826218) (lf 48933703852041) (lf 48933703852041)) (node (lf 2007157) (lf 122058139484240) (lf 2007157) (lf 2007157)) (lf 116557292929064))) (node (node (node (lf 10000343173) (lf 1026943869403299936) (lf 10000343173) (lf 10000343173)) (node (lf 12819226795) (lf 954873077803057204) (lf 12819226795) (lf 12819226795)) (node (lf 103367511405016791359471638) (lf 972878683709308936) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 3326223)) (node (node (lf 1187857) (lf 116554004594712) (lf 1187857) (lf 1187857)) (node (lf 103916399583387) (lf 1026930672914841672) (lf 103916399583387) (lf 103916399583387)) (node (lf 15101313184) (lf 972878684514615316) (lf 15101313184) (lf 15101313184)) (lf 3375445)) (node (node (lf 1270031589404983306) (lf 123157785346106) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 14161600707) (lf 1103472078054785036) (lf 14161600707) (lf 14161600707)) (node (lf 109412288167125515646877738) (lf 855785095008075808) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 196619)) (node (node (lf 125905692565667) (lf 864793387331960872) (lf 125905692565667) (lf 125905692565667)) (node (lf 1663171) (lf 1103509465208782916) (lf 1663171) (lf 1663171)) (node (lf 2040055) (lf 8560262136579375169606) (lf 2040055) (lf 2040055)) (lf 100064618266676))) (node (node (node (lf 1368199) (lf 12482723864) (lf 1368199) (lf 1368199)) (node (lf 3959873587) (lf 1117015860944044084) (lf 3959873587) (lf 3959873587)) (node (lf 48933972287513) (lf 8560199052099731406856) (lf 48933972287513) (lf 48933972287513)) (lf 3178785)) (node (node (lf 1812127763) (lf 11543085096) (lf 1812127763) (lf 1812127763)) (node (lf 35738356211743) (lf 1053958868151484500) (lf 35738356211743) (lf 35738356211743)) (node (lf 57731139264549) (lf 8560262109091584475156) (lf 57731139264549) (lf 57731139264549)) (lf 3375461)) (node (node (lf 10805829787) (lf 125357748158536) (lf 10805829787) (lf 10805829787)) (node (lf 125907571875973) (lf 81371712847892) (lf 125907571875973) (lf 125907571875973)) (node (lf 2089199) (lf 828753601907441700) (lf 2089199) (lf 2089199)) (lf 11543085063)) (node (node (lf 819750800901554310) (lf 1008922871206674472) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 7449731143) (lf 6124985639985762959368) (lf 7449731143) (lf 7449731143)) (lf 1040507) (lf 139646432870411))) (node (node (node (lf 1155211) (lf 94563771711512) (lf 1155211) (lf 1155211)) (node (lf 11437512780695877238806) (lf 954863182332723254) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 14967005387) (lf 8560027917512914272268) (lf 14967005387) (lf 14967005387)) (lf 3522861)) (node (node (lf 46732801122309) (lf 109962706092076) (lf 46732801122309) (lf 46732801122309)) (node (lf 140200551833775) (lf 1144039658134208598) (lf 140200551833775) (lf 140200551833775)) (node (lf 16577847529) (lf 828753600967917590) (lf 16577847529) (lf 16577847529)) (lf 3424627)) (node (node (lf 123708011454623) (lf 128657893703776) (lf 123708011454623) (lf 123708011454623)) (node (lf 44535120453701) (lf 1103490771094913056) (lf 44535120453701) (lf 44535120453701)) (node (lf 1007667) (lf 972868784883367974) (lf 1007667) (lf 1007667)) (lf 1106006)) (node (node (lf 6862972516324592599178) (lf 1008900880973856812) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14295916691) (lf 7305586267904576503816) (lf 14295916691) (lf 14295916691)) (lf 140204243271902) (lf 102260353220619))))) (node (node (node (node (node (lf 286739) (lf 1144016568994218042) (lf 286739) (lf 286739)) (node (lf 24741897609229) (lf 8633895976193365557292) (lf 24741897609229) (lf 24741897609229)) (node (lf 51133264076821) (lf 6051225685288554807304) (lf 51133264076821) (lf 51133264076821)) (lf 3187075)) (node (node (lf 9887652990688889487364) (lf 109955995041816) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 135802102669463) (lf 1116992771199778870) (lf 135802102669463) (lf 135802102669463)) (node (lf 14094516378) (lf 6124994653782087483412) (lf 14094516378) (lf 14094516378)) (lf 3506485)) (node (node (lf 116558232961156) (lf 128654404042796) (lf 116558232961156) (lf 116558232961156)) (node (lf 9371810785588751483038) (lf 9371972933313251541088) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 16577847495) (lf 972878684648833046) (lf 16577847495) (lf 16577847495)) (lf 3449251)) (node (node (lf 1008911880453079184) (lf 139653278580836) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 57729796874311) (lf 1103509462792863776) (lf 57729796874311) (lf 57729796874311)) (node (lf 2023669) (lf 972878685991010346) (lf 2023669) (lf 2023669)) (lf 15301640203))) (node (node (node (lf 1597587) (lf 1144024264971190283) (lf 1597587) (lf 1597587)) (node (lf 3154468903) (lf 9372062976718496792620) (lf 3154468903) (lf 3154468903)) (node (lf 1098997070629994644) (lf 7969732104954111623176) (lf 1098997070629994644) (lf 1098997070629994644)) (lf 3326217)) (node (node (lf 1695889) (lf 105558888153112) (lf 1695889) (lf 1695889)) (node (lf 136352328261814) (lf 9150539929242110165056) (lf 136352328261814) (lf 136352328261814)) (node (lf 53332690018385) (lf 8560009907512451268628) (lf 53332690018385) (lf 53332690018385)) (lf 3506497)) (node (node (lf 18143619768329) (lf 109963377180726) (lf 18143619768329) (lf 18143619768329)) (node (lf 1597507) (lf 1103486371437723656) (lf 1597507) (lf 1597507)) (node (lf 16712016101) (lf 891813891624452122) (lf 16712016101) (lf 16712016101)) (lf 3441023)) (node (node (lf 15235113123) (lf 125351036878888) (lf 15235113123) (lf 15235113123)) (node (lf 128107668906181) (lf 108864000188486) (lf 128107668906181) (lf 128107668906181)) (node (lf 2040053) (lf 891817185193279550) (lf 2040053) (lf 2040053)) (lf 125353386082344))) (node (node (node (lf 13221601413) (lf 1144037459715145824) (lf 13221601413) (lf 13221601413)) (node (lf 1433773) (lf 1144024264971190324) (lf 1433773) (lf 1433773)) (node (lf 48934106603545) (lf 7969849198544423469064) (lf 48934106603545) (lf 48934106603545)) (lf 3162391)) (node (node (lf 5435957257) (lf 123151745466392) (lf 5435957257) (lf 5435957257)) (node (lf 855787295844155546) (lf 8634085142770878251080) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 6778806339) (lf 7453376399873705295892) (lf 6778806339) (lf 6778806339)) (lf 3539285)) (node (node (lf 12550627475) (lf 109964048269376) (lf 12550627475) (lf 12550627475)) (node (lf 13490495683) (lf 1103490769752735756) (lf 13490495683) (lf 13490495683)) (node (lf 130857655943338) (lf 8560145022098342395936) (lf 130857655943338) (lf 130857655943338)) (lf 102263641554968)) (node (node (lf 1026915284114751620) (lf 900825483422728232) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1654980) (lf 134704670638160) (lf 1654980) (lf 1654980)) (lf 2039929) (lf 116557292929076))) (node (node (node (lf 79791760533807327459983364) (lf 15033171992) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 12550824083) (lf 1144050653250650164) (lf 12550824083) (lf 12550824083)) (node (lf 66526426767385) (lf 8560262102494514708488) (lf 66526426767385) (lf 66526426767385)) (lf 3211559)) (node (node (lf 10403111059) (lf 14227767336) (lf 10403111059) (lf 10403111059)) (node (lf 106115691405495) (lf 9150593983432754987092) (lf 106115691405495) (lf 106115691405495)) (node (lf 107598678076773038304280644) (lf 7010483406417541988374) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3539301)) (node (node (lf 12819095707) (lf 123159530176596) (lf 12819095707) (lf 12819095707)) (node (lf 8412670170696942895236) (lf 1103469879702585366) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 17114718443) (lf 101166076264484) (lf 17114718443) (lf 17114718443)) (lf 12214919222)) (node (node (lf 1333122667058085924) (lf 123151745466408) (lf 1333122667058085924) (lf 1333122667058085924)) (node (lf 16040714439) (lf 7453151213295266594824) (lf 16040714439) (lf 16040714439)) (lf 958557) (lf 954863185621057590)))) (node (node (node (node (lf 1106053) (lf 105562176667712) (lf 1106053) (lf 1106053)) (node (lf 11068532857727317475340) (lf 8265042159511796252716) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 102762974726248130400632852) (lf 6125039683181291503624) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 3318163)) (node (node (lf 11611021453) (lf 125351036878872) (lf 11611021453) (lf 11611021453)) (node (lf 135802505322663) (lf 9372062982216054931510) (lf 135802505322663) (lf 135802505322663)) (node (lf 53332690001999) (lf 675621313334919188) (lf 53332690001999) (lf 53332690001999)) (lf 3424567)) (node (node (lf 47830836387863) (lf 12482723892) (lf 47830836387863) (lf 47830836387863)) (node (lf 175926223028256) (lf 9372063010803357253738) (lf 175926223028256) (lf 175926223028256)) (node (lf 1108016365787955398) (lf 7969885235038023893014) (lf 1108016365787955398) (lf 1108016365787955398)) (lf 3187075)) (node (node (lf 2885984291) (lf 94561490010152) (lf 2885984291) (lf 2885984291)) (node (lf 57729259986953) (lf 1103490771363348516) (lf 57729259986953) (lf 57729259986953)) (node (lf 2023651) (lf 107764488208452) (lf 2023651) (lf 2023651)) (lf 16643981323))) (node (node (node (lf 872488965) (lf 1117009264881107028) (lf 872488965) (lf 872488965)) (node (lf 7449468967) (lf 1116992771199516724) (lf 7449468967) (lf 7449468967)) (node (lf 52232641470535) (lf 747672310303211528) (lf 52232641470535) (lf 52232641470535)) (lf 3260685)) (node (node (lf 1302663) (lf 954873077803057176) (lf 1302663) (lf 1302663)) (node (lf 11585104751532957909018) (lf 954873077937373256) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 53332287299617) (lf 8560027921910960783380) (lf 53332287299617) (lf 53332287299617)) (lf 3227975)) (node (node (lf 48930482233365) (lf 125356540198966) (lf 48930482233365) (lf 48930482233365)) (node (lf 5570617411) (lf 1103503963624030216) (lf 5570617411) (lf 5570617411)) (node (lf 16712016073) (lf 738678305187987488) (lf 16712016073) (lf 16712016073)) (lf 9059893259)) (node (node (lf 55528894275619) (lf 864791188308672552) (lf 55528894275619) (lf 55528894275619)) (node (lf 972888033719779464) (lf 122058139721822) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 8523817079) (lf 7969885260326791331908) (lf 8523817079) (lf 8523817079)) (lf 139646432772107))) (node (node (node (lf 1105927) (lf 1144039658134208523) (lf 1105927) (lf 1105927)) (node (lf 1417361) (lf 1117009263874179124) (lf 1417361) (lf 1417361)) (node (lf 66526426882121) (lf 7969876220142187741192) (lf 66526426882121) (lf 66526426882121)) (lf 3293463)) (node (node (lf 1187981) (lf 139646433148952) (lf 1187981) (lf 1187981)) (node (lf 12685107373) (lf 9150611991234194735176) (lf 12685107373) (lf 12685107373)) (node (lf 15369789603) (lf 8560181044298291658772) (lf 15369789603) (lf 15369789603)) (lf 3342685)) (node (node (lf 2214846487) (lf 125357211287616) (lf 2214846487) (lf 2214846487)) (node (lf 15369543875) (lf 675621316220600340) (lf 15369543875) (lf 15369543875)) (node (lf 7315693613) (lf 891800692518862880) (lf 7315693613) (lf 7315693613)) (lf 9060401176)) (node (node (lf 88858040197222780681601030) (lf 954873077803057192) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1605772) (lf 6051162634893771505672) (lf 1605772) (lf 1605772)) (lf 1693419988130267224) (lf 9328836660))) (node (node (node (lf 900799099506311300) (lf 17046683672) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 11363716796102272647188) (lf 9150422830154240180278) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 136904298930377) (lf 666609716033650700) (lf 136904298930377) (lf 136904298930377)) (lf 3408169)) (node (node (lf 14161240211) (lf 15704342568) (lf 14161240211) (lf 14161240211)) (node (lf 140200686117039) (lf 9371999948313946046548) (lf 140200686117039) (lf 140200686117039)) (node (lf 107598678076773038304034852) (lf 8191075027137100775446) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (lf 3457387)) (node (node (lf 14966841503) (lf 139652204838996) (lf 14966841503) (lf 14966841503)) (node (lf 12027628456416746422278) (lf 134700241387542) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 1949928) (lf 999889283538616356) (lf 1949928) (lf 1949928)) (lf 12483387450)) (node (node (lf 58827831877675) (lf 1053965465221333032) (lf 58827831877675) (lf 58827831877675)) (node (lf 12396644407632502259728) (lf 8559955857719852957704) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 1999036) (lf 1116992772206690358)))) (node (node (node (node (lf 1597573) (lf 1144019867529101376) (lf 1597573) (lf 1597573)) (node (lf 11611234445) (lf 8412670155297269645356) (lf 11611234445) (lf 11611234445)) (node (lf 119311307530437) (lf 7305631303900850290696) (lf 119311307530437) (lf 119311307530437)) (lf 3514795)) (node (node (lf 385041) (lf 100061329932312) (lf 385041) (lf 385041)) (node (lf 9076626847213796245654) (lf 8633977048683239768122) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15101321375) (lf 6051252713483388846100) (lf 15101321375) (lf 15101321375)) (lf 3440955)) (node (node (lf 84023517546408279781031942) (lf 704564) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12953575609) (lf 1103463281693196296) (lf 12953575609) (lf 12953575609)) (node (lf 1108016365787725990) (lf 1044917583902015510) (lf 1108016365787725990) (lf 1108016365787725990)) (lf 3416479)) (node (node (lf 11208532131) (lf 1026915279751708712) (lf 11208532131) (lf 11208532131)) (node (lf 48933166948361) (lf 134702523793446) (lf 48933166948361) (lf 48933166948361)) (node (lf 1859763) (lf 1044943977549987910) (lf 1859763) (lf 1859763)) (lf 100059182333963))) (node (node (node (lf 2483200005) (lf 136348502523990) (lf 2483200005) (lf 2483200005)) (node (lf 1564847) (lf 1053944574500094004) (lf 1564847) (lf 1564847)) (node (lf 65426780905495) (lf 882806691161735176) (lf 65426780905495) (lf 65426780905495)) (lf 3244303)) (node (node (lf 1695903) (lf 1053952271081603096) (lf 1695903) (lf 1695903)) (node (lf 105016045559963) (lf 9150539933640156676168) (lf 105016045559963) (lf 105016045559963)) (node (lf 12986944727638820388896) (lf 8560036929110215540756) (lf 12986944727638820388896) (lf 12986944727638820388896)) (lf 3178833)) (node (node (lf 10330573015638421438472) (lf 105565599039546) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 14161584323) (lf 1103464381473275916) (lf 14161584323) (lf 14161584323)) (node (lf 109412288176133265261609034) (lf 7305658338692754096160) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 116557292929035)) (node (node (lf 55528894308389) (lf 1053942375476805672) (lf 55528894308389) (lf 55528894308389)) (node (lf 1663051) (lf 1103503967247908926) (lf 1663051) (lf 1663051)) (node (lf 8523800631) (lf 972886377069412422) (lf 8523800631) (lf 8523800631)) (lf 1008900880973791243))) (node (node (node (lf 581639) (lf 11543085080) (lf 581639) (lf 581639)) (node (lf 3691421747) (lf 139646433148980) (lf 3691421747) (lf 3691421747)) (node (lf 66526963769429) (lf 8191246156226359771144) (lf 66526963769429) (lf 66526963769429)) (lf 3162395)) (node (node (lf 1543675923) (lf 1144037459110920216) (lf 1543675923) (lf 1543675923)) (node (lf 35738356244535) (lf 9372062992111659581512) (lf 35738356244535) (lf 35738356244535)) (node (lf 15772442819) (lf 1044916484390387732) (lf 15772442819) (lf 15772442819)) (lf 3490145)) (node (node (lf 4228112407) (lf 116561655005256) (lf 4228112407) (lf 4228112407)) (node (lf 13490495621) (lf 1103473178103300116) (lf 13490495621) (lf 13490495621)) (node (lf 17114718443) (lf 972865486348484640) (lf 17114718443) (lf 17114718443)) (lf 139647037456408)) (node (node (lf 10846928735012479320070) (lf 1117002666804314152) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 7449747535) (lf 5534689829625983565832) (lf 7449747535) (lf 7449747535)) (lf 1121531563521933496) (lf 128651921014836))) (node (node (node (lf 221195) (lf 125351036780568) (lf 221195) (lf 221195)) (node (lf 34638307581975) (lf 8265042165009354391606) (lf 34638307581975) (lf 34638307581975)) (node (lf 136354006204616) (lf 720652911562194956) (lf 136354006204616) (lf 136354006204616)) (lf 3391789)) (node (node (lf 46732801122323) (lf 100067101294636) (lf 46732801122323) (lf 46732801122323)) (node (lf 140200551866551) (lf 1117015860944044118) (lf 140200551866551) (lf 140200551866551)) (node (lf 1099004218327990436) (lf 828752501456273430) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3482023)) (node (node (lf 10625612834976808763408) (lf 16643981398) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 13893181639) (lf 134702523744288) (lf 13893181639) (lf 13893181639)) (node (lf 974899) (lf 972878685722574886) (lf 974899) (lf 974899)) (lf 14227767303)) (node (node (lf 129205167038635) (lf 1144042956669141032) (lf 129205167038635) (lf 129205167038635)) (node (lf 5839151123) (lf 6124994647185017716744) (lf 5839151123) (lf 5839151123)) (lf 14093884496544902398014) (lf 900822189115768890)))) (node (node (node (node (lf 1204363) (lf 1026930675263766600) (lf 1204363) (lf 1204363)) (node (lf 11611185293) (lf 8412724198492798189612) (lf 11611185293) (lf 11611185293)) (node (lf 1098997070630109380) (lf 8560009900915381501960) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 3211529)) (node (node (lf 1187979) (lf 900822184887795736) (lf 1187979) (lf 1187979)) (node (lf 12886417590) (lf 9372062984415078187066) (lf 12886417590) (lf 12886417590)) (node (lf 1144037465621381278) (lf 7305631310497920057364) (lf 1144037465621381278) (lf 1144037465621381278)) (lf 3350935)) (node (node (lf 819742003734659206) (lf 16643981364) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 106115557171361) (lf 1103472077786349576) (lf 106115557171361) (lf 106115557171361)) (node (lf 66527500738601) (lf 6125057707475405668378) (lf 66527500738601) (lf 66527500738601)) (lf 3539325)) (node (node (lf 11476983971) (lf 100059182432296) (lf 11476983971) (lf 11476983971)) (node (lf 57729796874249) (lf 1103490771766001706) (lf 57729796874249) (lf 57729796874249)) (node (lf 991349) (lf 127555697705040) (lf 991349) (lf 991349)) (lf 9060401192))) (node (node (node (lf 11074084997) (lf 1026943867054456843) (lf 11074084997) (lf 11074084997)) (node (lf 16040452267) (lf 109956934729780) (lf 16040452267) (lf 16040452267)) (node (lf 1777753) (lf 999900281473581064) (lf 1777753) (lf 1777753)) (lf 3178773)) (node (node (lf 1140957193) (lf 1026937269984591896) (lf 1140957193) (lf 1140957193)) (node (lf 105015911211163) (lf 1053952271081717832) (lf 105015911211163) (lf 105015911211163)) (node (lf 123709958062240) (lf 855765298430066708) (lf 123709958062240) (lf 123709958062240)) (lf 3391829)) (node (node (lf 1270046982567772170) (lf 125356808634426) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 15235342531) (lf 1103473177566429196) (lf 15235342531) (lf 15235342531)) (node (lf 109412288176132714901618730) (lf 882806692772347936) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (lf 9060024344)) (node (node (lf 125905692565637) (lf 954865381221548072) (lf 125905692565637) (lf 125905692565637)) (node (lf 1925323) (lf 134703462613062) (lf 1925323) (lf 1925323)) (node (lf 16712130743) (lf 8560289158177139441734) (lf 16712130743) (lf 16712130743)) (lf 102258474123275))) (node (node (node (lf 1630343) (lf 12885426200) (lf 1630343) (lf 1630343)) (node (lf 12550856883) (lf 1144037459110920244) (lf 12550856883) (lf 12550856883)) (node (lf 66526426865689) (lf 972852292208951304) (lf 66526426865689) (lf 66526426865689)) (lf 3211553)) (node (node (lf 10134659219) (lf 426024) (lf 10134659219) (lf 10134659219)) (node (lf 69823350956087) (lf 1117009263874195540) (lf 69823350956087) (lf 69823350956087)) (node (lf 59930430971973) (lf 8560289130689348747284) (lf 59930430971973) (lf 59930430971973)) (lf 3391845)) (node (node (lf 10805829783) (lf 128656283091016) (lf 10805829783) (lf 10805829783)) (node (lf 15369674949) (lf 134700107169812) (lf 15369674949) (lf 15369674949)) (node (lf 1958095) (lf 747687703466000420) (lf 1958095) (lf 1958095)) (lf 11543830572)) (node (node (lf 22542605918217) (lf 1026937269984591912) (lf 22542605918217) (lf 22542605918217)) (node (lf 13893198023) (lf 828743704423596040) (lf 13893198023) (lf 13893198023)) (lf 1007723) (lf 139647305891892))) (node (node (node (lf 1269899) (lf 1026915279751708696) (lf 1269899) (lf 1269899)) (node (lf 101717107957927) (lf 8265096208204882935862) (lf 101717107957927) (lf 101717107957927)) (node (lf 14966939803) (lf 101164465651724) (lf 14966939803) (lf 14966939803)) (lf 3375413)) (node (node (lf 10182981044251920580612) (lf 116559775957036) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 140200551833759) (lf 1117021358502264918) (lf 140200551833759) (lf 140200551833759)) (node (lf 15637995687) (lf 8191102048734865047574) (lf 15637995687) (lf 15637995687)) (lf 3252619)) (node (node (lf 123708011454609) (lf 136354475212896) (lf 123708011454609) (lf 123708011454609)) (node (lf 48933166964805) (lf 134700912476192) (lf 48933166964805) (lf 48933166964805)) (node (lf 811091) (lf 999890383050244134) (lf 811091) (lf 811091)) (lf 704523)) (node (node (lf 8633859947400709554314) (lf 1026915279751774252) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1728707) (lf 675614716265152520) (lf 1728707) (lf 1728707)) (lf 140204243271870) (lf 1008908580172857402))))))
set_option maxRecDepth 524288 in
private def p22903 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1c8c2c2469f8e461ba2245c69f09151aee34f86ba8cc71bcc33146098e2218222f5c71f0bd51c5638e85ea8df31c542f546cf8e3617aa308c7190bd5161637c858489171b3c245400d8c220032306c60d0019182e305800c8c13182400646058c0a0032358c0c500a21ac272ec0dd00a6397209dc14d027539ae2d28e6a8bef17742fb4e1d8b7a385a706c0811c190866040821889eb16a427a41dd80ba0772101c081040507f604081fc83ff02040ff4201810208022eac5a70ba910862d58420823f016c08f407180b201c2049c07d0125047602d811c89f316a427c44f78b5213da213c5ab084d108e2d58422883f16ac20f44258b561092037c05900dd175e2d385d6829301fc0a443df8b7a387219dc33b07bd00fe01f8de480db010403646b18d62019209dc07701b204ea75bc4d7005519ee37b867a9d6b39dc51b411b80b6057c08d4eb38d6e0fb2758c043020137ee6fd849e9d5f155c3014ead8c52195e38786569d57035c09081129ccb057c05d4de1870e399231cc0811bc1027631c809c80d700ec02c806a9baf00fc702411b8236004c6eb4ea98176007c08e46458de61912356c6ad0c393a9e35586a906213a9603e808307953a8e040823301753a8612780ba9cc719a41e546f586460602368c09d1cc6045231dc05d046a02ea000c2770001154e04e863b0da21bd42a944ff89fe15ba31bc63701393a7e06783ce8c27184c04346378c6e18840344e55883a11ea319c63301391bee38b86fb0b0926b616d89ac8cd701440ef803300c9193e33081788c4b00bc043400789560fba000c05100021b4433581cf000e000c72a400180a2189432780008c6b003404e86350c113a7606f8e9b80b605b408e4e9980b6057c08e46b38d3e1aca309c61301393a5e0cc81c09d2b0c8c1544e93847215ba748ce7b06213a3e06782528d631ac40bb4e8d80a202fc04380671d1718843164e4780ba391a0f8c07903e139c62cf8e709d13157c2b74e8785b60c3234ac7170d29380e02c803d1c053a1612681c09d07174c1544e818d761a7c3184e7f8092040273ec0cf043e094a334c07d019e087c3344e7b8e0a1a92303c6070d7539e648e8e7790d603ec4b54e758b9639ce2f587030e2e1c52338c6f70ce1185e30b86c49c8f08d47234e718b5e172a737c5510a211c1638387049cdb18ec04e46bf8e2e1afa718c5a504b209b2349ce310d2517de2da84910bed39ae12c826a9cd3097417082ae819b033473047218e461c8471d4e4f8b3e096415786930e461c042e5460f8196183a724c0a301523922358c6610c431bfc310411780a6027473181168ccb1c8c349462b8e2218aa30dc61b0bed18f62c28e4f0db9184e319870f0c51183e03e803b0125181e04e86130c790016332866b0c0e183c30e86b10009399e31b809c800b00140344e65813a0dbc31b86af8dfe1aba000c0650002044a6fccdf90139192e37f864a9cc7192c37f86369bf318e46fc8112800b00141b74e6180fa3922323c70f0c8d392e0298033018a049c032809d1c96187232dc6f30cb5397e356865c9ca339443324e5d82aa044a72dc70f0cc9196638886588d5b1c3c35646358e2218d272cc65d02f1395e051825280d7032c0354669808a024a326c64d0de619a272ac11300ca394e3238e518e1e1872320c7110c81393e39186f88dd7183c33541c98e2e1baa0e1c1c3002a0722726c3a91bc9392e38786329c93010c0494e47832e0772722c41d0209390e292856e9c8316bc2fa8dd50b9138fe00b80290381186e390861b0e271c4c2f54dd781a201aa182c5af1bad0c0e18280b5060538862ae85fe8d2316ac1a9841e8c33186434841a39c421a4a0d0c1a10346166a70bc5a708da385a30bc6170e1538f62d585ee9c7716bc7124e398e061a0638b86808c2b1c1430a86a5061938de0b783070172127a2ecc5bf0b4e0a742ec4e358dae185c353830e9c3b169c70e4e33833a00aa718c61b0d4138be2db85f69c5b05cc187468b8e461a2a715c5350add38a62588e278d7e1c5c3694e258bba17da711c7211c431c8c33f4df584da1a0e2f58df50d0517362cf85cc9c3f044413d46fd8dfa1612360c7070d81387629585d49c3703541294e198b4e385e29a85d49c2b1854347827a9c271af4364c7230d91384638386828493094412480ba9c1f16e422681110875383611d81fe9c170efc1e34e098e0a1c1c36a44f38b5213ca703c5a308860fcc2064219833208640fe4e0580b2380e069806a9c03380462f838718a938061cd8c630716314a6ffc2cf05911a76387869c9bfb0b442f74dfb814e02dc0c1439b87360e1462c437980be0de26fcc6f30c9937de2f586e11beb1c1c38c419d833606742cd43df80be0f7c1bc4df38ba611ea6f8c15f030137be2b782391bdb0fa405d4deb99b6324c2168ccc9bd30164035406d81a201641d4806c831702840578186830b062c05181848bb7169c2ed4de78b4e16ec2ec4de580b2034c03743ab80b20eac0374de38bd60c3438a87170d45378611f82009bbf167c2e584e91bbb1c0c36fc7170dbd376e10685eb0cf61bdc38d4dd98b1617ba6ebc5cb0bea37563808dd38e461c826e8c59f0b62114c2e64dcf8b3e148c23085ce9b9b167c2d985cc9b970fec1fe802a9b93167c2e6857704d5371e2f0825d05ae0ab22e4c59f0b91) (ReplayFast.packedGroup 6 0xedc29b4fd5923621a407d89689fa71d8c07d87788f4f3f4c3d381b10fa53f4e0dc81b30f253aa602d8ea89fa30b342f74fcf8aba17042fe46c3807a3792137c34504de10442bf858309da3e7c136426f8d861b1c371868904dd3f361a28fcb898a139a7e4c5c305da18027e3c1611eb13f162d785c8880b15fc20284ec8433132c75e82190a853f0e1df83cc9f8313247974fbf8dba1a7c29b434b86960d740154fbd8a9e06cc1084fbb85be0c3a760c08301023b02341c5a50d053ee601786129f6f1844708826a9f6b1af4364843a9f670b54710c5c11c413ec624485a31ee309741708f709f5f06cc2774fad8b7a175a720ce4109653eae362840c9f5303ec7d3c26d1f4b1a2438685cc9f4701f40088081004207141124fa188d2107a7cfc6e30d093e7612b826c9f37167c17083049f330c7c2f746838d0639aa7cbc5a90bdd3e5638186811cd53e4e26284e89f0f020c03f8f869f2316e470f4f8f87e6111c2074f8d881e3e2e1368f898d121b1a7c3c3f9090d3e16008802103813e0e1128f81802200840e24f039e0614e27bfc08301023b227b8c5e11ee13df62d98f7c9c2b385439346198c3209ea7bac6891ee93df613d85cd0c3318643864e8b805e019c74586249ef7185c2074f159e2a18427bccf3708193dde2cf85c90e061b7c355857909d13dd638685ca9ee715cc2bf84389ee315340f787130cca0ab27b7c1a5034e166a302c055031a18127b6c0d50646094a1ecc07b07b218ca7b5c167057e05227b4c0d502c202ea7b3c0d502c602ea109c233042606640fe4f659a8236240b0823706360c02390c7210e013d8e6ee85ca9ec313142764f5f8b3e39cc6e64f5d809204120a0c15501ba05027adc23704a5390636b8714807300e47204f59810208f405d4f578c12187a368c0530da13d5627881c49ea701340154f5189a63d3e2e2859a8dab122425886d30daa1afc3828415081e0e042ba85c89e9b38443524f4b85ce097c1614eef85aa3bba7a4c3f30882103a7a3c6d70e55042607081488207042400981029e8b0d4c2134f438b2a13ca7a0c3f90d213cfe1fc841e843308fc10c4f3d8db21bb2137c26f1e7716042764f3984ae1a241354f378d8a1c5279ac3f908413cce2a58ef29e630fe421242b185b60ac2797c53309e53cb61fc835f08493cae1ac84269e531b3c374853c8ceb1a7c33a4f2786be13da792c6971c2238c2791c4cb0a853c861df84809e3f0d0420f4f1d899e00aa78dc5af0b9a1c046e98f198be63c5e2a8856e9e2b1b042074f138b5e1732788c173096d3c3e1fc84809d43091c7504f0d859e17ba2b2c56501753c2e73d830e9e1319f41074f07856e17ba782c4451de13c0e37486ce9e030b541874eff8bd615c42e64efd899613d277dce730b913be60fb82c29def155c2ff4ef584b20aca779c07b00f23bb2778ce730b993bbe0b883249ddb131429e4eeb80260702774c333074a0de2773c04903891ab61b786ad00d13b9626885429dc7059407381488757034c02083aa838f166c0ce802b099a071a770c15704ee044a76fc0e11dbb05740a440ef829203bc2404edb9d86024a75bc4d91d6d141e28085070b353b6606a81809daf11bc154433f867e0cf42cd4321864217ba76ac5630bf93b4e11b80d50636094a728c18d0cd639440e74e61819e3982768c05b02d602ea767c31d0bdd3b361ce80670c4e1aec1f74e598c8e3962765c4cb09e53b262ab85469d8f08e41294e6580b63992762c0b503013b0e11085ee9bdb05bc6f64ec189a215222acc55901753afe0bc80890c56197a6f6c2451bd93af626585488c83190407f4ebb86663ae61f283789d5718b40444e8d84d61a04351830c8c9b19340eb4e69844617ba72ec5d308ed393e2d385ee9c9718cc72c4e41881203fa306c6450c191ace359836e9c5f17ec12283089c0337dc276472389e20d9a38fc33306cd1c762f5871b8d520c3a19bc339066e166a38cc7150dae12c238bc0df02391c460938e5c85330dec23c42918522164c14c461380ea184a30dc5dd0c351c3e2d98e4e800b015c0024707829e392a003c3d5000d1bfe03a8e8c860b177418246fd8a36380237cc14f1d55189603a86248def178473446f38bba3902377c5dd1c5d0e6e1ce839a80d30144034406580a20192033c05100cd14fe2ef853e8a77177c29d453d8bbe14f229cc5df0a7114de2ef853689d7168427544ed8b4213b20e7c055039d022e03a808a827b01dc09e414180ee05021b7c05706dd021e03a808686e7015c1b9437180ae0dc20e9c05503a5075e02a81d683a301540e841d580aa075208ac0530229044e0298112811301d4044426f8b4a09ba136c5a504d909c62d282708823168c20844158b461052209c5a30825103e2d1840e84d7169413545cb8b3e172a2f9c5dd0be50ab62f082ac8567178415942b18bc20ac2157c5e1055d173e2cf85ce881b168c20645f58bba17d209fc077027d13be2d084ee89cf168427344e98b4213a2370c7070df91b2e38386ca8d1f1c1c34746538e0e194a36cc7070dc11aae38b86f88cef1c5c33b460b8dfe182a321c6ff0c8518ce38786328c0b1c3c30246a98d561aa234dc6ab0d351a2635586888cfb1aac33e46558d56195236bc6d90dad1b3636c86cc8d8b1b6436246e98dee1bba35ac6f70d691b8e37b86e28b0b)) (q (ReplayFast.packedGroup 6 0x17402d8cef19e233a4671849f03c60f4c002800318660742001c00b00061ab20eac7b9181e031c5fb80af0a5e028439d818907be02cc02f805d00b6304c6778cf119d2338c24f81e307a600140ea8c33845e08b467985fb19cd304e02e805b0032003c6af812d08da041464a8c8703c6401a607cbf7015e14bc050873b03120f7c02d80590032003c6078bf31abe11b40828c56981f02bc29780a10e76062402f805d00b230cc1398111101e20cc686900f181e402c13b9013182530ce057852f014206240598059186630748058fed093d30ce5fb80af0a5e028439d818907be00640078d5f1ff211b42df8105103e3fb46194bf7815e14bc050873b03121ee4059805f00ba016c5fb900b093e33d46358d0d19f604447fc85150a2e165c2fd829a99f7017c02d8059180a0e1c5fe4cf580be016c1cf83891a26049c6aa4c6b80be016460f8387182d30de2dd85d68a5f14bc2d38ece8a5f1e4c1ef852f08da1d2c2958c6a8a5f14bc7d64c2f8a9e3eba297c52f0f261ee429a805f003a003c3a58389072a14c41b38d8c8a5f14bc3c9874b00b200740078c2f202e30da617c7b900be01641be8c3897c7017c5f18389072a330a5f1c05f00b22f941be8be2903f016c02c8fe48f2714ac3c9479587120e546c6479387be00640078c23103e11b47d681050f261e54617805d00b633d4643812d0646338a67ac12702460c8c64c4c2f80ba016400c800f020a3f4c5ee479598460f7c40f846d1f5a1e4c2e88795185e1e4c0f08019001e041402c801b1fa6384c5ed4c579fa62f5a617c05b00b230bc60247958032003c082805b03c630bc64a8323025a33c23c9c7a30f2a1e7c3c9879c985f00640078105185e017402c8cb7024630d2617cff30032003c082805900363fac0e28c2f0246077c6574c238b7e0a742eb481f87be1ee440f8c6b00b6308c1c48059070e30141be8c510ba200740078feb06ce1074617cbef02420c8c60f4c2380be017402c8c57185a316467a81e1185e308a67ac05900be016c7f88bfc98af017c02d839f00c63ff46894bf780be01645fb8dbf073e315a635c7b900b2175c805900517ef0e241c38c6a903f1f9402d80591ff601743cd881f19fa34045fb81e5185e33d240fc7c300b60164007801b0f3616f47f5881f038a06dc67d81e317e9407629a874aa037017c02d83891a1e049c6a8501987e61032746c2571d19405e2988366a02b3e7c13550139c5e145a808d011202620cc231881aa0271134228881ca0231d443a584490e9d402e05980af2015319602f805b00b23194601842d18ad403e05780a100b205cc0c48c1c8f731ee41ef500d8b7a3862805c5bb093d309661e812917f11ee605980af184a127c3dc4fe59b3a3f945ef805b00b240260908bf89fcb016c6ce8059182136766ce8127025a32226cecc9b024633926adc05f193e329c64c8fe49aa72ffc0908be89a230064007810499ff048c68247b98e7636746a985d30032003c66f87b9020234723dcc05d00b61ee46888cfe8f73017c3dc4d538e76016c66f8d531a12049c6a24d5380b230fa3dcc1270f72356c6a98fe5871e1e6a68ec05b00b2300c8058c1c9a23017c02d8d1d1a220e3c0f1879a9b3b1cec61280b3015e0284236849f1b3a3f94619900906460622619c0af0166127c00c800f020a016c02c8c331806402e0908bec9867016c619812d1925402602d8059183a30cc67750078f4605cc3cc4fe5815e3094059849f1b3a3eb266fc0af0142060a3c9c793196b12247f24c33986602bc0508019001e048c0938cb5031204146524cb58032003c14e8ff3020a078c66f4c3380ba016c02c8019001e30cc67f8123020a32d26cec5d31b39401602f8d94a0070c34800c6a90e593fe63f581730fc5357e40e874b02e6202a69dc127025a323a686c83302e6203a612cff90ba6017c02d8d3b1abe0a74612879b20023fcc686838f1a2d400602d80591fe62ffa7ffcfeb06cd3ff614e8ff2984b3fe42e98c249ff7044440d4c258b76003c00d8c251c273fac0e24d5f8eb2357c3b88e130e7538a67f587529c2705cc3c04d5f815e02840c48e129a773fe42e9843f08da357a3dcc05d00b234ec60e81e31ab51ec67e9873a8f4f1e9c3d881b1036e1ee264cc05d00b2329c64c81e317b1360602e805b05ee097c14d4d5f815e028402f80590032003c1d883411abe0a740c481051b02384c7148e858e9a20ac0b9880c9c53016c02c8e290fa23a143a84e2989123fec3a783f31c5210327fdc05b00b205cc3e08e8581f6323c0938be89c27017402c8c191a72078c6ac4d818032003c08280af0142062439f87a30f3a1e643c9817301f632826afc3411abe1e7c3d1879d0f2a3fcc2dc848907e610ec709840c9abf3094617c00f00363a1414f4c2580ba01646c08c2f1abe078c6124c2f80ba01640f081e5185d360602e805918c636040ef8d709ff316ec7fbc52b0bad3fd602f805b00b2340c61c81271a813fce39f8ff18f3e04443ca4fef835606dc27c881e9fdb017c02e855d0a2d3fae02f805d1fd3132428a4fe7801e006c0e24fe587e63f8c7098e0e9fc703ec7a44fe1859e0b12037c165023900ee01d806e9c9b01047264fdf8b8617fa0d0c1a103b9032e11381d680df032c0374fdd9e16173a7edc6cf0dd214da7ecc11d05353d2e1668f4a9faf) (q (ReplayFast.packedGroup 6 0x1640eb819300b62f5c0ac80af0142013c13c80c90dea2f621ecc0090712212c1c380590e72000402d8bd7086a0f6c58c805917de064c2e9805b17ae05640278b5d17b203241f686b707b218cc5f38075078a2f325aec43f02e21d3c41b81370caa1c342e74b198e720074007837b06ce212c004838700b20e245f785d3068210fc00080af014212842558bd917ee0622004c00100be00246648b19094212ac66f8c9e9633017c02c8be5073e333c5ae805b191a05641ea80c7009e2c6413c4b5d80ba017c658822f0ada334258cc05f00ea01ec63683c5198d00260048738962b1a24138484b8e72212c0048cba9097212c02c8739071200245ef484b8e72017c0048cb88f7316c42e647ab8b9638e4136479f965a17ba39ccc5700be1ce43cf8ccb073a33223cfc38d0712334a39cc05f00b21eac5f24731886a1e7a1b9c05f06e61bce379838d0712366a379cd93073a3642375c05f00b2198c37e86eb070a318a331c38d0cc51bae02f80590dfa319a331c389071e370a1facf9f09dd0e860ef8e5086e7017c02c8c39187a0e1461d432f8b76175214cc01d001e16ac2d4836684f318cc75942758b863602000cc57000106567d28e30813b35241c48d4a801310746884005800a0e741cf8dbc800b36dc1d08db880030024002805f00b22f9400081948013001402f805917ca33241cf839d072a031c5f1837b00b2017c5f2805b191a333466584b9193e049c6678cb90ba60174658875508ee1cbc027835f0e9e1d4c2d885c90e061c0436f86c91ee610e427583f507ee00cc0c68f570cd500160028389071e335c002800100120e0c1c4809d198906563a880630f45027604e8cf51959027602e8cb303be1e8a004c005071a0e3c1c4800100b6335465d8cd30ba612e465080c51a762d745b0805d196632ec02d8c8f009e1d3c3978755086210dc1b685c90e02045c04e822f045a336465f86f30e61001602c8bed00020dec0028003202211e45f5400580b201745ee805b17ae2f7c02787b917b2053c6808beb17d22f8c00283d3070e0df406485d3001210c421b8195032602740ebc07500f62f341e28be68327016402e8bdd045e15b45f8409d829e027473686630dd6064a0cac05917d62f7c2e98b1900ba2f7458a818d032a045c5ed86dd0e0213c427585c91095064e0a781d704e60444153830b02f5045e0ca81930b09002602c8b1900ba2f7402d8bd7162a013c39c883704ea09e411682771cce045c357800906e509e602c8bf1162a0a6213ac22f1cce1abc1b9800906620cbc08b827904ea35b62e485850e0134060948be1885a1d3a3dcc4b90f572fac1c28be885332f8418285fb1071000602c84a10002000c3d58c5705322faa3d5c4a11b7d1e761c08c4c8e0f13142a584e88dab1d542e685cf0b5a146c28e8e288d63132427a45178bde0c7415440018f72145c28d87070c2e006c3ce838d0f561b542e787030e161c3434086d70d5212d400081ab1c4e09c479f87c68003017468080c500ba016c68a8d7d1ada049c0a780330d620c3411680008f571e741c683830a2e1c1c30b800300ba006c6d987ab1c4f13c477347ab8f5634066b681df1af91e760018d010c2e389a28bc7070c2e000c7428e550f3a340428b479d871a1e746e24e559d0a0dec0018e551f5a0e0c6da4fad80be36e2742c37b00060e841c784790a2f02cc057805f0a2e36ea713c05f1b6d1cc62fd87568e0f185c3838731071e335a709c68104e11e7605980af0a2d1cc638380b3015e017c666851799ce127a289c5170b1e144a383c61700be332430b8383071a33143ce835f0e0e3f9c656470780ba32cc02d8c8f0a36000c0ef87310f56173c2b6870b19b21b5c1ee822f0e0e12d23cec38d06f60e0c662805d1966000c3918cad03be1e726dfc0031a01343e6c883831b1d1c8e00e800f0e451e763d586d50f3933d62788fe68c2f36fc67a8395073e0e743cd837b0006017c02d84791a1e332c0918f350eaa1d3c3a685cf0912185c7034dbf815e02840c180f319ea0e7c1ce879b06f6000c23c901b0eaa1d3c2d885cf0e061c0434086c90e8609b42c184389b1b017c02d8ce90246327a6afc5af0be5356e0ef873e9a270efc2a14d0d8442094a67ac00319ea34062308449106d33d602f879b00b21ee462a4cf3863206223cdc0030f3601641c38389070a0a646334ce78b823fb23cdc37d07120e141bd805919ce1e6c6274ce7803a003c1bd8ce70a4a0d9a673c7b91e6a315e00c800f020130ce3818c138d0209aa607c1b71cd52fde2d585ef05a21e343b1875f0b9e0d7c38187850dbe06e42a784ee8f730dec3cdc00308f114be05780a10312207a001c52b0005001602f805917de0e1c5f24003815e14bc050873b03120f7c5fb8c0f0006049c091800508da202c3e18d5b083a1e6c7f782710d5b1a040eac6a306210016001873b000a303c0918127015e14bc050818907be10fc02f80590032003c23983b106820754356810519321e72356c3f308221afc369800a83ab0064007810519321e8a005c48909650016607873b0006048c0938bf707be10fc02f8059103620cc23683b110520d0424484b31c4e1052001cc0f17ee02bc29780a10e7606241ef843f0f72017c02c81d50006357c096846d07623a141a08d0d0b720fcc7da84108007031c05980af00be) (ReplayFast.packedGroup 6 0x8bc0c3417980b2048c60c401d813a0504000832d003a0dec14c81230bde016418f8c18803b073409d8179003a11ac302401d828207340bc85d106f600740078ffe865b07341bd832d094211e419684a10002048409d86058dea000a196c001024207340a0837b003a003c3a8832d0ba211ac7ff432d800204840bcc37b039a1d5423b81cd087e04ec02f805d0e9e0d7c21a84370ea6144c28e85510b921c046e985f319ce1d5a0a7c5f31baa173204ec37b000205e40908bfb0192053c09d838707120a640a080b100b205ec04e8bd5078a31741968ecf006e39f4614432d82760cb402c8389070e017461a80010242053c0648bfb02f62f5439783d301ae05040588ecf1cfa30a43028eb282f700d475f409d800205e409081cd0282174c3aa837b17f61cbc064814f02760e1c1c48299087e035c027874f06d610dc2e487090e1a19c4354862b0c8200dc3218605013a1974116830d02f5190e02e80590d6e2f42320c0590d6e2f3a315c1ab03d61cfa0bcc1cd027605041c4837b053205e466f8c6b03a3174c28b4179839a04ec0a0817908d60dec14c851682f30dec72e837b05320e2405780a102f231aa0c6c6150b9d0276064814f07a602746fc817b04ee0c3204ec6610cba192c319836d022902661bd838307120dcc1c7803101ae017c02e804f013a34e46ac86b718ee01d405f8cf51a5e063404c866b06d63d5a04cc18d03be02fc335861d0c8e396c08a809903a10dce14c8bba839b00040e681230e750c060018754845f190432441cd8002073409d812517c107361b981cd00b2306c62f8bfb09821d420e6c373028204ec00080590dd6317c1be83d3189e08bc180862b0c86055c0e68c468c87035c02c804f1bf201d403d8bd3078a316a315c059165a030c35b8bd2839b01640aa8c0b0cbe0732180c05902820c8c02e8c31016202bc1398277188e0c040a083230162028412982cf039908be02e8059186208bc2b68c688c2f1b5c35343738002050402c812118362cb47cc8059000204845f68c1a839b01643cf4141800201640a081cd06e6048c0928c3c86e7073409d805b00b22fe41c68d06839b00040a080590276016c0e68bf9071233fa0e6c00101e6050440f813b06f602bc050805902461df421a8c3f097206243c98478828301640a0805b17f204ec37a81cd0282016409d8c3b06e630fc25c879a8437165c28c41cd8282016461d813b07a6000402d8bf9009e3044397814f01922fec10d864b0df2392c02c805d1856073439f421b80b2016c5fc814f0c9d05060a080bf02760e24050800f17523b6c63f414182760e3c1c4805f00ba05046878d751b3e19ac67a8d668283187c0a0821b000204ec1c4862b00620f140448c7e8437000409d838900b6341406b805d1aea187c30e8031009e366403d832d0c0a2fdc6b38d8504360f2a0c3c159086a04520a0c13b07060e246c7413b80be04ec39181410f2a36420a0c13b00be1c8c0a08d97073e36420a0c00100b6017c3918d030276048c02e8d73001e006c6c880c7028218743358f551ac90506391813b0002016c02f8d030246035c32186f31b22031c0c384b91b2a05641ea873305aa2e940b886470cae044c1398f65055617bc32f81411a4d061e391813b0002016c02f8d030246035c3218d91018e185c6ca815907aa1ccc05780a10636061a399c05b00be340c02e8d73009e0a446c4822d04ee1ccc6fc46178e46017c321805b1a061bcc6c8851b087e01746b9848d0006185c4228b7d05aa09dc14887ea96fb017c0b88d8906363f7440846f38276017c37987238c860c8c5f646438276000402f8c091a82190c02f8b7d0d6d190e02f803118ea02fc755805f18ea02fc02d8ce901ae017469b80f31b1a00c41bd86210c86019433580ff03c634b42018d550e4635241ca8d4e97f712845fd4c0982760004096873a97f712ac30b421b8142003c10d809297ef01e40c8860897e30304044431f863e2fb60578b198142060232fc0af00320adc0a4413b80b2017c000805b17fa30e409d8121182e016402f8b29062702bc0508179862617ba09dc05900be30e405780a1027605e4189c31f030104ee02c805f18a62c642508c390002305c064813b02f3016402f8b290bdd04ee02c805f00b62ff40a780d700ba30b405880af009e05e4330865f0c96196437c8ee104e6310c189830105560adc09d8c0896332c640004be789e62f8e2ca842497bb15347784bcd86be1cc258cc05900be016c5fe837b2022315423c800318a62c6466f8c169633048425587508f3b017c02c8c1518320df460b40098f3a31441be8c62800300040048c5716312d7602d805917f60df45ff479d870e1e7258cc05917c62fa2425c101193d000642583950002017c62b8cc890970004004805f18ae330a39cc51b0a3a1d4c398c4c909e50f6638485ce80030f64031838907060004004805b0e62342a1ecc00100120e0c1ec86f5886a1d3a1ecc05b18ae322a004c7390032003c722800883af1afc20841938b9e20da004c193000200241ed884b06f60a6402d81d7071e335c647815907b231bc35bc0b101423b3c761825287b30dec14c802f017e3b3c02e8cb30162028402782530ada081466c822f0c25075e02c8be88327000400483db10961ce41bd805907120e1c5f783d906be064c2508df28327)))) (q (q (ReplayFast.packedGroup 6 0x3ec1364bf79d2217325f8c44b15b52f860f6879c97ab152c77649f78a3e27da5e9c2a917112f462db82df0be91cbe39787269797111422d8abe9777388c2fa4bb786aa3f025dac51b1f892e6622b8ef0970b160c2074b819866173a14cc5dd05312df629384c916dd2de63db840e8e63149c3984b758ba630425b7c5bd0a1d2d9e3768b639c2209c25afc0fb10dd2d76709870283a3103421c837d0961001600281d096b703ec42f42fb85f62d6a5a8c2cf097a17bc7e38b5096b718045abc5870bdd2d462c68fe096873bd40d18e6a967f14c427a4a578b62295a1d2c3451c0d00d601a84830b160e9259bc357079d2cbe344826c96431c0c26286fa94cb112c5324b1b8d8e1a247ce47298dd21ca42fa4b179e163732532c5f71baa373252dc363138306fc27b43db8a660d541d8403587b600d2397c7051ce10f6e39783b907b51e7e708826c8e5f093425e824f0dc305140c046d18dc21bb229ec59f0b46293a1edc3db097a05740a480191d45129e25780d509790a6635587031ce100d601a821705320ea404183b907b61e7c1db81ed0e5e0f3c1a084a701ee184c1ed813903da081410a85ef1bd21b4473b8fd50a96131429e86ed0de21b6434d80e7036e09a415989c0946f03ec43346d1966a2d5c02a86d09123177435587031f891f0e00087c29087115422b8ace907f115c22088368faf00043ba47d3882a1ede7c482708f37000440c47958b421e72399c7b10f3500d614c83db094e00d237cc17310b1184e0cf823b0405129e00a8013040602d40a443db814a028c1018025029100d601a83a98b520e9610a85ee829716ec30040f781c2041a045c45508ae110456040358772085c1e78299077a0854041879f1dc604e42f785a70b1a161c300814b006a08cc1268203033e0a6c473893b12d225bc4b689491252147c16d86f8806b0d9c1bd879f1dc608141198203003600940cf80bb020e05741ed8733006a03ec07b802f011618b43258613094e0e941d48b29165e061c58d461397322ed47708b6e8297020c3cf85ef0b0e180410282330b0e16343cf8ee30406006c012819f0176041c14d814b02ba1ccc1ed80350c262484487890d05c22ed42558bb68c272dfc5c28b7916ce2dd406183d500a608b43094299842e0ee40418205059e051c16082bf0bde0a6412784ae8e672d8c5af84ab16a10f6e5a48b4b09562cea14cc587001e016c02e81070536017c02e805b00b2013c1e7829906f60f6c3688fd300ba016c02c802f0ece2c9c590827716351b465b18b5f16b62d5c58b83d50186056c1168fb887b72d0c5898b35168e2d245a58b37167e056c09180c707b6035c21a822d0da11cbe52c87330f2a296a257c1f3028a02ea253c72f094e12bc5c2479f847a3dac0b3801901751e562d087948f3b177c3cac54b0f291e6e6518cd30956336a3cac4c51e511e4e2ee87418b5e3bc239cce730b9d1cce2f085df146d1cbe5c084ab17951c8e1508baa8e23115422b8a448e1f17742ef8a648dff115c22c88908dfb1f4c2a587d68df31784387413b818a04ea0bdc0c102f51bd606880708de712247f146eb8a963f3236ac2371ed1001e0648006805f00bc37f43058b3e0c1235bc03517e1039e2a58f6080df039c03746b585be1bba353c16f1c5d19ae2448f488cc3014c37c4625817e1892320c66100ea01e43db883f0c82210a321c07500f21e2c3b086430f0d198e19a84248cc31edc0dc883e8cbf120c2cc82c88cbb01dc03c8ef4847f0fa411f80ba8caf0f94774464f88d212ea324c19703b9190e77981b91e121bc2320c20f0cea3bca315c25f0525181607d8f8e896b0bb47ef44378dbe19ba1d1c025002607121cdc235019e34321b9c5c5052e0cb62cb8514863f166414b41919ca6019a065c19101950c4e6e48920845f1714264850e800b001437e41d1800a318c1cd8c66800b198c00241cd87f2120a0c9c169021105e62cd833702ab13540154141833e383209dc155024e3964388409d813a04ec47a81b7120904ee0d881b31235027646e88ed0372237a04cc04701250076223844d08a62b9a004c0091056112c414400988ae1114419400180b604ec0008009003a0e341c48d14803b016c02c8c01070a2ffa004c05b0002016400e8bff06f6050409d80090532074467d401d8276000402d814107120e3c68b85d3000204ec1bd80090532145c0a0400980b62d741c183891a1500060e68141027600041c18389071e00746da85d306f60dcc28b4001803a0734000814102760264090800906f611dc2d583130f39002602c8008813300740e681410276016404c87550013174c0044099803a073421f813b000203cc1bd805f00ba171c39c874f08ee10d421b84250b9216442ca87010a32374c2a885f30aba1d5a00ec099000207340a0801d0ba604843aa851b087e04ec3a784370b921c0c36f873f06f6174c28d8299068214943a98c2f0e8237f41544099839a050400e85d3000202740c981790a360d0421f809907461ad438486d48133000409d8141013a064c0bc8098832705040e6801d0ba602741bd843f0276000467a81930062048c18f822f1c121b5218fc12300ba12e43a784351afe356c6b74193828200740e685d30a3602741a0843f027601641d186b50e12337c25c8c61086a064a117c43f01ae1d4423d84b50806) (q (ReplayFast.packedGroup 6 0xc4e2d1890b1302258c4c6898b091211542ef854d0bd61844344870518ea06ac189440d806a102c0418c6f008a16a47e8870f124210345ccc4bb097a03545f0440d806a23d448e854d010631bc02289130b460edc48c848908aa2f7438a86cf0d8a1ba43988341081a15fc5cc4bdd806a246448f85a308ae16bc47a8bdd12392f8623b8ec70dc12ed612f8b1b8b8a0a5a574cb1b0cd51bc629885bf0dd711cc2ea4575888a116c55d404586aa14cc1e784f30c1e165c1ed805f0b520d5429983cf09e613e42ca858f008a071a205c3b9077a00d42058575097612f45da86eb0de22ba40dc8be11312197c4a84be18a9e020c1db84c50cea1b74373869f0cfa14dc2a8856f042202141e783a706ce003c659852b12a52ed618584bd01aa3b141294b998a6e1544295856e96cf168c7bc4ae99212197c47d46f1923e197c48846eb929e197c4c24575881600d42ba89830b4624744be898b120e262424485dd0372153c57485eb068219f41e78085042115d620580350aea0edc37886eb16ce12240dc8a3704e2330c3424b678372152c2ef85a319b11d7e07d88608dd7152c2ef85a3120612241d486cf0aa21b8c5f086eb0a422372378c54b0bbe168c48f891909120ea436785510dc638ac48986eb0a42237a2bac5a312f62414244854d123602740e18fd5197d102e01a8bb50de21d7c25d843f1316241c4c185dd0b5e06e42a785750b9a1c0c36f868104e209ac2058f3a8ebf1d7c4c1478583721d063a08dcc8ebf25f44c589070912115c2ee854f0ae91bc65da83b9006a020c3788b67097612f421f8785098a152c04183b70ebe06e433a86dd0d3e14dc2a88cd50add1d7e3af8cb311f51e1625e894f0f0a32ca5b3c6f1176a00d45cc8ccb076e2d9c66d84891302240c49685af0372095c61985cc99b7152c2ef85a30d9e0ea43718551193e2f840dc867497c32c5447e4b678b460edc5f081b919b612244a68a3716cd336e2a585df19b31b3c661c6e30ce92f862d188fb12063d2c2448be08de32ed401a83b7198612ec25e843f02e233442a584c50de23356262854b0a36173c658c7030dbe32c2668c987199b16bc5fb4cc39732330c665c44508ae25c2661c54b0bbe15d42448981120616bc0dc85cd0e061b7c34080e7081609c25ccc5df0b4625ec4c3890509122e625dacbb5123932c604e84e8976b00d41db891b11ea32c425d843f176a330c33a46f18ade15443784675898a152c07384e90682146c1e7856f010a154429b867504212ed6262854b0dba1b8c34f87090a6e15442b78bb5124132c62a585a31242246424483a91962154458a8912998f122448c4cc38366237a65fc2710d1217ac0818b548c5705043154b679e9607b45b38bd499733e2c3024cb382fa092232ac6c70caa04da658c5a308b614744484c9f8a3a1baa5ccc5af0a9a2e625a8c5511f7d2c862378e188de31bc429b4b158a5a15ba574c5a30e2a184436286d909da2b962bf840d14ff10fc1ef4a6584ae09aa37ecb150bd51b86298856e845f149463a8513045e391a368c1ab18e9197e1668e4e8bcf111422b8af2895f02e40538252894f3ce42f543c5859a097c17382c4806b3f3c1dc8035059e020c1e2865f028a093425387791d41129e24480830dfa1e0475043c587720b3c727808303e6093c59084a712de25b43bc80bb095e0f1416a82f512ca299449444a79642020c12783b9094e09342f344a7859e393c41784a715cd179e5908035059e093c2f285e70dc207d40f981ed07720ef46378083076e2ba44158a4b15ca16bc05d802b095e0f1424182f507e2165453f8a5b04ae2b8c26286d117a92c860418035077212245a8824d16412d46167824f1c9e25fc3c684a7894e2d42590c0350912020c16783bd049e0ee42f285e716421b8625e8dd90dc2120a590c1f503e631bc48c878112fa260405d802b095e16bc1e2848305ea0fc42ca8971125a296c222825712f62c842e64c8f88962592646c44514a5322e0d584f898ff146c2b745758b4617ac38a86ab1de21a2436287030aea16bc2e78dc9081a138c4c34c778a5a144a378cea70de131d6264852509e931be2008147090531b617b85c30c012dbe2958b6e907f1694778479d9e6e1052399c4911c810f1624185991fc10bee1d680410765089629284f281ef152c3554035806a16a47864035806a0b3c32f8145077203dc3bc80831d4103de041803507720b3c32f8145049a1bf417d8e4f0f3a003c07b87890f0220fc0c5805f00b2003c00d85a50e6611c40e28225078a0ec428d87850eb206dc58cc5df098a152c416cdf709d11d0612b8c328dfb12f458c8ea085f72454041803507720b3c32f814505f61f4475042fb859e393c29e82fb0e1e1e743ed86fd0fb220fc3a0479d806a0b3c04183b90cbe16760a28ea085f70b3c1dc8083076e0bec78685870bfa1544750859d0f121e141d4c5df098a152c7ed4035875200d23cac65d0ed900d601a83b703da1e2c3ca8c6d0b4a1e744164c6d8b461e743c347958f2a1f52635cb5d0b9931a67a384b08cc7020c01581010cc531862248afe98bb0b447274c5b887e3c7a61fc425187303840804c3586a6302c0708424986316ac78648238002208a616c00110152c5e16f8b16904300044104c0b86a604042124c0982ce0c1a30bc61706212ffe079826c97f7) (ReplayFast.packedGroup 6 0x10946998d4506c217440e3459d92a225f44ba818510d612440b98ca51a66330c080440b9f9e011401a8c3107f2120c61a882107720ef46378083187e25f43ba8361005609942ce891d07f216ac4c5840b199a31845694ccd8896118455f440b9996102c4c446ef8a9e3332205c40b12a21bbc498440b881633564c1854f120d1dd601a8c6f07f21dd261fc3f906be1dd62128eb1079d05e616f85f6808b00d402283f9090616ac2f782bb18de020c61f83610b7a1dd40bc4995837206dc4ca4c3f87f2335461f4cd187f214c41af84f9198630fa666c1b9094d332e2e284d50b3532c60dc81b71335316e16482c5047a07fa3aec59f0eb930c62d58fd0962f167c77849c78a3a271a507cccd130123ee2cf8efa907f165c1614045806a16ac7e880448f6b147c479479f81e63e723aec83f0c2215dc3cf4045806a0114206c35f044b13241124045806a0fe458b8045123e261448481b9081a0fe4241814519b20fe42418c3508f1103620f8f35068203cc20646418676144a189c52111e1011658b803507f2120c1db80450bd232c461a8641129e23ec4a384c50372147427486dd0dc61a7c38485370aa20c4c73889548c832c5c0228cb10bd200d432183f90906051461a82ab076e1ed43ae87030c82283c50dc46108ca2182507c5cf0b9a14742d78fcf12c51d7626283f90dbe1a040e48c3117aa14dc0d781b9037608ac3ae88fd03e214743398fcb06820d0c212860b01e6096c13647b58f6a25ec25e84bb02e210fc7e78cd08f6b0fe42418c3512ba11843da85cd0b5e316a3dac3f909061dd4381809d0d0231bc1fc85ab010609c4532826b01e624bc12a842506c2332a320c7b509762c5c0228cb1006a0fe41db82ab090605142f48c350f6a107c1a08f3501e610340dc8641141e113c50d47b5887e3364320c6410f6a06e461887030b9e17342d7851d1f9e2b2a618c3f918611ed626283f90f6a283c28e85cf0e061b7c34081c909d2139c5ea8537035e06ec1a08343045610940f880f30ce609b412d860a99b706c44f6440d881a039a618c6df0d02039c6188270996317a401a83f9090630d448d89130a3a3f3c4908cf519b611846584cf587f2120c61a891312363f3c490851d087e32c648d84c50bd232c47e24cdb806a0fe42418c3509760fe420f8341098a0edc520851d1f961b74371869f0e1214dc2a8831314be3f142278a5299b33b6425e4045962e011401a8cdf07f2120c61a859f0bbe184470887050db2336466d843f083e0d0404e80e699b3257466c843f08c212ec4bd4cdf8a9615344824cdb881637240dc8fcf121533662058c5b9f9e261a022c59f162e00d41fc84830bbe011448d84c50c221c1436c8fcf124216bc61a89130a3a172462d84e6986b0d4c61a8cd5884a010c1e74c31868203cc2124775801e000461a8774962f30c401a46ef85be373458b8701094a374c3774ccd889625e2665c5c502f1330e1fc804d00921092253c5a5094d24060dc8900997f18542e54cb384be0b2a647c2df1d19322e2a58f631f952fc62a786aa8dcb3eac3724be181f6103a5eec5a71e192e660d98dde93ff154458a499d8b0e1624287492d8b4a3eda480c1b113bd1de60db899c8de312442f940359f9e00d233ac48912590c4e30185fd0b22161c7838482808b152c2a689fe806b31bc1de803501060c4c33a85a9008a3f444ab896f11fe25ac48a89490a9a1de44b686f112ce12ec25e843f02e233323bcc77907720ef404183df0a621e0433483cf099216f41b1802b032e3ba428a46f18ef2020c1db85af08c217343818681039213242928c7509e606ac1b18a6504d600ac4948581032e2f8233ac313006a0edc37884bb087e25bc47f896b122a25a42a681b9098a19d436e86e30d3e1c2429b85510ade146c2958fc512d91bc61898035076e245448088ff12d625a42a681b90a561bc25a8c47307bd2406189896b006a0c4c48a88ff12ce25bc4b4896d0b5e24043818c8f0b9924060dc83b70dbe19d23c0c4f909ea0d8c78e472b85aa0c32378c4c50cea2d442b746e197e22b8a206cf9f04e1102e2ee85af107d0c4e01a840b010631bc02285a91fa22e6401a840b010631bc02285a91fa2168c189894d12a2255447d89470912177c2a684550e2a07444a54313881a00d4205808318de0114189878107be10fc39584890de224b416f86e10aa2400c5e8472b806a020c63780450bba1bc4395890312fa25c42a683f316ce0d04398472b8b462f744808c8b12ea1cac4984c8b8bba168c2a685eb0e2a1a240e8892b18671b4453241d18dae1b3436285b503a1240648088f70e5716d424886b50e4a1c9c39586bf0d961b5c0e84bdd91fa249c4af89590a9a16dc16f84910c351e062d1890b1302262c2a684890bbe17ac38a86890d8a260424489630a6225e43788e07126a0d046458a648627103401a840b010631bc02283bd076e0c4c5ee85e909121e044ad897f12fa116c2d785cd0e061a040e484c90a4a31d427981ab06c62994135802b125a16040ec8be18b8a39bc29b4bdd97c22f7422d845712b52f862ee85a313122584484854d0e2a1b14264852509e60d04703897697bb16bc2e6870b0dae1c0436487030d7e177441f8bdd0a9a25f44af81d112e92f762d785cd0e161b5c38086c90e061afc48188fd120207461f9849103a1))) (q (ReplayFast.packedGroup 6 0x385c3a881891056041407d8c9919ce211c6434ce780be016421a812717c9211e02d8059108e32523f5c7ff108a000440e8e1d0ffe2114000881d10661fac3a881110a6a017402d80590032003c41587d1020a03ec64a8c87108f078c5eb483d9ef617223ffc05f00b200043ff881d0a3e0f6c41e48418e06204635f90188fff02c402f805d0036000440e852d0a26339c2a88555108e210473883050e060b540e48e6d0fd63e6c16f87ff10220b347378593058609340ff4e6f80ba017c28985510a2a3fac2cb883d058607b429c4e6d80be017402d85c51caa165c14d4e67859e3be25f1cbe309ed39761a083b09cb30d647e045378a9614da29cc54b0a7137e62a58fca953b177454e4d2780a637e2356c6ad1c612fc62d08bf0987b12c47a38e248f3b168c3ce4b038c0a096469344d389a60de22b2c4771755158e2b185648933126476a42f184723d9a177c2f105de02ea578ccbd187a048c68347218e423f121e6c07d01060f321a8c4cd06a213ca56bcb0315ae110c57846598b2e163c14a461f8cb2187a72bc5090b350c1e0b783069cab171428a4aad899e06f427a46138c261444101c5550ac2080a547ca8f15591c66248871897770b6c5dd8e6a850f0a1c2cd4d9d9b3a30448048bde9c8f09647234a9d8bc2177c54e4e538aaa1512728c07f01020b22725c16f0589391e16d82ae8157027c05582529c8b127c2424e41846608e42a24213899631d42aa82130a8937960208de49c13132c27a8e091a2301342794ca3816a395a0cdc59703363442648c0251dd522462cf889097d738e46518beb024e324208ac0d7022938e67178c01025a33b2717c1210246306a29ec5a50a792a3e54f82d7151d38a616d830e94e70ef41e34a6f9b1636842f88da48c3316bc30c8f12943716445b149bd8b8a343c2cd49af94de29ca4d6c9bd135a26ba459ca1b1165079e0d881e69c4f0a5c711c0eb0b35029605280a3060d38362a4855b03f9382626585491d2e13d2687c26104c600aa4dec2df05c226f2549c5af1a1d053e2d7814e94e72a4c1708a72915b20c42208838914f229c456472f891a1cba703c5990525336616d82ac9797012c0824a6f85be0b6c53740e381c603942cd4ab782c20c1a535c25904ae29aa554cf951ce12a9e1548cd894330b5c746472f8e5e357a456c8ad154d229e50c84451432117c4534aa5956e111422f88ca94332a9422988a49187230c50c845d088e2b02456caa9088e22b256acad5089e2c0250ac45b08ce22f243eca15088a117c43e4a15942a114c43d4ab795ba114c4604a0d956e116c2228a0c956f28542278a0a943b2f2c55a844f15b9230e56f88c308a22ada50cc8b908862332441ca19143a111c44143f587ea09aa6fbc1b9104219e41064df587660bec6f4440b8372102a6f9c2a90521377605280a3061114de26285369bb317142884dd58bba177c5774dc985be0c322ebc29f0bad370e1cf8b1e9b7f16fc5904dbd8b7a2c826cfc46f098136666868dd0838f071c274415589a6055236cc353078d10262a585df0b4206e43088e110db210225ccc5b31731365e1a684249a1b1c0c380870b0d7e1b2436b8d0c973313142a58b9887b30f642744d95a02a039a410c6d91c2209c413580f30b0220842124d9182e604446724d858a9636125ccc51f1731090618482450482144a33bc6770d4528962a7854b1449363e2ae856e87b31b8c1ec4d8d8a3e26ca204c0e7081209c26c4c55d162936162e48ddd1f2536060b98c1b024633b26bfc30f1cf637426bec5bd1fed2fee14f8c36970b095c5fd477983721de450146c188b203ec3088cd10d822e12410c34109d91ca63948539898a14e2107c1b91042083a6bac1b71ae921ce0d988729aeb29947cf8f929ab706e46a5d0151f2510de21b81ea9a7338b47a6826c9a5b05cc7804b198b422c62693c0fb1f15345e02181049a2313cc02681c09a1f17346ea85f49a1b3e3c21d812109651e4e2cf87929a171aac67fc72519fd34060b981d499ff16d42488f1894a7294c2434cfb86822d9a65cc0fb197119ce053849e8c171aac39285f283e317742ef8b0e831f063c305867303e106660cc8c6099eb16c47824c6f891a1802573c173062129062d484c91e9d1c46637868904d615f42bb8ef088ab1c445228a5d08aa293a388ca410e22118451e4a419482116c5254ab180021d2a2bac2650585022e2ba808b1436230c00e8ade8aeb2ac42ba8cf495632b64573844f156133d6564844315ed336608e8290945716cc2d88a2a94a70f8424f488d99b222342298a5299b31194225888a8e73167c39c42c7858a0b1c0408264916722cc2298467157522ce459844f118d09961328267005533462d28df4999b0b543004c6f8e1a3bfa630c23303fd30fe1748600986b16bc7d3498b87e2160c4c54c13a00617d2173c2e704be3f625ffc1b104d52d8e28a851116bb0f9c1bc498b97fe1092410cb630cf11e260db89988eeb06c453241d58d5607523aec491096118ae7a582e70c5516763ae85710afa3e9a205ce71056f377c38185811825071e2bb9014808b2d742e74035806a30c401a804507f2120c0a28cd8808b011448e840b006a0fe42418e4f056e052c15d8045186216ac7868cd118de020c3c4897d1316260c483895103720f7c2ce8975030a21ac079849102e6) (q (ReplayFast.packedGroup 6 0x1cec0a5805b00b233945f9809503c60aa42e98cf0812b03fc05080af0312017c02d8ce9085e10cc02c8bf316d21d44059873b02960b9c18085a5089a000418c8e2d0d4a1a843298117026a03e407a809500d2187472d81d2812b169402d8b69022e01645f9805f19d202c40278097012a02fc0e78c710cce39f43048ce1066209a42c243198166002466642e780b61f040b9831905ce339218cc173086a3fd4173c2e706210c0602f805d00b6338c21a8d3685cf1f0c226805f00b21a8c35286bf0e0a37443ec846d0ba61f1c2448e5d2031052e3a8844d015e0284173814b0f7a3f243e0818902e60b62173c00905ce30fc7e487e085cf1d4422680af0142016c02c8019001e06240808bea85b3017c02d82e682971d442268461001202bc050805f00b601640a582d9031238e40ca881502e60b9e67684351aa106562d8819485b3016c02c8fc90c021fbc18c85b11c7206520a5c0010012052c16a82d905ce176470c87e485cf386461642d984b21d4405780a100b601641858d390312360210dc2590bc2169422585b10f72065438180f30d021afc79a8e6b0e9a06ac24483f319ea406437d84e50682130c27b8752832316c41a98175887e171c0ca8475022703cc79840ff800202cc3a880af0142016c02c800302261d543a18745089616c43dc8fc904ea1c0c380870d03121d243a386810d921aa40ba81951cd60f7401b819108ea100c07f863f0c8a191c3118067183a1984601419180ba31946c183a105b20c32089c00301661d440c881130fde3f2413a8815087220140b980f30d59044e0c88751089a16c43b38751015e02847e48275031212c4079819502261fd20c8c751089a000c3ec87bd0b623f243e0811382e62fda059c7630012044c180836f016610fc3a887b90e02374c38186810b8e02bc02f805d00b6006423a847905520a941738191092217dc0a782d50aa2086c14d41918f5a201c73581b71cb221320bbc0c50cc200c40c840b3887e1d443dc87011ba602cc057849f085205dc3c84429887e1d443c887b90e02374c000805f00ba016c24885f7029e0b542a8829118ee1f920bbc05d092205dc2fb436f8602044c21f80090f9610a4079836f107216bc057805d00323c4c0ca87030ff61a041738f9d0fd10dbe41c8751087e017402d880f0e9e30d4789836f04aa1c3414d86a91a5910a608983010002206c2e3847507f235ca180c3010ef90dbe3f48257101e0dbc69c43018ea20c043ec87db0922000a180cc570602044c004875100be017402d85a5086216e412b8111000210a40018491105611b441883f301f61bcc6448b4f0d7a174c2c284c30a2910a61808431022202cc057849f0ea2016c40e84291a1110c662b8301022602cc057849f0ea20284218881d030612c602d8d1d096232940938c928963048c0968cee88731d4405780a100b6062440a8d1d02e632940918cee886302bc3a880a1000612443ff84310312205c29781730ba600043d6882b193211b407d8830886302bc050829d108d10a613982a4865316d470a85f686031d443aa88450005044e62b80b3015e127c3a8805f00ba016c21485dd0602167c2d784391e261c046e984b1092217dc6328dbb1b0634646f58329045a10c406b81570246044c08b864c896310e462b80af0142016c02c874f03062faa21cc43906031d4421484b10ba2124422683008ba30004004881b1c3220da258c42918ae02cc057849f001212c441b80011c32206a258c75100be016c248800318ca34646f581230ea910a662b80090fb620e43a88757089a10a442987b90e061afc3798f35106110a60008e191049062e2158429095233a20bbcc871af1002625885bb016202bc00485bf0612000c0bb8751095210fc0c58c571e6a211445687b1089a0dbc64e44399ce61d421fbc44d0ea905de004817707ee10e400186d70f36170c3f78751015e028402d85d08f3700240bb8439016602bc24f800307ee1d440508755031205cc1548d448daf05dc21c8003106d10e60bb84390b7a20da2e8c75503120a8c6c84439887212c60bb878c88c3017c02d8d93086a341a21cc00902ee0fdc2df8751092216ec3f880af0142016c0c4884502e6044467285d119d90fde3a88815000616ec40b8491101d05d638686a902ea0c421eec0d707ee10ea1b7c80f05be1fa20bbc5c50012028405781890e76171c1518019001e040440f40098ea220cc0bb843f089611840048f3f06a6206a194c05d00b6360c13b8d1882ef16440bb88330b8e006400781010842302c23c41778b8239b43a8883306de017c02e81770f360ca40a7417780be01740bb8001029e206c194c55118ed05de18585ad0b9a0fcc24487030e021c2c68686bf1ba61b2436b81d1203238ec6af8439096212cc194815107ba05da1b7c5ad107236644184177819205dc72f836e9b330fcc2448d990ead39ce22584650e9d39be12c82ae9cdb1d442e0877d09221e426b9c35308491ace34082591cd638c437d803301ea0cc4359800c99cf0fcc21c4c8780b609dc68448478306207a422c75709221d3a419c5bd0f1920ae40d8491104920764298491106d1ffe3f484910fe11fae02f805d1ae610d46bc47d18246048460f47a3874e10923a8c7a3015e028402e805b0032003c3ff88450006000440e853510661fac61185bf0fa2) (ReplayFast.packedGroup 6 0x39f459d402f901a00bc1bd809b043e2e345c886230d79026e1bd806717220e241e5833b171d019e1bd87db079d00be3508247049a08140178b9116fe39f44058e8b169100be40686a1049a0814409880f00ce2dec5a2880b005d019e2d3824d100e16a402681c5003616ac350824d040a202c7ae8e8b166a00c403386270d760fac40b809b01ea2ce240bc00707d62d2c1e8816910092056126880e901b2034409c24d043e203e2d38bd2901b0d041e7480b8b5604b47ae87e8900f0aa45bb48058b5217b41278ea11d4601f47c147ff939e115c4e946a18d4216ac08146a18d42169c12682a90b520e8c5c487e90ff716a42d58fd50feb21640db88548d431a8412685a705521fa41278123025a2dac6f88b7689ff142c27f47f18b52169c56789d7036e2912391c5a70e451fa62d382a916b11f8e0638ecc8c9b19342e846a18026093c12687e88c9b169c2d586a10c9a11042258a4e8c9b1a842d387e30c991a862d485a70d4219342228b05036e27c2350c5a90b4e16ac220844b0d411fbe2228abc8fd337a43f047e3888a29723f0c5a705522c92311c0470c451f6e2d485ab009a0f2c19a8366827b155409e47d983c235a46bd81df188107863ec81e303c230823eccd5d03ca30aa3e5cb5f1241066e0cd81c28f7b1ef442a47c18912239a3dec8eb02e6238a3d6c1730c2e12ca3cdc0d300e11e462aa856e8f1b11a4260477d86b23d0c7d0477186be0f32054c0ad0152020c03f8e448ed708a46934767859a39421d4c5a107511d8e040807f04be37fa196c59306591d5e20e83668eab015c0618de08ea711b47a2474f842a013a255c4c909551d361af8be28e97152c6ba46e79bf2322c3738577165d1d2649e848912751d1e01383ff0437121c10d84808e8b25b4244897e8e8717a4214c51f08511cfe24489688e6b00ac0a382c68e3f02040418ebc86cb0d944e046d7899e06f479346ad96621ab45e446bd87122e3a359c5a70b5611da356c38917851a8657581b713c51a3e4c381b711e51a362d98f7514c919ae4d28a59036627f2333c99519b6287a32ac58104d5194e32a85a90b56194c4c946558b5216ac4804653836e285a326c5a90b562b8c4ee81b7149519162a784308c7b18f427345d18b5621942e8863f88be25922e8c5a714aa169c2d585d115bd18de56288431565188e2d485ab0e3d187605b8dee8c1325b407d891e8bb30bc42b745d181f623322dcc45f119116162e2829a8a8b13442a2452f836e2aa2272c5570add12c6268804e8957067c28c448f83661c1a230c0e3005510e62d5843385260a5c0b58e270239064e2438193090110c60dc818a885f14ac6c74429836e062a205c35f083d0fde2ae8e4285e30fa417843dd82d2392a1b7c5c10ace1442198c5af0a9e102a197c5af19150c66025841e855b0b8412e82ac81cb134472940e181c2039424143018aaa3b92173c5911c0d0b6623585d4856f27cc4d481b913350abe0d881b314c109f613e8a2d0362281213ec1b7036627e213dcc250266049c683400984f604cc004427b984e04a45fa419d833a3b9a13acf6f03f909a618a85ee84770974157421b82d205220eec4c9167d067e0cf823b03b9080601e810483a7252c0b98864839f25544c0817310dd0156029805504f9071e1df848683231254241418b831615cc0e3418b856e172a0c4c1d90381060e2d08f770ae615c441641758caa10520a5c87d110504f62688510826b11bc2ea4117888a210478941138642060207fc0510c6d03d601880d9018a04f430f806681a3034426040b381b2053409e4095840207f40d38542809f155c2a2400380061df2004c12719f1000e05980090ea2017c02d804f012a03d4001832f1bce123430080ff031603fc00180010ea20b64255811302224072089c05b1a2903fe05780a119e503d63a880ff01ea013c088873a81ff112c1fb40f5812a013c139805b054a341a04ac04f016602543b180f502220024001848d0c020b543a885b90002095c13d868d0d1e1a0434a86bf0d4a1bcc07f881907f2120c09c8e6f0fee30fc716880a81ff11b47e98f9c81eb1d44000874b08da1d343a187b115d102c67c4866a812b10fc02785b908ea11e404a87430eaa095c3dc87030d02299405881131f4d02c61ac8753036e1cfa04ac0950ec5025e16a8c6e812b1e340278257016611d40888479087e00243a88dd11efa1c0c38082d50d021b24300848d1c1e0d4c4c5404f809e1234001800101661d4404a80970f7a1f943a287ef1ba21c0c35f86f31e821f9a04bc0030ec609d43b5875104ea025c3a880b101ea208c7a0882e81eb1d4422680af0142016c02c8195030638e204bc7430eaa086c3a34095809e1234001847507f211e400c800f1815013e00080b300121d4407f873b0296013c61f8fc90f7a1f943f0809508da02c43f3409580021f9423a81910fdd013e39d8751009e05cc3b8404f8ea202cc07f873b02960284057818905ce025461687e304ea1fd404b804f08da2034058c4891605025e02f805b00b22fcc21a8c16809f178461687350ea2028405781890b4a1134247800100be016c0278475102a37442d8819502ea1c0c09183590d0233a44098e6b085e06bc359409581fe028405781890e76017c02c8019001e025421a8c170246212a04ac0ff014202bc0c483010166))))) (q (q (q (ReplayFast.packedGroup 6 0x230645988cd1582118c57b48ad8b26165c2884099879602641e3463d944a28842a68b08842b0b3c1688977123e254c4a18299130a08544b08d89162a23c44c68551036e16d45dd42158532261410a84c513120c4e1df8300842b0a644c2821512da25dc48f82cf12860c4c1d288ad0d8d0c4e14c8985042a25b41a2897707e6247c167894304b217842d285e90e8a0c4c31e85b5131a22c624a8fce86270a6418989848533087463a42158532261448f88f1036e0b3c4a182591162262410a80e4916336541a08844853317b41af82991cd20f3a457c40b0b2a3c9a456c689181e23c2441c95312fe05cc43640978d021b4c3518173012e38b23dac98108ae25ba259c7b5130d025e04b84b2825304a45eb487d92de116c4b147cb8f9625ba435c86b0a3e148c550486b938e272a304c05f076630b20aac60910d903c6078815484770b5c11d4857994e1f44678485384b206dc41b484d929212244a6484b91a2152c4694847917e152c460484584420f3a421c091020104ce415897c8237046c09946138b2e164c2cc8f6f0c2521062d985af1511074622181d08de316d43784747877a1d1a297c51f0a5d20ce2ca88328473020c11c436f89a20dba41cc2631c4d1ca62a58728906f152c6a547118b4a1c42419c3ff143520c62a68d5a841f153c1074125824a38ba30cc80d118517c61308cca8aa7023459b42478666091a1cbc33b07950e4616682c680930124719437f8202040c0258f3e863f164418f415b82b617c42a9422f8abe0ddc1174161872205841c6838506fe31321c8c61910620e5c1c88c52906336b41ce8c4a8c3318646d7482b90d605cc4a84825892230f240fc2d7102920762ae84b49033058c6fd432985c2097419441d18912074240bc1d90351205612e8f908c6b16d416d8e872002389214cc4c91e4d043e2cf8298821b043c08686348c3318646db48138a4e308a023c367008e0f2a076c25f01da3b720a9c15302a21c82127c49d049d15a605d849b0ad2093a407cae108be233a406c80d089e2852406c80d08a6117c557480d915e1114458475780961d5a405c5bf0a5638842ae8c3705021442403c41d020518062d18f1485e30bc430048058b661fee2cf8e7489d306dc2d286cf0bd61b8c34484e88fe3153c0dc86df0d0213a632a84e88fd7394c2ca81c68d8312242d286c08bef0b6c2fb47e39d6e152213bcd5d1ac609dc67b47db80522d8a3b5c45310351c8e07d894887eb09641fa435587f20efc0c9842482270354089432586aa13e2178c32505e217fa19fc33f06f11af601280290f020d9a07fc22d03be03fa357c2d11c791a864ec851f15a119362a78df68c5b06dc31682708c8f115c47d44d989b2394a319c16f1c41156e2d28de28ab3156c2ac46318aaa2c52316cf9f09d5005e01380170201189e07d8918803b0074313845f08ca2b62313c01d15ee007422c8ade8c4b341465d8123187504c65788625191204c45fc4625825604945ef46218b22166414a461982c20e5462a427b80de0a52100c05d040103d613d80f48ba31654797434b83f60d2c765456585c2097408884530c3114360f782ac89ff147c4f344ef8a3a13ba216c16f093d10ae0fb854887d700ac26c81fb1ca50f8e0818d9c8403065c10043d1808237a211cc3e30472087a1b8c5050a1a166a19ec5031cad0a1e7f081410595093e2fe858f0a8503ae13180eb050d091e19e842481ff031c07f422781aa3992074c0e91c45087e02c80d30175080619b8f52830f0c347a68bfe82c3058462783891b6505861be838318bd0566431886708ae21b2099ca8d15560b5c54d411b823629c41708a9082370b7c16d8a6c81eb350c608812b19c9035e4d78a8e80fb3734546406d825604c40998c8280d3215c47f80fb11e900be126802f0fc201a42d3824d01ea0a845bb807d00da1c8a03ec24d0b4e03d4150806916ee046c5b5807d16b201642e8842d08562e945d6816301ad03d62d3824d055201a45bb80f5175601b6036811580d60f3a07ac07d16b201a45bb80590d42174474c806916ee161c2c68b6b052a10b42158161174a2eb406bc3e5100901f6350807c80d301a4017824d017e1f82034c1710d42093403485ab0402169c1548dd70fd22eac260864d171102fe035809b9c9a0f3a03ec5ab040101a6017824d0fc1019e06b8d26805f169c12682a9005d014603c876a805f019c10b807d005e1a842d385ab048e09340348d170fd22e7474c8b6b00a2193423a8baa80a3026c250812300662ea40638051175612ec3f18f6707a6017c5d2409b8942048c01983d11752031c3f18bab00a3014425084b9175a0f547598bad02b2035c03c86470c6604540c38229044e08ac3f58ba517462ecc1f386d480d3019c01786a10b56093468b8b770fd204b43fd4067849a026c07a80c700ce087c07a80c700ce00bc01985a70b56093410282a90136021c31686af0c4201a40f281df17622e5c2b684ff176614b45d283d70fe20dc4229856480cf169c12680bf0b4e0dec2d5824d073a0aa42b2402f902620540338813049a026c07a8813102a16a47c0802f0d42093c123824d040a0f3c06385a70b563a2c312863105522f2c3f486bb02460fac5b583d11cc9087e1028e8a81eb09342d380bf85522ea204dc5a705522d02017c247049a00bc06280bf16e6) (q (ReplayFast.packedGroup 6 0x11dc35e81f7830a350c43587bd0a3e148c0fb8ac48d431a8429187288e6b00bc65147298a3a27d2089c11309790c6618c84208c6f171c36a86370a3e1ffa36ac5230a3a116c4ef46bd9d4a146c25d85490981198e44f851d11411906518851d146918962338ac28c3b1874444845314911876222845f11151816407844508a623120ebc5fd12f216c44c3896f16be075a271c55f06ee144a26ec5e107e611142cf87b909ba1c0a0ebc5cd18d63e9c38184e30b06075a26ec68104b239ac26e86fa8c07114c22288be8bfb11a47a045d99cd63d34743459d8bba177c58545658e7e25ea151c2a312ad14be297859d127221842b289588b3b06544b145758fde2aca297c19514f629e42978a688ae307bc394456b833e1902297ca290a5e26c215cc2b91dc909a677b85ab04d1158e2a78d00832b10bc0ca40ff8aae3bdc75785930b1e03fc162419590c206544b0812b12b90656027896112ba25642d88453162e153c2a588fd032a257a095c9130e862392004c0090ac634c40958ce08ad306c40d98a428ac70024606455984b220c20accacf116a114c55e4097892a025a000c00102b108fe000823e87ff00041ff40f1800203c2024c00100910e46000839085e300041784549800217622a0c0010fc50d2e000834a889b000435e443580021562200c00113790fae000861c87b700042ba42ef80020bba1e0c0010ac50dfe0008d0e84cb000413242c780020b1a1b0c0010f010ce60008662866b0004751430f80023d9a17cc0011eb10b7600086d48583000475042498002092215fc0011bdd02ee00080ba8057000401542bd8002372a127c7b70c0908f62a5895e826300042ab8f7f077e04c404a824f1d4102562ab83bf0962344c04a858f047a3bda15cc33b0a3104c600080b9014e02dc09842a38912256a0fdc68b102907de0b988b4838b153c2a58a12832b00bc2f784d10e9d064628d8d8e820b16a408285910321041600083bf099615240fd81c7011a382c15e8363069e1cd2046c001038e051c79083bf057e1f8c2a38ded00bb02341e5404f809e17744b1405b83ee20fc2154047808e382a027c5df009e247402e85df009e2ad42f2857d157e32e445b404f80b6013c2dd85a70aae04120c8c0010e3e132c2f781911c15013e2ef804f12bd0646729836303f60ae41ff410189a20402027c04f00ba022c027805d08e2016c2ab8b110202163c082c1951ded04062ab8d12809f013c24a85950b1e12042a081c4809f016c24a85570c06013c0e282b516ad01761fc805d084a0d8408085df12bd040602d85ab07f23e1c02e84251e6a3c34080833506723c3c243849508f216ec08282c11d91040600081c7028e0faa074c4cb009d01760c882a30b7603cc16e843f083a03a40218fc300b903a60c882a305ba10fc02d85bb01e60fe40808147038e017607485e50bbe15f455188b7158e017448e42dd87f2016c0c882a301d20b741df8487028e0dfa16ec1850bbe22dc55f8ac705f211345c142a388d60b720c8c0f307f203a402d85e50bc60c3c19d83c1092a0644636806f097610fc1518ba7175e2db421a8ac10b3a28fa1e0c479061e03e407485df030a2e0c1df82f8861f0fe402d8f0f090e12540a3847906fd0be64158ac685bb125425d41c5892a17f20cac3bf0a8e0ad42f74131878215a2082c2f90ad617fa07fc47f0a8503e645c88c081d3016c057c2e91c41025e61f85871fa1017e1df8f21090a10040a4405d812e09b202dc5e11271016671a84b6803707646ec401981d20472007c5710af620f2001c3f30c0100063ac87d700060004126800100ba016400c800f00360704080805f00b61f64234831d0f623e5c3d38b530bdd017e00780190202006c0e080010a661e9c02f87b116a63b3c655405f800216ac190878c8003000402f8e8317da1304001405f80be000a050cd9f0551017e00087d71dae016e02f80590765000639d80af0142016c02c8019001e0004201810503023672000c00106f6071402f805d00b6016400c800f07b606543e381050e6e04c46ce843f02e218944148dd10e061c3434086a9061e0b5414887e71f3a1d0408882dd01f2340c5fc8cfd07a603fa0cac19500010f6e0008d7d105e06560ca84690005065605780a100b601640c080f480031f0c3b58d7d10462ac41ed80f30002017402d805901ea10fc40d85b1032a3e9c3fb8257176a1f923b5cd7d104600040e2817115621e643f2876b1d2237323ccc05b00ba0a4416a80011afe206a304c41d17950f6e02d80591b3a2ac20e2cc2d0a5a182402f8059001e006c1ed81c48c13182402e80590fb21e623a8c3f31ad9182646986090ea1234e25080028c130aa461680590a6a11bc30442c18b360b0413a46b186be2f9a267c4cf032e13d2261c2590d0239ac37d81ab098613d2335cdf91e7a14da333c6670cd50fb63588366810f021c1f6489d9b7637041c38dc4908316c442040879d02021a44bc469084d05666e58424803b00740ac43ff8b3610041ff802a81e31654078405182ae014230fc5dd0bc22a7a018c0b30c3e00c211fc081047d118602c803d08c122563bc8447935606cc0db8a02868f0d1c223889d088a225a223c44708be2a1a1a3c89514fa114c5414065868e29ca018c031018a04b403248b991662b2422688b891a30f2c461c0cf0131) (ReplayFast.packedGroup 6 0xa2600389b50a4629e2143c46708b622fa13dc5230a3a1b5413d89a713be095c7d4427b800e26c428e89b484eb0d7c27c4217869e13ca101c08f079507de2648fe906662d8a0f0ccc71229076e1af84f283b316a414c85ee832711dc35e400783262edc00341d786be3d0c20541a989f20d3c1b04193800e089463a804d099217142d48ea50a360d3c5b1837f03b20ffa0adc56f02b623420afc6030b722b6a0adc5511fad00f60ad8098800f001c081803c800f001c0af803c82fb157c124415f8a3615bc2af815f05d60934752817d1c920f3a0bec5ab0b8a012c20d834d06fe3b3c19e829282d70fe40c9415f9d4a092201ec0071d4a146c749856f04a2157c05d803d029f05f408cc497097900f6003851b1d260944752856f0abe02ec01e8145078900f6003851b0ade157c2a88791049a00f440e81190d4218dc0a7848d0d422a7431b8f130e0a171c23d859f0e8e0de40af82a312ba07143084119800e146c74982511d4a15bc2af80bb05d609340e18791007a171c08c41578a96266208cc5c51d4a146c23a8df506ea142c065835706fe055c14d81190055058e13d8b1682bf146c291851d113a27b424889e882b7028c339415789aa055a01ec51b000e00f440e86a11e6a10fc0ad848d1e35056e00385ab02b6044e25e817d0225056e2e3847882af076400d8639035104562e28293052a076c08c8ea8814b3a9428d8e89049100f67a2803d1e6216ac2e28ea506920d6c20b837f0b3500f62ca8d72800f07dc0038c7f0aba157c01e80a502de001c63f855d0b8e07dc01e855f014a058c3c6816902da12342a882a90b8a0a4432c82950c420764285826302b6121c21f814f0672073c4908cc30d1e34aa052c5fd093d00f60fb800718fe157413d85510b563a9428d811505aa17f401e80a503b20a2419e82bd02be0bea052c03d1d4a07dc00385c718fe157c2b085fd022a0b542ae827b0aa20aa428d83731da2057c06983b2807b3a942e281f7000e171c63f855f0ac217f408a82d50aba09ec2a882a90a360dd4285850102ae02947688297063e0dfc01e815f887e1734549870d0e52073c38d415784be10e208acc7f03ee001c2d585c50a36055c0ec85030a160fe4787859b04c60ce41ad81150761056e2d58ea50a360eb417d83490801055e2e382a905220b9c0b5403d86b60ed401e84228217204439240f58bc2251204dc09b01ea147c37040f593b6112c4ee409b8bce111422b84fe800f07dc2e285c70a36026c003855f06ee138c287847502bd001e003809b03ee171c752851b0216007423a815b051609fc1448d071c42127c051816302d234a403b80dd1b3637d413f8d4301920a246c5828b1a0e055c13983750a160dfc6d283d70462349c07a8121007a32f20adc09b0b8e11d400e810b000e07dc28d815f05522eac09e85c5050d042e003809b0b8e146c085813d9b1e10b2085ce21093e05b46f940e385fa02ea003c09b03ee17142e3851b08ea001c2af837709c6057c28740cb822a0ed2003cfcf04f6026c2e38475003a07dc2e2851b05522eac2e687010e1a1b2435480cb01ca155409e8da503b6001c2cc825f05160a2413a8d071b16085c0298231190201d407140cb9f9e09ec04d85c7003a173438686a90e021b2423a82a91b42366c1ea8bab03ee3a9428d80cb000e097c309828b0512361c6838d8b00f208a4029815701c6142c1d982fb1b2601ac1bf8c81064e1d52071cd8b1b42366c1ea8da514de056c39480c90621001e28d815f03b22eac2e28ea5000e142c17d83fe800f17145d5851b02be166c1f881d91b3636841bd82731d4a143c1b4837502160a3416e8d071a86001c35c864b0cc232f4071846117960ed20afc50507660bec70240cb8136171c23a82a9003a366c5d58da11f9e07dc1bd85c504e6146c6bb81d70a2220e42b0843304be184c6c380cb0cda1aec0038d43156e0a440af8aa683af17142ca8597052e05ae037848281db0bcc076410b9f9e09ec2e2829514de042c21e851281db0bd405d409b83ee31fc2ae827b0aaa15842af855109420dec2e285c70a360aa40b581d90a16140c076848d0d7a10fc25c814f0a26075c101830703c20a1c131828b0bde0e6c1e9809b07622f2c6ce43d3918a236445184dd112507865bb8ba3174a2ea45ce815100ae03241e983ef00f208a430341d79d4a075c146816f043e0f8c43740ed83c2166425e80ed090509ee2d7864083c33a9463f855f0ac2171c15485c5097a0784113829483c33a9416e84bc83af097c13d416b8b8e0aa463f85610aba05ac12f826303ae0c1c148816d154d075e63f855d0ac2171c154816b04be098c25e8ab71d320a420b5c5c7055231fc2b0855f0aba15440fb85c51d4a0a4c14b82d502d604741d186bd043e10fc0f08a9303ae26aa394c9cd0a3e2aaa331c9a30a3e28ea320c5b10a272bf428f89ea884b127c0b4848683ef10942e382a908f222cc0fb44258e5221ac2e3851b0d7a10fc1548c7f0aa215742af86a10b5e053c549848d05b6144c2cc82550b2e097c13186630c823e9c07984251c9a3ba472a828b1b3a3b740e645138aba1a8421f855115260b540a7848d0ac2157c2e28ea5052a089c25e428785520a540b6801884f709ec14344d38a2614441f284d28aeb1b5439b851f0ae91cde4e88445139d1ca62e382a90c32))) (q (ReplayFast.packedGroup 6 0xd0e6b283891acd0cae50e8aff15da110c5694325864a118c22488cc864b23542288af685e7307c5ba8c1a853312ec260852d0a9108ae233844f119107ce32288f6831f25ac244897c829715fc20940018e9a0d7c36b81bf0001036e799853717aa08ac0c740ad815a116c2278a48815b28fc2228a3c814b07cc524844b149501562ef859f01ed00e6009811e806f00dc01c80ad087e2a9414b8f41116d00e6056845312ea00de01b885b015a00dc229892a806f16cc04d85cb0e061a0401c80370bbe02b42e3814b0a9a201402a84071f3a187202ac039015a026c01b85c70296036c30e85b30b961c0c340877510e900e6056803900aa026c052843f06b2174420f40a5887e0cac34681ab115d01560568039013616cc2e587030d0210fc14c844f10c23d140798f9d10b100de056809b01b6029430e85b30b961c0c34085c70d1a3e740d580371faa0bcc30c40378b66172c38186811f3a1a34380868b04ae015401b40a5887e0c94052832b910e113c44543258b66026c2e587030dbe10fc12b87ab01e6109c1a08df906be10fc2e38973089e02940ac40db815a00e4229863e807300e4056846708a610fc19280db12b10c9604d82998b66172c381868112e6322c1a0842701e63e7448b40db8a661df201cc0ad08ca117c4b380ad0b66026c2e587030d020c9414c4037806e172c38181c90bbe167c2628f33191606bc37d80db0656183401c432588ca119c2298abb087e3cac3cf888c8533119422985b30b961c0c34086df087e22345798f9d01e60a62056c0ad126202b404d85b30b921c0c340891d14ca3e7447781ab036e03cc73b874d130502b6056885b01360d0c056832511c223dc48685cf0e1a1aa43848671062206c40f5812d00890c96056809b03b22434497832511c10d0e0568924864b13142a581b707b102b6056809b064a0d0c04d85b30b921c343548dc907ee24821a1c5b30b921c0c3408c3286732d6c39188a4864b31d40d585b30b921c0c3408a6512210bce2998324815b16cc04d85c90e061a0417980ad1faa3e7448d40ad923616cc2e487030d02299404e85b30b9216ac380868b1e1a02b2179c09b0b66172438186df0e0e027404d85b30b921c0c36f827b9bf20d041e7822104f5050e3af8912815b21a44b9894f103e24fa00fc01f0285008601082f28037135400d405b859e016a053c0a70159085e2668216864f0fec6cb410d80a6043217ec4890c8d0bee065864285eb02041a542f3802a1132175c5e10d0502b605683ea85cf0d0c26384e6826704cc2a582d7929e21a40b9897a858f1be448c42999bf20d04213429788ce113c465428d8246346a145c36919cd07ce22b8c8c823716c42d98a84814b0d4c3488f4507fa210c1e7409b8236026c05281f304420a261a983ce83e738f408dc19102362edc052411b813607cc08d827d859e09ee01785ee823712cc00388410a36046c2b785510b8e2a4c2fa9003114d07ce126809a82870b3c013801307b60b1c0f981430175064e01a848482c719d4494411b800e046c0c9851f0e52058c16b89ba8327001c4d6851f0235058e4e2851f1535032e66f8cd4813702945db809b0196058c46e40cb814a032c28f819304f610fc6e687030d020a2213dcf410d7a15920c9c007125d032e06588ed014a064c21f878511bd064e35e8f4102af064c3e089dc8197001c470409b8136032c0ab81638a3e24120abc157132d032e2a6854f1305026e065809b000e281428f89908197032c052859f0a36363c14b86111c22058c21f86bd1e8209ec13e851f05131dd448d427d84fa1bbc476427d8b3e198c4d5828b134909ee144827b0519058e0038793162e16cc0b189ba84f7001c13d851f125d09ee4cf84091369058e003851f04fa1c4451640cb82c6026e28d8d8f052e02947af843f0d7a026c1a980ca82c70a2428d8d8f052e029458a8551000e171c2cf87130d3e09ec1a3851b1b1e0a5c0b1427b98621b641db827a852f17742ef89f70b390a360038d8d15010a260038a8b0a3e26da13dc3a90a7607bc53640a58a3602945e6827b05110a2e3898dd30d6a0b7c254871c85130a344ae41c5838a28442a68acc84f7146c13d851d0a4623b213dcbcd014b09ec0ec80a5087e171c35e808a8327122447540a584f631d40d58007014a249c3a08912822f12244c040a58b8e09ec63a851b1c7e15bc0c98007014a171c150847116ba364c1c38d9a814b09ec63a81ab07ee16a40038289049a029455c8a75156a282c08b8a7514ca28f208bc67f0cca14347e88a94814b09ec1498289014a10fc22b86bd12b5029628d827b18ea08942b78551051206ac1a083f70b52029400382a305161d0451f8117148d0a26126827b05260a24291827b18ea0fdc00381ab13ca26cc4f08993137e14342a681ef0d3219ec1064289849a09ec14482938b523f42145ca9d0b3e0a2c49842898a46116c003827b07ee31d40d588e10b520a24052c0a5092e044a145c8f70a9a248c47b81ef16ce15fc78142898e8224744c789ab13423ec44d2427b832215d4350827b05260934145828885271a8414980070a3a147c4d888410b9a1c34354851d1b92251a149c24d04f7001c149827b14f228444ea8a430ad21d02145c28b10d509ee14980071082148c13d887685271474146c51f11c90a2e78982df0c29) (q (ReplayFast.packedGroup 6 0x1d1200cc0bf0aca006472787450152078205fc0191f2d02a63a1815680c304b41d040198032213416882cd03c2018440e839a80c31d2401180610aca204c3a28007155206c40ab40618e92096401181b9066239ac3a2868518461b8c0ab851b185e20c41a08e0b031d006600c8313031d006603081570032008c0f082cf0e9202fc054839b032215940db85d8832317142f684c90e62077411d8a5b037a0ffa05fc06102ae006401181e1059e1d2412c80bf0aca132440540bf836e064441b406182ae006401181e1059e1d2412c87450e86001c2b28bb701161b445c0401982ae081418585c50bda17a40f081b107f615940e1842904d21d1424480610a361754081818510ce28dc05f8d8f17b6325c651812700323212030c48903c206c43f8866f03d6079c03081cb0206219c51b806303be14b44ad426983c20fec2b2896704d21fc4351831102e6218a134c51b1b1e09a21fdc20507d109a60f081b1040a09a41f4cbb7069509a64b381e1061617a42b281c3085225b41ef8473030a38ac2af8ca3093e09a21d4c5bd0ba9050e0a1895683bf32bc5f781df196d051e0a383a882971b140a5420d85b608321e2cfd5010605521ddc49118d21bc2183c5a1060d0ade1f484bc855f0f1412f8767055e051412442af87760c02121c2b704860abc6588a00848727cc1578a208173132429385bd16c6192405c824306f22df21f8c6810d7e09b42c18be08663001c19843ed8a56308a0c4c5c50992085c5e684f306c62d8c0c483ec87df1344180833b16dd0fae14f85bf05510f66248863484cb099416543c985a6066c165437f8a560c921bac5bd0bad0dbe04d85af0ff5034606883810732305a097c525064904a62d286fc824b21f456b406d97d601b40948125025e2fca094c06d02522f62068cd49071e3052013c013004d01c6068807086cb328460c812319d509863d1842083eb14b428a41bf83ea09820d4caad005606fc0d442bd8b2a0d9415e434f877e38221a5c5c5044a149463a81f7009a062218fc4cb1a2508ee1a7836306fd006600c859504750c1e2d185a514990bf621a856e857306dc58c410f85a2043a148c4910b6a17743998eef0c35008e011890283e716840f9426984d212942518d2e84d334cc2568d6e83e70d140f9425d8bba1cca0a7c14f10e206dc43c4247802e091a122c81907b108ee037834c84072ed458d8291063e091445641fd8bba1c62085c10b0de107ce1ba85790af61b94276419f94ba1bfc527418384be0bdc733401f81da007a0b4c3f90699053e0dc88728047122447f40118022008c1b383cc808f0efc02341318a9e0c1a08bc4b1033e0dba07ac23b1a261a6c2a882b8819b02441b340c39d4a0efc07a82210795020e0418313006d020e041809b0a361e4204bc3530c9e11a47d08897098211f406683c88107025c3578082812f020c6188117012d020e1268083018604c404bc0c3121a23d45cc88de8107020c04b814f018607f449a84c50b66152c26d868f1bbd053e0fe8083012e2482041c24d010504c62a585df03e616cc12b883112060bf447f40838106045e061811704ae1d2c41888dc822f23dc2ac89228107030c2ef84c51456243c4868915122e097404140f5877e17bc2c585890902121c6898169040610d2061c24d018603d408b8645140e1e243464117822e1704134411783fa045c3bc868c81eb030c618891d026207f449040c383fa03d40468183029e07f406186451215060e48e81e10186297c52884570b9e1c0c0c18a030bc62fc20c1ca5f08ae060a07ac1fd011a03d208bc645141103d626d834b01ea032c218890681eb0fac098896f126a045c07a434b91ea243c48689151232153c2f0834a87d7136c065854f0262242a0fec24d03f90f8e0db88ee83fb07f473887030dbe136c04e8707123a053e3228906811b053c752825101320ee4124405b877e10ac02d8595011907f61268e710e061b7c26d83e30c62134407283eb1c82094429781fd002a024c1e78341013a13ba1f5cfd10b16344c79085510e5d0f8e26d854f11ee23d404e868c85731cb45e8429981ca067c15c41839122111c0c1424f81f6093a082c71f0209098e7528298801f1794007426189aa098208ac26302290f6e2da882487b305740e640838b3e11143a8407f80fe020c24243d587aa114c22788ba87ab189446743d38bba177c58042f18bc2177c54c42ed87f23cc476f834c84c3098440b42e983622aa2087c2ed0b860bc207fc3a7098103d62d987fb021e03d2061c2cd05d203fa043c0c3010d0f0e1f988e885ff146c77e809a81c70bfc071436188ea37d215cc5570b82362426882b8841b083433b830c81e3165c078430783660d8210cc3bf043109161228306876b168470043b38aa219aa1d6cd3b1aa5027e041809f01310c1e604830709050ea601583c30a8105662e3822b02b10e6e08b896e847708ec1a48dc686ab0d041aa405982e601621a4c1ed02721faa161c2c302ce0b221a3c349068e2fba1adcc491a8e04b4660402980520d6a1bac6cf0f3a2d9c371840486b7135c1ad43738bba182a1b4c5a10b4622fa1b0c5a110590d6e7068542869b294c241434b8b660bf2146ccdd051a319a0d0c23503410d2642b812d024e3252013c02706cd0d1e3e88c04864b1554180856b01c903e607c88b30649) (ReplayFast.packedGroup 6 0xe0c60f406786b2019a03fc55507dd019e2948eca80a3149c1d4404b9f860fe47988043038d010615780828073305c0908bfc805b344427a402598ea009425e8ea51f2e19a41e583e102320054016824905a500962928024806b07bc1064025804a3a4c25c8c750b5200b40898e1a805b08747cb402598ea16a425d8549064217bc10e80aa8043132c2d485ef0042088433480cf09ee0d8c0494021877e0f2a00ac27d002a070c64885a91f2e04145db802100fe00d40c98481078e0aec2c884f1040207da010c0151cc6008400a827d03863e5c2d48fd1020a0ee423f8525033204f41e4402184fa00540e1810511a205bc13e8015038623447cb8bb70b523f440828e3f03261254249849706f211f4292819b03320f245208240802b31d400a802500ce00d423f847d00423f44016803904be32cc147859b067a13ec2b74039804200d423e803900820684284856e8083146c0254039804216f40d0402d84fa02740164031912a27d451181b114c500b60408015004a019c01a847f00423f4423e83b904fa027c15580390082097c65982f701da02f41e780bb0ade152406985071caa127c25084c1005a080c05f8050805b128413982830142201c05980f101fe00b40188bdb192e04ec64240bb807209f400a8025013e01040338035077a11fc65983cf077203b405d82890aa6069205dc015004a09f403383b9077a00d423f80210102010465982f700720f3c2958fd107563b4c24f84a109821d5c15480519a56348463d8c2119560534096817a809700dc05d40418072020400a802500ce00d41de847f00423f4413e809f05560f3c02886a704ca00b41ab804b0082031c2a482bf017a02cc07f8031195a32a406e8bda81ff348c68f8c0701bb0e7c0f188e48063036409f865b0c5e022463c8c73179e078c01840b3995e34d46928c7d01663ab435b40c7806e146c29580ba80a300540128067006a11fc0108fd1006e15bc28d8051085e02ee48f8989130a24cc3a588f080a300540128067006a11fc0108fd104fa01446ee8f5a80a300e41e78081002a00940338035077a11fc0108fd104fa027c165826504ce012c2b783cf0756047c14f82771a42359c6b18d611ad633dc6108cab01ba031c1eb812300a100e6040827d01fe02ec0678039012503fe0338015004a00d423f83b904fa027c65980cf01d902ee13e8015004a183c0338081006a11fc0108fd1013e033c7ad8e61057e0b2c28d825503020a7c13b8d9d1136226441b8884810300540128067006a11fc0108fd104fa328a036c243171101760a78136804b0efc76087eb09b2151c0a3814500ba10d2010c5ed0b1a0b2200ac1a7059a0ad42f68067077e05bc01a847d004209f40a083bd0772020400a806d04663184187818f19463a3c0128f6f079e034c2e0849f09821d5c235811d05522a9c6ce803710d901b61448e6104c100560d382cd04fa328c0d382cd0bda019c1df816f006a11f4010827d077a0ee4119808103fe00540128f6f09fa041c05d830f043e033c1e78367074e03fc715849f0b86047c01b806d10d9069e71e8067077e09f40b785ef0b1a00d41ee83b9058a0be401083bd0b1a316c00a8e9f034b14b41b3416f88fe00d2010c27d00ce0efc63081f9034e069401281410772020401a847d02de00842b78497047e08e42a48249019e13041e78ee90a2a39542de8309023e00dc15082430fb209dc4dc416f8ade17ec2fc82c50bda166a010c27d00ce0efc1de803508fa123463081a5004a00540a083b9076e07b42b7855100420d3421683dd02da0e442f685851ede00dc2d685bd0c7a302c0f88019060e1b3c1b986e9161e14e45864021834e069413e814103da127c13e848d002a028c1ee816f02da024c166858516c60f3c01b85ad0b7a008431e81e10be61c944c481c90a7507865138a670c9a2c32033c3cb04fa230a001c5b509220fcc22085dd0b461ccc00181fd0e2a0dcc30d815101921b341eb823100ce10ea0efc09b1915010e0218c38833f11bc35e41918c620c920c7c4af19460cd20c3c52905e902e610b80b882c716f429585d682af14c41ba413790fe223c0d8887681af035c69e40f5807e13d206fc33b078d0296052819e817f037c30440a98ca204da011cb650bdd00660f08157003202fc2b280830e8a008c2a88e2b0546058c290874b06fe063a011c019017e1594041874501520e6c0b180f5031e061c4268c5d0046064432f8748832316dc1708570830f02a41cd8019030e058a07ac019017e1594041874501520e6c0b180f50e92197c426818797a21cb435480a9073600646e4816281eb16dc17085f50e4a1a5415683490ded02fe00c816301520e6c2db85a9017e03d43a28c5d00463f443a482e1030e17d43928695055a1bdc28681ed02721fac0c74187817e16a407a87451fa21d240f08c5d004602a41cd801902c6154418f818f0a1a1a5c708877502ad03d605f85a901520e6c00c816301ea0b847e8874881eb02fc2d480a907363f447cb80f50aa20c1417f8219013503d605f8f9705a2008c0f085a91fa21d24054839b063e055c04d82e8817f02a41cd801902c6213405f8745006e132c07a81050e9102fe054839b0032058c42682df03c2095c7278157030e008c16787490032058c50c81ab03b902a605483f70ac902a600c8083085e)))) (q (q (ReplayFast.packedGroup 6 0x31d40de84c914b6006c00187030d0239ac2d485c504d609543b783fe803710341fb852500061c2c5db8025123202c42e38471011613242d480070312368c055801b01d61e6c146885881631f3c3e487df03a21f12001c003000e173c738801d0c620f52001c0b1000e000c2e740b1800e173c0588d89116502c600385cf1ce2283a001c5c3093210fc00e8f7f1dee0b7426040018002000a057c0010219011e0008278801b00040064029922600a4022c1b711c900a600389130c8a00a42d580af0e0603c2014c4db032a001c0228a47015a16bc6c2891d01860efc00a8029008d0116003804501da1c0c0a18e12808b136c0ca8ab910fa03ec02240af8d0239ac49c8f0d11f901ee0b58f3080f301ec710852b1afa01e41408bfa812b18cc7e7407b9c420c5c6be40798b763f3c2ae852b09a501de07d83f080eb2464535814c80cf126c24e824880bf02c4138405b82e6259a016c2a90206061444181468037075c081400180ce006c000802d0e06017c08f85b1000e20d432287cc80370004016870300be047c2d880670f660004016870300be047c2d8801b00ee01e402d81830ffa1e8441a81810f99016e000802d0e06016c02f4067800200b4381805f023e16c407683f71075017e02f8797005a1c9438186a3000201d46e6843f00ce1ad42468fbb02e212a425f805f0f49019e02f8001005a1c0c2d985cb0a36006c27287ae80bf00b4381801b000201ec04a85b31b9a172c28f852300be213c413802500ce1ed204ac07b005a1c0c00d87f30c6205ba03dc299003501ce7d9830c80b703b408f85b1107500b6016801b00e6016c0af402d805a025400d402d8d2a01ec3ee865d005901ee03b869500ea01e4158802d802a043c3df401b8036000404d878b005a3cca00dc01b00ee01e4067885100ea0004185803701da1c0c34a82b1002a200a00dc0010136006c016c6ed0e0a02ba00dc00100ea0c2c01b80cf00ee01e400d85730b02047c38186810d2a00b463a81ab056609ac00a87be805b01d403c884f19b200b200dc00100ea0c2c01b80cf00f601e429f85510036213c0ac870301d9056603a807700f21a54158802d802a200200dc00100ea0c2c01b85c500e616a42648525044a00b400d823b07fd033e06787030d2a000403a830b006e388417b83f702b1017e000805f1ce2146c0c8809a82df00042d780ed034101d602f8773000201dc03c818f02de001c076817b104e1f743d78dcf109200940bb81b700ea2d0c4288041101105be0c78001034616cc2d7816e8347017c0d0c0010b96146c0c9c3250135063e3b9800100ee01e400a8bb7031e020c3d487d510022d0c0d8824d0f75063e5db801500be000403b807901da05dc0bd87af0fba20240c0c1b7168505ee40e877282ef000402f800702ee16c441a41778b9600020b7c00101061fcc1fb87ec82bf043c3b241598faa1974400405f802a1db4381869500bd043e34a8794819f000404d80af803a173a03ac7071e7a3cca01ec6931d0d0006000807500f21d8401e877b0eca1d6c0d8820b0cf238440578270807b00f4000815880bf19743b240018f1e00045ee876c80031d9402f80010ef602be07d873c80031d9402f80f30cba1a5c70880010f0e303c3ad403d807a1e3c0578c5d0ec102be1ef846b0ef61d9439e807500f203ec10780fb00be1db4149878680bf3c9432e403d815e1e3c32f80cf18ba0efc04c80a3007a017a067c0cf18ba0bec3b240cf821e0f7a057c7830f1e1d94067815f015e1db20afc65d04b21a5c7088bff0eb5033e039876105a2033c71e87690ef61cf40af876d170a068c32e415f8b7630fc2468cb50efd05662d5801505a617ba0a2c1451231053e1d6836481af0c0c06b414d84d624620a5c2c71221051e0aa8c9a80bb01747ea806903660342092cb590bdd044e123837881f300940e1401d887e052c21f809b0b8e00747a080f91162051a00ec5c7003a1864458860502262edc0af41138bbe04940894147887e0fe479f8f4108160d040a383d5065e08aa0a5caa5052e3d040a3c86108a62562092c147087e171c458814b024a0cac79f8ad5029a053c227835f15f5053e1af895c829b020c21f85c7029604941958f3f06823cd407985e9013616bc07687030dbe139c2c087ab123904960a5843f029a04942d781df06823cfc4064125828e22c421f809b0b8e049479a8f3f01e60d043738a5703bd05360a3814b004a05620a5c147087e098a0a3c43f0b8e03e47a08018828b38c449e413f8da63c4209ec5eb076a1a2432a413b8baa0fac2ed4137891e215208fc0070b9501fe295811f10c216f41ef807f05b210fc440887b0a96053c034826e823f047c091c46b07bd047e43088550a42169c786885d10c606dc73586870d8a1a14371834507ea13ac2f48ae4823306dc138862d02961a1a01ac54d0069044e2a5836e81a3239c07d88de81030344040410f976e043a083c531020d043e2988473020f09d4358824d192239fa082c12302ed03fe157862a812b005404a40018ee2000207bc5e1098503c66e8895881db001c73840dd8c4e259a067c29d021d031e180855509a22dbc715833a817314ac05c8c74817f24742ef80f6817b1cac77b40bb86863082059c34705060d6a055c217035102861f98b78813f1edc208409386722442040cd551a9a) (q (ReplayFast.packedGroup 6 0x1f6789807c810f020c00a893f001e021c49782e1130d021e00a80870e06020c014822b01e2028c09c808a810f020c014822b001e210404385c881471a54737893e81170fe400781c70906026c2468721130d021e28d8007032501d62168167090501b620180fb01d901ae231802880c307cc0144047868a00a201dc70d0d523a1a019c0770da500c61398083129e00c41398083130e00cc28d8273022e00da019c273006e16cc2e5870d0d5202f41398083130e00c616f85b3197e146c2b7855105be16cc609402f92ce28dc48c4013806600c400985a90b4e16ac01781c300462c7c1218a0d08ee2cb2019c01300660cec0358396806700c400980290b52169c2d5803b177e0e7c1ce8bc3178211c4017856d0942070c5e28b8f00da0f5c01980868077004c01485a70b560e2405140318b5208140e180130f360814030806d0076004c2d485a70ada146c01485890b0e16ac5898b2b163e2ccc12183d700e600c459280750a322ca411a8057070a3a3c7b68b2d062e2c742388b270192054c2508231008d01b6009802900da2d241c48397168d01b6009808b00da004c01485a70b562efc051c38d08ee2f1a045c0130052169c2d58389073a01d423b8bc080eb004c036c33b00d7188c1e3403b802600a40358bc9169a00ec3568b310c4601d2035c013005216a42d3806b01ca026c1218b3d172200ec6e1406181460814030806b0466004c2d485a70b5601b47b684c10032022c5888b9304121ce4121406d80da004c01485ab17122eac22d86530159028e00986b280d7004c2c485870a361e4463081410fb50186009808500d60e5c03080291bca028c1c48ba1040e2e42051cb23040e2c7a035c085079d01865c78207173d004e752852d0025008e069806b07a20f3a009c5a700263a5405b80d4802702d406a80a300262ec417e809a802702d406a80a30b4e161c2c682a9054a0c5c0038b8700260a6c063863a8027169c154831717720a9413985a90bda0a1408e87171736004c1d18023045a38145ca8b31018a018205ac5ab01aa169c1bd85ed0b161cd405a80b7054a0c5c0038003170e1c243388103004602e40b2816d090502e62d382a504e6161c2c68b710536033c08281cb03d2215205bcbb1000e02e205ac0b7016a161c2c683230636089c14a80b881ab169c2d485ab005e070c121810302aa2d4a063c0a30b4e16ac1bb899d056e0d82051c25101aa034c05185a70b5216ac15487e11762031c436885500e6001c28f81e510b2226446c8c8f1155031e2d382a916ee1f8409680c70e2e1fa2063c0c716d5033e2f6812702422cc4701802280db16a42d381c300d902e62d485ed0b4e16ac08180b8818f2c940938b7681730f140924075872a2ef2022c2db0e3900a603a802907be01144308913020e11ac0a18e310202256412c867f0d1602e41f68926817316d41708e1e80eb041c4a388e50202244c2ec8029035606dc0ee895c808b244c0228075005202e46118946817314ac01440458052033c01480b1021e011401485a712ba14ac063886101720444086854b1e1a2a5a088c95b12b2169407589628173256c0b980b90bd2044441086a5062104461fc80b8808b00a40d581dd0089043e4ad8029016206544ae88e5181e218434081730d4638a44b140e98a961b0205ccb51005101d601480750172257203ac02911ca244c0db886107be2564239810f01d204445658a7700ea24f433f82e103f50446493811112c60ca449c410f9862043a022c04512b9043e0b18028821b00a405880c7038904064b180e98052033e0588194809f174c6b8402992c2013c4ae80290105013e012810d12ba013c00c80e90ee21b5c06740e9821a2574027801912c2040400187030d02244c47e8f2d01e603a41384101820204344ae804f12c2026c49385b30b961c0c340801912261e7c796404f92c20404087859f009e046c00187030d56257c2a688fc82372584080809b009e249c2d987fb0b961c0c34088fd0a9a24743ba88e4821f04340ec895c821b04044b0859f009e020c0018705021a08f4308410d82562582080c10112ba2584041810112ba2584014c02910c1041e00a8938820304040ec88fc82031494102834e81d306c447240bf8f3630a2039c5c100e602fc2b380e91e462edc080833b0955040600d8072817f01cc033c01b00cd01ce007810100ce000c38686a9017e01cc4a740bf8202019c0018703116200642cf80bf0202041c458809b003225ac15c88e6820f040403380030e061afc36f88b11b12065400c83a5193e25d205ec5c1017903c6041891a8197388416a818c80cf00dc007cfcf001e3e1c033400f916200647e7849d093600541fb81010136007400780f10aba12d4041811b019623ea078c2d11f462d5c078824b078103c62ff825105dd003e2f085df05e23ad400740b1976e02c2075c5dd1a1502c6058810701d502c605883de81db006409440eb82ae03ac29880ed099e0d2c3988c7506ba0702076c15701d60d2c39884c901d903ae07580f10a4a163c5db80250dd503c65db8525049a04ec0ed80b081d71494727835f01d613e206bc88301ad03b611785bd00a23ba40fa40eb84460f3a067c2bd08f2102a058c02508e502ae66885830c01006e5db834b003616a426485c504be296c3b183ff037a06fa00dc6d107d2) (ReplayFast.packedGroup 6 0x62006c0350002093400680ad059a004402b800f0a7a00840e1802512320294148400d801e0004126800d0426070a006c00f0002093407c8001049a003c002802d00ea004402b803b035614f47b8800d00e60d2c001402d80020934024800f806e026c000824d001e06c403d400f8002093404d8b8b005a006429e80210c223844020807b0eea003c2e280fe8083006401082eb00a500b604d80250176000404c81031955007606185eb0d12020200dc5a50bd61a2473584a702a21b3c33d81291bb6084407e822901820224172869d0c510036033802108aa0182000c02d001a0004010801b021200d405683f316ce10fc13180a280370094001853d0022008400e86890036178401a85ea803b007471880fb018d007601280030022006e02085dd006a0004010810b00a606e4090400180aa003400e8083006e00d429e8011004201042ee86ab0e4a1b0400d804102f2000200ec0b7006a0d0429e8021004a000c05e803b003a04241e785eb010a19f47de40bd804a031401a80bd0042045c09440b7802209f40618037006a0084029804105b6156a010c0210006153c05b4021804a0494010803700361494006801107e6020c029804100aa16d42fb80cb0e49008601080050a9a093403d4125804200142a6812184fa01ea08fc2f3183203dc60b411d8b2e164c28883e70659046e06c84e8822f004405ac313016904565f48cd701c23322088c6a915cd026604c80bd021f00ac18e8d7c8133048c1268025003e04440bf80990676043a088c12301e60c9c00f8025097a3ae4087c07d049a1e6c06281c31aca30840788d66821b04346a78d5901c23062086c10d01e2040460f410d982e038c6aa403981c6040401c410b8b4204f205dc0bb000504262ee88b100ad00a61b58028820f0db4014410586fa00a2080c387005103de1c2802881eb0e0c01440f1871200a2076c38d005103961ca802881c70e7c01440e1871e00a206dc38b0051018e031802881b3148401440d7872600a206ac3810051034e1cc802881a3117401440cf873a00a2066c4510051025622080948197169407b40018912000204ac489021500d604d809501960c4c0028035017706cc05bc07b011b02dc015403581760254015801500a602dc03d8035011a015205dc0951162010204ac095081a006204ac015000600642f48053013600dc00f80290a4206dc42983f506aa0012040ce6b00a501e66a085d31aa1004e0408028802303346c480951f9e22c403c8013049a004471e802c8023087463a801107c20f2a008c2c11f0e0042009cd8900f21574710823700560c542b78525018a070c066825301a600a41cb801301750336710802b046e088418a8e8e81970094001c003130900b6001802c818f000c43640c58006090a061c0030c3d02f60018154816f000c10a40b5800607c2056c00314a9026e00188f08107000c4bf407b8006242203ac003147101ce0018a2e80cf000c52740578006299a02ac00312a5014e00189428083000c4c6403b8006280201bc003123d007600189a88037000c4bb400f800624ca006c00312d900164c480038626000c00d80050007003404d8003001e261c0018015127e246c04e8aa8801f00340018987001e093413e8003003a00ec4a7401d800624fa007c24d006d0036033801d001e026c00180cb129d001e00f89e0800b2edc0024003808209f405b80b5005202b404180030e021b2438181c90d021b7c0038041040a01542f482e7031606ec05e8df9068200340398f3100f6262c00e80f3076e09b42bb825b01b6014c02b843d0ff101ce00680bd0106000c38186df016a00a464f893a801b02f404180030e0601542f48041015a001c0c586df1bf20d0405a8029193e06bc0dd82e70d2a1a0471880f31e6201cc03a89490eee003471880d91c8e25ba006c0190942122c006405580aa02f605b80ad0106000c381868112820f8c73540558106000c02a870281730f2c06683c6816b02d405bc0c30081010e021885c816b007c056808300061c0c36f8007008209f413d86811cf2384c71881b7138500ee01d8002815b0c4c0158083000e000c38186df123a37e41a08845008302d404180030e06001c02087f1123a0efc4684041816a241c26d809d11ea02b4020808300061c0c3408e6b11f102d6041800700061c0c36f870709b60272056c01505a600aa051c443005100f601e8e46812f034442a409182c20ebc01440138026145a047c013067d022e0098370810f004c0ce407d80263b3a03ac0131bf901960098f50809b004c19b404b8b42158a021c93b01f6243a00fce1d1b12012c7a0846906a63cc400f8289002a01340328e49049a010a032c10902d1013612282ec80970d4c0254043806e0a9c06b403184fe0cb2015c0130bdd007e00980430512023c0488353079a0f1c7a08f3107f2387403283b908d217c4015801f0d5e0aa408a80e30061010e1a98f310512025c0218d891c9205a2024cbb7038500c61fc8e3700ea07340708148800b00c426480310b8e0764024802518ea14941128c91009a03d40e0819700520054419821b08e20cec002404980621494009803106a201f413a8f851922021c2ca858f00923cb2043c1db006101f60ec8031810601f4018892e80fb00a4078808701060a1c007807d0e061a047ea8f9d125d))) (q (ReplayFast.packedGroup 6 0x13479a841f01e6021c00680530002032402480c71d3a018416d82e3010a029404d8063019a00246008c55035a06d40148107015d01261fc804d0632014479a40138042013402b8f0f067607340378075009200c420e803910ba004c08684a100b2020202bc3f9004201342508057094201d4010804d00920fe402a810d010203d4018841d07c2127c0b6803910ba01661ec80a880af029c212405587ca0cec212405198720732024c4a1010500e601c8049029d00e608683ad00720d1a019c0710981002e0b984590066002a027c0b300a9013604c8054800700b4001403187620102001c083004202ec06d84b900060cec242815d01de09f401080bb01b6000c19d84b9090a057407780db01aa097c06b808e8007015405d80db00061bd40208103001e0354018803f0682013404b801b1faa015c03480b9076e0c4c2b783b31cf100fe01f8049809204040718be480932fbc0788cce804b030c05b896680370154024802500360814084800f0196013c47380d111da237c04e80470786027a027c055040a003c0e181090092032c012801b0206018c04e879b17b5012600d81030032020c007804f040a042c04e8048809f08140e1809d192d009600d810310aa21640d880250032003c024c083040a070c5aa8c9701fa153c094402580aa01ac07c805510c6215442c801b0212003c0d882710d0a1b8c434804f008e30ba00dc079012e01641898e790bbe153402488590362017400c802f1bc624b436786ab0b061b8c3518311004a01447ea81370a36006c67f80e480a30144112843f19f5017602e800f1fa9017603d80571cf215341028137098a1b7434f802d02b501261898e790a9a177c04b820500b20124007807b1faa01740318057086e123a024c0191a020372020c05501220264020804881170154048809907610206072897080cb1bcc08886c680c3019403080cf01ee310a032cc451b4e03b46d54061988e03c46d440598b46169448a40018a36045406780f10001014e010805500b20184035803f0d86026420e841900920194029811d0225019619d806501010126024809280a709fc045404980a60122049cc4d1b6a03846d6408789e2021a030c103007d0096030802480f30184049400180f2000208ac11f000101460288000821f4034000410b80c2052a03fc07f0001042603083ea820b018419c40ff80c204ca07ec06105ad03e66df800081eb01840e740e580c2074a06dc1350001035e03084ae81ab000403085d681972c8400040c780c238da062c06105a5030e23780008183175400040bd8b7e000205dc5bd000102de2368000816b01844a440b180c2238a056c061129d02a6030885e814b018445440a380c2254204dc061139102662e98000811b0184555407188d6000202dc061126d0166000803f002e16fc70b8102807f000402c85350002335c02c819f002200fc0308185039e328201fc0610002016c038805900aa00fc1f980b1011a00641f58e19087e103c36386bf0d121b4c3ae814504fa070c3338cac811b0004030805900aa0fac09a403589c200d202dc07100b20154008808d11e6016c03080011296276c42a829f07d636fc70c801913ce10fc0198f10811b000402c80b10022335c0388b61011a026421f846f0032259c57c8af300b606dc01a80aa813300048068058811b0184250818500c2074c650407b9b7a0002038c0010ea60166000805500b2335c2e983de80b3016466280d30f362fa202cc51b00b20ccc5ae856e80b3146c664811501b603546698e4d198900fe01f808d0001013e000851b026a036201fc00112ca01644b3805b00aa01ac6df88e7036e036443180cd00c601ec01f804f00e101ae030829e80b301840358089094200644a4892905be0162046c0b112d1022653f800080b30f6c02c88bc80d70184250806b004a018425080191292185c25b406b800216fc21f88631c3201aa02dc9150002018402d805510b2116425080190112174c046894b1e2e0eea046c85908b23c4408886da8113018442c8459094201f40b981851aad0216030894a810701840c2405b9232000400b85bf1642245402d885901a2237c031879b00f7000403d805480fb0184488407b98c6174c62f401780c20a7c02a4013803e018400083f90026107c0068075000606140e7807a80270004030846b08da06140e7807500fa3cc400b80130676020675c8f0e8027000421f80130a36174c03c82f301ea34fa03ec00100c211b403a846b039e0614006807b8a560432006cebb001901d66f286c31e6101ce0088ae080cf011c08c4061821e000202dc00111be0364058891a80af000406c80b11fa901566be800080a7034c06a8c528083010407180d70202312a020c04118a2041462c40499b7203d4631404181ca03c46d8403d836e093a01dc0e3027d00de07d8077015100d626f87d2805b14ac00040259292016c431402187be0002003c54b000d007629a8000801f02c4000400382460006001840d0001003619d8f0e800b18d401e848d02720732001c08d00f60c4c0028011016a000c2628001003e00d404d80d902610006000807d0002093400781c3004a003400781ab0a7a0044010801d000209340078c911f0a0b3401685250332066c2b782c302f900b600082af0aaa15140c3812e804b003c000824d01f2) (q (ReplayFast.packedGroup 5 0x2401780130bba00ac0038021018600340db806d0a960c4c57a402f801200ac0038021018600640178009001e030c006806512f5004e004800f0056008400880c30026023400a801b160e01940064013801e007c0088013001200ac01080110186006401c8af9006f05cc01b800c8073002401080c30032001c015802f807a0032015c009001e008400880c3004e2364467802d11ae00343fa803f00bd009e00480c3004e003c00c8313001a2194015884b005e0012015c00913fe00242da8491012a1bc41a0872701161b2c14540278012003c0618019009a009401583130082003c02180ea800f008400780090092030c00680450022006442a88f30096009401c802702e60c4c003825c8097003c00c803701f605cc00289ed0a960c4c4f74049801e007a004c00f001100060008072805f000401740478002259a00cc001003101160008306808700041b440418002211a01fc0010f9500ee0008ada807300044ed403380022b72018c00112c900b600088c48057000445e40278002277a00bc00115dd0056000896880130004004801512f600640168003003e00344b480891faa21a408180fd006e329c0698016802b00040048021005a000c25e80330f363f54081803e801300040068003005a008400484bd0f36040c0198031004e00ac74d803900fe081400a80c48067195c06f400980020c4c008800d003200244b58dd50a96046c47340098626003400488ef0002011c00c8021087e177c2a583c316cd00a6000810301fe329a004c0010032036400482b91ced007e000800d016a02b405881b7017600b40608313087e007c02380d9014613142a5885301ce016c36e869f04fa056a00fc001016a01ec0428019020a028200dc01115f9005e0b9841502ea1afc01d400d91be0034007891a801b00340088920801b000400685a100220c4c010843f123a152c00b807b00fa246442c817300360064016870f008a007c13e8a32803f1684075401b8002246400c8a0304ba27ea006c0d910b2018c00080bb005a216406a8003002201f43cd89210206013c5f782db0019005e01684db040a06cc0e1801701b202fc0318858802f000400883130e1e01f403d80191232012c42c4013800225ba006c001001a09f4021400d8002006c034400981b2019a002c0ab0af615f47c64001802a004400f8013002e02f41fc8075000600cc49e8981000203040048041083a001424680290072231c00680a4805301bc0b68a52801b18d449e4005817a030403a8041083a00cc48c81cd00de00e44638005014900261fc833b00aa3c3a000c013000600cc4c08017123224f403a83f9017a) (ReplayFast.packedGroup 4 0x8c00080130012003c0018005003e00042ee80070b420c4c03d8019021e10fc0b9802f0066152c0ea40038012003c00280010bba0034003801d062601ec00c810f087e000c00586c101f60042002c00f00120034003801d062601ec00c810f087e000c023800b01f60014008c0350051002e004800b000300240068007002201ec00c800111ae011c00d8af88003002400680070626004403d80190002005446d8017003700f447940158012003c00f80070b42004403d80190bbe152c35586a3002a2b9c01640158012001c03d8019001a152c008810f087e00fc0024001801a001c1898011119e000458083d301d1004e004800b821e10fc0134007801e0024008807b001a007c0038b07002a2364032801a800f001c42a800f001201ec00c80210026002c4f440138012003c03d89ec800f0024007801f001a01ec00c810f087e001c013802100ee004c35181e5049e2b9c57940218012003c00f807b0032043c21f8047005e00ea009c009001e0074087843f004e003403d83130032000c07d80290009002e0078491001a002c00f40078012001c21f810e800f003c00f8009002600ac01080c30032001c0128031005f12443d640078012003c0158021018600640178007006e2bca003c009005600840618019006e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22903 : (runProg 6 (evenMask 217) (s22903,get4 s22903 0) p22903).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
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
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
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
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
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
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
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
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4053 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4081 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4225 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4385 := (m.poolC true [28, 42] [2] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5939 := (m.poolC false [43] [57, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5957 := (m.poolC false [3, 9] [57] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [60] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 10] [60] 0 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 17] [60] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6149 := (m.poolC false [9, 39] [57] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6175 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6195 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6335 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6543 := (m.poolC false [27, 34] [60] 0 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6559 := (m.poolC false [27, 46] [60] 0 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h14 h28 h30 h64 h76 h78 h84 h88 h90 h102 h104 h107 h109 h115 h120 h128
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u24 := (R u88 Z1182 88)
  have u38 := (R u102 Z1924 102)
  have u45 := (R u109 Z2295 109)
  have u51 := (R u115 Z2613 115)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u110 := (R u126 (R u109 (R u102 Z2382 102) 109) 126)
  have u118 := (R u126 (R u120 (R u102 Z2812 102) 120) 126)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s22903 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4399,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1073,(R Z5206 u90 90),Z1073,Z1073⟩,⟨(R u121 (R u109 Z2128 109) 121),Z6760,(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,(R (R Z3260 u125 125) u128 128)⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4780 u76 76),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1372,Z5467,Z1372,Z1372⟩,⟨(R (R (R u109 Z2342 109) u110 110) u125 125),(R Z6997 u28 28),(R (R (R u109 Z2342 109) u110 110) u125 125),(R (R (R u109 Z2342 109) u110 110) u125 125)⟩,Z3564⟩,⟨⟨(R (R (R Z487 u76 76) u78 78) u90 90),(R (R (R Z4928 u14 14) u78 78) u107 107),(R (R (R Z487 u76 76) u78 78) u90 90),(R (R (R Z487 u76 76) u78 78) u90 90)⟩,⟨Z1600,(R Z5813 u107 107),Z1600,Z1600⟩,⟨(R u115 Z2651 115),Z7225,(R u115 Z2651 115),(R u115 Z2651 115)⟩,Z3858⟩,⟨⟨(R (R Z805 u76 76) u78 78),(R (R Z5041 u14 14) u78 78),(R (R Z805 u76 76) u78 78),(R (R Z805 u76 76) u78 78)⟩,⟨Z1821,Z6334,Z1821,Z1821⟩,⟨(R u57 Z2946 57),(R Z7625 u104 104),(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R (R Z4094 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4498,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u88 Z1116 88),Z5301,(R u88 Z1116 88),(R u88 Z1116 88)⟩,⟨(R Z2185 u110 110),(R Z6796 u28 28),(R Z2185 u110 110),(R Z2185 u110 110)⟩,Z3353⟩,⟨⟨(R u71 Z319 71),(R Z4820 u76 76),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R Z1442 u84 84) u90 90),Z5592,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2454,(R Z7077 u104 104),Z2454,Z2454⟩,Z3614⟩,⟨⟨Z547,(R (R (R Z4951 u14 14) u78 78) u90 90),Z547,Z547⟩,⟨(R u88 Z1646 88),Z5978,(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨Z2682,(R Z7310 u28 28),Z2682,Z2682⟩,Z3880⟩,⟨⟨(R u65 Z851 65),(R (R Z5074 u84 84) u90 90),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1838,(R Z6474 u104 104),Z1838,Z1838⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7763 u28 28),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,(R (R Z4155 u84 84) u107 107)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4658,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u71 Z1172 71),(R Z5356 u90 90),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2243,(R Z6846 u28 28),Z2243,Z2243⟩,Z3413⟩,⟨⟨(R u7 Z336 7),(R Z4864 u76 76),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1490,(R Z5678 u107 107),Z1490,Z1490⟩,⟨(R (R (R Z2506 u104 104) u110 110) u128 128),Z7143,(R (R (R Z2506 u104 104) u110 110) u128 128),(R (R (R Z2506 u104 104) u110 110) u128 128)⟩,Z3710⟩,⟨⟨(R Z625 u45 45),(R (R Z4975 u14 14) u78 78),(R Z625 u45 45),(R Z625 u45 45)⟩,⟨Z1712,(R Z6062 u28 28),Z1712,Z1712⟩,⟨Z2757,(R Z7446 u28 28),Z2757,Z2757⟩,(R Z3982 u76 76)⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5108 u84 84),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u109 Z1911 109),Z6638,(R u109 Z1911 109),(R u109 Z1911 109)⟩,⟨(R u121 (R u115 Z3055 115) 121),(R Z7843 u104 104),(R u121 (R u115 Z3055 115) 121),(R u121 (R u115 Z3055 115) 121)⟩,(R Z4262 u90 90)⟩⟩,⟨⟨⟨Z141,(R (R (R Z4739 u14 14) u76 76) u78 78),Z141,Z141⟩,⟨(R u121 Z1276 121),(R Z5406 u90 90),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2259,(R Z6875 u104 104),Z2259,Z2259⟩,Z3471⟩,⟨⟨(R u65 Z418 65),(R (R (R Z4906 u14 14) u78 78) u84 84),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1566,(R Z5760 u107 107),Z1566,Z1566⟩,⟨Z2573,Z7188,Z2573,Z2573⟩,Z3778⟩,⟨⟨(R u71 Z739 71),(R (R Z5000 u14 14) u78 78),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u102 Z1756 102),(R Z6151 u104 104),(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u120 (R u115 Z2858 115) 120),(R Z7502 u28 28),(R u120 (R u115 Z2858 115) 120),(R u120 (R u115 Z2858 115) 120)⟩,(R (R Z4055 u14 14) u78 78)⟩,⟨⟨Z974,(R Z5153 u84 84),Z974,Z974⟩,⟨(R u71 Z2018 71),Z6739,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u62 (R u57 Z3131 57) 62),Z4314⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4419,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1095,Z5221,Z1095,Z1095⟩,⟨Z2151,Z6772,Z2151,Z2151⟩,Z3319⟩,⟨⟨(R (R Z269 u14 14) u38 38),(R (R Z4789 u76 76) u90 90),(R (R Z269 u14 14) u38 38),(R (R Z269 u14 14) u38 38)⟩,⟨Z1378,(R Z5480 u107 107),Z1378,Z1378⟩,⟨(R u62 Z2360 62),(R Z7043 u28 28),(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3570⟩,⟨⟨(R (R (R Z492 u76 76) u78 78) u90 90),(R (R Z4935 u14 14) u78 78),(R (R (R Z492 u76 76) u78 78) u90 90),(R (R (R Z492 u76 76) u78 78) u90 90)⟩,⟨Z1604,Z5858,Z1604,Z1604⟩,⟨(R u115 Z2657 115),(R Z7254 u28 28),(R u115 Z2657 115),(R u115 Z2657 115)⟩,Z3862⟩,⟨⟨(R Z809 u76 76),(R (R Z5052 u14 14) u78 78),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1825,(R Z6362 u28 28),Z1825,Z1825⟩,⟨(R u121 Z2951 121),(R Z7734 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R (R Z4106 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4554 u107 107),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u7 Z1143 7),(R Z5315 u90 90),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2194,Z6804,Z2194,Z2194⟩,Z3372⟩,⟨⟨(R u71 Z324 71),(R Z4831 u76 76),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z5623 u107 107),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2461,Z7082,Z2461,Z2461⟩,Z3619⟩,⟨⟨Z553,(R (R Z4956 u14 14) u78 78),Z553,Z553⟩,⟨(R u1 Z1663 1),Z6002,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u115 Z2695 115),(R Z7358 u28 28),(R u115 Z2695 115),(R u115 Z2695 115)⟩,Z3884⟩,⟨⟨Z859,(R (R Z5086 u84 84) u90 90),Z859,Z859⟩,⟨Z1859,(R (R Z6550 u28 28) u104 104),Z1859,Z1859⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7778,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R Z4167 u84 84)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4671,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u120 (R u88 Z1217 88) 120),(R (R Z5373 u90 90) u107 107),(R u120 (R u88 Z1217 88) 120),(R u120 (R u88 Z1217 88) 120)⟩,⟨Z2247,Z6854,Z2247,Z2247⟩,Z3424⟩,⟨⟨(R u7 Z343 7),(R (R Z4870 u76 76) u107 107),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1498 u125 125),Z5691,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u121 (R u115 Z2535 115) 121),(R Z7153 u104 104),(R u121 (R u115 Z2535 115) 121),(R u121 (R u115 Z2535 115) 121)⟩,Z3716⟩,⟨⟨(R Z646 u78 78),(R (R Z4981 u14 14) u78 78),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1740,(R Z6082 u104 104),Z1740,Z1740⟩,⟨(R (R Z2770 u118 118) u125 125),Z7461,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩,(R Z3998 u76 76)⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z5120 u84 84),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R (R (R u102 Z1973 102) u104 104) u118 118),(R Z6682 u104 104),(R (R (R u102 Z1973 102) u104 104) u118 118),(R (R (R u102 Z1973 102) u104 104) u118 118)⟩,(R Z3092 u64 64),(R Z4276 u90 90)⟩⟩,⟨⟨⟨Z164,(R (R (R Z4745 u14 14) u76 76) u78 78),Z164,Z164⟩,⟨Z1296,Z5419,Z1296,Z1296⟩,⟨Z2279,Z6880,Z2279,Z2279⟩,Z3503⟩,⟨⟨(R u65 Z427 65),(R (R (R (R Z4912 u14 14) u78 78) u84 84) u107 107),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1583,Z5773,Z1583,Z1583⟩,⟨Z2582,Z7195,Z2582,Z2582⟩,Z3801⟩,⟨⟨(R u71 Z746 71),(R (R Z5015 u14 14) u78 78),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1765,Z6175,Z1765,Z1765⟩,⟨Z2865,(R Z7529 u28 28),Z2865,Z2865⟩,(R (R Z4063 u14 14) u78 78)⟩,⟨⟨(R (R Z995 u24 24) u28 28),(R (R Z5159 u84 84) u107 107),(R (R Z995 u24 24) u28 28),(R (R Z995 u24 24) u28 28)⟩,⟨(R u71 Z2023 71),(R Z6743 u104 104),(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u62 Z3191 62),(R Z4334 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4442,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z1102 u24 24) u30 30),Z5252,(R (R Z1102 u24 24) u30 30),(R (R Z1102 u24 24) u30 30)⟩,⟨Z2160,(R Z6783 u28 28),Z2160,Z2160⟩,Z3327⟩,⟨⟨(R u102 Z292 102),(R (R Z4797 u76 76) u90 90),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1388,Z5515,Z1388,Z1388⟩,⟨Z2407,Z7049,Z2407,Z2407⟩,Z3579⟩,⟨⟨Z503,(R (R (R Z4939 u14 14) u78 78) u90 90),Z503,Z503⟩,⟨(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64),Z5939,(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64)⟩,⟨(R u115 Z2661 115),Z7275,(R u115 Z2661 115),(R u115 Z2661 115)⟩,Z3868⟩,⟨⟨(R u1 Z823 1),(R Z5058 u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1829,(R Z6382 u104 104),Z1829,Z1829⟩,⟨(R u121 Z2956 121),(R (R Z7749 u28 28) u104 104),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R (R Z4118 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4586,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u7 Z1149 7),(R Z5328 u90 90),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2204,Z6814,Z2204,Z2204⟩,Z3380⟩,⟨⟨(R u71 Z328 71),(R (R Z4840 u76 76) u107 107),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1471 u30 30),Z5665,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R Z2475 u64 64),Z7100,(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3649⟩,⟨⟨Z561,(R (R Z4962 u14 14) u78 78),Z561,Z561⟩,⟨(R u1 Z1675 1),Z6022,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u120 Z2703 120),Z7407,(R u120 Z2703 120),(R u120 Z2703 120)⟩,(R Z3903 u84 84)⟩,⟨⟨Z875,(R Z5090 u84 84),Z875,Z875⟩,⟨(R Z1867 u104 104),(R Z6562 u28 28),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u57 Z3021 57),Z7801,(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R Z4190 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4719,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u120 (R u88 Z1228 88) 120),(R Z5381 u90 90),(R u120 (R u88 Z1228 88) 120),(R u120 (R u88 Z1228 88) 120)⟩,⟨Z2251,Z6861,Z2251,Z2251⟩,Z3433⟩,⟨⟨(R u71 Z365 71),(R Z4883 u76 76),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u126 Z1541 126),Z5697,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u121 (R u115 Z2544 115) 121),Z7157,(R u121 (R u115 Z2544 115) 121),(R u121 (R u115 Z2544 115) 121)⟩,Z3756⟩,⟨⟨(R u7 Z713 7),(R (R Z4987 u14 14) u78 78),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1746,Z6110,Z1746,Z1746⟩,⟨Z2825,Z7470,Z2825,Z2825⟩,(R Z4022 u76 76)⟩,⟨⟨(R Z940 u51 51),(R (R Z5129 u84 84) u107 107),(R Z940 u51 51),(R Z940 u51 51)⟩,⟨Z1977,Z6718,Z1977,Z1977⟩,Z3107,(R Z4286 u90 90)⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),(R (R Z4751 u76 76) u84 84),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R (R Z1314 u28 28) u30 30),Z5437,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R Z2289 u107 107),Z6902,(R Z2289 u107 107),(R Z2289 u107 107)⟩,Z3512⟩,⟨⟨Z436,(R (R (R Z4919 u14 14) u78 78) u84 84),Z436,Z436⟩,⟨Z1589,Z5788,Z1589,Z1589⟩,⟨Z2602,Z7200,Z2602,Z2602⟩,Z3809⟩,⟨⟨Z758,(R (R (R Z5022 u14 14) u78 78) u107 107),Z758,Z758⟩,⟨(R Z1790 u51 51),Z6226,(R Z1790 u51 51),(R Z1790 u51 51)⟩,⟨(R u57 Z2938 57),(R Z7559 u104 104),(R u57 Z2938 57),(R u57 Z2938 57)⟩,(R (R Z4070 u14 14) u78 78)⟩,⟨⟨Z1044,(R Z5176 u84 84),Z1044,Z1044⟩,⟨Z2083,Z6747,Z2083,Z2083⟩,Z3231,Z4366⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4474,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1107,Z5275,Z1107,Z1107⟩,⟨Z2166,(R Z6788 u104 104),Z2166,Z2166⟩,Z3339⟩,⟨⟨(R u7 Z314 7),(R Z4807 u76 76),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1392,Z5547,Z1392,Z1392⟩,⟨Z2435,Z7069,Z2435,Z2435⟩,Z3594⟩,⟨⟨Z531,(R (R (R Z4945 u14 14) u78 78) u90 90),Z531,Z531⟩,⟨Z1638,Z5959,Z1638,Z1638⟩,⟨(R u115 Z2665 115),Z7287,(R u115 Z2665 115),(R u115 Z2665 115)⟩,Z3876⟩,⟨⟨(R u65 Z843 65),(R Z5069 u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1834,(R Z6430 u104 104),Z1834,Z1834⟩,⟨(R u121 Z2963 121),(R (R Z7754 u28 28) u104 104),(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R Z4138 u84 84)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4618 u107 107),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u88 (R u71 Z1165 71) 88),(R Z5338 u90 90),(R u88 (R u71 Z1165 71) 88),(R u88 (R u71 Z1165 71) 88)⟩,⟨Z2210,(R Z6841 u28 28),Z2210,Z2210⟩,Z3386⟩,⟨⟨(R u71 Z332 71),(R Z4847 u76 76),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1478,Z5671,Z1478,Z1478⟩,⟨Z2487,(R Z7130 u28 28),Z2487,Z2487⟩,Z3691⟩,⟨⟨Z599,(R (R Z4967 u14 14) u78 78),Z599,Z599⟩,⟨(R u65 Z1695 65),Z6038,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2741,(R Z7418 u104 104),Z2741,Z2741⟩,(R Z3939 u107 107)⟩,⟨⟨Z882,(R Z5100 u84 84),Z882,Z882⟩,⟨(R u109 (R u102 Z1899 102) 109),Z6594,(R u109 (R u102 Z1899 102) 109),(R u109 (R u102 Z1899 102) 109)⟩,⟨(R u57 Z3034 57),(R Z7825 u104 104),(R u57 Z3034 57),(R u57 Z3034 57)⟩,Z4230⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R (R Z4735 u14 14) u76 76) u78 78) u90 90),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u57 Z1242 57),(R Z5397 u90 90),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2255,Z6867,Z2255,Z2255⟩,Z3443⟩,⟨⟨(R u1 Z392 1),(R Z4893 u76 76),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1555,(R Z5754 u107 107),Z1555,Z1555⟩,⟨(R u121 Z2551 121),(R Z7166 u104 104),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3763⟩,⟨⟨(R u7 Z723 7),(R (R (R Z4993 u14 14) u78 78) u107 107),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1752,(R Z6130 u28 28),Z1752,Z1752⟩,⟨(R u120 Z2854 120),(R Z7481 u104 104),(R u120 Z2854 120),(R u120 Z2854 120)⟩,(R (R (R Z4050 u14 14) u78 78) u84 84)⟩,⟨⟨(R u115 Z958 115),(R Z5137 u84 84),(R u115 Z958 115),(R u115 Z958 115)⟩,⟨(R u7 Z1992 7),Z6733,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R Z3120 u128 128),(R Z4306 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4768 u76 76) u90 90),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1361,Z5448,Z1361,Z1361⟩,⟨(R (R Z2293 u76 76) u107 107),Z6946,(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,Z3530⟩,⟨⟨Z454,(R (R Z4923 u14 14) u78 78),Z454,Z454⟩,⟨Z1594,(R Z5801 u107 107),Z1594,Z1594⟩,⟨(R Z2612 u118 118),Z7211,(R Z2612 u118 118),(R Z2612 u118 118)⟩,Z3833⟩,⟨⟨(R Z780 u14 14),(R (R (R Z5028 u14 14) u78 78) u107 107),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨(R Z1813 u107 107),Z6314,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u57 Z2942 57),(R Z7594 u28 28),(R u57 Z2942 57),(R u57 Z2942 57)⟩,(R (R Z4082 u14 14) u78 78)⟩,⟨⟨Z1060,(R Z5193 u90 90),Z1060,Z1060⟩,⟨(R u121 (R u109 Z2115 109) 121),(R Z6754 u28 28),(R u121 (R u109 Z2115 109) 121),(R u121 (R u109 Z2115 109) 121)⟩,Z3254,(R Z4385 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4407,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1075,(R Z5207 u90 90),Z1075,Z1075⟩,⟨Z2136,Z6761,Z2136,Z2136⟩,(R (R Z3261 u125 125) u128 128)⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4782 u76 76),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1373,Z5471,Z1373,Z1373⟩,⟨(R (R (R u109 Z2344 109) u110 110) u125 125),Z7038,(R (R (R u109 Z2344 109) u110 110) u125 125),(R (R (R u109 Z2344 109) u110 110) u125 125)⟩,Z3566⟩,⟨⟨(R (R (R Z489 u76 76) u78 78) u90 90),(R (R Z4930 u14 14) u78 78),(R (R (R Z489 u76 76) u78 78) u90 90),(R (R (R Z489 u76 76) u78 78) u90 90)⟩,⟨Z1601,(R Z5816 u107 107),Z1601,Z1601⟩,⟨(R u115 Z2652 115),(R Z7250 u28 28),(R u115 Z2652 115),(R u115 Z2652 115)⟩,Z3859⟩,⟨⟨(R (R Z806 u76 76) u78 78),(R (R Z5043 u14 14) u78 78),(R (R Z806 u76 76) u78 78),(R (R Z806 u76 76) u78 78)⟩,⟨Z1822,Z6335,Z1822,Z1822⟩,⟨(R u57 Z2947 57),Z7627,(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R (R Z4095 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4506,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1119,Z5302,Z1119,Z1119⟩,⟨Z2186,Z6799,Z2186,Z2186⟩,Z3355⟩,⟨⟨(R u71 Z320 71),(R Z4825 u76 76),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R Z1443 u76 76) u90 90),Z5594,(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨Z2456,Z7078,Z2456,Z2456⟩,Z3615⟩,⟨⟨Z548,(R (R Z4952 u14 14) u78 78),Z548,Z548⟩,⟨(R u88 Z1649 88),Z5982,(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨Z2686,(R Z7315 u104 104),Z2686,Z2686⟩,Z3881⟩,⟨⟨(R u65 Z853 65),(R (R Z5075 u84 84) u90 90),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1844,(R Z6534 u28 28),Z1844,Z1844⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7764 u28 28),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,(R Z4162 u84 84)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4659,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u71 Z1174 71),(R Z5357 u90 90),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2244,Z6849,Z2244,Z2244⟩,Z3415⟩,⟨⟨(R u7 Z338 7),(R Z4866 u76 76),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1495 u125 125),(R Z5679 u107 107),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2507,Z7145,Z2507,Z2507⟩,Z3712⟩,⟨⟨Z637,(R (R Z4977 u14 14) u78 78),Z637,Z637⟩,⟨Z1715,Z6066,Z1715,Z1715⟩,⟨(R (R Z2766 u118 118) u125 125),(R Z7449 u28 28),(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩,(R (R Z3986 u76 76) u90 90)⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z5111 u84 84),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u109 Z1914 109),Z6646,(R u109 Z1914 109),(R u109 Z1914 109)⟩,⟨(R u121 Z3057 121),(R Z7844 u104 104),(R u121 Z3057 121),(R u121 Z3057 121)⟩,(R Z4266 u90 90)⟩⟩,⟨⟨⟨Z161,(R (R (R Z4741 u14 14) u76 76) u78 78),Z161,Z161⟩,⟨(R u121 Z1277 121),(R Z5407 u90 90),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2260,(R Z6876 u104 104),Z2260,Z2260⟩,Z3472⟩,⟨⟨(R u65 Z421 65),(R (R (R Z4908 u14 14) u78 78) u84 84),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1568,Z5768,Z1568,Z1568⟩,⟨Z2576,Z7189,Z2576,Z2576⟩,Z3780⟩,⟨⟨(R u71 Z740 71),(R (R Z5001 u14 14) u78 78),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u102 Z1757 102),Z6158,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u120 Z2859 120),(R Z7522 u28 28),(R u120 Z2859 120),(R u120 Z2859 120)⟩,(R (R (R Z4058 u14 14) u78 78) u90 90)⟩,⟨⟨Z980,(R Z5155 u84 84),Z980,Z980⟩,⟨(R u71 Z2019 71),Z6740,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u62 Z3181 62),Z4318⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4422,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R Z1097 u24 24) u30 30),Z5248,(R (R Z1097 u24 24) u30 30),(R (R Z1097 u24 24) u30 30)⟩,⟨Z2154,Z6775,Z2154,Z2154⟩,Z3321⟩,⟨⟨(R (R Z272 u14 14) u38 38),(R (R (R Z4790 u76 76) u90 90) u107 107),(R (R Z272 u14 14) u38 38),(R (R Z272 u14 14) u38 38)⟩,⟨Z1381,Z5495,Z1381,Z1381⟩,⟨(R (R (R Z2370 u14 14) u38 38) u45 45),Z7045,(R (R (R Z2370 u14 14) u38 38) u45 45),(R (R (R Z2370 u14 14) u38 38) u45 45)⟩,Z3572⟩,⟨⟨Z493,(R (R Z4936 u14 14) u78 78),Z493,Z493⟩,⟨Z1606,Z5859,Z1606,Z1606⟩,⟨(R u115 Z2658 115),(R Z7267 u104 104),(R u115 Z2658 115),(R u115 Z2658 115)⟩,Z3863⟩,⟨⟨(R (R Z810 u76 76) u78 78),(R (R Z5053 u14 14) u78 78),(R (R Z810 u76 76) u78 78),(R (R Z810 u76 76) u78 78)⟩,⟨Z1826,(R Z6363 u28 28),Z1826,Z1826⟩,⟨(R u121 Z2952 121),(R Z7737 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R (R Z4107 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4562,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u7 Z1145 7),(R (R Z5318 u90 90) u107 107),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2196,(R Z6808 u28 28),Z2196,Z2196⟩,Z3373⟩,⟨⟨(R u71 Z325 71),(R Z4832 u76 76),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1447,Z5642,Z1447,Z1447⟩,⟨Z2463,(R Z7085 u28 28),Z2463,Z2463⟩,Z3620⟩,⟨⟨Z555,(R (R (R Z4957 u14 14) u78 78) u107 107),Z555,Z555⟩,⟨(R u1 Z1668 1),(R Z6010 u104 104),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u120 (R u115 Z2697 115) 120),(R Z7401 u28 28),(R u120 (R u115 Z2697 115) 120),(R u120 (R u115 Z2697 115) 120)⟩,Z3885⟩,⟨⟨Z864,(R (R Z5087 u84 84) u90 90),Z864,Z864⟩,⟨Z1860,(R Z6554 u28 28),Z1860,Z1860⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7787 u104 104),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,(R Z4182 u84 84)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4686,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u88 Z1222 88),(R Z5375 u90 90),(R u88 Z1222 88),(R u88 Z1222 88)⟩,⟨Z2248,Z6856,Z2248,Z2248⟩,Z3425⟩,⟨⟨(R u71 Z361 71),(R (R Z4872 u76 76) u107 107),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1499 u125 125),Z5692,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u121 Z2538 121),Z7154,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3719⟩,⟨⟨Z705,(R (R (R Z4982 u14 14) u78 78) u107 107),Z705,Z705⟩,⟨Z1741,Z6090,Z1741,Z1741⟩,⟨(R u62 Z2777 62),(R Z7463 u104 104),(R u62 Z2777 62),(R u62 Z2777 62)⟩,(R Z4002 u76 76)⟩,⟨⟨Z917,(R Z5121 u84 84),Z917,Z917⟩,⟨(R (R (R (R u102 Z1974 102) u104 104) u110 110) u118 118),Z6690,(R (R (R (R u102 Z1974 102) u104 104) u110 110) u118 118),(R (R (R (R u102 Z1974 102) u104 104) u110 110) u118 118)⟩,(R (R Z3093 u28 28) u64 64),(R (R Z4278 u90 90) u107 107)⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R (R (R Z4747 u14 14) u76 76) u78 78),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R (R Z1310 u28 28) u30 30),Z5424,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2280,Z6881,Z2280,Z2280⟩,Z3505⟩,⟨⟨(R u65 Z428 65),(R (R (R Z4914 u14 14) u78 78) u84 84),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1585,Z5777,Z1585,Z1585⟩,⟨Z2584,(R Z7197 u104 104),Z2584,Z2584⟩,Z3803⟩,⟨⟨(R u71 Z748 71),(R (R Z5017 u14 14) u78 78),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1767,(R Z6194 u28 28),Z1767,Z1767⟩,⟨Z2866,(R Z7530 u28 28),Z2866,Z2866⟩,(R (R Z4066 u14 14) u78 78)⟩,⟨⟨(R (R Z996 u24 24) u28 28),(R (R Z5164 u84 84) u107 107),(R (R Z996 u24 24) u28 28),(R (R Z996 u24 24) u28 28)⟩,⟨(R (R Z2053 u38 38) u56 56),Z6744,(R (R Z2053 u38 38) u56 56),(R (R Z2053 u38 38) u56 56)⟩,(R (R u62 (R Z3194 u30 30) 62) u64 64),Z4342⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4446,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u88 Z1103 88),Z5254,(R u88 Z1103 88),(R u88 Z1103 88)⟩,⟨Z2161,Z6784,Z2161,Z2161⟩,Z3328⟩,⟨⟨(R Z294 u78 78),(R (R Z4798 u76 76) u90 90),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1389,Z5519,Z1389,Z1389⟩,⟨(R u109 Z2429 109),Z7050,(R u109 Z2429 109),(R u109 Z2429 109)⟩,Z3589⟩,⟨⟨Z514,(R (R (R Z4940 u14 14) u78 78) u90 90),Z514,Z514⟩,⟨Z1633,Z5954,Z1633,Z1633⟩,⟨(R u115 Z2662 115),Z7276,(R u115 Z2662 115),(R u115 Z2662 115)⟩,Z3873⟩,⟨⟨(R u1 Z825 1),(R Z5063 u84 84),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1830,Z6386,Z1830,Z1830⟩,⟨(R u121 Z2957 121),(R Z7750 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R (R Z4126 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4594 u107 107),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u88 (R u71 Z1158 71) 88),(R (R Z5331 u90 90) u107 107),(R u88 (R u71 Z1158 71) 88),(R u88 (R u71 Z1158 71) 88)⟩,⟨Z2206,Z6815,Z2206,Z2206⟩,Z3382⟩,⟨⟨(R u71 Z329 71),(R Z4842 u76 76),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1472 u30 30),Z5666,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R Z2477 u64 64),(R Z7102 u104 104),(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3651⟩,⟨⟨Z564,(R (R Z4964 u14 14) u78 78),Z564,Z564⟩,⟨(R u65 Z1689 65),Z6026,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u120 Z2704 120),Z7408,(R u120 Z2704 120),(R u120 Z2704 120)⟩,Z3915⟩,⟨⟨Z877,(R Z5092 u84 84),Z877,Z877⟩,⟨(R Z1869 u104 104),(R Z6566 u28 28),(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R u57 Z3022 57),(R Z7808 u104 104),(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R Z4219 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4730,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u88 (R Z1229 u84 84) 88),(R (R Z5383 u90 90) u107 107),(R u88 (R Z1229 u84 84) 88),(R u88 (R Z1229 u84 84) 88)⟩,⟨Z2252,(R Z6864 u104 104),Z2252,Z2252⟩,Z3434⟩,⟨⟨(R u88 (R u71 Z366 71) 88),(R Z4885 u76 76),(R u88 (R u71 Z366 71) 88),(R u88 (R u71 Z366 71) 88)⟩,⟨(R (R Z1547 u78 78) u90 90),Z5703,(R (R Z1547 u78 78) u90 90),(R (R Z1547 u78 78) u90 90)⟩,⟨(R u121 (R u115 Z2547 115) 121),(R Z7163 u104 104),(R u121 (R u115 Z2547 115) 121),(R u121 (R u115 Z2547 115) 121)⟩,Z3759⟩,⟨⟨(R u7 Z714 7),(R (R Z4989 u14 14) u78 78),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u102 Z1749 102),Z6114,(R u102 Z1749 102),(R u102 Z1749 102)⟩,⟨(R (R Z2850 u51 51) u56 56),Z7471,(R (R Z2850 u51 51) u56 56),(R (R Z2850 u51 51) u56 56)⟩,(R Z4026 u76 76)⟩,⟨⟨(R Z941 u51 51),(R Z5131 u84 84),(R Z941 u51 51),(R Z941 u51 51)⟩,⟨(R u7 Z1984 7),Z6727,(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3117,(R Z4290 u90 90)⟩⟩,⟨⟨⟨Z194,(R (R (R Z4752 u76 76) u84 84) u90 90),Z194,Z194⟩,⟨Z1341,Z5441,Z1341,Z1341⟩,⟨(R (R Z2290 u76 76) u107 107),Z6932,(R (R Z2290 u76 76) u107 107),(R (R Z2290 u76 76) u107 107)⟩,Z3521⟩,⟨⟨Z440,(R (R (R Z4920 u14 14) u78 78) u84 84),Z440,Z440⟩,⟨Z1590,(R Z5796 u107 107),Z1590,Z1590⟩,⟨(R Z2607 u118 118),Z7201,(R Z2607 u118 118),(R Z2607 u118 118)⟩,Z3823⟩,⟨⟨Z777,(R (R (R Z5023 u14 14) u78 78) u107 107),Z777,Z777⟩,⟨(R Z1791 u51 51),Z6294,(R Z1791 u51 51),(R Z1791 u51 51)⟩,⟨(R u57 Z2939 57),(R Z7590 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R (R Z4071 u14 14) u78 78)⟩,⟨⟨Z1051,(R Z5181 u84 84),Z1051,Z1051⟩,⟨(R u57 Z2086 57),Z6749,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R Z3232 u64 64),Z4367⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4478 u107 107),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1108,(R Z5278 u107 107),Z1108,Z1108⟩,⟨Z2171,Z6789,Z2171,Z2171⟩,Z3341⟩,⟨⟨(R u7 Z315 7),(R Z4809 u76 76),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1393,Z5576,Z1393,Z1393⟩,⟨(R u109 Z2441 109),(R Z7072 u28 28),(R u109 Z2441 109),(R u109 Z2441 109)⟩,Z3596⟩,⟨⟨(R Z540 u76 76),(R (R (R Z4946 u14 14) u78 78) u90 90),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u88 Z1640 88),Z5962,(R u88 Z1640 88),(R u88 Z1640 88)⟩,⟨Z2666,Z7288,Z2666,Z2666⟩,Z3877⟩,⟨⟨(R u65 Z845 65),(R Z5071 u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1835,Z6442,Z1835,Z1835⟩,⟨(R (R u121 Z2964 121) u125 125),(R (R Z7759 u28 28) u104 104),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩,(R Z4142 u84 84)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4619 u107 107),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u71 Z1167 71),(R Z5346 u90 90),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2212,(R (R Z6843 u28 28) u104 104),Z2212,Z2212⟩,Z3388⟩,⟨⟨(R u71 Z333 71),(R Z4848 u76 76),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1479,(R Z5673 u107 107),Z1479,Z1479⟩,⟨(R (R (R Z2501 u104 104) u110 110) u128 128),(R (R Z7132 u28 28) u104 104),(R (R (R Z2501 u104 104) u110 110) u128 128),(R (R (R Z2501 u104 104) u110 110) u128 128)⟩,Z3696⟩,⟨⟨(R Z620 u14 14),(R (R Z4969 u14 14) u78 78),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨(R u65 Z1698 65),Z6042,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2743,Z7420,Z2743,Z2743⟩,(R (R (R Z3974 u14 14) u76 76) u78 78)⟩,⟨⟨Z884,(R Z5101 u84 84),Z884,Z884⟩,⟨(R u102 Z1900 102),(R Z6610 u104 104),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u121 Z3045 121),Z7827,(R u121 Z3045 121),(R u121 Z3045 121)⟩,Z4231⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R Z4736 u14 14) u76 76) u78 78),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u57 Z1245 57),(R Z5399 u90 90),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2256,Z6870,Z2256,Z2256⟩,Z3446⟩,⟨⟨(R u1 Z396 1),(R Z4900 u76 76),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1557,(R Z5755 u107 107),Z1557,Z1557⟩,⟨Z2560,Z7167,Z2560,Z2560⟩,Z3764⟩,⟨⟨(R u7 Z725 7),(R (R Z4995 u14 14) u78 78),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1753,Z6134,Z1753,Z1753⟩,⟨(R u120 Z2855 120),Z7486,(R u120 Z2855 120),(R u120 Z2855 120)⟩,(R (R (R Z4051 u14 14) u78 78) u84 84)⟩,⟨⟨(R u115 Z961 115),(R (R Z5148 u84 84) u107 107),(R u115 Z961 115),(R u115 Z961 115)⟩,⟨(R u7 Z1995 7),Z6734,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R Z3123 u128 128),(R Z4310 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4774 u76 76),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1364 u28 28),Z5453,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2294 u76 76),(R Z6949 u28 28),(R Z2294 u76 76),(R Z2294 u76 76)⟩,Z3531⟩,⟨⟨Z456,(R (R Z4924 u14 14) u78 78),Z456,Z456⟩,⟨Z1595,(R Z5803 u107 107),Z1595,Z1595⟩,⟨(R u115 Z2643 115),Z7213,(R u115 Z2643 115),(R u115 Z2643 115)⟩,Z3835⟩,⟨⟨Z783,(R (R Z5036 u14 14) u78 78),Z783,Z783⟩,⟨Z1818,Z6318,Z1818,Z1818⟩,⟨(R u57 Z2943 57),(R Z7595 u28 28),(R u57 Z2943 57),(R u57 Z2943 57)⟩,(R (R Z4083 u14 14) u78 78)⟩,⟨⟨Z1067,(R (R Z5199 u90 90) u107 107),Z1067,Z1067⟩,⟨(R u121 Z2117 121),Z6756,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3257,(R Z4386 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4414,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1076,Z5216,Z1076,Z1076⟩,⟨Z2145,Z6762,Z2145,Z2145⟩,Z3317⟩,⟨⟨Z247,(R (R Z4784 u76 76) u90 90),Z247,Z247⟩,⟨Z1375,(R Z5475 u107 107),Z1375,Z1375⟩,⟨(R (R (R u109 Z2345 109) u110 110) u125 125),Z7039,(R (R (R u109 Z2345 109) u110 110) u125 125),(R (R (R u109 Z2345 109) u110 110) u125 125)⟩,Z3568⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R (R Z4931 u14 14) u78 78),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨Z1602,Z5841,Z1602,Z1602⟩,⟨(R u115 Z2655 115),(R (R Z7252 u28 28) u104 104),(R u115 Z2655 115),(R u115 Z2655 115)⟩,Z3860⟩,⟨⟨(R (R Z807 u76 76) u78 78),(R (R Z5045 u14 14) u78 78),(R (R Z807 u76 76) u78 78),(R (R Z807 u76 76) u78 78)⟩,⟨Z1823,Z6338,Z1823,Z1823⟩,⟨(R u57 Z2948 57),(R (R Z7647 u28 28) u104 104),(R u57 Z2948 57),(R u57 Z2948 57)⟩,(R (R Z4098 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4510,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1127 u118 118),Z5308,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R Z2187 u110 110),(R Z6801 u104 104),(R Z2187 u110 110),(R Z2187 u110 110)⟩,Z3357⟩,⟨⟨(R u71 Z321 71),(R Z4828 u76 76),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R Z5608 u107 107),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨Z2458,Z7079,Z2458,Z2458⟩,Z3616⟩,⟨⟨Z550,(R (R Z4953 u14 14) u78 78),Z550,Z550⟩,⟨(R Z1655 u128 128),(R Z5990 u28 28),(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨(R u120 (R u115 Z2693 115) 120),Z7318,(R u120 (R u115 Z2693 115) 120),(R u120 (R u115 Z2693 115) 120)⟩,Z3882⟩,⟨⟨(R u65 Z854 65),(R (R Z5081 u84 84) u90 90),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1846,(R Z6542 u28 28),Z1846,Z1846⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z7765 u28 28),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩,(R Z4163 u84 84)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4666,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u71 Z1175 71),(R Z5361 u90 90),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2245,(R Z6851 u104 104),Z2245,Z2245⟩,Z3417⟩,⟨⟨(R u7 Z339 7),(R Z4867 u76 76),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1496 u125 125),Z5687,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R u57 Z2512 57),(R Z7147 u104 104),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3713⟩,⟨⟨(R u109 Z641 109),(R (R Z4978 u14 14) u78 78),(R u109 Z641 109),(R u109 Z641 109)⟩,⟨Z1726,Z6070,Z1726,Z1726⟩,⟨(R (R Z2767 u118 118) u125 125),(R Z7450 u28 28),(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩,(R Z3990 u76 76)⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z5114 u84 84),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u102 Z1957 102),Z6650,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u121 (R u115 Z3059 115) 121),Z7849,(R u121 (R u115 Z3059 115) 121),(R u121 (R u115 Z3059 115) 121)⟩,(R Z4268 u90 90)⟩⟩,⟨⟨⟨Z162,(R (R (R (R Z4742 u14 14) u76 76) u78 78) u107 107),Z162,Z162⟩,⟨(R u121 Z1279 121),(R Z5414 u90 90),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2261,Z6878,Z2261,Z2261⟩,Z3498⟩,⟨⟨(R u65 Z422 65),(R (R (R Z4909 u14 14) u78 78) u84 84),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1579,Z5770,Z1579,Z1579⟩,⟨Z2579,(R Z7192 u28 28),Z2579,Z2579⟩,Z3782⟩,⟨⟨(R u71 Z742 71),(R (R (R Z5012 u14 14) u78 78) u107 107),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1758,Z6162,Z1758,Z1758⟩,⟨(R u120 Z2860 120),(R Z7524 u28 28),(R u120 Z2860 120),(R u120 Z2860 120)⟩,(R (R (R Z4059 u14 14) u78 78) u90 90)⟩,⟨⟨Z986,(R Z5156 u84 84),Z986,Z986⟩,⟨(R u71 Z2021 71),Z6741,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u62 Z3182 62),Z4322⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4430,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z1098 u24 24) u30 30),(R Z5249 u107 107),(R (R Z1098 u24 24) u30 30),(R (R Z1098 u24 24) u30 30)⟩,⟨Z2157,Z6779,Z2157,Z2157⟩,Z3323⟩,⟨⟨(R u102 Z286 102),(R (R Z4792 u76 76) u90 90),(R u102 Z286 102),(R u102 Z286 102)⟩,⟨Z1384,Z5498,Z1384,Z1384⟩,⟨Z2401,Z7046,Z2401,Z2401⟩,Z3574⟩,⟨⟨Z497,(R (R (R Z4937 u14 14) u78 78) u90 90),Z497,Z497⟩,⟨(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),Z5862,(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64)⟩,⟨(R u115 Z2659 115),(R Z7273 u104 104),(R u115 Z2659 115),(R u115 Z2659 115)⟩,Z3864⟩,⟨⟨(R u1 Z814 1),(R (R Z5056 u14 14) u78 78),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1827,Z6370,Z1827,Z1827⟩,⟨(R u121 Z2953 121),(R Z7741 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R (R Z4114 u14 14) u78 78)⟩⟩,⟨⟨⟨Z35,Z4567,Z35,Z35⟩,⟨(R u7 Z1146 7),(R Z5321 u90 90),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2198,Z6811,Z2198,Z2198⟩,Z3375⟩,⟨⟨(R u71 Z326 71),(R Z4836 u76 76),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1469 u30 30),Z5652,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2469,(R Z7090 u104 104),Z2469,Z2469⟩,Z3642⟩,⟨⟨Z557,(R (R Z4959 u14 14) u78 78),Z557,Z557⟩,⟨(R u1 Z1672 1),Z6014,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u120 (R u115 Z2698 115) 120),Z7404,(R u120 (R u115 Z2698 115) 120),(R u120 (R u115 Z2698 115) 120)⟩,Z3886⟩,⟨⟨Z866,(R Z5088 u84 84),Z866,Z866⟩,⟨(R Z1865 u104 104),(R Z6558 u28 28),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨Z3018,(R Z7798 u104 104),Z3018,Z3018⟩,(R Z4186 u84 84)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4690,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u120 (R u88 Z1223 88) 120),(R Z5376 u90 90),(R u120 (R u88 Z1223 88) 120),(R u120 (R u88 Z1223 88) 120)⟩,⟨Z2249,(R Z6858 u104 104),Z2249,Z2249⟩,Z3427⟩,⟨⟨(R u71 Z362 71),(R (R Z4874 u76 76) u107 107),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u126 Z1530 126),Z5694,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u121 Z2541 121),Z7155,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3722⟩,⟨⟨(R u7 Z707 7),(R (R Z4984 u14 14) u78 78),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u102 Z1743 102),Z6094,(R u102 Z1743 102),(R u102 Z1743 102)⟩,⟨(R u62 Z2781 62),Z7466,(R u62 Z2781 62),(R u62 Z2781 62)⟩,(R Z4010 u76 76)⟩,⟨⟨Z922,(R Z5126 u84 84),Z922,Z922⟩,⟨(R (R (R u102 Z1975 102) u110 110) u118 118),Z6713,(R (R (R u102 Z1975 102) u110 110) u118 118),(R (R (R u102 Z1975 102) u110 110) u118 118)⟩,(R (R Z3094 u28 28) u64 64),(R (R Z4279 u90 90) u107 107)⟩⟩,⟨⟨⟨(R Z189 u76 76),(R (R (R Z4749 u14 14) u76 76) u78 78),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R (R Z1311 u28 28) u30 30),Z5425,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2282,Z6894,Z2282,Z2282⟩,Z3506⟩,⟨⟨(R u65 Z430 65),(R (R (R Z4915 u14 14) u78 78) u84 84),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1586,Z5784,Z1586,Z1586⟩,⟨Z2585,Z7198,Z2585,Z2585⟩,Z3805⟩,⟨⟨(R u71 Z749 71),(R (R Z5019 u14 14) u78 78),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1770,(R Z6195 u28 28),Z1770,Z1770⟩,⟨(R u120 (R u88 Z2911 88) 120),(R Z7557 u104 104),(R u120 (R u88 Z2911 88) 120),(R u120 (R u88 Z2911 88) 120)⟩,(R (R Z4067 u14 14) u78 78)⟩,⟨⟨Z1023,(R Z5172 u84 84),Z1023,Z1023⟩,⟨(R (R Z2054 u38 38) u56 56),Z6745,(R (R Z2054 u38 38) u56 56),(R (R Z2054 u38 38) u56 56)⟩,(R u126 Z3206 126),Z4347⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4462,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u88 Z1104 88),(R Z5268 u107 107),(R u88 Z1104 88),(R u88 Z1104 88)⟩,⟨Z2162,Z6785,Z2162,Z2162⟩,Z3333⟩,⟨⟨(R u7 Z302 7),(R Z4803 u76 76),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1390,Z5522,Z1390,Z1390⟩,⟨(R u109 Z2430 109),Z7051,(R u109 Z2430 109),(R u109 Z2430 109)⟩,Z3591⟩,⟨⟨Z515,(R (R (R Z4942 u14 14) u78 78) u90 90),Z515,Z515⟩,⟨(R u88 Z1634 88),Z5957,(R u88 Z1634 88),(R u88 Z1634 88)⟩,⟨(R u115 Z2663 115),(R Z7283 u104 104),(R u115 Z2663 115),(R u115 Z2663 115)⟩,Z3874⟩,⟨⟨(R u1 Z827 1),(R Z5066 u84 84),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1831,Z6394,Z1831,Z1831⟩,⟨(R u121 Z2961 121),(R Z7751 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R Z4130 u84 84)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4599 u107 107),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u88 (R u71 Z1161 71) 88),(R Z5334 u90 90),(R u88 (R u71 Z1161 71) 88),(R u88 (R u71 Z1161 71) 88)⟩,⟨Z2207,Z6816,Z2207,Z2207⟩,Z3384⟩,⟨⟨(R u71 Z330 71),(R Z4843 u76 76),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1475,Z5668,Z1475,Z1475⟩,⟨(R Z2479 u64 64),Z7104,(R Z2479 u64 64),(R Z2479 u64 64)⟩,Z3656⟩,⟨⟨(R Z569 u28 28),(R (R Z4965 u14 14) u78 78),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨(R u65 Z1692 65),Z6030,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u120 Z2709 120),Z7409,(R u120 Z2709 120),(R u120 Z2709 120)⟩,Z3923⟩,⟨⟨Z878,(R Z5096 u84 84),Z878,Z878⟩,⟨(R Z1870 u104 104),(R Z6582 u104 104),(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R u57 Z3030 57),(R Z7810 u104 104),(R u57 Z3030 57),(R u57 Z3030 57)⟩,Z4225⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R (R Z4733 u14 14) u76 76) u78 78) u84 84),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1235,(R (R Z5388 u90 90) u107 107),Z1235,Z1235⟩,⟨Z2253,Z6865,Z2253,Z2253⟩,Z3439⟩,⟨⟨(R u88 (R u71 Z368 71) 88),(R Z4887 u76 76),(R u88 (R u71 Z368 71) 88),(R u88 (R u71 Z368 71) 88)⟩,⟨Z1553,Z5704,Z1553,Z1553⟩,⟨(R u121 (R u115 Z2548 115) 121),(R Z7164 u104 104),(R u121 (R u115 Z2548 115) 121),(R u121 (R u115 Z2548 115) 121)⟩,Z3760⟩,⟨⟨(R u7 Z716 7),(R (R Z4990 u14 14) u78 78),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u102 Z1750 102),Z6115,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R u120 (R u115 Z2852 115) 120),Z7472,(R u120 (R u115 Z2852 115) 120),(R u120 (R u115 Z2852 115) 120)⟩,(R Z4042 u76 76)⟩,⟨⟨(R Z942 u51 51),(R Z5132 u84 84),(R Z942 u51 51),(R Z942 u51 51)⟩,⟨(R u7 Z1986 7),Z6729,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R Z3118 u128 128),(R Z4291 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4758 u76 76) u84 84),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1355,Z5444,Z1355,Z1355⟩,⟨(R (R Z2291 u76 76) u107 107),Z6939,(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,Z3527⟩,⟨⟨Z443,(R (R (R Z4921 u14 14) u78 78) u90 90),Z443,Z443⟩,⟨Z1591,(R Z5798 u107 107),Z1591,Z1591⟩,⟨(R Z2608 u118 118),Z7202,(R Z2608 u118 118),(R Z2608 u118 118)⟩,Z3824⟩,⟨⟨Z778,(R (R (R Z5025 u14 14) u78 78) u107 107),Z778,Z778⟩,⟨(R u115 Z1794 115),Z6298,(R u115 Z1794 115),(R u115 Z1794 115)⟩,⟨(R u57 Z2940 57),(R (R Z7592 u28 28) u104 104),(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R (R Z4074 u14 14) u78 78)⟩,⟨⟨Z1054,(R Z5182 u84 84),Z1054,Z1054⟩,⟨(R u57 Z2097 57),Z6750,(R u57 Z2097 57),(R u57 Z2097 57)⟩,(R Z3233 u64 64),Z4370⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4486,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u88 Z1113 88),(R Z5283 u107 107),(R u88 Z1113 88),(R u88 Z1113 88)⟩,⟨Z2177,Z6790,Z2177,Z2177⟩,Z3351⟩,⟨⟨(R u7 Z317 7),(R Z4811 u76 76),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1427,Z5583,Z1427,Z1427⟩,⟨(R u109 Z2443 109),Z7073,(R u109 Z2443 109),(R u109 Z2443 109)⟩,Z3606⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R (R (R Z4948 u14 14) u78 78) u90 90),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R u88 Z1643 88),Z5970,(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨Z2680,Z7290,Z2680,Z2680⟩,Z3878⟩,⟨⟨(R u65 Z847 65),(R Z5072 u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1836,(R Z6454 u28 28),Z1836,Z1836⟩,⟨Z2965,(R (R Z7760 u28 28) u104 104),Z2965,Z2965⟩,(R Z4150 u84 84)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4650,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u71 Z1169 71),(R Z5353 u90 90),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2213,(R Z6844 u28 28),Z2213,Z2213⟩,Z3390⟩,⟨⟨Z334,(R (R Z4859 u76 76) u107 107),Z334,Z334⟩,⟨Z1481,(R Z5674 u107 107),Z1481,Z1481⟩,⟨(R (R (R Z2504 u104 104) u110 110) u128 128),(R Z7133 u28 28),(R (R (R Z2504 u104 104) u110 110) u128 128),(R (R (R Z2504 u104 104) u110 110) u128 128)⟩,Z3707⟩,⟨⟨(R (R Z621 u14 14) u45 45),(R (R Z4972 u14 14) u78 78),(R (R Z621 u14 14) u45 45),(R (R Z621 u14 14) u45 45)⟩,⟨(R u65 Z1700 65),Z6046,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2744,(R Z7444 u28 28),Z2744,Z2744⟩,(R (R (R Z3975 u14 14) u76 76) u78 78)⟩,⟨⟨Z897,(R Z5102 u84 84),Z897,Z897⟩,⟨(R u109 (R u102 Z1902 102) 109),Z6622,(R u109 (R u102 Z1902 102) 109),(R u109 (R u102 Z1902 102) 109)⟩,⟨(R u121 (R u115 Z3046 115) 121),Z7828,(R u121 (R u115 Z3046 115) 121),(R u121 (R u115 Z3046 115) 121)⟩,(R Z4254 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R Z4737 u14 14) u76 76) u78 78),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u57 Z1248 57),(R Z5401 u90 90),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2257,Z6872,Z2257,Z2257⟩,Z3469⟩,⟨⟨(R u1 Z398 1),(R (R (R Z4904 u14 14) u78 78) u84 84),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1559,(R Z5757 u107 107),Z1559,Z1559⟩,⟨Z2564,Z7168,Z2564,Z2564⟩,Z3775⟩,⟨⟨(R u71 Z733 71),(R (R Z4996 u14 14) u78 78),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1754,(R Z6149 u104 104),Z1754,Z1754⟩,⟨(R u120 (R u115 Z2856 115) 120),(R Z7491 u28 28),(R u120 (R u115 Z2856 115) 120),(R u120 (R u115 Z2856 115) 120)⟩,(R (R Z4053 u14 14) u78 78)⟩,⟨⟨(R Z964 u84 84),(R Z5150 u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u7 Z1996 7),Z6735,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u62 (R u57 Z3125 57) 62),(R Z4311 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4775 u76 76) u107 107),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1365 u28 28),(R Z5464 u107 107),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u109 Z2332 109),Z6957,(R u109 Z2332 109),(R u109 Z2332 109)⟩,Z3534⟩,⟨⟨Z460,(R (R Z4925 u14 14) u78 78),Z460,Z460⟩,⟨Z1597,(R Z5806 u107 107),Z1597,Z1597⟩,⟨(R u115 Z2644 115),(R Z7217 u28 28),(R u115 Z2644 115),(R u115 Z2644 115)⟩,Z3837⟩,⟨⟨Z794,(R (R Z5038 u14 14) u78 78),Z794,Z794⟩,⟨Z1819,Z6322,Z1819,Z1819⟩,⟨(R u57 Z2944 57),(R Z7623 u104 104),(R u57 Z2944 57),(R u57 Z2944 57)⟩,(R (R (R Z4086 u14 14) u78 78) u107 107)⟩,⟨⟨Z1070,(R Z5201 u90 90),Z1070,Z1070⟩,⟨(R u121 Z2119 121),Z6757,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R (R Z3258 u125 125) u128 128),(R Z4387 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4418,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1082,Z5218,Z1082,Z1082⟩,⟨Z2149,Z6765,Z2149,Z2149⟩,Z3318⟩,⟨⟨(R Z268 u14 14),(R (R Z4787 u76 76) u90 90),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1377,(R Z5479 u107 107),Z1377,Z1377⟩,⟨(R (R (R u109 Z2346 109) u110 110) u125 125),Z7040,(R (R (R u109 Z2346 109) u110 110) u125 125),(R (R (R u109 Z2346 109) u110 110) u125 125)⟩,Z3569⟩,⟨⟨(R (R Z491 u78 78) u90 90),(R (R Z4933 u14 14) u78 78),(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨Z1603,Z5842,Z1603,Z1603⟩,⟨(R u115 Z2656 115),(R Z7253 u28 28),(R u115 Z2656 115),(R u115 Z2656 115)⟩,Z3861⟩,⟨⟨(R Z808 u78 78),(R (R Z5046 u14 14) u78 78),(R Z808 u78 78),(R Z808 u78 78)⟩,⟨Z1824,Z6342,Z1824,Z1824⟩,⟨(R u121 Z2949 121),(R Z7648 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R (R Z4099 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4511,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u7 Z1141 7),Z5312,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2188 u110 110),Z6802,(R Z2188 u110 110),(R Z2188 u110 110)⟩,Z3359⟩,⟨⟨(R u71 Z322 71),(R (R Z4829 u76 76) u107 107),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R Z1445 u76 76) u84 84),Z5615,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2459,Z7080,Z2459,Z2459⟩,Z3618⟩,⟨⟨Z551,(R (R Z4954 u14 14) u78 78),Z551,Z551⟩,⟨Z1659,Z5994,Z1659,Z1659⟩,⟨(R u115 Z2694 115),(R Z7355 u28 28),(R u115 Z2694 115),(R u115 Z2694 115)⟩,Z3883⟩,⟨⟨(R u65 Z856 65),(R (R Z5082 u84 84) u90 90),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1858,(R Z6543 u28 28),Z1858,Z1858⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7777 u104 104),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R Z4166 u84 84)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4670,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u120 (R u88 Z1212 88) 120),(R Z5362 u90 90),(R u120 (R u88 Z1212 88) 120),(R u120 (R u88 Z1212 88) 120)⟩,⟨Z2246,Z6852,Z2246,Z2246⟩,Z3422⟩,⟨⟨(R u7 Z341 7),(R (R Z4869 u76 76) u107 107),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1497 u125 125),Z5689,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u57 Z2515 57),Z7152,(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3715⟩,⟨⟨(R u109 Z644 109),(R (R Z4979 u14 14) u78 78),(R u109 Z644 109),(R u109 Z644 109)⟩,⟨(R u102 Z1739 102),Z6074,(R u102 Z1739 102),(R u102 Z1739 102)⟩,⟨(R (R Z2769 u118 118) u125 125),Z7459,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩,(R Z3994 u76 76)⟩,⟨⟨(R Z915 u90 90),(R Z5115 u84 84),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R (R (R (R u102 Z1971 102) u104 104) u110 110) u118 118),(R Z6674 u104 104),(R (R (R (R u102 Z1971 102) u104 104) u110 110) u118 118),(R (R (R (R u102 Z1971 102) u104 104) u110 110) u118 118)⟩,Z3071,(R Z4274 u90 90)⟩⟩,⟨⟨⟨Z163,(R (R (R Z4744 u14 14) u76 76) u78 78),Z163,Z163⟩,⟨(R u121 Z1280 121),(R Z5417 u90 90),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2262,Z6879,Z2262,Z2262⟩,Z3500⟩,⟨⟨(R u65 Z424 65),(R (R (R Z4911 u14 14) u78 78) u84 84),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1580,Z5772,Z1580,Z1580⟩,⟨Z2581,Z7193,Z2581,Z2581⟩,Z3783⟩,⟨⟨(R u71 Z745 71),(R (R Z5014 u14 14) u78 78),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1762,Z6174,Z1762,Z1762⟩,⟨(R u115 Z2862 115),(R (R Z7526 u28 28) u104 104),(R u115 Z2862 115),(R u115 Z2862 115)⟩,(R (R Z4062 u14 14) u78 78)⟩,⟨⟨(R (R Z992 u24 24) u28 28),(R (R Z5158 u84 84) u107 107),(R (R Z992 u24 24) u28 28),(R (R Z992 u24 24) u28 28)⟩,⟨(R u71 Z2022 71),Z6742,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u62 Z3189 62),Z4330⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4434 u107 107),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1101 u30 30),Z5251,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2159,Z6780,Z2159,Z2159⟩,Z3326⟩,⟨⟨(R u102 Z289 102),(R (R Z4793 u76 76) u90 90),(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1385,Z5508,Z1385,Z1385⟩,⟨Z2406,(R Z7048 u104 104),Z2406,Z2406⟩,Z3575⟩,⟨⟨Z500,(R (R (R Z4938 u14 14) u78 78) u90 90),Z500,Z500⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5871,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u115 Z2660 115),Z7274,(R u115 Z2660 115),(R u115 Z2660 115)⟩,Z3866⟩,⟨⟨(R u1 Z817 1),(R (R Z5057 u84 84) u90 90),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1828,Z6374,Z1828,Z1828⟩,⟨(R u121 Z2955 121),(R (R Z7743 u28 28) u104 104),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R (R Z4115 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4582,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u7 Z1148 7),(R Z5325 u90 90),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2200,(R Z6813 u104 104),Z2200,Z2200⟩,Z3376⟩,⟨⟨(R u71 Z327 71),(R Z4839 u76 76),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1470 u30 30),(R Z5663 u107 107),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2472,Z7093,Z2472,Z2472⟩,Z3645⟩,⟨⟨Z559,(R (R Z4960 u14 14) u78 78),Z559,Z559⟩,⟨(R u1 Z1674 1),Z6018,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u115 Z2700 115),(R Z7406 u104 104),(R u115 Z2700 115),(R u115 Z2700 115)⟩,(R Z3895 u76 76)⟩,⟨⟨Z873,(R Z5089 u84 84),Z873,Z873⟩,⟨(R Z1866 u104 104),(R Z6559 u28 28),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u57 Z3019 57),Z7799,(R u57 Z3019 57),(R u57 Z3019 57)⟩,(R Z4187 u84 84)⟩⟩,⟨⟨⟨Z88,Z4691,Z88,Z88⟩,⟨(R u120 (R u88 Z1224 88) 120),(R Z5380 u90 90),(R u120 (R u88 Z1224 88) 120),(R u120 (R u88 Z1224 88) 120)⟩,⟨Z2250,Z6859,Z2250,Z2250⟩,Z3428⟩,⟨⟨(R u88 (R u71 Z363 71) 88),(R (R Z4875 u76 76) u107 107),(R u88 (R u71 Z363 71) 88),(R u88 (R u71 Z363 71) 88)⟩,⟨(R u126 Z1535 126),Z5696,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u121 Z2542 121),Z7156,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3749⟩,⟨⟨(R u7 Z710 7),(R (R Z4985 u14 14) u78 78),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u102 Z1744 102),Z6103,(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨(R u62 Z2790 62),(R Z7469 u104 104),(R u62 Z2790 62),(R u62 Z2790 62)⟩,(R (R Z4014 u76 76) u107 107)⟩,⟨⟨Z938,(R Z5128 u84 84),Z938,Z938⟩,⟨(R (R (R (R u102 Z1976 102) u104 104) u110 110) u118 118),Z6717,(R (R (R (R u102 Z1976 102) u104 104) u110 110) u118 118),(R (R (R (R u102 Z1976 102) u104 104) u110 110) u118 118)⟩,(R (R Z3097 u28 28) u64 64),(R (R Z4280 u90 90) u107 107)⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R (R Z4750 u14 14) u76 76) u78 78),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R Z1312 u28 28),Z5429,(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2285,(R Z6896 u104 104),Z2285,Z2285⟩,Z3509⟩,⟨⟨(R u65 Z431 65),(R (R (R Z4917 u14 14) u78 78) u84 84),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1588,Z5785,Z1588,Z1588⟩,⟨Z2586,Z7199,Z2586,Z2586⟩,Z3806⟩,⟨⟨(R u71 Z751 71),(R (R Z5020 u14 14) u78 78),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1788 u51 51),(R Z6214 u104 104),(R Z1788 u51 51),(R Z1788 u51 51)⟩,⟨(R (R u120 (R (R Z2925 u104 104) u118 118) 120) u128 128),(R Z7558 u104 104),(R (R u120 (R (R Z2925 u104 104) u118 118) 120) u128 128),(R (R u120 (R (R Z2925 u104 104) u118 118) 120) u128 128)⟩,(R (R Z4068 u14 14) u78 78)⟩,⟨⟨Z1032,(R Z5174 u84 84),Z1032,Z1032⟩,⟨(R Z2055 u56 56),Z6746,(R Z2055 u56 56),(R Z2055 u56 56)⟩,(R (R u126 (R (R (R Z3210 u110 110) u118 118) u125 125) 126) u128 128),Z4362⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4466,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u88 Z1105 88),Z5271,(R u88 Z1105 88),(R u88 Z1105 88)⟩,⟨Z2164,Z6786,Z2164,Z2164⟩,Z3337⟩,⟨⟨(R u7 Z305 7),(R (R Z4804 u76 76) u107 107),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1391,Z5528,Z1391,Z1391⟩,⟨(R u109 Z2431 109),Z7068,(R u109 Z2431 109),(R u109 Z2431 109)⟩,Z3593⟩,⟨⟨Z519,(R (R (R (R Z4943 u14 14) u78 78) u90 90) u107 107),Z519,Z519⟩,⟨(R u88 Z1637 88),Z5958,(R u88 Z1637 88),(R u88 Z1637 88)⟩,⟨(R u115 Z2664 115),(R Z7285 u104 104),(R u115 Z2664 115),(R u115 Z2664 115)⟩,Z3875⟩,⟨⟨(R u65 Z840 65),(R Z5067 u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1833,(R Z6410 u28 28),Z1833,Z1833⟩,⟨(R u121 Z2962 121),(R Z7752 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R Z4131 u84 84)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4614 u107 107),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u88 (R u71 Z1163 71) 88),(R Z5336 u90 90),(R u88 (R u71 Z1163 71) 88),(R u88 (R u71 Z1163 71) 88)⟩,⟨Z2209,(R Z6840 u28 28),Z2209,Z2209⟩,Z3385⟩,⟨⟨(R u71 Z331 71),(R Z4845 u76 76),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1476,Z5670,Z1476,Z1476⟩,⟨(R Z2480 u64 64),Z7105,(R Z2480 u64 64),(R Z2480 u64 64)⟩,Z3689⟩,⟨⟨(R Z572 u28 28),(R (R Z4966 u14 14) u78 78),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨(R u65 Z1694 65),Z6034,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2740,Z7416,Z2740,Z2740⟩,Z3935⟩,⟨⟨Z879,(R Z5098 u84 84),Z879,Z879⟩,⟨Z1871,Z6590,Z1871,Z1871⟩,⟨(R u57 Z3031 57),(R Z7823 u104 104),(R u57 Z3031 57),(R u57 Z3031 57)⟩,Z4227⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z4734 u14 14) u76 76) u78 78),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u57 Z1239 57),(R (R Z5389 u90 90) u107 107),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2254,Z6866,Z2254,Z2254⟩,Z3441⟩,⟨⟨(R u1 Z389 1),(R Z4888 u76 76),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1554,Z5707,Z1554,Z1554⟩,⟨(R u121 Z2550 121),(R Z7165 u104 104),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3762⟩,⟨⟨(R u7 Z722 7),(R (R Z4992 u14 14) u78 78),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u102 Z1751 102),Z6118,(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R u120 Z2853 120),(R Z7479 u104 104),(R u120 Z2853 120),(R u120 Z2853 120)⟩,(R Z4046 u76 76)⟩,⟨⟨(R Z943 u51 51),(R Z5136 u84 84),(R Z943 u51 51),(R Z943 u51 51)⟩,⟨(R u7 Z1987 7),Z6731,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R Z3119 u128 128),(R Z4298 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4762 u76 76) u84 84),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1358,Z5447,Z1358,Z1358⟩,⟨(R (R Z2292 u76 76) u107 107),(R Z6941 u104 104),(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,Z3528⟩,⟨⟨Z450,(R (R Z4922 u14 14) u78 78),Z450,Z450⟩,⟨Z1592,(R Z5800 u107 107),Z1592,Z1592⟩,⟨(R Z2611 u118 118),(R Z7205 u28 28),(R Z2611 u118 118),(R Z2611 u118 118)⟩,Z3830⟩,⟨⟨(R Z779 u14 14),(R (R (R Z5027 u14 14) u78 78) u107 107),(R Z779 u14 14),(R Z779 u14 14)⟩,⟨(R u115 Z1797 115),(R Z6310 u28 28),(R u115 Z1797 115),(R u115 Z1797 115)⟩,⟨(R u57 Z2941 57),(R Z7593 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R (R Z4081 u14 14) u78 78)⟩,⟨⟨Z1058,(R Z5189 u84 84),Z1058,Z1058⟩,⟨(R u57 Z2099 57),Z6751,(R u57 Z2099 57),(R u57 Z2099 57)⟩,(R Z3234 u64 64),Z4374⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4490,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u88 Z1114 88),Z5292,(R u88 Z1114 88),(R u88 Z1114 88)⟩,⟨(R Z2183 u110 110),Z6791,(R Z2183 u110 110),(R Z2183 u110 110)⟩,Z3352⟩,⟨⟨(R u71 Z318 71),(R Z4814 u76 76),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),Z5586,(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R Z2452 u107 107),Z7075,(R Z2452 u107 107),(R Z2452 u107 107)⟩,Z3613⟩,⟨⟨(R Z545 u107 107),(R (R (R Z4950 u14 14) u78 78) u90 90),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1644,Z5974,Z1644,Z1644⟩,⟨Z2681,Z7307,Z2681,Z2681⟩,Z3879⟩,⟨⟨(R u65 Z849 65),(R (R Z5073 u84 84) u90 90),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1837,Z6466,Z1837,Z1837⟩,⟨(R u62 (R u57 Z2966 57) 62),(R (R Z7761 u28 28) u104 104),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,(R (R Z4154 u84 84) u107 107)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4651,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u71 Z1171 71),(R (R Z5354 u90 90) u107 107),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2242,(R Z6845 u28 28),Z2242,Z2242⟩,Z3412⟩,⟨⟨(R u7 Z335 7),(R Z4862 u76 76),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1487,(R Z5676 u107 107),Z1487,Z1487⟩,⟨(R (R Z2505 u104 104) u128 128),(R Z7140 u104 104),(R (R Z2505 u104 104) u128 128),(R (R Z2505 u104 104) u128 128)⟩,Z3708⟩,⟨⟨(R (R Z624 u14 14) u45 45),(R (R Z4973 u14 14) u78 78),(R (R Z624 u14 14) u45 45),(R (R Z624 u14 14) u45 45)⟩,⟨(R u65 Z1701 65),Z6050,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2745,(R Z7445 u28 28),Z2745,Z2745⟩,(R (R Z3978 u76 76) u84 84)⟩,⟨⟨Z909,(R Z5105 u84 84),Z909,Z909⟩,⟨(R u109 (R u102 Z1905 102) 109),(R Z6634 u104 104),(R u109 (R u102 Z1905 102) 109),(R u109 (R u102 Z1905 102) 109)⟩,⟨(R u121 Z3048 121),Z7830,(R u121 Z3048 121),(R u121 Z3048 121)⟩,(R Z4259 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R Z4738 u14 14) u76 76) u78 78),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u121 Z1274 121),(R Z5402 u90 90),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2258,(R Z6874 u104 104),Z2258,Z2258⟩,Z3470⟩,⟨⟨(R u65 Z415 65),(R (R (R (R Z4905 u14 14) u78 78) u84 84) u90 90),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1560,(R Z5759 u107 107),Z1560,Z1560⟩,⟨Z2572,Z7170,Z2572,Z2572⟩,Z3776⟩,⟨⟨(R u71 Z736 71),(R (R Z4998 u14 14) u78 78),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u102 Z1755 102),(R Z6150 u104 104),(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u120 (R u115 Z2857 115) 120),(R Z7496 u104 104),(R u120 (R u115 Z2857 115) 120),(R u120 (R u115 Z2857 115) 120)⟩,(R (R Z4054 u14 14) u78 78)⟩,⟨⟨Z973,(R Z5151 u84 84),Z973,Z973⟩,⟨(R u71 Z2016 71),(R Z6738 u28 28),(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u62 (R u57 Z3129 57) 62),(R Z4312 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4778 u76 76),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1369,Z5466,Z1369,Z1369⟩,⟨(R u109 Z2336 109),(R (R Z6996 u28 28) u104 104),(R u109 Z2336 109),(R u109 Z2336 109)⟩,Z3563⟩,⟨⟨(R Z462 u14 14),(R (R Z4927 u14 14) u78 78),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1598,(R Z5812 u107 107),Z1598,Z1598⟩,⟨(R u115 Z2649 115),Z7224,(R u115 Z2649 115),(R u115 Z2649 115)⟩,Z3854⟩,⟨⟨Z804,(R (R Z5040 u14 14) u78 78),Z804,Z804⟩,⟨Z1820,(R Z6330 u104 104),Z1820,Z1820⟩,⟨(R u57 Z2945 57),(R Z7624 u104 104),(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R (R (R Z4087 u14 14) u78 78) u107 107)⟩,⟨⟨Z1072,(R Z5202 u90 90),Z1072,Z1072⟩,⟨(R u121 (R u109 Z2126 109) 121),(R Z6759 u104 104),(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,(R (R Z3259 u125 125) u128 128),Z4394⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22903 ok22903)
