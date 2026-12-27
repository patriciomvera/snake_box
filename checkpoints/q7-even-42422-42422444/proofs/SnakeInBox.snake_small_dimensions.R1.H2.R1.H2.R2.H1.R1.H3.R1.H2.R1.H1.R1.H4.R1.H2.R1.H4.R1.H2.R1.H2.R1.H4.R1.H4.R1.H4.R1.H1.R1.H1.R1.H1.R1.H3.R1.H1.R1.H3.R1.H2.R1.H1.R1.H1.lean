import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s35075 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3219847) (lf 7969849213937586257956) (lf 57349)) (node (lf 2885984291) (lf 14227767320) (lf 2885984291) (lf 2885984291)) (node (lf 129207314800843) (lf 1008906378532012084) (lf 129207314800843) (lf 129207314800843)) (node (lf 62129856929839) (lf 6493929528659879837704) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 9740061028098951421958) (lf 100064618266664) (lf 114361558220880) (lf 9740061028098951421958)) (node (lf 3288703019) (lf 9150404801462079504412) (lf 3288703019) (lf 3288703019)) (node (lf 1531270608053633044) (lf 1144042956669141044) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 206716307161176) (lf 6272559594774731063308) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 9731940489) (lf 100061329932299) (lf 9731940489) (lf 9731940489)) (node (lf 1499315) (lf 12214255656) (lf 1499315) (lf 1499315)) (node (lf 14832853149) (lf 9371900858127027437632) (lf 14832853149) (lf 14832853149)) (node (lf 3244315) (lf 8191029990041315360788) (lf 3244315) (lf 3244315))) (node (node (lf 10404098780955983101962) (lf 1035947770123173978) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 11732696719070564040734) (lf 9371765739143089799212) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 129757943185604) (lf 1035947767908483148) (lf 129757943185604) (lf 129757943185604)) (node (lf 3342673) (lf 7969786155846221561878) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1204357) (lf 9328558104) (lf 891813892429758502) (lf 1204357)) (node (lf 29140078370853) (lf 123151745466392) (lf 29140078370853) (lf 29140078370853)) (node (lf 5436465227) (lf 1144019866924613684) (lf 5436465227) (lf 5436465227)) (node (lf 62129856716849) (lf 1044909887320227848) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1155085) (lf 819749699241558060) (lf 909835983762571334) (lf 1155085)) (node (lf 1062944631225090188) (lf 123155772080156) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 48934106488855) (lf 12214517814) (lf 48934106488855) (lf 48934106488855)) (node (lf 140204310257855) (lf 6272586616372495335436) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 10403111059) (lf 105558888153095) (lf 10403111059) (lf 10403111059)) (node (lf 105015777091751) (lf 116553870311464) (lf 105015777091751) (lf 105015777091751)) (node (lf 105785658228184424395685918) (lf 704588) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3326247) (lf 6493992585651732906004) (lf 3326247) (lf 3326247))) (node (node (lf 15944730714125) (lf 1117024658312331376) (lf 15944730714125) (lf 15944730714125)) (node (lf 4362592289) (lf 123156845821996) (lf 4362592289) (lf 4362592289)) (node (lf 135805324288199) (lf 8855446078252865290324) (lf 135805324288199) (lf 135805324288199)) (node (lf 3440987) (lf 7453232287984164061210) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1409359877) (lf 131948911722507) (lf 972868786359828518) (lf 1409359877)) (node (lf 127005875364007) (lf 864776894657396764) (lf 127005875364007) (lf 127005875364007)) (node (lf 999913480378728646) (lf 131948912148532) (lf 999913480378728646) (lf 999913480378728646)) (node (lf 811091) (lf 8560036922513145774088) (lf 811091) (lf 811091))) (node (node (lf 647185) (lf 105562444922932) (lf 1044953868188581976) (lf 647185)) (node (lf 11745452199) (lf 8486511165991677591580) (lf 11745452199) (lf 11745452199)) (node (lf 66526963769369) (lf 1144014369366655030) (lf 66526963769369) (lf 66526963769369)) (node (lf 3547567) (lf 7010528436916257636364) (lf 3547567) (lf 3547567))) (node (node (lf 954848892909928580) (lf 14630838362) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 9076653869361651826838) (lf 1144034160575987752) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 53332287299617) (lf 14630469718) (lf 53332287299617) (lf 53332287299617)) (node (lf 3424567) (lf 8191246162823429537812) (lf 3424567) (lf 3424567))) (node (node (lf 2214846491) (lf 94561490010136) (lf 2214846491) (lf 2214846491)) (node (lf 13624713411) (lf 8486457131592242069548) (lf 13624713411) (lf 13624713411)) (node (lf 1621357445551800360) (lf 1144050653250650198) (lf 1621357445551800360) (lf 1621357445551800360)) (node (lf 3457383) (lf 118759604551712) (lf 3457383) (lf 3457383)))) (node (node (node (lf 13221666949) (lf 954848888546885643) (lf 8191327243009885143088) (lf 13221666949)) (node (lf 10920940892388331929636) (lf 9371720694350722990108) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 6107603027) (lf 139646433148980) (lf 6107603027) (lf 6107603027)) (node (lf 8523800679) (lf 7969885227341442498568) (lf 8523800679) (lf 8523800679))) (node (node (lf 1695879) (lf 131948911951883) (lf 1695879) (lf 1695879)) (node (lf 91882494649641645491159056) (lf 1053936877918584872) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 1558295504352788506) (lf 123158187999296) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3260687) (lf 7969885229540465754124) (lf 3260687) (lf 3260687))) (node (node (lf 100065692762246) (lf 116554004594699) (lf 100065692762246) (lf 100065692762246)) (node (lf 11946770586) (lf 954857684640104492) (lf 11946770586) (lf 11946770586)) (node (lf 1859779) (lf 136354475212896) (lf 1859779) (lf 1859779)) (node (lf 3293511) (lf 999881586956828694) (lf 3293511) (lf 3293511))) (node (node (lf 999903581552459926) (lf 123151745187864) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1630279) (lf 8855446056262632734764) (lf 1630279) (lf 1630279)) (node (lf 130307900137643) (lf 630578716770140168) (lf 130307900137643) (lf 130307900137643)) (node (lf 3457393) (lf 7453232293481722200100) (lf 3457393) (lf 3457393))))) (node (node (node (node (lf 548869) (lf 3408255) (lf 8191291207615796346916) (lf 548869)) (node (lf 11208532131) (lf 15435874328) (lf 11208532131) (lf 11208532131)) (node (lf 1053962173398212746) (lf 1116992771199516724) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 69826438324327) (lf 7969669054559328321544) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 9195012228) (lf 116557292929064) (lf 1044957171689521246) (lf 9195012228)) (node (lf 11068262641749675245580) (lf 7822284264148849655836) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 121510330785989) (lf 105565330604086) (lf 121510330785989) (lf 121510330785989)) (node (lf 136904835801273) (lf 7231790286609372577804) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 14026940553) (lf 1008906378532012043) (lf 14026940553) (lf 14026940553)) (node (lf 1466515) (lf 1008911876090232872) (lf 1466515) (lf 1466515)) (node (lf 1008927827197329564) (lf 8265123235300205346880) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 3178785) (lf 7969687075554907602964) (lf 3178785) (lf 3178785))) (node (node (lf 10671595675) (lf 1080983764853276683) (lf 10671595675) (lf 10671595675)) (node (lf 17114341567) (lf 864785692227010604) (lf 17114341567) (lf 17114341567)) (node (lf 129757942939812) (lf 1117021358502264908) (lf 129757942939812) (lf 129757942939812)) (node (lf 3473749) (lf 8191246163922941165590) (lf 3473749) (lf 3473749)))) (node (node (node (lf 1204359) (lf 1105944) (lf 999900283486847014) (lf 1204359)) (node (lf 94569074278532) (lf 1008926169741606936) (lf 94569074278532) (lf 94569074278532)) (node (lf 5302214727) (lf 14630469684) (lf 5302214727) (lf 5302214727)) (node (lf 1657386792259289136) (lf 7305649318299359805448) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 81000834017446539126980612) (lf 94563100622859) (lf 999907976310145094) (lf 81000834017446539126980612)) (node (lf 3288719399) (lf 136349911810076) (lf 3288719399) (lf 3288719399)) (node (lf 103367511432038939215151126) (lf 128655075131446) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 17114579134) (lf 7969687071156861091852) (lf 17114579134) (lf 17114579134))) (node (node (lf 14161240211) (lf 1008911876090232843) (lf 14161240211) (lf 14161240211)) (node (lf 135802102669479) (lf 131948912148520) (lf 135802102669479) (lf 135802102669479)) (node (lf 140202699612367) (lf 15704342604) (lf 140202699612367) (lf 140202699612367)) (node (lf 3244331) (lf 7969741118750436147220) (lf 3244331) (lf 3244331))) (node (node (lf 2214830093) (lf 774704900767711256) (lf 2214830093) (lf 2214830093)) (node (lf 106115624272048) (lf 136350985551916) (lf 106115624272048) (lf 106115624272048)) (node (lf 135805189808295) (lf 8855473099850629562452) (lf 135805189808295) (lf 135805189808295)) (node (lf 3244383) (lf 8191327230915257237530) (lf 3244383) (lf 3244383)))) (node (node (node (lf 2483134469) (lf 85764591550475) (lf 7969786166841337839658) (lf 2483134469)) (node (lf 1035927981531652230) (lf 1053928081825529884) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 12396716465226540220432) (lf 1008922871206674484) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 2023651) (lf 7305703361494888349704) (lf 2023651) (lf 2023651))) (node (node (lf 647215) (lf 9328754740) (lf 647215) (lf 647215)) (node (lf 35737416622125) (lf 8634112140179386712092) (lf 35737416622125) (lf 35737416622125)) (node (lf 136354476007636) (lf 9371927874227233570870) (lf 136354476007636) (lf 136354476007636)) (node (lf 3227913) (lf 8191120057635816423436) (lf 3227913) (lf 3227913))) (node (node (lf 116558702747780) (lf 15435874315) (lf 116558702747780) (lf 116558702747780)) (node (lf 136352328261814) (lf 1117015860944044072) (lf 136352328261814) (lf 136352328261814)) (node (lf 123710025212121) (lf 16107044950) (lf 123710025212121) (lf 123710025212121)) (node (lf 3244351) (lf 8191264177221939052564) (lf 3244351) (lf 3244351))) (node (node (lf 2080595991) (lf 94563771711512) (lf 2080595991) (lf 2080595991)) (node (lf 14161600707) (lf 9371900847131911159852) (lf 14161600707) (lf 14161600707)) (node (lf 16712016103) (lf 8855473103149164445786) (lf 16712016103) (lf 16712016103)) (node (lf 3391851) (lf 909835981346619424) (lf 3391851) (lf 3391851)))) (node (node (node (lf 319495) (lf 981870489734168604) (lf 909834889216999492) (lf 319495)) (node (lf 10994736874783114616842) (lf 85767007666204) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 5839151123) (lf 1080983764853276724) (lf 5839151123) (lf 5839151123)) (node (lf 7986798647) (lf 8191264170624869285896) (lf 7986798647) (lf 7986798647))) (node (node (lf 7600842271574581133446) (lf 136348770959412) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 106114751766673) (lf 105557411659816) (lf 106114751766673) (lf 106114751766673)) (node (lf 121510733439131) (lf 136352327729216) (lf 121510733439131) (lf 121510733439131)) (node (lf 3195157) (lf 8560199054298754662412) (lf 3195157) (lf 3195157))) (node (node (lf 13745439023113) (lf 1144030862645379156) (lf 13745439023113) (lf 13745439023113)) (node (lf 532509) (lf 1035922479140732972) (lf 532509) (lf 532509)) (node (lf 15504007331) (lf 136354877866086) (lf 15504007331) (lf 15504007331)) (node (lf 3244363) (lf 7969732112650693017622) (lf 3244363) (lf 3244363))) (node (node (lf 35736342732825) (lf 136347495333912) (lf 35736342732825) (lf 35736342732825)) (node (lf 98531217821735768159698950) (lf 8855473077860397006892) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 129758144315562) (lf 5534689829625983565832) (lf 129758144315562) (lf 129758144315562)) (node (lf 3391859) (lf 7969759141945038684196) (lf 3391859) (lf 3391859))))) (node (node (node (node (lf 286731) (lf 3539327) (lf 1044925280886259748) (lf 286731)) (node (lf 11476983971) (lf 17046683672) (lf 11476983971) (lf 11476983971)) (node (lf 44535388921869) (lf 954868679756480564) (lf 44535388921869) (lf 44535388921869)) (node (lf 110621361578709332567834670) (lf 6493947543058389352456) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 106507) (lf 128652189450280) (lf 8191327250706466537534) (lf 106507)) (node (lf 95119232770189) (lf 8486367050803601473564) (lf 95119232770189) (lf 95119232770189)) (node (lf 121510330671253) (lf 8043645207327418089526) (lf 121510330671253) (lf 121510330671253)) (node (lf 136904768684216) (lf 7969660049559096819724) (lf 136904768684216) (lf 136904768684216))) (node (node (lf 1812111379) (lf 1080963973643681803) (lf 1812111379) (lf 1812111379)) (node (lf 1499191) (lf 704552) (lf 1499191) (lf 1499191)) (node (lf 69825498701911) (lf 8486511185782886891584) (lf 69825498701911) (lf 69825498701911)) (node (lf 3326241) (lf 891794094777696276) (lf 3326241) (lf 3326241))) (node (node (lf 10671579283) (lf 1053965465221333003) (lf 10671579283) (lf 10671579283)) (node (lf 12819292319) (lf 8633941012189639344172) (lf 12819292319) (lf 12819292319)) (node (lf 57731273252903) (lf 1035944469373567060) (lf 57731273252903) (lf 57731273252903)) (node (lf 3408215) (lf 8560289131788860375062) (lf 3408215) (lf 3408215)))) (node (node (node (lf 1335435) (lf 116557561364504) (lf 7453376409769309945894) (lf 1335435)) (node (lf 56628540153895) (lf 1035951066443415576) (lf 56628540153895) (lf 56628540153895)) (node (lf 7449731143) (lf 16107044916) (lf 7449731143) (lf 7449731143)) (node (lf 132506789224625) (lf 738665113061720072) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 6346382602072256233604) (lf 1053936877918584843) (lf 972888577569128522) (lf 6346382602072256233604)) (node (lf 4228243499) (lf 1116978477548535836) (lf 4228243499) (lf 4228243499)) (node (lf 66526426882133) (lf 1053942375476985910) (lf 66526426882133) (lf 66526426882133)) (node (lf 3195139) (lf 101164465258508) (lf 3195139) (lf 3195139))) (node (node (lf 46731190542357) (lf 1116998268757737483) (lf 46731190542357) (lf 46731190542357)) (node (lf 100617327796375) (lf 1008922871206674472) (lf 100617327796375) (lf 100617327796375)) (node (lf 1144037465621479582) (lf 14227783764) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3178801) (lf 891813891221798932) (lf 3178801) (lf 3178801))) (node (node (lf 121506572230797) (lf 1035913683047514136) (lf 121506572230797) (lf 121506572230797)) (node (lf 12953518256) (lf 1008900880974053420) (lf 12953518256) (lf 12953518256)) (node (lf 9076843046387410583718) (lf 9372026969911710318676) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3375457) (lf 999890383049900064) (lf 3375457) (lf 3375457)))) (node (node (node (lf 9463472261) (lf 85771235524636) (lf 8560199070791429079082) (lf 9463472261)) (node (lf 57727112241189) (lf 7084324429206577840156) (lf 57727112241189) (lf 57727112241189)) (node (lf 131956429430990) (lf 1117009263874179124) (lf 131956429430990) (lf 131956429430990)) (node (lf 1859763) (lf 792708308590264328) (lf 1859763) (lf 1859763))) (node (node (lf 1302673) (lf 5771788299) (lf 1302673) (lf 1302673)) (node (lf 62125695672361) (lf 9371999917527620468764) (lf 62125695672361) (lf 62125695672361)) (node (lf 16644833497) (lf 9371954895824997842998) (lf 16644833497) (lf 16644833497)) (node (lf 3178765) (lf 882806691430170636) (lf 3178765) (lf 3178765))) (node (node (lf 47830836371475) (lf 16644137080) (lf 47830836371475) (lf 47830836371475)) (node (lf 16644571321) (lf 1117021358502264872) (lf 16644571321) (lf 16644571321)) (node (lf 123709958095064) (lf 126458467762266) (lf 123709958095064) (lf 123709958095064)) (node (lf 3547567) (lf 8191327227616722354196) (lf 3547567) (lf 3547567))) (node (node (lf 6375596055) (lf 1080958476085461016) (lf 6375596055) (lf 6375596055)) (node (lf 8338874188302428700867) (lf 1116987273641639980) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1925227) (lf 9372026973210245202010) (lf 1925227) (lf 1925227)) (node (lf 3162479) (lf 1044946171204288544) (lf 3162479) (lf 3162479)))) (node (node (node (lf 1368199) (lf 1116978477548142603) (lf 972886383511928902) (lf 1368199)) (node (lf 11611234467) (lf 1008892084880834588) (lf 11611234467) (lf 11611234467)) (node (lf 14698569923) (lf 1053965465221333044) (lf 14698569923) (lf 14698569923)) (node (lf 16712130743) (lf 972852293685411848) (lf 16712130743) (lf 16712130743))) (node (node (lf 3288473613) (lf 864791193073483830) (lf 3288473613) (lf 3288473613)) (node (lf 864788446912544912) (lf 5771788328) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 122610245001371) (lf 981890277923455040) (lf 122610245001371) (lf 122610245001371)) (node (lf 3227927) (lf 972854492708667404) (lf 3227927) (lf 3227927))) (node (node (lf 48929945346057) (lf 126452897726550) (lf 48929945346057) (lf 48929945346057)) (node (lf 1564735) (lf 1144008871808237612) (lf 1564735) (lf 1564735)) (node (lf 15638225093) (lf 139653681234026) (lf 15638225093) (lf 15638225093)) (node (lf 3391821) (lf 7305658333195195957270) (lf 3391821) (lf 3391821))) (node (node (lf 35736342700049) (lf 12885426200) (lf 35736342700049) (lf 35736342700049)) (node (lf 126457193447558) (lf 9150666019036560490540) (lf 126457193447558) (lf 126457193447558)) (node (lf 1941739) (lf 7305577260705321746440) (lf 1941739) (lf 1941739)) (node (lf 3252619) (lf 7969786163542802956324) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 548899) (lf 85771235328024) (lf 7969786164642314584102) (lf 548899)) (node (lf 15235113123) (lf 1053958868151468056) (lf 15235113123) (lf 15235113123)) (node (lf 1495239061920104460) (lf 1035933474257109044) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 110621361574202983892762670) (lf 891787497707929608) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 1155211) (lf 139646432772107) (lf 8191327254005001420868) (lf 1155211)) (node (lf 130303739076749) (lf 10469605404) (lf 130303739076749) (lf 130303739076749)) (node (lf 990909030104334484) (lf 8855301946572114755638) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 69826438225983) (lf 675616912067182604) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 10134659219) (lf 1144014369366392843) (lf 10134659219) (lf 10134659219)) (node (lf 11437512780695877238806) (lf 15704342568) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 69825364418639) (lf 9150620994035402981440) (lf 69825364418639) (lf 69825364418639)) (node (lf 3211559) (lf 1044916484389994516) (lf 3211559) (lf 3211559))) (node (node (lf 1286173) (lf 1144037459110920203) (lf 1286173) (lf 1286173)) (node (lf 140200551833775) (lf 11543347244) (lf 140200551833775) (lf 140200551833775)) (node (lf 61029808136231) (lf 8265123246295321624660) (lf 61029808136231) (lf 61029808136231)) (node (lf 3227993) (lf 909811792090497050) (lf 3227993) (lf 3227993)))) (node (node (node (lf 1597603) (lf 123151744958475) (lf 909818391576526886) (lf 1597603)) (node (lf 88859811120685952419553286) (lf 1080990361923141656) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 14966989007) (lf 5771984948) (lf 14966989007) (lf 14966989007)) (node (lf 132506722107568) (lf 7305658325498614562824) (lf 132506722107568) (lf 132506722107568))) (node (node (lf 774704907278172292) (lf 100064618266676) (lf 8560262142076933308496) (lf 774704907278172292)) (node (lf 7449600047) (lf 9371900838335818137628) (lf 7449600047) (lf 7449600047)) (node (lf 66526426882073) (lf 8634031089679745056822) (lf 66526426882073) (lf 66526426882073)) (node (lf 3350935) (lf 1044912086343483404) (lf 3350935) (lf 3350935))) (node (node (lf 83418980732527781374738436) (lf 14228185172) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 7010591510958326464662) (lf 123151745466408) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1843297) (lf 128657088397396) (lf 1843297) (lf 1843297)) (node (lf 3326257) (lf 7453340371076686266388) (lf 3326257) (lf 3326257))) (node (node (lf 120956816408716) (lf 105557411561496) (lf 120956816408716) (lf 120956816408716)) (node (lf 5033746499) (lf 1116987273641558060) (lf 5033746499) (lf 5033746499)) (node (lf 66528037642343) (lf 1117015860944044118) (lf 66528037642343) (lf 66528037642343)) (node (lf 3514795) (lf 891809487940616224) (lf 3514795) (lf 3514795)))) (node (node (node (lf 10000375941) (lf 10470088732) (lf 1044936280431722544) (lf 10000375941)) (node (lf 26940786647049) (lf 8043555121041219354652) (lf 26940786647049) (lf 26940786647049)) (node (lf 1080987069898670224) (lf 126450683002932) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 8523817079) (lf 1044936277747367944) (lf 8523817079) (lf 8523817079))) (node (node (lf 1433739) (lf 123154362794036) (lf 1433739) (lf 1433739)) (node (lf 62125695639569) (lf 11543085096) (lf 62125695639569) (lf 62125695639569)) (node (lf 52232909840411) (lf 12885524544) (lf 52232909840411) (lf 52232909840411)) (node (lf 3326221) (lf 101164465897484) (lf 3326221) (lf 3326221))) (node (node (lf 84023517546408279781031942) (lf 128649974611979) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12013887643) (lf 819749693805723692) (lf 12013887643) (lf 12013887643)) (node (lf 1859683) (lf 139652607492186) (lf 1859683) (lf 1859683)) (node (lf 3162439) (lf 747680004065984534) (lf 3162439) (lf 3162439))) (node (node (lf 14966579355) (lf 105557411659800) (lf 14966579355) (lf 14966579355)) (node (lf 1459208065340948484) (lf 8855419034664868462636) (lf 1459208065340948484) (lf 1459208065340948484)) (node (lf 1630363545429098570) (lf 9150639026026098540640) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3342703) (lf 1044957166320730144) (lf 3342703) (lf 3342703)))) (node (node (node (lf 79790579942186610048679940) (lf 3489988615) (lf 936859785516154954) (lf 79790579942186610048679940)) (node (lf 15771984035) (lf 1144000075715215388) (lf 15771984035) (lf 15771984035)) (node (lf 46734814781461) (lf 1080990361923141684) (lf 46734814781461) (lf 46734814781461)) (node (lf 1144050661371723958) (lf 5682263784414951669772) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 5435957257) (lf 100064618446902) (lf 5435957257) (lf 5435957257)) (node (lf 1080969475564880016) (lf 128649974415400) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 990912328639266970) (lf 8265096213702441074752) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3408153) (lf 6124994653782087483412) (lf 3408153) (lf 3408153))) (node (node (lf 48930482233353) (lf 136347495612427) (lf 48930482233353) (lf 48930482233353)) (node (lf 69823216672815) (lf 8043600165833586163756) (lf 69823216672815) (lf 69823216672815)) (node (lf 15906709701) (lf 1035944469373550668) (lf 15906709701) (lf 15906709701)) (node (lf 3211601) (lf 828759098526138390) (lf 3211601) (lf 3211601))) (node (node (lf 87046201075363972919820304) (lf 1053947873035026456) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 58829979623499) (lf 12214255668) (lf 58829979623499) (lf 58829979623499)) (node (lf 1941677) (lf 8559955857719852957704) (lf 1941677) (lf 1941677)) (node (lf 3449251) (lf 882806693040783396) (lf 3449251) (lf 3449251)))))) (node (node (node (node (node (lf 90117) (lf 3416479) (lf 7969885242734605287460) (lf 90117)) (node (lf 2886000675) (lf 704536) (lf 2886000675) (lf 2886000675)) (node (lf 129207314768067) (lf 1035927976698888244) (lf 129207314768067) (lf 129207314768067)) (node (lf 69826572574823) (lf 828744803935240200) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 79174032212100) (lf 100059182333963) (lf 999917876880851032) (lf 79174032212100)) (node (lf 26941055131661) (lf 9371765730346996776988) (lf 26941055131661) (lf 26941055131661)) (node (lf 1531272257522401300) (lf 1117024657037197364) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 206716307046488) (lf 6493920523659648335884) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 11879456909) (lf 981884780365135879) (lf 11879456909) (lf 11879456909)) (node (lf 12282388643) (lf 12885426216) (lf 12282388643) (lf 12282388643)) (node (lf 15101305045) (lf 981890277923536960) (lf 15101305045) (lf 15101305045)) (node (lf 3277083) (lf 8559964871516177481748) (lf 3277083) (lf 3277083))) (node (node (lf 85232590831888008332066826) (lf 1053962168632688730) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12953575607) (lf 105564659515436) (lf 12953575607) (lf 12953575607)) (node (lf 129757943185572) (lf 1053962166686400588) (lf 129757943185572) (lf 129757943185572)) (node (lf 3375445) (lf 972878684648833046) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1335429) (lf 100064618266648) (lf 909828290939273254) (lf 1335429)) (node (lf 10773096719422698307588) (lf 126450683002904) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 5436465223) (lf 622644) (lf 5436465223) (lf 5436465223)) (node (lf 62129454063665) (lf 6125057697579801018376) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 42334217805837) (lf 864785690750451723) (lf 8191327255104513048646) (lf 42334217805837)) (node (lf 1062946280693858444) (lf 126454307012636) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 47834326425623) (lf 119858981978166) (lf 47834326425623) (lf 47834326425623)) (node (lf 17114775774) (lf 828747003226963980) (lf 17114775774) (lf 17114775774))) (node (node (lf 12013723795) (lf 105562176667712) (lf 12013723795) (lf 12013723795)) (node (lf 105015777091735) (lf 119852807847976) (lf 105015777091735) (lf 105015777091735)) (node (lf 140202833862875) (lf 14630469708) (lf 140202833862875) (lf 140202833862875)) (node (lf 3424553) (lf 828753600833699860) (lf 3424553) (lf 3424553))) (node (node (lf 1946378261) (lf 1144046255204073483) (lf 1946378261) (lf 1946378261)) (node (lf 35738356162593) (lf 126455380754476) (lf 35738356162593) (lf 35738356162593)) (node (lf 135805324288167) (lf 9150593983432754987092) (lf 135805324288167) (lf 135805324288167)) (node (lf 3473755) (lf 7453250302382673575962) (lf 3473755) (lf 3473755)))) (node (node (node (lf 2483101701) (lf 136348502523928) (lf 8560289140584953397286) (lf 2483101701)) (node (lf 819750800901554310) (lf 10469310492) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1712209) (lf 136347495530548) (lf 1712209) (lf 1712209)) (node (lf 811059) (lf 747672312316477448) (lf 811059) (lf 811059))) (node (node (lf 385035) (lf 1105972) (lf 1044957166723465310) (lf 385035)) (node (lf 12819226795) (lf 8634085118581622439964) (lf 12819226795) (lf 12819226795)) (node (lf 12691792317210438565912) (lf 8634058111277509328950) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 3383707) (lf 7453250294686092181516) (lf 3383707) (lf 3383707))) (node (node (lf 116558702747794) (lf 14630871130) (lf 116558702747794) (lf 116558702747794)) (node (lf 9076653868811560468630) (lf 1035951066443415592) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1585320401457315920) (lf 15033172054) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3473719) (lf 8560181044298291658772) (lf 3473719) (lf 3473719))) (node (node (lf 2214846487) (lf 864785690750451736) (lf 2214846487) (lf 2214846487)) (node (lf 14161584323) (lf 8634031084182186917932) (lf 14161584323) (lf 14161584323)) (node (lf 13282196226605860044840) (lf 8486511200076538052698) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3309929) (lf 122058139484192) (lf 3309929) (lf 3309929)))) (node (node (node (lf 13221798021) (lf 954848892238331932) (lf 1044931877956026416) (lf 13221798021)) (node (lf 1400875) (lf 819740897712701468) (lf 1400875) (lf 1400875)) (node (lf 5704933443) (lf 1008926169741606964) (lf 5704933443) (lf 5704933443)) (node (lf 8523800663) (lf 8191246156226359771144) (lf 8523800663) (lf 8523800663))) (node (node (lf 1433759) (lf 131950724382772) (lf 1433759) (lf 1433759)) (node (lf 106114751783085) (lf 1080958476085461032) (lf 106114751783085) (lf 106114751783085)) (node (lf 122610379350219) (lf 126456722931776) (lf 122610379350219) (lf 122610379350219)) (node (lf 3293455) (lf 8191246158425383026700) (lf 3293455) (lf 3293455))) (node (node (lf 100066162565254) (lf 981901273039798283) (lf 100066162565254) (lf 100066162565254)) (node (lf 104465551409306) (lf 94563771777068) (lf 104465551409306) (lf 104465551409306)) (node (lf 1859747) (lf 139653010145376) (lf 1859747) (lf 1859747)) (node (lf 3342663) (lf 1044917583901622294) (lf 3342663) (lf 3342663))) (node (node (lf 35736342749213) (lf 126450682724376) (lf 35736342749213) (lf 35736342749213)) (node (lf 12027664488512300269574) (lf 9150593961442522431532) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 129207851638955) (lf 6493884492663606050824) (lf 129207851638955) (lf 129207851638955)) (node (lf 3482023) (lf 7969741127546529169444) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 155655) (lf 3441023) (lf 8191327236412815376420) (lf 155655)) (node (lf 11476967587) (lf 15704342552) (lf 11476967587) (lf 11476967587)) (node (lf 1053962173196812426) (lf 1144014369366392884) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 61030076833839) (lf 8191029983444245594120) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 9664798854) (lf 9060401192) (lf 122058139615326) (lf 9664798854)) (node (lf 97318390292645) (lf 864776896133988380) (lf 97318390292645) (lf 97318390292645)) (node (lf 117112149942421) (lf 864791189114060854) (lf 117112149942421) (lf 117112149942421)) (node (lf 136905708339416) (lf 7305577262904345001996) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 14027202705) (lf 1053942375476805639) (lf 14027202705) (lf 14027202705)) (node (lf 3557187605) (lf 1116998268757737512) (lf 3557187605) (lf 3557187605)) (node (lf 1826911) (lf 8486484164185122619456) (lf 1826911) (lf 1826911)) (node (lf 3211553) (lf 693635713857699860) (lf 3211553) (lf 3211553))) (node (node (lf 10537361555) (lf 1117012562409111563) (lf 10537361555) (lf 10537361555)) (node (lf 106115691372719) (lf 8043645201829859950636) (lf 106115691372719) (lf 106115691372719)) (node (lf 1892455) (lf 1144050653250650188) (lf 1892455) (lf 1892455)) (node (lf 3490133) (lf 8560199059796312801302) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1335431) (lf 196619) (lf 1044936279760633894) (lf 1335431)) (node (lf 1368103) (lf 1035947767908483096) (lf 1368103) (lf 1368103)) (node (lf 6375989323) (lf 15033172020) (lf 6375989323) (lf 6375989323)) (node (lf 132507057856721) (lf 7453223270889304653832) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 81000834017453136398098442) (lf 954857684640038923) (lf 7969930299621600002122) (lf 81000834017453136398098442)) (node (lf 4228259887) (lf 139648446742556) (lf 4228259887) (lf 4228259887)) (node (lf 103367511405016791359471638) (lf 131953610063926) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 140204243140798) (lf 693631315811188748) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 7748434236364146507923) (lf 1053947873035026443) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 135802102669463) (lf 136347495530536) (lf 135802102669463) (lf 135802102669463)) (node (lf 140202699612319) (lf 16107044940) (lf 140202699612319) (lf 140202699612319)) (node (lf 3309867) (lf 8560036929110215540756) (lf 3309867) (lf 3309867))) (node (node (lf 1946329101) (lf 85765396856856) (lf 1946329101) (lf 1946329101)) (node (lf 106115624272048) (lf 139649520484396) (lf 106115624272048) (lf 106115624272048)) (node (lf 1108013067185963206) (lf 9371981933915436531796) (lf 1108013067185963206) (lf 1108013067185963206)) (node (lf 3277151) (lf 101166210138144) (lf 3277151) (lf 3277151)))) (node (node (node (lf 4630618117) (lf 85771235426332) (lf 972878685991010346) (lf 4630618117)) (node (lf 8486322024707295297670) (lf 1116978477548240924) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 101553901350691461298487312) (lf 1035944469373550644) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 2023635) (lf 7453277314084833198088) (lf 2023635) (lf 2023635))) (node (node (lf 81605370723245044590002182) (lf 116553870114827) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 35737416622121) (lf 8855473069064303984668) (lf 35737416622121) (lf 35737416622121)) (node (lf 15034163412) (lf 8634085132875273601078) (lf 15034163412) (lf 15034163412)) (node (lf 3260681) (lf 765688909849247756) (lf 3260681) (lf 3260681))) (node (node (lf 1237015) (lf 15704612970) (lf 1237015) (lf 1237015)) (node (lf 136352328261814) (lf 1080990361923141672) (lf 136352328261814) (lf 136352328261814)) (node (lf 123710025212113) (lf 16643981398) (lf 123710025212113) (lf 123710025212113)) (node (lf 3277119) (lf 8560199058696801173524) (lf 3277119) (lf 3277119))) (node (node (lf 4228112411) (lf 981879282806915096) (lf 4228112411) (lf 4228112411)) (node (lf 15235342531) (lf 981879282807259180) (lf 15235342531) (lf 15235342531)) (node (lf 136905372803303) (lf 9371981937213971415130) (lf 136905372803303) (lf 136905372803303)) (node (lf 3441003) (lf 972886377069330464) (lf 3441003) (lf 3441003)))) (node (node (node (lf 581639) (lf 981870486713761803) (lf 936856486981271620) (lf 581639)) (node (lf 10994736874783047434250) (lf 954848888547082268) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 14698586323) (lf 1117012562409111604) (lf 14698586323) (lf 14698586323)) (node (lf 7986667575) (lf 8191291192222633558024) (lf 7986667575) (lf 7986667575))) (node (node (lf 1187857) (lf 139647037456436) (lf 1187857) (lf 1187857)) (node (lf 132504104607917) (lf 426024) (lf 132504104607917) (lf 132504104607917)) (node (lf 121510733373595) (lf 139650862661696) (lf 121510733373595) (lf 121510733373595)) (node (lf 3227925) (lf 909804097925365772) (lf 3227925) (lf 3227925))) (node (node (lf 48929945346069) (lf 119855827861590) (lf 48929945346069) (lf 48929945346069)) (node (lf 434221) (lf 1053936877918650412) (lf 434221) (lf 434221)) (node (lf 15772442819) (lf 139653412798566) (lf 15772442819) (lf 15772442819)) (node (lf 3293515) (lf 8560027923010472411158) (lf 3293515) (lf 3293515))) (node (node (lf 53328528777241) (lf 864791188308672536) (lf 53328528777241) (lf 53328528777241)) (node (lf 127007486173379) (lf 8855491092258906521644) (lf 127007486173379) (lf 127007486173379)) (node (lf 1062978719843958954) (lf 666607513789169672) (lf 1062978719843958954) (lf 1062978719843958954)) (node (lf 3424627) (lf 828759099465662500) (lf 3424627) (lf 3424627))))) (node (node (node (node (lf 548875) (lf 85771235328007) (lf 828755801064947750) (lf 548875)) (node (lf 12013854883) (lf 5771984920) (lf 12013854883) (lf 12013854883)) (node (lf 42336231399437) (lf 105558888153140) (lf 42336231399437) (lf 42336231399437)) (node (lf 110620845065368920025317422) (lf 747672307484590088) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 221195) (lf 131948911853575) (lf 8560262132181328658494) (lf 221195)) (node (lf 130303739125901) (lf 8633941003393546321948) (lf 130303739125901) (lf 130303739125901)) (node (lf 990910679573217476) (lf 8265006136212335362102) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 1941725) (lf 8191020978444014092300) (lf 1941725) (lf 1941725))) (node (node (lf 3422724115) (lf 1116992772206690358) (lf 3422724115) (lf 3422724115)) (node (lf 34638307581975) (lf 14630469672) (lf 34638307581975) (lf 34638307581975)) (node (lf 53332690001951) (lf 8634085138372831739968) (lf 53332690001951) (lf 53332690001951)) (node (lf 3195173) (lf 909808493555613716) (lf 3195173) (lf 3195173))) (node (node (lf 14698143899) (lf 1080987063388209163) (lf 14698143899) (lf 14698143899)) (node (lf 17114325175) (lf 8855301941074556616748) (lf 17114325175) (lf 17114325175)) (node (lf 61029808365639) (lf 1080980466318360660) (lf 61029808365639) (lf 61029808365639)) (node (lf 3424599) (lf 999881588031078422) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1597579) (lf 9060401176) (lf 7969885243834116915238) (lf 1597579)) (node (lf 56628540203047) (lf 1117015860944044056) (lf 56628540203047) (lf 56628540203047)) (node (lf 7449862223) (lf 16643981364) (lf 7449862223) (lf 7449862223)) (node (lf 132506990739664) (lf 6272640657369000624136) (lf 132506990739664) (lf 132506990739664))) (node (node (lf 702640716170477700) (lf 1080958476085461003) (lf 8560289160376162697290) (lf 702640716170477700)) (node (lf 7449468971) (lf 8486457122796149047324) (lf 7449468971) (lf 7449468971)) (node (lf 48934106603545) (lf 1080963973643862070) (lf 48934106603545) (lf 48934106603545)) (node (lf 3227907) (lf 891789696731185164) (lf 3227907) (lf 3227907))) (node (node (lf 46732801155093) (lf 1116998270033264704) (lf 46732801155093) (lf 46732801155093)) (node (lf 105015642742935) (lf 1053958868151468072) (lf 105015642742935) (lf 105015642742935)) (node (lf 9371954918371161129118) (lf 119860995244116) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3211569) (lf 972878684514615316) (lf 3211569) (lf 3211569))) (node (node (lf 121506572181645) (lf 1053928081825431576) (lf 121506572181645) (lf 121506572181645)) (node (lf 1597507) (lf 1035922479140929580) (lf 1597507) (lf 1597507)) (node (lf 1108013067185733798) (lf 1035947767908483158) (lf 1108013067185733798) (lf 1108013067185733798)) (node (lf 3408225) (lf 1044926379994693664) (lf 3408225) (lf 3408225)))) (node (node (node (lf 10000343173) (lf 819740897712504843) (lf 909828291610361904) (lf 10000343173)) (node (lf 26940786663433) (lf 94568469331996) (lf 26940786663433) (lf 26940786663433)) (node (lf 123159329751184) (lf 1144030862041055284) (lf 123159329751184) (lf 123159329751184)) (node (lf 1728691) (lf 855785093397463048) (lf 1728691) (lf 1728691))) (node (node (lf 1433745) (lf 119855827861556) (lf 1433745) (lf 1433745)) (node (lf 62126769446957) (lf 9372062967922403770396) (lf 62126769446957) (lf 62126769446957)) (node (lf 136354476007636) (lf 8855491097756464660534) (lf 136354476007636) (lf 136354476007636)) (node (lf 3195149) (lf 909828289194442764) (lf 3195149) (lf 3195149))) (node (node (lf 84022336846697872777953286) (lf 17046757502) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12819259563) (lf 1144042956669141032) (lf 12819259563) (lf 12819259563)) (node (lf 123709958095056) (lf 128657491050586) (lf 123709958095056) (lf 123709958095056)) (node (lf 3178821) (lf 8560262109091584475156) (lf 3178821) (lf 3178821))) (node (node (lf 6375858207) (lf 1116987273641295896) (lf 6375858207) (lf 6375858207)) (node (lf 1613893) (lf 1144008871808516140) (lf 1613893) (lf 1613893)) (node (lf 61030076801099) (lf 9372063002007264231514) (lf 61030076801099) (lf 61030076801099)) (node (lf 3244399) (lf 999917870841004064) (lf 3244399) (lf 3244399)))) (node (node (node (lf 1630343) (lf 1116978478823964700) (lf 999907981276201030) (lf 1630343)) (node (lf 129204227498147) (lf 1035913683047710748) (lf 129204227498147) (lf 129204227498147)) (node (lf 14698569875) (lf 1080987063388209204) (lf 14698569875) (lf 14698569875)) (node (lf 17114783975) (lf 8560289124092278980616) (lf 17114783975) (lf 17114783975))) (node (node (lf 5435957261) (lf 864791188308672523) (lf 5435957261) (lf 5435957261)) (node (lf 1080969475564880044) (lf 119852807651368) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 999920078253867210) (lf 1008911876090331200) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3277079) (lf 8560289126291302236172) (lf 3277079) (lf 3277079))) (node (node (lf 18143619751945) (lf 128649974693899) (lf 18143619751945) (lf 18143619751945)) (node (lf 69823350956087) (lf 7084369473998944649260) (lf 69823350956087) (lf 69823350956087)) (node (lf 15638225061) (lf 136355548954736) (lf 15638225061) (lf 15638225061)) (node (lf 3457357) (lf 7969741119849947774998) (lf 3457357) (lf 3457357))) (node (node (lf 53330676293657) (lf 105558888153112) (lf 53330676293657) (lf 53330676293657)) (node (lf 126457663250566) (lf 9372026947921477763116) (lf 126457663250566) (lf 126457663250566)) (node (lf 15906726061) (lf 7453151213295266594824) (lf 15906726061) (lf 15906726061)) (node (lf 3375481) (lf 8560081973902582349860) (lf 3375481) (lf 3375481))))) (node (node (node (node (lf 77978150488493595035746308) (lf 9060024344) (lf 8560081975002093977638) (lf 77978150488493595035746308)) (node (lf 8338730055520019054755) (lf 1117009263874179096) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1495237412451287052) (lf 1053947873035026484) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 1974385) (lf 909801896485847048) (lf 1974385) (lf 1974385))) (node (node (lf 1269899) (lf 139647305891880) (lf 7969903275824812474438) (lf 1269899)) (node (lf 792728653582860428) (lf 116558702215196) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 990910679573102740) (lf 9150449851752004452406) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 1720444884563640414) (lf 6493929530858903093260) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 10403094675) (lf 12886007872) (lf 10403094675) (lf 10403094675)) (node (lf 105015777091763) (lf 16107044904) (lf 105015777091763) (lf 105015777091763)) (node (lf 105785658228184424664186958) (lf 9150639008433912496192) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 3227943) (lf 81371242692628) (lf 3227943) (lf 3227943))) (node (node (lf 18143888236565) (lf 1053968765970890854) (lf 18143888236565) (lf 18143888236565)) (node (lf 140200551833759) (lf 116559775957036) (lf 140200551833759) (lf 140200551833759)) (node (lf 108203214782563847118798886) (lf 8855419056655101018196) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3277145) (lf 972862187813208090) (lf 3277145) (lf 3277145)))) (node (node (node (lf 7158066364012550996100) (lf 126452897726488) (lf 7969930279830390702118) (lf 7158066364012550996100)) (node (lf 88859811120685952352403462) (lf 1144040757645852696) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 13893198023) (lf 119852807847988) (lf 13893198023) (lf 13893198023)) (node (lf 1085497268139327664) (lf 7453232278088559411208) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 139275) (lf 105557411659783) (lf 972891876104011856) (lf 139275)) (node (lf 11879702699) (lf 1035913683047989276) (lf 11879702699) (lf 11879702699)) (node (lf 66526963769429) (lf 8855392018564662329398) (lf 66526963769429) (lf 66526963769429)) (node (lf 3449251) (lf 7969732107153134878732) (lf 3449251) (lf 3449251))) (node (node (lf 117108525670547) (lf 704519) (lf 117108525670547) (lf 117108525670547)) (node (lf 9076653869361651925158) (lf 1035947767908483112) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 53332690018385) (lf 131955623329876) (lf 53332690018385) (lf 53332690018385)) (node (lf 3391797) (lf 7453367392674450538516) (lf 3391797) (lf 3391797))) (node (node (lf 990878240020267148) (lf 327704) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 5570617411) (lf 1144008871808434220) (lf 5570617411) (lf 5570617411)) (node (lf 62129454243881) (lf 1053968763756265558) (lf 62129454243881) (lf 62129454243881)) (node (lf 3359079) (lf 936845484885409824) (lf 3359079) (lf 3359079)))) (node (node (node (lf 11074117765) (lf 10469212171) (lf 7453376415266868084784) (lf 11074117765)) (node (lf 57727649128485) (lf 8486276978811053899804) (lf 57727649128485) (lf 57727649128485)) (node (lf 131956429430928) (lf 128649974693940) (lf 131956429430928) (lf 131956429430928)) (node (lf 8121147495) (lf 7969849198544423469064) (lf 8121147495) (lf 8121147495))) (node (node (lf 1695883) (lf 123154631229492) (lf 1695883) (lf 1695883)) (node (lf 91880723694654925561987088) (lf 94563100622888) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 1558297154224275530) (lf 116561118134336) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3162383) (lf 7453340366678639755276) (lf 3162383) (lf 3162383))) (node (node (lf 100615985488019) (lf 131948912148491) (lf 100615985488019) (lf 100615985488019)) (node (lf 12752142506) (lf 864785690750517292) (lf 12752142506) (lf 12752142506)) (node (lf 7181492323) (lf 126458870415456) (lf 7181492323) (lf 7181492323)) (node (lf 3211591) (lf 101165136347158) (lf 3211591) (lf 3211591))) (node (node (lf 12819095703) (lf 426008) (lf 12819095703) (lf 12819095703)) (node (lf 14295802051) (lf 9150566939844758159404) (lf 14295802051) (lf 14295802051)) (node (lf 1630363545429098538) (lf 9372063005305799114848) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3375473) (lf 6494001601647080685604) (lf 3375473) (lf 3375473)))) (node (node (node (lf 9739988966106397196292) (lf 9060122664) (lf 972888582535184458) (lf 9739988966106397196292)) (node (lf 8633859947400709554314) (lf 7084369465202851627036) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 48933972254741) (lf 1117019159478976564) (lf 48933972254741) (lf 48933972254741)) (node (lf 2039929) (lf 666609712812425228) (lf 2039929) (lf 2039929))) (node (node (lf 3288604689) (lf 100060658843659) (lf 3288604689) (lf 3288604689)) (node (lf 1080969475564863632) (lf 131948911951912) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 999919527894007962) (lf 8486457142587358347328) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3522841) (lf 828744804740546580) (lf 3522841) (lf 3522841))) (node (node (lf 10330573015638421454868) (lf 139647037456470) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 11732417495893667069982) (lf 8633895976193365557292) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 15906709669) (lf 1080980466318344268) (lf 15906709669) (lf 15906709669)) (node (lf 3244369) (lf 7231916392896497319958) (lf 3244369) (lf 3244369))) (node (node (lf 87046201075363972919787536) (lf 1116998268757737496) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 99739700883462732043010058) (lf 100060658843700) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 62129856929895) (lf 675614713043927048) (lf 62129856929895) (lf 62129856929895)) (node (lf 3473785) (lf 972878685588357156) (lf 3473785) (lf 3473785)))))) (node (node (node (node (node (lf 155653) (lf 3359103) (lf 8560181053094384680996) (lf 155653)) (node (lf 3422871587) (lf 14630469656) (lf 3422871587) (lf 3422871587)) (node (lf 981897982089117834) (lf 1053942375476805684) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 62129856897071) (lf 7305586267904576503816) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 79174032212100) (lf 1105960) (lf 1044953873154637912) (lf 79174032212100)) (node (lf 24741897609229) (lf 105563585773596) (lf 24741897609229) (lf 24741897609229)) (node (lf 119311307530437) (lf 1144046255204073524) (lf 119311307530437) (lf 119311307530437)) (node (lf 136905775456473) (lf 828743704692031500) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 14026940557) (lf 981884783385329718) (lf 14026940557) (lf 14026940557)) (node (lf 12282388627) (lf 954868679756480552) (lf 12282388627) (lf 12282388627)) (node (lf 15101304989) (lf 1008911876090413120) (lf 15101304989) (lf 15101304989)) (node (lf 3293467) (lf 828747003763834900) (lf 3293467) (lf 3293467))) (node (node (lf 10404368998033204142090) (lf 1053962166686400523) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 12953575599) (lf 864785691555921964) (lf 12953575599) (lf 12953575599)) (node (lf 127558517031076) (lf 1080983764853276748) (lf 127558517031076) (lf 127558517031076)) (node (lf 3391829) (lf 999900282413105174) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1597573) (lf 105562176487448) (lf 936849888703545382) (lf 1597573)) (node (lf 11611185315) (lf 128649974693912) (lf 11611185315) (lf 11611185315)) (node (lf 6376005711) (lf 14227767348) (lf 6376005711) (lf 6376005711)) (node (lf 1657386792662138960) (lf 6493992579054663139336) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 80999653353768227677749252) (lf 11543830572) (lf 972886378545872966) (lf 80999653353768227677749252)) (node (lf 1433647) (lf 128653330300956) (lf 1433647) (lf 1433647)) (node (lf 52232641372183) (lf 123157516910646) (lf 52232641372183) (lf 52232641372183)) (node (lf 17114775742) (lf 7305604284502109274124) (lf 17114775742) (lf 17114775742))) (node (node (lf 14161207443) (lf 105558888153099) (lf 14161207443) (lf 14161207443)) (node (lf 135802505339063) (lf 123151745384488) (lf 135802505339063) (lf 135802505339063)) (node (lf 140202833862863) (lf 15033172044) (lf 140202833862863) (lf 140202833862863)) (node (lf 3162411) (lf 7305658332095684329492) (lf 3162411) (lf 3162411))) (node (node (lf 18143888187405) (lf 1144050653854679160) (lf 18143888187405) (lf 18143888187405)) (node (lf 4362477601) (lf 128654404042796) (lf 4362477601) (lf 4362477601)) (node (lf 128108608413863) (lf 9371954912317672259668) (lf 128108608413863) (lf 128108608413863)) (node (lf 3490139) (lf 7453277323980437848090) (lf 3490139) (lf 3490139)))) (node (node (node (lf 4630585349) (lf 136347495104523) (lf 999890384124100646) (lf 4630585349)) (node (lf 1035923583015338118) (lf 954848888546983964) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 62128917192781) (lf 139646433067060) (lf 62128917192781) (lf 62128917192781)) (node (lf 679987) (lf 7305676339897124077576) (lf 679987) (lf 679987))) (node (node (lf 385055) (lf 425995) (lf 385055) (lf 385055)) (node (lf 12819226791) (lf 9150593952646429409308) (lf 12819226791) (lf 12819226791)) (node (lf 12691900407449987498008) (lf 8855419040162426601526) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 3178761) (lf 7674611223571009454092) (lf 3178761) (lf 3178761))) (node (node (lf 116558232961156) (lf 15033491552) (lf 116558232961156) (lf 116558232961156)) (node (lf 136902151184567) (lf 1053965465221333032) (lf 136902151184567) (lf 136902151184567)) (node (lf 1585320401457315872) (lf 15435874390) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3522871) (lf 7674755343157132083220) (lf 3522871) (lf 3522871))) (node (node (lf 4228128799) (lf 11543085080) (lf 4228128799) (lf 4228128799)) (node (lf 15235326147) (lf 8855392013067104190508) (lf 15235326147) (lf 15235326147)) (node (lf 1621361844068098088) (lf 8634085152666482901082) (lf 1621361844068098088) (lf 1621361844068098088)) (node (lf 3342697) (lf 127555697704992) (lf 3342697) (lf 3342697)))) (node (node (node (lf 73735) (lf 85770967367708) (lf 909831590682116158) (lf 73735)) (node (lf 10994466657705893576714) (lf 864776894657495068) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 5704933395) (lf 1035947767908483124) (lf 5704933395) (lf 5704933395)) (node (lf 8523800631) (lf 8560181037701221892104) (lf 8523800631) (lf 8523800631))) (node (node (lf 1695903) (lf 136348502523956) (lf 1695903) (lf 1695903)) (node (lf 132503030849709) (lf 1144008871808172072) (lf 132503030849709) (lf 132503030849709)) (node (lf 122610379350171) (lf 128655746220096) (lf 122610379350171) (lf 122610379350171)) (node (lf 3326223) (lf 8560181039900245147660) (lf 3326223) (lf 3326223))) (node (node (lf 819742003734659206) (lf 1035944471588290644) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 532533) (lf 981879282806980652) (lf 532533) (lf 532533)) (node (lf 15772475619) (lf 128658296356966) (lf 15772475619) (lf 15772475619)) (node (lf 3162443) (lf 6125057705276382412822) (lf 3162443) (lf 3162443))) (node (node (lf 53328528793629) (lf 128649974415384) (lf 53328528793629) (lf 53328528793629)) (node (lf 12027736546106338197510) (lf 9371954890327439704108) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 129758144512202) (lf 7305541231908302716936) (lf 129758144512202) (lf 129758144512202)) (node (lf 3506545) (lf 8560036937906308562980) (lf 3506545) (lf 3506545))))) (node (node (node (node (lf 548871) (lf 3473791) (lf 972867686848200740) (lf 548871)) (node (lf 12013838499) (lf 16107044888) (lf 12013838499) (lf 12013838499)) (node (lf 8634058124478159274122) (lf 12885426228) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 69826438324303) (lf 8559964864919107715080) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 9664798852) (lf 126452897726504) (lf 127555697754216) (lf 9664798852)) (node (lf 97318390292621) (lf 8043645193033766928412) (lf 97318390292621) (lf 97318390292621)) (node (lf 121510599237829) (lf 7822284278442500816950) (lf 121510599237829) (lf 121510599237829)) (node (lf 136905708339384) (lf 7453151215494289850380) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 1204243) (lf 1053942375476805643) (lf 1204243) (lf 1204243)) (node (lf 3557072917) (lf 622632) (lf 3557072917) (lf 3557072917)) (node (lf 53332690034775) (lf 8634058116775067467840) (lf 53332690034775) (lf 53332690034775)) (node (lf 3244321) (lf 747678904554356756) (lf 3244321) (lf 3244321))) (node (node (lf 120407060603027) (lf 1144034161180262490) (lf 120407060603027) (lf 120407060603027)) (node (lf 140200686117047) (lf 8265006130714777223212) (lf 140200686117047) (lf 140200686117047)) (node (lf 61029942616135) (lf 981901273039814740) (lf 61029942616135) (lf 61029942616135)) (node (lf 3539285) (lf 7969930271034297679894) (lf 3539285) (lf 3539285)))) (node (node (node (lf 1597575) (lf 116557292929048) (lf 101166210727974) (lf 1597575)) (node (lf 30239321546787) (lf 1080983764853276696) (lf 30239321546787) (lf 30239321546787)) (node (lf 7449731147) (lf 15435874356) (lf 7449731147) (lf 7449731147)) (node (lf 132507057856689) (lf 7969732104954111623176) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 95118293082253) (lf 981879282806915083) (lf 8191327257303536304202) (lf 95118293082253)) (node (lf 7449485359) (lf 954848888547278876) (lf 7449485359) (lf 7449485359)) (node (lf 1777753) (lf 136351656640566) (lf 1777753) (lf 1777753)) (node (lf 3162371) (lf 765688905285763084) (lf 3162371) (lf 3162371))) (node (node (lf 1220629) (lf 1080969471201902603) (lf 1220629) (lf 1220629)) (node (lf 105015642841255) (lf 116554004594728) (lf 105015642841255) (lf 105015642841255)) (node (lf 1144037465621479630) (lf 16643981388) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3326251) (lf 6494019607249497178132) (lf 3326251) (lf 3326251))) (node (node (lf 86322065875085) (lf 819740897712504856) (lf 86322065875085) (lf 86322065875085)) (node (lf 12953567416) (lf 954857684640301100) (lf 12953567416) (lf 12953567416)) (node (lf 1108013067185963174) (lf 8855491114249139077204) (lf 1108013067185963174) (lf 1108013067185963174)) (node (lf 3318163) (lf 936839987327189024) (lf 3318163) (lf 3318163)))) (node (node (node (lf 2483200005) (lf 85770967089180) (lf 999900283755282474) (lf 2483200005)) (node (lf 26940786663461) (lf 774704901304713244) (lf 26940786663461) (lf 26940786663461)) (node (lf 12396716473473078771728) (lf 1053958868151468084) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 2023603) (lf 7969786148149640167432) (lf 2023603) (lf 2023603))) (node (node (lf 1187979) (lf 116557561364532) (lf 1187979) (lf 1187979)) (node (lf 62125695688745) (lf 9150620974244193681436) (lf 62125695688745) (lf 62125695688745)) (node (lf 136354476007636) (lf 8855446061760190873654) (lf 136354476007636) (lf 136354476007636)) (node (lf 3293449) (lf 7969786150348663422988) (lf 3293449) (lf 3293449))) (node (node (lf 47830433718291) (lf 16107266160) (lf 47830433718291) (lf 47830433718291)) (node (lf 16644513974) (lf 1144040757645852712) (lf 16644513974) (lf 16644513974)) (node (lf 123710025179345) (lf 17046683734) (lf 123710025179345) (lf 123710025179345)) (node (lf 3309887) (lf 909808495971876884) (lf 3309887) (lf 3309887))) (node (node (lf 6375596059) (lf 1008900880973791256) (lf 6375596059) (lf 6375596059)) (node (lf 14161633475) (lf 1008900880974135340) (lf 14161633475) (lf 14161633475)) (node (lf 16712081641) (lf 8855491117547673960538) (lf 16712081641) (lf 16712081641)) (node (lf 3457387) (lf 999907975236206624) (lf 3457387) (lf 3457387)))) (node (node (node (lf 1122439) (lf 1035913685531148316) (lf 972885284000301124) (lf 1122439)) (node (lf 11745468587) (lf 85767678754844) (lf 11745468587) (lf 11745468587)) (node (lf 14295916739) (lf 1144034160575987764) (lf 14295916739) (lf 14295916739)) (node (lf 17114800375) (lf 8191327221019652587528) (lf 17114800375) (lf 17114800375))) (node (node (lf 1140957193) (lf 139646432870411) (lf 1140957193) (lf 1140957193)) (node (lf 132503030833297) (lf 5100699688) (lf 132503030833297) (lf 132503030833297)) (node (lf 122610245066955) (lf 954868679756578880) (lf 122610245066955) (lf 122610245066955)) (node (lf 3162391) (lf 8191327223218675843084) (lf 3162391) (lf 3162391))) (node (node (lf 18143619768329) (lf 119852807929867) (lf 18143619768329) (lf 18143619768329)) (node (lf 434205) (lf 1080958476085526572) (lf 434205) (lf 434205)) (node (lf 15772442787) (lf 131957099724906) (lf 15772442787) (lf 15772442787)) (node (lf 3342667) (lf 6494001593950499291158) (lf 3342667) (lf 3342667))) (node (node (lf 53328528777233) (lf 12214255640) (lf 53328528777233) (lf 53328528777233)) (node (lf 113263053914246) (lf 9150638997438796218412) (lf 113263053914246) (lf 113263053914246)) (node (lf 129207784521898) (lf 6124985639985762959368) (lf 129207784521898) (lf 129207784521898)) (node (lf 3506547) (lf 7305703376888051138596) (lf 3506547) (lf 3506547))))) (node (node (node (node (lf 286739) (lf 85770966892568) (lf 828759099599880230) (lf 286739)) (node (lf 15235080355) (lf 126450682920984) (lf 15235080355) (lf 15235080355)) (node (lf 44535388872717) (lf 981890277923356724) (lf 44535388872717) (lf 44535388872717)) (node (lf 110621361578709332567638062) (lf 792708304429383688) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 352267) (lf 131948911853579) (lf 7453376426261984362564) (lf 352267)) (node (lf 97318390243469) (lf 9150449837458353291292) (lf 97318390243469) (lf 97318390243469)) (node (lf 990910679573217428) (lf 8486367065097252634678) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 1933532) (lf 8559955859918876213260) (lf 1933532) (lf 1933532))) (node (node (lf 5570207763) (lf 1144014369366392839) (lf 5570207763) (lf 5570207763)) (node (lf 11437512784544503578662) (lf 15033172008) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 69825498701855) (lf 9150593972437638709312) (lf 69825498701855) (lf 69825498701855)) (node (lf 3227941) (lf 972858889278324756) (lf 3227941) (lf 3227941))) (node (node (lf 14698111123) (lf 1117015860944044043) (lf 14698111123) (lf 14698111123)) (node (lf 17114325167) (lf 9150449846254446313516) (lf 17114325167) (lf 17114325167)) (node (lf 56631493189671) (lf 1117009263874195540) (lf 56631493189671) (lf 56631493189671)) (node (lf 3490135) (lf 1044917584304865302) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1335443) (lf 119855827861528) (lf 8191246172719034187814) (lf 1335443)) (node (lf 88858040197222780681601030) (lf 1144037459110920216) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14027448523) (lf 17046683700) (lf 14027448523) (lf 14027448523)) (node (lf 132506990739632) (lf 6494001586253917896712) (lf 132506990739632) (lf 132506990739632))) (node (node (lf 774698310208405636) (lf 1116987273641295883) (lf 1044946171607187530) (lf 774698310208405636)) (node (lf 4228243495) (lf 8634031075386093895708) (lf 4228243495) (lf 4228243495)) (node (lf 66526963769431) (lf 1116992771199696950) (lf 66526963769431) (lf 66526963769431)) (node (lf 3252619) (lf 909804095509102604) (lf 3252619) (lf 3252619))) (node (node (lf 46732801187861) (lf 1144019867529101376) (lf 46732801187861) (lf 46732801187861)) (node (lf 135802505322647) (lf 1080980466318344232) (lf 135802505322647) (lf 135802505322647)) (node (lf 1144037465621381278) (lf 123159530176596) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3244337) (lf 999900282278887444) (lf 3244337) (lf 3244337))) (node (node (lf 86321998758028) (lf 1116978477548142616) (lf 86321998758028) (lf 86321998758028)) (node (lf 4765294659) (lf 1053936877918847020) (lf 4765294659) (lf 4765294659)) (node (lf 1108012517094375590) (lf 1117012562409111638) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3440993) (lf 101166881308704) (lf 3440993) (lf 3440993)))) (node (node (node (lf 11074084997) (lf 864776899422322716) (lf 972878686393663536) (lf 11074084997)) (node (lf 57727649128487) (lf 7822194192156302082076) (lf 57727649128487) (lf 57727649128487)) (node (lf 131955422773392) (lf 119852807929908) (lf 131955422773392) (lf 131955422773392)) (node (lf 135255098540210) (lf 972878683709308936) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 1695889) (lf 119852807651339) (lf 1695889) (lf 1695889)) (node (lf 62125695672337) (lf 94561490010152) (lf 62125695672337) (lf 62125695672337)) (node (lf 1794139) (lf 9371999931821271629878) (lf 1794139) (lf 1794139)) (node (lf 3244301) (lf 936849886958714892) (lf 3244301) (lf 3244301))) (node (node (lf 84023517438318590189256710) (lf 17046683659) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12819259547) (lf 1144046255204073512) (lf 12819259547) (lf 12819259547)) (node (lf 123709958062288) (lf 131956025983066) (lf 123709958062288) (lf 123709958062288)) (node (lf 3195205) (lf 8560289130689348747284) (lf 3195205) (lf 3195205))) (node (node (lf 10671579287) (lf 1144008871808172056) (lf 10671579287) (lf 10671579287)) (node (lf 46734412128261) (lf 8265123224305089069100) (lf 46734412128261) (lf 46734412128261)) (node (lf 61030076801067) (lf 9150621011627589025888) (lf 61030076801067) (lf 61030076801067)) (node (lf 3285391) (lf 1044953867785797664) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1122313) (lf 1144000076319801372) (lf 1044943977549987910) (lf 1122313)) (node (lf 15772000427) (lf 1053928081825628188) (lf 15772000427) (lf 15772000427)) (node (lf 981901281160872082) (lf 1117015860944044084) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 17114783927) (lf 1044909887723470856) (lf 17114783927) (lf 17114783927))) (node (node (lf 2214731785) (lf 12214919222) (lf 2214731785) (lf 2214731785)) (node (lf 1080961229026328720) (lf 123151745187880) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 999920078253867162) (lf 954868679890862144) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3293463) (lf 999876090472939532) (lf 3293463) (lf 3293463))) (node (node (lf 48930482233365) (lf 131948912230411) (lf 48930482233365) (lf 48930482233365)) (node (lf 69823350956079) (lf 100067101294636) (lf 69823350956079) (lf 69823350956079)) (node (lf 15906660549) (lf 139654083887216) (lf 15906660549) (lf 15906660549)) (node (lf 3490125) (lf 8191102048734865047574) (lf 3490125) (lf 3490125))) (node (node (lf 87045020344130017658339344) (lf 981890277923356696) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 1035941177349128326) (lf 9372062976718496792620) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1974509) (lf 7969660047360073564168) (lf 1974509) (lf 1974509)) (node (lf 3408249) (lf 792723701753053220) (lf 3408249) (lf 3408249))))) (node (node (node (node (lf 1106053) (lf 9328459800) (lf 855785095410728998) (lf 1106053)) (node (lf 1351717) (lf 1144030862041055256) (lf 1351717) (lf 1351717)) (node (lf 1495239061920055308) (lf 1080969471201902644) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 62129856913489) (lf 972852292208558088) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1400971) (lf 94561490010123) (lf 8191264204709729747014) (lf 1400971)) (node (lf 1062946280693907620) (lf 10469687324) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 52232775721031) (lf 12214435894) (lf 52232775721031) (lf 52232775721031)) (node (lf 1720444884563640382) (lf 8559964867118130970636) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 12013707411) (lf 105558217064459) (lf 12013707411) (lf 12013707411)) (node (lf 101717107957927) (lf 16643981352) (lf 101717107957927) (lf 101717107957927)) (node (lf 105784551419033653416149022) (lf 9371999937318829768768) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3260711) (lf 6125057704176870785044) (lf 3260711) (lf 3260711))) (node (node (lf 18143888236557) (lf 1117019160754192486) (lf 18143888236557) (lf 18143888236557)) (node (lf 9371810785588483047582) (lf 11543429164) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 128108608643271) (lf 9150566961834990714964) (lf 128108608643271) (lf 128108608643271)) (node (lf 3359067) (lf 7453223280784909303834) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1089541) (lf 128651921014808) (lf 8191291208715307974694) (lf 1089541)) (node (lf 127005338427555) (lf 85765396955164) (lf 127005338427555) (lf 127005338427555)) (node (lf 14966972619) (lf 123151745384500) (lf 14966972619) (lf 14966972619)) (node (lf 974947) (lf 7969741112153366380552) (lf 974947) (lf 974947))) (node (node (lf 253969) (lf 105562176487476) (lf 8560289168072744091736) (lf 253969)) (node (lf 11879702695) (lf 8486484144393913319452) (lf 11879702695) (lf 11879702695)) (node (lf 53332287332377) (lf 9371900852629469298742) (lf 53332287332377) (lf 53332287332377)) (node (lf 3482023) (lf 828753600296828940) (lf 3482023) (lf 3482023))) (node (node (lf 117108525670533) (lf 1106006) (lf 117108525670533) (lf 117108525670533)) (node (lf 9076653869361651925142) (lf 1080983764853276712) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 53332690018337) (lf 136353669906516) (lf 53332690018337) (lf 53332690018337)) (node (lf 3359031) (lf 7674728321559367811092) (lf 3359031) (lf 3359031))) (node (node (lf 120956816359564) (lf 123151745089560) (lf 120956816359564) (lf 120956816359564)) (node (lf 6644359235) (lf 8043735273822407524396) (lf 6644359235) (lf 6644359235)) (node (lf 66527500754985) (lf 1144040757645852758) (lf 66527500754985) (lf 66527500754985)) (node (lf 3408231) (lf 972874282441244704) (lf 3408231) (lf 3408231)))) (node (node (node (lf 13221601413) (lf 10470121500) (lf 7969885249331675054128) (lf 13221601413)) (node (lf 57727112224777) (lf 8633850931400998748188) (lf 57727112224777) (lf 57727112224777)) (node (lf 1728595) (lf 131948912230452) (lf 1728595) (lf 1728595)) (node (lf 8121147479) (lf 7305793433487435923464) (lf 8121147479) (lf 8121147479))) (node (node (lf 1302663) (lf 126452897726516) (lf 1302663) (lf 1302663)) (node (lf 91882494582086001678942224) (lf 954857684640038952) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 1558297154224275482) (lf 12885606464) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3211535) (lf 7969849200743446724620) (lf 3211535) (lf 3211535))) (node (node (lf 819742003734659206) (lf 139646433067019) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12752142490) (lf 11543150636) (lf 12752142490) (lf 12752142490)) (node (lf 1892579) (lf 128657893703776) (lf 1892579) (lf 1892579)) (node (lf 3227975) (lf 891795194289324054) (lf 3227975) (lf 3227975))) (node (node (lf 14966579351) (lf 5771788312) (lf 14966579351) (lf 14966579351)) (node (lf 14295801989) (lf 9371927868729675431980) (lf 14295801989) (lf 14295801989)) (node (lf 1630363545428901930) (lf 9372063008604333998182) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 3408241) (lf 828753601907441700) (lf 3408241) (lf 3408241)))) (node (node (node (lf 9740061023700435124228) (lf 3489988619) (lf 1044946176573243466) (lf 9740061023700435124228)) (node (lf 1417261) (lf 100066027552796) (lf 1417261) (lf 1417261)) (node (lf 1531272257522516036) (lf 1144040757645852724) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 1693419988264484952) (lf 6051198665889813790732) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 5436088337) (lf 954863185621057590) (lf 5436088337) (lf 5436088337)) (node (lf 1466419) (lf 136347495333928) (lf 1466419) (lf 1466419)) (node (lf 15101305051) (lf 8634031095177303195712) (lf 15101305051) (lf 15101305051)) (node (lf 3162395) (lf 7305586274501646270484) (lf 3162395) (lf 3162395))) (node (node (lf 10330573011789929414664) (lf 139646433148939) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 11732696719620923834398) (lf 8855256905078282829868) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 15637979301) (lf 119852807929932) (lf 15637979301) (lf 15637979301)) (node (lf 3260753) (lf 7305703369191469744150) (lf 3260753) (lf 3260753))) (node (node (lf 1335331) (lf 1144019866924613656) (lf 1335331) (lf 1335331)) (node (lf 99740291179273090748661770) (lf 954863182198259764) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 69826572574827) (lf 6051207670890045292552) (lf 69826572574827) (lf 69826572574827)) (node (lf 3506553) (lf 999900283352629284) (lf 3506553) (lf 3506553)))))) (node (node (node (node (node (lf 286725) (lf 3383707) (lf 8560199067492894195748) (lf 286725)) (node (lf 6644097059) (lf 15033171992) (lf 6644097059) (lf 6644097059)) (node (lf 1053955576127045770) (lf 1080963973643681844) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 69826572574767) (lf 7453160220494521352200) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 79174032212100) (lf 1138728) (lf 118759604731992) (lf 79174032212100)) (node (lf 26941055082509) (lf 864776895462899740) (lf 26941055082509) (lf 26941055082509)) (node (lf 119311307530389) (lf 1144050653250650164) (lf 119311307530389) (lf 119311307530389)) (node (lf 136905775456441) (lf 7010429357724455305228) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 11879456905) (lf 981884780365135883) (lf 11879456905) (lf 11879456905)) (node (lf 1466531) (lf 981890277923356712) (lf 1466531) (lf 1466531)) (node (lf 14832803997) (lf 1116998268757917760) (lf 14832803997) (lf 14832803997)) (node (lf 3326235) (lf 7453178241490100633620) (lf 3326235) (lf 3326235))) (node (node (lf 10404368998033136959498) (lf 1080983766396960858) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 12953575583) (lf 7822284272944942678060) (lf 12953575583) (lf 12953575583)) (node (lf 129757540286628) (lf 1144034160575987788) (lf 129757540286628) (lf 129757540286628)) (node (lf 3424597) (lf 101165136986134) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1138823) (lf 105557411430411) (lf 972878685722574886) (lf 1138823)) (node (lf 11611185285) (lf 139646433148952) (lf 11611185285) (lf 11611185285)) (node (lf 7449747535) (lf 704564) (lf 7449747535) (lf 7449747535)) (node (lf 1657386792662138928) (lf 828752500516749320) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 81000833945388945089052676) (lf 11543085067) (lf 8560289158177139441734) (lf 81000833945388945089052676)) (node (lf 3288719403) (lf 131951865233436) (lf 3288719403) (lf 3288719403)) (node (lf 103367511432038939215151174) (lf 126456051843126) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 140204243140798) (lf 7453178237092054122508) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 12013756563) (lf 981890277923356683) (lf 12013756563) (lf 12013756563)) (node (lf 101717107859607) (lf 128649974612008) (lf 101717107859607) (lf 101717107859607)) (node (lf 140202833862815) (lf 15435874380) (lf 140202833862815) (lf 140202833862815)) (node (lf 3195179) (lf 7453232284685629177876) (lf 3195179) (lf 3195179))) (node (node (lf 2214830101) (lf 85764591550488) (lf 2214830101) (lf 2214830101)) (node (lf 106115691389105) (lf 131952938975276) (lf 106115691389105) (lf 106115691389105)) (node (lf 127008828350631) (lf 8634112170965712289876) (lf 127008828350631) (lf 127008828350631)) (node (lf 3162463) (lf 972878684917268506) (lf 3162463) (lf 3162463)))) (node (node (node (lf 1409392645) (lf 139647037456408) (lf 1044926380397887526) (lf 1409392645)) (node (lf 1035927981061849222) (lf 1008892084880736284) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 12396644407632502292496) (lf 116554004594740) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 1666396739890462770) (lf 828759097586614280) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 647199) (lf 5100699659) (lf 647199) (lf 647199)) (node (lf 1450033) (lf 9371954881531346681884) (lf 1450033) (lf 1450033)) (node (lf 136904298930389) (lf 9150566945342316298294) (lf 136904298930389) (lf 136904298930389)) (node (lf 3211529) (lf 7969759128750899150860) (lf 3211529) (lf 3211529))) (node (node (lf 954848892909928580) (lf 15436144742) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12886417590) (lf 1080987063388209192) (lf 12886417590) (lf 12886417590)) (node (lf 1585320401054597152) (lf 15704342614) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3162431) (lf 7969903248337021779988) (lf 3162431) (lf 3162431))) (node (node (lf 6375612447) (lf 954857684640038936) (lf 6375612447) (lf 6375612447)) (node (lf 13624729795) (lf 9150539918246993887276) (lf 13624729795) (lf 13624729795)) (node (lf 16175145191) (lf 9150593986731289870426) (lf 16175145191) (lf 16175145191)) (node (lf 3359083) (lf 972881979022753824) (lf 3359083) (lf 3359083)))) (node (node (node (lf 188423) (lf 85767678558219) (lf 972881985465417790) (lf 188423)) (node (lf 90068884478223274941366282) (lf 10469408796) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 6107619411) (lf 1053962166686400564) (lf 6107619411) (lf 6107619411)) (node (lf 7986798679) (lf 891787500392595464) (lf 7986798679) (lf 7986798679))) (node (node (lf 1695919) (lf 136347495333899) (lf 1695919) (lf 1695919)) (node (lf 132504104607919) (lf 100059182432296) (lf 132504104607919) (lf 132504104607919)) (node (lf 121510733439179) (lf 131954281152576) (lf 121510733439179) (lf 121510733439179)) (node (lf 3178773) (lf 8191264172823892541452) (lf 3178773) (lf 3178773))) (node (node (lf 18143619768341) (lf 1117009263874179083) (lf 18143619768341) (lf 18143619768341)) (node (lf 532525) (lf 1008900880973856812) (lf 532525) (lf 532525)) (node (lf 15504007363) (lf 131956831289446) (lf 15504007363) (lf 15504007363)) (node (lf 3195211) (lf 6493992586751244533782) (lf 3195211) (lf 3195211))) (node (node (lf 53328528793625) (lf 131948911951896) (lf 53328528793625) (lf 53328528793625)) (node (lf 12027736550504854511622) (lf 8634112148975479734316) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 129758144512170) (lf 7453115184498247565320) (lf 129758144512170) (lf 129758144512170)) (node (lf 3359091) (lf 747687705479266340) (lf 3359091) (lf 3359091))))) (node (node (node (node (lf 155659) (lf 3506559) (lf 8560289139485441769508) (lf 155659)) (node (lf 15235063971) (lf 16643981336) (lf 15235063971) (lf 15235063971)) (node (lf 44535388921925) (lf 105558217064500) (lf 44535388921925) (lf 44535388921925)) (node (lf 69826438291535) (lf 675614718278418440) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 1138699) (lf 126453166161960) (lf 7969930293024530235454) (lf 1138699)) (node (lf 130304007577771) (lf 8265006121918684200988) (lf 130304007577771) (lf 130304007577771)) (node (lf 119311307415701) (lf 864791189785149494) (lf 119311307415701) (lf 119311307415701)) (node (lf 136905708208312) (lf 7674512144379207122956) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 1543675923) (lf 1080963975187660854) (lf 1543675923) (lf 1543675923)) (node (lf 1387137825643986964) (lf 14227767336) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 69825498701915) (lf 9150566950839874437184) (lf 69825498701915) (lf 69825498701915)) (node (lf 3277089) (lf 101165002129428) (lf 3277089) (lf 3277089))) (node (node (lf 14698127515) (lf 1144034160575987723) (lf 14698127515) (lf 14698127515)) (node (lf 12819292335) (lf 8486367059599694495788) (lf 12819292335) (lf 12819292335)) (node (lf 61029942616103) (lf 1008922871206690900) (lf 61029942616103) (lf 61029942616103)) (node (lf 3359063) (lf 8191327228716233981974) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1204363) (lf 116553869885451) (lf 7969849215037097885734) (lf 1204363)) (node (lf 56628003282983) (lf 1144034160575987736) (lf 56628003282983) (lf 56628003282983)) (node (lf 6375989319) (lf 15704342580) (lf 6375989319) (lf 6375989319)) (node (lf 132507057660081) (lf 8560027915313891016712) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 95118293049477) (lf 1008900880973791243) (lf 8560262138778398425162) (lf 95118293049477)) (node (lf 3154468903) (lf 1035913683047907356) (lf 3154468903) (lf 3154468903)) (node (lf 53332287348821) (lf 139650191573046) (lf 53332287348821) (lf 53332287348821)) (node (lf 3187075) (lf 792710503452639244) (lf 3187075) (lf 3187075))) (node (node (lf 29139004497941) (lf 1116998269764829248) (lf 29139004497941) (lf 29139004497941)) (node (lf 105015642841239) (lf 981901273039798312) (lf 105015642841239) (lf 105015642841239)) (node (lf 1008928926708908190) (lf 17046683724) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3391789) (lf 7969786154746709934100) (lf 3391789) (lf 3391789))) (node (node (lf 121506572230805) (lf 10469212184) (lf 121506572230805) (lf 121506572230805)) (node (lf 12953567408) (lf 981879282807177260) (lf 12953567408) (lf 12953567408)) (node (lf 1044962122311188646) (lf 9371999948313946046548) (lf 1044962122311188646) (lf 1044962122311188646)) (node (lf 3342687) (lf 972868784883023904) (lf 3342687) (lf 3342687)))) (node (node (node (lf 4630683653) (lf 85765396856843) (lf 1044936280029069354) (lf 4630683653)) (node (lf 22542605918217) (lf 6715389547731715719196) (lf 22542605918217) (lf 22542605918217)) (node (lf 132506252353681) (lf 1080980466318344244) (lf 132506252353681) (lf 132506252353681)) (node (lf 1859795) (lf 8560081958509419560968) (lf 1859795) (lf 1859795))) (node (node (lf 1187975) (lf 9060401204) (lf 1187975) (lf 1187975)) (node (lf 26941055115281) (lf 9150638988642703196188) (lf 26941055115281) (lf 26941055115281)) (node (lf 16644776148) (lf 9150593966940080570422) (lf 16644776148) (lf 16644776148)) (node (lf 3326217) (lf 855785093665898508) (lf 3326217) (lf 3326217))) (node (node (lf 47832447000599) (lf 16644104312) (lf 47832447000599) (lf 47832447000599)) (node (lf 136352328261814) (lf 1080992560946429992) (lf 136352328261814) (lf 136352328261814)) (node (lf 123709890961617) (lf 123159932829786) (lf 123709890961617) (lf 123709890961617)) (node (lf 3350935) (lf 7969930269934786052116) (lf 3350935) (lf 3350935))) (node (node (lf 4228112407) (lf 1035922479140667416) (lf 4228112407) (lf 4228112407)) (node (lf 15235375299) (lf 1080958476085805100) (lf 15235375299) (lf 15235375299)) (node (lf 136355549880550) (lf 9150639022727563657306) (lf 136355549880550) (lf 136355549880550)) (node (lf 3506539) (lf 1044943972181000224) (lf 3506539) (lf 3506539)))) (node (node (node (lf 1237127) (lf 1080949679992307723) (lf 107764488454212) (lf 1237127)) (node (lf 129204361732267) (lf 981870486713958428) (lf 129204361732267) (lf 129204361732267)) (node (lf 14295916691) (lf 1035951066443415604) (lf 14295916691) (lf 14295916691)) (node (lf 16712130791) (lf 8560262102494514708488) (lf 16712130791) (lf 16712130791))) (node (node (lf 2214731789) (lf 864791188308672519) (lf 2214731789) (lf 2214731789)) (node (lf 132504104607889) (lf 116553870114856) (lf 132504104607889) (lf 132504104607889)) (node (lf 122610245066907) (lf 105558888251456) (lf 122610245066907) (lf 122610245066907)) (node (lf 3211543) (lf 8560262104693537964044) (lf 3211543) (lf 3211543))) (node (node (lf 48930482233367) (lf 123151745466379) (lf 48930482233367) (lf 48930482233367)) (node (lf 368669) (lf 1116987273641361452) (lf 368669) (lf 368669)) (node (lf 15906709731) (lf 136355146301546) (lf 15906709731) (lf 15906709731)) (node (lf 3375437) (lf 828753600967917590) (lf 3375437) (lf 3375437))) (node (node (lf 53330676293661) (lf 1144014369366392856) (lf 53330676293661) (lf 53330676293661)) (node (lf 1035941177349128326) (lf 9371999926323713490988) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16175177963) (lf 828743704423596040) (lf 16175177963) (lf 16175177963)) (node (lf 3539315) (lf 7453277329477995986980) (lf 3539315) (lf 3539315))))) (node (node (node (node (lf 548883) (lf 85763786211339) (lf 7305703377987562766374) (lf 548883)) (node (lf 12013887651) (lf 1035944469373550616) (lf 12013887651) (lf 12013887651)) (node (lf 1495239061920104516) (lf 1008911876090232884) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 110621361578709332299202606) (lf 101164196823048) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 614411) (lf 136348770959400) (lf 7969885260326791331908) (lf 614411)) (node (lf 130304007577765) (lf 9371810766343270563868) (lf 130304007577765) (lf 130304007577765)) (node (lf 972894631594852500) (lf 8633941017687197483062) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 2089087) (lf 666609718046916620) (lf 2089087) (lf 2089087))) (node (node (lf 1812127763) (lf 1144014369970962486) (lf 1812127763) (lf 1812127763)) (node (lf 11437512784544503578646) (lf 15435874344) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 69825364451415) (lf 9371954901322555981888) (lf 69825364451415) (lf 69825364451415)) (node (lf 3162407) (lf 999880487445200916) (lf 3162407) (lf 3162407))) (node (node (lf 8043492070650799079562) (lf 1144037459715145824) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 17114325151) (lf 9371810775139363586092) (lf 17114325151) (lf 17114325151)) (node (lf 65428391780423) (lf 1144030862041071700) (lf 65428391780423) (lf 65428391780423)) (node (lf 3178841) (lf 101165404782618) (lf 3178841) (lf 3178841)))) (node (node (node (lf 1597587) (lf 119852807421963) (lf 8560199068592405823526) (lf 1597587)) (node (lf 88859811084653856798556166) (lf 1053968763756265496) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14027448519) (lf 116553870311476) (lf 14027448519) (lf 14027448519)) (node (lf 132506990543024) (lf 828753600028393480) (lf 132506990543024) (lf 132506990543024))) (node (node (lf 774704907479523466) (lf 1144008871808172043) (lf 8191327260602071187536) (lf 774704907479523466)) (node (lf 7449468967) (lf 9150539909450900865052) (lf 7449468967) (lf 7449468967)) (node (lf 53332287348761) (lf 1144014369366573110) (lf 53332287348761) (lf 53332287348761)) (node (lf 3318163) (lf 972854491231813644) (lf 3318163) (lf 3318163))) (node (node (lf 83417800140907063963435012) (lf 1144019866924613643) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 135801968320663) (lf 1144030862041055272) (lf 135801968320663) (lf 135801968320663)) (node (lf 1144036915530023070) (lf 126458065109076) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3309873) (lf 7305766418486741418004) (lf 3309873) (lf 3309873))) (node (node (lf 120956816408724) (lf 1144000075715018776) (lf 120956816408724) (lf 120956816408724)) (node (lf 5033730115) (lf 1080958476085723180) (lf 5033730115) (lf 5033730115)) (node (lf 1908841) (lf 1035951066443415638) (lf 1908841) (lf 1908841)) (node (lf 3490145) (lf 882802288551657504) (lf 3490145) (lf 3490145)))) (node (node (node (lf 13221568645) (lf 864776894657298443) (lf 999900284157935664) (lf 13221568645)) (node (lf 57727112241161) (lf 774704903586414620) (lf 57727112241161) (lf 57727112241161)) (node (lf 1080987069898670224) (lf 123151745466420) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 2023543) (lf 999900281473581064) (lf 2023543) (lf 2023543))) (node (node (lf 1302667) (lf 119856096297012) (lf 1302667) (lf 1302667)) (node (lf 62126769446953) (lf 864785690750451752) (lf 62126769446953) (lf 62126769446953)) (node (lf 52232909905995) (lf 9372026953419035902006) (lf 52232909905995) (lf 52232909905995)) (node (lf 3293453) (lf 972878683977744396) (lf 3293453) (lf 3293453))) (node (node (lf 84023517546408279848181766) (lf 119852807847947) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 12819194011) (lf 1144050653250650152) (lf 12819194011) (lf 12819194011)) (node (lf 123709823844560) (lf 136354072559706) (lf 123709823844560) (lf 123709823844560)) (node (lf 3227973) (lf 738672804677025814) (lf 3227973) (lf 3227973))) (node (node (lf 12819095707) (lf 100059182432280) (lf 12819095707) (lf 12819095707)) (node (lf 11953868503918561476612) (lf 8634058105779951190060) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 61030076604459) (lf 9371981940512506298464) (lf 61030076604459) (lf 61030076604459)) (node (lf 3309935) (lf 118754638495776) (lf 3309935) (lf 3309935)))) (node (node (node (lf 22541666164741) (lf 1144000075715018763) (lf 108864000081990) (lf 22541666164741)) (node (lf 15772016811) (lf 1116978477548339228) (lf 15772016811) (lf 15772016811)) (node (lf 1744981) (lf 1144037459110920244) (lf 1744981) (lf 1744981)) (node (lf 16577781943) (lf 5534689831825006821388) (lf 16577781943) (lf 16577781943))) (node (node (lf 3288473609) (lf 100060658843655) (lf 3288473609) (lf 3288473609)) (node (lf 8855301943827497320592) (lf 126450682724392) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 999920078253801626) (lf 8043735284817523802176) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3326231) (lf 675621310113693716) (lf 3326231) (lf 3326231))) (node (node (lf 48929945329673) (lf 136348502523990) (lf 48929945329673) (lf 48929945329673)) (node (lf 69823350956063) (lf 819749695282135084) (lf 69823350956063) (lf 69823350956063)) (node (lf 15235326117) (lf 139654620758136) (lf 15235326117) (lf 15235326117)) (node (lf 3178833) (lf 8560036930209727168534) (lf 3178833) (lf 3178833))) (node (node (lf 87046200935750735069642768) (lf 1008911876090232856) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 1663051) (lf 864791188308672564) (lf 1663051) (lf 1663051)) (node (lf 16175177901) (lf 8191020976244990836744) (lf 16175177901) (lf 16175177901)) (node (lf 3424633) (lf 855785095276511268) (lf 3424633) (lf 3424633))))) (node (node (node (node (lf 1138821) (lf 9060122648) (lf 882806693175001126) (lf 1138821)) (node (lf 29139809902627) (lf 119852807929880) (lf 29139809902627) (lf 29139809902627)) (node (lf 1695823) (lf 1116998268757737524) (lf 1695823) (lf 1695823)) (node (lf 62129856913457) (lf 999873890375434248) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1663115) (lf 94567328546860) (lf 8560199086184591867974) (lf 1663115)) (node (lf 1062946280693907596) (lf 119857237147676) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 52232775720983) (lf 116560447045686) (lf 52232775720983) (lf 52232775720983)) (node (lf 1720444884563509310) (lf 6125012663782550487052) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 14161191059) (lf 954868679756480523) (lf 14161191059) (lf 14161191059)) (node (lf 101717107957911) (lf 17046683688) (lf 101717107957911) (lf 101717107957911)) (node (lf 105785658228184424664121374) (lf 14227767372) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3309863) (lf 6272631656766815633428) (lf 3309863) (lf 3309863))) (node (node (lf 2214830107) (lf 1117021359777448042) (lf 2214830107) (lf 2214830107)) (node (lf 1581121) (lf 119858310889516) (lf 1581121) (lf 1581121)) (node (lf 128108608643239) (lf 8486511196778003169364) (lf 128108608643239) (lf 128108608643239)) (node (lf 3391835) (lf 828753601236353050) (lf 3391835) (lf 3391835)))) (node (node (node (lf 872488965) (lf 131950455947288) (lf 8191327237512327004198) (lf 872488965)) (node (lf 127005875298467) (lf 819740897712603164) (lf 127005875298467) (lf 127005875298467)) (node (lf 14966972615) (lf 126450682921012) (lf 14966972615) (lf 14966972615)) (node (lf 974931) (lf 8191102041038283653128) (lf 974931) (lf 974931))) (node (node (lf 385041) (lf 105557411659787) (lf 999917871914795096) (lf 385041)) (node (lf 12819243183) (lf 9150566931048665137180) (lf 12819243183) (lf 12819243183)) (node (lf 66526426865689) (lf 1116992771199778870) (lf 66526426865689) (lf 66526426865689)) (node (lf 3514795) (lf 8191102043237306908684) (lf 3514795) (lf 3514795))) (node (node (lf 85771907383428) (lf 704523) (lf 85771907383428) (lf 85771907383428)) (node (lf 9076626847213796245654) (lf 1117012562409111592) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 53332689952801) (lf 139652204838996) (lf 53332689952801) (lf 53332689952801)) (node (lf 3408183) (lf 7453376399873705295892) (lf 3408183) (lf 3408183))) (node (node (lf 1302559) (lf 139646432772120) (lf 1302559) (lf 1302559)) (node (lf 13356277955) (lf 8265096202707324796972) (lf 13356277955) (lf 13356277955)) (node (lf 66528037642281) (lf 1117021358502264918) (lf 66528037642281) (lf 66528037642281)) (node (lf 3424615) (lf 111063023042592) (lf 3424615) (lf 3424615)))) (node (node (node (lf 11074183301) (lf 954848891969896476) (lf 7969930285327948841008) (lf 11074183301)) (node (lf 57727649128457) (lf 9150359765465805717532) (lf 57727649128457) (lf 57727649128457)) (node (lf 5839167571) (lf 136347495612468) (lf 5839167571) (lf 5839167571)) (node (lf 8121147447) (lf 7453376393276635529224) (lf 8121147447) (lf 8121147447))) (node (node (lf 1433735) (lf 128652189450292) (lf 1433735) (lf 1433735)) (node (lf 91882494649641645491191824) (lf 1008900880973791272) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 1558297154224209946) (lf 119859653066816) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3244303) (lf 7453376395475658784780) (lf 3244303) (lf 3244303))) (node (node (lf 86871553228934) (lf 116557292945492) (lf 86871553228934) (lf 86871553228934)) (node (lf 12752076954) (lf 94563100688428) (lf 12752076954) (lf 12752076954)) (node (lf 1925347) (lf 131956428636256) (lf 1925347) (lf 1925347)) (node (lf 3260743) (lf 972859988789952534) (lf 3260743) (lf 3260743))) (node (node (lf 14966841503) (lf 119852807651352) (lf 14966841503) (lf 14966841503)) (node (lf 116561454579844) (lf 8634085127377715462188) (lf 116561454579844) (lf 116561454579844)) (node (lf 1630361895557480490) (lf 5460866824533992112136) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3441009) (lf 7305658340891777351716) (lf 3441009) (lf 3441009)))) (node (node (node (lf 9740061028098481635332) (lf 9328558120) (lf 972891881070067792) (lf 9740061028098481635332)) (node (lf 26941055131685) (lf 8633895967397272535068) (lf 26941055131685) (lf 26941055131685)) (node (lf 1531272257522515988) (lf 1117021358502264884) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 206716307161192) (lf 6124985642184786214924) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 5436219409) (lf 100064618528822) (lf 5436219409) (lf 5436219409)) (node (lf 3691421747) (lf 139646432870440) (lf 3691421747) (lf 3691421747)) (node (lf 14832853205) (lf 9150539929242110165056) (lf 14832853205) (lf 14832853205)) (node (lf 3195163) (lf 7969669061156398088212) (lf 3195163) (lf 3195163))) (node (node (lf 1269787) (lf 1008926169741606923) (lf 1269787) (lf 1269787)) (node (lf 96114251527134608588390430) (lf 9150404810258172526636) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 15906414757) (lf 126450683002956) (lf 15906414757) (lf 15906414757)) (node (lf 3293521) (lf 7674638250666331865110) (lf 3293521) (lf 3293521))) (node (node (lf 2617548835) (lf 622616) (lf 2617548835) (lf 2617548835)) (node (lf 99740291233317385788735498) (lf 100061329932340) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 62129856929871) (lf 6124994647185017716744) (lf 62129856929871) (lf 62129856929871)) (node (lf 3187075) (lf 1044936279626416164) (lf 3187075) (lf 3187075)))))))
set_option maxRecDepth 524288 in
private def p35075 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x45961579164a4631d6c3b3c8010ecd48be04e82bb01d1102604f84088db7019406586db0ffe1b1403e8007241148b617680e8a337032c8cd81548ebb032c36d86df0ffe1fc4362875d00f600241f1440d813e1032915c071057a03a2914c3a31509489e21c85368e3f0c4c38f522581aa0be290dd21b0819488e3648728a443108403283b907c9487e03283e4a4334864065521d8eee112290dc02d01d1486636f86c900f91b9637280caa42f1a641c0521580ca05b40aa52138bae0ffa908c3110485483e29f90eaa41b1b243bd46b580ca1ad28eec16d23b9482e36d80caa413459c11b52078d120d2a3f4c8030fd2191a902c63105f1480e02f813ea4030194127804300f147fe0b680f504a60aa438f51fd80ca011403d51fb87460b828fcc53f089945de0df80d101c61a6430b837f0c360e7c17c471f80ca469c3d6871f046a00540039176a34f019436686f5234d46668cc8238a3ef1a641bf474b8faa1d2a8fac63105e945ee065917b03f547ce13e82f08e571eb439551f181ce11628f7c06f03ba057a382c1cb01261c123abc7f10ead1d8e3a787628e0b0dec0c0874d0f5a1c128c9d193019547b602d829123d7082c11446dd8dba032a8c1c0cb23060602875c0cb089a43ac36d51e9a38207d28c5c2092315460602f918082bb01bc0ed815ca3cf019407680a500f6479636486d4a3c7045c0a951e188ce143426e515b80e2456a8efc46108f9099604a8264a3bb019407a81c303ea054c8ce870ca3b70bac11451d98d120d4250cc7810e9e1b6236bc72b0f5a1b5a058c09902060a5405846b78d6e1e024d9c9b313ca31340988a74936726cc0978133156926ce50c81351365453e15e82428f17118425f914e8d7f1afc3c5515b857a456a8ebc45b0a89475632c867ea3a717242d651d190121e7e401879ea39f151422d86808fef1fe43fb46e38dc6032a8e6c7950f72203a3c2c8030f09472e33185110d3d2016403880522951ba637488010d8d472600f910ca3030824114516980de076c8b4460f80d21b8438e80cb0c1e08ea393c0cb23021c9a392c7ff0e49471e02a910ca38b01b4084808aa387080c2cc823a8e371fc438d51c18e1a1b263f886c8811301b40298088a37f019c065919b02b11cce393873305b91b4e40086d2a37b458416e40b180b602c28d6c09500d2080c8d682670e3246ee4008726a333466438d51b980d246b28dbc1c1033a032c05391938db61ffc368471781e20a1c16e46b98ec61ade06586b90dc91abe38b871f0d5e1adc3628761232546d636f80ca8d6b032c36d86df0d5e1ad4362875d2327464c03e51b3876a46c606583e50dbe46be3f8875ca35b080c11b51ab877212941f451a9822e465a8d3c079000a054a8d2c05521dd46568ca80ca8e67200439951a380a6020a8d0c09f086a03a28cfd19b0195465e8cb80caa33b1fc4378519b8de246663f886dea32f1b848818152a32b1b8c16f87378d6e1cda8c9c00907c946463048b688ddb1ffc376518f80ce010c07a816d231b01e48afc0cb22be1b128c5c2c500e20c8412147038faa1c0a8c4c7590e1145ce8b98716a30f07240a951858ffe1c5a37fc8010dfd1d663ff8758a3071bfc8c0c8010db945fe38481f6a2fb03ec0fa80cb22f7457c384517982320572379c6f30faa1c728bbc15300f245d637691738ffe1b128b8c70b22df2004374516d8d6e1c7a8b5c8090f93200c3e45169864605728b3c71f01961adc3715165840608d28b1c2db22c3032c398915f8ffe1b6a8aec071058a456e10482428fc3203431386bd8d7a1f828acc6590d3a435e86b867ca2af00948aac0390451454e02b8084a1b3040404347458cb24362360c6c10e89454610982150ca9453e23f878b0d021afe35f87fc8d871b0c402514d83d615128a5c6590d3d1cee401873a8d871b0c3f98680a29319c41a2868ea28f19643405145841e00ea8a1c78708fd4506332869e8e7b201c39e513f88c211fa89ec14f062d1fae3f586468f0f1fe43c3513b8cda1a9289cc7830f3b201c3ce51378f3a201c3f951358b961a2a35dc6bb0e820c5a899c6470f421fe43f551318f061e3e403878ea25f0d741af830704f544b617782e701d144ae33584b72253053c2545127858209ea892c6492247131c34551218d36189440288070fb5447e33e911d8a86116e3fb87f90f69114622880d508b5446e2c091198d26124a88bc45f08f94456010803707bd444e106820b06c144461ae8361013a082c161827aa21f0e241ae510d80da0222885c11d027d43a61e390e8a213027c21d83c70819441e38b87ff0e611d1e3ff874687db01cc1f651058ebe440e3ea86f2a2030fbc2ce85a10ca943fe06d80e10075083e106820f0ca943f6039843b07d943ee336852ca1f3047c23a4f419ea23c042508f40a1ef108422547a78ffe1e9a87ac119028143ce336868ea1e301b40838086a1df01b404350ed888e1d64875c7ff0eed43a604f843b0809439e2a58694a1c7027c1e090e2a1cb10dc298c073077e0fba296c53101ca14b2042c06d02120212871c4350809438621b83eca1bf197c2608680a1bb0fe42ee50db87f2138286cc67f0d3a435e3f990d5900e2012869c65d09721a02868c129032d433e32f8680a19b11b4237803aa1970844160824aa1931434863c46709b5431666e84b519c1) (ReplayFast.packedGroup 6 0x4c8e3b987a2a6430bac31b531f841609ea98ec09701224c6298dc7f70f954c662228418a62f1a841ae5315a3c24c4e3d093118fee1a02987c3890d494c3623084e0a61701a43b091af22da46d40088236a613025c21687b8a60f00841145305877e0fb2919d2330b354c0e02e80b2a6031b4c3ad52ff87724bf61f2923900f94bee03384a50ff244140ac52f9834a029297bc2ab07460dea97ac04501ee097c03e52f38aca1792978c2ab07464bbe371874d06f54bb60788413009602a2975c0f10826012c8c952e98a0a06f2973c04507ca4ad691c807a809b013495a4eb5a5ce386c0768eb4a5cf03d40778de6a5cb0afc1d39204a5c7008405952e180a202ca96fc4ef21a14b7630e858d0c254a1e052928703ed4b6e083808ca5b307148f452d7839e0c4c0a952d5877e42c2969c0f300961054054527f8be249fa399c27f04021cca968c2f501ce1152967c54f0d29495e2b69256a59b1a5c29b52cb80b202ca964c09903754b1e2838694a58b43640da52c387960f2432a5183812a0ac48c14727812a0ac43935173a2e608da960d20907bd4afe21b83f4a57b118426d52bb8a1a07da955c10325554ae60ff920122e608d295bc36b026d4ad61108136a40b042c90252b3884a1ee2958c3bf21c14abe01f8415255b01ec8f280a6a5570a5402d80b4a55307740b252a7804243ba8bfc6ed22fd4a962af8580a54717bc2f452a18c5e1a5294fc2b323694a761ce929b86020d8294cc6ff0e1607d21c3c38701d14a5e15f81df24854a562a08446a5270ed41f152918e9e1c82947c06307bd4a360af928b806e0fb2944c1f7014e4a1e369870aa50b00641f25283866a0cbc32a5281887e0fca93fc55f0bd549f637586d4a4f747040fb50b1887e0fb2856d0b1086642b236bc03f01da1b5a93bc0fb034a011c93b5279882a029a93bc2830dad49d62a081f6a4e71bcc11d5271886e114a937c62b0d2949b62bd8694a4d70efc1ef5269894a0562933c7b922fd48763dc921ca4cb11ec09c5263805608a2930c58b07e9491614c8694a47f1b2403e521f876a0f92399c2a70e66099a90ac777088d484e3ca87e68303045c0e086d10dfa0602905c10501691b5e05286d704cd48261e283c30ca947fe02d8299016947ee0e687b8a30f01e48ba9186a3f3014c87751e78f6e150a8e1c1450a0e06e21a0c16d230d0ce619c864d06811b7e03886dea2ef10cc8bb51938122464a8dbc0692411466603491988c1f0adc30751ad81de46da880c073220146ae07f923e8d7310a435c46af80d61aba8c7c1c3231d468e07c8446900f10948fc4803855647ea400c09724251ffe03591c28ff310ac8d547f18122479a043c073010d1fbe03992448fdb070c90a47eb838647fa3f1c423243d1f6615791ac80fb019403e407980ca01e203fc06500fd01ee032807a8103019404041818126060211ac069046902a604880a884cf025413341838126060a0c3c093030d0f9603583e4814b024405243fd812e0ff21f1c06b07c50fa603583e887cf01ac1f341858126061211dc069047508de0348236847301a411c415980ce05620aac06702a9055e033815682a7019c0a943fb812e0fea053c091014d02ae04880aa8faf111420b426b812a09aa1ffc09707fd09a604a82688fab01bc8d147d18ff21faa3dfc7f90f7d1e4e3fc87928e831fe43a047238ff21c8a3b8c8030ee11cbe401872e80371fc400d47998fe21e6238ac7f10e291bae3f886ea8f731ffc90546ad8ffe1ab23b2c7ff0fa11d463ff87648df71d4437d47b78f721eda3d2c7b90f491e563dc87948eeb1ee43ba47cd8fc61f323e0c7e30f811dce3f187728d67201c35947c7900e1f1a3ddc8070f751d3e3a787d88f8b1d3c3e247af8e9e1eba3c0c74f0f011eb63d687d68f871eb43e147ab8faa1eaa3cdc7d50f351c3e3ea870e8d632004358475590021d52389c8010e25191e3f786468fcf1fb432346b38fce191a00dc6b300351ac6358801a8d5b1ab400d51e981ea01948f4516580d245928c3c11700ce461a92cc1c124b148d621b9234a29f01c48a75127813a449a870c07321c1101604f84048173026405c40b5813202d2121c0710485101e04f84068817027c205424b80e2092a123c071048d09160388244849301c4124427b813a09ea0b1c06f02c505960378164816f026405b416180de05820afc06f02bd434604d90d0832f026c0cb43f180e60fc21f9c07307e544d63379134a4bf0f1c87e50cb80e2432a92ec70d03e9496e2b083d0a3d347a403c517980de45e292cc0930222066c0c052578ad600ea059c09901653c4e789819d03363a32789ceb503423c4a8f1c1cb00d20c4c8f143ef805200dc1f7525580b204fa1fac07307e9494e2f9829ea4a3469c3a6c7ad0e991db63a7876c8dfb1ffc37e524f812203c414380490149493604d81d92485492e0d381f68e4f1c9c1355249887e16d2370c0550109032e37080caa1b3014403690d8a48f0154878408b81a203740455245821610dc07452438216490621c80e8810700ac0118082a327464c0545211820e1bc6036808a811b015c04646df80ca032c03286df0fe21bc49088152a47f1884224523d87f22c4a91dc5fb16a948e63ac86c48d73019404b86b9244148de37f875aa46b01c42d283f2a4671fa43de52138772484a8ccd1990195)) (q (ReplayFast.packedGroup 6 0x51c4038806f105223d4a258f7328b3053c49e4faf8266120a40dc81b28e20d1ca35481b903651c433888850d1620a406780df1f5e094c2e6945905f23ef240dd47100da39b4a34868b1036516470e481b80de01b4704914910364524038806d289638f27acc07100de05c40bc8f58a8eb18b434a52e789423d9280bc3b525cd3f7e7ef8259202d512e2e4944a9c9b09341278e4c9f5f01c4037806d1c7a3dcc0b68faea8e701c4037806d28e637fc0bb8ef8a8e701c4036817102d637b2a38c829127a12dc4a2496592ca08c447e546981c20374a344e0b80e601bc0368e6d1c161284731546f924651b61b288ce911725c447f8231111551ae07080dd21061a3ca34c66d0a69519e72a816f1c05518e77d94631bde01bc036946582ce380aa31c06f1df601b470b4efba8c605b40b98efaa8c73c3c0b48f5aa18708ec3798158a15300a400e8144a14f17c4203504582da3f0a70fc06f00da382c70f81671bed40d68539043206a163482250a7a186429c2c790a8a18716442cc90c2a8c324d41b288eaa8bf19c434651e7a3ce203a727c24d1c9d51761b891daa8b714040c781b68f631ec48955459923620a40f989449f633ec470f82571fb1515e14582f0a8ab0e241d754538a021a52a28c365103d513e038806f0726476e18083429103007401591db068d206e40d888b029e22027f5c253049e3faaa26c885289723d41188946a893246c1b288c2a88f01cc038855d0b611ec63c787b0a263117ca229131225551160999372a8871b2c3af83e3001201ea97bc1c525ed510615491b6a87f1abc11b543d86020d72a1dc1d502bd50e60ff9437856e08da91fd23f0ef550d602b910ca8671d5c3b454318b4a4efaa17c2c104220a3c89385ef05e950b61e08404a85719d43525429855a03c48da542789b2061a90bc1d30572485aa12c1c9022e0562a11c06703a21b8a9f5c3cf0ca91cb627890e885ab0abc11d42cf812e175c10182cf236e08dc3ec872105aa1d3c30942cf859e099c39691bb0e9e1b7416c8612859f0b4416793eb0c251e8e3e687a2a843057c1a1541f80e2091401880e8a83b19cc351541b8cb619f2a0cc5050aa5505e33a838d0d4d505628794150c8218fc2ec916b0d355056287863d281d504e32c867ca8231a4c0dc81b700b202d29adc5830b02018c9ad426f8abe09bc2f3540f8a1e136aa06c5fb0ab61762a05c05d017150261638626a80f404c81185d72059225e4ce85bb112d45ce8b9807ca80b1e0ca01c78f0951500633986a4a7ff11141fc9078a7fb19a41189232a7f7027c04d850109ed4fe6337868ca7ef053c7c253f58062090a317c62f05e94f5e2f793d6a7e705140dd53f18bea1a52782cf0f1e0a067474253ef813202742fc829ea7b3026404e82eb27b14f9e04c809b27cd4fb630b93eb8f5a1b8a9f4c5bf0cfd4f9e28281b8a7cb0fe42ec48cd87f2136a431c4bd227d20c604f809b09fe4f8240cc81910c6208409a883090c704c409788cc90332064428813310c544f6335913ca7c7117c259847ea3870264017801f0136470c0da53e188d613e29efc69303714f7600f803104514f6e01f8078a7b317dc14f52ff88524bfa9ebc09f013a17a235dc6bb10154f5628784dca7a7036406682f49d6f068475b53d18582084412253cfa3fa4f368ba8152a7970af49df53c980ba02d29e3c217043219529e2c65504320d829e1c79f0f6615129e0c095054e1b8a9dfc20904894ef629a80d108ad48c621483b907d248c41ff53bb8216115a9dcc42d077216641f453b7822e466a9dac09708561ee29d9c25f20554ec615a81d323694ebe081828d01694eb6330869ca7570aec13d82f5275317bc2f253a78c6210dc22a4805900a1fca9d2c411081e3a229d1d31b0bb54e86313939f8d7a1fea95ad2b507c547468e884dca73b10142f6539b868e1a3a9ccc4d907f54e5e3a7872ca72b017c0a251e5a3ca0292932c04f24c918562eb8614a727027416180e8a7230b1412146e988f61ba403d538f821e045c73c46e98dd204e28cdc0672335488e9118264a71b018c01d45678ace4e2e33b8654a7130a9c100827f04cd4e1e218858d07c94e1607380d5010609129c1c62105c14e060ea812102c94d8e21d9362a33f070c8cf8156a6ff176c1b8826306b518f63d2880f0f461f342fe85d90c7a1a6a17dc35525390bce17d80d305e54df61c1830106b54dde9bb83b0a6f74dcc288878321aa1a6a9bcc44522414dde94b8556a6eb08c480e537388be12bc23f536f88be4dba9b8c7b7101d4dbe25791cb08fe1e1c405536d8a061a520a4c5030925050e0a4802102854dae2fe869ca6d30b0c1ce536788d6124a9b2c5ef0d294d8e1e383f4a6c317e434a535f8be61a529aec05d26b70f041ef53598d1619242c153278b9a4c9a9abc5cd0b014d562878544a6a713fc2358494a6a311ac24c534f831e06ea9a1d3430bb94d3617f8373062d4d2e3c3847ca693193c2c1858100c60f0c1ef534784ea0d822eec5fd0bb94d162af85e4a6871f1c3b753418f66150a99fc50f09bd4cf63fe8680a287024c04b930d08c2450c3d0533b8eaa1de299cc7f50d014cde280818f09e94cd62b1856100754cce23584f2a663192c279532f812e02542ee522d85ca48b2996c5f10d294cae17583aea65309d42f353278abe160a992c27506b5) (q (ReplayFast.packedGroup 6 0x36daabbc371292945663049158aaeb0db453d5573a1aa4502ab8c1310f1555be89b867eaadb0ba4151445b8a8e116c341556b8bf636aaab4c8050d01559e2888544aacb082c2c354eda9da35b2ab1c5fd22b155862ee85fd0f9a203434e553f98ea54fc4f45539aa72433aaafca7906d23082aaec2270b0d556e3fb91d4aab3180c9d6555786da0d9454755559c06281a8cfc067233d435e2c890d6aaa70db455a555186ca33a2aa7ca6706d23032aa6d31b0bb92a26aa6836d06ca2a22aa6ca6b06d2304242aca7506d2306a426c8551099552e2578c26aa930d341d655478cda1a9aaa2c11b028d550e25d84af1a9555062578a02aa7f12f4a79485f86da217a9a5c45f26961f2aa9ecf151e9e14fc7a8485586da0d9442a553b86ca0db4549485986da2162a9cd31b0bbd54de25d84bd13d1213642683691179528607a94a0a50f03bc94351838396460a393c1cb0e4d52c607d94b0a51303bc944544381f2510aa14c09128514e0e07f9382a76301a49d8537b8cc64dea9dec43927794bee0e892faa5bb10c496e5277854e49da8d5c42723551ae607c86b8a9af17cca6b549f8092527aa0ac5fd282954d60e69426a4f303cc93c53a782164e9a8fac10b23e94be602392f8a55f03cc957553385620992403c0fd100d200e07d8802900310a440047ff85661ffa3fcc06b0ff11fc601f87f0aa471404a91551989fe5462a82c2132a0952ae21094aaa9b70764a6d553183b2531aa54c047295109be2f9826ea8770484a1d514186e64502993c5f5264d4d162f89344a9ab167ca6a52df83b24b7a725ce4b2a5a02d2a97c3c1093154b601180252a5709ec0738406aa531a4c35186a90c960d5c27a55278ab6177aa92c59920f9548e0c784f6aa431a4c7f7c18f09ea194c1b04e4b81a6035413d8039080d38ae7258e2b04a63fba725c24d049e392aa8fc4450a85229e45388c4930b0d5c1d748a386ca0dac4514973812e25cc8648984aa3b19341ad46bfaa221afc86948b18bf217c445848a786d617e4453551b8fee19faa8cc18f29b9545e2e4868d0b5a16ac1628321087e4c142c295158412090aa89c3010675544609993e2aa1f131c347550da6264322a85c673261d54261c6942aaa0f0af4124475d8eba000c00992b4aa0b0c7412355038412091aa80d31b0d0153fe32885b0a9fb157c2f88582a9f7070ca7cc16d0b6553de314939f0d0553d68ba807aa87f041405b507da5fa50fa16ac20305a9413e02f81469f3741f484685d7209d3ade1b6836f16dd3aa67548eb71f3553ce77d8e54a9e3140c24a4ddd8cce19743318ddc9c073bec7018efb02de385aa77d4ed1ad617ec6b854ed8c0617f46b254eb8cee53a62ae85aaa9cf539c2dc85bf162d539e58e85bb1ad1539608382f8a2230d841459110a3cb00fc8f254e38a821132a70c1ff056a08d2970c10125c143d602990f4a9bf13f4a6ec46b09e9435e32c90d70d3552ae1db840f07f5449e1089126a3cb03b48f280789fbf3f7c12994aaa9b710f42788532a9b31414a4854d784ea0a72321c6030d3a202c3a087bf062a190c2cd54d58c92193c8a894d3857a0912875c2ab01fe188c87547138e261c6299dc415009603cc21183b526764a4c3ad91af0eaa1dec1eb84bd088d4cee20a804b01e612cc25b83d72676111aa68c4b3096e12e46d154cf8de2443406a802507d95206a40867ea86f1664a1b54b1834a52c2a66c689099d1b0e361869aa513011c944548f83fe523a853c0e1005a429aa65c54d2993135429754c789e2065aa62c2290b0d530e132872b2781530606f80cf05e952fe23a86549d5306940cd8ea8a97b206c42154bb852e4b3c22c54b983a252de2528154a96b438ca59d35307bd52c614380a4a95f0d9c16e54ad8bea17e417b533d8d2a18b417a47958cba129c3ca933ca957093c7f65263803a498aa54c1a501de029aa53c5f50b9d4a260d29288a4fb011c077927ca94b193c24c54a386261faaa50c16d24f601e2a4fc28701511ade2ae858088971adc225549d8cba1a028cdc0f704a60aa43dc919b0d8a001403c486586da2192a4dc63108a9526610191b6a3730abc8dc549781c2033c2fa8454a573093c95c5495900a4752a49c54b27e152462fb8694a91f0934a20548d8cda1a2aa45c0df019e0be2a44c18f2879513e33a944ea90f0e0c1d7462b81c2033c3158454a90b49ec90054838a9a114a103c4f12859081610382050d65520635987f2a8ff1d7c8d79103236a003c0aa547d8aba160a727ce4f1c8151ee2e7855d0b0d46b604991ac8e3f1d9c38c45b3856a1c7a2d7c5b30c9216ba93ec1a524f951e632c869aa8ef0ee41fd53b783924edaa38c4ff0d2951ae0b38544a8d31edc2a2527d814e49f409c54638bde101aa2cd4511049512e180833e9037206ca2452fd8032001c97e54478cda1a3240dc81b105125962fa858091030bac1d8481b903601c403788810d1225941c183389ecb01bc036946292cb206c440868911ea24f40a78f6500e201bc7b7488992ca22227b2d44b1109220644089478ce20d143464881903623d4265806f00da516407080df01ba033c0388885128e3dbc7ba8f771bfe14bc12f825d09fe3db47b2888126c20bd24a3c8850462251c3379446903701bca38881b229251ac345882911ea51a449e814f1f1d51ae442881b2292) (ReplayFast.packedGroup 6 0x39faaf2c30126fa0e0c3388345224e0ceaaf1c36f14c557861b38c0eabbf144434d55d586de29caacbd12726f955e60c9839709ea192c35355558f761fcaaa9c2ff0cd21acaaa7c7c927e55406265868aa98b04cc4d7519186ce306a637c36716b92b46893951294cb2b446104a5ba3222dc2273c60918dd0866273821914b62994aea9453298929461b58a5094cb514caea8a4d949a0d9c5324a5b89ce08641b68a5a94bb110c3194a5babaa413210cc2191fde139c52d8a5d22b329545354a7597860dac6264a5d94b6139c1b6950094b708647f784e722b229d452e84e704323fbc8ac8a752b9e2b3420384352a5a54e452d8a5f86d6297a52dc4350d2a18cc27585b706be0dc41b58a612af2296aa62c36b06ca294253ad5cf013e0fdc53c8a75159a101c07384352a5a29cc30493f30f9a20349d68371225e13ac34a4fef8a023fba8acc4e722b20db4a6253eb879a4faaa9cc5cd0c6554b62e395dd0b5e18e4a75915aa2b30db410c84e7159a101c8ac84350c66173475b515986de2b34203843516e21a5427e84eb0c662d9c1af85b70b8e12ec1b8915916d12b3601c802515994d5e07380d526ad4fce2ad86090bb141361b4904c9e373c6ca968e4b27e529561b58a54aa570d941b58b86a7e7063c9f9550186de2d8210cc4e71e36086252ec36b14b953161b78b6a97230dac5c8535785e2575a826c36f16b53c6e01a80372a550866a96821900722b361e783c12989086620390ff0432082c53dc3df0b0d175602d80b289cf514c27385d50d2a13ac1af83610ca20c0453d957b209a553c1ce4a7b81ca101c1e093568bab1754a2984e72a9e2a222ead4530baa575453d885495870b1c14e4a7ba8a61754aec95d52b5250745618acd152a29945478a9114f612ec2ad865b05fe1a043fa87e908be2a2a566d45315860d945334ac38baa575478d45d58baa514c273954f158657645664ac3abb20da42ea945309ce553c56145d5a8a6139caa7885509ce514caa78f1b2a022a5c54a8a650cb212ec34087f321aa54e453d834905fe1754545504d81a6039c1728407053e009405945d5a1aa196422f85110d6651e42ea904caa9f0bac14e829f00b602cc0829320aa730c041ad837123962a2aa80d50106ca29daa80c4bb06ca29e432c86810fe64354a9c8a6306e65402a9cc30106b60dc4a80d1cb14d93c6e1b48ad386da3032568c60918312b36547836514e12b0e1b68c16949316dc31944e7a8a65764273957b2baa2a2442a9595283a56a413183f7158654045318a71149229ca561c36d15852b2625d9554958756a4a0e826307ee0da4ad08c1717ee29262ad84bb2a71139ea298ac314921a542738ac92aa63132564cac3159231441b68ab6959309c4aef826307ee2a2417595d70c6a101c2db83cf075e0d4c32a86570cfe1fd43e485df0ab6312c1b68ab29587173431a828b0b060f3c53fc407086a18ca524cacd1ade2b3461795d904e2514c34a95df09d60db45688ac31592196425d885505d6564431a8a7f0b6e0bfca098a49075e1fcc11883710e7a0c52566d5d904e2098ca2983f72a9e1a54273836d2bbe3c6c17595d70c6a101c2db83cf075e0dc41a986550cae565c3fa88090cfe2b4caf08accab2f1f242ef855b15453c6e1b68f1b2b2d577eaef95dd006e0a2caeb84069e370fdc131836d1e360a2caee95009e370fdc1b695d72a02101c01b95de9e173c2c78d819d1d2d5406a80955786ca2a42a80c55b0cb65404aab55df8aba171c2c18581044e0f0487f8406aa9f098c1fb954f05d61a54aeb84e7080e0f3c1e085810b6e171c1d7837106a6195432b95df0fea202433f8c8718f65786304869cabbf1f242ef855b185957762ae85c70b05576e5348369181d576627e8694aa9f514caa755d7886a18daaeac3890d2a1a9c27595d38c9a443aae8c435080d159e1808566ab9f0f1cae6c43b080d572e329835c95f32bdc57f8af90c124eb294ec19725395476a8e86a6a9031184a40486186da218274fc09301223a7c4a455c9826a450a74fd3d10b323a7aae3c79f2191571604f90cd092612541e095c3827600eaae0c51709b55656acc9594aa5f027c01d813f2a5d56fe072839cab7b44dc27055b9804a0f04adc55bb8cb24c42adcc4992267046c09f4d0fa8f61622683cd0f1a3234546838c9b08c244ca9a0c79f268156de25d8d62aa0312eca8055ab85fe0c3a016c02d2b55344e1b28d129a3b0d9468e55b586ca346aad9c1330f155406a8085deab630d9468655af8cca0dcc34e55ad806e00940a255ab81c21032ad4c3932b5152062ad865b290156a633a86aaab4f19cc2da55a5879e0f042c055a38cb212ec989957cab4329cc1b48c18aab7556c405541b8b72506aacfc1d50242065a899d0c905fe156c899559d8c8a11faacdc3890d5156661b6959786ca2a52acaca7706d2307aac9c17f2b230e0ca1e558f86da2b3aa8dc6592a361f2aac1c7f70d05557eac1955eab1b0dc40bf835caa7717242ae953a8d6f172435b558b86ca33f2ac4c6610c061a6aac2d5851b59561e08582f8aa7719bc2d54855aa762152ac2c6031b4d560e1b68365152d56062fe86091acd55fe2fe86091b51363628785111b19550625e9540aafb1184a07556f88c2503c32c956eaaf719b4351513988c24c3489c847caaf318243a24db78a2e)))) (q (q (ReplayFast.packedGroup 6 0x55961078228aa5b0dac1b28b8ca6af119cae05321825a06da826c30107260d7278dc2631a3b0c041c9835a9a230f3c2c04cd58a023c6c7f74ad1a6fa0e0c5684c878782102a63dc50f2b112e463c987a09493196432f8cd4805b4c8420484351a2229242fb802d04321a542838854951f0d945c8402d951e41340164a8f843211ac27f84f5005a5464adc8d1d080d293615e8634805b0864990802d0a0634642a9402d949a4c841fb8a8f2b5200b46358c751812317c286846721921e843c9912b13d12a3e990840b078229341fb802d18d631d4643850f13ea431463d402da642102c0128039005a0864ac59321081210d49ab8a49151d4d5e990821926ae102c2838039005a0094ab25357949a4d5a60fd5ff183d36e633b8d018ad21952547ca4d2b312a2e28b850f1b712936990821915162a3c35186a90c9a0e242058409149a2b2628393f0949b0f041e7803701ca065c52685f706c257d4aeb4a8fa642102c1e68025006e00e42048435151600b410c952d151e562c20480e7081600e421a8a4904f64df41e7803701ca442404f83f7032e44bc56483712b1a3404ad8d5d516d156365b8836f14f1562e283956589a25712a97c1f3239d54b66888a8b2642102c1e083cf004a00e42048435005a442410c952f0a0e57142568c350cb217dc1fb952d0b0216dc33e87f50f924fcc616552fa642102420580371a220394073929d08160f041e78409086a17dc2c3828b0c6d344699087e7081531fe893835a95932a4432685b518fe449c162835e95230d841ae82c304f52a2e9908ac915152a3e28194192a5d2a2e990802d04320db4204840b086a00e40128a912a7e1a8c32b83f71516141cae28695095a17dc1b28a8d8d021fd41b5879f171a2e2c8648b8895170fdc1b28a8f151a34445454a91a642102421a8219152254fe281855295234c84205836d04322a4428394910fcd2a46204843522120fdc1b28a8f152e2a342fa952d0a1e27d4548553986d62e0a5c7c36b171d546e0728196aa1b19441ad535786da297a990c219232313fc9f8516baa364fca862c5f50aba171c2c04c4d86020e3c1ad4acd8f961efc2cd4a7589fe11ac031805f0931277e28787a110164cfcac6914a8fcf17d4566421993be1f9c53a821913be1f9c2048435189a17dc990958a8fcf1f9c10c904d8812347621a8cfe9a0318249f9916b275933fe2fa953899eb0c0433886548fcf086456487e6982f347413d4ac98bea57b2524c5f726411f9e4ef8219182e2b24a0e95a9209a33fc67d8c8d0ab60bfc2fa84090fce10d452447e78cbe33dc1fb86a906e233d423387e70c8e1acc3d286c10fe6136c18b849f0cf92b264ef82191592413467b8d0119f2143c2fa910907ee102421a952d13ea33ea826c365182d376618083629a2312d4a864ac98bea57e45644c1793be30924fad3f322d634424efc219182e566c4fa85f515921a54204840b01ca1a8caeb8037079e0f043268587051637644ef836519c92dae8c88b6a93eb305c10c89f50bea1a54204840b0a0a039435195d7006e0f3c1e0864d032e44442c34dd98a0a065c1b04d0788be36d24facc172af627d2564c5f526ad27d660b959b13be17d460b95a9283a08641fb84090816039421a86a32bae00dc01283cf078218cc32b85870b6e05941a49247099205141b28d07218a19f4a7987f513ee27ccae389f493bf305cabd8c172b3617d460b95a904320fdc204840b01ca10d435195d7006e00941e783c10c66195c2c385b702ca0d2492384c9028a54fc564867d29e61fd44f089df2b8e2772528ca51149b41345264a5186ca0db45284c178bea305a689cc1906ce2da263fc2430b69305eb058219182e31fa685c13308fd31fe68582191a2631fa68ec5632ac931fe1fb95b12b6a31fcb078d1d1bb1583eb06956faafa143c25d956f0f3e16dc3d98a5d94ba150a63fcc7f2b6958361b58bdeab6b2f5c1b58c66ab6332041b58bee9a3b568c1b58bec9a2708646858409086a4c841fb8d1d2c1a56c46898d1d2c1a568cada560d98ce31fe63f95a318e1347668e8c809a17342cb05c219081210d4a9c560986ca33ca685c2191a16305e60b95f99a321a5428284090816039c07295d7006e0f3c1e09321253a57d614585869a3310d42044b9586ca2e52685c2191a16305e566840a94b30dac52c4b6796ce305a685c2192bf233acb048d0b2bea086488483f7081210d4a968d572afa143c3d2880f1a220d9468c4d118c12198434d4d0b9a16086488483f70812102c21a83cf2a5a4d6c2db8d112a9f12c46a14d11a8260d943fa954f1a21342e10c910907ee12ecad18409081610d41e7952d26b616dca0987f50f920d949f98d0aac1333ac10c910907ee10242058435079e54b49ad85b7186630ac25d956f28263194aa787f499d730d41b28cea97b70dac5ed533985fe1fa499c560786d62f52b02c36b17c9580e1b58bdc972b0dac5ca560186ca0dac5c555ff86ce2dba5b3c36716cd57f660a836716c92e5eafd836506d62e5aafdcb7106ce3082afcc2eb2bef575c20455f586ca3452af9c4bf13c157c601290eea6af2b349ab840cabdf2e045e9814f13a957b6204840b086a4c84566529d832e4a741af55299d1612947494a6b96c20dbc53542198bea0862a90d5292a4157ae1b38c1eabd30e24a8e55e7a91e) (ReplayFast.packedGroup 6 0x31141fc8c80ac8f121c6125631ac6258a2b1dc133141d58c651296392b2206240c5963b02fe4f1c1b58b9f175612ecb18564588c2436ab21c4452c8317f4312563f982e09ecb1ec02300720f7ab18c6592c6158ee9be91270cea5702b1cc4872c6f0dac5cd5635872650aa9c5c55d271558ce1fc95a2ac634c4c9eac46127a958be69b85bd161d58b67b28828ac3b5874507554f8976553a9d1d3a30cfd307e5ca8c1eac5754ac5b0562986d62ea2b0ec4bd1ac136966d284c11439586616895b4ac270c1c1ad55f58cca190aaa1c2ff0cbe0c52608c145036d2d865b08367182154de6159537184944be06b912ea9a344e46e35091991e0d6a62dcc5b2a8644dc630ca1b29a2365262dcd352a9e35824f2c5112261236e1f685ae91b33e0c8138e5520aa3f04a5190668c7b057c19c44878a0e31849f88c5b07b6584c1ee84870c7a19b48b886950af215d4a4695c319ea12b4afa89e511b623648484c6198b6141cb0993f1090e30ac630961cac27141c2359519031e13e4b02c43d2c1542ae2228c2298cf32042878c6698c342ac6194c5b8c7a316c28393f10cda121c630846b2a32063c249850b09f24c3c25683f718564e6c61184450a861ecc3b88419014206e263fc25308620ab4a924c618c7a141c62d8c7f27e2121c615917118c2279661895e1088a5884afe850d2c0a150c1fc87b50f2627929a0d1e10a1a4d02b07c409284310f4abd4c5b8a0e316c235961898bf0d9c5ac4c5b8a0e121c62f94212c31279662d89e5180a583c233912aabc357845af4c7589b62de60bf8b7898bf56e463a8c5f096e27a2a10c5070c7a4fc4243961328422d9ab13c55b0bf6176aa10d39b28422daab09c3892c2558965ae962386ce3032b10cb6306ce304ab07cc670a1a316a31ec5072c1e18f2b0fc43d0a6918f628393f1090e18f4b0f8c6193b612dc6134c5598aa31b42868c60ac3f141c9f884870c7a5876617942118613156288850f18a950866118c27284230a231ecc6318ae30f46388c7718e60fe431e4ad595d20d9c56a561989a2124aadcd0ab13c212e462b539b96da0d9c60e50ab8982322e25a89dc97630aec4eac10305e9274e61885bf15d5272e2df85bd18f1121e28389d5090e272c2359519031e14a4b0584f89397121c1ee83db0a0e27544e5866d0d2a15e4a4695c3091e57d45d849cba78e0d9424383db0816141c4ea93f109a231fc645939b027605844e5913706d6274a5e5c35d06be027464749d393a612dc5e849cb98fe134422889ca96f3142cae949cb86d62e9c8558b791796272c5d7814f2bf23e32855cba517320fe422290aaa7ff026c04e835ea78f0dac5d0539b8712141cb098494a593040c9e45137898212d45015091991e00ec0c58a9098ff41340c58c7ea05f281c25c8d4298ff413463f818902bd3f1e06a852e97632ec40de81b72792062c067803a9cb73f1c847853f2121323e183830900752ec604d92c8951b3f1c848902f1cb6071ca4244878a0e2754243846b2a32063c29484f9080e00e4548864d261e28961b29538890f28942858a8d21f6206c24395f5226e141c24c813d0276036c21e843f21fe56e41e844878a0e27549f88a8d08a2289487d93c71762193c23696130816077c1c4852f2736035424381bd016a016c2c2868906ca4ffa546cc8f144a27549e38bb10a0e4fc454683892c32586e1ae864d261d58660c4852f075e585e07380d505e9323e4ea93c71762141c9f8961307120d94645cc8b172928964ea8bb10a0e4fc46478493095a585c336961114494ffe1b58a8f17162e149ff8b92951b124c25683651519574eae99610ac2f0d942838c8f092612b44ea93c717624fc4546960d87125522546ca8d1729323e4ea93c71762141c9f8864b2c22323c9cd84ad144b0d941b58a8f17162e145c994211711284e51283f91425323e4ea864b2c222e544ea93c70c96584428393f117620d94645ca8d096a13044f94a8d9916197c5464c8b9922322c6478c99192e50862229420951b0dac5478a8d17160fe45c2542187f258129e3c301072619d4826835b0312583413d93c7284256a2b06c0e70a5e56a25d8cbb12c19585615d827aac1b27541b5952d17c645c61c4913aa26f14bc8e181d9225d2f363369610976327542838bb108d654640c7852909f2101c01c8a910c9a4c3ca964bb1a2e2142cb06836b17aa2ec44e68bcd07f2119c869913709b531fe18083930cea31fc1a156138c961a92a10c46f0ca6192c1c9904d06b607648939420a2e32754acd952c827304e48b881f6ac230e2435349d58a0e2754b07c46b106254640c784f9087a44bc29a55c78bfa1114ae3560b8782101ab01c5fd28f157d618385630ca956661fc941497a70dac5f149d5abea5664b01960b06d62f4c25b89d4ac172b241b58bef17e62eec22283f917a658162869341219146a603391a8abeb5664aea8ac92bea57fe1b58b9eabf311146aa55f586d62e9ca0a83f917314eb62228d6ca6ff156c304937f275957b62608a0aabab0dac5d255c7a3ce51e2ae2c6032241340e2888d02ab335814acc9606ab87192c242868aab830e0c1809420ab73141c32785630ac2570c24c5599ac1a2b241b58be117620fe4acc55b5a7424752897c0e303be44ba5f4c50f282a27d45f45599979a18f623385170c7a136aac5c5170d35)) (q (ReplayFast.packedGroup 6 0xd4419c565b81a603441ce5659877e0fc2b2bc36b15c144a628b91289677477c59d5655829e3e0ab29c2bf073930161b28c04a7374e6ca0856518bfa4e84a09512988ce44a2b27c64d2c9b0d1c34651cd8cc6473434d4ae386d62b8ab25c36b184d4ff623393fcac932eac1b58c34a3a3198c28b846723a21a6ab23c0d50a6d365623084671b2958fe28384948f471e8c86d554b9782434a684c3732a9533e61b589c493ef33e468495b313ed58e60c7835ca39b473425449c9898212d44e44ad786ca0dac56b4bc18fea1fcc3fe87850f1e1edc5e055698cb255a2b1bc37106ba58960bf9312ab77472cadd880aa807500c3f9561b83e6053c7ad5313896a4c4a572c36b15c9581e5e4836b18a5580617f86650fa157ee50c8446abd7118499c55e58ea21b42af0c50b0d55530e15394c2a673197c99c4bd186d62f42ae3c78f0fe54ff6335814f27f9571613185dea7fb4ff426e557dac0e318aaa5c66308ce145c8e8869ea6af0fe49ab521b813e486aa9cc347288d4a6692c81c101fa4a62a95c2ff0cd61f42a90c17f036d545e1b58bf2a78712dc9e190c8a7370d949cd5411a8223072a35c50f0a22287a681c50f1a054f169e28a90a8230dac5c954058ab619a42fd859b8462166a9fecb9109514f8e21e852ea7c34c349e3c7a30bb14da6283818f27c14c565e99314882f0fe420b5315aa72303266ac36516c931be25e89c497a70d946374a8f951e306a5b5d6012bf92d865478b6a94bb4b0c1fa47b58b021e4e03182288ba7117ca0244878f26174c52e84870f6a063c66a8b6096cf34c425b8a008f27174c3da87930ba629740c78cd516cd2db66a184b3140d1e4e2e98a5d0f6a552c3c947b5890e2f4a3c9c50127e2063c8268cd50d2a5484285931506ce2d645af8b6d16c6111422f85430f6a1e4c89589c0a643111461c5315981e30745fb8c13088a117c2a187b50f2644ac4ec53138cba4c5297cc0e508a52dbe29f84188ba7174c52e8b6f22e25892890c55d2a2d30462df82d729ed2fa62df8b0097cf04940b047e58fca150a3d8c7b10a852f865c890c897834f8ca3584a895bb189c3ee8add0fb527d621e84088ba727d42e94bbd85a2189a5d9c3d328f52dde2fe95b495bb1f2486a937e93eb29744fa85cd185630bc6148c351846566461849f594ba121c6158c23185230d4617850f07f250544fa8c3116ee30b256dc4cb0d2129762438a5d09ef063c28084f715b62a440db8023006a051256dc501031e2f8252ecadd144a45c41b58ba51766121c56e8adb14ba4f1a5dac0ef0da64be252ec36b14ba2f245de850f07f250544fa8bc516ee2f0252ec36b2bfe0fe45f48bab174e17d4abe836b0f3e1ecc5ce84af0a2229725bbc5f50cde431460895dc95b72dbc51295e5278e121c2db85cd0b922b6c0c78cd509ee142c5d9836b16ee2e9c2228bab0bfa44843308ba296ef4eb45f78beb16f62ddc5f34bb386d62e6256dc5cd0b9216dcaf2848706d62b6c8b88bb28fcb1edc3f24bb38b6e2ecc5da8b9f17d30fe4a0a8baa976b2fcc5ec83f917d12ece9d68bef17ae2fac5bd8be70a1e2dde33295c495b72eb45da8b77176e2ebc56d8bb308c20bfc2ad85fb27f945562228d3aa25f01740dd50cf88ce14348954c738bfa56ba608c063269255925fad15507bd2f96893832106b52f86329830909f210f4203802518212e561b0936906b91eee3dd87da96df174c0c78add172a2dbc5f08cd52bd52e5624385d3031e58c456e8501172a2f8466a8b6109762f94285939b2bc211142a196210f66117c3c2932108fd2f960c7850109ea194ca90952a97c3121c2e98bd3831e140427b8695225e50445e3c0d50a692e562438add189257cc2e9818f178e33545ca880b0fee2b74ac890cf18012f1e56e8b66972b121c2e9963115ba31cc63884f72bf631da56ec4870ba658c40c78b952b22335427b850b15ba2f4c1b58bc717da2ee45fa8bf116fe11145ef880f0f6e150c2578bd097bf17f4332869a95bb121c2e9818f172a335427b850b2b2258c45ef836b15ba12ec5f08ba717ca197c34087f30ffa43543db96030a8611145dd4be596ee571c5c04be194922fac5da844522392b762858bc317922eb45e286590bfa111489085bf15b92f7e24385d3031e2e5466a84f70a1658c41b58be517be2f8432c960310161fdc9894cd58712586a5caccd5172958c628093f0aa5b10f4203552b86c20d74161963e99ab174c0c78501090e54b4a9584bb06ca0dac5c4865d0d021fd43c2932126e513de0c7850119aa13daafdc50b2c05218e0998862aadf082cb0a53d58aba1612989d3e915bd4c462fa95dc990317d42c445d38ba630cc2e98487190230aca9b93111852118461193d516ba30bc5fc83f90cbe0d9c606931316f14f5661a8c2f07f2505461885f52add2de626d8b7909c14c46b2385d39902174cb1c93c706d62ea41b58b9f09760d941b5846117322dd432f93110f422e945c18c7587f231d486d45d3890e58dc9e3836b17520dac5cf836b0ba62eac1b595a307f22e922e9c46109760dac5bb8bbb176a0bfc32f95a30a1e4c44340880b0fea1a6c2e987e8a23b44743404c81ac6a121cb1895372c8e30ac6198c2927aa1e84640817f2b2257ec5b595e107f255f29eac7f70f0e477c1e986830d02274c32c865b218a31f2640d3d5261a) (q (ReplayFast.packedGroup 6 0x41fc83684151a592d0606980e71681382601a930693bf277c546c2eb11020ebc1c1834c93bf391c243855f0a022a340d985f503325aa48f5820b00c6017c02a8581036a16dc0bf835706b20ebc177863127560fdca6d89df1aee1a0c3fa879f1c1235624efc4d313be3584b41953d216e3bb473690991fa605cc95749dfa28e1fd43cf89df2afa4c3451484de93bf451c3fb89df1cb7368c5cf4e09a61a581a6d1c36b18512a362fa8a8d0d2936761e0803a9b33102c2b083c10b0d2a362fa81b325922a341d683b105de17d4243855f2d52161c13c8357275606d43f3806114f52d5e011803914f52a3628085f503664b24aee839f0332121c2af85870b060f4c2db96a927a20d34ac8838302fe06bc1d792db0c624d141fb87e729b60f7c01e8e47069a134c5ab8301151a36746fa832b0caa11746cc87f523aa368a6ccc7850f3e11f42708d989beb382478a8df502da3bfa6cec3012a7a3824195865508ba396c6ce91391a79367663581331b39396e8ea87f50fee1e144ef847d1a652a3672d8a8d1ce2074c0e28fd29ce339c434c8eed1cda402c7e9903f2d6642da738d00d1ce23f5c82096b11de12a3676e9001211e03cc5464e5b9cb647a4736900b1fa640fc12792d8a3d3145434c900d1ce23f5c820824f23d1368ea688da2ad6703cca4256b181de5212b57c1552d5b003c3dc56ab821e0552b54c55f2d4f17d42f3566f8fce1012964c2eb0545382670e8e0902e63d7a70ec16702d238720d9c1b32d4e22041d892c92cdd5a9e0d985f50d2a06c4ac8834cad4b0d344404e47aa6e0dac723569b8bae099a7d3c3cd080906ce56481b285fb0cfc19d82fb83b6057a0d9c5f52cd65a5417d966f03660bf2633cce906ca30ca17ec0af015a17d4b3585810b1219442b0856305220a541b0818b2d3506ce17d966f015a17d4b3582fd08a65874937843509a606c40d9952321b20d4472a8fc120f63ccc7d3908309b205cc50242fd85f659bcb3a85f52cd6431417e85870ca215842b184d3015e436404c8c67129e00ec0c58361051a4f441a895a3966e2c72633c0af2cd6436404c835120da41fc6338fc11caa58b4799803b02e6341c50889ff140e2804502840f2b450bf62db82fb2cde59d42fa966b218a134c17e4c6783661a52273c745292a142c016952318ce139a17ed0d905fa0d4472a8fc11e6605ccb51c9f12d430d944ed42fd852a0a4486c81ad05fa0d8434183010692540c57cce5520aa409c1298b1c85fb1fcc86a87f50e760a54148821d025a06b41b0835f05fa0c041b8830f0692540c57c969f9caa41541299026acdf17d4b3584870abe161c02d82292cde444ab23c0d12c8d598e1628244ac3f587c27c48a5acc622929a6c66526994ede25293b6ad3b040c31b569ba1fe5a1622986389a0f1404239818d1a0e4d76a9684f89a0f1404b4284f5080e063487f4c719b2a341c6ce44e789ce31c2633cc670a1e182463242fb8bea4b1c17d4db582762e560c581b685f717d4b35935d05f657745ca8291268a121a5cac5c70bea57749ae966b24fe2e5424347eb9f06395482a90270fd63f026c7cc9f194a12ec65642fb8bea59ac17d848726ba4d1217dc05d07be17d417d85610b062e5614a8634969b2c64b198b0c85f701741ef80ad0bea59ac86c857d05f649bc31884532c3a14040d981b1053a03941a893d1166e2d34904835d172a0cd418884d31b6a316c4df94f314412d369e88d8e85f701741ef83bf00724d74b3590d90c6e0b949d78695048a06c41b0835f06020bec1a481bf09a6316c825902720e2421c83d907f1caa0acc5a64d8f86a6363a89bc6772d2219527f5c04100f52cde59b8e271fd63f72817d137205d5a6619f9697824a1952b49c55f0bd647ac2c14bd5a3be2f52b48c3032d25599e02e920a9b1f316c264835118c2363cb4890829c8f599c60d4b37966e391ab49c3050075587621c8452aa9f38342528e64a337553c50084c11a690b3e15b82ce8d871964361505780d2466a6dad0291cae415c7c287eb1f8536362888db4945336345144c6186a226fc8138ffb049e395260dd61d18c12d5e6d29692969b166435c4b4188a618da532ca6518352cde12c824d1c6d265e4cb898d0a1a25ea4dfcb57166e2d345a08aff137e04cc32d878aa0b3396482c8253205556de28390cd007604ec24a4da59aee56dc6d25695a8d60d94a9b5693ad261a0c6bb56938fea1e146ac91df1a7d550672a91e51dad51ae6748cdb097633826c7d06720aa0e8c7e04a299b1e145c6cc4a21a8d628a428b8a2096cf55045b34a2f945e14345134e47a02a3fac72356919a0633823aec06b0eb95a3e33c8654ad1b01840a247418e82202ab45c11d023e1952b44c5c927f15a1e2e4866f0b6159deb3b901504ae391ab42c50109e55a0e2878d569bab2d241188dd4ad0302b40dc567f88e613d2b3ed55b182b305428b8c12acf70d4431e56798cb636f2b3bc25504be38dab3ac55f265317cc994567386ca3372b38c36519bd556eaad9478aa3b05fc1aa84df0a165472b37c1b10d290e1e1c28386acdb17ccb35c5050d2933562f992c693e7336c2588cdb097e27ca5c5ccd5171559a669e8a0f0966352ab33cb9b09622e72b32cd390962351ab31c36b118559864e28b9f173a2e46335846707f2145c8948b9109b5597e0c784f8acbb) (ReplayFast.packedGroup 6 0xc440a6898110d2180c3048507130e4d944c1414da1a61ff43db914d0fe61e3c23393130952053438246458c9a191441a482d8cae192434086c30fea180c304879f107e20f486485ef07ee1792322d6372ad1151647580e101ba23e429a88750c8a55f433d894500de01b4014801d028a13347a88f8f1cda05a4423882d1066219433b854492e301cc038903f2146435c4b8867711fe25a4ab448eb90f655f242fc9452afa23ac42f496980e201bc81f83131f1d243e1a693f690bf038406e88f90a6a192c42f84ff2afa19ec014801d266e04fc268849490bf038406e88f90a6a21d432289452afa243c42f867710cb19ec039807100de01b4014801d028a133481f8f8f1cda428c7a8816921ae20ea42fc64b10ca4cdc42f48658c9621942a2c67b0cf2162c1cf86570d02117c3fa87f30ffa2f043c290d50f1e1edc9b99117229651e425385430a8a04d41da81c5086238fa487c65712f6243c4b44e3f81fa07d48c483e4921f117caa5884691f3193407080dd2b3614bc47c910f09ca1a5247cd59b0d420ebc47c85f30bde530247cc64d01be00ac1ad827b051e0eba450c8f906d6228247cc5f711f2547c487487b91d6251243ac87b10e923ae25a88dd898220ca43ac87512d6142c322864b10c921d64a2851112d6142c322864b06da4cdc43a4865a66e21921bec74b06f920162ca93388c8b1914402887b8a16566a322c8050cea22e4467807300e201bc43d86451ee2207e0a7881e8c8b2514abe880510f619d445c88cf096a195c34087f30e7a237432284a30631237646786572afa251425a88050cea22e434087f30f1e44ac40f487b8cea22e433988dd046221ea402c945119e038406e807300de01b429a88eb0a2220147c48e63103e05b47e64805928a233c475851101c2037429a957d096a01c403788051eea5864a0987fd0f6e251446788eb0a2201c403780e101ba14d47ba806d1c7e207cb2fc16d0a89586646788eb0a2212d440f814f11721b0c33b858d11b92016039807121ae237433b88052c0f16dc2d74805917219ec402834d2c0d435e2cc90d6a80755a418994032939581e03783131f09470607a81f5132f470403d496b928a265c288850f12d557764238511106555f64a2894f103655b63369541927a14444a9553d86220d32a86c4bb239d53469cf867e9c4305a40b38e20a9633be4037806d1e06095c6f454a586024c92a4fc5f705d618d2a42c55d00e601c4b43547f858e0eaaa35c5f9294a161aa32d32904ea5432a21c5bf2c314eae02394b0a7070ab49c151e582ce47929b3c5012cbd03c6078949e831b14040c644e78bf2139a983c4ff26cd45de15c9176a32f019c8cb52f1838a4bc297cc0f529094ad6033947ea24319bc89051e583865aaa8a2c71d0d9601e400382368fdb05b4a2191030fda005c00292b4a09701548a25049acd6121a729c4fd1ca50506030911502813fde88a968c992f15442818505028530166028c969d9f5074a0085c7252e18d2738c06107bd394e29185529c8f07bc2a24805900a504a6e3d37d07060a2c1d74db5815a55b26d2c05d00c206d26c6c609210d340e04d809f09f1318619286549837192c326812a964b040405a4af98ac20f6c2c049f78b12160c2b083de937f1bfc36347b5886a114a36bc5071b6a00ea273c563044a160a0d9cac91ce217d40d995dd044e171c862934907be0efc2b3863522b616ba0d9c1b327e108660de81b902364e520d9c50509a61ed428083511ce209f40d985f5033259d410c8dc709ce089c88686d7053e18d49e885b7137e27dc60d8af8937f134c6d289be93ef134c1a891d50fea1e14b4a907b1dae5a7c83684132a822bb45918b2510c62c8236bce7109ce089c88696750a0208643da850509a60d4413e81b303320a2c9e59695209641ec8138ed71caa421c15782030bae1b5a273cdc71ce259d428284d30a021ed41a8827d036617d415082a30b12161c9e882ed0b6e18c432886f118c2139c60d8e4689cf139c1b8835d035e062c6c644e78cb21404282949509ce412468189f69b8f39c428284d30f6a0d440d985f51b8e089c2be910d07be18d41df93cb18b6409c72a908520e2095c2c88b169b8f4454b4685010a0a0d4413e82a105464f4417686f118c24f4488a8d8d036931862698da518c1363628284d3033206241ab863d270237bc97c8e53260e51aa545ca8b1b1a371a729cff71d9e394c8f2901d049e394a5abc56316ad08664fa8218a60f0dcc6c752f99caa3fecaa0824f204d37766ee9678a5b30bb431b52799892477c631504986ca139a77dc5bd19c537be77d8e1728ca37ba7f4c5f52cd53b3604d809d06c12d5e2fa8b569b3b027c6ce4ec783be0d7275dcebb20923b341428ff09d773aec13f82871d8d3aee75d82831fd147a621c8534a273497c2d7418d831a59fa76ec0e71db9423e15d85e69ce339c49f84c5f86ca317a820c0d125f13bc61b887449ce33bc428284870a0239c4b379344a01b157c2c196932003018c2c04fd7ac5e12ec6ad85bd16293bc63da85010a0a121c77896a905760bc406a91eb004a3bfe20293449de3157c2fa8587268a179c1e082bb080a3b7606a82f08f6b17d4b3585f5258e1ed24efc04b24f11ed62fa89df0d290836328820d0f6926fe72a902720aa094c4df4e718bea575c9a24e479dae))))) (q (q (q (ReplayFast.packedGroup 6 0x163c8504eb19d223c240ce8f149d473ac40cd8ea2834306847cb517ba9a218a24a5c5d7129545869fa80e89e83010c7a0514d84be02028a5c04300f544aea33817902da3e0a894ce09027d435e124824506524542854c03f0149423e08b8154a0eb157c2f8908f248541ce0ee90678232057a822c781088d081e21e82069f9b1c2c37f92589f1315fc34a4f85887a50b27bac1c302da47027aacf55094a3d0a7b2c2ab22f53d86a1786949e83096403c4f17877210a41f24f01807e01ea778c0d101ca1152731c4352c15391e0ee81629c7f02540498ea09c3f0ab48b093829c1701541148d178bf216025e0c0fd24e92b1e2ae85c90b052a5e10882c1048527f60b1816101a24a9a4e3d30b07ca26fe0098019236d1f8630195590b760b5c3f049a5934a345c4fe81eb152d26964d28ac703d228d24d2c1f303de26da4c6d4d52796161a4c3c433084e150a251c5f10945260e21986189303019c034831892f717dc14e497789fa148c27a4971823205824b5c1db02c525a63c29510928b13d427c843d07820e1c5e54935858e18a2497c4210891248e11f8228923712d4add49178c9e13d427c83cf2a59244e21e8404921f243c4e684bb138d243e26084bf177d24163a295b506e251fa47fc42525dd23e6aeb85e491e317f477883af058e56d2475c0631b39239658b8b190bf62c6a46ec06f1796048401d48d38b32163c83a48bd80ca486245cd151048d22862d2853090f70104088819b01ea060c4df807a90eb54141fa8a5d00720ca4123486983a2127cb554865885e4a4a42fc42309424a4a426c10900da077c9204847813a0b04074484388520ee41f1483f822207040c1483d88264ab241dc1212a611ba602086e8906b0744934482d821220962a6961c9037041421a80b3004a1012251c55f0bcd081627f94dc829b24f4102814d0946206c382c50b0d45128e4a28705105a2094251814f28b120964a284a30e0a20b4412820500e20e24a9e8833a04e0c4c8334705896a1c12416c82509460c44037834d1f052096251820509a2230c414814f029a206c28586a706e22514286866b05fe0c5c39f8785288a24e44a096112a322132411c0f700f9128e251850b10360374070852f040a2514a2788b91046244c25b90d30fea1ff43c287b7288a23f427f88a10d29128e102814d2c220814251944f11e1128e10283650945207e3448f628947513c45c4205840a128c40ac67b09a11d5e3ab83d88cf3159499444a3894624f22a2c06f1c3e151478b816d1e0115160b481731ec1128e4a295410946038406e8535029a206c47286792a7a244c06e8071005257042a246bb8cc61aec8e5467980de19e49fb89128cf301c4037944a8a8b0d9449744a3928a210caee881a840b151407080dd0a6a2514039807100de254c33c8659103e451c3f990d5102a14448e58e0b214640fc7c78f4112d20ad425190d7021e073c0b48153040a49ca40ac81f0a8a01bc0368814903f21ec33cc94512a619e440f8511096e52f240fc679128a15144bb881b12d64d4c4af84bd105119e64a9854501c2037429a806f00da19e440acdf5106519e64a2807300de144440d8e0b1f1e3d040b488428a8b038406e8535005200742a2897b215219e4423813f102a269440d951912d520564bd80e101ba14d44a2806f293a1ff4a8c87b712d6382cb2f8f8e8cf3251425b88468c8b063cae54545805200740a280e101ba14d40a689450a8a25ac40d864512ee19e440a88ff11ba25a240ac07100de517433cc8dd2ad119162a2896b01c2037429a864501c2037429a8e0b103625140378843096e3e3c0b68fd28c8b198c4a284b500e240fc0378f8f00e6428c25194031c1619e40b680f5038620d425a86632ad20ad43224679928a12d433191ce8a8b038406e853508d600a400e9337027d05364a2814d0a8a205433d881b0cda19e4aee84b728d920564a28545129e13040a68825128a15144a784c128a11c1625b88428a8b05342a286790e0a206c1b288e4900b1934325818f262e4cda382c545128a55b44a746c3a10a41c42c890268cf32514497881b0cda24d428889228a8b053448d83650a8a142c4a2814d0c96233c28688d3266e2132322c6810ffa1edc3f9878f0fea1e7c23393132192150c2548093084246a2234c10f08d212a22a2c14d0c8a151434b80dd0cf60384037806d0a6a19e41a58f85208a395a33cc54501ba053433d8071005255a41b8967a8c8b151434b8945029a195c32580e101ba209434095690ffa0dcc3db88231c8e19dc40a883b106614d44169337106915160a6946f029a151433a94608a8b15140a680dd0cf62514070834b0c8a24d429a884703e63f0a322c945029a5164339867b06961934014801d1eca04fc33c86450d4258e233cc06f117a586c45c4545829a03744a2867b0cae0384037852f0a8a19cc33a834b0c8a22e440f8f848c8b01cc038806f00da3e1483990291cae3f0c251816d107620144114545926a54bc423414d928a55f443a88f910be05344bd898d108e119c86993130fe605fc3c7912b2b22245a0a6c54511d6217c07080dd11f214d443a89452afa19ec0a684d112e1053633d839f0cae191486995690d861fcc15c878f0cf219dc382912902991c16037890f120919e686987fd0f6e4534ab486c3057219ec1cf86570cf2) (ReplayFast.packedGroup 6 0x1ce604b84210db5106e92f8e8c877b108c20d87d3235e0f941d98019076a0ef4744441b837e0ab431080ff0846184c30b85d10d2e106c1f291af0ef6113429c952d29b600dc73c81cb03923a1c73b833302c9106e1d9952c877b0b7c74a82ad0c42108c7c2952d09e2174473c857d0396072473e8e871cee0ef473f8599049a184c9488236877b0ccc7854281876a3a2400982df1d2a0ab431080ff084601ac37286e3243a1d3c39582810c26162c2cc8e7f0afa39f49c493d11d010a061dc83b5077a006407f842300d6106c3b787c70bbe0a04a6142df855a03fc211806b0e723cf49c1825504b63a1473f8e7d231639ec74381c505be4e1c1d9801307721b948758e8d0e9e14fc96e8e930ba254b216fc7391e7a4e0c12d8e7d1d0a39ec12a8e7f23163a1c0e2862101fe0ab416f827d084601ac3b091af0f5a46d496e80950ba2449c7404f3d9e7a095412d8e851cfe39f48c58e7b07463a1a79ec739055a188407f94ae8e731634156862101fe108c39a87310e7246bc3b28781270e0f9c96e8617089a0ecc1dc85110ba23a34a968e929e434e0473c4f1381ea39ea785c1bf02c5021601280849e0f007c30e861f1d1e3a0c15f87ee9e0b16641da843107d13bde14a96669d6317e4a3d41a183423c120b8cfc11c2e05c47ad4ea982e205dc0bc8ef69cb3119c26d4e45a74a3cf271dce3b1e8a104c7474e3b882a103c7464e3581f248fc4974e2f82da055a713c42329c5389601283f49137025444d4e2388661ee270ac059028d3846207892f0bae1de43b383fc9bc70c443ff4b0980c2051a497c40f125d2ace34c8d2e94830adc12b86da937b072488187030e1e055495d8182934f03e422689a1a41a01ea4cfca19089126769e893cb0541266e219918e8c2b0acc30a4017802e0f8a474c8e91ffe40ac1278e5891d323a412b82511c4d23a67ee825d1c6d238e1b081d706b5237e4d88ab3026629ca46bd67720b1230612882571c61227e44f88c103e607ac52048c1961207a4523489f937a26e40f789a6912f38bc4608897113e38bc46088971c49232608491f8918338bc12d825d04a238d244fc2551c4521fe727853690db393c29a485d99c60d94616485189c63e12410c55d0ce621b42d5481981b2033404c809d05f20a7a1a5c4450a8d009e22f84b108fd007e013885d10fe470c42e8027003e20c44288819069623049ec836f113d0d2e47488210cf60e7c0f48f0f1c660d2a00fc85d005e007ca37813f11ae214446488df07f2238a499cea91d61238e04f809901363c4c4718f99034a3a9a471c09f0132026c7898f0690bb470c1b6885c90ff238c2df887e91d320c4017801f0289136e1fc93c709b5226e158919690e70a141418f20804f009c436c0db00660fb2425c64d0ca216aa40ec03f0b8a40c43e2c7c50d9d009e43688731c6620740138346903b035c06c8027013a026c2db9447073a1a343268362804f009c06b80db019a03642db894722c20264017801f013a00c404d93ff07120d8432686511c761a34a3f83a7238604fc9f78229112e224444d888f10fe20744258609025e3c2a44bc25704be09747ed487381b6036406b8027019a027404d85b728de21cc49993e7090e38cc1b093d922c238ec44b487390e60db4474486d9c6616dc43680db01b2035c01380cd22c24a6a436c86d2392027404d85b713364ffc1b083a71c8a1934346899c933724cca5e85b72c9924ce47483651265225e44b89a090db4724a3c8099013639144cf899b111e470c12a886d1bc638440ce8e14a8f3036401885b704864a6e04e809b1c760d82722c0d90062092c7228591133538ee32694fe9c67027404d929a93370364018824b013e38ec04d809d1c66390c2c6899b28f217b2a5ec64d1d9951fe04f809d0bd938ce71985d71c8551e63288360a46f06740fb4e678ff248dca9a4e459cce163c71c499fa8de0274722809f1cbe399c2eb899f2a76266aa21c5fd28853d7e23383f92a561f2c2ec4d018ce6340240fcf5f103e3d6a0cac19504e242420cac03b032a2f2a4c2c985053d51be04e809f24fd51b62fc83dd2ab9519e13a94d70542518608180b2a8bb0d6432a5459a7a253542f354518d2618ca990d32118b9512e3ac8796a88b063cac85239a472210aa19c105285f10d422a541384ea4df2a01c6d32951115e29c84568ea71d643a94d0598ae0d946824d9f81f247f255bcd9f0982285a53bc4bb097e28c251acab7026629da517d63b186528865108a2f1469387e07f8e1ea7ef19dc1a1459b8cd2166a953c5cd0bea33fc9538634a7eb541c31a53a38ab617ec2dc93a2a673098c5615317879a13b420652ef86760cfc0ed969902bd44861978164a03709c41b04ff38bf2160a767d13b224255ea763c5c70bea3b3c3194e4f83b23b1a717cff31c9e38ba7f9d01b04a6093c7f9501b9fca096480d41f98a7e07e2956c06501ee0a9c06552a7aaf64a5c89d511f8cba143488f4139821e070c09c527589fa14140cb5273876e0ff4a1983d8964b0144592526980b6482a920c0610925486623388cca39f17f42ed50b58cbe4fa2751c5652d4d068685a81a11d4546a608d811f09e946262838498a16b0694751503988625492818c0ed00f93e5e0e280fd0dc93c5621b83f29e133c2481b909f0b3242d2784cf092062163481c4f098b22)) (q (ReplayFast.packedGroup 6 0x1a649e789830ba23a4c73c81bf01ca1344267853929be147c26c84091d1950c62818498a79f162c2cc83f31d152906742925101c6290473f918f1cee4ad6193963aa4a310c4216841b1d15290612b82b7037e39ec07a8a40a31f05b473d4151894a0f9a041c31101a2038c1218a9704123a0473e80950566463c0a880831bbd463e1888a971d020acc04a80e30486082473e8023049203448778ddf0296463c74a84310b4a3a2a43ac14b1d2a377c07a8e87037e038c03288750622545454b82491cfa3a042d28e8b1d2e10c444cd4ff0d92452a43ac14b1d2a377c07a8e8701ca3a1474b88991d16169443a4899837e0ae42188899094a3a4c0ec8e79271e024c8cb4899a56a467c04a86b180263a041f4858b27a10d060a58e951bbe03d40719431277e3a2c2c58e970862405cb37414b82963a5a10ac3411cf1052e6ef80f51d0e06fc0719693029639e40ec8e930d320854741861f04be1ac440183110e6a54543648f411cf908566ef80f5029639e40ec8e9308665a4c74381bf01c6037406b80651132097473e8e850412545410a93cb06220ca418e8e8b0b4e1954094938d1d1247f49e796ad0d892266749843311320c448ad8e7d231e45de54b80951d0122667438e930d3210cc07a81bf234e1d343d691770b161aa49e58899231e39f2358c0f50746097c928837e842b03d40df84a5085e5a0c3ae41e185160bd20a5d693037e377c049814b1d16163421886b52d2e09741048e7c8297052c0bf81e101265a4c0728ddf2d3200e410a8209042239f41fa825d0b52463c8a8842d0d623a32b4cd6931bbe5a5c21696991d190b8630f82e0ad330f1c07283ecad2f045c04981bf01c61b7ab49c0e31bbe02fc15982b9055a3a047438e830422076c0eb8e7b1cee39e40b68d011cfa010c12e9187262f0c441214d018722456a28ac2b704ae107c21f84370876185c7498e8f1d1a03e439c85150899266e07c88bc82a3077c73d899b1d2500ae1088e81012a082473e8e772d260b142528e9303be07f42c58e97086200ac6808e8d02a23a3c0858e7b1d0609648c74d0181aa0844109856900721ac4680964709e20d82358c4ed273a4c5a015ce7d1cee129474981fd006200ac01180e9087210f47478e8d2bae05461dc806b0086488435c875b02a21ac2b49c2112d0f59fc740529bad063a1cb3f929b1d015a0e15c8e96acff0acc74b567b952e3a02b2fc43d1d25072e21182bd2cbe072cb3cc043008a59de73e966f8afa3a22b2fc6c50eb20f942c593d1048a09241999612839703e4211806b057a4b74a1d8e79012658e42c583e51d2e46bcb1d83331d0e0ae40e591b4ac77090c01a8160ac730af49e5824929ae39f2b1bd1c51d1d586e1fa83bf1d1158662c78e96abcf162caf38e8f05823a0404a82bd1d063a5c03382a501ce034c9e087b90f5a1c24b0c86170c361152b0cc0e701c61a5c34c8e930a6a14e42a68e7b1d220e8c0b781faabcf0b047408095057a3a0c74b8067054a039c07180ff084e188437286dd0e9e1bfc30986170bae1a5c34c8e8d1d2614dc26a84f11cf24e3c0c34015839e019c18990c3236a46fc38d80150475430e00780112185441e31080ff054a0b141618e7f1d0231fc90e8e7d2372441c95d55dd854a0af415f8e7f1d0e080c189942584761bcca1242cf885a0b3aaebd0ef1bbd572e14d827f04b22b62addc6e30e9a0c4497b55b583860714abece7706663a1aab6c1232d2d55a6122803901aa0fd2aaec16d272d552e2529396a41f10949075541a34a39f2a9ec77b0eee4674b57552f80da041c074552b8c360bcaa92c1c505561ee2a7fc095056246d2a71c4271d2d53761e390e0a9af093c74283271cfd4e36904938ca9a301c47a080791cfa00f410480450076482474454c99d0a53061938e76a8ff4844741842101fa01ac04b947b28fe3a4c0e387b90eee201c3108e96a8ff51fca5ec1c3038239dca1d8e78a8ff51ec0358097084203f436e87670f7251faa57d435274951fea3f8539286a1bc474480d101aa5324a555499a502162c2d295e6a8ff10843bb9435274a111aa3dc2ad1d2d51e604693a49e4307440e68f211ced511e741825901fe0ab431093d105ba09fc7404281850211329e3c04325b908f61088209054217cc349821306c20a6c740823d047e162c01c8035006201c40de819709aa4f1c74792432ba23a4c74681651d2e39dc2eb84a524614f1e10880351cf609f4740823f03fa108c07e8e9705664f1a9f7c3a71d094f1e035809504ca46ec36e81c3272f059473b53898106035401c83eca5bb03e403e52bb84fe093416e47d398fe39fc10480ff0eca1ddc3e991af0f5a10c4035844d0502162c9e893bf1d020b149e08e87039e39dc1238513864e3a12140c4310fc648841f382811d1a144c1de8e9284cf0acc13393970c254a6e54b929186423a12308c3530d2e0354161828b22220bdc2e8861b0c223a5a91fc0952931487612682531cfa377c8e4cc7f0dc23a3a63fcc7f237b471c6ef4c7f81fe31fa8b9c0fb038e4162875c3571d0246e4390874f0c2617442eb8e8d09e2442282cc61f0b1e09547ad8fff812a024c7408fdb86ae39e27adc2a900d246dc37191bd03fa080c3d6827d1d02184c1ab85d106a62a42520c58f0f8e29027a2c6130ba2101a79ed25f1d151f1e001801122e5) (q (ReplayFast.packedGroup 6 0xafc1d3839d0d2e185c30d82f304fa09c41328e80a28b070c73d5105856e12942cc94249f2f109c218842d1d1e3a2c746809f0fdd388e0e78067045e05b47cb90570d8a1b243768153001e388a82bc22f00f53e5e0e78067045e000c0028153233a388e74b8de3884e0ae48da4d0180d23a0404a86c50f723a14520ce87039e39dc785831f06b5271e15d8d009047094c41141cb876a108c035822f202e0f940b687631d0a39dc0e58e47287639fc1918e79056e3a1c0498f96937b025c20d47ab82161bc236dc0f502f201ea22bc4570c1f071c73d4457845e10c403582b3012a032c3dc86e522061b143b184570c1e166473f93cb2a0e39f4188804300fa58e473b84a5002e20d2307c095056610c422b806b045e1b8c8b686e50ec6020c35a81511cee58e473f8de302c5115e035822f0dca1d8c041858b02a239dc0af8163060a04949c54331857a0bd413e82f9087a085474692210eb646ec1988e810566175c1344331887a3a3491087630d9e08bc1458a971cfa010c1c1807d1d0e535c15c8e77039e1ae2128ce8103fa08ce159969a842b162c22c8e7f057a0bd42fc899c837f39ec07d94bd2932471c73e4085a1620f1c1df8e89010a38ec4ff4085810a42c20cfc083054a0ab4a978e8282af094412a8e7d248e3a0a045d16d05a9020e0ab8e8f01061084746808b1e79020e3d58e7b02ae3a3c11780831cfe067c0498003001e39e40ea81d71cee3a1c0b694f525ad067e73d81571d1e08bc10a80831cfe06fc1198e9504ae4ad436d8e93056a3a1c0ed81d729be39dc73c938f01021b2c0cf89bc84673a5c0ab8e8f045e08540418e7f00d206fc52082b7236a1b6c364824f23fa59da117c0fd1cf508562c582151bbe022c74580e501a257c41fa42158b16022c74581571d1e020c73f8069037e039410a83f526c60ecc1df8e8d1d12025c9d280450eae46d210ac0831cfe0ad4119822f1d0e537c8ba82148117020c73f83311cee076c74382b5037e075473c809302ae3a3c73d80fd00d2022c6ef8423236a46bc22b84598b323a5a22bd07d07ca093c12b83b51cfa59bc74a433182ae3a3c21180831cfe06fc73d80fd0662129474981df03b23a1c73c938f056a0c4c049919702da1eaa198c1571d1e39ec21180fd0fda1eaa0abc7ab010639fc03481bf138e3a540ab8e8703ae077ca6f8e7b1cf23a4c07a809306623a2c7118e8525ca4ac47418e890552094c022918c8663055c74381d71cf2024c73d80f503be3a4c0ed8e77271e537c4e38e95010639fc0df80e3085e1294a5c9057276e440c74182af0d963a049008d011cf9055e4e38e95010639fc0df80e501a2038c15a81571cee07540ee8e791d2639ec04980f50662116474186310c1e4414384845703f544160418e7f00d206fc3dc8e2388663a5a307c39f2409116619881571cee39ec07a81d51cf2024c0ee8e93010639fc0df80e501a2094c1d1860f03f614e422c80831cfe0ad403481bf0c36200c74b8e230e61183e19881571cee39ec07a81d51cf2024c0ee8e93010639fc15a8069037e1c2438787b9228a10bc2c591051d15055e19880831cfe0c4c15a89c71d2a06fc07280d101c6183c8f181571cf239ec0ec80f529463a4c95c8e83093e39f48fa863129763a42307c0831cfe0c4c15a89c71d2a06fc07186f522061d348b69165049e094c73e8e8323ea4814145839f1cf63a041bf80f5012a080c3078e96a2cb020c73f8313138e3a540df80e30b6653848b280f71cfa3a047418d01851647d24e3cf13296e020c73f8257037e4ec47458591138e0ad474394df1a0245d68ba8080a7630cc49d854df83b639ec0b68e76a763497c74680831cfe095c95a8e93296e03949d891fd284f4c1474453b1812e020c73f81bf0d8a1b2437e93b11d0e076c0eb8e771cf24e3ca1354b7a4a23a5a95ac0831cfe06fc0ee81df1cee3a1ca7c8e7aa20b10ac9b18e8c9e8303ec73d4d01837e076c0eb81df1cee4e3ca5b8e9285c30ab4170487581ee3d0210ac1db03ae39ec10a8e768107020c07192b51d09020e04580828683169412240839cee020c73d414b885e0542041ce971bbe05b407a814b037e494404188750006001402191971cfa0ab41a08d011d0521d60b6814b010603d40df887500f2003c9e64875948201940a581bf01ea020c8c3918d1cf20ae40eb8e868297022c6ef814b0663290474b415b84b655020a5c0e31bbe052c9df82491cfa535c73b8e85064221d20a5c14b1d2a377c03281bf01a2038c2c585a50b463a5c7458431220a39dc0ed81d503ba3a1c73c8e931cf60ae434c809301ea405c36e86e31d1246ec3d686170c36056c1218a9703fa3a04a99827d05a20bd4741415b81ba035c11f94d70662056c9c68e7ca20b052c74a8e970b4a3a2c21894df220a3a4c0ef8874a9bf052c74a8ddf01a2038c12182091cfa09647418e8529be0be42e58348a9bf377c74282591d060e9c43ac8751cf5441674584a50b1606fc18891048297377c071825d1cfa3a14a8a83270642052a9e7c74d242e3a5a882c151220a055a0a5ce77029639ea3d5c08b1bbd148624e88650a421eac3af4a4194823a440bc8e7a948339ec071816d1cee3a1452092b51cfd2906072925114823a540b68e771d0a1a2407a81bf00ca076c74382b903aa39e404980cb0f561b8c3d681dd1d26) (ReplayFast.packedGroup 6 0x4ac73f85990475306e1678e8b086204ac73f8599010e39dc0e4809300ce526418886110e071b8c372916d0ec608ee942823a8c230b3c74580871cee0434014802f010603ac11780e91d1e10e421a8e9325f63a32095c035025618447a094d31d0518460958c1b006a444416282bd1d0e3a0c3818610a22304aca514fdb887215342974c1b859e3a2c2188e96825700d40958729858a16ae948824282571eac2c5812b1d2a167c2d582cf1d163a5c218808702fe306c73b81c9012652640868037004200a40178035237e128474887291d06453c1829137067a4334a6647298b163a1c0958e951d2e167c2d582cf1d1610c4308c0871cee024c03392f11cf516ae1678e8b1d2e10c40438e770392024c0339499021a00dc01a80830622169c7418f4104862a5c36e86e301ce3a0437f87ad030e13549ce840d1d1a175ca9a8619259a3a4a095c17f059e021c2db8c1b109616ac327812a86c710dc74742cf810e39dc01b82cf03a242c474942cf810e39dc39482cf1cfe3a141898e872516377c1b187c70b160c440339499006e0084014802f01064f3c7ed8e830fde0e9c747839d045e1a5c3398c8f0c22095c1278e951cfa167432a8e97025239e404986e30f5a18642e891108c2300dc01780871cee1ca41898e8729321f1c2c583632516377c9e7831101063a147ed8e83074e1fbc747822f073a019c91f8e8106ae39e404991b70dc607fc3d68e7d0c220fb27edd4991e820d8c3e3858b2516377c129923f1d02021c73b872906263a1c74b94bd1eb6024c7ed54bd9d2e00dc31090e11d1d4f3e15f82c31d063a047a08253247d0b3e3948311006a453c54b82431d063a041628f41059e3a1a945c021221949868868ddea42f3a1c9c98e80a213021c73b8029005e020c94b810b1d0e48ac1898e7e90470d5c74047c7806e0fc2394d28b087e3a4c0438e77083e074421b8e8f045e0434a4c843b1d1a025c8cb80d5004243bc393d18f1bbd1bce1298823000e08d2289c2570f8e46621f7c6f305a90b3e04a80871cee5264086802f0106073c1678e8307de39fc15e85132a5e377c73d816d0b4e465c2d4cf971d2d169e15e8035262d144e1678e8307de39fc15e80871cee073c04a8067293200d420f843f0876032c3718e931d1a3a5c3a587ad0bae485c34c83110c32162c12543ef810e39dc0e7809500ce526418983ef083e10fc0658e931d2e1d2c90b43ef810e39dc1898203039e02540339499006e144c3948749236a09ac1c0860d1d2d0b3e0438e77039e019c01b82cf1cfe0c4c1f785130e924bdc73d43ef883e10fc9e093cf1d250b3e1678e790252049c0438e77039e019c01a85a707de039c20f843f04964f047498e9706221d3490b43ef859e39e409381290b4e0fba289c71b24c20b52167c0871cee073c033810d0a26061c26a94d7297a39fc10182cf1d1a44242e885a90e4d0b3e08680871cee073c289818709aa535ca5e8e7f00ce00dc1fa858b059e3a5aa6bc43f08763a4c26c8e8ca97b52640438e77039e019c2d493c10f5a3a5c1f7858b0b4a43a474a8e8d0c3e175c30954bba37e1c0e18882468b533a5c21690e91d19144e0438e77039e025403394990e06032c1b1c41f2515021e74b8513010e3a0c09082bf0576048c1b14087810e39fc74283272975021e28980d3004216a4129921d1bbe021c74551c99e821664a4791c91cf95096022961a8b5300dc2d48f41284a048473c80932932144c073803701060fb4745859923320c440b15425824239e40e08e7a8a2700dca6b851307da3a2a289ce97297a00bc014808329ae03a407594251d0e144c73f81211cf252642cc84311cf60704a7a54f98e3246ec13554f581264664188896aa97b00bca6b85131cfe04940918037297a3a54a7a91011d1553d601780290106535c07480eb284a3a1c2898e7f00d2048473c80932932043401b8e970b3248742188e832a5e042c6ef8e7b1d1e070474280cb0dc61ae419183a70e061eb4746965b030e1a5c26a86190ba21032a6bc7ab29ad538621e8e8c8f571eaca6fcf131bbd1eae1178e8f1cf603ec3d58e82a9af509474394d71d0a0c8c78554d7883e0354a128e870a2639fc03481211cf2024ca4c802101961b8c8da870322da1eb48d78e9729ae10ec21a8e8b1d1e1664a6f8019286e487474194e10ba2184c30d93ef05f153860868037030e135420554df81aa1f8caeb54d7824239e40499499083e144c73f806901961c0c74b91b5235e035408680211d1a54d4749843f08723a2c74785992442575aa5ec08304aa095c741952f1bbd5096090837102460d722d4c42708623a3c8708e8a8a27144ca1245a78b4e16a432a54bb8106058aa4cd4991d2d528e01a8244a9334edc152803504860ae47439291276d509601a8242a76f39fc9d8c2b71d2d4b9635186490bc94b5eabd834ea56b074c78583231d0d4806041815ea3c7057c73b517580720fc28b2c1c7241d14562c782b704ae08dc39087810e9e1452018c03501064e5c213822f0b1600e40339145006239fc10885a51d023a5404a82b30c3a1b8c3d686130ba2175cae68e8c8063451411781fd0062020c15b9165012a025c7408e8d0576082c21d8e7d2a5e377c1278e7b046e05b48c286c52401459615b8067084e08bc0fe8083236a1b8c38d872b0f5a08ec1898e851d0e)))) (q (q (ReplayFast.packedGroup 6 0x39dc747823b233e226c9c7809b249a1fbca94423b857a020c2d442398562098c04a822d2b6a03d41888065058e08e412f82591d2a39f4add8209047601ec20f8071002600f40228e891b3a228474684291d1508ee362874725ed08e674192911d0e08e404d8dd8847308b4ada83111e82004c18092f70e921d3436491a729a20cdc73b422d82da53220c3d5071cf6042c74781599d0a04ae1888327064239dc7118e86817b157c2c3408b862218c419995871d0e0e7c8fb40878026480200cc08300e2211c74086cd0e6e1b143b28065003e03a491582c51d063a5c7438f4104be187c216930905c20ddc30a4015838e4ed2009c037059e3a2c00c8e790026107c2178429002a3a4a009c0131d2d00561258e8c8027004c7498015030e08b400c8e79059e3a2c0438e77004200a40458e83249a3a3c73d87ed21e2377a045c2cf1d1608ec73f859900263a4c00a8187045a021c73b9499243a45140954015845a08ec73f82cf1d16021c73b94990472022c74b8599002a3a1c15f82c31d063a0490e910723723a3c390876327723c1474690e31d11022e073822d047639fc0098e93059e3a2c0438e77021a02f41178f411d1e3a0c88482bb02b23a5c74086f50b32022a11cce970472006473c80131d2613c474684d5045a08ec73f82cf1d16021c73b94990b3200549188e870bae0b0c740423981ce08b40098e93010e39dc08680bd045e3d047478e8322120aec0ac8e971d021bbc3b385a6845b08ec73f80131d260b3c74580871cee020c2508e91045a08bc7a081871d1e3a0c073854d22120aec2978e971d02166416a871f0b4d08b60438e77228a08ec73f82cf1d161864743822d057e0b0c7418e811d2e02541018599243a5102116c22d081a3a5a116c0871cee08ec73f82391d0a0c4430c8e87059e3a2c00c8e7900ce526404186e50dba1d3c8dd84590d6208b43088e83074e3a5c1ab839d1d021a5c132861704fa54aa308d48f04a61842358c23b1cfe006473c9499247e208a30cc0871cee08ec73f8313047308e474b4611a37a39f211cc239047639fc1678e8b010e39dc03394990b321c0c206c2cf1d1608ec73f859900263a4c00c8e79006e00a40178083012a025c4a48e811d1a10f4278840d01d2591c2f195a6847308ec73f80131d26006473c82cf1d1600dc04180e70472025404b8e811d1a13c42068e970a6e178c2cc95a7129108e63088e83047639fc0438e7700ce52648da871b1d2e0b3c74594990b32487411c4611847639fc1678e8b010e39dc033949905763a5c7408599012a459c16a423b8c22021c73b823b057a3a0c7a082c51d0e073caf3461180263a4c11d82c11d023a5c04a9499057a3a0c7a080871cee019c1628e87039e1b943b685a70f721c24371874d01ce043401a80831cf60e8ca5d81cf0a5e14dc29c869703f6053c1bf45a7803239e41678e8b09aa13c44008e8c847708ec0438e770b4e3a5c30887268b4f08ec2d38ddf1d2e184600c8e7902520b3c7458037004200a401780350486091489b859f0b573a5490882df1d05169e0438e7700263a4c0c39499021a00d42d386df039e3a1c01a85aa8b4f004c74980191cf200dc04b8e8d07df10f4125c4f1080908ee0098e93030e006473c82cf1d16021c73b9499021a00a4017803501063a3c21c8e7b01d2070c0848ddf02da08ec2508e910a9a14bc2788e8d012e1b7a11dc2cf1d1652643ae4187805200bc04180eb045e03a421c8e8e802700d40c38e7f00260b1498b81871cfe004c16280871cee07441678e8b094a006473c9499021a08ec8df8095104508ee01a824a8027061c73f80351d0e08ec0098f411d060af4125c6110b160912009ce8707de0b3c745810d010e39dc11d88350dee1d8c8ce81871cfe074425280191cf2049c0339499006a46fca7f80131d020fa4160858b04963a5c19e86750d3225f21f7c2cf1d1604340438e77047620d437b8763233a061c73f81d1094a019ca4c83ef237e53fc35843ef803239e40948f411d060af486b858b0c2108ee0c38e7f0b4e3a0c7a08311010e39dc0e88035048e579c1214187810e39dc0c3831307de3a1a0c3c1871d060b3c7458e970b3208ec0438e7703a21294a4c810d0c22430c8df43ef830e3a0c1678e8b1d2e166411d850b01060c4474283a725ae0e7211dc2cf1d16021c73b810d05760afc7408e8706260fbc41a4187804249847a080871cee07441678e8b094a5264129845902574c2c4df83e880333a5c0958e7f010e39dc0e48093059e3a2ca4c8599086200640c38e831e82472411d8ddf06264f3c74341878032039c1678e8b025639fc2cc80871cee0724086808305760afc7408e8704065774189910509421ffc11d8e931d221c6411786ff1d1e532c0c34019859e3a2c0958e7f0b32021c73b810d005200bc041801901d608bc0748e8f087210d47498e671d1900661678e8b086204ac73f8599010e39dc0e4809300ce526437186e522da1d8c11d86191d0648748e494371bbe006400383e9029e463230cc0871cee04ac73f823b1d0a0c4c74382cf1d1610c40e494990126019c37287630dc61eb436e86ff18361664086803701060e9c1ce86970c2e18640c3861b0ba21354a728ddf05f2561c06a8e8f081a4884746423b859e3a2c21880871cee0724a4c809300ce1b943b186e322da) (ReplayFast.packedGroup 6 0x10d474b82f51d263a34b3c827d011639fc0a88e7d138e3a042eb87d882a350e4389815081170ee402a8ddf02ae0fa43ad875f2376440c3a581f106220b0c0458e771c5e39ea0f8d14f152e0942045c2c301160ccc15c8e8682af004c041815682a309f40ff822280cf019c73f80311d2a3a5c2cc8e8b042a054474b80671cfe1664745858b26c63a34216809700e60adc02a8ddf00ca004c041822f03e20aec91782f1087e0a2c7498e7d049e07fc021860f236a463438d8235062208b6aae8e7a83e33a5c0338e7f0b323a2c2c593631d1a01546ef8e8104ca06fe2eb8443085a011471d927282a3019c73f858b00623a540df863105ce3a5c74782b70b323a2c11780831f2e0e7c02a8ddf00ca05449b1843f1d1a3a4c04b93ef1d0e1a640e9837d019506fe0338e7f0b1600c474a81bf05ea3a5c07382bf057616647408e8b0a623a242e783f526c644ec93f83b31d1a07c410ad3a71d1d07c6216822f29de38420dfc0671cfe0b8c0df84591d1506fe0188e950b16173c0338e7f037e3a3c041936302a210fc74b8e931d1a108404b822f073e01546ef8065056e4d14abd93ef1d0e1a640e986e30e9a0dfc118923b16a50546039815101d106fe2c580831d2e166474584370fde054601983f480cf162c0188e9501060af4a0f81511d1608543168067133a3b72033d50727a24df2018c0551bbe007c018858b00ce39fc11d81511d16163474b41579d0a1294a60954a82a30af402a8ddf030e0d8a033d619006301546ef803100e239fc12b888d006201cc03896068063007c02a8ddf0026020c018825704ba39fc73e8e852456456c10483292316107c18e8f13271a3a240338e8b202e08b473d40679d123a1c74b843f087610dc74986ab1c762aca018ce97003e01546ef8083006239fc15b806701d2537c15f8e87010e39dc0e7831324a2144a018c1571d2e007c2db80551bbe020c915841f00623a2c42581bf1d1e10d421c929b1d1a3a4c0f8915b1cfa3c4c0a841f180aa377c04b82c31e261ad20dfc0551bbe007c009822f02a239f48ad82090cee4e347448377008a1d8c36792dc8063107c15e801f0026020c3f7843f07d63a3c74981bf007a43fc11f8030837f01546ef82bd003e020c3f78e8f0c3a08bc96e86cd0d9e1f0c3c085c3089a19ec29c853b09a23a420abc01f00aa377c04181571cfe08ec15e93cb1cfa1eac0a88e8b0fde061c747419fa2a209120a8c0551bbe010c20f801301064bfc03e8e8d0d8a10f43ac8e9307ce0544a64954a82af3a5c02a8ddf01060adc033922f1d02537c8dc91850d8a055c745843120f9055e02a8ddf284a01f2033c2b7003e01546ef808301ce107c3d5907d1d161fbc21f843b1d1e3a4c746861d0e7214540e681d3040639e44118e8680ab3a5c0338e9500aa1634745858f1cfe162c0ab80d32ad1055e0338e9500aa162c2c68e8b0b1e055c73f415b84fe0b720abd0ef270a3892042c2ad23690156b1b80551d16019c2d54069acbe3a3202ac06700aa03540348e83010a01540338e95086e3a3c30e80691d06056c0ab93851cfd056e73d843f1d2610dc747853f00ce056c5a58b4328a2154a0adc0d500ce0216923808d27a901a602a843b1d1a025c73d843f1d26071c21b8e8f0a7e019c74a861d045e107c06a82c7055a18e4034889328f2112a034c0d500ce056c74a405580ce3a5400f806d002601a40428e8304aa096c73f8e7d00aa082401d83bf0796382a042c06900ce3a5400f8083020e48ac0ab8e7e80d3019c74a801f010601a473f80851d06041c915408580d239fc9c48e7b0e523a1c0e283a3238a3a3c21380671d2a187c1638e8f0c7222544498e1e80d3019c74a801f033e39ec0428e93038e06fc74381f11d063d0430f8069100507c60428e93037e3a1c34c8e7b038e10cc0338e95003e067c0368083020e48bc74091b9247e1c84117874f1d1e260c2eb94dd1d1906fe21980671d2a007c73d808322e63a0c15f952e810b019c74a801f033e39ec0418085018e07140e08e871cf23c1c875408580ce3a5400f819f1cf602147418f410c3e01a44018e8724a24162034c06900ce3a5400f806d00261cd4398871b261208dca1c8e8d03fa39f41e38055007502160338e95003e067c0368083020e48bca978e81057e3a1c042831305c102168dc871d0e960dec1c091b90e3246ec1018e7b04d6183491f81f10109019e74b92111d0651ec8e28e8f045e39ec0438e770386019c2138621037e3a2c19b8e9102de389c250953c866f3a2c8e28e8f068239fc90e8336837f26f48e28e8f084e4844741840d037e3a4a206d1c51d1e08bc21380871cee019c9088e8328f639ec0e186210a7e112c20d91c5295e3a3a1bbc423243d0d0673d947f1d1a108c90886f1221a0d0474180d301aa008c0128761055a188412287ad0b163d1219bce8b05be3a5419b8e7f18fe166473e94390e361cd49c1839f23b23a1219bc2df1d2a0cdc39a91af0683108c3789435221a034c7448023076a09142c583e4866f188473d938310060e7c7438e850642481a170c0871ced0b3e79082c383a2074cabe4187a79639f4021818708763a5c746824b1d2a097430e8e3504cb5964744424ba2ea0d020c3c1870106507a11dc083030e48aa11cce8504723a0c15e82b1012a08b4ada80f5062201c404183270256)) (q (ReplayFast.packedGroup 6 0x1546ef825f00660b047408e97054a039c06c807100263a342eb801925ea3a24031803b078a17b458c406780ce48d4745406780aa377c033808b80660b047408031058e022ca8195cb1cf9022e02a8ddf00660b0474082c51d0e08e473d406780663a5c1608e81012a0b1474382a501ce00c40458e8d02563a241da8066825711547518e6281173a5c74080950772019e2c584311e8201546ef80650026020c1f291af02be46d40e78e76806701c40188f4100aa377c032808300ce3a3c8d08e8d012e00cc745808b08520ee412c8e7d1d0a3a5c9df918b2a2a0c9c156858b1d0e39dc0e791b08067019c7478071010610dc0748033003e3a542d292be8117019c74780710106022c7498439110e03a2045c429012e00c47a080551bbe3a5c15682cf0d6a22f42c58043277e39f2033c06700aa377c74a80310c46097c22182c70c722c6a033c03100aa377c04180671d16108c045858b0b46167c74b82ad0c4204ac0a882591cfa3a143e9918b2a2a0c9c30b86131d0e0c7473b85d10d3219540e78e930d723a3421e84ed2435054602a8ddf2cf24b72095c621084601546ef8f410d8a1b3c3ac87810501022e01882c700aa377c9df8e7d0086096496e86cd0e6e511c74b4069854e056a033c5a5049500c602a8ddf1d0600c474a806902563a3c0338e7f057a16940c3406782563a3ca718e971d06019c0458e81055e04ac747822f00aa377c03281cb012a46d438d82d50622054403480730026020c0f88e8d013e03a415f81ff842a3a1a0f8c08b1d020abc0958e8f045e01546ef806503960254371872b040607862eb826a839705440458e8104063a14741806900e6019c04180c714820afc1d380e905f20bc404f8e970c3609f474685d704cd05460458e8104060abc02a8ddf1d0a04ac747822f1d0601a4033806501ce107c21f843b1d263a3474b8151256a074473b41518bae025437286e30e9e1cac30982330c3609f417a408b80aa377c0e58e85049e39f40958e8f045e3a0c034807300ca020c9178151011610fc21d861b074e3a4c7468e971cf63a1c04b82b7038a483a0e5c12b1d1e08bc741806900e6019c0418e8503c248bc0e5841f087e10ec73e8e931d1a3a5c0ff809728720adc8b68237236d0786742812b1d1e08bc741806900e6019c0188e9500aa377c03280831d02025415791b90e3645b40f881e101d2107c21f86e31d2608de95a94231ced0786740809f111e078474641f19d02025411780551bbe019415f8e971d0e29046f141e18b3a17b474b85d71121072e0958e8f1d0601a403980311d2a01546ef8083245e05442be843b0c363a247468159808a38d2095ce8300623a549d3806980623a54034949b00d23a2c03380311d2a01546ef80831d1e08bc211812b1d1a48848d7877b02b23a0404e922f245639fc0e581e10c36112474b93a5056e07c42be824f1cf9072e0378e7700aa377c8a286b9056a08da0acce8b00ce01546ef8e8f02563a34910876122da056411e8e7f055e0b540e586b906223c2c73b423d82b2098c034808300e20af49be916082b3098c0958e8d1d163a3c03480311d2a020c0ac8e7f29aa48ac2f6894b1d2d0566131806700aa377c910875b2376080c15786b91d0a3a5c5208233057e47ca095ce8b1d1e108c02a8ddf045e01a403280130106027c9158e7f025605640f08e8105f23a1415f8e971d0e2904a7f871b0ffe08ee188821586264e5a0f0c083291648ba0acc0690106027c9158e7f1d16056474b41cb884601546ef822f00ca098c74283a71d0e290418994ff0e360b520acc42300aa377c117806700ca004c04182b703e2093c73e8e85074e39ec74381c502a23a0468094ff235e1c6c1f287ff00120c44aae807a82a30aec0f0412b80d2020c04f922b1cfe3a3c74580551bbe3a5c15b81f1049e39f409582eb24c644b2095c0311d2a3a5c747862d0d2a01546ef82b703e2093c73e808b1d02115c749806700623a544288e89039639ea045c2bb28ad01a6745806700623a54073808b0d2604ac034920505f23a5c747861b02a239fc2e3899c82a309f420f80551bbe0adc0f8824f1cfa0a2c740845704060542034c12b00ce056473f82151d1e01a474b4237a7de3a1a034c0551bbe0adc0f8824f1cfa3a1414583a71d02290422b86b900d1085602a8ddf1cf603d420f80e701c2036c03280130106490c21a93b11d263a340e38097236a46bc3fc91e283e301546ef822f2071056609582eb0d263a5c0ac8e8f03e22a5c8ad82a083e3004c041845124ea56420acc0551bbe0cc474984571d022a5c0abc1591cf504ae018806701ce3a5417a8e9700aa377c3188e8f045e186c76e841f00ca004c04181f11cfe055c73e8e85074e39ec743812b038a2a5caae88991d0107c602a8ddf083e0adc74283a71cf63a1c0e286b91d1a10f474988070d321dfc3d6861682af171c9e5408b80623a2c0738e9501164cf407380551bbe020c34a94ad051e0a5c7408e7d049e39fc74283a71cf63a1c11c9507047a453a0a8c2671d26175ca70408b883e3a2c02a8ddf00ce022c747822f0d5e4bf474b94371cfe0544746843d1d26115c7b08e8082a3107c745806700aa377c0458e8f045e4bf43578e97286e39fc0188e9507ee1104a3a8330811700c4033841f01ce038406d8e9500aa377c04186312486) (q (ReplayFast.packedGroup 6 0x121a1bec5cd06810d8e5e98b8301930d141808383019256421a0c5f50b050cde7d58f6f02da38da198c3f90f461762194c365138102f62f880bc862731bc5cd42e38fbe1efc2cd42e1888a2e6216fc18f0a6d0b560e181f6859f05d45e042c382ea4992160c17310f50ade33985250d450abe96183ec852f070ca5040c791be031c098813513c5031e50b812f1895030626187970f321d6438683e3018e03040fb428f885e14f424e83e32896130a140c435080909fe08886e884d710ac9cc4267837201640db426580be016c0dd42558236065a128d2c307e1092e1b68c34848726947e0423da642315a11dca8b1bb508e61b28c28846f198caef91cd26f6203c0b39468846b4cd42c2422f8be609d4150422d888a189210ad2750d2908461e7840a840717342f7932700c64a920ffc1ff208e40441278e7483ff2304721825d1fcd07c6ac8937d070604849e8834283c317dc175863a839f18fc23f41cb806e009409f41bf97e22f8c2228bb8830f29dc55b41718a1a4f0a0adcdb30a22370a0abc1d927c5054e70194f282a34fcc2ad8acc82570bac1d540c98ce2022ea1d833c810f17dc22a406980e201a2042d12b02e1020e2fc858680e7141c9b04067952e44e202ac1df0a6900ce2f982750bd500c63288649067500ae07d80848033075c0da401381fa4aca007c05d1b39002662d8f32800b002418880131cfe0014b3f967a8013001400480052d0e00ac74380131cfe003c0438e7700aa377c73d816d003203ac10883571cf2461c01e80431cfa0a2c114402bad060012009d3b10009003e00293b7000a003cb418e86801f00140648012801351ec7414005a96e003c0028e7f0012004e94880871cee006407580d300aa377c121824922ba39f412c825d1d063a5408585a51d1e39ec745802b0fd900260438e7700aa377c8c78008800b021c73b80551bbe463c0028009801e3ffc0438e77003239ec0e180eb00aa377c03287b90d8a0202002c00f010e39dc00c80eb01aa01546ef806504a63a0c0858e8f1cf605b40e18fff0f7246d436291af23fa00c47448009000a465c11887e3002500c600c80eb00aa01ec6ef4013a60a3a2a007c0871cee006407580551bbe019474381cf1cf605b40078e7f062600ca007c0131d06003c74380551bbe456c73e80430032021c73b8e7b02da042c74781cf01d6019454b8e8129fe1b2482b4013803203ac02a8ddf00ca021c73b8e87039e004c8da871b0f721b140188e7f06261bca018c00f00aa377c01880431cfa082400c80d3048500c600780871cee3a1c0e780551bbe019400c80eb00261ee436280d32a2a019c73e4013801e3a1c0438e770032034c04a800300223a040188e7d041601cc00986c5230a020ca8a8e7e81070c4c11a40738032034c02a8ddf04a6090c73f4013803203ac02a8ddf0026020c11680788063003c0438e771d0e01546ef8259006239fc1898882806345dc007ce870062003c73f406780aa377c12c801901d601f2007c067001e000c18880871cee073c00c80eb00aa377c73d816d279a01ea033c31100ce006407580551bbe0194747810b1cf64bc4741406984124e32033c05502ae377a018c311010e39dc74381cf003203ac02a8ddf00ca00c4019c5b32572095c73e8e9500661ee48cb86c5000a01ea019c019010e39dc07580551bbe003c0a9857d22063a2436591fc8063021c73b80550e4d00660198e8b00ce006421f860f1d2500660198e8b00aa377c01880191cfe094c03380871cee073c743808300e63a5c0348e8f0c424e4c74082a91e82022c36286cd230a1cdc8dc82dd2576162c13e8e7d22ae0fd2045c0691d1e00cc74580551bbe00c400c8e7f04a6022ca13406780d23a3c03380331d1601cc01880191cfe0aa402a8ddf04a63d04009808302a23a040958e89008a022c45e86c5012e00448c28e8d046a10ec188939303fd04ae0198e8b077e00cc74583ed00d23a3c03380331d1601546ef8031003239fc1298f4108763a5c7468621012e0fc42c5812b1eb63a1a0a8c06700663a2c01880191cfe0aa402a8ddf04a63d040328203247e4f042c5872b26c63a340f08e968117011496e406980663a2c0a880691d1a3a5c0198e8b086e020c039815b01164e4c74085d7003239fc1018031055201546ef825329f246e20adc0691d1a025c0198e8b086e019c0398031003239fc15480551bbe094c7a0808302b648fc095921682b700cc74581518b163c52095c0670062006473f82a900aa377c1298f410026020c11d919881173a1c0e28e7a80d300cc79e406780663a2c74b842d083500ce74b80551bbe00c400c8e7f0552094c7a09038803300c47a080551bbe019401982a505820b1474b8e811d0e025400c8e8f084e18840348e8b05be019c74a8e7d0fa6022c2c586170c261a642eb8e931d1a15f41de91b31d11022e02a808b1bbd01a600c8e8f00660b047408e9701ce01546ef8069114216947449363037e3a32034ce97006200647478621058e01546ef8e950c72097c58d40678086096413f8201244601f200cc03305823a0474b80311e8201546ef80671d2a097c30f80191cfa1ccc03485d10bae1cd474686c91cc64bd47444019806200cc74b80671d2a187c02a8ddf04be0b1474380710026082400c88eb1d124bd43668737100639ea00cc2090062) (ReplayFast.packedGroup 6 0x208c40040cf8bde18d2038c5230aa101be00e8fef266e09c447c406daada057a014d60110150076414814d003a00a4067813f2cd601b4037850300e218ac2ab40cf80e2037c2a29473028a5124067834528990516a4280ce80df01bc49e84b3127101be00e8029028a01c406f406d80e251240678545068a00a400e868b0cde01bc0a2888900da233c445813316cd01be06780710d16192c0a68029003a140ca78813f2cd6525c2ab406d80e201bc0368029003a11dc2598be280e31514a2480cf068a0534038806f005200742638689105224e44618885127a23d40a28133029e52c22a2c95f019e295c037806d010a20a21dac3b507ad038628184ce81bf01bc0368df481bb166484340cf929e03740678029003a0d3447e40dd914a17e49638858819f513c4148bf1029a254c49e80e101ba306c067853729122162067c5030052007462589410a2e033c09f8544819f512407080df019e506434a83af010e18ba625c5030de6429c34a4c1b870651225f8c939097e133c037806d005200745f1c1451be92ec6285859e90b3216446147058e0a547a5c1c4b5223d2db611885bb2be92d4e9b2848692bf00a400e88fd828a58b2444c88912be2d4c47e4b6780e251cc7944b5380e201bc0a78f7300e201bc036814f1eb237fa5a5c4fd26c92d0e27f93509673093c7b64acda246131c32594f087c7108c1f14ab789aa060a559c4a51ee529ee2fd8c2e906720cc7c14a778cde1a3a52bc4c7029929061b99374946b096471e4a2780c244ba50dc12127020754ae04a19a7a2544a3ddc3bd0f76189a501c68b0c921612104c5630412160a448cc551122318a4f4c4fd0a0611d24f1cb9d26ae2e623a9c41500960ed41bb875307b1271e67389bf86ca30c24dec091012e3a9a276c4ed087a3e9a449c53f112526960e192ea87cf10c41f34983884e0ab4310861692f717f46c5474f8cba1d3a4a5c4210822111c50c80a8928f140c24d4499a19a126249ac65511f311cc238803a91bf0e8c8ca48c1896212ec59c48bd884e188422648b9a09e2c242c341cf8f0a073a450c65b2745226eb3a8a50856b576c1b282b48e27123c0a1456daa9e39ca139c5f30ada09cc2f3407d80fa1c4c0208004913309d4929471f8e3e4c049694895812647ea449c42101fa005490a489198ee145c62b488f8a1e14346a6488d87120d6a443d41b2636589a441d1ef068521ee0e381d11ec521ce84688d3205521a61b68a5690cb21cc002461fa176187c82f4847ad22318241fc04101ea05cc03c4835812a0a9c8da4823a05e358425b8a0e904303d40768eb2900340bc6a547ff8b9e53f2330c6610a1e1a7a3fcc4450c511e8e3d18c2c8fdf196c2de867e8fdb2a8c2de8a428fc72a9c2df8a428fb303cc3b147d387a6020a3d5c55b0b351e8e2de8aea8f2f05bc6f44147806e00940a3477f81da4f6a3b1c4110842464a3b0c761146a04c40978c508ec3286c4da813513d10a6e17c829a8ebf3c647108f62856b0db454342b1856a0ac4809475d950a07cc550415d82460572253c65d08ce143433e95c7094d1d3e32f865919811d361b28c2e8e930d9461346439516374a182c1c10c8507c618281f08583070416047478cc6577a39cc5c710411cce04a92ac8e5703dc8a647298bde23e235cc0350d711c9e12993b28e4310a4a3b45b38a0616ca38fc42325251c761468bb08e3703b4780471985d625ea389c03f206105ae0b588688e07127443246f7833620fa358c67b0d611bd62fb92c88de713fc99946ef8be24a92374c0911c7d1b9608293028dc701b482546df8bea29ea35cc0211a0d1ad60b58e1c8d6319646ee441b883659a2357c52b2af11aae1818db88d0b0efc1e484988cd335046ac85111a9d055e27881568c8703bc91b463f827e050c03093068c5b07248474619850642a217dc11905f518560e9869927d90946324865104a1184e162824888b70e9422d46118a024d82307c5f7258d18362e689468bdb09149e585630b0517ae8eb949c895317dca29402788be197425d86812a1a1fd43f987fd0f0a1e3c3db8027222e12a42348543009e070c0b3813701fa1bac92e421b847e086a2e1c089286a126a2d9c4c7092916ae2829377075916a6acf835c8b4f4e8433f45a58a0a155a26ec461227e13742d1c12d2a41167e28285508b3b19bc2e4868a8adf17e4b354531926a0ec2292c4b92ca9145633d84ce8a27140c9f844598b92251a22bd0cb06b5112e6cb84bf144d106e20d84b9097e34c220dca010962280a206cb6716da34d21face09209d0c4e1898ad887e308c40a7831887d72d741b68a5287d32a5c1e5c249058a0d6a1dec5bb28090d8e13c821a86272d741b18b75025a0db452983eb06fa0ef41f48ba707961cfc3a185b70b921e143e08ba3280a2e942f886952cd64b1c2808ba117362e7c189913e87d72e645ba864f0ca219242ae855f278a22e45d18ba5035e063c118869527e22e7c108856f174e0fe42dd903687d32d741b18b7505fe0df41de83cb0b922e8c118866906320d8c5ba89c5029e2e721e5cba706c62dd4a4694fd0d162eac5d2866f138a17f45ce89711746053c2dd8f94877b0d8c5ba837d174e2f4c5c183bd078a16121dec685077a4c3c5d543c580c2123c88a8144877b19942db85c90d122e8c118864307030dc41d6437f8be2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1a41e1856680d3007c0318c610cee16dc6988af71c2201a40928eb69c2319dc2d64af7823e5a3230fc5b727aa19dc191803913a63fdc6ee855d1fe64f54974966728fa1a4c9ea861f0aa516e657b85b915f50c8e01c8323139927562c285890c9e446217ac0e301a20bd21c5c38b13aa0ec2598c0d323e1273633d94e7163616f46b348c191822cc2191c55d003e16dc19185f909ce16044e68af91e4127362db855d064617e42c08ec70cf6132462d85b7064617e4785855d1fe6089c2738677003e00ec6308d312d1624d409281291df656441a8461fa5aa53a2191c67b09a2157433b801f0b6e0c8c30f91570b5a08fc8c08f210b021a4c24d461f8aba19dc00f85b727aa0f741ed8e10864719ec2ae86770b6e0c8c8e38e09272a16b411f822900c61bbc794912701ca057c30f937d06a1187e01c89d30cf60d9489384d102a60dac9be89c2864740bc33d84d1064600e430f83510b6e1574a7e86771d25187e2db94eb0b6e4f542ae91150cee3fdca1a94fd077e3c1c2d683df01ce0354072912700ba0bd40af8ebb02a62e644e889cd088a187a79ecb030b7e339a794d1571e0d3c862ae83dd1d213c1e1f694ea8647114401cc3230a2600e275bc4cf02a50cf618f92c0807300e433d81b31da624e201cc5f50b6e00e42db83230cf606cc7828eb7067a17d42b18a4d0abe19243288a5114362a4219ec5f50ac629343248651067a0d0c31a83a7057e0bc42278632807300e4012822913ed3c1698891570b6e157475b4f019dda3ea40ce8fd2949b293412240318ac60914018426f84de091277dc52d02a6288484142418cee09042d64eb78bea25949478582890b121432a4815aa5a00b2191c3230cf63b523c9c5d5053d0cee372863886573bec58143239d6e19ec0d985f50b6e2054195833b1e020c8c9958f410f253c062db85f51e0e3c0432786510c923cf47824f018b6e17d478589650b060f748178f3d1bea4cac894433b9d6e3c1c40a832b06763b4c2db8f290f2717d42c18e090f26057a19dc5f50b6e3c2c0a98f011e422592195c8150b6e17d47858eb71e0e19ec0d9934918b60cec79e81431bea4cac195831f0caa3d062b1855f05764df23c9d0410c650aee13d82bb0c690cee7698f412c7a1e4c7a0963d0b6e3adc2fa85830ca2192419d4f418b6e3adc2fa85811e5319443248f289e7b0e9c31a4f298ac60cee1c1833a9e43124434a4f018ca23c0278cc3dd1a0d0836328820c9e27395479981731f813c2e8e394350b113c1e4dd85bd14110cee19d824505ce0eaa782c34321ae0b9c31a4f018c920cf2106c20d0b053b4e2db949e867b0cfc769833c9dab06cc49c4ed38412598a75bc5f5003e16dc33b90c5262215740318eb7218a4c4403185b71da30f7c763c3bf29d53ade57c8e118b5a08fc748439b8cea0e6c7084eb386ca344a067c01f0b6e17bc0674ea7887218ca74bc8f909f53a5618083832b224df4893943b27ed14ce06880d50a652f1e0688bc69d27565c2d64e9197e234c2544c47d15112cc659684b516610e3e1c7839101d13a3e60d863281170c040454e8da482125250ec6590a1e44724eecc25096312c425f89dc8897112c25884b914393a2e1fb86f29d13077c07440278a22009a2d4c5a90685022e045835c9d0f0c041ae943b06853a1608c833e9d07318432a4e81991239fe1b28bf8905320a468f4e7d95b20dbc5214e7b954a39e61b68c2e9cef13448424e73888a349a09cc1670271399e39e95429c870dac5fc4bb18cd2143c28b8d428b574f9c2d5859e852f2ec4a4a404380860a5a45cc8b925e538fe521836d15d505362f786a50d521934324814d06b938f66168ba386d62e8a5a9c60f0a0e2d4a2f5c4b50bd538d61b58c329c5f0dac5ce4e2791ea2a12712c36d13b5388e53e836d17f1387e1b68c308c7f46a431f4e1d9c3a387c208840f1da1387e83484151da5387676a9079082641aa708c5270d4d382e61989db0972309a701c36d14f9378e1b68aa09bbf257ca624ddd86da290a6edc36b174d376654d836d1849374e75b8aa89b730db454c4d9d9b3a0db41b78b5c9b3b299c6cbc36b14a502de08180b68933121c528401d803a126249ac01d126923e600e88f8908f007442345ab803a16aa11ac01d0469362e00e91a0801f007400748eb803a23aa0cac01d032934c600e91369a0f007499a4d01803a3b1a660c01d254d323e00e907498ff00748484945803a251236bc01d0dad31de00e8d9c870f00741c34c6f803a56da630c01d2d21315e00e8c8e979700745e54c51803a4e4a625c01d2459306e00e929681d30074074403b803a00ea5f8c01d21992a7613a8a9c97c72aa41b68c3296cf4ca413a86510c924a8c1b081570d452b4e3e487bc953b05143514a57ab5232b24afc1350262276a4a9c18f2099253e1b28c2a928348f458c493d8c5e4ca22f5c50d0bd524e647a88fd95a62a1247ac36506d2299a467ccd906ca308a461cc2d06da2a8a45cd25f0b692296998854491173d547814889ab061e820a2d2a3028a5a9a067c0cf10b218ca442c01d0bde18cc06793d725ca179494b86490d49216600e867528564a5c3514829a2aa34d2411c50b2839200609a88b9000902e605c940b00b602f2322c64526cd18be00e92568c570db454e45458a461a8a0a6c1570bc905162b5891281bf) (ReplayFast.packedGroup 6 0x33da10cc1cf027a55d45fb41cf839e04f473f41cf827a2fdc00f823d0bf21a0c3fa87850cf601cc6468133039e0864241821d07a6221c2f6947c847b04f400f8ac917ee323434181330fea073c3c59631192104f609e88f511fa04f609e96a104790ca61b38328869f28c42228a14857b270c1b589d8847b27c409ec13d0cf60d3c4dc82bd099a08f4179852505ae145482a4525847a2b52266c13d047a4e6a15ec9b9027a19ec1a7823d05e6504415e84cd0cf62d6c16884cf20a913364dc823d15d20af61b58b870d7e2e2211ec5f92cd626e45c98b07003e04f4618865f0cfa1ff43db8525182219ec26682bd047914962928af497270d94583c9b90cf6133415e8cdc937326e40398bd2937304f433d834f1372141c00f865f0cfa1fec3e08b07077a2e4c60c936105e62d6ca2182d1182630840a7941d1c8e3de25c9c07314492c1e9b08ad4937326e460e4b0580e612624dcc36b00e62e4a292c1f306962bb209ec9391fd2149209dc13d0276341a292c499238619ec1a780730a4a2c141b281b309a626e46809503204e08c46164b058a4a19ec1a7807326222d5c12384d31ff6409c4dc824f049a3954908905493730d9457545258cf60d3c8e180730cbe14949f885010366134c6809503160e26e45824b07a04e08c46714525a62219ec00f834f00e6197c33e87f50f0a17d45ab82470a4a4fc42808d99192a26e42698ffb1e66409c1868231183126e64dc8ae92b662c1a64acb0519f633b411890228a4b01cc09695ad102a4fc4269850120f633b489f8cde857b19ec1a78525057a4e044b892c4910f325464c941b0bf6221c3fd82630d7a502414e4cf786d20d945314ced99da0fe467b4ddf92be377c5334e939ea639bc0b98fd49d170dac8b142bd8a4a25c4789419181da0af2017c02f032101be9fd806e917b03fc45e44a7896a129a30cc0ed0c31344e07e8d1283f303f40fc49bd8a024d3a39cc7391a011ae601b86b8865f024c4de415d865e0572681c065231925166818944907b0d64a8e41518c1205422f6d0c51d610af6025883c84ff0af42f6417782ee09fa708c0fb2a49004e0e380128a4310bc2904db78be6519a689c423252907e60e381f891bb4ffc46e4c8f8be2403263fce9f0dd106569ff8194989751bc6474b73a7fe31fa56bc36b16e5122e32a9209091639c256acad715a92e3e7598b8f1a251d063a0936a97d317f43a3446f82c225c423794f094ab0db452a4b6986de2da2527c3f70bb927be25d95f284430db41108a4e93a756841b69556939b064c74b48cd98960a2c4714191806e008463f8bcb04da064407447e38ab63d7a3d1c13313dd056e0ad850f1b6d185623088cc8b7b334425d8cbc871b10cc30a422186d6578a00fc01f139a007c3d1822115920e32110c01f139a274c00f87e31fd21e8cb17801f0cf606cc9f8850117d23f5c2de801f04422c64589855b2bd52fa61b28ce313c70baca2a438d803e0e323c9c79305391f8e00f87e293a7007c4e68d9d0fdb3fa424347e38f460e361b687ec844300c458085bd194d007e00f838d00e608821c6c939044216dca4f89d306da1f8a110d31517d2272ca85801f0cf608846ce89e3095a382c2cf836b071a142c5d58ba5174e2024b0149e3803e08846ce865f0d021fd44e9838d8f3e1cec17f836b071a2eac5d289e328b62e7a6eed6030bba142c7454be9806208845f449cb890e36722dfc50326c10e3628185b7025a04f4187821d27aa272c1ed85a50aa254b4778843926d214da19dc29506750e2e08285d484130824114422180624c4486285b70bea0e3200fc01f1bba157400f838b0b6e274c7f9821d006238442df8b010cbe08844dd4e118aba3fcc10e8cab0cbe08845064ddd9a7616fc587438b803e0e2a5f4cbe919552bde8ef8c68824b19ecb4a401f824a19ec00f8d011da90e3631a915b019d04967698f04819f18cc95885ae80730c8c5754031807219d4018838d0be2033c09289cc9397007c2db848f027608d21c6c031007219d44e585f9024a0e344e649cb807219d41c689cd0b6e15742d691271a3904962ae8124871b00e42fa838c890b15dc2424883a876476a195c05b00be06f2018c031139a00e41c9832a90b315742d6432ba80200e2018c0390cea00c4195806307330c04960438d803e16dc31988590c6900c601c9509072600c21a0c105053d00c600f80391a0216dc4b283990cf600c2195c01f0072340419587a280630d44018432b80720d0400f80391a020d9419543418b6e17d400f8d010682158c5268651190219d41c69417222a220a2dcc9cb0b710e661cc942a8c3f0f6c7904221826612fc10c406986024dfa01cc039139a00e403482210bf20e2e4e983230b7e376a191c36b15b108862ae8677024b007c2db8af90b0216b411f8f2080d300e44e680690b7e00e409285f9186216fc01c8d3b141a35d45d384bf026619641108218824b00e403485bf186216dc2ae803900d216fc69d8a0d1aea12fc0998659024901a601c80691399086634087f50f0a1cecace830e824b1a043fa87850b020f4c24140698c3e00e433d89d300d20d4409286931bba08648f6937c824b187c2ae85b70b02018c9a4856707bd01a601c89d30c3e157419185b700d216042fc8ddd06ca382479e9395075a0e2c97440699376187c8e3855d0cf6)) (q (ReplayFast.packedGroup 6 0x2b9c2df8b571b4e291c0f6c6f525c212020d5cdbd035607b4533448185d64c4420ec2470cf62ae20f6c1ab15d633b46d381a3035612c432f867d0fea1e140f685f5083a0f4c2c38649261d107688b8c2683db33b46d381a3035616fc5ab84b12622091c2fa867b03da0bac37a92e1157107b632f867d0ff61f04617867b016e07b41948b6883db31145b88c7d014608c41a68ebc83cf0e2456241ab9b4e16fc0d1836d26222d5c123867b1b2e0bac37a90d91572290a0d1c1ab06da068c61841ab954e068e71181a306da16fc0d58a9a83cb19ec2fe834d120906ae0d1865f06d60db40d58a530bf2576454f95b3135d06ae32f81a303ca0db42df8a45155a06ac8ac41e583460db454c81a319da197c33f836d05fe1fcc39e89810ffa1edc3fd86bd1b4e0e7c0f288490e3212ec11687f90696547c2928433055a03ec0f38e8a83cb068c32f836d1b3a06ae676867f0fea1dc42fc8bb3088a2a820d1cced0cbe19fc3fd86bd1b7a369c1cf8c2f1b82068c0f28c8d035629a45388a73088a590c25d911d104629e20d5cdbd185e33b46d3839f0cbe19fc6e081a303ca3234676867f0b7e0dbc33d9537185a15740d583d301062d720d5c7fd0f6e1fd43c287710906069c0d581ed187a42ac2a341ed94d610720f2cc2f0ffa1edc3fd86bd10f221f451e871915da0dbc25d822d0ff20d2c2ff860103da07948b141a38346299c1b7867b1a1e17e45ae41a39b82197c53383d31b7a308c676867f06de1fd4617879f0f0a2d742fc95d918521184b2281a3090137062df8c249b7b02f45998d9c96cb30dc8ef8c3a94df2d941b78a6e9b5f0d34a1a8b36948f578c5ac4719948e2bd22dfc67b1b4e36742df8719152e1bd486c8e3f05d62ae22dfcdaf1c0636bc6dc8ced0cbe19fc3fa87711b3a17e46d78e3f0b7e378c1b68aa7088a2ece33d8bb29b5f2fe42df8e3f1b4e3674676867b0cbe19fc3fa87711b5e308c2fc8ced0cf630c45358bb3a2f60b1c5d94db7817a12349b24bb385460a7405090d9152e10745d988969b5f1bd438c82eb21b22a5c55cc34d166d291e1b68a46829b0e240a64a6ba15630aa298c34d0a6116fe2df8d9c94ab17c49b649c1935212fc4d5ca5514d526a64d5836d06d626a24d5c9c106de26aa4dbc9b714f23ebc55c4da7827a02f45288b339b6e01741174b2383b203a21b1c30706c52c8659091df16451f5e3eb83f72689176e87493448b37190c2ed8cb91b4e166c5994d15941a12fc69d43638c5e0d8a686d3450be233ec31b8edd285916162c294a70b0d33f672a8ffb049e0964813945920a933ee871934499ef58541d3835a99db16dca7e801e853717c42af8b8881b3027404c80cd01b20a6a64cc0d11f8d30867ef8e39049a392245cc56511712a761688288934b09d46108a9c855341548388fc120da41ec8138ed71f060aa4035842913492cbe3c287b30e092cb65968b33164248645974c958bde18da648c3f915a7503456983bc991b42d4aaa83bc939327245d040b7816e50fc31b4c8b8216114a62fc5b70dde007a5c4cb890b0d311e1f983d098431924b534c1d800a37840b48e989833477c6bd4baf90ca3c7a5c4d209297d2b167c286a886730ce41ae49fb971227ec0f98ac4952b477c5d749fb93f62e2454a40e381c609ec4714a339ade34b41fc8d5683b7076c1ae49f386b6238c1ce497b92f636224daca3313691d7e3af89f31bf1304678a8632980b4694923844f0c752fde2698c5b21252f4e0d289b49763063c2808471080613e25c9c0e72b7d190e321957f2b090f46325864907a1190e6d8956b1b5d056e0ad864294ff13d427d869314fd2e260f581e91a2928ce51981ef13f50bde07180d105ed2d6e0a78f929517587c27a415b82b6372c2868dbc8c87056c6eb423b951608ec321850d1b812cfe2fa858682a319941188150960f155c2a8810b25422b5e21c8454952723d45a8475f8ebe05cc0b68f02951f38ec7228f3a946b124c349858693f335cc69684451ac127ce7108e0c80cf4d140338ea2910f28344ff8445140d0ce6a1d83388c5f2a5c25145ed910e17b22c7c62f0b1e164483b462fa042163481645e98bce17a404f862e93df453c9c883ae8b4316847268e2d04a63fc22d0d019146a3f8a142cfdd1d7a0a1480944e989d21952157c5a1055d27ae145956e911f4b0c87f82ae8cd32ec4334888f1ac52786020803f0009221ea77888693b303d40fd49b9887215424b5c10b25a123f625290768d4f25ac72386a691eb2cac1fc8b3e910f56046ba47e58fca18a23c5c23f25dd1afe83b902d0b22423219fd663067d17b6a768d7085c70b8c11641cf88d6073c1e084f8803b0074a35407189fa01c2292c445045a0d2ca8f8629130e0ab40e3917c803b089c00e451585fe5202266d0d91c6d12d673387f28653156c304859a857b27bc62384b51891006e00d802a847b0d844718254839f11ac9ae8204827b04f40e78329057904f609e84b9039e19ec5ce836b1c15073e49c813d039e08f42b783651916278211ec13d039e17e4b3584c1129d073e09e807313e504f609e8c05027a073c3a689f8839f08f40e7813d1cf22a4a11ec13d0e99073e09e8c2f06ca04f4547813d185e17e432f807319fa56cca298d0c827b04f40e789eb06ca275a0e7c1cf027a086662f8ad717ed073e10c81cf027a) (q (ReplayFast.packedGroup 6 0x19fc3fa879f08f2278c59a8b4f16522cf42308c7488f3068c00d81e506c6119433d81b3166a2d3c5aa8b29167a58cc5a3446589ba0a5a231c5f90a0236d40c789170106289c0e783df078625121b1d675052f07940d18297090d0c5ea9b8316852f0a5c23143178fea1e1493c8b6503da0bca14bc21f19da197c33d81a303ce079433f80bd07a6157ca37801b06c60c5c14b890f06d62bec57681ed15e90c5e28383dd07b631bc01d848f17290a5e3fa878516420a5c571836b03da2b7a14bc7f50f0a49e40f68afa843f068c2f8945283cb068c2588297095a07942fc8317027a36d410f4317862e079633d8221027a583411084b1003633b409e846515c6595c0f28ae488cb30bc57f81e515f5118e00d8ad4852f068c2829361052d0c5eb3681a2852f088409e85ff044204f400d829708ca2b9400d8221027a0a5c2328ced11e2595a14bc297044212c418b95170962088414b831706d62edc4e88bd917d62e445e7431798d231046428c2f13ce2e4462e429783460a5c110966b19da197c33e801b08c611e417f87f30e7a43540c7951926d24f7c2858e4b06d60d7c1b883170d3e57ba23cc13d08cb33b461788f115fd118e0d1966b0962006c6768afb031e54649b493df0a16392c1b5835f2aee2fca14bc1a3044204f42588ced0cbe19f43fa879f0f0a141400d829708c611941b5850515c223c45ee8bbb0b462f22232cc2f0b7e151c47885a31889118e43c836b18d2310462785a3185d0a5e0d184f7044317c4b3581a28037006c0d1829704420f5603984868443068c14b813d00361bd411082ff0cbe33b433d834d075a0ec42d58371095a19f41b580730fe625ac39e9419062e142ca4a960d2bdd0a5e00d82210cbe068c05e83d30fae0a5c9f4836b19aa0c3e5d081ed17310a5e0d186f5003608841b58073174d006e0d182970bf259ac8cd801a843f167c56b85a480370a5c30a813d0e0a020c324930f052e1c14041855d0ab21fb4676865f0cfa1fec3e087f50f9218542fc86f50036166c32182631586169a00dcced0cbe19f43fa822105fe0a5c38280830ab21fa42ae85f90a6218540d187ed2cd61184411801b1b0632346c0401b88ca118c32f82ff19da19f43f9873d13021ff43db87fb0d7a1fd43c287710e7619ec24183d508f20c3c10f834b0ff208b4a8f931d038e261c00d48239b8a32346e1448389060c341a68ff88e0b1fb40d182970bf233b432f867d2cd61fd43b886f510920f4c2988ced0cbe19f43fa8785222e477c6be83d319da197c33e87f50f0a477c41187ed0a62068c14b85f92cd61ff43db884d0ce61c146a7484d84420f4c67685310346185409e82970bf23664b3587ed073e1bd40cc867b0b9e139c123884c90471fb429881a30c2a0a5c2fc865f2cd61bd4411484d8cbe19f43fd87c10fea1e147d7848323be21346c083bd1b05213632f82ff0cfa1fcc39e89810ffa1edc3fd86bd061a401c7f28097046214946e1482399da19f43fa87710bf2208c424cd1f10522eca411c3d319da19f43fa87c90f0a17e423e91df0c82208c6c18d872ca24ce48e7482387a633b433e87f50f0a477c3b885f9176657e46a747ed8346185409e82970bf20884298966b0dea33b432f867d0fea0bfc41183d301061564324855d0fd24c3c676865f0cfa1fec3e0884908c236c43f68d7a909337446e683291b91208e676865f0cfa1fd43cf8785104621246d68da11b360fe48648d9290933ebc8ef8a2c904730646c247ed9b42366c8aa8a1c8c2b59d414b4531852e137630881a2852f08841b587ed0346121c09e84dd095a169422184f70b3e27d4285867b0dea58349f382210cbe33b433f87f50fe61e7c39e8531104645ec16383af06e20e14aa18297109a38ac5dd83f917dd14c65f58bb7178a18545ec44dd8cf6068c37a87ed027a121cb0684f70a0a088432f8ced0cfa0dac3fa87fb0f0a1e7c35e8879104621240d1813d0a0a33b433d84dd0a165064221853090f32fac5db8bc50b462f62424cbc903ca2f0a411cbd703ca2f723f6c1a30dea1f5c05e83d30be20884676882328a61fb2411c36b121d1fb632f867d06d61fd43c287ed104607b454a8bac90472f148ef8bd88fdb2f545df47d78be259aa37ac1a30cf61bd4b3a841d02791c66a2a81b28deb068c33d87ed0c0317d405e81e728a63432258cfe903450bce57b8c4e84430bcc110813d19da12c42ffc67b2c1912c609e84b1185d16fe62788f118a5168eb2285a3227d151e63488f118d912c6618848191e230d2179c1a3044204f433d82f3083b278c0d942f384421fb40d14221883a088433d96750c5e02f41798dae883b19ec11083490be2068c963867b0abe02f42f885e507824c44a7e86df13ba015c2678cfc844302f41e985f10cbe068c33d966b0442079c9638c4f186e31240f693e8844317c40d1966b0cf611dca9b867b034611dc0f385f12cd602f41e9865f19da19f43fa878523be514c6348b6518c607b63fa87710fad079e2af80bd0be206cca2981e70bc906ae9cf96428347068c2df81ab16ae369c11086f525c207b49888da7083a29120f6c36d03d91076175841c844316fc0d589aa83db068c2df81ab16ae369c57781ed135506ae24085bf0356068c9888b57048e369c33d822105d61bd4970836d157228fa110c48103560882240c1ab0346) (ReplayFast.packedGroup 6 0xc0e1b68a8285f30d3409542f394de0db452c8a6e85d300dc0cb42c58aca34c206cc0d92b190a865b1836f14d9073e27f81ce843715a410d422f85720e3210fc0fd22c9085606b89cc83e313fc31f935281b30dac1b68a60813b0d341d5408384920b141d54069880200b200dc67b003600d403481250aba020c98880d9013a51b41ed8c610cee15741a8878b0c3d0276034855d024a020c2fc911507a6006c33b9311006a33b433d830127164b04245845d00ba08bc15082a304da0b1c17c80d1013a413410a821f18b607c210fc3010cee15745c441f18d061fd43c289531511027622e867706024b0404e805d07a6087c4de8da525d205fc0f8421f8d061fd43c28a8881170e4c04541e5906211ac98386ab0c3d04ee418846b1a61049601a931480d3006c03480350cf603fe1a881e480d3087c01a806902762c1401a813b024a00d433d813b00d206cc10f84990bf2343c33d813b006a01a40d9821f09320ba432480fe85d319ec09d803519da1a0c3fd86bd0fea1e1400d830100d206cc24c86110bf20f4c96080af05460b1c17485ed0c4d0ba6179829b86ca339a09dc13b00d214149b08ced006a0a6c00d86b10cfe0c041748b9685df03cc4a542e98fe643543fa87c916c24dfc5c7429b8fae01a214bc1691eb908d64dc8556843f01a433d81b30ffd079e268930683cb19d41c98a191a3901a6034813bac6a006a034c6b1006a006c676813b0cfe1fd43f987c921aa2154aaf806913a504ee05e8b33006a2942065c64f0276462201ac01b2a1200d4256867b052e032c0d981e503ce01cc62d41e7806a12b414b80cb0cf606cc10f81e58b4a07942cf40cb806a40bc6ce85f926da00d414b8d9d05d60b1c0658ced013b3454b328b77089500d600d9509006a0274039803503ce087e065848683cf00d404e850726c2006c01a82970cf606ccb0b896b283256440c494450a6d027633d80350366006c0658297013a17e4687856f07a60b1c676830107064df4ac894450e3a05fc64381e7271611740f8c6830fea1e143cf847d03e220a4a7b41f19b5a35ec86d8d9a83cf11442fc8d0f05d2023413e85cf13ee00f42698bf71cde3bbc8608fd5215e42e415c806501f207143b1409d8036027433b80cb07064df4ac891271105027633d80350366032c14b801b27a6173c0f3961526f900d614b801b006a15740f882e901064c0c04e9509046902762fc82a1013a1574041946d043d08d60f880350aba020c14b83d3003619dc98880cb19da0c0432a845d058e1a0c3fa878508fa34ec11a836d136e594455a42358b7e30ba0f8c03501963a5400d41e582162b5a01ac297003619ec0f280350bf20bac1748d0f0b9e4c0c1ee8ff30542192404e81f11a0d00d6065801b006a0c041c1937d224e0ce201ac297242233b411a867b0036173c14b80cb0602564467b943b004600d409f875f135108d614b81e50196006c2fa94710d2a0bbc37882e726fa564460b959f091a12446fa89a883cb0a5c00d867b046a17e417581e50b9e26747f986510c920e0cac88a1b068508d614b80cb003619ec9be96152c7a158c2c2421f87b609c4748421b8606086a0f3c023006a58f411a41e58b9e343c02e89f68197032c81780bd03ca0f6ca37801b07ba157c2f881e71a62122434a41e78196006ca7e867b017a07942e7855f07ba087c2f881e7052e1794a1680e528c2128c05e92db07b60f74a84852d0be20e7c18883830d2a564413c88dd1b6e12440cb810d1bea28847a88fd31dda3e3c73681a523b90a5ea43801a843f02f40f283db28de006c1ee8c6108d64e2c27f94fd0cf607b69f885ce83cb59d42f8869500360794a7e85c7017a032c0f6850107060ebcb0b942d268907b633b855f0a120c04274959083cb17c434a80cb0cf653f42e786010a12006c0d1d59109d64d12065ca550be2576400d80cb0cf60c0405e94fd0b9e445433b829a8197006c05e867b222a17c49b295d919f6564493a81d9099e155200dc1a3019601cc0d181e5027a032c33d8ac9003633b4b0681ed027907960d180cb0be24b1a065c1e5061e0a5c065813d0cf60e2435286490ce603fe2e78ff28197006c10f867b1b1e006c0f2821f061e068c09e829708c60c5c2fc839f033233b434187f50ff61fcc3fe87850f921af486a87b706c610745bb96032ac617f416382ab03a64cbc312829d06f603fc21282630e96177406588f707f2240a20eccd1197a302c65b8919122a3324431852486c730bc4858cb9121a32c45248cc3199656cc29243179976334c6598ccd19ae58cc662430f8346079409e867b083a0a5e0f281a3090e087e0d1850526c2079409e867b2c1a0794258813d003633b40f6c1ed043e0dac61788f11815087e5bd88f117010796b3a821f03ca068c33d860129fa18bc2e782218abe176cad341e5803602f41e982210cf6068c30081ed19da0794676801b017a0f4c110821f0cf6068c30081ed23aa19ec18b836b061d07b6603836b16f907962de8cd1196e07b4341401b83460a5c2fc92c70036079414b8363027a119432f8ced08f2120c1c49455058e1a9432487d30cfe1fec35e87f50f3e1e1431485a709ba17ec35486a50a1623043398b3b1659120e00d81e506c6119424144dd968a11145934483961e2c7c58a8b4d162511e6676865f00360a5c1b1813d08ca)))) (q (q (ReplayFast.packedGroup 6 0x34ec553850726be35b42f6855b0e8e191c6af84672bb23552178cc310aba0bc42418dda85e330c4178837f8bf2376a194c55d0b9219bc2d6951501ce0fb4a9d42f18cde17242ae86b7065254ea16cc5ed03fd07860f08c30859b01cc1bf41e1a2e20a6a067cc2706ca33740f080cf2a123282067c36519ba07841c480cf2276352a067c36b173a59d46a382cd1a92033c6a28c8d16210b3671782cd0b9a07841b28cdd07120c4417c42cd86ca3374a4f8e2e83c318ac1b28cdd059a17d40678d450366514c30685cd194238bc0f08b1127ea08c496394d90ad210342658669207d0b36717862b0ade18ac3088d411a9a35246a18d212b3259d46a3422b827a3c6c45042138b9a17d427385cd0ce2293474342098cee187c1cc40cf819e592c33c8b9c819f2c446138213218a17d42e3931100c659cca4f8209019d084e3a48cdd1a92351c109822b058e0b4416c82cd173a0bc41b18d4b096a542c6a644b58bfa1d1422cc371075d100e037866886c717e42ae866f2a76172424186b7065316b4a8a80e726090bc666e893f12760c44a848d4d0bfa11646a591d50e8a556c3fd81d30d7a23fc312422b8e9233746a38d49045654246a6828108b2352a115c74919ba351c6a4822b2a1635341408d4b04c319bc2ae91d2845732841098d49184e08ac54b82611a9a19cc76786a51a960dc425a90b484c30bfc6a385fd05020bc43138d4b06e21f7c391835b06d609843288b9d043a120a109c74919ba35246a38c270b6e007c6a593f9068a19bc2ae8ecf194216b46a682ff04562a5c178837106b6084c4f742f18cca1d0418a4281803e2dda0b2c3ab0b9a059400d8643186505960b283ab0b9a06cc2e385b7013e15f41408c33186a2bac61691d50ff61f046ce8227044a184c12283630602315c1788bf908060ca4617469f844e0652140c3ab0b9a0a04321c165036618561b68aa885030eac0b285cd03660a046ce8613875615f40b285cd0366171c2fa8225048a576430a943d02550a060b283ab0b6e171c14087fb0f8215f42e681b3013e0db45518a4315563674113822506c609141808c5705e229f4201832915490d8e1ae932529b600b2178c12b075605942e681b30c2a50f2140c67f23aa196c6b5423b825605941d585cd036608ec309943c847704ac3f382810816244c20280e501aa039c0b283ab0b9a06cc05c85f5003602f4046943d2b3e09540cb911526da08ec31b82f10d2a123406f836302ea3bb45e98fd2825705941d585cd036604ac6ce434d83663672095c3ab0b9a0d34321812b0d0b59d409e467d8516128a321c3ab02ca17340d98dd3075605942e385cd26560d246568d77163a33a45208d688c2b15cc3098615006e59d4a98802c8c2b4ca42054613a2ae3824a8d8404875717d430995a50c2a0eac205463f844e089401d462993c201ea30ac61509d64fc230ac5f50c52160c30a86298bea5694327855f2a5a29fa11bcc0117fa2ffc11b89d68c2b17d4ad2896500c62f2a309c5f50a4e10d4377942d0abe46449ad4601a066127c7b8420f8caa083c09388ea8a4f57447318d1083cf03d404041658bea1804354843d02ca1bbc3198635285a14ac62541658c021a9433684a3280219d486586a90c9a157c2fa86130c2a082c8f681e70c6e0a2c70491570452080ca98891300be29d4887852b0a46132462d834902ca24cc78988331359079e30084a30c2a15f42af86130d4a19b4a00867521961aa421e864b0c6218a41a481e70a9a152c293849302c6106c46c46298d5205342a585232922455c48941e7a08214bc0f384c918b6058c46c46158c02157c35485f50b0e21449b246138bea184c2c3915325b618da309c6e1248e18da300c02d13ea138c9f845ffa18a4d8a2f7c06b012e10a48da41e981f60a1c92781e905b5120e2e48ff28407080c2ff8fe9090e17bc24181b30ae64fc41c485e50a02455c14084051dba3252241d63104063fa424381b3268a120c35445ff9fd2080c105848716a61bbc88a88eb110a06ca101c5f50b9a412496386ef04062fd22edc38928c916fe1b68a8080674d1c3288032846f12bc288845f046d0a66934829921cd0dde20a90ed06ed16f6210840f2345005e3768759094a10bc00b94b88b4f011403d8d9f01ea3eb22a3c5470b4e16f41268c21094237fa2dece29094237f22d3cfdf04b2094c97341759bea3aa42d386b502ea37ea2d3cea90f2e37aa2cdc59b1efa3dfc74d933b1ef5168e8059061049a40fa2cdc16f0b35151e2a384a11ece2ce4700459b9f763abc7db933b1f71161607392248ad33264b0e4565a7d610122acc6f10212155a071c0e3032e2a422a3cc211fd914de309913a8a631d740f581e919c114960e5813f18c23a1227bd021085e40a210dc271043509162fc93d1048a2634069879289d34f44b31835a89bb00c411d44db8bfa34a2258c5f90ac608942c3448b8c9e51b45f844898a1a136a241c7e7122511e6338950e88cb121c06c44638cee43142e3931110b2018c491444b88d629d4ab2441d8a220f72200c2512cb216021eec54326e25622065cf1901950f6e585836914950eae2f78632871b001443282871e590dee0e5868486c7505c11d8f5086874fac205433986020e4c992402f871e00ba045c67501150c5e3fe87b70ff61af43fa8771263a1492187c21d2b55) (ReplayFast.packedGroup 6 0x52e06a800d018a40ac96a901f015240940758415029640540838e3703c640b4213834c83c73eac3bd87790d921b4c3bf86f482970034054902501aa031481582c70c4618e401a40c5855e4a02006c0a9204a40a4006853f1f550036814800d204203140a58ebc83a301d40688376829701ac0549025084a03ac81681d1202a041c7d58e3703c6408c1dc8411088e224c3bd877902961d9c1bf41e3a05a074480a81071c6e3eac03580a9204a03442f181e3100e1dec1bbc6c90bc1078e0e890151f56071c0838e370152409421280eb01aa18143038377203e052c3d4851f09aa50b20a5c0d1235e1b240a5871b03c63dba2f1cfab012202a481280d100261b142f141d1812201ac0549025084a03ac15688bd0eee1ee444a81d10e0903160069021018a40a2391ce37166e4f1c7ee40c582064054054902507fa3eac0808e3700d602a4812842501d61ddc3b18744801b00343b59029001a031471b81070eb9031606280eb1f561c8c7918173034a1e2e93d871a8e4702a4812842501d603543bf86cf0f021c8a3bfc07501a21c6c83383368ed73af43b1c1030ebb40543a5c2ad2059003605490252052003475e8101020640541fe8e3700ca3eac0549025084a03ac3bb87458e9222543a283368e9301943bd87770d92004c001807a8e47111c20a8722801b00347d54747912a1d16a1d8f9e87fb22f4816400d812202a48129029084a034c3a2875100260194000800d1c6e041c80a925f2046104417783fd04fa0a1c14185d11fba4c7c8094745815240940758777088e10443a0d25f20451cc698290208e4f3c8c08490228e474c1480f4617834a45fc8f2443180ae03c42089023078210c41ef848f1e4503c607891c71fb910c69d5857d1fb907a624783bf1ce1064692c8f9e821306640ce8f9f0236531a054d02d021238dc0828ebd007e3eac0758727205202a403d810b866e05cc8398f228153064481084310e4e40a40859015055a042471b8065020a3af40488fab01d61b1405487b903823e7a0c8c191204e1c9c814854d03d2407c0859015055a042471b8065020a3af401f8fab01aa0344940872307da3f6c92f8bc70b160ecc26a90230d2e10b420991ad07f63e7c3b5876d01521eb436c877f0c2e0b4497647279f56071c0828ebd021238dc219810b202a0194a1486c901a2178a391c10901aa034494683368bc738dc7d585e18e3607d619b81e382e61cc20c8c10b202a0ab40848e3700ca041475e803f01223eac07586db0d8a06448148433038e1ee20c8c0eb021604240828ebd1f5607a480f8e37007e1b6c0f186cb0e1e1b1c36986c902f2019480a80d501a602a47cf819d0382064430c80a503ea50a4811901304fa0e8c21884ed263e407481083530bc617841e391010b0102a636386d30d8a07a480f810b202a0ab40848e3700ca041475e803f01223eac07587231c221ee480e81c31ede02a420990231076066430c8726815302a4141872786ae404a391c431085a4084396902283c71b3439b86c70da61b2480a82ad1c6e019459b8fdd275603c492782871e46104c0cc819d05b6408c7cf81e3023650a4a988433205107a695890210862042c80a82ad021238dc03281051d7a00fc0488fab01d6034439194290d9207a43938d03107e0cdc398d0671e451c9e2be872683d3024471b80650f721cc436e86d3007e405459b8fdd03d2340a391cfab0e3b07040e187059f3e50ec7b746f5a9523c8a360cfab1c6e0cdc0b991791e451ad6b1e84b08d6319c42e695008d570db452546478b9a06ca321c263149d18ae136829e8c27198c2fe958a8c1b03d493345a18a1610ac8564569a11623f47c345479b72308a272c4e514ce257c61244e59bbe2a6c0978a0089a7151c2d044b58a22479c3a34489876e104c13595e5014d11e621c8e88889312dc85f43ad88ce12221c6c38d175d0e6604a929e86ff182c1fe434d8c3a1122004c4d30011068e0d19509282603241a6432b9c4a26ba0d1c1a326590b1619582288347068c1c1959128261a4c06482c52cd64b1c0d783af2c2e4eec1bf801b22ae3bfa1bfc9f918b6134c7a78a2f1a790b16ac8941307060dfc0cb802106023b348688037058a382406487fe86ff0bd41d742f189ca14b214dc3f7268a30ba01ac03503c235cc00f82f1186100d64e3829b1aea07846188e1f154e35cc695803506fe32ac32f83890cfe1fd41b5879f174e59d4308809d1ada27ac6aa888d06be0fe441e437f853654246ba429b9862387c553829b06fe59aa14dcc3105e2357c69589bf19ce07846b991d50fea1cec14d8e1f154e35b42438225044e0eb46aa850107310eb68ea87f50f921e7c28783f9292a503c99f83710c8205fcae2835e873330c410e8e1f154e25340c788f9288a4cdc9b39681195610f4ad58387025a0d7c8f681ba85e359d46ed429b83c2006c6b941e1941a30c40f080c90535078617881e106da2a9c166c2cd258d078665581e11aea0bc46af8d3b13ca033a178c3991a760bc406781e11aea0eb465580c9138d0eb617f814f12d21cfc89e934d06e20eb4673439985e211e4263850308de156404242f185e20d144e342f1819e30c46ed8cab141a053c1788d6703c235d43328c3105fe0e6418c823116350e662fc8a0d05e2359c0f08d751956199461882ff0e7e1b044b4881106da)) (q (ReplayFast.packedGroup 6 0xd4c7cf901d01260e8c7b2400f8002003c75e4001800e40a47d580a9204a14fc21280eb012203c422387790eee1df4369870f00da07e40538001009200fc0098fdd1c6e491c80a82c9015501b60838f231f5601b40688199033a0312078c0a9204a1054078901e820f02a4812800720523eac29f842501d6011c0d28127203e03c4afd80a681e301b4054902501aa1044a16902280db135403680f11f3e041c75e819d1f55041e003800d09aa03c41028f9f00da06647d5819b1e46047470a40f1815240940039029084a00340688355203a0d6418081d3202603c475e8101020638dc80a8fab0e6614fc1d1870f0d822762078c00d06aa40741ac9013000e40a40e980a9204a109407580f1202a041c7d58e3700ca0744a7f40f1801a01b40cc8359202602541aa901d0562001c81481d3058e0a0c08b8e3701e23eaa08bc0a9204a001c8148425001a1944326865301d601d4032803f13361f648c98b3720461054107901e80db3eac0078ebd015240940039029084a003407580d10a7e071c08b901d00da3dbc093901f02b214743d487af233a1c448f281f71e46022419b4159800e40a406a84a50e61049e20a95fb13bd045e0039029038e02a4812853f001a03ac068811703ee07e41d19015020e0cdc091815e822f001c81481c70152409429f84250e121e9c28f8699205904260359020801f02a481280072052109400680eb01a204040818e37202a3eac032800f00da40741d182ab03f21d1c384406d82464482007c0a9204a001c8148fab0a7e040c80a810101d63dbc19b82d50e221e041fe4007801a02a481280eb1f56085c003901f00da38dc15785a7008a1b1436386cb0dfa1b4c38781271f3e003c4ef91c103ee3af429c81031932405426a83a30306407408b81a8801f042475e8fab024e3e7c0cd8f2300b2003408e800f027d049e003901f015201b41578e370b4e1b143a8800f001a40940688127032e54c41034109800e407c054806d055e38dc2d386c50ea2003c7d5800d204a03440ce81091f3e408c093819709aa52aa036c00f1f5600340808ebd00da03c60d28f2300a6442a007c007203e02a48128199001e03c47cf8199000e407c0068fab042e02a481280eb1c6e0abc2d38045255e1b1436591c11d7a1bf4387810303ee405429c83a31932407426a815d0306045c7b740f18332001c80f800d1f56085c328864d0ca602a481280eb01e238dc15780650b4e4abc3648ebd0206056480a945d0e5a404c8118421106903c60cc806d800e407c0549025001f041c08090151d7a10540784007801a3eac10b80a9204a03ac0078e37020e040402b90151d7a0244003902725aa4084035842300da05bc0448f23036a011c0f180a50da21d2c3dc416f9f56003c71b805702023af4003902700da4b540839015001a194432680a9204a05bc0ae83551ede3e7c0c08431205616c42c78aa282df40547d5901d075248a2036c199033a06947cf8f23091e5512003c00f1c6e040475e8107202a00347d582170152409407580d10a8201b40ce81091f3e408c0f1842105de0d6400080072986404a036c06d001e38dc0808ebd001a3eac10b80a9204a2f043888781050e05bc1df83c12042408c2088d12850f02a4812806d1f56003410b8bc10e161b4c2a0800f1c6e040475e8107202a03ac94380a7050e10441e09022842f07140e1901d035305747b7416f82023af4006864d0ca6033402480471fba3c8c08e86e280db3eac00686510c9a03440b7806d1edd04260d2810882170b047cf400f9f560d347b781c300ea0abc032800d0152409407592d52042108c0858103202a06a436488352026085c1bb80970126408c7cf8127001d0dde00680751f564b54810810b02064054032834d1ede070c0549025084603ac15781a90d9220d4809837706a640720d4c075015206a4812437780ea3eac96a90210216040c80a80a9204a108c15780651c221b140d4c7230afa06a21a6c00d024647ba157c00d0ca21934068806d066d0a1e00680cd050e3f740318c56840f135410341e3801a194432686530506078a103d4ab2045078ea2e9012835338dc38d81e71d7a040c46b41858d9e1e042de87408213042479140f193be1b643c091ab2059031612a8f9e801b078c75e800d018a407c0549025082a041c80a902d23561de436980f0818b50d4006c1e3018a40840068fab02173af471b803f0152409421180eb03a2042c36a87010e1a1da43bd81a9203e0614223830508223e7c1039022830b02a48128539193213541578411204613c47cf819d03820612157c0eb01a252a405387210e4d06a60d492ae83c7031400680a9204a04040818e37202a042c0ac901f03c61c8c395857d2055078e0549025001a031481081011f56042c0ac901f0206405421180eb01aa1b1436686cf0eca1cdc3c081e3089a14e4157902b11ae200c80e80550d2e40b42c78982855f040c08080350afa006c2e695a283c7040c80a80a903c640920acc103202a040471b80a9204a4084075804500f61b3c364878102b2078e310902c82b302a48128fab02064054211806b01d624bc22690230a72055c7cf80930382052e015902c82173eac0858e36818b0034054902501aa4b5480f80c52056052c75e8101020638dc46b901525ea188c36681590f86408c9b1858b0b81) (q (ReplayFast.packedGroup 6 0x3e7c0e0819b086a001c00081f70a72114a03fcf9f086a00fc00084530a9e01fc75e8051036e02ca062c03f1e46066c0888007204e03149328e3701d6407a083c03f1e461c0492c40eb8782015ca5a40c5807e3c8c0e082cf204a03d40bb901f21c6135416040a7a9ba4082046c5391f560244217806b007e3c8c0038001038e03bc0d2926703ee0a943868d8b233a07547b784a52d5501fe01f8f230a72001c7d58fcd0609014e0008053011a014c1df8539204a00fc79180071c6e010407c83ed083e029c81589a100fd029e8128053077e497c81180a71c6e03e429c80eb21ee1de43698107018a3af2083c03f1e4652a47d540eb80a615f481283bf24be408c053902d2cb20fb415b9345003617244bd40c5877e01741ef40a788220f7c02e8ebc80ff113430e902c80db00fc791800703ba07647b78fab1f3e066c16a4053a03e14e48128007001a060471b40499b3e48342de403f81e2012401f80a7203e014c7b7811900da40940ae807f21ea38dc0aa812680ff140c2ab406d82b2408421b806d02b20fb4810406d82b24084053803f009203c41e48149028d014e0ac9021014e407c01f90270092001c0298037023a047c08d8f9f020e38dc022806d204a057c03f86c50dda045c316406d820e38dc053901f00da03aa029c049018a3e7c0b78e3700a604fa0b7cfab014e407c01f9027009203c429c800701621b2c387830524aa3af2093ce151d7903160629029007e409c24f80a7203e01240788539000e00047d591f91c6e02c4365879b098611dc0a140c5814e00fc02480f125be05240a140b1808a1b6a053c03f01e2029c27e80b12042031481190e310a21552058c0a7092201240588b08818b000409384290092000405393031d7a00fc81380f1000e1c6c06286cf093a1e04814816f0a964092053c0a7033905be078853901f206140b78446833b40840acc03f02b1029e0308001014e06748128437000206a20cec1851d7a0efc0aa841121fa408a0aac0070e361b3c3c080ed01e214e40368446816302c40c28ebc81630efc08c8f6f02363e7c0e4810d007e409c0788539000e045c0aa919d0e1a02c20afc437220100fe0af803f03d2407a01fc1d1000203c48fc8e37030a3af401f80ed0a72001c0f190250a9e15347d59029038e074c811842b076e104c0ce8f9f03ea27640eb81e70ed1075e1cf902300920fec26a825503ae40741d1901525420bda0fac0ed000e1c340f3c6c923f906760ce848883c7057c00091f91c6e03ac210874083a3074481181d3a4be057a0e8c1d1204a09f400080f123f238dc0c28ebd007e14e417741d1800203c40af8437010e4b3a0c2c00100924b2a0afc00123f238dc810815f204a108c075901f091e03ac80f80f9009203c429c800700024c0c7388ebd07821c6c81186cf082241120afc15f203e0124389415f81e23eac2a69029038e00048fc8e3701ea13dc810806b0a72001c022807b0d8a1b2c36480170e1e3dbc4ec811912e2057c17d882b073640748da8375142103ae02480f10a72001c0ae8d9f241a468a024c0f10a72001c0cc81851d7a01640d68fab1f3e0704075901f03a2409407e81f70e1a1b246cf80491c6d0746075901f030a3af47d581ad1f3e070407881990a72001c4648e37008a03d44cb81f681d7061475e8fab035a3e7c0e0819901e2000407581d103a6076e8a98e3683a714e400380f503ee1c3438786c903a6452c7ee41d3acce3bdc1488299202a404c27b873281d7000407581851d7a3eac0d68f9f038203c429c80070332409407e81f70e1a1b24000914b1fba47fcb3541d18a0a10dc0d4d3f108a906160c280ef1f550616078800103523dbc8fc81990a72001c71b8fab030a0b520d4c0f1033214e40038001023247bc81487d51c6e3eac0e3878a830b1c34364871a81630c147d5407f9c6e001c03f871b11ae23a40588ebc82df104475e4081838e03f4003877b0efa1d24364870f0e3602048a589d91d7a0b2c7ee80b120290576000841525963af2078c0f10996409c20680f1800e03c45034117893e0612078c16f204205741df80f1204a045c813853b030b42c4814415d820e38dc0789025022e409c0b79021203e05740c1c007030306146cf416f822e05668138159019d05762a08faa82b31274250902920e63dba08bc0f1204a001c0ac8117110d05660789025091e407c23b8007000247e471b80451b3e1b1c3aa83b507ae40841db8740824f47e471b4117891e407c0038001082a3af402c80b511025a8a083c00123f103c600080f124e2587481486f3020619a4abd84d0820740a48109027093a033a080ca13143d03c600087b481d7023471b40c5a4721c6a003c0071f5502ae302902c8153000404640a7a1de38da03ac0f3133e029a036c4272059012600090ee800f001c009c00d1c6d003e86c8ebc801b00043784007800e01d419b800d03b601d40fa400d80ea50ec19b400780ea05cc7918337060225c2000c0cd01a200343268fab00023af40808e37001e066400381730d823c8c02c8524800f000475e81011c6e040c80a800720523eac054902501d601240099012809301940e3853f084a02541538733106a087c38786c903f60b5c0f3401380023af40808e3700ca040c80a800720523eac0e380a9204a14fc212800d0ca2193432980eb28ba) (ReplayFast.packedGroup 6 0x133475e406d800201b421c807f08a501b6028902300a6408421483b9203e01fc036877900f20f940358097204a03f449780ab0e3a1b7203fd01f00a2408c0299021085200fc79180070a72153481280fd081e01242238e370ef21b4ca54800e80f30144811805320420ee4214875b235e1dec03685390a9a409407e840f088d01b601f8f23009e0144811800100da5874812406d8eaa103c1ec4053800200fc03692d5087e0fb41e480792862014a03cd281000201b481284d1000e19bc34685cb110d01b621f948280a3497c0288ebd1f5600fc79181a5011a01fc03c40519f56028480f803f1e46001c00080a7204a03f402880e5083e10ec21e9021205203ac81681c70a7e07dc0cc819b25c202cc7cf8e370042367c80b8081032e1b1440384d50f4e180c28f405181e603dc03c803f00da38dc9708b2500a215240db935f09e227d2028c06d1c6e2c9413e92e1033201440539025084601ac07b8fab01fa00fc79181571f3e06dc04981110382140429781df203a460c80993af205a405415c862111bd01b605390250142407c07b8fab007e3c8c0038d9f0d8a1bf4036853902ae0642036c007014e4094050901f1b3e1b2c387842300d603dc7d580fd013e00fc791800100da03a415280f91f3e13c41f78409004a0f3c06240f9812607040cd860c81ef3eac053902501fa00fc79180072052071c29f924b01d7001c050901f0e1a1b246cf801281834b84a6c8b24814f3eac03c8001086a01fc1e390e92866029c93840a1807e3c8c0508ebd018202340d28faa818301e492f81168143017400080b327920f0403983de80f300fc0508ebd00f2014406080eb024e407a075c0f701423af403c8051000202ca060c0c1020501e6060902907ee38dc03c80f51f55030601f8f23087a03047cf80a11d7a03ac0128051080a38dc26a82c11f5503ae075901f01423af400080b301ef06647d5803f1e46409c0608f9f0222001c93286eb020d03ae0508ebd00024f24428935f2c0903060508ebd0002030481480eb03324b8ca9840eb81d6409481380c1205210f4278942d203e00fc791800701ee3dbc08792650dce1d6442f90e9204103de060902903b210f404f800102424aa41c7863c818303ac81280a11d7a409c1fb803f1e46001c29d80f902163eac0e380c101fa07dc38687090e2246743cc878102d63dbc0908807023e10ec08480f6823f027c08f8406821703ac81280a11d7a06641fb92e101f338dc07c807881d7028475e8001086a042c27580eb033204da075c10b09d600040508ebd086a03ac09bc0b3287e00949af840681d7042c00080a11d7a03ac8148435204e027c1fb818d1f560304203811f1c6e03d403c411f80a22c94139803a818314f401f8f23000e0ecc1e083c7203e408423d849d0181042e00080a11d7a03ac8148435204e00fc7918007285a43a4202901f20420ecc7d5847b051d03ae27883ef1a3200942b580c5a65202d2050d027007e3c8c00080a1008e3eac07781a501d6023481480c51f3e13c40ec90e31b16407c23d810b1ede04e429c8156821713c421a883b081209dc9748145166103167d5803f1e46069404690270222070408386eb0586031480f870b21c61bfc55b40eb87ee047c01f8f23204e001c00080ef038e069429e808d03ee03ac386901f235e1c0c0859020823f38dc076807882170f1c21d90e908aa114c053d4632bb101e68139023007e3c8c71b804100ca001c03c90250a76109403d89a70d8a1b2c3ac879b01ee029c80f87030306408207bc7a70eb2109429d9023000e10ec810902d093a18741f385970c060f8c26286050cfe146c1dd88952b79029e8138079204a14ec71b8425000e00fc791804100f61b14376816b1ede1b2c3cd809f00ca0004a1684d526a6029c07482a5112a3e7c090963d24be23ac810801b093a1312053c03f1e4607540858faa80f3409c01f8f231c6e0104003811f00f21b143ac80f7014e407a07bc435007e0f048718e6326a604dc07b94630abe4d6a09bc001285d047e21a8e37007e000409b90e326a6047ca174137a04e00fc7918041000e407c03d86c50eb2029e38180a6823f0f0407b946326b615dc47440f79c6e15f47ee80070002186c3189015166e40b407b82ad10ea1b3439b871705ba3af413e93c8821b02340ed808d007e3c8c02380070e361fc436286c70eb245bc08f810d205a16dc2518e63204604dc81083bf086e236c872413787724e1a086d01500c600fc791800713d6082c2bf8577256e043463b85e4823f09f40318136811b00fc791811f011904de14191eb2025049e1e094b321d103ce92f9020811b049c71b902501e600fc79180470142001c314808d0fe1049ea1a9025007e3c8c02380070002407c95789df1c6e1b543758127234a04dc1868fdc824f00fc791811f821e044438240758846105403a411d823a3eaa08bc07f1f550236363916f256d01fe8108435000201fc08b8e37105a11542299029011a3af402880b529b24b8208bc07f204210d401f8f23000e000407a81170d8a1b2c387811f0332069475e80b3103650fc01284f1080e40a400b8f6f03aa4e046c582751899047e21a800108a6047600385390a9a07dc0e39028822f03d401f8f230082001c03d407f807e3c8c003807f1c6e010407a899700fe38dc07a803f1e46))))) (q (q (q (ReplayFast.packedGroup 6 0x17d42c086490d164b3c02f85f50b02449401282110b12028c31d94192556050c2728a8f0a8d017e03f80a32832017c5f1407f9fd2017c053802500fe02ac6b783f91a5902ae1b68c6a814f17d4012852700be144c3b0841b0286133c7a3407f959e2afc1fc8ab080bf17d4319801b00be17d4012801f151a0d44293809b13d64db49678f9b2cca421202fc0250146017c03f95a9027901fe00d85f5004a017c051807f2bd1017e00d81b300be06cc0098025003e029c28984cf13823a4a053c1b31351017e02f912880af40042c140079ad2001c0004013814600942fa90d900ae17348e292110de244348e394350112154ca0c95f701a6008c00d8503054609ec0094057814617d460285831902158402b91532a7e0f7a051c5f5014e028a054c3010b51029e05394d905d624e2053c5f52cd63672051d4930c6d02861fc8f26813315540708552804b0284012855f01321ca49a28b4b080902366968ba91552028c69e85f5011a200461940a1acea157c2fa84a3268a47ac3f380a0814b092c555409f81c24fc204dc5f50c6902669a2855f0bea026417587e7013617342e39459013e128c01081a30d2a2d2c4f4823b07120d4cb47409fa68a0bac3f3855f0bea027c050d36d0dbd027e251867d23d5026e9a2855f0bea4db49ad4099a68a157c9948edd1696157c2fa8405285a1f9c33e8586811b008401b8e090dbd021e76e872880170d2400540818b1e21ca03fc20b057501ee09e95948017002c00040798ba65442036cf030b223be2035c131025e2ff2031c1b904ce0414035405983be0b7a029c26d070a0d7a028c059023606b409f404984620002023c6b7158e54ec031926a808314049af403f8bf60b5c3dd401785a60b44574400b801635a200ac015002e39d412c9010802f097c12d8e30802b418c728825d1fe9004e3b08a8f071a2ee2006cd69018e061c799400b91a61afa003ce1d165608c465a40019f5600043648013204a03f401f8f23000e00347f58e368003004c03f8ebd002a407c00590250a7e03f40e3800700021c340fb819926050056009807f1d7a002c812853f00a2408c00380490999004e00a901f0016071c0289023007e3c8c003804700f2004c75e84132952010436a86d30a1a467402991e520423dbc21b81d52519004e0369021002e00fc7918015203e013c00581c700a2408c003801280f3005c0289023002a407c01f8f23009e002c21581c7000e020475e806d2042004e03c85ef0d9201ec009406d800201b2040c3b7082652a4af283fa80db4384012843700d649c4b3580b280d7021c9054053802e0144811800b0856071c04b806b00f21b72023c0512046005480f83b7001600fc7918f9f09b21bdc383876d04d6104c75e82c1099901062099288802f004c00a8041017e00fc791901f009e002c003800100f61b2c3878017204210dc87083c908a60474a18819909c9005e00380bf00a2408c21583e1202e40b42c786052056005c01a4041a03e002c01f8f23000e409c29e847b140e251c50040178c621d7200ac04700a63e7c04d801703aa076c0289023001610ac0e3803f1e46001c0008065008203d403d86c50d961d643a880150e1e0a940fb80e9086e40b481083b910863c5c286860b07fd005e005803f1e46001c7b791531c6e010407a807b0d8a005c046405380160144811803f1e46136416081da808f00fc7918199034a1b9475e400b80a2408c005842d2059002e816806d203a0714029902700a2408c04b803f1e460ae4005901f01023af402380ef00fe076c007c065001d0206036901d05720714029902700a2408c04b803f1e46436471b8065008203d4007d15f0db5002e036901d05720714029902700a2408c04b803f1e46001c23d80811c6e0264005800f082649f204cc0512046025c029902700da40740e282b9010238dc01f8f2321b23af4077841328061b72040c06501ea457c058406d80a6409c8148051204600fc791800103be01b421c8c512026020480f804f08f60edc04f8e3700ca03d405886c70d921d541eb84131d7a026481683990382070c7cf8f6f02420e3c954409fa05a00fc7918081203e013c81481df000201b421c8c512026014481182b3013e306c04d80991f3e06d40d08ebd1026104c8d6409f80a2408c80985d7007e3c8c00090150dc23f7410092771d7a114c0608454810301b404081da811b4ac4810408181ea00fc79180412052077c000806d087231448098053204e1b6c36386d301023af40d280a50c3209f41429015021a0afc8fa902a81031b1439281df000210e4628901300a20264b33847904fa501c152826880db014c8138051204600fc79180070002409403f85411d7a40b40368e370082012436d89a7203e1b14310805d0e4a405405a93af255609f48098fdd040208ca036c07f001d014e8148001104a001c01f8f232052020471b804101ea01ec364806d00a6408403f8ebd00ba027c7b781c30119027e814806d00fe3af402e8099019e014c8108051204610a41dc8007007e3c8c0408e37008203d403d86c50eb20f9433386c900d612b404b808d0382085c0e28f9f203a04849c08335205a48242c9803b03fa1ab40898115242611a2046c051204610a40358097029640548168399275e404a040c0a900d901fe01f8f23034a023203cc0ef01ea) (ReplayFast.packedGroup 6 0x4b1cb358611161e2c54589894108c212ec4448b7881c32c74070801f01d72bacb3a832281c32c7434b8aeb161a47543fd86bd06d60db456c8a430bf259d40d9966b163200d4b218b14818b0d9458140c18b9202fc2ae8ff3007102fe2e4832922ae17e457c8046816b02d401a8c9d195e390c1b68b7514fa59d4308856f1952328cacc8ca4816b02d4721836516ea527c64440b58b9a06cc70140b380624752058c4c70b3e169421c85050d2a018c0c78189244d02ae1458634814f2e4c76680a68147375466740a18ab64f9204ec3710139027e251820302490266172862a811b2f947434083aa0e020a03fc3472d1101c6291957b0d521514325897706ae13f42798e530132023403884a300fe133a04cc52309fa10d4452408d8a4602342a286a90c9625dc1ab84a2811b02342a28e530a4613f432584f303965742046c8050a89022e1a8833e80ff582c5a1406d8bfa12d2032ca7b1905017e5f090ce809b0dac4ed40458a6e0122021c351011500f63eb88f1185d009654b915d0539003e2fa95d9004a011473d8045007a003c00d85c70b6e0094026805f00860da41b686830fea1fcc3e490d500ca0c040368dc72abe2994b3e406dab624dfc06c4065807a16dc2e3800f008a013402f804306de0db434187fb0f8201b40328b5880db009401e800f0b9a5a9409e4065ab6239f452d87aa80bf003c289804306da277202ec387071e04f2026c00f01460094ad4959b0279010e01e800f0a26171c2db8043008a2a6c0268a9f1546299c28a8a7c809b011405194171c4d011601e85c70b9a0112021c03d0b9a06cc00785c70b6e2a645558a9f15460fe48b5400f807a1734007869703662aa4012803d0b9a003c2db85c71ad2010c0268e791aae0fe458e81511959013601e85cd0a2634f4012803d0b9a171c6b4800f009a35bc304855b1aae28ccac993e0809b0da46744043807a1734696400f807a1734696800f04c6010a022c50503d9010e01e85cd0b8e35a40128513014617d46ab8d6f1a7a35dc2ad8c331fd22aa409a8043095a155422786310d461e4c324943f0119010e6198461227e1e0caa98a56801f144c01e85cd0b8e35a400780a3004a17d429c8d571ade34f45198c330ab611842ef87cb0f9e1e1c3ba87a509c24af40e680430a4244fc09a966b1551010e20b91df088612b42aa400f814600f400780430c62173404c4043807a171c2fa802b9e2a18da009c1b12489003e289803d0b9a004c0518025008615542a88d190c62141402f801b0afa0e2c015800f009a397a007c821009a3f2484e90a12136416c84a8edf038e10cc15680450122003a015c06d00ba025c032807f212e3b848518fcb214a417402283b70826071c2d08757005501fe25f96651a660fe468f406d9cbe398472e8de5097e104c68f405f941e017c20d8e6080bf28cc02ecfc902f2426a021c03d0b9a027a01ec0a300be02ac01e8503098e154201ec5f500be00f403f963d149a02fc0128c8700ae02c4059804307a6004c051805d019e01b405a8b171aca35446938257014102d66fb84a51bd101b62c8806d1e1a37b40b680b4817f017c03f85f5007a015cb1e837d09ca1414a488228816b01345048a051402282c4ff855b0b1a39642ec849d269502ce02185f5007a015c012807f190e017c00980a300ba2b34058875f019e013485984a51f1502c688a816128be19c419e407d863e0582021c5f5004a01fc643805f0026010c0558c1100ba427c7e78e6500fa3d0a055c5f50155010e2fa805f008602ae89a84c7008d029e46686348087017c2fa805d00862b34b3584e480fb05cc026405d80fe028c1e28c968087004c02f85f5182200f4012807f190e2b3479f8df11e223cc49a491152c7a010c0b080aa80873c4407a85f50ce2293432a8f25063e0c6c12b8efd29f63cda01ec07f00be1924892868d222a00f4a1d9169287a058201ec07d00fe017c89286510c924b0402e803d0d1612b42b08e710aba09442bb85630cf6004c05180250bea14e402180a7000a02c40598df71bd2129405f8591016902fe6dd8db307f235fa05aca4d1bd902ce2fa861b103a097412b8a4d1e3902c66f88f1101573bf40b6804c814f0094009855d04a201f402680a7015638640b38e04815705cc14b40a78a7217d401280a30026017c33d85630aba01fc2bb912504a2158473886510c924b0401e805d00fa1a2c2568043009a186c053817302d230747ab825d1039029e03e85390bea0094051801300be158c2ae807f0aee449412885611ce2194432492c1007a017434584ad0086013405385910b1a383c0b38a4d1c25029e02f91250aba17d4b3580c6809b281450583f913fd010e3af81010ada222c02180f501da3ae2021c0431fb23bcc7c8900f034a070c97c8a4d2085010e43d80a7094a043c7728fcf200a06940fb8043250e1c34375804c814f3a7440f8f6b034a4be45268f7680fb017c324868d00fe449432892c100ba44542b08e710aba09442bb8563004a321c33d8013014617d430d85391d6a02ac03e8f4b21663f4484f8ee90ebe3e2c43d80a68157017475a943b22d205846d2832f064e3c240638f491be63ce47a68065045d01f675a861b015601f412b825d149a3f8203ec07d0f8a1712055ceb51c3639a46f98e5f1bce381c0e38167014f129430b407f80be)) (q (ReplayFast.packedGroup 6 0x38240b0939502e9018600a85cd0bea1a2c9ac864900ae2594b1e80f704510056030801500fa016405e83d4802b018400a8579258d00568a4807900c201f434586490cde523428380c529fa170c2f6801480fb0184283807d1f12124a03ec0610c961a2c2bd92c680c301848e3806100fa15f403e95c300c21a2c04184950d2645243379503020a07c40838e0902c20422083c68b0cde033c2008649291a01648a4949f009a0784334817502c60394a1685e5206a53bc2248d5a810712447c4407d80fa1a2c3258649223501f6030806b0d0e15cc03e968b240501f68a4804d092e2f9c0ba4061809a018403e849b092e1a4c083407d820a07c408680cf229225c403e806100b2167405e89d50b9a19a42f68b5b016901f602c80cf229230ac44884b71f1e053c53181eb1fa501868a4806b286a01840848be7092a1a4c9ac868700f901868a4808300c2043ca1a810d00f2124434a85750be20df42bc82d880c345240358083021e50d4086810503e2016403c866f226a1a2c228807d00c205d45108887201239ac127903c821f1674a834083821e1674041410f80d650d403c88970d0e033c8a4807d09a61674b2c407d97ce01f42b88654821b04145e6410b8b463da42529002820b041402c84ff0a5a515402c810509fe01ac29683a72275041e3278586820b016408281070ca611ac887852c820f01ac08280cf2292391c02c807909263a3424a813f020e073c27c935f087a382408585c3260a18bc269410ba6be0e9c9b282f522762a2a083c4950926016487d80610d15041696f8e8d2266125202cc1070a064d8408385030aae08d4007845501a6033c8a4846f0b8601640828b0700f2167412484d31c12480c566857d128d041e02c9149020e058c72380d101ca15540078454820f013408391c5028605d2084c1750099041e0a1804d020e15640ba4107828601340ba86f1242213f42aa83af0712591a00ac1ff2a0e005207acf511f1e059c7e940f1952e541c14e40c7896612dc69a408380d6452404140639ab612f469b40598a0a167c2d282350d2a2c1c03183af07120162041d0cb2a0a0f2a035c6910b9a020c8a48bf9229243cc53b868f0c9a01ac0418035186a01e45b6804906e2115a041c08321e6452405a4083a29229dc083806b94ee03d46ad914921e629dc03580c7010635ac34786490c96329c067838123964dbc4048d370e760c3c51a40838106031c53b8ba281070424348810b229229dc04180f500d643cc2e6857d162e03c488a845102c210340a988871e9d03c6086852d02b603c2086c6110281042653b80f500d643cc084936081e303c47fe824f1cad042627f84910a5a056c79a40f58b5629dc46140c794ee30b2035ca7700d60424616406b80d6042453b80c71af204cc50a40c780d6042453b80c70b56043434890f30b9a043c50b8a3b147228c41a784af0a2203d2087c1331b5636a469a84450a2212dc07ad07f277a420a035c6910b9a042453b90f3025a1a3c32585b326a658fc324806b18fa30ac6328c3f18f2566461793292b6101ae096868f0c96042453b90f30b664d4c0ad963f021a01ac32480f5025e28ac51d8a3914622854acc8a3706de4ca44e740f595822abc55e8acb1362111423380f4821b0424347812d0c9629dc62c810d1b2258fc1b68aba821b29dc0848c590266288a085d2db076104260358a772292041e0418001046201e2035d14900d643cc05a406b82160424347812d0d2216dc32b864b14ee43cc8a48c03180e180c03585b326a630ac5fd889126f101ae0358106821717343484109a1e64524605830321e61a3c09691491816192cb1f87a31979041e53b869121e645245318c0b180616ac2e68c070c0608da035d14900d63892082c37b07d9040e33b88b882030a841b5886881fb013425c80ce81f3166c7de8f8102ce3cba07ac4b70f6103cea48802d0a0227d201fc5bb007d01364ed8cf9009a59d4505404d809a03ccb5180c901ea040407e40f581f200d407985fd0bf603d4508410181e603e401a89bb0b76040207ec1032d4603cc07e91711421040e4f680f9006a26ec079880b0f7e0ef4080c363141103f64f6866513b60bfc2fc80f9006a26ec0798bdf0d2a0d8c504855b15a608c491984d7140a0db428089ae81f303e4026c04d138903e607996a301ef1734a4f40f59d9e2822079c9db141e0dac4e2836513e20cac2e8801f0bf259ac4ff8a0701de28440d991d5035600d2077d5092c1903ae16b80ea80c3018409f85712d1503b60a6848681d717441404069887a01a2062c37d036503060d18ad080fb048c03e40b18aba120a03ac5bb05c50076258801c8097012c03a4079937638fc0678aeb01c203ac58080c50a0a59ac586807900e24fc406085f116262c5c47287e3163101e606780eb160219ac0a78aeb05fe2c7c0588b0f0266117ca8884b312d201e43c186f90e7e1e4428c86b302f605f489e8319095603d41bc859520f902c60708e3f0162031657580eb1602033c71f8b15096e031458f89e5161e141c5a98035161a11141b5806d15b24d7c58c40c5962a03140758b01019e2bac71f80e12a8e142c89882cd161d031606780eb1602053c57582ff06e21aec58f8389018903ae57580e101920312070caeb018a00e658e8aeb161a038458f80eb003e00e42fc836d1486) (q (ReplayFast.packedGroup 6 0x2c4b35967501062642058c36d10b502be3e48097012a17742ef96270c822524a8588ed0bf21e7c049809709c2263c1b6945310ed017e3fa805f0006006c10e87c9012a589c4a480970bba02bca8588b6815f1f2499787710e5e025c0488095051218841b58419118d017e02f88b1015e22b4454809701261fd43cf930d11561dc498e936d115d02be3fa877111524c74aec88ae80bf0dac3fa887d0e5e000c02f821d0035020e98c895880bf024404a8a9c803322fc4518019015d01060018097012a5534059401980be01044968097012a020c3fa87f30f92435405889370bba24aca5283712ab20062058c0830fea1e7c02f8041125a000c0478093012e0c0419c8d1d12a624ac1158271124e2524986891f09164e2a041c00300be00c433f865d1249017e45f88a30d0a000a020c00f1252017c02087f50f3e020c42b8093012e121c564891f261a12a449340418082209a02fc8bf2cea228a020c0030982437c341803111e5000e001805f008202be42b808386da22fa020c00306ca031200cc6791291000e00188e700be000c1b289308007017c0858002802341947df83a320a5000e001801106ce228c44e40118006228c45f4005934614444ba40038022020c00196752c1d000e04180410022000c0488095015e02c400c80bb0dd23b241aa80050812159444c86712ca500160018091000a025421a8ec5037a3ab429f85071a6a20e40998c2a81770d5c0da40b18006004404180af21d2024402080052cea0844643840b02120f3408f8cf5036a02c41ac83430cde25248658105144228a409988908163024404a8ecb1d921a6476040af8126024404a89f529b609d47504083800602440208097012a3b0c19783571db644ec0de811f01060bc47734083812e024434c8eea80830104001832f035e0432020c01100060104a1096750422102c1e68cf5010606e428395ac810700440d794910226045c0884041acea1022008c0030a02063c0dc40038082043c057827d0176004400180c3011e024c04b8095209a020c079960f1f460a441468f9d01623e947cc90cb1f42093411187150e6a0e9416d40f3815a02bc28086af28a601bc149852906be0e540744083a68e0c2449e4041821e010430785f7015e024c04b80950b9a59d40798fa3052227da020c04101062664091895c8107043c0208083015e041c4a78928820f041c9a385f304ea0c242f44107812e04744ab941512b1020e0498097132624b44d18989267e143c3d2880f22822444180943d06c20dc4148866101622522020c10f024e00d40578501011e010403786b9122e142c041847119ea04bc48e892b020e24da097c115012e0254097895911f619941b99560825f4c74083876f2ae62432093c501021e02bc04b80951252264c4cc8127008201bc48b899109da17f42ee8cf50f9a242440695ae824f023c27c847308e2020a092c36511c1048e04980970122268c4c7897d26324c8c8f04117822e047e08a8936822f047408b892c823b025c0489319020e1dbc3ce8972822f024c4c489111a1225d208ac36511d9044e04b8095125226444c989990bba1f344068c731212063c33883010685044604b895b12ba2564a0a818f12ad043e0d8810d914e1a52084d189168611b420541059d7e3bd42cc8ee280bf017c085805f020a04244628015095a229caec810d102e572441b410d8266450c1b6886a8213017c0828015098e2184465410582120414438410991ce017c28293610211042e453966a80bf042c086805f108a0434085805f1316239c453810f12ce04440f592c710e10446085810d00be262c04b817112f1043e09984bd2285017e08788a70222231402f882f258e0db440b405f82222314453836d00be2584963886680bf005404b805f0996032496388528223231404b8093261a1e843c388631055043e4b688d5106e043c4b1836d10d6229c963410f802a12b404b8091026654443c4878d0ee61bec0648907029e44c40bd8b6f12ad0436085899512fe25bc00a84ad0126032408789090cda5844285810c821f2664064890912de005425680930a2e04369fe88388217229ca29885b06da2312084c36b1169041e04b8091012a4d0c98c410586da239a07cc1f326a903de07b8b5e806701046789313219205fc1fb803281ef010461d40f5abc2150a063c385075d01de03b8078818b0da442740bd96e60ba41af40078692001a041c03b18ae406a03ecdef009901ae5858a4b03de2d22030c7611e1d01664fd89b4804748141a040158b3a45c40678059002a0134063914900c201e44fe90d9286a443404486f1238e48448e294cf00462f1c07c80f5048e042c1268ab30c01018600a805900f2033c035914900c201f43438083017a34d402695110f061cf46528d5b0cd60bfc1f840bd80c200d405e914900d6033c03c8059002a018403e86870106103402682ff0cd611440a780c504620dac18c873f0e8625a43e0882917360ef481d86b504de34e2062ce731a6e3e3409989711e9d02f68a4806b019e016400a806100fa1a1c041804d006a033c02c8015081a452464e8c9f016a2cbca884083881a11446158c2d17f2276c0a78035215610747c686a7186901f63458649002a452402680bd00fa17e40418580817b013400a91491406020e88a968d02c205d203ec0152292) (ReplayFast.packedGroup 6 0x4c2e393488047089410d40138cee15741808e33265202c42fc80fd0caa117400e858b0cf6006c9608225126a004c14591ed019e008c264845106ca014434b930f209a0114b128ce080a3033c334852d213242dc77687530f29008e04987f50f3e014449c802302fe0d9466c8cdf19ca591466d405b8a0a24e2028c9852b21008e28281bb2b5a43e2009c6770aba0c0471993290162006c112893506864b042fc865526924df41b088e30252434444780230b0a004c14f4023989a0c041ad8d1d26fa38cc33b887f071e16d4056802306420ccc0308e1d006a136c69740318602068c1c1808c804f0d9400ec05b2c4601dc61a8b5d003a59d4617401d8cb202bc01380b70a06024401a805b0036024c3f990d50fea1f24018960326d62ddc2858371058e2d7411280b9106211ac6ee84f50c3e00741318051053d02be048803500b601dc013801b01261fcc86a80310af617c42fc80fd185e02bc5ae8c352c06594428582d30de6305205bc027016e11b42b340b7ab7230ac048803500ee009c00d80930ffa1edc0628a75016d03162ae80930ffa1edc0138077012200d4adc8c2b027602de62a80b3985642ac2a1409180ee1574013801b0cee00c400785f50b8e431461595b915f2015c42c813b18aa14b485e9089063a121202dc0270aba016c01a85f50b8e118c2738af900ae4f64748405b804e02442819361004e006c048850324da1574013801b1c124f7405980910cee16b411f91810452187ca18805b0dde194c97480e2816719dc2254091985642acadc80930ffa1edc2a18027185601dc33d8c5509a2079203bd50900ee1ce401a40778cee024461595b900ed024633b80b3012100f68e394350b0d009e0138739006a009c01e8c2b057a19dc03bc0930ffa1edc1c990ab01e9009e01e8c2b01261fcc86a87fb0d7a00c401385f10bea17e4617803508ca2fa4b218c38804f024c01e82bd185630d40138035218a15742e380571da1009e3fe87b70fe643543fa8785019e472cab385112a3e0e8461b8027034e4dca01ec031001e02dc01e837100ee277400d857b018a031c0818321012d0316062803480ef003c05b803d13ba00d41b8803100ee03166179563186901de2ae86770be21bbc02b8859065a4b0201ec0b70036031c01e80d900ee2e5a01ec0c7003600f42ae867729122944aec8301034603042bd8be50b5900f6007803501261fcc86a87f50f3e00c406e80c5020200f4b1040dd801e00d4afe803d05e5031e04987f5016e030c61a800f006a1fcc86a879f019e30a4062c5170c260a6c86340c389fa4d8205ccc150186145c05c8af081872bcc05cc0eb294a30ba05bc393280102cea0082b700e24d14110832d0ac902c6113801a8007000c36e40afab9e53aa04ecdef141d025e33b80c1262902160428a0f006203f4842409581be1faa044d0ab1861020ea8180f080ab2e4c02a4045808a00d46ac804501060222047c2e50c6902264a18cc11aad020e33d8089006a250c6148d011aa2196c72d82eb01c21fbc3f9873d0106328c17f8231013a0c52044cb6b006a269404840459ab230a4044808f008a59c2048d635027901161c485db008a354c07086a50cea19cc6518c8d1aa1023e6ac80451aad02266d18b8b1ab201140778d5880ef1f5c1d7850513d6584c16240738b762ef2022c23919be542461480451aa20dac1b18b9e808b337c00a8a05008a1a246518c2900e634cc09980790b1616ec11885371e56050c0448971033239047bb80771eea3eca022cca300f25a240228d5080e730a41b68a9f00e657fa033c0bf158d01862b4906f1db2420438f9076809319cc3368d690cea19341a483e90091017e33a866d2a91016607e801f1ced010621c8b2280730d440a1805900c100662dd8adc800b03748384003803259d4001874d0009000e001801f00721f2c3fb8066807300e40018005073e04f402f80410229017e02f8949015e000c002839f027a19dc00f8097012202542ae93110b8e0904180808f068641447748291263d023e2fa855d0b8e015c8629311000600141cf813d0cee007c0478097012a0c049048935102a082c82840af824a001202fc097012a549a01cc003000a0e7c09e8393000600141cf942b02790066002836706ca2272002c0af000a0064001867b011e00e44a48d01036638fc4aa80030cb202cc02f40398cf61fbc01c40af815e0014001884121a625d2057c003000a02c4001865d0cbe02bc48040b1a7d201e2057c003000a024e018806781fa1a0a02fc0030cfe1fbc2db801f00ce2522002c01900be1fd43cf8005006a02bc05880930162000c00d85f5016e17541c5969c816f17d434a9675017202dc19740b989c600b205bc5f505d60a7c001867b06ae0be2058c00305d619ec38c40938fea1e7c0588093012e2354270846711a102be057855f0bea179c05b80030cf602ec05c801b0bea1a5413c8a971c1223ac86285ff01860d5c275823a8187024c0488ea518fe3aaa05bc55f275102be001867b0176030c05b80af003502de2fa80970122025405b8ec281871f9c40a40bb801e03b40d940058126025cac880bb11c20dac45985f906da21bcb35818f13262624a84800509bd02ee0d180030106006c9be80af93d6031c98f408387064caa02fc019118a017c13e87f5015e22c43b880970122)))) (q (q (ReplayFast.packedGroup 6 0x1a92005c00d001617d400785cd00560024106801505ce132c1d58695191e0082015c015074e1a3456d86490d2a12342c04021891a305c1ad400d99fe002c0048edd001e322a005c5cd01350026b3a8007801e001c004800b0bf2003472791e90c650036005800f001214b45e38087000e139c00685f90ca20c0418485831a2e04f402a88eb0c7e1914b0e8af919fe00e2006c0d701b614d2005c009000e021c2fc800b0b06345c006802110b2193433b85af077e0fb487080e70c720a2c4f940218016003400385f90b06021c0078401004204f4015802d15f200bc055964f06b500be1a484c918b61b0c6b4402d8bf2001c02b858301562dca015c087004204f400385f90016015c2c18009001e2e4cb2d802b005a594cb42402d81ae315c053402bacb62e4c0078af908a633fc0d980388043001c0058d170bf2003c180802100562be41e1920919ea4a0c19284c9007a0212015c3011c6617e400380571a2e160c007863f00560d840c581290242046c67a8847005a0164035402d85da0cec14f402b800e17e4055858280430c0400385f90016160c055835a801b001c273800d048e0c04274400d8bf2001c02b8d1709ce00349c88a9706b62dcc1df884a801b001c2fc80571a2e139c719820880170034328800b06b609b42ae85610c92193c0038087033e008404882132c990086043813d01521a7c00d4011819e14446bb400d8ca2002c1ae8ecd0c920024003800f0316032ca8081b280170024043800f00162e4c0068b530d6206ca006c02d0012021c0058b93001a003c06a949101ce157432486510c9e001c27385f9033e00441a8808b05fa567c010836121de02ac474889f1f8613747e240118c92001c007868b0d621234640822701aa43bc32480070aba193c073819f001e021c03c8669009a14c47d8400d8ca21574324864f000e139c043800f0bf251c427d943b0d62022a005c6510aba192452e855d0ca23b343248007010e17e431a82ed04fe0e3c02e964d0015002600385f9001219443248ecd001900260048007001e17e4008839700561a8403b852e8057021cb1a813d0bf2001c68b8583283a1a8c03090e50c65004600385f9011e1aa49ff85f9000e160c0078c99002202ac1af4011808218ca006c6350d4a3a3c3514009800e58d430880872a7201ea003c5cd2cea001cb1a80970b8e540c0438349027a027a003d675012e15f42b98225044e171c00785f90022001c7198301126a00bc0048325032a0d6c1e8828b0055002600780972cea004400383011c66089c112802f0bf2171c47c86470b9a021c2be88cf001a41048f4947109f6132462d9545001100be034886d0059003696c85d51c39001e2e380970afa089432382452cea1734043800d0dc243648d280072cb60592006c5cd012e59d4043813d0b8e15f41128647048a0d24000800f001a004411385f9005e0264018839d03be00b410a402f852a3ed40178e168063173409e85c706920004007800d1c2e00bc7da863102ca001a017c25307b500462e380970afa089432382452cea17340438227001e00bc06980d101aa0bb42048031069204f41ce8001017a003414880070dc20042018c02f01a2034c0668647010e025c2b9822706020144018829121b208f41b0929d2b3e434401b884700f900c6028802f01aa171c04b80cd07e659d4204800f0a660bb42be86470b9a186c2fc829f06ae13440188c5b0a1249bc33490b71e023bb484c804b214500c604b8573044e08942e3857d048a1734007827d091600c4941884701be0aa2028c5c7012e08942be8647048a021c2e6943d2b3e5972017c5c7012e15f41128647048a59d42e68087001e175402880d701ca41042048007072200bc0548c470c7d01462fc80970c8e175404c91a50b8e15f411282452cea17340438227001e01441a4813d073a000405e812b001a0a2c008ce171f6a094c00840518bf2025c32385d5013259d42e38087001e38cc074852d005a01441458631253a1f1c2204051812e59d40078e33044a14b40168311010e191c8d285c70afa09142e6809d24e249bc284848b006218fc028849702320d4404a4051801e014204ec5f90c6d01ae8d2809c801b028c035400986a2090c004800d1b1a26ca04bc5cd015a025cb1a81b2815b173404383490159028e6b480a30462326c0f78a80815b17e400785c7015a0924a838b40815b006c2e685c7013f01e40008d69046232b204bc01b0b9a0246043959480232c2c5498010811b02d45fc4087a93e1734546401384fa004a040c13d2cea58aa003c13d000d01de75386a280c319cc3368d690cea0d24a81808080a31734268403188da496a002c00f029a001401891911a1900c600293450fce128c2af8b3f010e47ac53a8404800b128c2af8031167e080c1fa800480634d143f38e71000b00c4007814d000900c6a378cc1001e1322002c00f2c6a51bc6608349094634048658001268a4d8c0188d6918b60012018d46f1982003c04f8c5b094651bc680800f2c6a432c9a293630cf60d240009071210e1664006401d803a0dac0114027a2ae382423a40238aba19dc1808655004e00c47198023091500c633b80310cf60d4404b40278cee004c018801d01fa1574180865508ba024c3fa8785004e2e1c68589c2806300c406040138aba19dc18086550bf2) (ReplayFast.packedGroup 6 0x131c05f826113de58f49ea400f8016000a004c0030012002c01a4009800600248b8869326c25922004c0790d2e001404686650d264d842fe861b0ba200245ae8bbd0fb643545ef869d0a160dc46ce869326c2121c2a9896b075d002634993610d2e001404685fd0006002439d836b1732003c1b6821d14a60c4c0db945b02fe2e7c8e880ce801f0dac0018015095a56ac0968d9d28b65982004c697000a023433285fd0fba2024313869d058e1162003d3f1006900160648003800617c400296750005001600280090cb2001c001931501761f5c01a800f06d62e840098b9f0a1e005c170911c802f001c00180050fae2722009d453000d003e00394530012001c98a8003000a02ec3eb95b9228e1ff43db8c2b006a30a428780b28013000c004967526290026001800d186a0dacb3a8baa800f000cb3a8d9c8007001400f800f1396000c6ae8c2f06ca339400680871ae200d469491d5088a1fec3fe86bd0f6e189400386992bda150a003c91b019d000e0018939001a0294002800f1396000c49c8087006a007c8ea87fb0d7a5904003836d0021001e04380351542590c54c4003800a003c4e585f9000e007409e881901261fec35e80030026005a001c01b044e08942fc827d000600242b086d6803b001400789cb000e00d403c800d0026005c3ef87f7012642d40464017800a003c4e58007006a358c69784450036089c00f86250bda033c07e801d0e9e2e0c88e80450a1601ba009c005001e272c00380350036089c00f85fd2ab6142c2014011811230aa007c005003e003c01a8011185e004c98a800d0901004e2fc966b000a24e4533800d2bb230d4614936d0cb23764ab8804c8023003c01a8005003e0db41b58011004217e40098017027a59ac4788aaa80430dac002801f144a00344788baa8027001404987f50f920db41b58011001e00d42fc856f12720034aec937d15562a6454f82630bfa4372008caa50ade2e92004c0b1000619d400d8023044a173c5f88af91d05001661995511866185461980051ade59d4b1440058026358400480350ba2121c2fc8d2d002200146ab8a332b3250346bb950b1ad1001600985d1090e002401a80052b363fbca9186431aed004600985d1090e358400480350f9e1f343d2880d00420014a22959b195a35dc0088bde8043004c6b08d2d0ba2002401a8d57146656646bb92c71b2a2de2009ce350ade2ea2004c009002602ec6ce40138012307a002c087019e004c18386510c9a194c4a88035018635845f1818f0a024d9c06f80532d0210f40748267004227e40028d7700da35ba009c0c3004a393c6198be3031e1404887934700262a2a012c08718cd004e6bb8d6f006a17f428580cf0cc61a6c40487c91016194c22e80131ad2156cb13960104c632b41ad937d00f20dc43f08ce8802717e46bb8d6f006a17f428580cf0cc61a6c40686bd0ca6193c3258079002610fc92494e90b6e189c16382d719d200941ae92df09de59ac296402587060092009c65310da576443f4003800658d400b4003801a000c44d40059762315c49a40038006005c002946f0036455c70480130a02063c88982650075004e0068003000a19ec1a480170c5e00041108219171e08c456a4005acea005a001c0051a3a254c19c904d0006157ca2e802700350016002800d0932003433d801301fd001601580170fae0012015c39300061a92002c005001a19ec0214005801a226c00b4003800a000c2f8966b001a226c002c675000a005e006813c800b0014001800f0069001600280030cda005c6178bed0ade563a00bc66d000601c40028c710ce635a433a8657002e30246358c4319222bf200bc55b00e201045bf856f0b7d001600180710cda31c43398d69001e193413e836b18d60194617855b18860cc40bf910f183d000e015800d000619d404040038cae00bc015800d000a1a043fa879f0f0a19d409e85d1002e477c89f83d3009e317c00195b3026a00e401696092192129c2149272805b1fcc3c7813d06d600f41b2802d0091000e32b800d0d021fd43c291df07a6317c33a813d1856000c01840178cae19cc017802b001a001434086750066005c61540318cea04f4607836700622d7a00bc13d002e000c60782b506ce03da00bc61b0b71000e3fe87b72a3e0d2c0e384450ff61af43fa87850ee208b43fc8987055a03ec22d93451176304c1fb800326e64c6400b8bb4806700ac32b802f001a001434087f30e7a1fd43cf87850cea04f401b847d08fe342c1e9813518be00e41b2836b061600cc01e8981062e0126b3a8b8c806733cc5438033170900f61b288ef062e324a01ccd0506ca33bc4908316806f117c0674005805619d4006813d006a00dc00240318c924ca2015c02b0cda30ca015c66d0cea00ac6678031169100ae015866d005e00e41b68a5f0cda20145ed8c1f0c3619b45e8864d221e05fc1b581bf268100e63368675007200ac33686731ad200bc33a86570c9a59d44028c71007a36fc5a88d891b9e16ec222850d26821f940bf82d7221e346a01ec5fb0ab600f4020c2ff0fa21fa43e587bd281a0ef447a403d997e331c1d68cb4807316fc01886aa805700d401b8005090e00ac3368038806f2d9c003403180560122017c66d18b500b62f59313219e4a645c1402b8712017a010c52b0326574a006c38900be)) (q (ReplayFast.packedGroup 4 0x7400685ed006a00241a280072cd6514c01140098006001cb35803508a24204008836501920022009c0072cd6007c00d800f006a0074010801300464b1c0128d291a4634946118d1f0ab6143c23080292b1100960018015095a003400d858b0bda00d400e80251aa6357428793ad07b9009601a855b004a353c03a8078804b156cacc80a1185634d43e584612c01008e6728cdf19c2566466c401380260072010c00728a5007e00d800f006a00740038ca9193a59ac652959928a6328a00ec00d19d60074006801b1ae2156c003800328a630d402280c9258e59ac6578d3f1ac61184aa9878310c6013200ec00d0149006eb3a801980322d740068c350006001c00580350c0601e40398d9d0fb6514cb3590d5185231ec6154019a62a000c00a8019019e131c256800d001600d41b58bab17420b8420e401986d6000c00a8007099659ac1f5400dac6a003498a800d0006002c01a869700f2006430880452cea3a0400d8cd91922339200dc003001600d401f874c8033003449c4017981a180c3f082d706e252941808019185d004e1b98b6d00f1002666c844519c1001e349800726c24c52003c5f9000e00242f895d48013001c2f88c2e800f002403c8013000e17e471e40078d2616ec0034013801216dc2e880050006005434993611396) (q (ReplayFast.packedGroup 3 0x1c00580471185002e00280072cd50026002805b001500160048007258e0012004c00d00120004001800f1ab630b469b8d51009a018c43187850f6658d40648d6b01f2338a007c00309961672006c00d0332001649c800500110036003800d28a6299a006c009000a0d940108a848017001c34a40098002002442e800300fe00260058003002a001c00492c70995002e001800700cd002646180018012006c73d8079003a1824004800d000603247118019002a162c003808304620004344800b006a16ec823400d9272002600780130b16003400c801b003a000c01a85ed00f200241a2801706ca004c001858b0036) (ReplayFast.packedGroup 0 0x50006002400a84c70002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35075 : (runProg 6 (evenMask 217) (s35075,get4 s35075 0) p35075).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1.H1 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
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
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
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
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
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
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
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
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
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
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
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
  have Z2560 := (m.sepC 49 (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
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
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4125 := (m.poolC true [19, 25] [2] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4261 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4317 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4325 := (m.poolC true [26, 37] [2] 0 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4337 := (m.poolC true [26, 44] [2] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4353 := (m.poolC true [26, 52] [2] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4365 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4433 := (m.poolC true [31, 42] [2] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4479 := (m.poolC true [35, 42] [4] 0 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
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
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h36 h64 h76 h80 h84 h90 h93 h100 h102 h107 h114 h119 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u29 := (R u93 Z1447 93)
  have u94 := (R u30 Z1500 30)
  have u50 := (R u114 Z2560 114)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s35075 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3868,Z7535,(R u1 Z3 1)⟩,⟨(R u1 Z817 1),(R (R (R Z4839 u36 36) u76 76) u100 100),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1911,(R Z5320 u90 90),Z1911,Z1911⟩,⟨Z2829,Z6753,Z2829,Z2829⟩⟩,⟨⟨(R Z166 u36 36),(R Z4130 u84 84),(R (R Z7762 u28 28) u119 119),(R Z166 u36 36)⟩,⟨(R u30 Z1078 30),Z4964,(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z5414 u90 90),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z6889,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4335 u107 107),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u121 (R u93 Z1274 93) 121),(R (R (R Z5090 u36 36) u84 84) u100 100),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨(R u126 Z2384 126),Z5616,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3445,Z7050,Z3445,Z3445⟩⟩,⟨⟨(R Z620 u29 29),Z4630,(R Z620 u29 29),(R Z620 u29 29)⟩,⟨(R Z1579 u29 29),Z5221,(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨(R (R u114 Z2607 114) u122 122),(R Z5727 u102 102),(R (R u114 Z2607 114) u122 122),(R (R u114 Z2607 114) u122 122)⟩,⟨Z3696,Z7244,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R (R Z3988 u76 76) u90 90),(R Z7590 u28 28),(R u65 Z21 65)⟩,⟨Z875,(R (R Z4869 u76 76) u107 107),Z875,Z875⟩,⟨(R u7 Z1981 7),(R Z5351 u90 90),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2888,(R Z6791 u80 80),Z2888,Z2888⟩⟩,⟨⟨Z247,Z4194,(R Z7822 u119 119),Z247⟩,⟨(R Z1127 u94 94),(R (R Z4995 u36 36) u100 100),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2198,(R (R (R Z5445 u36 36) u100 100) u107 107),Z2198,Z2198⟩,⟨Z3256,Z6920,Z3256,Z3256⟩⟩,⟨⟨(R u65 Z424 65),(R Z4433 u107 107),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1372,(R (R Z5138 u84 84) u102 102),Z1372,Z1372⟩,⟨Z2426,(R (R (R (R Z5654 u36 36) u100 100) u102 102) u107 107),Z2426,Z2426⟩,⟨Z3506,Z7084,Z3506,Z3506⟩⟩,⟨⟨Z657,Z4724,Z657,Z657⟩,⟨(R u30 Z1609 30),(R (R Z5251 u36 36) u100 100),(R u30 Z1609 30),(R u30 Z1609 30)⟩,⟨Z2647,Z5771,Z2647,Z2647⟩,⟨Z3737,Z7326,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4039 u76 76),(R Z7629 u119 119),(R u1 Z37 1)⟩,⟨Z961,(R Z4908 u84 84),Z961,Z961⟩,⟨(R Z2024 u119 119),(R (R Z5370 u90 90) u102 102),(R Z2024 u119 119),(R Z2024 u119 119)⟩,⟨(R u57 Z2945 57),Z6816,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4264 u90 90),(R Z7851 u119 119),(R u7 Z306 7)⟩,⟨(R u71 Z1167 71),Z5037,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2261,(R Z5480 u107 107),Z2261,Z2261⟩,⟨Z3339,Z6973,Z3339,Z3339⟩⟩,⟨⟨(R Z488 u76 76),(R (R Z4482 u36 36) u100 100),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1392,(R Z5171 u84 84),Z1392,Z1392⟩,⟨Z2472,(R (R (R Z5672 u36 36) u100 100) u107 107),Z2472,Z2472⟩,⟨Z3575,Z7155,Z3575,Z3575⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4768 u76 76) u90 90),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1692 65),Z5272,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2689 u36 36) u50 50),(R Z5816 u107 107),(R (R Z2689 u36 36) u50 50),(R (R Z2689 u36 36) u50 50)⟩,⟨Z3789,(R (R Z7449 u28 28) u80 80),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4083,Z7727,(R u65 Z70 65)⟩,⟨(R Z992 u28 28),Z4936,(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R u57 Z2089 57),(R (R Z5389 u90 90) u107 107),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3029 57),Z6865,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4303 u90 90),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1207,(R Z5069 u84 84),Z1207,Z1207⟩,⟨(R (R Z2320 u46 46) u61 61),(R (R Z5591 u36 36) u100 100),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3386,Z7018,Z3386,Z3386⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R Z4555 u107 107),(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),(R Z5198 u90 90),(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,⟨(R u121 (R u114 Z2541 114) 121),(R (R Z5691 u36 36) u100 100),(R u121 (R u114 Z2541 114) 121),(R u121 (R u114 Z2541 114) 121)⟩,⟨Z3649,(R Z7199 u80 80),Z3649,Z3649⟩⟩,⟨⟨(R Z754 u80 80),(R (R Z4792 u76 76) u90 90),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z1765,Z5295,Z1765,Z1765⟩,⟨Z2755,(R Z6716 u80 80),Z2755,Z2755⟩,⟨Z3829,Z7495,Z3829,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3882,Z7558,(R u1 Z7 1)⟩,⟨(R u65 Z840 65),(R (R (R Z4844 u36 36) u76 76) u100 100),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1921 u102 102),(R Z5325 u90 90),(R Z1921 u102 102),(R Z1921 u102 102)⟩,⟨Z2836,Z6760,Z2836,Z2836⟩⟩,⟨⟨(R (R (R Z191 u76 76) u84 84) u100 100),(R Z4150 u84 84),(R Z7766 u28 28),(R (R (R Z191 u76 76) u84 84) u100 100)⟩,⟨(R Z1099 u54 54),Z4981,(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨Z2167,(R (R Z5431 u36 36) u100 100),Z2167,Z2167⟩,⟨Z3117,Z6893,Z3117,Z3117⟩⟩,⟨⟨(R u71 Z367 71),Z4343,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u121 (R u93 Z1280 93) 121),(R Z5120 u84 84),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨(R Z2396 u102 102),Z5625,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3469,Z7064,Z3469,Z3469⟩⟩,⟨⟨(R u93 Z628 93),Z4639,(R u93 Z628 93),(R u93 Z628 93)⟩,⟨(R u93 Z1583 93),(R Z5238 u107 107),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R (R u114 Z2612 114) u122 122),(R Z5748 u102 102),(R (R u114 Z2612 114) u122 122),(R (R u114 Z2612 114) u122 122)⟩,⟨Z3712,Z7275,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R (R Z4002 u36 36) u76 76) u100 100),(R Z7594 u28 28),(R u65 Z25 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z4876 u76 76),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u7 Z1990 7),(R (R (R Z5355 u36 36) u90 90) u100 100),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R Z2904 u54 54) u64 64),Z6799,(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩⟩,⟨⟨Z270,(R Z4211 u102 102),(R Z7831 u119 119),Z270⟩,⟨(R u7 Z1135 7),(R (R Z5000 u36 36) u100 100),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2212,(R (R Z5450 u36 36) u100 100),Z2212,Z2212⟩,⟨(R (R (R Z3261 u119 119) u125 125) u128 128),Z6928,(R (R (R Z3261 u119 119) u125 125) u128 128),(R (R (R Z3261 u119 119) u125 125) u128 128)⟩⟩,⟨⟨(R u65 Z431 65),Z4443,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1376,(R (R Z5145 u84 84) u102 102),Z1376,Z1376⟩,⟨Z2441,(R (R (R Z5659 u36 36) u100 100) u102 102),Z2441,Z2441⟩,⟨Z3521,Z7103,Z3521,Z3521⟩⟩,⟨⟨(R u30 Z666 30),(R Z4734 u76 76),(R u30 Z666 30),(R u30 Z666 30)⟩,⟨(R (R Z1653 u80 80) u94 94),(R (R Z5256 u36 36) u100 100),(R (R Z1653 u80 80) u94 94),(R (R Z1653 u80 80) u94 94)⟩,⟨Z2659,Z5780,Z2659,Z2659⟩,⟨Z3753,Z7392,Z3753,Z3753⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4051 u84 84),Z7639,(R u1 Z41 1)⟩,⟨(R Z968 u84 84),(R Z4917 u84 84),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R Z2053 u36 36),(R Z5375 u90 90),(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R u121 Z2955 121),Z6832,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4272 u90 90) u102 102),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1184,Z5047,Z1184,Z1184⟩,⟨(R (R Z2289 u100 100) u107 107),Z5487,(R (R Z2289 u100 100) u107 107),(R (R Z2289 u100 100) u107 107)⟩,⟨Z3353,Z6979,Z3353,Z3353⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R (R Z4495 u36 36) u100 100),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5176 u84 84),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2481,(R (R (R Z5677 u36 36) u100 100) u107 107),Z2481,Z2481⟩,⟨Z3609,Z7160,Z3609,Z3609⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4775 u76 76) u107 107),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1700 65),Z5276,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u114 Z2694 114),Z5829,(R u114 Z2694 114),(R u114 Z2694 114)⟩,⟨Z3803,(R Z7468 u80 80),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4090,(R Z7742 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1047 u29 29),(R (R Z4941 u90 90) u102 102),(R Z1047 u29 29),(R Z1047 u29 29)⟩,⟨(R u57 Z2099 57),(R Z5394 u90 90),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u57 Z3033 57),Z6871,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4308 u90 90),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1222,(R (R Z5075 u84 84) u90 90),Z1222,Z1222⟩,⟨Z2328,(R (R Z5596 u36 36) u100 100),Z2328,Z2328⟩,⟨Z3413,Z7025,Z3413,Z3413⟩⟩,⟨⟨Z548,Z4586,Z548,Z548⟩,⟨(R u62 (R u30 Z1516 30) 62),(R Z5203 u90 90),(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨(R u121 Z2548 121),(R (R Z5700 u36 36) u100 100),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3665,Z7211,Z3665,Z3665⟩⟩,⟨⟨Z770,(R (R Z4797 u76 76) u90 90),Z770,Z770⟩,⟨Z1791,Z5304,Z1791,Z1791⟩,⟨(R (R Z2769 u119 119) u125 125),Z6731,(R (R Z2769 u119 119) u125 125),(R (R Z2769 u119 119) u125 125)⟩,⟨Z3835,Z7508,Z3835,Z3835⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3886,(R Z7566 u119 119),(R u1 Z13 1)⟩,⟨(R u65 Z849 65),(R (R (R Z4848 u36 36) u76 76) u100 100),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1928,(R Z5342 u90 90),Z1928,Z1928⟩,⟨Z2847,Z6768,Z2847,Z2847⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4176 u84 84),Z7791,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1108,Z4986,Z1108,Z1108⟩,⟨Z2180,Z5435,Z2180,Z2180⟩,⟨(R (R Z3123 u122 122) u128 128),Z6897,(R (R Z3123 u122 122) u128 128),(R (R Z3123 u122 122) u128 128)⟩⟩,⟨⟨(R u1 Z392 1),Z4359,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1341,(R (R (R (R Z5129 u36 36) u84 84) u100 100) u107 107),Z1341,Z1341⟩,⟨Z2407,Z5633,Z2407,Z2407⟩,⟨Z3475,(R Z7075 u80 80),Z3475,Z3475⟩⟩,⟨⟨(R u93 Z637 93),Z4659,(R u93 Z637 93),(R u93 Z637 93)⟩,⟨(R u93 Z1591 93),Z5243,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2623,(R Z5756 u107 107),Z2623,Z2623⟩,⟨Z3718,Z7290,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4012 u76 76),Z7612,(R u65 Z29 65)⟩,⟨Z926,(R Z4884 u76 76),Z926,Z926⟩,⟨(R u7 Z1996 7),(R (R (R Z5360 u36 36) u90 90) u100 100),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2923,(R Z6805 u119 119),Z2923,Z2923⟩⟩,⟨⟨Z294,Z4239,(R Z7839 u119 119),Z294⟩,⟨(R u7 Z1143 7),(R Z5010 u102 102),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2245,(R Z5460 u102 102),Z2245,Z2245⟩,⟨Z3319,(R (R Z6936 u28 28) u80 80),Z3319,Z3319⟩⟩,⟨⟨Z453,Z4463,Z453,Z453⟩,⟨Z1381,(R Z5150 u84 84),Z1381,Z1381⟩,⟨(R Z2450 u107 107),(R (R (R Z5663 u36 36) u100 100) u107 107),(R Z2450 u107 107),(R Z2450 u107 107)⟩,⟨Z3545,(R Z7130 u28 28),Z3545,Z3545⟩⟩,⟨⟨Z687,(R Z4746 u76 76),Z687,Z687⟩,⟨(R (R (R Z1658 u80 80) u94 94) u128 128),(R Z5261 u102 102),(R (R (R Z1658 u80 80) u94 94) u128 128),(R (R (R Z1658 u80 80) u94 94) u128 128)⟩,⟨Z2663,Z5787,Z2663,Z2663⟩,⟨Z3758,(R Z7420 u80 80),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4060 u90 90),Z7676,(R u65 Z62 65)⟩,⟨Z974,Z4924,Z974,Z974⟩,⟨(R (R Z2077 u100 100) u102 102),(R Z5380 u90 90),(R (R Z2077 u100 100) u102 102),(R (R Z2077 u100 100) u102 102)⟩,⟨(R u121 Z2962 121),(R Z6838 u119 119),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4279 u90 90) u107 107),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1195,Z5053,Z1195,Z1195⟩,⟨(R (R (R Z2293 u76 76) u100 100) u107 107),Z5493,(R (R (R Z2293 u76 76) u100 100) u107 107),(R (R (R Z2293 u76 76) u100 100) u107 107)⟩,⟨Z3372,(R Z6993 u28 28),Z3372,Z3372⟩⟩,⟨⟨Z506,(R (R Z4508 u36 36) u100 100),Z506,Z506⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z5188 u84 84),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R (R Z2503 u80 80) u128 128),(R (R Z5682 u36 36) u100 100),(R (R Z2503 u80 80) u128 128),(R (R Z2503 u80 80) u128 128)⟩,⟨Z3620,Z7167,Z3620,Z3620⟩⟩,⟨⟨(R u7 Z723 7),(R Z4781 u76 76),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1706,(R Z5283 u107 107),Z1706,Z1706⟩,⟨Z2719,Z5836,Z2719,Z2719⟩,⟨Z3818,(R Z7477 u80 80),Z3818,Z3818⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4115,(R Z7750 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u93 Z1054 93),(R Z4945 u90 90),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R u121 Z2126 121),(R Z5399 u90 90),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z3048 121),(R Z6880 u119 119),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u7 Z337 7),Z4318,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1229 u84 84),(R (R (R Z5079 u84 84) u90 90) u107 107),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2336,(R Z5600 u102 102),Z2336,Z2336⟩,⟨Z3425,(R Z7033 u119 119),Z3425,Z3425⟩⟩,⟨⟨Z555,(R Z4602 u107 107),Z555,Z555⟩,⟨Z1553,(R Z5207 u90 90),Z1553,Z1553⟩,⟨(R u114 Z2589 114),(R (R Z5704 u36 36) u100 100),(R u114 Z2589 114),(R u114 Z2589 114)⟩,⟨Z3672,Z7220,Z3672,Z3672⟩⟩,⟨⟨Z775,(R (R (R Z4826 u36 36) u76 76) u100 100),Z775,Z775⟩,⟨(R (R Z1815 u100 100) u107 107),Z5310,(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨(R u126 (R u114 Z2803 114) 126),Z6741,(R u126 (R u114 Z2803 114) 126),(R u126 (R u114 Z2803 114) 126)⟩,⟨Z3854,Z7518,Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z3976 u76 76),Z7584,(R u1 Z17 1)⟩,⟨(R u65 Z856 65),(R Z4864 u76 76),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z5347 u90 90),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z2851,(R Z6786 u80 80),Z2851,Z2851⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4187 u84 84),Z7812,(R u71 (R u65 Z221 65) 71)⟩,⟨Z1121,(R (R (R Z4991 u36 36) u100 100) u102 102),Z1121,Z1121⟩,⟨(R Z2187 u122 122),Z5440,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨Z3231,(R Z6902 u80 80),Z3231,Z3231⟩⟩,⟨⟨(R u65 Z415 65),Z4367,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1365 u28 28),(R (R (R Z5134 u36 36) u84 84) u100 100),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2418,Z5645,Z2418,Z2418⟩,⟨Z3500,(R Z7080 u80 80),Z3500,Z3500⟩⟩,⟨⟨Z652,Z4671,Z652,Z652⟩,⟨Z1597,(R (R (R Z5247 u36 36) u100 100) u102 102),Z1597,Z1597⟩,⟨Z2632,Z5761,Z2632,Z2632⟩,⟨Z3727,(R Z7301 u80 80),Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4023 u76 76),(R Z7622 u119 119),(R u65 Z33 65)⟩,⟨Z942,(R Z4895 u76 76),Z942,Z942⟩,⟨(R u71 Z2012 71),(R (R (R Z5364 u90 90) u102 102) u107 107),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R Z2929 u119 119) u128 128),Z6811,(R (R Z2929 u119 119) u128 128),(R (R Z2929 u119 119) u128 128)⟩⟩,⟨⟨(R Z298 u102 102),(R Z4254 u90 90),Z7844,(R Z298 u102 102)⟩,⟨(R u7 Z1149 7),Z5020,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2252,Z5469,Z2252,Z2252⟩,⟨Z3328,(R Z6944 u80 80),Z3328,Z3328⟩⟩,⟨⟨Z462,(R (R Z4474 u36 36) u100 100),Z462,Z462⟩,⟨Z1388,(R (R Z5158 u84 84) u107 107),Z1388,Z1388⟩,⟨Z2454,(R (R Z5668 u36 36) u100 100),Z2454,Z2454⟩,⟨Z3551,Z7139,Z3551,Z3551⟩⟩,⟨⟨(R (R Z702 u80 80) u94 94),(R (R Z4755 u76 76) u84 84),(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨(R u1 Z1672 1),(R Z5266 u102 102),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2671,(R Z5800 u107 107),Z2671,Z2671⟩,⟨Z3763,(R Z7437 u80 80),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4074 u36 36) u100 100),(R Z7695 u28 28),(R u65 Z66 65)⟩,⟨Z982,Z4929,Z982,Z982⟩,⟨(R Z2081 u100 100),(R (R Z5385 u90 90) u107 107),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u57 Z3019 57),(R Z6846 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4286 u90 90),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1201,(R (R (R Z5061 u36 36) u84 84) u100 100),Z1201,Z1201⟩,⟨Z2310,(R (R (R Z5587 u36 36) u100 100) u102 102),Z2310,Z2310⟩,⟨Z3380,(R (R Z7000 u28 28) u119 119),Z3380,Z3380⟩⟩,⟨⟨Z519,(R Z4539 u102 102),Z519,Z519⟩,⟨(R u93 Z1490 93),(R Z5193 u90 90),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2507,(R (R Z5686 u36 36) u100 100),Z2507,Z2507⟩,⟨Z3642,(R Z7189 u80 80),Z3642,Z3642⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z4786 u76 76) u90 90),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R Z1735 u36 36) u50 50),Z5289,(R (R Z1735 u36 36) u50 50),(R (R Z1735 u36 36) u50 50)⟩,⟨(R (R Z2740 u54 54) u61 61),Z5848,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3825,(R Z7486 u80 80),Z3825,Z3825⟩⟩⟩,⟨⟨⟨Z162,(R (R Z4125 u84 84) u90 90),(R Z7754 u28 28),Z162⟩,⟨(R u93 Z1067 93),(R Z4951 u90 90),(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨Z2145,(R Z5409 u90 90),Z2145,Z2145⟩,⟨(R Z3069 u107 107),Z6885,(R Z3069 u107 107),(R Z3069 u107 107)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4326 u102 102),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1233 u84 84),(R (R Z5084 u84 84) u90 90),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨(R Z2346 u125 125),Z5610,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3433,Z7040,Z3433,Z3433⟩⟩,⟨⟨Z564,(R Z4615 u107 107),Z564,Z564⟩,⟨Z1571,Z5214,Z1571,Z1571⟩,⟨(R u114 Z2598 114),(R Z5712 u102 102),(R u114 Z2598 114),(R u114 Z2598 114)⟩,⟨Z3690,(R Z7238 u28 28),Z3690,Z3690⟩⟩,⟨⟨Z782,(R Z4834 u76 76),Z782,Z782⟩,⟨Z1879,(R (R (R Z5315 u36 36) u90 90) u100 100),Z1879,Z1879⟩,⟨(R u126 (R u114 Z2816 114) 126),Z6746,(R u126 (R u114 Z2816 114) 126),(R u126 (R u114 Z2816 114) 126)⟩,⟨Z3861,(R Z7523 u28 28),Z3861,Z3861⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3875,Z7548,(R u1 Z4 1)⟩,⟨(R u1 Z823 1),(R (R (R (R Z4840 u36 36) u76 76) u100 100) u107 107),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1914,(R Z5322 u90 90),Z1914,Z1914⟩,⟨Z2830,(R Z6754 u28 28),Z2830,Z2830⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),(R Z4131 u84 84),(R Z7763 u28 28),(R (R Z188 u76 76) u84 84)⟩,⟨Z1079,Z4965,Z1079,Z1079⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z5415 u90 90),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),Z6890,(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z363 71),Z4337,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u121 Z1276 121),(R (R (R Z5115 u36 36) u84 84) u100 100),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u126 Z2386 126),(R Z5617 u107 107),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3446,Z7051,Z3446,Z3446⟩⟩,⟨⟨Z621,Z4634,Z621,Z621⟩,⟨(R u93 Z1580 93),(R (R Z5235 u36 36) u100 100),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R (R u114 Z2608 114) u122 122),(R Z5728 u102 102),(R (R u114 Z2608 114) u122 122),(R (R u114 Z2608 114) u122 122)⟩,⟨Z3707,(R Z7253 u28 28),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R Z3990 u76 76),(R Z7591 u28 28),(R u65 Z22 65)⟩,⟨(R Z887 u50 50),(R (R Z4871 u76 76) u107 107),(R Z887 u50 50),(R Z887 u50 50)⟩,⟨(R u7 Z1984 7),(R (R (R (R Z5352 u36 36) u90 90) u100 100) u102 102),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2897,Z6793,Z2897,Z2897⟩⟩,⟨⟨Z267,Z4203,Z7827,Z267⟩,⟨(R Z1128 u94 94),(R (R Z4997 u36 36) u100 100),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2204,(R (R Z5446 u36 36) u100 100),Z2204,Z2204⟩,⟨(R (R (R Z3258 u119 119) u125 125) u128 128),(R Z6922 u28 28),(R (R (R Z3258 u119 119) u125 125) u128 128),(R (R (R Z3258 u119 119) u125 125) u128 128)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4434 u107 107),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1373,(R (R Z5140 u84 84) u102 102),Z1373,Z1373⟩,⟨Z2430,(R (R (R Z5655 u36 36) u100 100) u102 102),Z2430,Z2430⟩,⟨Z3510,(R Z7097 u28 28),Z3510,Z3510⟩⟩,⟨⟨(R u30 Z658 30),Z4727,(R u30 Z658 30),(R u30 Z658 30)⟩,⟨Z1614,(R (R Z5253 u36 36) u100 100),Z1614,Z1614⟩,⟨Z2648,Z5772,Z2648,Z2648⟩,⟨Z3738,Z7337,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4042 u76 76),Z7630,(R u1 Z38 1)⟩,⟨(R Z964 u84 84),(R (R (R Z4909 u36 36) u84 84) u100 100),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2030,(R (R Z5371 u90 90) u102 102),Z2030,Z2030⟩,⟨(R u57 Z2946 57),(R Z6817 u119 119),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z309 7),(R (R (R Z4266 u36 36) u90 90) u100 100),(R Z7852 u119 119),(R u7 Z309 7)⟩,⟨(R u71 Z1169 71),Z5038,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2264 u36 36),Z5484,(R Z2264 u36 36),(R Z2264 u36 36)⟩,⟨Z3341,Z6976,Z3341,Z3341⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R (R Z4484 u36 36) u100 100),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨Z1393,(R Z5173 u84 84),Z1393,Z1393⟩,⟨(R (R Z2475 u46 46) u64 64),(R (R (R Z5673 u36 36) u100 100) u107 107),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3577,Z7156,Z3577,Z3577⟩⟩,⟨⟨(R u7 Z710 7),(R Z4771 u76 76),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1694 65),Z5273,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2691 u36 36),Z5818,(R Z2691 u36 36),(R Z2691 u36 36)⟩,⟨Z3799,(R (R Z7450 u28 28) u80 80),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4084,(R Z7732 u119 119),(R u65 Z71 65)⟩,⟨Z1023,(R Z4937 u90 90),Z1023,Z1023⟩,⟨(R u57 Z2091 57),(R Z5390 u90 90),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u57 Z3030 57),Z6866,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4304 u90 90),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1210,(R Z5070 u84 84),Z1210,Z1210⟩,⟨Z2323,(R (R Z5593 u36 36) u100 100),Z2323,Z2323⟩,⟨Z3388,Z7019,Z3388,Z3388⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),Z4559,(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨(R (R u93 Z1499 93) u125 125),(R (R Z5199 u90 90) u107 107),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u121 (R u114 Z2542 114) 121),(R (R Z5692 u36 36) u100 100),(R u121 (R u114 Z2542 114) 121),(R u121 (R u114 Z2542 114) 121)⟩,⟨Z3651,(R Z7200 u80 80),Z3651,Z3651⟩⟩,⟨⟨Z761,(R (R Z4794 u76 76) u90 90),Z761,Z761⟩,⟨(R Z1787 u36 36),Z5296,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2764,Z6720,Z2764,Z2764⟩,⟨Z3830,Z7497,Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3883,Z7561,(R u1 Z9 1)⟩,⟨(R u65 Z843 65),(R (R (R Z4845 u36 36) u76 76) u100 100),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1922 u102 102),(R Z5326 u90 90),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2838,Z6761,Z2838,Z2838⟩⟩,⟨⟨(R (R (R Z192 u76 76) u84 84) u100 100),(R (R Z4154 u84 84) u107 107),(R (R Z7767 u28 28) u119 119),(R (R (R Z192 u76 76) u84 84) u100 100)⟩,⟨Z1103,(R Z4982 u107 107),Z1103,Z1103⟩,⟨Z2171,(R Z5432 u102 102),Z2171,Z2171⟩,⟨(R (R Z3118 u122 122) u128 128),Z6894,(R (R Z3118 u122 122) u128 128),(R (R Z3118 u122 122) u128 128)⟩⟩,⟨⟨(R u71 Z370 71),Z4353,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u30 Z1294 30),(R Z5125 u84 84),(R u30 Z1294 30),(R u30 Z1294 30)⟩,⟨Z2401,Z5627,Z2401,Z2401⟩,⟨Z3470,(R Z7067 u119 119),Z3470,Z3470⟩⟩,⟨⟨(R u93 Z631 93),Z4643,(R u93 Z631 93),(R u93 Z631 93)⟩,⟨Z1584,Z5239,Z1584,Z1584⟩,⟨Z2613,(R Z5752 u102 102),Z2613,Z2613⟩,⟨Z3713,Z7281,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R (R Z4003 u36 36) u76 76) u100 100),(R Z7595 u28 28),(R u65 Z26 65)⟩,⟨Z917,(R Z4878 u76 76),Z917,Z917⟩,⟨(R u7 Z1992 7),(R (R (R Z5356 u36 36) u90 90) u100 100),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2916,Z6800,Z2916,Z2916⟩⟩,⟨⟨Z271,Z4215,Z7833,Z271⟩,⟨(R u7 Z1137 7),(R (R Z5001 u36 36) u100 100),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2213,(R (R Z5451 u36 36) u100 100),Z2213,Z2213⟩,⟨(R (R Z3263 u119 119) u125 125),(R Z6931 u119 119),(R (R Z3263 u119 119) u125 125),(R (R Z3263 u119 119) u125 125)⟩⟩,⟨⟨Z436,Z4455,Z436,Z436⟩,⟨Z1377,(R (R Z5146 u84 84) u102 102),Z1377,Z1377⟩,⟨Z2443,(R (R (R Z5660 u36 36) u100 100) u102 102),Z2443,Z2443⟩,⟨Z3524,Z7105,Z3524,Z3524⟩⟩,⟨⟨(R u30 Z669 30),(R (R Z4735 u76 76) u90 90),(R u30 Z669 30),(R u30 Z669 30)⟩,⟨(R (R Z1654 u94 94) u128 128),(R (R Z5257 u36 36) u100 100),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R Z2660 u119 119),Z5782,(R Z2660 u119 119),(R Z2660 u119 119)⟩,⟨Z3754,(R (R Z7413 u28 28) u80 80),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4052 u84 84),(R Z7648 u28 28),(R u1 Z42 1)⟩,⟨Z969,(R Z4919 u84 84),Z969,Z969⟩,⟨Z2054,(R Z5377 u90 90),Z2054,Z2054⟩,⟨(R u121 Z2956 121),Z6833,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4275 u90 90),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1187,Z5048,Z1187,Z1187⟩,⟨(R (R (R Z2290 u76 76) u100 100) u107 107),Z5490,(R (R (R Z2290 u76 76) u100 100) u107 107),(R (R (R Z2290 u76 76) u100 100) u107 107)⟩,⟨Z3355,(R Z6981 u119 119),Z3355,Z3355⟩⟩,⟨⟨Z493,(R (R Z4500 u36 36) u100 100),Z493,Z493⟩,⟨(R (R Z1443 u76 76) u90 90),(R Z5184 u84 84),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨Z2482,(R (R (R Z5678 u36 36) u100 100) u107 107),Z2482,Z2482⟩,⟨Z3610,Z7161,Z3610,Z3610⟩⟩,⟨⟨(R u7 Z719 7),(R Z4776 u76 76),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1701 65),(R Z5277 u107 107),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2697,Z5831,Z2697,Z2697⟩,⟨Z3805,(R Z7470 u80 80),Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4091,(R Z7743 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1049 u29 29),(R Z4942 u90 90),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R u121 Z2115 121),(R Z5395 u90 90),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z3034 57),Z6875,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z334,(R Z4310 u90 90),Z334,Z334⟩,⟨Z1223,(R (R (R (R Z5076 u36 36) u84 84) u90 90) u100 100),Z1223,Z1223⟩,⟨Z2330,(R (R Z5597 u36 36) u100 100),Z2330,Z2330⟩,⟨Z3415,(R Z7026 u119 119),Z3415,Z3415⟩⟩,⟨⟨Z550,(R Z4590 u107 107),Z550,Z550⟩,⟨(R u62 (R u30 Z1518 30) 62),(R Z5204 u90 90),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨(R u121 Z2550 121),(R (R Z5701 u36 36) u100 100),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3668,Z7213,Z3668,Z3668⟩⟩,⟨⟨Z771,(R Z4800 u76 76),Z771,Z771⟩,⟨Z1803,Z5307,Z1803,Z1803⟩,⟨(R Z2770 u125 125),(R Z6733 u80 80),(R Z2770 u125 125),(R Z2770 u125 125)⟩,⟨Z3837,(R Z7512 u28 28),Z3837,Z3837⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3898,(R Z7568 u28 28),(R u1 Z14 1)⟩,⟨(R u65 Z851 65),(R (R (R Z4850 u76 76) u102 102) u107 107),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1931,(R (R Z5343 u90 90) u107 107),Z1931,Z1931⟩,⟨Z2848,(R Z6780 u80 80),Z2848,Z2848⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4177 u84 84),Z7792,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1112,Z4987,Z1112,Z1112⟩,⟨(R Z2183 u122 122),Z5436,(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R u126 Z3207 126),Z6898,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u1 Z395 1),Z4362,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1358,(R (R (R Z5130 u36 36) u84 84) u100 100),Z1358,Z1358⟩,⟨Z2408,Z5634,Z2408,Z2408⟩,⟨Z3489,(R Z7076 u80 80),Z3489,Z3489⟩⟩,⟨⟨(R u93 Z641 93),Z4663,(R u93 Z641 93),(R u93 Z641 93)⟩,⟨(R u93 Z1592 93),Z5244,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨Z2625,(R Z5758 u107 107),Z2625,Z2625⟩,⟨Z3719,(R Z7291 u119 119),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4014 u76 76) u107 107),Z7614,(R u65 Z30 65)⟩,⟨Z935,(R Z4887 u76 76),Z935,Z935⟩,⟨(R u7 Z1997 7),(R (R (R Z5361 u36 36) u90 90) u100 100),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R Z2925 u119 119) u128 128),Z6806,(R (R Z2925 u119 119) u128 128),(R (R Z2925 u119 119) u128 128)⟩⟩,⟨⟨(R Z295 u102 102),Z4243,Z7840,(R Z295 u102 102)⟩,⟨(R u7 Z1145 7),Z5016,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2246,(R Z5461 u102 102),Z2246,Z2246⟩,⟨Z3321,(R Z6939 u80 80),Z3321,Z3321⟩⟩,⟨⟨Z456,Z4464,Z456,Z456⟩,⟨Z1384,(R Z5153 u84 84),Z1384,Z1384⟩,⟨Z2451,(R (R Z5664 u36 36) u100 100),Z2451,Z2451⟩,⟨Z3546,(R Z7133 u28 28),Z3546,Z3546⟩⟩,⟨⟨Z696,(R Z4747 u76 76),Z696,Z696⟩,⟨Z1659,(R Z5263 u102 102),Z1659,Z1659⟩,⟨(R Z2664 u119 119),(R Z5791 u107 107),(R Z2664 u119 119),(R Z2664 u119 119)⟩,⟨Z3759,(R Z7421 u80 80),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4063,(R Z7691 u28 28),(R u65 Z63 65)⟩,⟨Z976,(R (R Z4925 u36 36) u100 100),Z976,Z976⟩,⟨(R (R Z2078 u100 100) u102 102),(R Z5381 u90 90),(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,⟨(R u121 Z2963 121),(R Z6839 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4282 u90 90),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1197,Z5056,Z1197,Z1197⟩,⟨(R (R Z2294 u76 76) u100 100),Z5503,(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,⟨Z3373,(R Z6995 u28 28),Z3373,Z3373⟩⟩,⟨⟨Z514,(R (R Z4510 u36 36) u100 100),Z514,Z514⟩,⟨(R u93 Z1484 93),(R Z5189 u84 84),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R (R Z2504 u80 80) u128 128),(R (R Z5683 u36 36) u100 100),(R (R Z2504 u80 80) u128 128),(R (R Z2504 u80 80) u128 128)⟩,⟨Z3632,Z7168,Z3632,Z3632⟩⟩,⟨⟨(R u7 Z725 7),(R Z4782 u76 76),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1712,(R Z5284 u107 107),Z1712,Z1712⟩,⟨Z2731,Z5837,Z2731,Z2731⟩,⟨Z3821,(R Z7483 u80 80),Z3821,Z3821⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4116,(R Z7751 u28 28),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1056,(R Z4947 u90 90),Z1056,Z1056⟩,⟨(R u121 Z2128 121),(R Z5400 u90 90),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z3055 121),Z6881,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u7 Z338 7),Z4319,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1230 u84 84),(R (R Z5080 u84 84) u90 90),(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨(R Z2342 u125 125),(R Z5601 u102 102),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3427,Z7034,Z3427,Z3427⟩⟩,⟨⟨Z557,(R Z4607 u107 107),Z557,Z557⟩,⟨Z1560,Z5209,Z1560,Z1560⟩,⟨(R u114 Z2590 114),(R (R Z5705 u36 36) u100 100),(R u114 Z2590 114),(R u114 Z2590 114)⟩,⟨Z3675,Z7223,Z3675,Z3675⟩⟩,⟨⟨Z777,(R (R Z4829 u76 76) u107 107),Z777,Z777⟩,⟨(R (R Z1816 u100 100) u107 107),Z5311,(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨(R u126 Z2807 126),Z6742,(R u126 Z2807 126),(R u126 Z2807 126)⟩,⟨Z3858,Z7520,Z3858,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z3978 u76 76) u84 84),Z7586,(R u1 Z18 1)⟩,⟨Z859,(R Z4866 u76 76),Z859,Z859⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5348 u90 90),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2878,(R Z6787 u80 80),Z2878,Z2878⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4188 u84 84),Z7819,(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1123 u94 94),(R (R Z4992 u36 36) u100 100),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R Z2188 u122 122),Z5441,(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨(R (R Z3232 u61 61) u64 64),Z6906,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4422 u36 36) u100 100),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1368,(R (R (R Z5135 u36 36) u84 84) u100 100),Z1368,Z1368⟩,⟨Z2422,Z5648,Z2422,Z2422⟩,⟨Z3501,(R (R Z7081 u80 80) u119 119),Z3501,Z3501⟩⟩,⟨⟨Z653,Z4696,Z653,Z653⟩,⟨Z1598,(R (R Z5248 u36 36) u100 100),Z1598,Z1598⟩,⟨Z2635,Z5765,Z2635,Z2635⟩,⟨Z3729,(R Z7303 u80 80),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4030 u76 76),Z7623,(R u65 Z34 65)⟩,⟨Z943,(R Z4897 u76 76),Z943,Z943⟩,⟨(R u71 Z2016 71),(R (R Z5365 u90 90) u102 102),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R Z2930 u128 128),Z6812,(R Z2930 u128 128),(R Z2930 u128 128)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4261 u90 90),(R Z7845 u119 119),(R u7 Z302 7)⟩,⟨(R u71 Z1158 71),(R Z5024 u107 107),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2254,Z5470,Z2254,Z2254⟩,⟨Z3333,Z6955,Z3333,Z3333⟩⟩,⟨⟨Z473,(R (R (R Z4477 u36 36) u100 100) u107 107),Z473,Z473⟩,⟨Z1389,(R Z5167 u84 84),Z1389,Z1389⟩,⟨Z2459,(R (R Z5669 u36 36) u100 100),Z2459,Z2459⟩,⟨Z3564,Z7146,Z3564,Z3564⟩⟩,⟨⟨(R Z703 u94 94),(R (R (R (R Z4756 u36 36) u76 76) u84 84) u100 100),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u1 Z1674 1),(R Z5267 u102 102),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2673,(R Z5807 u107 107),Z2673,Z2673⟩,⟨Z3784,(R Z7439 u80 80),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4075 u36 36) u100 100),Z7712,(R u65 Z67 65)⟩,⟨Z983,Z4932,Z983,Z983⟩,⟨(R (R Z2082 u100 100) u102 102),(R (R Z5386 u90 90) u107 107),(R (R Z2082 u100 100) u102 102),(R (R Z2082 u100 100) u102 102)⟩,⟨(R u57 Z3020 57),Z6852,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4288 u90 90),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1203,(R (R Z5062 u84 84) u102 102),Z1203,Z1203⟩,⟨(R (R Z2316 u46 46) u61 61),(R (R Z5588 u36 36) u100 100),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3382,Z7003,Z3382,Z3382⟩⟩,⟨⟨Z531,(R Z4543 u102 102),Z531,Z531⟩,⟨(R (R (R u93 Z1495 93) u94 94) u125 125),(R Z5195 u90 90),(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R (R u93 Z1495 93) u94 94) u125 125)⟩,⟨(R u57 Z2518 57),(R (R Z5688 u36 36) u100 100),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3644,(R (R Z7192 u28 28) u80 80),Z3644,Z3644⟩⟩,⟨⟨(R u71 Z748 71),(R (R (R (R Z4787 u36 36) u76 76) u90 90) u100 100),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u114 Z1746 114),Z5290,(R u114 Z1746 114),(R u114 Z1746 114)⟩,⟨(R (R Z2741 u54 54) u61 61),Z5852,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3826,Z7490,Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),(R (R Z4126 u84 84) u90 90),(R Z7755 u28 28),(R Z163 u36 36)⟩,⟨Z1072,Z4953,Z1072,Z1072⟩,⟨Z2151,(R Z5410 u90 90),Z2151,Z2151⟩,⟨Z3071,(R Z6886 u80 80),Z3071,Z3071⟩⟩,⟨⟨(R u7 Z342 7),(R Z4327 u102 102),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1234 u84 84),(R (R Z5085 u84 84) u90 90),(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨(R Z2347 u125 125),Z5612,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3439,(R Z7043 u28 28),Z3439,Z3439⟩⟩,⟨⟨(R Z569 u28 28),(R Z4618 u107 107),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨(R Z1574 u29 29),Z5218,(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨(R u114 Z2599 114),(R Z5714 u102 102),(R u114 Z2599 114),(R u114 Z2599 114)⟩,⟨Z3691,Z7240,Z3691,Z3691⟩⟩,⟨⟨Z783,(R Z4836 u76 76),Z783,Z783⟩,⟨Z1893,(R (R Z5316 u90 90) u102 102),Z1893,Z1893⟩,⟨Z2826,(R Z6749 u80 80),Z2826,Z2826⟩,⟨Z3862,(R Z7527 u28 28),Z3862,Z3862⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3880,Z7550,(R u1 Z5 1)⟩,⟨(R u1 Z825 1),(R (R (R Z4841 u36 36) u76 76) u100 100),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R Z1919 u102 102),(R Z5323 u90 90),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2832,Z6757,Z2832,Z2832⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),(R (R (R Z4142 u36 36) u84 84) u100 100),(R Z7764 u28 28),(R (R Z189 u76 76) u100 100)⟩,⟨Z1082,(R (R Z4979 u36 36) u100 100),Z1082,Z1082⟩,⟨Z2164,(R Z5416 u90 90),Z2164,Z2164⟩,⟨Z3105,(R Z6891 u28 28),Z3105,Z3105⟩⟩,⟨⟨(R u71 Z364 71),Z4338,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u121 Z1277 121),(R Z5117 u84 84),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u126 Z2390 126),(R Z5618 u107 107),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3447,(R Z7058 u28 28),Z3447,Z3447⟩⟩,⟨⟨(R Z623 u29 29),Z4635,(R Z623 u29 29),(R Z623 u29 29)⟩,⟨(R u93 Z1581 93),(R Z5236 u102 102),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R (R u114 Z2610 114) u122 122),(R Z5729 u102 102),(R (R u114 Z2610 114) u122 122),(R (R u114 Z2610 114) u122 122)⟩,⟨Z3708,(R Z7254 u28 28),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z3998 u76 76),(R Z7592 u28 28),(R u65 Z23 65)⟩,⟨(R u114 Z897 114),(R (R Z4872 u76 76) u107 107),(R u114 Z897 114),(R u114 Z897 114)⟩,⟨(R u7 Z1986 7),(R (R (R Z5353 u36 36) u90 90) u100 100),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R Z2899 u54 54) u64 64),Z6795,(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩⟩,⟨⟨Z268,(R (R Z4206 u36 36) u100 100),(R Z7829 u119 119),Z268⟩,⟨Z1129,(R (R Z4998 u36 36) u100 100),Z1129,Z1129⟩,⟨Z2207,(R (R Z5447 u36 36) u100 100),Z2207,Z2207⟩,⟨(R (R (R Z3259 u119 119) u125 125) u128 128),Z6925,(R (R (R Z3259 u119 119) u125 125) u128 128),(R (R (R Z3259 u119 119) u125 125) u128 128)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4435 u107 107),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1374,(R (R Z5141 u84 84) u102 102),Z1374,Z1374⟩,⟨Z2435,(R (R (R Z5656 u36 36) u100 100) u102 102),Z2435,Z2435⟩,⟨Z3517,Z7100,Z3517,Z3517⟩⟩,⟨⟨Z663,Z4730,Z663,Z663⟩,⟨(R u30 Z1620 30),(R (R Z5254 u36 36) u100 100),(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨Z2649,Z5773,Z2649,Z2649⟩,⟨Z3739,Z7347,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4043 u76 76),(R Z7631 u119 119),(R u1 Z39 1)⟩,⟨(R Z966 u84 84),(R Z4911 u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2044,(R (R Z5372 u90 90) u102 102),Z2044,Z2044⟩,⟨(R u57 Z2947 57),Z6822,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z314 7),(R (R (R Z4267 u36 36) u90 90) u100 100),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u71 Z1172 71),Z5040,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2267 u36 36),Z5485,(R Z2267 u36 36),(R Z2267 u36 36)⟩,⟨Z3351,Z6977,Z3351,Z3351⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R (R Z4486 u36 36) u100 100),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨Z1427,(R Z5174 u84 84),Z1427,Z1427⟩,⟨(R (R Z2477 u46 46) u64 64),(R (R (R Z5675 u36 36) u100 100) u107 107),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3579,Z7158,Z3579,Z3579⟩⟩,⟨⟨(R u7 Z713 7),(R (R (R Z4772 u36 36) u76 76) u100 100),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1695 65),Z5274,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2692 u36 36) u50 50),Z5819,(R (R Z2692 u36 36) u50 50),(R (R Z2692 u36 36) u50 50)⟩,⟨Z3800,(R (R Z7451 u28 28) u80 80),Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4086 u107 107),(R Z7735 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1044 u29 29),(R Z4939 u90 90),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R u57 Z2093 57),(R Z5392 u90 90),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u57 Z3031 57),Z6867,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4306 u90 90),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1212,(R Z5072 u84 84),Z1212,Z1212⟩,⟨Z2325,(R (R Z5594 u36 36) u100 100),Z2325,Z2325⟩,⟨Z3390,Z7020,Z3390,Z3390⟩⟩,⟨⟨(R Z545 u107 107),Z4570,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R u62 (R u30 Z1513 30) 62),(R Z5200 u90 90),(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨(R u121 Z2544 121),(R (R Z5698 u36 36) u100 100),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3661,Z7202,Z3661,Z3661⟩⟩,⟨⟨Z762,(R (R Z4795 u76 76) u90 90),Z762,Z762⟩,⟨(R Z1788 u36 36),Z5297,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R (R Z2766 u119 119) u125 125),Z6724,(R (R Z2766 u119 119) u125 125),(R (R Z2766 u119 119) u125 125)⟩,⟨Z3831,Z7499,Z3831,Z3831⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3884,(R Z7563 u119 119),(R u1 Z11 1)⟩,⟨(R u65 Z845 65),(R (R (R Z4846 u36 36) u76 76) u100 100),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1923,(R (R (R Z5340 u36 36) u90 90) u100 100),Z1923,Z1923⟩,⟨Z2839,Z6762,Z2839,Z2839⟩⟩,⟨⟨(R (R (R Z193 u76 76) u84 84) u100 100),(R Z4170 u84 84),(R (R Z7768 u28 28) u119 119),(R (R (R Z193 u76 76) u84 84) u100 100)⟩,⟨Z1105,Z4983,Z1105,Z1105⟩,⟨Z2173,Z5433,Z2173,Z2173⟩,⟨(R (R Z3119 u122 122) u128 128),Z6895,(R (R Z3119 u122 122) u128 128),(R (R Z3119 u122 122) u128 128)⟩⟩,⟨⟨Z387,Z4355,Z387,Z387⟩,⟨(R u30 Z1305 30),(R (R (R (R Z5127 u36 36) u84 84) u100 100) u102 102),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨Z2402,Z5628,Z2402,Z2402⟩,⟨Z3471,(R Z7069 u80 80),Z3471,Z3471⟩⟩,⟨⟨Z632,Z4646,Z632,Z632⟩,⟨Z1586,Z5240,Z1586,Z1586⟩,⟨Z2619,(R Z5753 u107 107),Z2619,Z2619⟩,⟨Z3715,Z7283,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4010 u76 76),(R (R Z7596 u28 28) u119 119),(R u65 Z27 65)⟩,⟨Z919,(R Z4880 u76 76),Z919,Z919⟩,⟨(R u7 Z1993 7),(R (R (R Z5358 u36 36) u90 90) u100 100),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2917,Z6802,Z2917,Z2917⟩⟩,⟨⟨Z287,Z4223,Z7837,Z287⟩,⟨(R u7 Z1139 7),(R Z5002 u102 102),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2242,(R (R Z5452 u36 36) u100 100),Z2242,Z2242⟩,⟨Z3317,(R Z6934 u80 80),Z3317,Z3317⟩⟩,⟨⟨Z440,Z4459,Z440,Z440⟩,⟨Z1378,(R (R Z5148 u84 84) u107 107),Z1378,Z1378⟩,⟨(R Z2448 u107 107),(R (R (R Z5661 u36 36) u100 100) u102 102),(R Z2448 u107 107),(R Z2448 u107 107)⟩,⟨Z3525,Z7107,Z3525,Z3525⟩⟩,⟨⟨Z683,(R Z4736 u76 76),Z683,Z683⟩,⟨(R (R (R Z1655 u80 80) u94 94) u128 128),(R Z5258 u102 102),(R (R (R Z1655 u80 80) u94 94) u128 128),(R (R (R Z1655 u80 80) u94 94) u128 128)⟩,⟨(R Z2661 u119 119),Z5783,(R Z2661 u119 119),(R Z2661 u119 119)⟩,⟨Z3756,(R Z7418 u80 80),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4058 u90 90),(R Z7649 u28 28),(R u1 Z43 1)⟩,⟨Z971,(R Z4921 u90 90),Z971,Z971⟩,⟨(R Z2055 u36 36),(R Z5378 u90 90),(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u121 Z2957 121),Z6835,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4276 u90 90),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1189,Z5049,Z1189,Z1189⟩,⟨(R (R Z2291 u76 76) u107 107),Z5491,(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,⟨Z3357,Z6988,Z3357,Z3357⟩⟩,⟨⟨Z497,(R (R Z4504 u36 36) u100 100),Z497,Z497⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R Z5186 u84 84),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨Z2485,(R (R (R Z5679 u36 36) u100 100) u107 107),Z2485,Z2485⟩,⟨Z3611,(R Z7162 u119 119),Z3611,Z3611⟩⟩,⟨⟨(R u7 Z720 7),(R Z4777 u76 76),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1703 65),(R Z5278 u107 107),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u114 Z2703 114),Z5832,(R u114 Z2703 114),(R u114 Z2703 114)⟩,⟨Z3806,(R Z7471 u80 80),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4104,(R Z7744 u28 28),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u93 Z1051 93),(R (R Z4943 u90 90) u107 107),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R u121 Z2117 121),(R Z5396 u90 90),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z3045 121),Z6878,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4311 u90 90),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1224,(R (R (R Z5077 u84 84) u90 90) u102 102),Z1224,Z1224⟩,⟨Z2332,(R Z5598 u102 102),Z2332,Z2332⟩,⟨Z3422,Z7031,Z3422,Z3422⟩⟩,⟨⟨Z551,(R Z4591 u107 107),Z551,Z551⟩,⟨(R u62 (R u30 Z1519 30) 62),(R Z5205 u90 90),(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨(R u121 Z2551 121),(R (R Z5702 u36 36) u100 100),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3670,Z7216,Z3670,Z3670⟩⟩,⟨⟨Z773,(R (R (R Z4801 u36 36) u76 76) u100 100),Z773,Z773⟩,⟨(R (R Z1813 u100 100) u107 107),Z5308,(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨(R (R Z2771 u119 119) u125 125),Z6735,(R (R Z2771 u119 119) u125 125),(R (R Z2771 u119 119) u125 125)⟩,⟨Z3840,Z7515,Z3840,Z3840⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z3974 u76 76),(R Z7578 u28 28),(R u1 Z15 1)⟩,⟨(R u65 Z853 65),(R (R Z4854 u76 76) u102 102),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1937,(R Z5344 u90 90),Z1937,Z1937⟩,⟨Z2849,(R Z6782 u80 80),Z2849,Z2849⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4179 u84 84),Z7797,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1114,Z4989,Z1114,Z1114⟩,⟨(R Z2185 u122 122),Z5438,(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),Z6899,(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128)⟩⟩,⟨⟨(R u1 Z396 1),Z4365,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R Z1363 u28 28),(R (R (R Z5131 u36 36) u84 84) u100 100),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2411,Z5636,Z2411,Z2411⟩,⟨Z3491,(R Z7078 u80 80),Z3491,Z3491⟩⟩,⟨⟨(R u93 Z644 93),Z4667,(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R u93 Z1594 93),Z5245,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2629,(R Z5759 u107 107),Z2629,Z2629⟩,⟨Z3722,(R Z7292 u119 119),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4018 u76 76),Z7615,(R u65 Z31 65)⟩,⟨Z938,(R Z4888 u76 76),Z938,Z938⟩,⟨(R u71 Z2007 71),(R (R (R Z5362 u36 36) u90 90) u100 100),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R Z2926 u119 119) u128 128),Z6807,(R (R Z2926 u119 119) u128 128),(R (R Z2926 u119 119) u128 128)⟩⟩,⟨⟨(R Z296 u102 102),Z4247,(R Z7842 u119 119),(R Z296 u102 102)⟩,⟨(R u7 Z1146 7),Z5017,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2248,(R Z5462 u102 102),Z2248,Z2248⟩,⟨Z3322,(R Z6940 u80 80),Z3322,Z3322⟩⟩,⟨⟨Z459,Z4466,Z459,Z459⟩,⟨Z1386,(R Z5154 u84 84),Z1386,Z1386⟩,⟨(R Z2452 u107 107),(R (R Z5665 u36 36) u100 100),(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3547,(R Z7134 u28 28),Z3547,Z3547⟩⟩,⟨⟨(R (R Z699 u80 80) u94 94),(R Z4749 u76 76),(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨(R u1 Z1663 1),(R Z5264 u102 102),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2665 u119 119),(R Z5794 u107 107),(R Z2665 u119 119),(R Z2665 u119 119)⟩,⟨Z3760,(R (R Z7434 u28 28) u80 80),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4070,(R Z7693 u28 28),(R u65 Z64 65)⟩,⟨Z977,Z4927,Z977,Z977⟩,⟨(R (R Z2079 u100 100) u102 102),(R (R Z5382 u90 90) u107 107),(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z6844 u28 28),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4283 u90 90),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1198,(R (R Z5057 u84 84) u90 90),Z1198,Z1198⟩,⟨Z2295,Z5505,Z2295,Z2295⟩,⟨Z3375,(R Z6996 u28 28),Z3375,Z3375⟩⟩,⟨⟨Z515,(R (R Z4511 u36 36) u100 100),Z515,Z515⟩,⟨(R u93 Z1485 93),(R Z5191 u84 84),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R (R Z2505 u80 80) u128 128),(R (R Z5684 u36 36) u100 100),(R (R Z2505 u80 80) u128 128),(R (R Z2505 u80 80) u128 128)⟩,⟨Z3633,Z7170,Z3633,Z3633⟩⟩,⟨⟨(R u71 Z742 71),(R Z4783 u76 76),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1730,Z5285,Z1730,Z1730⟩,⟨Z2732,Z5845,Z2732,Z2732⟩,⟨Z3823,(R Z7484 u80 80),Z3823,Z3823⟩⟩⟩,⟨⟨⟨Z141,Z4118,(R Z7752 u28 28),Z141⟩,⟨(R u93 Z1058 93),(R Z4948 u90 90),(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨(R Z2131 u107 107),(R Z5401 u90 90),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R u121 Z3057 121),(R Z6883 u119 119),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4322 u36 36) u100 100),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1231 u84 84),(R (R Z5081 u84 84) u90 90),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R Z2344 u125 125),(R Z5608 u107 107),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3428,(R Z7035 u119 119),Z3428,Z3428⟩⟩,⟨⟨Z559,(R Z4611 u107 107),Z559,Z559⟩,⟨Z1562,(R (R Z5210 u36 36) u100 100),Z1562,Z1562⟩,⟨(R u114 Z2592 114),(R (R Z5706 u36 36) u100 100),(R u114 Z2592 114),(R u114 Z2592 114)⟩,⟨Z3677,Z7224,Z3677,Z3677⟩⟩,⟨⟨Z779,(R Z4830 u76 76),Z779,Z779⟩,⟨(R Z1817 u107 107),Z5312,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u126 (R u114 Z2809 114) 126),Z6744,(R u126 (R u114 Z2809 114) 126),(R u126 (R u114 Z2809 114) 126)⟩,⟨Z3859,(R Z7521 u119 119),Z3859,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z3980 u76 76) u84 84),(R Z7588 u28 28),(R u65 Z19 65)⟩,⟨Z864,(R Z4867 u76 76),Z864,Z864⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z5349 u90 90),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨Z2884,(R Z6789 u80 80),Z2884,Z2884⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4191 u90 90),Z7820,(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1124 u94 94),(R (R (R Z4993 u36 36) u100 100) u107 107),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2194,(R (R (R Z5443 u36 36) u100 100) u102 102),Z2194,Z2194⟩,⟨(R (R Z3233 u61 61) u64 64),Z6915,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4427 u102 102),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1369,(R (R (R Z5136 u36 36) u84 84) u100 100),Z1369,Z1369⟩,⟨Z2423,Z5649,Z2423,Z2423⟩,⟨Z3503,Z7082,Z3503,Z3503⟩⟩,⟨⟨Z654,Z4704,Z654,Z654⟩,⟨Z1604,(R (R (R Z5249 u36 36) u100 100) u107 107),Z1604,Z1604⟩,⟨Z2642,Z5766,Z2642,Z2642⟩,⟨Z3733,Z7314,Z3733,Z3733⟩⟩⟩,⟨⟨⟨Z35,(R Z4034 u76 76),Z7624,Z35⟩,⟨Z956,(R (R Z4905 u84 84) u90 90),Z956,Z956⟩,⟨(R u71 Z2018 71),(R (R Z5366 u90 90) u102 102),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z2939 57),Z6814,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4262 u90 90),Z7849,(R u7 Z304 7)⟩,⟨(R u71 Z1161 71),Z5031,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2255,Z5472,Z2255,Z2255⟩,⟨Z3335,(R Z6961 u28 28),Z3335,Z3335⟩⟩,⟨⟨Z484,(R (R (R Z4478 u36 36) u100 100) u107 107),Z484,Z484⟩,⟨Z1390,(R Z5169 u84 84),Z1390,Z1390⟩,⟨Z2461,(R (R Z5670 u36 36) u100 100),Z2461,Z2461⟩,⟨Z3572,Z7147,Z3572,Z3572⟩⟩,⟨⟨(R (R Z704 u80 80) u94 94),(R (R Z4761 u76 76) u84 84),(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,⟨(R u1 Z1675 1),Z5269,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2675,(R Z5810 u107 107),Z2675,Z2675⟩,⟨Z3786,(R Z7440 u80 80),Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4076 u36 36) u100 100),Z7714,(R u65 Z68 65)⟩,⟨Z986,Z4933,Z986,Z986⟩,⟨Z2083,(R (R Z5387 u90 90) u107 107),Z2083,Z2083⟩,⟨(R u57 Z3021 57),Z6856,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4294 u90 90),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1205,(R Z5063 u84 84),Z1205,Z1205⟩,⟨(R (R Z2318 u46 46) u61 61),(R (R (R Z5589 u36 36) u100 100) u107 107),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3384,Z7005,Z3384,Z3384⟩⟩,⟨⟨(R Z540 u76 76),(R Z4551 u102 102),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R (R Z5196 u36 36) u90 90) u100 100),(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R (R u93 Z1496 93) u94 94) u125 125)⟩,⟨(R u121 (R u114 Z2535 114) 121),(R (R Z5689 u36 36) u100 100),(R u121 (R u114 Z2535 114) 121),(R u121 (R u114 Z2535 114) 121)⟩,⟨Z3645,(R Z7195 u80 80),Z3645,Z3645⟩⟩,⟨⟨(R u71 Z749 71),(R (R (R Z4790 u76 76) u90 90) u107 107),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u114 Z1758 114),Z5291,(R u114 Z1758 114),(R u114 Z1758 114)⟩,⟨(R (R Z2743 u54 54) u61 61),Z5868,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨Z3827,(R Z7491 u28 28),Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),(R (R Z4127 u84 84) u90 90),(R Z7757 u28 28),(R Z164 u36 36)⟩,⟨Z1076,(R (R Z4954 u36 36) u100 100),Z1076,Z1076⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z5411 u90 90),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R (R Z3092 u58 58) u64 64),Z6887,(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z343 7),Z4330,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1235,(R (R Z5086 u84 84) u90 90),Z1235,Z1235⟩,⟨(R u126 Z2377 126),Z5613,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3441,Z7046,Z3441,Z3441⟩⟩,⟨⟨(R Z570 u28 28),(R Z4619 u107 107),(R Z570 u28 28),(R Z570 u28 28)⟩,⟨(R Z1577 u29 29),Z5219,(R Z1577 u29 29),(R Z1577 u29 29)⟩,⟨(R u114 Z2602 114),(R (R Z5717 u102 102) u107 107),(R u114 Z2602 114),(R u114 Z2602 114)⟩,⟨Z3692,Z7241,Z3692,Z3692⟩⟩,⟨⟨Z811,(R Z4837 u76 76),Z811,Z811⟩,⟨Z1894,(R Z5317 u90 90),Z1894,Z1894⟩,⟨Z2827,Z6750,Z2827,Z2827⟩,⟨Z3863,(R Z7528 u28 28),Z3863,Z3863⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3881,Z7555,(R u1 Z6 1)⟩,⟨(R u1 Z827 1),(R (R (R Z4842 u36 36) u76 76) u100 100),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R Z1920 u102 102),(R Z5324 u90 90),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2834,Z6758,Z2834,Z2834⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),(R (R (R Z4144 u36 36) u84 84) u100 100),(R (R Z7765 u28 28) u119 119),(R (R Z190 u84 84) u100 100)⟩,⟨Z1088,(R Z4980 u102 102),Z1088,Z1088⟩,⟨Z2166,(R Z5417 u90 90),Z2166,Z2166⟩,⟨Z3106,Z6892,Z3106,Z3106⟩⟩,⟨⟨(R u71 Z366 71),Z4339,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u121 (R u93 Z1279 93) 121),(R Z5119 u84 84),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨(R u126 Z2393 126),(R Z5623 u107 107),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3449,Z7062,Z3449,Z3449⟩⟩,⟨⟨(R Z625 u29 29),Z4638,(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R u93 Z1582 93),Z5237,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R (R u114 Z2611 114) u122 122),(R Z5731 u102 102),(R (R u114 Z2611 114) u122 122),(R (R u114 Z2611 114) u122 122)⟩,⟨Z3710,(R (R Z7256 u28 28) u119 119),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z3999 u76 76),(R Z7593 u28 28),(R u65 Z24 65)⟩,⟨(R u114 Z909 114),(R (R Z4875 u76 76) u107 107),(R u114 Z909 114),(R u114 Z909 114)⟩,⟨(R u7 Z1987 7),(R (R (R (R Z5354 u36 36) u90 90) u100 100) u107 107),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R Z2900 u54 54) u64 64),(R Z6796 u28 28),(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨Z269,(R (R Z4207 u36 36) u100 100),Z7830,Z269⟩,⟨(R u7 Z1132 7),(R (R Z4999 u36 36) u100 100),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2210,(R (R Z5449 u36 36) u100 100),Z2210,Z2210⟩,⟨(R (R Z3260 u125 125) u128 128),Z6926,(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨(R u65 Z430 65),Z4439,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1375,(R (R Z5144 u84 84) u102 102),Z1375,Z1375⟩,⟨Z2437,(R (R (R Z5658 u36 36) u100 100) u102 102),Z2437,Z2437⟩,⟨Z3519,Z7101,Z3519,Z3519⟩⟩,⟨⟨(R u30 Z664 30),(R (R Z4733 u76 76) u84 84),(R u30 Z664 30),(R u30 Z664 30)⟩,⟨Z1637,(R (R Z5255 u36 36) u100 100),Z1637,Z1637⟩,⟨Z2655,Z5779,Z2655,Z2655⟩,⟨Z3750,(R Z7358 u28 28),Z3750,Z3750⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4046 u76 76),(R Z7632 u119 119),(R u1 Z40 1)⟩,⟨(R Z967 u84 84),(R Z4914 u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z2052 u36 36),(R (R Z5373 u90 90) u107 107),(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z6829 u28 28),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4271 u90 90) u102 102),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1182,Z5041,Z1182,Z1182⟩,⟨Z2280,Z5486,Z2280,Z2280⟩,⟨Z3352,Z6978,Z3352,Z3352⟩⟩,⟨⟨(R Z491 u90 90),(R (R Z4494 u36 36) u100 100),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R Z5175 u84 84),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R (R Z2480 u46 46) u64 64),(R (R (R Z5676 u36 36) u100 100) u107 107),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3606,Z7159,Z3606,Z3606⟩⟩,⟨⟨(R u7 Z714 7),(R Z4774 u76 76),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1698 65),Z5275,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u114 Z2693 114),Z5821,(R u114 Z2693 114),(R u114 Z2693 114)⟩,⟨Z3801,(R Z7457 u80 80),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4087 u107 107),(R Z7737 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1046,(R (R (R Z4940 u36 36) u90 90) u100 100),Z1046,Z1046⟩,⟨(R u57 Z2095 57),(R Z5393 u90 90),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3032 57),(R Z6868 u119 119),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4307 u90 90),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1217,(R (R Z5073 u84 84) u90 90),Z1217,Z1217⟩,⟨Z2326,(R (R Z5595 u36 36) u100 100),Z2326,Z2326⟩,⟨Z3412,Z7024,Z3412,Z3412⟩⟩,⟨⟨Z547,Z4583,Z547,Z547⟩,⟨(R u62 (R u30 Z1515 30) 62),(R Z5201 u90 90),(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨(R u121 Z2547 121),(R (R Z5699 u36 36) u100 100),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3663,Z7204,Z3663,Z3663⟩⟩,⟨⟨Z765,(R (R Z4796 u76 76) u90 90),Z765,Z765⟩,⟨(R Z1790 u36 36),Z5303,(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨(R (R Z2767 u119 119) u125 125),Z6725,(R (R Z2767 u119 119) u125 125),(R (R Z2767 u119 119) u125 125)⟩,⟨Z3833,(R Z7500 u119 119),Z3833,Z3833⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3885,Z7564,(R u1 Z12 1)⟩,⟨(R u65 Z847 65),(R (R (R Z4847 u36 36) u76 76) u100 100),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1925,(R (R Z5341 u90 90) u102 102),Z1925,Z1925⟩,⟨Z2842,(R Z6763 u119 119),Z2842,Z2842⟩⟩,⟨⟨Z194,(R Z4172 u84 84),Z7787,Z194⟩,⟨Z1106,Z4984,Z1106,Z1106⟩,⟨Z2177,(R Z5434 u107 107),Z2177,Z2177⟩,⟨(R (R Z3120 u122 122) u128 128),Z6896,(R (R Z3120 u122 122) u128 128),(R (R Z3120 u122 122) u128 128)⟩⟩,⟨⟨(R u1 Z389 1),Z4358,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R (R Z5128 u36 36) u84 84) u100 100),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2404,Z5630,Z2404,Z2404⟩,⟨Z3472,(R (R Z7072 u28 28) u80 80),Z3472,Z3472⟩⟩,⟨⟨(R u93 Z635 93),Z4647,(R u93 Z635 93),(R u93 Z635 93)⟩,⟨(R u93 Z1590 93),Z5242,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2620,(R Z5754 u107 107),Z2620,Z2620⟩,⟨Z3716,Z7287,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4011 u76 76),Z7601,(R u65 Z28 65)⟩,⟨Z924,(R Z4882 u76 76),Z924,Z924⟩,⟨(R u7 Z1995 7),(R (R (R Z5359 u36 36) u90 90) u100 100),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2920,Z6804,Z2920,Z2920⟩⟩,⟨⟨Z290,Z4227,Z7838,Z290⟩,⟨(R u7 Z1141 7),(R Z5007 u102 102),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2243,(R (R Z5453 u36 36) u100 100),Z2243,Z2243⟩,⟨Z3318,(R Z6935 u80 80),Z3318,Z3318⟩⟩,⟨⟨Z452,Z4462,Z452,Z452⟩,⟨Z1379,(R Z5149 u84 84),Z1379,Z1379⟩,⟨(R Z2449 u107 107),(R (R (R Z5662 u36 36) u100 100) u102 102),(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3528,Z7124,Z3528,Z3528⟩⟩,⟨⟨Z685,(R (R (R Z4739 u36 36) u76 76) u100 100),Z685,Z685⟩,⟨(R (R (R Z1656 u80 80) u94 94) u128 128),(R Z5260 u102 102),(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R (R Z1656 u80 80) u94 94) u128 128)⟩,⟨(R Z2662 u119 119),Z5785,(R Z2662 u119 119),(R Z2662 u119 119)⟩,⟨Z3757,(R Z7419 u80 80),Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4059 u90 90),(R Z7650 u28 28),(R u1 Z44 1)⟩,⟨Z973,Z4922,Z973,Z973⟩,⟨Z2076,(R Z5379 u90 90),Z2076,Z2076⟩,⟨(R u121 Z2961 121),Z6837,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4278 u90 90) u107 107),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1194,Z5052,Z1194,Z1194⟩,⟨(R (R (R Z2292 u76 76) u100 100) u107 107),Z5492,(R (R (R Z2292 u76 76) u100 100) u107 107),(R (R (R Z2292 u76 76) u100 100) u107 107)⟩,⟨Z3359,(R Z6992 u28 28),Z3359,Z3359⟩⟩,⟨⟨Z503,(R (R Z4506 u36 36) u100 100),Z503,Z503⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5187 u84 84),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2491,(R (R Z5680 u36 36) u100 100),Z2491,Z2491⟩,⟨Z3613,Z7163,Z3613,Z3613⟩⟩,⟨⟨(R u7 Z722 7),(R Z4779 u76 76),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1704 65),(R Z5282 u107 107),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2717 u84 84) u100 100),Z5833,(R (R Z2717 u84 84) u100 100),(R (R Z2717 u84 84) u100 100)⟩,⟨Z3808,(R Z7472 u80 80),Z3808,Z3808⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4111,(R (R Z7747 u28 28) u119 119),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1053,(R Z4944 u90 90),Z1053,Z1053⟩,⟨(R u121 Z2119 121),(R Z5398 u90 90),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z3046 121),Z6879,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 Z336 7),Z4317,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1228,(R (R Z5078 u84 84) u90 90),Z1228,Z1228⟩,⟨Z2334,(R (R Z5599 u102 102) u107 107),Z2334,Z2334⟩,⟨Z3424,Z7032,Z3424,Z3424⟩⟩,⟨⟨Z553,(R Z4595 u107 107),Z553,Z553⟩,⟨(R u62 (R u30 Z1520 30) 62),(R Z5206 u90 90),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨(R u114 Z2587 114),(R (R Z5703 u36 36) u100 100),(R u114 Z2587 114),(R u114 Z2587 114)⟩,⟨Z3671,(R Z7217 u28 28),Z3671,Z3671⟩⟩,⟨⟨Z774,(R Z4812 u76 76),Z774,Z774⟩,⟨(R Z1814 u100 100),Z5309,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u126 Z2800 126),(R Z6738 u28 28),(R u126 Z2800 126),(R u126 Z2800 126)⟩,⟨Z3841,Z7516,Z3841,Z3841⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z3975 u76 76),Z7581,(R u1 Z16 1)⟩,⟨(R u65 Z854 65),(R Z4863 u76 76),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z5345 u90 90),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z2850,(R (R Z6783 u28 28) u80 80),Z2850,Z2850⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4184 u84 84),Z7799,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1115,Z4990,Z1115,Z1115⟩,⟨(R Z2186 u122 122),Z5439,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨Z3211,(R Z6900 u119 119),Z3211,Z3211⟩⟩,⟨⟨(R u1 Z398 1),Z4366,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1364 u28 28),(R (R (R Z5133 u36 36) u84 84) u100 100),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2413,Z5637,Z2413,Z2413⟩,⟨Z3498,(R Z7079 u80 80),Z3498,Z3498⟩⟩,⟨⟨Z647,Z4670,Z647,Z647⟩,⟨(R u93 Z1595 93),Z5246,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨Z2630,(R Z5760 u107 107),Z2630,Z2630⟩,⟨Z3725,(R (R Z7297 u28 28) u80 80),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4019 u76 76),Z7621,(R u65 Z32 65)⟩,⟨Z940,(R Z4894 u76 76),Z940,Z940⟩,⟨(R u71 Z2010 71),(R (R Z5363 u90 90) u102 102),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R Z2928 u119 119) u128 128),(R Z6808 u28 28),(R (R Z2928 u119 119) u128 128),(R (R Z2928 u119 119) u128 128)⟩⟩,⟨⟨(R Z297 u102 102),Z4251,Z7843,(R Z297 u102 102)⟩,⟨(R u7 Z1148 7),Z5019,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2249,(R Z5463 u102 102),Z2249,Z2249⟩,⟨Z3326,(R Z6942 u80 80),Z3326,Z3326⟩⟩,⟨⟨Z461,Z4467,Z461,Z461⟩,⟨Z1387,(R Z5156 u84 84),Z1387,Z1387⟩,⟨(R Z2453 u107 107),(R (R Z5667 u36 36) u100 100),(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨Z3550,Z7138,Z3550,Z3550⟩⟩,⟨⟨(R (R Z701 u80 80) u94 94),(R Z4750 u76 76),(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,⟨(R u1 Z1666 1),(R Z5265 u102 102),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2666,(R Z5797 u107 107),Z2666,Z2666⟩,⟨Z3762,(R Z7436 u80 80),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4071,(R Z7694 u28 28),(R u65 Z65 65)⟩,⟨Z980,(R Z4928 u107 107),Z980,Z980⟩,⟨(R Z2080 u102 102),(R (R Z5383 u90 90) u107 107),(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨Z3018,(R Z6845 u28 28),Z3018,Z3018⟩⟩,⟨⟨(R u71 Z324 71),(R Z4284 u90 90),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1200,(R Z5060 u84 84),Z1200,Z1200⟩,⟨Z2306,Z5507,Z2306,Z2306⟩,⟨Z3378,(R Z6997 u28 28),Z3378,Z3378⟩⟩,⟨⟨Z518,(R Z4523 u102 102),Z518,Z518⟩,⟨(R u93 Z1487 93),(R Z5192 u84 84),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R (R Z2506 u80 80) u128 128),(R (R Z5685 u36 36) u100 100),(R (R Z2506 u80 80) u128 128),(R (R Z2506 u80 80) u128 128)⟩,⟨Z3635,(R Z7188 u80 80),Z3635,Z3635⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4784 u76 76) u90 90),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1734 u36 36),Z5288,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2735,Z5846,Z2735,Z2735⟩,⟨Z3824,(R (R Z7485 u80 80) u119 119),Z3824,Z3824⟩⟩⟩,⟨⟨⟨Z155,Z4119,(R (R Z7753 u28 28) u119 119),Z155⟩,⟨(R u93 Z1064 93),(R Z4950 u90 90),(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨Z2136,(R Z5402 u90 90),Z2136,Z2136⟩,⟨(R u121 Z3059 121),Z6884,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4325 u102 102),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1232,(R (R Z5083 u84 84) u90 90),Z1232,Z1232⟩,⟨(R Z2345 u125 125),Z5609,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3430,(R Z7038 u80 80),Z3430,Z3430⟩⟩,⟨⟨Z561,(R Z4614 u107 107),Z561,Z561⟩,⟨Z1563,(R Z5211 u102 102),Z1563,Z1563⟩,⟨(R u114 Z2596 114),(R (R Z5707 u36 36) u100 100),(R u114 Z2596 114),(R u114 Z2596 114)⟩,⟨Z3689,Z7225,Z3689,Z3689⟩⟩,⟨⟨Z780,(R Z4831 u76 76),Z780,Z780⟩,⟨Z1871,(R Z5314 u90 90),Z1871,Z1871⟩,⟨(R u126 Z2813 126),Z6745,(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨Z3860,(R Z7522 u28 28),Z3860,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z3986 u76 76) u90 90),(R Z7589 u28 28),(R u65 Z20 65)⟩,⟨Z866,(R (R Z4868 u76 76) u107 107),Z866,Z866⟩,⟨Z1977,(R Z5350 u90 90),Z1977,Z1977⟩,⟨Z2885,(R Z6790 u80 80),Z2885,Z2885⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4192 u90 90),Z7821,(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1126 u94 94),(R (R Z4994 u36 36) u100 100),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2196,(R (R Z5444 u36 36) u100 100),Z2196,Z2196⟩,⟨(R (R Z3234 u61 61) u64 64),Z6919,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u65 Z422 65),Z4431,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1370,(R (R (R Z5137 u36 36) u84 84) u100 100),Z1370,Z1370⟩,⟨Z2425,(R (R (R Z5653 u36 36) u100 100) u102 102),Z2425,Z2425⟩,⟨Z3505,Z7083,Z3505,Z3505⟩⟩,⟨⟨(R u30 Z655 30),Z4716,(R u30 Z655 30),(R u30 Z655 30)⟩,⟨Z1606,(R (R Z5250 u36 36) u100 100),Z1606,Z1606⟩,⟨Z2643,Z5769,Z2643,Z2643⟩,⟨Z3735,(R Z7322 u28 28),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4038 u76 76),Z7627,(R u1 Z36 1)⟩,⟨Z958,(R Z4906 u84 84),Z958,Z958⟩,⟨(R u71 Z2021 71),(R (R Z5368 u90 90) u102 102),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z2940 57),Z6815,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4263 u90 90),(R Z7850 u119 119),(R u7 Z305 7)⟩,⟨(R u71 Z1163 71),Z5034,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2258,(R Z5479 u107 107),Z2258,Z2258⟩,⟨Z3337,Z6968,Z3337,Z3337⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R (R (R Z4479 u36 36) u100 100) u107 107),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1391,(R Z5170 u84 84),Z1391,Z1391⟩,⟨Z2463,(R (R Z5671 u36 36) u100 100),Z2463,Z2463⟩,⟨Z3574,Z7152,Z3574,Z3574⟩⟩,⟨⟨Z705,(R (R Z4767 u76 76) u84 84),Z705,Z705⟩,⟨(R u65 Z1689 65),Z5270,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2684,(R Z5812 u107 107),Z2684,Z2684⟩,⟨Z3787,(R (R Z7447 u28 28) u80 80),Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4082,Z7723,(R u65 Z69 65)⟩,⟨Z989,Z4935,Z989,Z989⟩,⟨(R u57 Z2086 57),(R (R Z5388 u90 90) u107 107),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3022 57),Z6863,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4300 u90 90),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1206,(R Z5066 u84 84),Z1206,Z1206⟩,⟨(R (R Z2319 u46 46) u61 61),(R (R Z5590 u36 36) u100 100),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3385,Z7016,Z3385,Z3385⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R Z4554 u107 107),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R Z5197 u90 90) u102 102),(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨(R u121 (R u114 Z2538 114) 121),(R (R Z5690 u36 36) u100 100),(R u121 (R u114 Z2538 114) 121),(R u121 (R u114 Z2538 114) 121)⟩,⟨Z3647,(R Z7198 u80 80),Z3647,Z3647⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z4791 u76 76) u90 90),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R (R Z1760 u100 100) u102 102),Z5294,(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6713,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3828,Z7494,Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),(R (R Z4128 u84 84) u90 90),(R Z7759 u28 28),(R Z165 u36 36)⟩,⟨Z1077,Z4962,Z1077,Z1077⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z5413 u90 90),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z6888,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4334 u107 107),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u57 Z1239 57),(R (R Z5087 u84 84) u90 90),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u126 Z2380 126),Z5615,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3443,Z7049,Z3443,Z3443⟩⟩,⟨⟨Z599,Z4623,Z599,Z599⟩,⟨Z1578,Z5220,Z1578,Z1578⟩,⟨(R u114 Z2605 114),(R (R Z5720 u102 102) u107 107),(R u114 Z2605 114),(R u114 Z2605 114)⟩,⟨Z3694,Z7243,Z3694,Z3694⟩⟩,⟨⟨(R u1 Z814 1),(R (R (R (R Z4838 u36 36) u76 76) u100 100) u102 102),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1897,(R (R Z5318 u90 90) u107 107),Z1897,Z1897⟩,⟨Z2828,Z6751,Z2828,Z2828⟩,⟨Z3866,(R Z7529 u28 28),Z3866,Z3866⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35075 ok35075)
