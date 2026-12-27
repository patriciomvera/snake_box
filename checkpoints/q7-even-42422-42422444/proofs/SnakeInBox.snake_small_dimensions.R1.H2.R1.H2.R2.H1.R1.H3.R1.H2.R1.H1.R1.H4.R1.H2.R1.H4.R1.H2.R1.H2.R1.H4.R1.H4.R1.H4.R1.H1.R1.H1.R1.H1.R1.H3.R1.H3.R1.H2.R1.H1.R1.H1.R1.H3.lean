import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def s31542 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3416479) (lf 130851816718356) (lf 155653)) (node (lf 8265006124671624773776) (lf 1080949679992553500) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 8412670170696942895236) (lf 112157300195380) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1108012517094375590) (lf 1026943867457142880) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 1138699) (lf 1116987274916986924) (lf 96768163708966) (lf 1138699)) (node (lf 95668988559498) (lf 116553870114856) (lf 95668988559498) (lf 95668988559498)) (node (lf 8707854107422429315212) (lf 918834387998048310) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 8523800679) (lf 1103466581167652886) (lf 8523800679) (lf 8523800679))) (node (node (lf 10403111059) (lf 126450682773515) (lf 108864402407486) (lf 10403111059)) (node (lf 1080969475564863632) (lf 131948912394280) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 103367511405016791359471638) (lf 1080987063388209210) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3277077) (lf 1103500668712976446) (lf 3277077) (lf 3277077))) (node (node (lf 10404224882845128286218) (lf 136348502573176) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 105565935550638) (lf 8412724198492798189612) (lf 105565935550638) (lf 105565935550638)) (node (lf 14832803997) (lf 7896161336625625464904) (lf 14832803997) (lf 14832803997)) (node (lf 3375437) (lf 999900281473581064) (lf 3375437) (lf 3375437)))) (node (node (node (lf 1335435) (lf 85765396856843) (lf 108861718052886) (lf 1335435)) (node (lf 12013887651) (lf 9150485866255372320796) (lf 12013887651) (lf 12013887651)) (node (lf 127008023044291) (lf 1080981565829988404) (lf 127008023044291) (lf 127008023044291)) (node (lf 69826572574827) (lf 9150666050922397696102) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 95118293082253) (lf 125351036878855) (lf 8781650069469870669862) (lf 95118293082253)) (node (lf 792728653582860428) (lf 116553870164008) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 131956429390024) (lf 1116992771602710582) (lf 131956429390024) (lf 131956429390024)) (node (lf 206716307161176) (lf 1103486372645683226) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 14295474325) (lf 900825483422728203) (lf 8191327255104513048646) (lf 14295474325)) (node (lf 11437512784544503578646) (lf 1080958476085526572) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 48934106603593) (lf 136347898544186) (lf 48934106603593) (lf 48934106603593)) (node (lf 3195173) (lf 5903588682303826657288) (lf 3195173) (lf 3195173))) (node (node (lf 121506840682637) (lf 85770363011100) (lf 121506840682637) (lf 121506840682637)) (node (lf 106115624272032) (lf 900819985864507444) (lf 106115624272032) (lf 106115624272032)) (node (lf 193520556818520) (lf 7896161338824648720460) (lf 193520556818520) (lf 193520556818520)) (node (lf 3342687) (lf 81373255860236) (lf 3342687) (lf 3342687)))) (node (node (node (lf 4630814725) (lf 94567060045864) (lf 93469226123296) (lf 4630814725)) (node (lf 125355869642884) (lf 9150548916650155622428) (lf 125355869642884) (lf 125355869642884)) (node (lf 110514274869385) (lf 1117019159478976564) (lf 110514274869385) (lf 110514274869385)) (node (lf 24696987758) (lf 1103489669972656136) (lf 24696987758) (lf 24696987758))) (node (node (lf 1302673) (lf 8456142855) (lf 7969876242132420296752) (lf 1302673)) (node (lf 11879702699) (lf 1080969471201902632) (lf 11879702699) (lf 11879702699)) (node (lf 1728707) (lf 1026930672914726970) (lf 1728707) (lf 1728707)) (node (lf 3162371) (lf 134702523777060) (lf 3162371) (lf 3162371))) (node (node (lf 118208171532435) (lf 1117002667811340360) (lf 118208171532435) (lf 118208171532435)) (node (lf 16711622839) (lf 1008900880973905964) (lf 16711622839) (lf 16711622839)) (node (lf 123709622509769) (lf 918839885556187200) (lf 123709622509769) (lf 123709622509769)) (node (lf 3522861) (lf 7231844327605877866504) (lf 3522861) (lf 3522861))) (node (node (lf 6375596055) (lf 85765799706652) (lf 6375596055) (lf 6375596055)) (node (lf 1613893) (lf 123151745237044) (lf 1613893) (lf 1613893)) (node (lf 6913024035) (lf 1080976069211586636) (lf 6913024035) (lf 6913024035)) (node (lf 3457383) (lf 12349177868) (lf 3457383) (lf 3457383)))) (node (node (node (lf 1122439) (lf 131950724382760) (lf 828759099465662500) (lf 1122439)) (node (lf 1035927981531652230) (lf 900814488306286632) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 182524098199620) (lf 100062672142390) (lf 182524098199620) (lf 182524098199620)) (node (lf 2007219) (lf 1103500665357533196) (lf 2007219) (lf 2007219))) (node (node (lf 11879456909) (lf 100064618856502) (lf 972885284000301124) (lf 11879456909)) (node (lf 62125695639569) (lf 1080980466318344232) (lf 62125695639569) (lf 62125695639569)) (node (lf 9003002018649834406084) (lf 1026937269984591930) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3260681) (lf 134702523826218) (lf 3260681) (lf 3260681))) (node (node (lf 12416360585) (lf 1035945571099918422) (lf 12416360585) (lf 12416360585)) (node (lf 434205) (lf 7822320301741961707564) (lf 434205) (lf 434205)) (node (lf 14967087259) (lf 9150593972437638709312) (lf 14967087259) (lf 14967087259)) (node (lf 3162431) (lf 7453232278088559411208) (lf 3162431) (lf 3162431))) (node (node (lf 53330676293649) (lf 7896026204447548293148) (lf 53330676293649) (lf 53330676293649)) (node (lf 125907571876035) (lf 1116998268757737524) (lf 125907571876035) (lf 125907571876035)) (node (lf 1099008066820260036) (lf 1035944470984310868) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3482023) (lf 8781442893991406600212) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 286739) (lf 3441023) (lf 7305703369191469744150) (lf 286739)) (node (lf 2886000675) (lf 7527136358968959959068) (lf 2886000675) (lf 2886000675)) (node (lf 47833655337027) (lf 963886874261880884) (lf 47833655337027) (lf 47833655337027)) (node (lf 1630363545429098570) (lf 1035951068054077536) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 614411) (lf 9060171828) (lf 12349390886) (lf 614411)) (node (lf 26941055131661) (lf 126450682724392) (lf 26941055131661) (lf 26941055131661)) (node (lf 6375989319) (lf 954863185017077814) (lf 6375989319) (lf 6375989319)) (node (lf 7986798647) (lf 134702523662358) (lf 7986798647) (lf 7986798647))) (node (node (lf 1220629) (lf 9329000506) (lf 8781623061066245931070) (lf 1220629)) (node (lf 3691405347) (lf 131949851967528) (lf 3691405347) (lf 3691405347)) (node (lf 119311441649815) (lf 1080989262411497530) (lf 119311441649815) (lf 119311441649815)) (node (lf 3277079) (lf 1103503967650562116) (lf 3277079) (lf 3277079))) (node (node (lf 1286173) (lf 819740897712603164) (lf 1286173) (lf 1286173)) (node (lf 105015575691422) (lf 9150611975841031946284) (lf 105015575691422) (lf 105015575691422)) (node (lf 53332690001951) (lf 9150539933640156676168) (lf 53332690001951) (lf 53332690001951)) (node (lf 3375445) (lf 7453367386077380771848) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1597603) (lf 85770967138332) (lf 130851950936086) (lf 1597603)) (node (lf 29139809902627) (lf 918820094346887196) (lf 29139809902627) (lf 29139809902627)) (node (lf 1035945575462789254) (lf 1035951066443415604) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 69826572574799) (lf 1117024657439916144) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 6346382602072256233604) (lf 126450682724363) (lf 972878685991010346) (lf 6346382602072256233604)) (node (lf 1062946280693858444) (lf 7114014760) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 131956429357200) (lf 963875879145439290) (lf 131956429357200) (lf 131956429357200)) (node (lf 136905708437688) (lf 1103473178908606496) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 1237015) (lf 963875882433953856) (lf 118760812511306) (lf 1237015)) (node (lf 105015777091735) (lf 7084369473998944649260) (lf 105015777091735) (lf 105015777091735)) (node (lf 66526426882121) (lf 8265042170506912530496) (lf 66526426882121) (lf 66526426882121)) (node (lf 3260711) (lf 7305541231908302716936) (lf 3260711) (lf 3260711))) (node (node (lf 990879889489084556) (lf 7084324429206577840156) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 4765294659) (lf 1008906378532012084) (lf 4765294659) (lf 4765294659)) (node (lf 15101321433) (lf 8265105227498765598796) (lf 15101321433) (lf 15101321433)) (node (lf 3473761) (lf 7231844329804901122060) (lf 3473761) (lf 3473761)))) (node (node (node (lf 13221568645) (lf 3892641799) (lf 104464342564896) (lf 13221568645)) (node (lf 30239724216359) (lf 9150593952646429409308) (lf 30239724216359) (lf 30239724216359)) (node (lf 13490495625) (lf 8456585268) (lf 13490495625) (lf 13490495625)) (node (lf 16175177905) (lf 1103503963624030216) (lf 16175177905) (lf 16175177905))) (node (node (lf 1302663) (lf 900819990092513334) (lf 108863462883376) (lf 1302663)) (node (lf 11745452199) (lf 1026930672914726952) (lf 11745452199) (lf 11745452199)) (node (lf 48933972369429) (lf 1117002666804314170) (lf 48933972369429) (lf 48933972369429)) (node (lf 3260675) (lf 1103500666968145956) (lf 3260675) (lf 3260675))) (node (node (lf 10134659209) (lf 1026932871938015243) (lf 10134659209) (lf 10134659209)) (node (lf 3959775259) (lf 1080958476085575724) (lf 3959775259) (lf 3959775259)) (node (lf 14564384969) (lf 8486457142587358347328) (lf 14564384969) (lf 14564384969)) (node (lf 3309873) (lf 87970057289736) (lf 3309873) (lf 3309873))) (node (node (lf 12819112095) (lf 954848888547082268) (lf 12819112095) (lf 12819112095)) (node (lf 55531042021443) (lf 131948912001076) (lf 55531042021443) (lf 55531042021443)) (node (lf 15504007363) (lf 9150548947436481200212) (lf 15504007363) (lf 15504007363)) (node (lf 3441003) (lf 8191327223218675843084) (lf 3441003) (lf 3441003)))) (node (node (node (lf 1122313) (lf 94567328546860) (lf 972878685588357156) (lf 1122313)) (node (lf 26940786647049) (lf 1008900880973791272) (lf 26940786647049) (lf 26940786647049)) (node (lf 13758980293) (lf 7527136373262611120182) (lf 13758980293) (lf 13758980293)) (node (lf 1859795) (lf 1103469879568367636) (lf 1859795) (lf 1859795))) (node (node (lf 1187977) (lf 109960223064122) (lf 999907981276201030) (lf 1187977)) (node (lf 106114751783085) (lf 1035945568885194792) (lf 106114751783085) (lf 106114751783085)) (node (lf 9003002018649834291348) (lf 1117009263874179130) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3195149) (lf 1103489672657010736) (lf 3195149) (lf 3195149))) (node (node (lf 14563942537) (lf 1035951068658057312) (lf 14563942537) (lf 14563942537)) (node (lf 69823350956091) (lf 7822338316140471222316) (lf 69823350956091) (lf 69823350956091)) (node (lf 122060556353690) (lf 9150611986836148224064) (lf 122060556353690) (lf 122060556353690)) (node (lf 3547567) (lf 6494019600652427411464) (lf 3547567) (lf 3547567))) (node (node (lf 10625756967207516225552) (lf 819740901202378780) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 117111747322053) (lf 963880277192015924) (lf 117111747322053) (lf 117111747322053)) (node (lf 1099008066820014244) (lf 9150666041026793046100) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3424627) (lf 7305793440084505690132) (lf 3424627) (lf 3424627))))) (node (node (node (node (lf 1138821) (lf 85770966892555) (lf 999900282413105174) (lf 1138821)) (node (lf 87650737709102135901454371) (lf 8412580074508629049372) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 56630687899719) (lf 116555346772020) (lf 56630687899719) (lf 56630687899719)) (node (lf 16175177957) (lf 8855473108646722584676) (lf 16175177957) (lf 16175177957))) (node (node (lf 1663115) (lf 109960223064116) (lf 8191237165519779430438) (lf 1663115)) (node (lf 97318390292645) (lf 8456142888) (lf 97318390292645) (lf 97318390292645)) (node (lf 16174915785) (lf 1008906379203444790) (lf 16174915785) (lf 16174915785)) (node (lf 16712130743) (lf 1103500666028621846) (lf 16712130743) (lf 16712130743))) (node (node (lf 46732801122309) (lf 136347495383047) (lf 108864805060676) (lf 46732801122309)) (node (lf 100067571941522) (lf 900814488306352172) (lf 100067571941522) (lf 100067571941522)) (node (lf 9076798002144061571270) (lf 1080990361923141690) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3195163) (lf 1103503967784779846) (lf 3195163) (lf 3195163))) (node (node (lf 18143888187405) (lf 918820090991149084) (lf 18143888187405) (lf 18143888187405)) (node (lf 35738356162593) (lf 1035922480751755308) (lf 35738356162593) (lf 35738356162593)) (node (lf 12913288357382309134366) (lf 9150548940839411433544) (lf 12913288357382309134366) (lf 12913288357382309134366)) (node (lf 3490133) (lf 108860778528776) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1409359877) (lf 954848891969896476) (lf 855785094605422618) (lf 1409359877)) (node (lf 55528894341157) (lf 8486457122796149047324) (lf 55528894341157) (lf 55528894341157)) (node (lf 40136939708425) (lf 123153758814260) (lf 40136939708425) (lf 40136939708425)) (node (lf 110621361578709332299202606) (lf 1103466580228128776) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 7527046286980775231620) (lf 9329000500) (lf 8781623050071129653290) (lf 7527046286980775231620)) (node (lf 4228259887) (lf 900825483422728232) (lf 4228259887) (lf 4228259887)) (node (lf 5704933395) (lf 105560230330426) (lf 5704933395) (lf 5704933395)) (node (lf 2007277) (lf 1103489671583268896) (lf 2007277) (lf 2007277))) (node (node (lf 10256777044239291965446) (lf 1116998270033264704) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 7010591510958326464662) (lf 819749697295401004) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 66526963769417) (lf 900825487046672448) (lf 66526963769417) (lf 66526963769417)) (node (lf 3457321) (lf 7231790284410349322248) (lf 3457321) (lf 3457321))) (node (node (lf 2214846491) (lf 8264916049926136627228) (lf 2214846491) (lf 2214846491)) (node (lf 13356277955) (lf 1080963973643681844) (lf 13356277955) (lf 13356277955)) (node (lf 15101272225) (lf 9150593979034708475980) (lf 15101272225) (lf 15101272225)) (node (lf 3391845) (lf 90169349013516) (lf 3391845) (lf 3391845)))) (node (node (node (lf 11074183301) (lf 112155286634507) (lf 8781541979780278698016) (lf 11074183301)) (node (lf 88859811084653856798556166) (lf 8855473069064303984668) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1663051) (lf 864791188308705334) (lf 1663051) (lf 1663051)) (node (lf 974899) (lf 1103466580496564236) (lf 974899) (lf 974899))) (node (node (lf 1140957193) (lf 1008906381149601846) (lf 8781623053369664536624) (lf 1140957193)) (node (lf 16040452263) (lf 112157300195368) (lf 16040452263) (lf 16040452263)) (node (lf 1531272257522515988) (lf 1008918473160097850) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3449251) (lf 1103475378334548006) (lf 3449251) (lf 3449251))) (node (node (lf 12416458903) (lf 1008922873824018516) (lf 12416458903) (lf 12416458903)) (node (lf 532539) (lf 7822284272944942678060) (lf 532539) (lf 532539)) (node (lf 136903762026697) (lf 8412679173491640680512) (lf 136903762026697) (lf 136903762026697)) (node (lf 3506485) (lf 7305649318299359805448) (lf 3506485) (lf 3506485))) (node (node (lf 14966579355) (lf 1035913683047710748) (lf 14966579355) (lf 14966579355)) (node (lf 55531042054213) (lf 918839882200645684) (lf 55531042054213) (lf 55531042054213)) (node (lf 55531981545509) (lf 9150593983432754987092) (lf 55531981545509) (lf 55531981545509)) (node (lf 3162479) (lf 82473304375316) (lf 3162479) (lf 3162479)))) (node (node (node (lf 9740205138888510980100) (lf 94567328596012) (lf 108862657576996) (lf 9740205138888510980100)) (node (lf 1400875) (lf 1080958476085461032) (lf 1400875) (lf 1400875)) (node (lf 121509793849541) (lf 8412580088802280210486) (lf 121509793849541) (lf 121509793849541)) (node (lf 2040053) (lf 134702523645972) (lf 2040053) (lf 2040053))) (node (node (lf 1204243) (lf 117653516009479) (lf 14497022040) (lf 1204243)) (node (lf 132504104607917) (lf 123152416636968) (lf 132504104607917) (lf 132504104607917)) (node (lf 52232775721031) (lf 1035945568885194810) (lf 52232775721031) (lf 52232775721031)) (node (lf 3162383) (lf 134702926594110) (lf 3162383) (lf 3162383))) (node (node (lf 972865490509791368) (lf 1117018060974129252) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 69823216672815) (lf 8265096202707324796972) (lf 69823216672815) (lf 69823216672815)) (node (lf 1843421) (lf 1116998268758081600) (lf 1843421) (lf 1843421)) (node (lf 3227975) (lf 7305703361494888349704) (lf 3227975) (lf 3227975))) (node (node (lf 15100813471) (lf 900805692213379100) (lf 15100813471) (lf 15100813471)) (node (lf 125907571875973) (lf 1080973869248479284) (lf 125907571875973) (lf 125907571875973)) (node (lf 13208400242012121219110) (lf 9150593984532266614870) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3408249) (lf 8191246162823429537812) (lf 3408249) (lf 3408249))))) (node (node (node (node (lf 1204359) (lf 136348502523915) (lf 8191210135125922136086) (lf 1204359)) (node (lf 15235063971) (lf 9150449837458353291292) (lf 15235063971) (lf 15235063971)) (node (lf 98531217821735768226848774) (lf 1008923970718318644) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 15906676909) (lf 1080989263351119972) (lf 15906676909) (lf 15906676909))) (node (node (lf 81000833945388945089052676) (lf 116553870114827) (lf 111061815083046) (lf 81000833945388945089052676)) (node (lf 97318390243469) (lf 100064014286888) (lf 97318390243469) (lf 97318390243469)) (node (lf 16175079625) (lf 8855464076158700388406) (lf 16175079625) (lf 16175079625)) (node (lf 1117028512710705334) (lf 1103469879971020826) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 10537312403) (lf 9060728890) (lf 122058944790596) (lf 10537312403)) (node (lf 1499191) (lf 1008900880973856812) (lf 1499191) (lf 1499191)) (node (lf 9076798002144061472918) (lf 136347495776314) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3244321) (lf 16443441240) (lf 3244321) (lf 3244321))) (node (node (lf 88521223397525) (lf 1026906483658653724) (lf 88521223397525) (lf 88521223397525)) (node (lf 106115691323553) (lf 1080958477025542188) (lf 106115691323553) (lf 106115691323553)) (node (lf 14967038111) (lf 1008916276150272072) (lf 14967038111) (lf 14967038111)) (node (lf 3178841) (lf 122054918258696) (lf 3178841) (lf 3178841)))) (node (node (node (lf 2483134469) (lf 1035913685262712860) (lf 7231862355198526914592) (lf 2483134469)) (node (lf 94569074278532) (lf 954848891365916700) (lf 94569074278532) (lf 94569074278532)) (node (lf 1477229061188665352) (lf 1117018059967332404) (lf 1477229061188665352) (lf 1477229061188665352)) (node (lf 16108085422) (lf 1103475376321282056) (lf 16108085422) (lf 16108085422))) (node (node (lf 647215) (lf 136347495333895) (lf 12349472816) (lf 647215)) (node (lf 7449468971) (lf 1008911876090232872) (lf 7449468971) (lf 7449468971)) (node (lf 14295916691) (lf 918844280247222330) (lf 14295916691) (lf 14295916691)) (node (lf 69826438225983) (lf 1103503965234642976) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 14429642899) (lf 963880280480464968) (lf 14429642899) (lf 14429642899)) (node (lf 9076653869361651826838) (lf 900814488306401324) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 123709622509781) (lf 8412634137495366893632) (lf 123709622509781) (lf 123709622509781)) (node (lf 3244331) (lf 7305586267904576503816) (lf 3244331) (lf 3244331))) (node (node (lf 2080595991) (lf 8855211860285916020764) (lf 2080595991) (lf 2080595991)) (node (lf 13624729795) (lf 109955995090996) (lf 13624729795) (lf 13624729795)) (node (lf 7181475939) (lf 1035940072937799756) (lf 7181475939) (lf 7181475939)) (node (lf 3539301) (lf 93467883945996) (lf 3539301) (lf 3539301)))) (node (node (node (lf 73735) (lf 125353386082344) (lf 828753601907441700) (lf 73735)) (node (lf 127005875364007) (lf 94561490010152) (lf 127005875364007) (lf 127005875364007)) (node (lf 13758980291) (lf 963870381587251254) (lf 13758980291) (lf 13758980291)) (node (lf 1666396739890462770) (lf 1103478675124649996) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 3288473609) (lf 100064887128118) (lf 999903583229689918) (lf 3288473609)) (node (lf 35737416605737) (lf 1008922871206674472) (lf 35737416605737) (lf 35737416605737)) (node (lf 117112149942421) (lf 1117004865827602490) (lf 117112149942421) (lf 117112149942421)) (node (lf 3383707) (lf 1103492970520854566) (lf 3383707) (lf 3383707))) (node (node (lf 14564139159) (lf 1080980467862077524) (lf 14564139159) (lf 14564139159)) (node (lf 532533) (lf 8486367059599694495788) (lf 532533) (lf 532533)) (node (lf 15101272265) (lf 963875881829974080) (lf 15101272265) (lf 15101272265)) (node (lf 3424567) (lf 6494001586253917896712) (lf 3424567) (lf 3424567))) (node (node (lf 1318945) (lf 85770363109404) (lf 1318945) (lf 1318945)) (node (lf 97926681079912863791333380) (lf 1026926274868150324) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1603336999258325028) (lf 9150611997831264501844) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3375473) (lf 7231844334202947633172) (lf 3375473) (lf 3375473)))) (node (node (node (lf 9731907717) (lf 94565113888779) (lf 130852890460196) (lf 9731907717)) (node (lf 783720904639398026) (lf 3892740136) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 15906480325) (lf 9150449851752004452406) (lf 15906480325) (lf 15906480325)) (node (lf 8523817079) (lf 1103500665894404116) (lf 8523817079) (lf 8523817079))) (node (node (lf 10134659219) (lf 125353386082362) (lf 107764890763326) (lf 10134659219)) (node (lf 1080969475564880044) (lf 125352782102568) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 47834326425623) (lf 117656200593466) (lf 47834326425623) (lf 47834326425623)) (node (lf 3326223) (lf 134705074077790) (lf 3326223) (lf 3326223))) (node (node (lf 972878685320413320) (lf 126452897923174) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 96114251527134608588390430) (lf 954857687458938924) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 15101305045) (lf 1116998269160849472) (lf 15101305045) (lf 15101305045)) (node (lf 3457353) (lf 855785093397463048) (lf 3457353) (lf 3457353))) (node (node (lf 106113677893777) (lf 1008892084880883740) (lf 106113677893777) (lf 106113677893777)) (node (lf 125908377182341) (lf 963882476215304244) (lf 125908377182341) (lf 125908377182341)) (node (lf 135805189808295) (lf 9150611998930776129622) (lf 135805189808295) (lf 135805189808295)) (node (lf 3506553) (lf 8191327227616722354196) (lf 3506553) (lf 3506553)))))) (node (node (node (node (node (lf 286725) (lf 3359103) (lf 87970996813846) (lf 286725)) (node (lf 1335331) (lf 1116978477548388380) (lf 1335331) (lf 1335331)) (node (lf 8412670172895966150788) (lf 1080976068271767604) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1108016365720617126) (lf 8855464099248444571744) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 106507) (lf 94567329153068) (lf 891813892429758502) (lf 106507)) (node (lf 1417261) (lf 117653515960360) (lf 1417261) (lf 1417261)) (node (lf 5302214727) (lf 8265096208204882935862) (lf 5302214727) (lf 5302214727)) (node (lf 8523800663) (lf 1103469879702585366) (lf 8523800663) (lf 8523800663))) (node (node (lf 14161207443) (lf 126453166161978) (lf 8781541996272953114686) (lf 14161207443)) (node (lf 1466419) (lf 136347495776296) (lf 1466419) (lf 1466419)) (node (lf 119311441748119) (lf 1117015860944044090) (lf 119311441748119) (lf 119311441748119)) (node (lf 3162391) (lf 16443228222) (lf 3162391) (lf 3162391))) (node (node (lf 10671595675) (lf 136348771008632) (lf 10671595675) (lf 10671595675)) (node (lf 105565935550622) (lf 8486511174787770613804) (lf 105565935550622) (lf 105565935550622)) (node (lf 14832738461) (lf 8265096218100487585864) (lf 14832738461) (lf 14832738461)) (node (lf 3391821) (lf 12349145096) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1597579) (lf 85771235524636) (lf 8191327228716233981974) (lf 1597579)) (node (lf 15235113123) (lf 900805695837372444) (lf 15235113123) (lf 15235113123)) (node (lf 963880284776317062) (lf 1117010363385823284) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 62129856929871) (lf 1117019159881777254) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 95118293049477) (lf 125353386082356) (lf 130853024677926) (lf 95118293049477)) (node (lf 1062946280693907620) (lf 123151745237032) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 123158994157712) (lf 900825483422728250) (lf 123158994157712) (lf 123158994157712)) (node (lf 25233924184) (lf 1103500666297057306) (lf 25233924184) (lf 25233924184))) (node (node (lf 14295408773) (lf 918839882200645639) (lf 118760544075846) (lf 14295408773)) (node (lf 11437512780695877238806) (lf 1116987273641361452) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 66526426882133) (lf 7527172407557188288576) (lf 66526426882133) (lf 66526426882133)) (node (lf 3162407) (lf 6124949611188743929864) (lf 3162407) (lf 3162407))) (node (node (lf 121506572181645) (lf 774704901304713244) (lf 121506572181645) (lf 121506572181645)) (node (lf 106115624206496) (lf 918834384642424884) (lf 106115624206496) (lf 106115624206496)) (node (lf 1585320401457315872) (lf 8265096220299510841420) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3375457) (lf 7231817308207136849932) (lf 3375457) (lf 3375457)))) (node (node (node (lf 9463472261) (lf 94560953106443) (lf 7231916398394055458848) (lf 9463472261)) (node (lf 1368103) (lf 8412724189696705167388) (lf 1368103) (lf 1368103)) (node (lf 14564270279) (lf 126452293746740) (lf 14564270279) (lf 14564270279)) (node (lf 202317723713584) (lf 1103490769484300296) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 1433745) (lf 9060728884) (lf 107763951239216) (lf 1433745)) (node (lf 11879702695) (lf 105561572507688) (lf 11879702695) (lf 11879702695)) (node (lf 1728659) (lf 1035937872303685690) (lf 1728659) (lf 1728659)) (node (lf 3187075) (lf 1103486373316771876) (lf 3187075) (lf 3187075))) (node (node (lf 118209782145171) (lf 109960223506504) (lf 118209782145171) (lf 118209782145171)) (node (lf 16711688377) (lf 1026915279751823404) (lf 16711688377) (lf 16711688377)) (node (lf 136904298930391) (lf 7896161332227578953792) (lf 136904298930391) (lf 136904298930391)) (node (lf 3178801) (lf 7305631303900850290696) (lf 3178801) (lf 3178801))) (node (node (lf 6375858207) (lf 864776894657495068) (lf 6375858207) (lf 6375858207)) (node (lf 46734143692867) (lf 125351036928052) (lf 46734143692867) (lf 46734143692867)) (node (lf 15504023779) (lf 1117004866230616140) (lf 15504023779) (lf 15504023779)) (node (lf 3539303) (lf 107761535320076) (lf 3539303) (lf 3539303)))) (node (node (node (lf 1237127) (lf 136348502523944) (lf 7231916400593078714404) (lf 1237127)) (node (lf 26940786663461) (lf 918828887084204072) (lf 26940786663461) (lf 26940786663461)) (node (lf 182524098199564) (lf 1080963973643714614) (lf 182524098199564) (lf 182524098199564)) (node (lf 2023651) (lf 16442818572) (lf 2023651) (lf 2023651))) (node (node (lf 1187981) (lf 105562176487482) (lf 999906881764573252) (lf 1187981)) (node (lf 91880723694654925561987088) (lf 1117009263874179112) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 9003002018649834406036) (lf 1035944469373550650) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3293449) (lf 1103489672254357546) (lf 3293449) (lf 3293449))) (node (node (lf 14563844233) (lf 1080981567373705302) (lf 14563844233) (lf 14563844233)) (node (lf 368669) (lf 8265042159511796252716) (lf 368669) (lf 368669)) (node (lf 14967005339) (lf 1008911878103760960) (lf 14967005339) (lf 14967005339)) (node (lf 3277119) (lf 7969741112153366380552) (lf 3277119) (lf 3277119))) (node (node (lf 10625612834976808796176) (lf 8264961085922410414108) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 117111747289283) (lf 105561572507700) (lf 117111747289283) (lf 117111747289283)) (node (lf 1099008066820260004) (lf 1080980466318524500) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3506545) (lf 972878684514615316) (lf 3506545) (lf 3506545))))) (node (node (node (node (lf 548899) (lf 3473791) (lf 96767089967126) (lf 548899)) (node (lf 3422871587) (lf 7822284264148849655836) (lf 3422871587) (lf 3422871587)) (node (lf 56629748359235) (lf 1008922871206674484) (lf 56629748359235) (lf 56629748359235)) (node (lf 1630363545429098538) (lf 123153758896224) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 1155211) (lf 3892740107) (lf 1071957877524906022) (lf 1155211)) (node (lf 24741897609229) (lf 7113965608) (lf 24741897609229) (lf 24741897609229)) (node (lf 7449731143) (lf 963870382929657910) (lf 7449731143) (lf 7449731143)) (node (lf 7986667575) (lf 1103486372377247766) (lf 7986667575) (lf 7986667575))) (node (node (lf 46731190509587) (lf 131948912001031) (lf 122058542137406) (lf 46731190509587)) (node (lf 3691405331) (lf 819749693805723692) (lf 3691405331) (lf 3691405331)) (node (lf 135804250415255) (lf 1117018059967332410) (lf 135804250415255) (lf 135804250415255)) (node (lf 3293463) (lf 16443277380) (lf 3293463) (lf 3293463))) (node (node (lf 18143888236565) (lf 85765799608348) (lf 18143888236565) (lf 18143888236565)) (node (lf 1581121) (lf 1026915281496997932) (lf 1581121) (lf 1581121)) (node (lf 69825498701903) (lf 954873080621727816) (lf 69825498701903) (lf 69825498701903)) (node (lf 3391829) (lf 8191237149027105013768) (lf 3391829) (lf 3391829)))) (node (node (node (lf 7158066364012550996100) (lf 85765799510027) (lf 7231844337501482516506) (lf 7158066364012550996100)) (node (lf 29140078370853) (lf 7896161312436369653788) (lf 29140078370853) (lf 29140078370853)) (node (lf 1035945575395639430) (lf 123152416636980) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 69826572574767) (lf 1103458883646619656) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 7526974222789667537028) (lf 7113965575) (lf 12349423658) (lf 7526974222789667537028)) (node (lf 1433647) (lf 131948912001064) (lf 1433647) (lf 1433647)) (node (lf 1728595) (lf 1008911876090232890) (lf 1728595) (lf 1728595)) (node (lf 1121531563521802424) (lf 1103475377931894816) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 10256632915856606773254) (lf 1008911878707740736) (lf 122060286967896) (lf 10256632915856606773254)) (node (lf 101717107859607) (lf 8264961094718503436332) (lf 101717107859607) (lf 101717107859607)) (node (lf 53332287332425) (lf 8412616123096857378880) (lf 53332287332425) (lf 53332287332425)) (node (lf 3309863) (lf 7453115184498247565320) (lf 3309863) (lf 3309863))) (node (node (lf 990878240020267148) (lf 7379472334386467536924) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 5033730115) (lf 1026920777309929524) (lf 5033730115) (lf 5033730115)) (node (lf 15101321377) (lf 8412679180088710447180) (lf 15101321377) (lf 15101321377)) (node (lf 3490145) (lf 7305631306099873546252) (lf 3490145) (lf 3490145)))) (node (node (node (lf 10000375941) (lf 9060171816) (lf 107762877497376) (lf 10000375941)) (node (lf 56628540153895) (lf 1008892086894460956) (lf 56628540153895) (lf 56628540153895)) (node (lf 119310502109321) (lf 1117024657037197364) (lf 119310502109321) (lf 119310502109321)) (node (lf 132507124990128) (lf 16442785800) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 1433735) (lf 954863185621057590) (lf 8781541988576371720240) (lf 1433735)) (node (lf 12819226795) (lf 1035937872303685672) (lf 12819226795) (lf 12819226795)) (node (lf 46734814781461) (lf 109959619084346) (lf 46734814781461) (lf 46734814781461)) (node (lf 3285391) (lf 1103503965503078436) (lf 3285391) (lf 3285391))) (node (node (lf 12416376981) (lf 112157300195339) (lf 12416376981) (lf 12416376981)) (node (lf 34638576115755) (lf 1116987273641410604) (lf 34638576115755) (lf 34638576115755)) (node (lf 16711885015) (lf 9150539929242110165056) (lf 16711885015) (lf 16711885015)) (node (lf 3375413) (lf 6125057697579801018376) (lf 3375413) (lf 3375413))) (node (node (lf 14966595743) (lf 963856087936040988) (lf 14966595743) (lf 14966595743)) (node (lf 46734412161093) (lf 136347495383092) (lf 46734412161093) (lf 46734412161093)) (node (lf 15504007331) (lf 963886876946251860) (lf 15504007331) (lf 15504007331)) (node (lf 3457387) (lf 118756651761676) (lf 3457387) (lf 3457387)))) (node (node (node (lf 40134925950981) (lf 819749699241558060) (lf 12349374500) (lf 40134925950981)) (node (lf 1333091880732508196) (lf 1026915279751708712) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 14832738507) (lf 7822284278442500816950) (lf 14832738507) (lf 14832738507)) (node (lf 1859763) (lf 1103472078591655956) (lf 1859763) (lf 1859763))) (node (node (lf 11879587985) (lf 112155286781963) (lf 13289062470) (lf 11879587985)) (node (lf 132503030849709) (lf 1117010363385823272) (lf 132503030849709) (lf 132503030849709)) (node (lf 1761367) (lf 116556688949306) (lf 1761367) (lf 1761367)) (node (lf 3244301) (lf 1103490772168654896) (lf 3244301) (lf 3244301))) (node (node (lf 14564139169) (lf 1117015861950873696) (lf 14564139169) (lf 14564139169)) (node (lf 35738356211759) (lf 8855355984270085161004) (lf 35738356211759) (lf 35738356211759)) (node (lf 122060556288154) (lf 1026926276613275712) (lf 122060556288154) (lf 122060556288154)) (node (lf 3195205) (lf 7453250292487068925960) (lf 3195205) (lf 3195205))) (node (node (lf 10625756967207516209168) (lf 8855256896282189807644) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 125907840344261) (lf 1008916274136809524) (lf 125907840344261) (lf 125907840344261)) (node (lf 1892455) (lf 1080980467258097748) (lf 1892455) (lf 1892455)) (node (lf 3506547) (lf 7969876226739257507860) (lf 3506547) (lf 3506547))))) (node (node (node (node (lf 1204357) (lf 112159246352395) (lf 12349259798) (lf 1204357)) (node (lf 11208532131) (lf 8486367050803601473564) (lf 11208532131) (lf 11208532131)) (node (lf 98530627489893313900199942) (lf 1080980466318344244) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16175177933) (lf 1035953267077333092) (lf 16175177933) (lf 16175177933))) (node (node (lf 1155085) (lf 109955995041803) (lf 107763280150566) (lf 1155085)) (node (lf 97318390292621) (lf 100059450884136) (lf 97318390292621) (lf 97318390292621)) (node (lf 16175079629) (lf 9150593966940080570422) (lf 16175079629) (lf 16175079629)) (node (lf 16577781975) (lf 1103503964563554326) (lf 16577781975) (lf 16577781975))) (node (node (lf 10182836931262867980292) (lf 136348502523962) (lf 8781541999571487998020) (lf 10182836931262867980292)) (node (lf 3557187605) (lf 918828887084269612) (lf 3557187605) (lf 3557187605)) (node (lf 8191327264458147414166) (lf 1117019159478976570) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3244315) (lf 16443293766) (lf 3244315) (lf 3244315))) (node (node (lf 2214830101) (lf 954848888546983964) (lf 2214830101) (lf 2214830101)) (node (lf 4362477601) (lf 1080958476085968940) (lf 4362477601) (lf 4362477601)) (node (lf 15101321431) (lf 8412724213885960978504) (lf 15101321431) (lf 15101321431)) (node (lf 3539285) (lf 111059801817096) (lf 3539285) (lf 3539285)))) (node (node (node (lf 2483101701) (lf 963856091224653852) (lf 972878684917268506) (lf 2483101701)) (node (lf 88253503491431971867082756) (lf 954848890023739420) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 48933166964745) (lf 1035953265466703924) (lf 48933166964745) (lf 48933166964745)) (node (lf 132507192058031) (lf 1103469878763061256) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 253969) (lf 131950455947316) (lf 855785096081817648) (lf 253969)) (node (lf 7449485359) (lf 918839882200645672) (lf 7449485359) (lf 7449485359)) (node (lf 14430150867) (lf 1080969471201902650) (lf 14430150867) (lf 14430150867)) (node (lf 2007261) (lf 1103490771094913056) (lf 2007261) (lf 2007261))) (node (node (lf 84023517546408279781031942) (lf 105562176995392) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 9076653869361651925158) (lf 8855256905078282829868) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12691792317210438565960) (lf 7822338327135587500096) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 3522857) (lf 7305577260705321746440) (lf 3522857) (lf 3522857))) (node (node (lf 2214846487) (lf 8412490002516081475612) (lf 2214846487) (lf 2214846487)) (node (lf 13624713411) (lf 1116992771199516724) (lf 13624713411) (lf 13624713411)) (node (lf 1013431976714764448) (lf 9150611993433217990732) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3424613) (lf 7231871351402665394188) (lf 3424613) (lf 3424613)))) (node (node (node (lf 13221666949) (lf 116557292929064) (lf 8191327234213792120864) (lf 13221666949)) (node (lf 88859811120685952419553286) (lf 1035913684658733084) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 12175202411205714526218) (lf 900819985864540214) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 811091) (lf 1103469879031496716) (lf 811091) (lf 811091))) (node (node (lf 2214731789) (lf 1008906381418037302) (lf 882809992917844030) (lf 2214731789)) (node (lf 16040583343) (lf 1080976068271767592) (lf 16040583343) (lf 16040583343)) (node (lf 12544182333624451366932) (lf 1035940071326974010) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 3482023) (lf 134702523793446) (lf 3482023) (lf 3482023))) (node (node (lf 14563942551) (lf 1026937272333533268) (lf 14563942551) (lf 14563942551)) (node (lf 483381) (lf 7896071249239915102252) (lf 483381) (lf 483381)) (node (lf 14564368585) (lf 963875880487796800) (lf 14564368585) (lf 14564368585)) (node (lf 3522869) (lf 7453223270889304653832) (lf 3522869) (lf 3522869))) (node (node (lf 12819095703) (lf 85769020932124) (lf 12819095703) (lf 12819095703)) (node (lf 55531042086981) (lf 954868679756480564) (lf 55531042086981) (lf 55531042086981)) (node (lf 195719848542276) (lf 1008922873220038740) (lf 195719848542276) (lf 195719848542276)) (node (lf 3244399) (lf 7231817312605183361044) (lf 3244399) (lf 3244399)))) (node (node (node (lf 79791760605864921497911300) (lf 918828887084204043) (lf 8191327236412815376420) (lf 79791760605864921497911300)) (node (lf 58827831877675) (lf 1116987273641295912) (lf 58827831877675) (lf 58827831877675)) (node (lf 130305886871749) (lf 8486367065097252634678) (lf 130305886871749) (lf 130305886871749)) (node (lf 2007269) (lf 1103486372243030036) (lf 2007269) (lf 2007269))) (node (node (lf 1543675923) (lf 117656804573242) (lf 14899675230) (lf 1543675923)) (node (lf 132503030833297) (lf 1117015860944044072) (lf 132503030833297) (lf 132503030833297)) (node (lf 52232775720983) (lf 117654858416186) (lf 52232775720983) (lf 52232775720983)) (node (lf 3211535) (lf 134703329247300) (lf 3211535) (lf 3211535))) (node (node (lf 972878685320429716) (lf 126453166194790) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 69823216672799) (lf 8412670155297269645356) (lf 69823216672799) (lf 69823216672799)) (node (lf 1810645) (lf 105561572851776) (lf 1810645) (lf 1810645)) (node (lf 3260743) (lf 7453277314084833198088) (lf 3260743) (lf 3260743))) (node (node (lf 10805813393) (lf 918820090991296540) (lf 10805813393) (lf 10805813393)) (node (lf 125908377247941) (lf 1117002666804314164) (lf 125908377247941) (lf 125908377247941)) (node (lf 13208400238163494748198) (lf 8486529212276024311894) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3424633) (lf 108861583835156) (lf 3424633) (lf 3424633))))) (node (node (node (node (lf 1335431) (lf 85770966990876) (lf 104463671476246) (lf 1335431)) (node (lf 11476983971) (lf 864776898818342940) (lf 11476983971) (lf 11476983971)) (node (lf 98531217821735768159698950) (lf 1026938369496236084) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15906480301) (lf 1080990361923174502) (lf 15906480301) (lf 15906480301))) (node (node (lf 81000834017446539126980612) (lf 117656804573236) (lf 8191327237512327004198) (lf 81000834017446539126980612)) (node (lf 130304007577765) (lf 105557411708968) (lf 130304007577765) (lf 130304007577765)) (node (lf 15101141137) (lf 1026920779055136822) (lf 15101141137) (lf 15101141137)) (node (lf 2039929) (lf 1103472078994309146) (lf 2039929) (lf 2039929))) (node (node (lf 14295408787) (lf 8456192011) (lf 130855037943876) (lf 14295408787)) (node (lf 30239992635415) (lf 1026915279751774252) (lf 30239992635415) (lf 30239992635415)) (node (lf 9076798001593970114710) (lf 8456585274) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3277089) (lf 1103512765085892696) (lf 3277089) (lf 3277089))) (node (node (lf 88521223397517) (lf 85769020833820) (lf 88521223397517) (lf 88521223397517)) (node (lf 106115288670369) (lf 1116987274044571692) (lf 106115288670369) (lf 106115288670369)) (node (lf 123160269340830) (lf 9150611991234194735176) (lf 123160269340830) (lf 123160269340830)) (node (lf 3277145) (lf 130851011411976) (lf 3277145) (lf 3277145)))) (node (node (node (lf 4630618117) (lf 85769020735499) (lf 90170691190816) (lf 4630618117)) (node (lf 125355869642914) (lf 8265105201110486532124) (lf 125355869642914) (lf 125355869642914)) (node (lf 1477229061188648968) (lf 125352782102580) (lf 1477229061188648968) (lf 1477229061188648968)) (node (lf 131957436235950) (lf 1103478674856214536) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 81605370723245044590002182) (lf 136348502523956) (lf 104465416306736) (lf 81605370723245044590002182)) (node (lf 4228243495) (lf 1026926274868150312) (lf 4228243495) (lf 4228243495)) (node (lf 1761491) (lf 954873077803057210) (lf 1761491) (lf 1761491)) (node (lf 1720444884563640414) (lf 16442982432) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 12282224791) (lf 1008916276754251848) (lf 12282224791) (lf 12282224791)) (node (lf 9076653868811560468630) (lf 918828887084318764) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 119311441764553) (lf 918839884214009920) (lf 119311441764553) (lf 119311441764553)) (node (lf 3260715) (lf 8191029983444245594120) (lf 3260715) (lf 3260715))) (node (node (lf 4228112411) (lf 9150359765465805717532) (lf 4228112411) (lf 4228112411)) (node (lf 14161600707) (lf 112155286782004) (lf 14161600707) (lf 14161600707)) (node (lf 6778806339) (lf 1117004865827848268) (lf 6778806339) (lf 6778806339)) (node (lf 3359079) (lf 7231916387398939181068) (lf 3359079) (lf 3359079)))) (node (node (node (lf 188423) (lf 126452897726504) (lf 7969741127546529169444) (lf 188423)) (node (lf 819750800901554310) (lf 819749693805658152) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 112163810721930) (lf 1008906378532044854) (lf 112163810721930) (lf 112163810721930)) (node (lf 2023669) (lf 134702523580428) (lf 2023669) (lf 2023669))) (node (node (lf 3288604689) (lf 1080963975456096310) (lf 12752191550) (lf 3288604689)) (node (lf 62125695672361) (lf 1026937269984591912) (lf 62125695672361) (lf 62125695672361)) (node (lf 121510599237829) (lf 112158642372666) (lf 121510599237829) (lf 121510599237829)) (node (lf 3178761) (lf 1103500667102363686) (lf 3178761) (lf 3178761))) (node (node (lf 10805747849) (lf 1117009264881107028) (lf 10805747849) (lf 10805747849)) (node (lf 532525) (lf 8855301941074556616748) (lf 532525) (lf 532525)) (node (lf 16711950553) (lf 8412724209487914467392) (lf 16711950553) (lf 16711950553)) (node (lf 3473719) (lf 828753600028393480) (lf 3473719) (lf 3473719))) (node (node (lf 53330676293663) (lf 819740897981153308) (lf 53330676293663) (lf 53330676293663)) (node (lf 97926681115941660810297348) (lf 1035933474257109044) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 195719848296484) (lf 1026937271729553492) (lf 195719848296484) (lf 195719848296484)) (node (lf 3408241) (lf 7305631310497920057364) (lf 3408241) (lf 3408241)))) (node (node (node (lf 13490004101) (lf 94567328989228) (lf 93469628776486) (lf 13490004101)) (node (lf 783720904639398026) (lf 105557411659816) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 13758931085) (lf 900819989488533558) (lf 13758931085) (lf 13758931085)) (node (lf 8121147495) (lf 1103503964429336596) (lf 8121147495) (lf 8121147495))) (node (node (lf 10403094675) (lf 125351036928011) (lf 8781532989073698357310) (lf 10403094675)) (node (lf 1080961229026328720) (lf 126450951569448) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 52232641372183) (lf 1026943867054456890) (lf 52232641372183) (lf 52232641372183)) (node (lf 3178773) (lf 2007224) (lf 3178773) (lf 3178773))) (node (node (lf 1269787) (lf 136348770959466) (lf 1269787) (lf 1269787)) (node (lf 106115691372719) (lf 8265105209906579554348) (lf 106115691372719) (lf 106115691372719)) (node (lf 15101305037) (lf 918844282260521032) (lf 15101305037) (lf 15101305037)) (node (lf 3162443) (lf 882806691161735176) (lf 3162443) (lf 3162443))) (node (node (lf 123708011454621) (lf 1026906483658801180) (lf 123708011454621) (lf 123708011454621)) (node (lf 8412670172896167502018) (lf 1008918473160097844) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1108016365720846534) (lf 1026938371241181270) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3539321) (lf 118757188632596) (lf 3539321) (lf 3539321)))))) (node (node (node (node (node (lf 548869) (lf 3383707) (lf 7305658333195195957270) (lf 548869)) (node (lf 2617548835) (lf 85770363158556) (lf 2617548835) (lf 2617548835)) (node (lf 8412670172896167501956) (lf 1117004865827602484) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 61030076801067) (lf 9150612004428334268512) (lf 61030076801067) (lf 61030076801067))) (node (node (lf 221195) (lf 100064618266676) (lf 972878685722574886) (lf 221195)) (node (lf 26941055131685) (lf 123151745187880) (lf 26941055131685) (lf 26941055131685)) (node (lf 6375989323) (lf 8412670160794827784246) (lf 6375989323) (lf 6375989323)) (node (lf 8523800631) (lf 1103472078725873686) (lf 8523800631) (lf 8523800631))) (node (node (lf 14161240211) (lf 7114014727) (lf 8191327250706466537534) (lf 14161240211)) (node (lf 3691421747) (lf 8456585256) (lf 3691421747) (lf 3691421747)) (node (lf 122610110881991) (lf 123153758814266) (lf 122610110881991) (lf 122610110881991)) (node (lf 3211543) (lf 1103490773510832196) (lf 3211543) (lf 3211543))) (node (node (lf 10537361555) (lf 774704900767809564) (lf 10537361555) (lf 10537361555)) (node (lf 105565935485086) (lf 9150593961442522431532) (lf 105565935485086) (lf 105565935485086)) (node (lf 1826911) (lf 8412670170690432434248) (lf 1826911) (lf 1826911)) (node (lf 3457357) (lf 7969849198544423469064) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1335443) (lf 819740903148535836) (lf 118757322850326) (lf 1335443)) (node (lf 8338730055520019054755) (lf 8412634117704157593628) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1035937878814244998) (lf 117656200593460) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 62129856929839) (lf 1117024657037197418) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 112710479093893) (lf 125351036878859) (lf 96768432144426) (lf 112710479093893)) (node (lf 1062946280693907596) (lf 125351036928040) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 131955087179920) (lf 918839882200645690) (lf 131955087179920) (lf 131955087179920)) (node (lf 136905775325369) (lf 16442933274) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 117108525670533) (lf 918839882200645643) (lf 8781623065464292442182) (lf 117108525670533)) (node (lf 101717107957927) (lf 94566456131628) (lf 101717107957927) (lf 101717107957927)) (node (lf 53332287348809) (lf 7822320312737077985344) (lf 53332287348809) (lf 53332287348809)) (node (lf 3211559) (lf 6493884492663606050824) (lf 3211559) (lf 3211559))) (node (node (lf 720662262378037388) (lf 6715389547731715719196) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 106115221553312) (lf 954863182198259764) (lf 106115221553312) (lf 106115221553312)) (node (lf 193520556769312) (lf 9150539935839179931724) (lf 193520556769312) (lf 193520556769312)) (node (lf 3408225) (lf 7305604284502109274124) (lf 3408225) (lf 3408225)))) (node (node (node (lf 10000343173) (lf 9060122664) (lf 96767761055776) (lf 10000343173)) (node (lf 25841275035683) (lf 8486511165991677591580) (lf 25841275035683) (lf 25841275035683)) (node (lf 13490512009) (lf 131948912394292) (lf 13490512009) (lf 13490512009)) (node (lf 24696987696) (lf 1103492968507588616) (lf 24696987696) (lf 24696987696))) (node (node (lf 1302667) (lf 8456142859) (lf 8781532981377116962864) (lf 1302667)) (node (lf 12819243183) (lf 918844280247222312) (lf 12819243183) (lf 12819243183)) (node (lf 1744981) (lf 109958276907066) (lf 1744981) (lf 1744981)) (node (lf 3195139) (lf 1103489671851704356) (lf 3195139) (lf 3195139))) (node (node (lf 7896026205551422750854) (lf 954875280248963148) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 136352328261814) (lf 1035922479140782124) (lf 136352328261814) (lf 136352328261814)) (node (lf 15101272279) (lf 8265096213702441074752) (lf 15101272279) (lf 15101272279)) (node (lf 3211569) (lf 7453205256490795139080) (lf 3211569) (lf 3211569))) (node (node (lf 10805829787) (lf 900805692213329948) (lf 10805829787) (lf 10805829787)) (node (lf 55530236715075) (lf 126450682773556) (lf 55530236715075) (lf 55530236715075)) (node (lf 15369789635) (lf 8265105231896812109908) (lf 15369789635) (lf 15369789635)) (node (lf 3359083) (lf 7969885229540465754124) (lf 3359083) (lf 3359083)))) (node (node (node (lf 1368199) (lf 136348770959400) (lf 7969786163542802956324) (lf 1368199)) (node (lf 22542605918217) (lf 954857684640038952) (lf 22542605918217) (lf 22542605918217)) (node (lf 1495237412451287052) (lf 1116992771199549494) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 2023635) (lf 1103464382010146836) (lf 2023635) (lf 2023635))) (node (node (lf 10805715081) (lf 105562444922938) (lf 13154844740) (lf 10805715081)) (node (lf 91882494582086001678942224) (lf 1008923970718318632) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 9002984002601856041108) (lf 116555346772026) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3326217) (lf 1103500667370799146) (lf 3326217) (lf 3326217))) (node (node (lf 14564139157) (lf 1117010364392734806) (lf 14564139157) (lf 14564139157)) (node (lf 1564735) (lf 900814490588217388) (lf 1564735) (lf 1564735)) (node (lf 14966939803) (lf 1026926275271098432) (lf 14966939803) (lf 14966939803)) (node (lf 3309887) (lf 91268592222216) (lf 3309887) (lf 3309887))) (node (node (lf 10625756950164884652048) (lf 8412535038512355262492) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 125907840311491) (lf 918844280247222324) (lf 125907840311491) (lf 125907840311491)) (node (lf 1099004218327990436) (lf 1117009263874359380) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3359091) (lf 12349243412) (lf 3359091) (lf 3359091))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506559) (lf 891813891356016662) (lf 77978150488493595035746308)) (node (lf 6644097059) (lf 7896071240443822080028) (lf 6644097059) (lf 6644097059)) (node (lf 47834058006599) (lf 1026937269984591924) (lf 47834058006599) (lf 47834058006599)) (node (lf 1630363545428901930) (lf 1117015861346893920) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 1269899) (lf 9328607284) (lf 104464745218086) (lf 1269899)) (node (lf 26941055082509) (lf 131948911951912) (lf 26941055082509) (lf 26941055082509)) (node (lf 7449862223) (lf 963870384271835190) (lf 7449862223) (lf 7449862223)) (node (lf 16712130791) (lf 1103489670912180246) (lf 16712130791) (lf 16712130791))) (node (node (lf 46732801122323) (lf 131948912001035) (lf 130854635290686) (lf 46732801122323)) (node (lf 12282388643) (lf 94561892728876) (lf 12282388643) (lf 12282388643)) (node (lf 118211661586583) (lf 125352782102586) (lf 118211661586583) (lf 118211661586583)) (node (lf 3326231) (lf 1103512763743715396) (lf 3326231) (lf 3326231))) (node (node (lf 18143888236557) (lf 864776894657396764) (lf 18143888236557) (lf 18143888236557)) (node (lf 4362592305) (lf 1035922479409578028) (lf 4362592305) (lf 4362592305)) (node (lf 69825498701855) (lf 8265105225299742343240) (lf 69825498701855) (lf 69825498701855)) (node (lf 3424597) (lf 107761266884616) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1089541) (lf 85771235573788) (lf 7305631313796454940698) (lf 1089541)) (node (lf 55528357437477) (lf 8265096193911231774748) (lf 55528357437477) (lf 55528357437477)) (node (lf 1646665) (lf 1080987063388209204) (lf 1646665) (lf 1646665)) (node (lf 69826438324327) (lf 1103463281693196296) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 7527046280383705464964) (lf 9060565044) (lf 7969903260431649685546) (lf 7527046280383705464964)) (node (lf 3288719403) (lf 136347495383080) (lf 3288719403) (lf 3288719403)) (node (lf 5839167571) (lf 1026926274868150330) (lf 5839167571) (lf 5839167571)) (node (lf 1121531563521802424) (lf 134702523744288) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 10256777031044682629126) (lf 1008911878976176192) (lf 8781650096957661364312) (lf 10256777031044682629126)) (node (lf 135802102669479) (lf 8412535047308448284716) (lf 135802102669479) (lf 135802102669479)) (node (lf 66526963769429) (lf 8855337980866691924032) (lf 66526963769429) (lf 66526963769429)) (node (lf 3326247) (lf 8190984947447971807240) (lf 3326247) (lf 3326247))) (node (node (lf 990879889489035404) (lf 7527046286976412385308) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 5033746499) (lf 1035927976698888244) (lf 5033746499) (lf 5033746499)) (node (lf 15101305049) (lf 9150548943038434689100) (lf 15101305049) (lf 15101305049)) (node (lf 3514795) (lf 7969714092754625363980) (lf 3514795) (lf 3514795)))) (node (node (node (lf 11074117765) (lf 3892641803) (lf 8781532972581023940640) (lf 11074117765)) (node (lf 30239724199971) (lf 9150611967044938924060) (lf 30239724199971) (lf 30239724199971)) (node (lf 14564270217) (lf 131949851967540) (lf 14564270217) (lf 14564270217)) (node (lf 974947) (lf 1103512759717183496) (lf 974947) (lf 974947))) (node (node (lf 1433759) (lf 954863185889493046) (lf 8191327243009885143088) (lf 1433759)) (node (lf 16040452267) (lf 954875276826345512) (lf 16040452267) (lf 16040452267)) (node (lf 48933972254741) (lf 954875276826345530) (lf 48933972254741) (lf 48933972254741)) (node (lf 3318163) (lf 16443015204) (lf 3318163) (lf 3318163))) (node (node (lf 14563860629) (lf 1117004867103031372) (lf 14563860629) (lf 14563860629)) (node (lf 34638576050203) (lf 94566456180780) (lf 34638576050203) (lf 34638576050203)) (node (lf 123709622493385) (lf 954868682575216704) (lf 123709622493385) (lf 123709622493385)) (node (lf 3391797) (lf 6272631650169745866760) (lf 3391797) (lf 3391797))) (node (node (lf 10671579287) (lf 1008892084880834588) (lf 10671579287) (lf 10671579287)) (node (lf 55530505183301) (lf 8456192052) (lf 55530505183301) (lf 55530505183301)) (node (lf 1035953273856082082) (lf 8412724220483030745172) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3506539) (lf 122055186694156) (lf 3506539) (lf 3506539)))) (node (node (node (lf 40134926016521) (lf 94567060160556) (lf 104464611000356) (lf 40134926016521)) (node (lf 1333088032240467976) (lf 1035922479140667432) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 15906480331) (lf 7896071254737473241142) (lf 15906480331) (lf 15906480331)) (node (lf 1728691) (lf 1103473178103300116) (lf 1728691) (lf 1728691))) (node (node (lf 1319057) (lf 116557292929082) (lf 13557497930) (lf 1319057)) (node (lf 132504104607919) (lf 1026943867054456872) (lf 132504104607919) (lf 132504104607919)) (node (lf 48934106587207) (lf 1008923970718318650) (lf 48934106587207) (lf 48934106587207)) (node (lf 3260685) (lf 1103500667773452336) (lf 3260685) (lf 3260685))) (node (node (lf 14564139145) (lf 123154363039840) (lf 14564139145) (lf 14564139145)) (node (lf 69823350956087) (lf 918828890439909420) (lf 69823350956087) (lf 69823350956087)) (node (lf 120960373571738) (lf 8855473088855513284672) (lf 120960373571738) (lf 120960373571738)) (node (lf 3162439) (lf 828759097586614280) (lf 3162439) (lf 3162439))) (node (node (lf 10805829789) (lf 819740902544556060) (lf 10805829789) (lf 10805829789)) (node (lf 125908377215173) (lf 1026930672914726964) (lf 125908377215173) (lf 125908377215173)) (node (lf 61029808136231) (lf 1117009264277127252) (lf 61029808136231) (lf 61029808136231)) (node (lf 3252619) (lf 107762072190996) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1335429) (lf 116557292929035) (lf 7305766419586253045782) (lf 1335429)) (node (lf 11476967587) (lf 864776897476165660) (lf 11476967587) (lf 11476967587)) (node (lf 98531217785703672605851654) (lf 1117009263874179124) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16175177901) (lf 1080989262411546724) (lf 16175177901) (lf 16175177901))) (node (node (lf 42334217805837) (lf 112155286732811) (lf 7969885243834116915238) (lf 42334217805837)) (node (lf 95119232770189) (lf 864791188308672552) (lf 95119232770189) (lf 95119232770189)) (node (lf 15101173905) (lf 1008906380545622070) (lf 15101173905) (lf 15101173905)) (node (lf 16577781943) (lf 16442900502) (lf 16577781943) (lf 16577781943))) (node (node (lf 10182981046450943836164) (lf 136347495383051) (lf 8191327254005001420868) (lf 10182981046450943836164)) (node (lf 3557072917) (lf 954857684640104492) (lf 3557072917) (lf 3557072917)) (node (lf 9076798002144061571222) (lf 126452293746746) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3178785) (lf 1103500669518282826) (lf 3178785) (lf 3178785))) (node (node (lf 2214830093) (lf 963856087935942684) (lf 2214830093) (lf 2214830093)) (node (lf 106115691389105) (lf 1116987273641803820) (lf 106115691389105) (lf 106115691389105)) (node (lf 15101321375) (lf 1008916274808094792) (lf 15101321375) (lf 15101321375)) (node (lf 3359063) (lf 8191327221019652587528) (lf 3359063) (lf 3359063)))) (node (node (node (lf 4630585349) (lf 1008892087498440732) (lf 12349292570) (lf 4630585349)) (node (lf 125905692565667) (lf 8855392004271011168284) (lf 125905692565667) (lf 125905692565667)) (node (lf 48933166948361) (lf 125351439925300) (lf 48933166948361) (lf 48933166948361)) (node (lf 16108085478) (lf 1103472077786349576) (lf 16108085478) (lf 16108085478))) (node (node (lf 647185) (lf 131948911951883) (lf 891813893100847152) (lf 647185)) (node (lf 3154468903) (lf 954868679756480552) (lf 3154468903) (lf 3154468903)) (node (lf 1745107) (lf 1116998268757737530) (lf 1745107) (lf 1745107)) (node (lf 1941725) (lf 1103492970118201376) (lf 1941725) (lf 1941725))) (node (node (lf 10671546515) (lf 918844284206678088) (lf 10671546515) (lf 10671546515)) (node (lf 9076653869361651925142) (lf 819749698637578284) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12691900403601495457864) (lf 7896125303430559924288) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 3162411) (lf 7969660047360073564168) (lf 3162411) (lf 3162411))) (node (node (lf 4228128799) (lf 8486276978811053899804) (lf 4228128799) (lf 4228128799)) (node (lf 14161584323) (lf 100064014286900) (lf 14161584323) (lf 14161584323)) (node (lf 1859683) (lf 1026932873683042380) (lf 1859683) (lf 1859683)) (node (lf 3457381) (lf 7305658327697637818380) (lf 3457381) (lf 3457381)))) (node (node (node (lf 13221798021) (lf 117656804573224) (lf 118757993938976) (lf 13221798021)) (node (lf 88859811120685952352403462) (lf 1080949679992946716) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 99740291179273090748661770) (lf 918834384642457654) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 811059) (lf 1103472078054785036) (lf 811059) (lf 811059))) (node (node (lf 3288473613) (lf 1026920779659116598) (lf 891817192172601406) (lf 3288473613)) (node (lf 1450033) (lf 1117004865827602472) (lf 1450033) (lf 1450033)) (node (lf 1531270608053633044) (lf 112157300195386) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3514795) (lf 1103489671985922086) (lf 3514795) (lf 3514795))) (node (node (lf 12416376969) (lf 1035944471588290644) (lf 12416376969) (lf 12416376969)) (node (lf 483373) (lf 8265006130714777223212) (lf 483373) (lf 483373)) (node (lf 16711885013) (lf 8855401031261475225664) (lf 16711885013) (lf 16711885013)) (node (lf 3359031) (lf 7969732104954111623176) (lf 3359031) (lf 3359031))) (node (node (lf 14966579351) (lf 1080949679992504348) (lf 14966579351) (lf 14966579351)) (node (lf 55531042021381) (lf 963875879145439284) (lf 55531042021381) (lf 55531042021381)) (node (lf 195719848542244) (lf 1026937270387376212) (lf 195719848542244) (lf 195719848542244)) (node (lf 3285391) (lf 7305604288900155785236) (lf 3285391) (lf 3285391)))) (node (node (node (lf 9740205152082650513412) (lf 1026915279751708683) (lf 118758262374436) (lf 9740205152082650513412)) (node (lf 90067113590792198824411146) (lf 94566456066088) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 112713566560397) (lf 864791191127326774) (lf 112713566560397) (lf 112713566560397)) (node (lf 2007253) (lf 1103489670777962516) (lf 2007253) (lf 2007253))) (node (node (lf 1812111379) (lf 117657073008698) (lf 15973417070) (lf 1812111379)) (node (lf 132504104607889) (lf 1035953265466703912) (lf 132504104607889) (lf 132504104607889)) (node (lf 48934106488855) (lf 1080981565829988410) (lf 48934106488855) (lf 48934106488855)) (node (lf 3244303) (lf 134703463465030) (lf 3244303) (lf 3244303))) (node (node (lf 972878684649324680) (lf 1080990363735162982) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 96111964126363120197550110) (lf 8855392013067104190508) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1810637) (lf 9150666030031676768320) (lf 1810637) (lf 1810637)) (node (lf 3293511) (lf 7969786148149640167432) (lf 3293511) (lf 3293511))) (node (node (lf 12953329821) (lf 954848888547131420) (lf 12953329821) (lf 12953329821)) (node (lf 117111747289221) (lf 109959619084340) (lf 117111747289221) (lf 117111747289221)) (node (lf 127008828350631) (lf 1026938369899003990) (lf 127008828350631) (lf 127008828350631)) (node (lf 3449251) (lf 8781541973183208931348) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1597575) (lf 85764591550475) (lf 107762206408726) (lf 1597575)) (node (lf 12013854883) (lf 7822320292945868685340) (lf 12013854883) (lf 12013854883)) (node (lf 118210990497987) (lf 1035945568885194804) (lf 118210990497987) (lf 118210990497987)) (node (lf 1957999) (lf 1117019159479009382) (lf 1957999) (lf 1957999))) (node (node (lf 81000834017453136398098442) (lf 117653515960331) (lf 118758396592166) (lf 81000834017453136398098442)) (node (lf 130304007577741) (lf 109955995090984) (lf 130304007577741) (lf 130304007577741)) (node (lf 16174882961) (lf 1035927978309894198) (lf 16174882961) (lf 16174882961)) (node (lf 206716307161176) (lf 1103473178505953306) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 117108525670547) (lf 900825483422728199) (lf 7969903275824812474438) (lf 117108525670547)) (node (lf 34638307581975) (lf 1035922479140732972) (lf 34638307581975) (lf 34638307581975)) (node (lf 1777753) (lf 1117024657037197370) (lf 1777753) (lf 1777753)) (node (lf 3293473) (lf 16443490398) (lf 3293473) (lf 3293473))) (node (node (lf 86322065875085) (lf 1080949679992406044) (lf 86322065875085) (lf 86322065875085)) (node (lf 869299194036617376) (lf 100059450884148) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 1843297) (lf 109959619362888) (lf 1843297) (lf 1843297)) (node (lf 3342681) (lf 7305577262904345001996) (lf 3342681) (lf 3342681)))) (node (node (node (lf 2483200005) (lf 1116978478555529244) (lf 91270202834976) (lf 2483200005)) (node (lf 125355399856260) (lf 8412679153700431380508) (lf 125355399856260) (lf 125355399856260)) (node (lf 13490512069) (lf 126450951569460) (lf 13490512069) (lf 13490512069)) (node (lf 16040902830) (lf 134702523547656) (lf 16040902830) (lf 16040902830))) (node (node (lf 1187979) (lf 136347495333899) (lf 7305793455477668479024) (lf 1187979)) (node (lf 7449468967) (lf 1035933474257109032) (lf 7449468967) (lf 7449468967)) (node (lf 14430134467) (lf 963880277192015930) (lf 14430134467) (lf 14430134467)) (node (lf 1720444884563640382) (lf 1103512761327796256) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 14429708439) (lf 1026930675263766600) (lf 14429708439) (lf 14429708439)) (node (lf 12953526455) (lf 954857684640153644) (lf 12953526455) (lf 12953526455)) (node (lf 136903762043093) (lf 8855355995265201438784) (lf 136903762043093) (lf 136903762043093)) (node (lf 3309867) (lf 82472499068936) (lf 3309867) (lf 3309867))) (node (node (lf 6375596059) (lf 774704906270769180) (lf 6375596059) (lf 6375596059)) (node (lf 15235342531) (lf 116553870164020) (lf 15235342531) (lf 15235342531)) (node (lf 7181492323) (lf 112158642618444) (lf 7181492323) (lf 7181492323)) (node (lf 3408231) (lf 96766418878476) (lf 3408231) (lf 3408231)))) (node (node (node (lf 319495) (lf 126453166161960) (lf 91270471270436) (lf 319495)) (node (lf 1035923583015338118) (lf 94561892663336) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1679437) (lf 1026920777309962294) (lf 1679437) (lf 1679437)) (node (lf 2007267) (lf 1103489670241091596) (lf 2007267) (lf 2007267))) (node (node (lf 9731940489) (lf 1116992772206690358) (lf 1071961177267748926) (lf 9731940489)) (node (lf 62126769446957) (lf 1035944469373550632) (lf 62126769446957) (lf 62126769446957)) (node (lf 119311307415701) (lf 963886874261880890) (lf 119311307415701) (lf 119311307415701)) (node (lf 3211529) (lf 1103503965637296166) (lf 3211529) (lf 3211529))) (node (node (lf 12416458901) (lf 1008923973335646294) (lf 12416458901) (lf 12416458901)) (node (lf 532509) (lf 864785694911365164) (lf 532509) (lf 532509)) (node (lf 16711885001) (lf 1008911876761583680) (lf 16711885001) (lf 16711885001)) (node (lf 3522871) (lf 7231871349203642138632) (lf 3522871) (lf 3522871))) (node (node (lf 53328528777233) (lf 7379517370382741323804) (lf 53328528777233) (lf 53328528777233)) (node (lf 112713432342723) (lf 105560230330420) (lf 112713432342723) (lf 112713432342723)) (node (lf 125909316706469) (lf 1035944469642133588) (lf 125909316706469) (lf 125909316706469)) (node (lf 3441009) (lf 7969714097152671875092) (lf 3441009) (lf 3441009)))) (node (node (node (lf 13490069641) (lf 1080958477629521964) (lf 828759099599880230) (lf 13490069641)) (node (lf 95669055742090) (lf 109955995041832) (lf 95669055742090) (lf 95669055742090)) (node (lf 14832738445) (lf 918834386655871030) (lf 14832738445) (lf 14832738445)) (node (lf 8121147479) (lf 16442884116) (lf 8121147479) (lf 8121147479))) (node (node (lf 12013707411) (lf 126450682773511) (lf 7969885257028256448574) (lf 12013707411)) (node (lf 8855301943827497320592) (lf 1080990361923141672) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 103367511432038939215151174) (lf 1035951066443415610) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3195157) (lf 134706147819630) (lf 3195157) (lf 3195157))) (node (node (lf 85231410240267290920763402) (lf 8456585223) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 106115691372703) (lf 8412679162496524402732) (lf 106115691372703) (lf 106115691372703)) (node (lf 15101304989) (lf 9150503904843137646664) (lf 15101304989) (lf 15101304989)) (node (lf 3195211) (lf 891813890416492552) (lf 3195211) (lf 3195211))) (node (node (lf 12953329809) (lf 1035913683047759900) (lf 12953329809) (lf 12953329809)) (node (lf 7822338331541218279556) (lf 1026932871938015284) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1108016365720846502) (lf 1035945570495938646) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3187075) (lf 122055723565076) (lf 3187075) (lf 3187075)))))) (node (node (node (node (node (lf 286731) (lf 3408255) (lf 91269531746326) (lf 286731)) (node (lf 2885984291) (lf 7379562406379015110684) (lf 2885984291) (lf 2885984291)) (node (lf 1630279) (lf 112158642372660) (lf 1630279) (lf 1630279)) (node (lf 61030076604459) (lf 1026943868799320160) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 352267) (lf 100064886702132) (lf 999900283486847014) (lf 352267)) (node (lf 3288703019) (lf 125351036878888) (lf 3288703019) (lf 3288703019)) (node (lf 7449731147) (lf 954863183674900534) (lf 7449731147) (lf 7449731147)) (node (lf 7986798679) (lf 1103473178237517846) (lf 7986798679) (lf 7986798679))) (node (node (lf 7748434236364146507923) (lf 7114014731) (lf 118760007204926) (lf 7748434236364146507923)) (node (lf 3959873587) (lf 1117024657037197352) (lf 3959873587) (lf 3959873587)) (node (lf 122610110881943) (lf 125351439925306) (lf 122610110881943) (lf 122610110881943)) (node (lf 3227927) (lf 1103500669115629636) (lf 3227927) (lf 3227927))) (node (node (lf 711654513434574986) (lf 85765396955164) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 864796144030826654) (lf 1008900882987483180) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 69825498701911) (lf 954873079279550536) (lf 69825498701911) (lf 69825498701911)) (node (lf 3490125) (lf 104462731952136) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1597587) (lf 85765799510023) (lf 122055857782806) (lf 1597587)) (node (lf 1351717) (lf 9150503880653881835548) (lf 1351717) (lf 1351717)) (node (lf 8486466154191170060422) (lf 1026943867054456884) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 69826572574823) (lf 136347898544234) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 112711552966797) (lf 126452897726516) (lf 855785095679164458) (lf 112711552966797)) (node (lf 1062944631225090188) (lf 126450682773544) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 131956429389968) (lf 954868679756480570) (lf 131956429389968) (lf 131956429389968)) (node (lf 136905708437720) (lf 1103472079396962336) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 954848892909928580) (lf 954868683447631936) (lf 122059079008326) (lf 954848892909928580)) (node (lf 105015777091751) (lf 819749694074175532) (lf 105015777091751) (lf 105015777091751)) (node (lf 66526963769431) (lf 7896107289032050409536) (lf 66526963769431) (lf 66526963769431)) (node (lf 3227943) (lf 7231754255613330292744) (lf 3227943) (lf 3227943))) (node (node (lf 990879889489084564) (lf 774704901707366428) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 1597507) (lf 963870381587218484) (lf 1597507) (lf 1597507)) (node (lf 15101321437) (lf 954875279644983372) (lf 15101321437) (lf 15101321437)) (node (lf 3440993) (lf 7969687071156861091852) (lf 3440993) (lf 3440993)))) (node (node (node (lf 11074084997) (lf 3489988619) (lf 12349341728) (lf 11074084997)) (node (lf 30239321546787) (lf 1008892085552283676) (lf 30239321546787) (lf 30239321546787)) (node (lf 14564270277) (lf 136347495776308) (lf 14564270277) (lf 14564270277)) (node (lf 16175194289) (lf 1103500665089097736) (lf 16175194289) (lf 16175194289))) (node (node (lf 1433739) (lf 100064886734902) (lf 7969885249331675054128) (lf 1433739)) (node (lf 16040468655) (lf 954873077803057192) (lf 16040468655) (lf 16040468655)) (node (lf 48933972369477) (lf 1080973869248479290) (lf 48933972369477) (lf 48933972369477)) (node (lf 3227907) (lf 1103490771363348516) (lf 3227907) (lf 3227907))) (node (node (lf 10805764245) (lf 1026932874287022156) (lf 10805764245) (lf 10805764245)) (node (lf 4228341803) (lf 94565114003500) (lf 4228341803) (lf 4228341803)) (node (lf 136903762043081) (lf 8412670166292385923136) (lf 136903762043081) (lf 136903762043081)) (node (lf 3244337) (lf 8191075019440519381000) (lf 3244337) (lf 3244337))) (node (node (lf 10805829783) (lf 918820090991247388) (lf 10805829783) (lf 10805829783)) (node (lf 46734412128323) (lf 7114014772) (lf 46734412128323) (lf 46734412128323)) (node (lf 15369789603) (lf 8412679184486756958292) (lf 15369789603) (lf 15369789603)) (node (lf 3391851) (lf 108861046964236) (lf 3391851) (lf 3391851)))) (node (node (node (lf 1630343) (lf 94561490010123) (lf 96768029491236) (lf 1630343)) (node (lf 26940786663433) (lf 963864884028997672) (lf 26940786663433) (lf 26940786663433)) (node (lf 182524098150412) (lf 7379562420672666271798) (lf 182524098150412) (lf 182524098150412)) (node (lf 2023603) (lf 1103466581033435156) (lf 2023603) (lf 2023603))) (node (node (lf 11879456905) (lf 109955995090951) (lf 972886383511928902) (lf 11879456905)) (node (lf 91882494649641645491159056) (lf 1026938369496236072) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 9003002017000365523092) (lf 1080980466318344250) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3178765) (lf 16443064362) (lf 3178765) (lf 3178765))) (node (node (lf 12416458889) (lf 117656804900950) (lf 12416458889) (lf 12416458889)) (node (lf 35738356244535) (lf 9150485875051465343020) (lf 35738356244535) (lf 35738356244535)) (node (lf 122060556353738) (lf 8855464081656258527296) (lf 122060556353738) (lf 122060556353738)) (node (lf 3350935) (lf 8781397851398063046664) (lf 3350935) (lf 3350935))) (node (node (lf 10625756967207516225564) (lf 8486322014807327686684) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 125908377182403) (lf 954873077803057204) (lf 125908377182403) (lf 125908377182403)) (node (lf 9003074083391570215076) (lf 116556689129556) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3391859) (lf 104463537258516) (lf 3391859) (lf 3391859))))) (node (node (node (node (lf 1106053) (lf 3539327) (lf 972878684648833046) (lf 1106053)) (node (lf 3422904355) (lf 8265006121918684200988) (lf 3422904355) (lf 3422904355)) (node (lf 56630151028807) (lf 1035944469373550644) (lf 56630151028807) (lf 56630151028807)) (node (lf 1630361895557480490) (lf 1035953265735155812) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 1400971) (lf 105562176487476) (lf 7969876236634862157862) (lf 1400971)) (node (lf 11068262641749675245580) (lf 136347495333928) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 15101173961) (lf 8412724203990356328502) (lf 15101173961) (lf 15101173961)) (node (lf 16712130775) (lf 1103490770423824406) (lf 16712130775) (lf 16712130775))) (node (node (lf 46732801187861) (lf 131950724382778) (lf 7969885260326791331908) (lf 46732801187861)) (node (lf 12282388627) (lf 864785690750517292) (lf 12282388627) (lf 12282388627)) (node (lf 122609976533143) (lf 126450951569466) (lf 122609976533143) (lf 122609976533143)) (node (lf 3162395) (lf 1103500669249847366) (lf 3162395) (lf 3162395))) (node (node (lf 15944730714125) (lf 900805692213231644) (lf 15944730714125) (lf 15944730714125)) (node (lf 4362592289) (lf 8855473077860397006892) (lf 4362592289) (lf 4362592289)) (node (lf 12913153249393488019486) (lf 8412679177889687191624) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3473749) (lf 8191246156226359771144) (lf 3473749) (lf 3473749)))) (node (node (node (lf 872488965) (lf 900805696441352220) (lf 7969714100451206758426) (lf 872488965)) (node (lf 55528894308389) (lf 8412670146501176623132) (lf 55528894308389) (lf 55528894308389)) (node (lf 48933166964805) (lf 1117015860944044084) (lf 48933166964805) (lf 48933166964805)) (node (lf 110620845065368920025317422) (lf 1103464381204840456) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 7527046286980976582794) (lf 7113965579) (lf 118758665027626) (lf 7527046286980976582794)) (node (lf 3288719399) (lf 8456192040) (lf 3288719399) (lf 3288719399)) (node (lf 5704933443) (lf 1035933474257109050) (lf 5704933443) (lf 5704933443)) (node (lf 136905573990584) (lf 1103486373048336416) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 10256777044238822162438) (lf 1035933476472012864) (lf 130856380121176) (lf 10256777044238822162438)) (node (lf 105015642742935) (lf 8486322023603420708908) (lf 105015642742935) (lf 105015642742935)) (node (lf 66526426865737) (lf 9150485886046581620800) (lf 66526426865737) (lf 66526426865737)) (node (lf 3408169) (lf 76974940848136) (lf 3408169) (lf 3408169))) (node (node (lf 1302559) (lf 7822194192156302082076) (lf 1302559) (lf 1302559)) (node (lf 5570617411) (lf 100062672109620) (lf 5570617411) (lf 5570617411)) (node (lf 15101304993) (lf 963882478899740748) (lf 15101304993) (lf 15101304993)) (node (lf 3375461) (lf 87970325725196) (lf 3375461) (lf 3375461)))) (node (node (node (lf 13221601413) (lf 109960223064104) (lf 108862389141536) (lf 13221601413)) (node (lf 88858040197222780681601030) (lf 1026906485403975708) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 972888033719779464) (lf 136347898544180) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 974931) (lf 1103463281961631756) (lf 974931) (lf 974931))) (node (node (lf 783713206245867654) (lf 963870384875814966) (lf 118759067680816) (lf 783713206245867654)) (node (lf 12819226791) (lf 1026932871938015272) (lf 12819226791) (lf 12819226791)) (node (lf 1531272257522516036) (lf 963882476215304250) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3350935) (lf 1103512761596231716) (lf 3350935) (lf 3350935))) (node (node (lf 10805764233) (lf 963886877550231636) (lf 10805764233) (lf 10805764233)) (node (lf 11584834533905444192282) (lf 7527136367765052981292) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 15101272277) (lf 8265105220901695832128) (lf 15101272277) (lf 15101272277)) (node (lf 3473717) (lf 828752500516749320) (lf 3473717) (lf 3473717))) (node (node (lf 12819095707) (lf 1026906483658752028) (lf 12819095707) (lf 12819095707)) (node (lf 42336097181701) (lf 900825483422728244) (lf 42336097181701) (lf 42336097181701)) (node (lf 1876069) (lf 1008922871877861460) (lf 1876069) (lf 1876069)) (node (lf 3539307) (lf 8191029990041315360788) (lf 3539307) (lf 3539307)))) (node (node (node (lf 9740061023700435124228) (lf 94561892663307) (lf 107763145932836) (lf 9740061023700435124228)) (node (lf 1333091880732491784) (lf 94565113888808) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 13758980237) (lf 8265006136212335362102) (lf 13758980237) (lf 13758980237)) (node (lf 1108019663920054450) (lf 1103475377126588436) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 1450129) (lf 116557561364538) (lf 999917876880851032) (lf 1450129)) (node (lf 106114751766673) (lf 1035951066443415592) (lf 106114751766673) (lf 106114751766673)) (node (lf 48934106587159) (lf 1026938369496236090) (lf 48934106587159) (lf 48934106587159)) (node (lf 3293453) (lf 16443113520) (lf 3293453) (lf 3293453))) (node (node (lf 828750302433935496) (lf 1080989263955099748) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 69823216705591) (lf 7896161321232462676012) (lf 69823216705591) (lf 69823216705591)) (node (lf 122059885199514) (lf 1035933475868033088) (lf 122059885199514) (lf 122059885199514)) (node (lf 3211591) (lf 7231916385199915925512) (lf 3211591) (lf 3211591))) (node (node (lf 12953329823) (lf 864776894657544220) (lf 12953329823) (lf 12953329823)) (node (lf 117111478853765) (lf 109958276907060) (lf 117111478853765) (lf 117111478853765)) (node (lf 65427854647335) (lf 8412724221582542372950) (lf 65427854647335) (lf 65427854647335)) (node (lf 3375481) (lf 7969885233938512265236) (lf 3375481) (lf 3375481))))) (node (node (node (node (lf 1597573) (lf 117656804573195) (lf 7969849206241004863510) (lf 1597573)) (node (lf 12013838499) (lf 8855301932278463594524) (lf 12013838499) (lf 12013838499)) (node (lf 98531217821732469624815622) (lf 116556688949300) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15906676941) (lf 125352782151780) (lf 15906676941) (lf 15906676941))) (node (node (lf 80999653353768227677749252) (lf 116557292929076) (lf 108862791794726) (lf 80999653353768227677749252)) (node (lf 130303739125901) (lf 1026920777309929512) (lf 130303739125901) (lf 130303739125901)) (node (lf 16174915729) (lf 1026920777712959542) (lf 16174915729) (lf 16174915729)) (node (lf 16577650871) (lf 1103512760656707606) (lf 16577650871) (lf 16577650871))) (node (node (lf 10182981059645083369476) (lf 136348770959418) (lf 118760409858116) (lf 10182981059645083369476)) (node (lf 1387137825643986964) (lf 963864884029063212) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 9076770979996205891734) (lf 131948912394298) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3211553) (lf 16443326538) (lf 3211553) (lf 3211553))) (node (node (lf 1946329101) (lf 1008892084880736284) (lf 1946329101) (lf 1946329101)) (node (lf 106115691389089) (lf 94566456573996) (lf 106115691389089) (lf 106115691389089)) (node (lf 123710025162911) (lf 9150593976835685220424) (lf 123710025162911) (lf 123710025162911)) (node (lf 3424599) (lf 118756383326216) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1409392645) (lf 1026906486007955484) (lf 118757591285786) (lf 1409392645)) (node (lf 125905692565637) (lf 9150539909450900865052) (lf 125905692565637) (lf 125905692565637)) (node (lf 1477229061188665412) (lf 1080989262411497524) (lf 1477229061188665412) (lf 1477229061188665412)) (node (lf 131957436235950) (lf 1103473177297993736) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 385055) (lf 131950724382772) (lf 972878686393663536) (lf 385055)) (node (lf 4228243499) (lf 963875879145439272) (lf 4228243499) (lf 4228243499)) (node (lf 14295916739) (lf 105561572507706) (lf 14295916739) (lf 14295916739)) (node (lf 16376496348) (lf 1103500666699710496) (lf 16376496348) (lf 16376496348))) (node (node (lf 12282159251) (lf 954873081225707592) (lf 12282159251) (lf 12282159251)) (node (lf 9076626847213796245654) (lf 864785690750566444) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 12691900407449987481672) (lf 8265060184905422045248) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 3195179) (lf 81372987424776) (lf 3195179) (lf 3195179))) (node (node (lf 6375612447) (lf 774704904928591900) (lf 6375612447) (lf 6375612447)) (node (lf 15235326147) (lf 105557411708980) (lf 15235326147) (lf 15235326147)) (node (lf 6913040483) (lf 8855473095452583051340) (lf 6913040483) (lf 6913040483)) (node (lf 3506533) (lf 91268860657676) (lf 3506533) (lf 3506533)))) (node (node (node (lf 1105927) (lf 123154362794024) (lf 8781623044573571514400) (lf 1105927)) (node (lf 127005875298467) (lf 85770363551772) (lf 127005875298467) (lf 127005875298467)) (node (lf 12175328513094792527882) (lf 954863182198292534) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 679987) (lf 1103473177566429196) (lf 679987) (lf 679987))) (node (node (lf 2214731785) (lf 1035927978913873974) (lf 972881985465417790) (lf 2214731785)) (node (lf 62125695688745) (lf 963886874261880872) (lf 62125695688745) (lf 62125695688745)) (node (lf 1531272257522401300) (lf 1080976068271767610) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3547567) (lf 1103490771497566246) (lf 3547567) (lf 3547567))) (node (node (lf 14563860617) (lf 116555346771979) (lf 14563860617) (lf 14563860617)) (node (lf 483357) (lf 8412580083304722071596) (lf 483357) (lf 483357)) (node (lf 136904298930377) (lf 9150548936441364922432) (lf 136904298930377) (lf 136904298930377)) (node (lf 3408183) (lf 90169080578056) (lf 3408183) (lf 3408183))) (node (node (lf 14966841503) (lf 1116978477548339228) (lf 14966841503) (lf 14966841503)) (node (lf 97926090784102505085681668) (lf 1008911876090232884) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1603336999258325028) (lf 8855464092651374805076) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3309935) (lf 7969687075554907602964) (lf 3309935) (lf 3309935)))) (node (node (node (lf 9740205152083120300038) (lf 1035922481624170540) (lf 122056797306916) (lf 9740205152083120300038)) (node (lf 90068884478223274941366282) (lf 100059182432296) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14832738501) (lf 8855301946572114755638) (lf 14832738501) (lf 14832738501)) (node (lf 2023543) (lf 1103490770289606676) (lf 2023543) (lf 2023543))) (node (node (lf 1812127763) (lf 123154362794042) (lf 7969876249829001691198) (lf 1812127763)) (node (lf 864788446912544912) (lf 1117018059967332392) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 52232641470535) (lf 1117010363385823290) (lf 52232641470535) (lf 52232641470535)) (node (lf 3260687) (lf 134704671424600) (lf 3260687) (lf 3260687))) (node (node (lf 972878685320429704) (lf 1117019160485757030) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 96114251527134608856825886) (lf 9150539918246993887276) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 1810589) (lf 1080969472141819968) (lf 1810589) (lf 1810589)) (node (lf 3342663) (lf 96766150443016) (lf 3342663) (lf 3342663))) (node (node (lf 15100813469) (lf 963856087936090140) (lf 15100813469) (lf 15100813469)) (node (lf 125907840311429) (lf 954875276826345524) (lf 125907840311429) (lf 125907840311429)) (node (lf 131407143297191) (lf 8855464093750886432854) (lf 131407143297191) (lf 131407143297191)) (node (lf 3473785) (lf 8781559987581718446100) (lf 3473785) (lf 3473785))))) (node (node (node (node (lf 1204363) (lf 85765396856839) (lf 7969885235038023893014) (lf 1204363)) (node (lf 15235080355) (lf 8265042150715703230492) (lf 15235080355) (lf 15235080355)) (node (lf 127008023060679) (lf 117654858416180) (lf 127008023060679) (lf 127008023060679)) (node (lf 62129856929895) (lf 126452293779558) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 81000834017453136196747268) (lf 123154362794036) (lf 122056931524646) (lf 81000834017453136196747268)) (node (lf 130303739076749) (lf 112155286781992) (lf 130303739076749) (lf 130303739076749)) (node (lf 16175079569) (lf 100064014712886) (lf 16175079569) (lf 16175079569)) (node (lf 25233924214) (lf 134702523695130) (lf 25233924214) (lf 25233924214))) (node (node (lf 10537312389) (lf 900825487650652224) (lf 111063962566726) (lf 10537312389)) (node (lf 11437512784544503578662) (lf 94565113954348) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 53332287348821) (lf 131949851967546) (lf 53332287348821) (lf 53332287348821)) (node (lf 3359011) (lf 16443621486) (lf 3359011) (lf 3359011))) (node (node (lf 88521223348365) (lf 1116978477548240924) (lf 88521223348365) (lf 88521223348365)) (node (lf 106115624272048) (lf 864791188308672564) (lf 106115624272048) (lf 106115624272048)) (node (lf 53332690018337) (lf 1117002667207360584) (lf 53332690018337) (lf 53332690018337)) (node (lf 3318163) (lf 7969660049559096819724) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4630683653) (lf 85770967695388) (lf 7231889376796291186720) (lf 4630683653)) (node (lf 1026915284114751620) (lf 8855401011470265925660) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 119310502125765) (lf 1080990361923141684) (lf 119310502125765) (lf 119310502125765)) (node (lf 1974385) (lf 1103486371437723656) (lf 1974385) (lf 1974385))) (node (node (lf 1187975) (lf 136348770959412) (lf 7453367408067613327408) (lf 1187975)) (node (lf 7449600047) (lf 105560230330408) (lf 7449600047) (lf 7449600047)) (node (lf 14430134419) (lf 1008916274136809530) (lf 14430134419) (lf 14430134419)) (node (lf 1720444884563509310) (lf 1103473179177041956) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 14429905047) (lf 1035937874518523976) (lf 14429905047) (lf 14429905047)) (node (lf 136902151184567) (lf 963864884029112364) (lf 136902151184567) (lf 136902151184567)) (node (lf 14564384981) (lf 9150503900445091135552) (lf 14564384981) (lf 14564384981)) (node (lf 3391789) (lf 6125039683181291503624) (lf 3391789) (lf 3391789))) (node (node (lf 4228112407) (lf 819740897712701468) (lf 4228112407) (lf 4228112407)) (node (lf 15235375299) (lf 117653516009524) (lf 15235375299) (lf 15235375299)) (node (lf 6913024067) (lf 9150666036628746534988) (lf 6913024067) (lf 6913024067)) (node (lf 3424615) (lf 882806691430170636) (lf 3424615) (lf 3424615)))) (node (node (node (lf 581639) (lf 9329000488) (lf 93469494558756) (lf 581639)) (node (lf 1035927981061849222) (lf 864785690750451752) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 42336231399437) (lf 1035927976698921014) (lf 42336231399437) (lf 42336231399437)) (node (lf 2007251) (lf 1103490769752735756) (lf 2007251) (lf 2007251))) (node (node (lf 10805715085) (lf 100064014286855) (lf 891820490707484740) (lf 10805715085)) (node (lf 62126769446953) (lf 116555346772008) (lf 62126769446953) (lf 62126769446953)) (node (lf 121510330671253) (lf 1008922871206674490) (lf 121510330671253) (lf 121510330671253)) (node (lf 3227913) (lf 16443031590) (lf 3227913) (lf 3227913))) (node (node (lf 14563942549) (lf 1026938371845161046) (lf 14563942549) (lf 14563942549)) (node (lf 434221) (lf 7527172396562072010796) (lf 434221) (lf 434221)) (node (lf 9150593986187843240136) (lf 8855446067257749012544) (lf 9150593986187843240136) (lf 9150593986187843240136)) (node (lf 3391803) (lf 7305658325498614562824) (lf 3391803) (lf 3391803))) (node (node (lf 53330676293661) (lf 7822239228152575868956) (lf 53330676293661) (lf 53330676293661)) (node (lf 117111478853827) (lf 1080969471201902644) (lf 117111478853827) (lf 117111478853827)) (node (lf 130307497435301) (lf 8855473099850629562452) (lf 130307497435301) (lf 130307497435301)) (node (lf 3457393) (lf 91269397528596) (lf 3457393) (lf 3457393)))) (node (node (node (lf 900799099506311300) (lf 1116987274648551468) (lf 7969786164642314584102) (lf 900799099506311300)) (node (lf 94569476931722) (lf 112155286732840) (lf 94569476931722) (lf 94569476931722)) (node (lf 15906480269) (lf 8855355989767643299894) (lf 15906480269) (lf 15906480269)) (node (lf 8121147447) (lf 1103512760522489876) (lf 8121147447) (lf 8121147447))) (node (node (lf 14161191059) (lf 126452897726522) (lf 8191246185913173721150) (lf 14161191059)) (node (lf 1080969475564880016) (lf 126452293746728) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 103367511432038939215151126) (lf 123152416636986) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3227925) (lf 1103489673596534846) (lf 3227925) (lf 3227925))) (node (node (lf 10404098780955983101962) (lf 1117024658043895920) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 864796144030826654) (lf 963864886713696300) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 14832804045) (lf 918844283602698312) (lf 14832804045) (lf 14832804045)) (node (lf 3293515) (lf 972878683709308936) (lf 3293515) (lf 3293515))) (node (node (lf 15101075617) (lf 85769020981276) (lf 15101075617) (lf 15101075617)) (node (lf 8412634141899923931268) (lf 1035940071326974004) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1071983720075411622) (lf 1080981566769725526) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3219847) (lf 8781650059574266019860) (lf 3219847) (lf 3219847)))))))
set_option maxRecDepth 524288 in
private def p31542 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ba940c283047147ce06c91f2a4ff185c35b46a78a8e1a3c353527d8562036c1c882e2a46306ec02e831d246110ae033842aa4f7166c93cc4bb0ad91d963cf8764a4ef18841c1470f8ffa1c3a93ac08301aa0a3401c8096a4e703cc0955271804e100a937c02700261124200526d845e450a935c1c7019d49a60148402a4cf084c11e5265883e145a931c2cd0c791bde030804700fd02ee37b80baa4c3039c06751dda3ba026a380c7d50e01497e0fa83a4a4bb033c07080eb0359496e3b686daa4b31cf40f451dfa3be02ea8dfc2b5237d1dbe3b7877d8ffe1df292bc08f0582033a92ac2f3019d478605d91e102592c261978388960303849114afd95fa2c043168b08a44701949115253858e4942119c23306b20b8a928c0ef019d002618e8008a49f00bc04d524d8dbe1ce237ac0bb0dea1b7c03946f98df202ea925c059025949263038456a48f0d9c0f146f18de202ea3f3c8010fce19628f4c21505512a4e1b48a92a39b0164132803300dd1cae36f87468c63035c13382af00110de60d780c1019a1ae431883790c7e0e2c17f400980b247a43cf872b049e002400191cca3d30164371870b23d1477e8ef82528ec71f543b15245858a480a389c7070e25475600680bb23aa1b1291ec2152479490e10a82a48eef1d9c3bb524186a627c28eed1dd017548fe0268295042a08e2379c6f30175484e0479212a47b023c148827ea47747dc0f15239864e0e8a91bc3531a1148d602c80d1012e01c4919c6df0dd548c607b812a84eb0d3413a522f97ea0d4c665522d810e09d2906d20d24570d641a88bc6a453483c13592278e621fda912cc4506a6345a906d20d1961488e16180cea4430d4c68d5219a4322f1a90fc355178d48761a98b46a4370b04140521986a22f7290bc35306b232c26b9c3511ae51d7e400875e8e7b1c1c38c46ef8e7a1e7c377521581c20a6417b49ff86a627fa909c21b05920a02908c2c304b51cc63f087308dab1b543c8520f8cf21a7a906c35317b9482e2d191710d411fce3fa87f28f1720043c5520995520d4c545520783f60e8a902c6830b0e1afa901c1cf0711200e402880323411bf637e87ff0db90e1606080e5070948061a989a6a3ff0d5c5a651fd968e0d4c58f47358ffa1cd28fdc353164947e610485ed04a91c9e3f68726a3ef1c6436fc7ed0dbd47ce02e826723e547d602d80bb23c204ca8f9c03100dd1ba63ff86e8a38719648e187aea3e31c9439bc7ff0e6d477e8ef8726a3df07ec1d251dd8de21ff4373477581aa0a3417247238c42294a367cb910c422e3a366c77701761b3c37c46c38e461cac36186cd0db61dd48ee51ed8dea02ea8eed1dd00e51dc63f68770a3d71cac3cf8774a3d301bc000812aa3cf03b406751e5812e0b8c3a2c6e90ffe1d128f1d1e101751b2e36580ba8e0f1fb438351e18e0e477e3f686f48d971b2c37b47498d9a1d228eec00508291c0e3fe8702a37b016c01980d70e1301bc05d91bd0db51b2e3658709025547268e48722a3b706e409551d9859e0cda8ebc7fd0e451c463ff87108edb1ff43b651d58ffe1bca8e9c71503c9474606d81e3017646f438a51cf81820bda394c7090faa1ca28e6c12b00de472e38191c98ffa1b6a8e3c717238b1ffc37e51c3900a1f92120c08f04814706366872a8f8f20043e34241859609f211dc23b002a09028dfc209049d1d0e17180bb0e8646f63fe86f0a37703040618388a3730194167821304b546de03282cf042609723efc80b0c861b4e36987de870b030c07383a5070946d633c86d90d7945460339150a29f005c0148238a27701248a743838cf244ea1c0c383019a0e028d9c2d30c7946c634b833d027e0c3419a475d8a6245d21f4c67507d215fc27046d78dae1d728d7c21d043e19ba8d6c6710aa21a9a8d5c4d123531e4435086d58daa1fe28d3d1930db31b6440151a5827e0cda8d1c67b0d39468633c86bea33f1fc43a6c8010e991b6636c87ef0d414676343841109f9466e0eb859aa3332d0c1a98b1aa32f19e43505195843200aa8c9c6850d7d1d564028754a32316843c588010f49463e33a84b30a7e160409084e2a31b0d6458d518b8aea1ada8c4c9b306c22c6a8c3c68f0a9646028c2c30504960c7a3f4c7e90cb11e363fa878ca30703b41d251818ce21a9a368c6d10eb20c828bfc4fd0f121e564028794a2fb0e8c8bdc2f505da033a13cc2cb04f145e6164827aa2ef1aec3208803100a1f628bac69d22e716848b8c7f30fea1e9a8b7c6730bc21ad4270516d8a4245ae25684ce8ec3004c01383fc884b1ff43b0442380ce10943498422a2d31dcc8b3c7d50e11086610b82190cdd144e349851322cb019c212516380ce108a7fcc0670d4e1a34347842a9fe3198c33485149f9f3fe47e784f51fe11ab634686aca2c302fc06482008d5f19c4357515f8b5612a28aec0cd0401456e03080e700fd4566163863a8a3314643328512a2af16bc35b51558b4e1ada8a9c067087a45461d88424a29f0184074844900fd453603084450849452e2228422a293111425451478cbe45162c186b6a2871a7c2ea91418fe21ec640087b0a27f15ec35b513d8936033a89dc69f0d7a1fbc89cc805100544de29886a2a26b19fc3505133a2660d441ae8a00a267285c1ab8cb2897312dc25c802aa26344c429385291a5144c669385311a9d) (ReplayFast.packedGroup 6 0xd841af835913fa2d146578cc383ea0d0c1d083a5058a0bbc1c481cf03a606940b9816f0146157403f446d8d1e33c468a865b0cca16142c38cfd0ae215a42b386b7033211442d9855708da330c66983cb08c14d6e9ae8d130a5a149c6718cf1231e4d6a9aec51d0d1e33c428f8ce326ba04849ad535d8cca138c2c0935b978a0d844fe53598af213829abc6910d514d5625d8568a6a703ec0c353518c421af29a7c6690bc14d3625a83e8a69712d4270534981c6129a9a3c3430d554d161dc9164a68719948c053418b6610161d292ad07410fee1fd801708094cfe3698644a67b038c056533b8ae612d427153398f161ec42e98653099d4cde256878b099d4cd633986b6a66712d427353318f061e92997c13f0d2e146a996c69706694cae1f6932989661392993c3ed09d14c9625984e2a6470fcc2f353218d2e04fc19a460d8c42183298fc1fb07414c763d08780a6371e2c98cc587262f1e942d053158b8e00aa989c7f10d414c46339927ea61f1e943d3878b0fe6134432786a0a61b171c2e2802aa61714b42688109035a4c260ec85a4a60f12d42b3525585d64952982c12109c54c0e17883a2920305940d348a991520d4c48053018112020c23152ff8112021c97c52fd8fe61f2297dc7f30d414be62dc860ea4070b2c9014007a3da001c12852f78112121c37852f5802608e2979c5750ad94bc60f192a3012d4bbe02780aaa5db014411e52af81da4aba975c41525d3496c03952e78396479a972c03700b6034c97087d725c71c0c37352e18322025a96fc673047943062be81aca17b4304863843521794306218843321814b7602180aaa5b70b1c3238636a5b307340808186a5af186c24052d5812e4a8c0f252d3872206d491d52d1837e0c7409552cf897615c42c98566833303ec0e28199030d1bbe15a82090ddd14d60d980f309ea04b429a879d0e194b362d686b68b9b173433752cb8cea1ada964c08b03554b1e13291bea463160435b43bb877a0eec3374729863a48c4394824ea58b110c21452c3858a03ac1cc82f6a5830a0c11d52bf840a47348e4824ea57b018c0e980cea57701c49198098a3a71c0c8e952b98e36078a935c06324d54ade22e80988c93192435b52b5857247b2959c0eb094612943249156a563455c25152af8b560802956c2c503ae4942941c1d725054aae29d84b307d14aa61d48412a54f074c0319282a54b079404c92a38dd21c5a950c02f031a48ea94fc097253b044c37fc6ff0dd53fe636f86ff0e0e3fe4038529b8afe138a94cc02f00dd4a5e014823ca52b086411e42558e520952949c12d2523459c006527387620ff2927c02907fd493633886b6a4970b4c31d5249899a0452380c701001948d61d8842aa3f30a7c35b51eb8afe1ada8f2d1c9237d477e16983868fff025c3ff86eaa3bb038c23d80aca37b0ec420046ef812e1bbc13b4ff9822a14840964805a49a01ca0d0c1a10d6d0ede2bd8200876b0edc1da866e9003472c94647ff8dbe01ba3b1c7ab0b410ce606a8039051a1ffa198c3310cce0ce239dd1eb08290dd639d876306e90de624683788fff020c8f247fd810647723fac05d23bd1b0e02f86c28fdb06cc8de45138a26145213ac08704e91fae04492488fd3017c8fc47e5810648d23f0c6711ff11f5e0d992728fab019c92847d18366492a318c1b30c611f2e041924e8f8b014411c407380b201ca037c05900dd01d602c807480e30164038407780b201da0bec08502f9093e02e824e8137020c04d409f8106027a13bc08704ed05fe042817e882f017c20b441580be105204bc083012d115604484548827017c209441b80be106a20cc05f08310606042818084ab017412a425180ba0942129c05d04a504ce02d8132825b016c096412f80b604ba098c05b026104ae02d812a88a7022422940998106026204ec0830139115e04484568d4f19c435347bf8fea1fa23d9c7f50f7d1e5e3fa87968eb31fd43ac47ad8fea1eca3c1c8010f051cfe400873e8d8f1fb436346ff8fda1bfa378c7fd0de11b063fe86c08ef71ff43e847698ffa1dea3a9c7690ea51d063b487408e671da439947ab8f5a1eaa3c8c7ad0f211e1e3d687868f831f843e547bb8fc21f023c2c7e10f091de63f087788f6b1f843da46c9900a1b22108c80504211e8640287c48f3f20143dd47678ece1e823cec7670f391e6e3cf87d68ed71f543cd471b8faa1c6a362c7ff0d891c863ff876a8e3f1ffc39046598fd61962364c7e50cb1084638f8210801b1b2400646c78d8e0032362c6c500191b06360800ca477035c02c923aa51f0b2c14051bf80ba46fa946c0f723b7016c8ed521180ca4842945c68d235945e6047917884f3023c13c46ad8ce21ab28a5c067229545260749148a2bf03b48af40b1811602c2056c08b0159178e33985e284b7019412d445b8122116a12fc06504bd0976032825c84c301941304281811e0a0213dc08f04f509f6047827c84ff023c13f44e38cea138a0a2c063028902ae04580aa8153022c05440af811602ba2f0c6730bc117a633985e88bcb19cc2f245e78ce6179a274c67509d1139633a84e489c319d427044e78cea139a03fc06100fd1aa633886a88d5719c43554187811a061a213c067084d10a60338428a437023c90d52898d1a4602943c3b922c54a16023915aa5070b4c067523ba476)) (q (ReplayFast.packedGroup 6 0x1fba9c3c5b922854e0e2ed9377a2821a7a4a3c06326ed24d69c1893507a2251a9c1c3d3079624f29c0d2fd0c154df6321937b8da61fda3cec79d0dc94dde0338518a6df0b1417b52b781a200bc95785ab0946062495b5249807e49229b6c08f0596033a9b5c2cf04b51bf621a84cd00e21bf408a53678d8a1b728f0c05b23c11c4e0dc817d0e2604b29b2c05500554d6e2e4930f8d2a19ba922c2ad040e0a1413b51e3839a04040a251a78a0a10a2845c1b323c604c2669c1cf05960dfa180d30f0b410be618080c305f1330e1b791a6974f160c05381ac88db16cc2ac84a4880b1a44236840506a20d5c1a98355174e334c8459245139a330c58c508b86a60d5c1a886910d1e1a3433b866517b62f544e18b9f17ae15f41b783070ab607dc2d984e30b0a2f4c8c984ad17ba201c2de87e699a71a44236840506a20d5c1a98355174e1a3c34686770cb619946698bdb17aa270c5cf8b0f0b0e0dbc902880d0f56422c35b861526cd422e2c0936117a5334e1aa835306ae0d0c669908b1345334e1a1835106ae0d4c1aa8ba7198627444e589bf0b0e0dbc902880b101a1b4c3d58cd3074a0e7c0ec81ef03fa4d6c2d183891392147429282cb09ca138c4e286b50afe4df2669c2d505e24db44ea4ba797c62c9466189d8880b11b43488ba726ca0d841af840519a628146618b4ca6cb1a442368ba7248a2f346698bc0a48b0d0c2ad81ff02e60e841d281d310db0b141c44405974e11b43488361080a330c9b789f8880b0d7c1b0834310da21c49bb89a703fe10144815159a55a0e92669cba7068611b4348924506c20d7c66989a7211707d41d083a5058a0e2406081cf03a6069c0d2816f0b06010c0564cd3a48a0d845d383430d1a11b466986910d1e330c4fb908b074a0e7c0ec836526b64daa845c9db05e20ba4500898b04c2189c1259159211549165d383430d1a11b466986910d1e19dc3328bbf0b0e491435a936513820d8c5869381073e0bc49bd8bc90fb2189c9c2538193820d8c586858706ca4814405880d0da61eac9bd83a503b207bc0fe85a326b60e2428e8525177a0b2c5dc84e507d24df615283ef01554dee16a82f117924db63138642a6cb161c0fa83a106ca481440687ab26f94916236868f177e161c5d383430d1a334c34886770cb61adc9b28b0d06c627040fa83a1074a49140d34ba78d1a11b466986910d1e19dc32d936d174e0d6c1ae8359161a27045df8b9d06da4dec5e08587240a20343d593650d6e4df62c0936117794dee2368ba706b20d744e0835b161a4db43468cd30cee196c2be81f712061adc2c293658c2a4d945e44ba788da4db45db937b174e32aa9bdc35f166e0d844f7868f19521a3466986770cb6161c9be86bb101a1eac9bd86b70c2a4d94659537d8c5a32c29bdc581194e4d8628f85a0974f11b45db835f166e0d844f7936d0d1a334c32d857d0d6e18549c0446d8d1e19dc084846d174e4d849b6937b26fa0d841ac89ef195232cc0908627194e4e1c9c18caaa70f4d742c38789270b44e435d538388da2e9c9b0936d26f64df41ac93819966189c1b089ef0cee07dc481937f8b0a45da9bed37b174e4d849b6846d02121a4434786770cb62efc5ce8bc9176e0db4313835b06ba1af458689c1100e04843c58bbd26ba12b45e084d50afa1adc30d861917760f4c5e1537b974e4d849b681090d221a3c32d937b177e2e745db836d06b60d7458689c10c2a048435b8bbd0afa1e345e0537b974e4d8432d836106be0d644f78b3726e718549b8c5770d6d4db665b835917994d865d381090d221a3c1a1936d03ea04841d083a5058a0e2406081d712061abc2ae84a905e24dc49b9937726c24de65e6835f16994dde5e0937586be2d029b9cb3f06be2efa9b8cbbd06be2cf29b6c343174e0424347936d06c227dc502936f13f24d849b5d36b13e94dbe1a190a0a6db0d0c5d381090d1e2f345df9369177a4d848508bc0a6d30d0c9b54ba788da4da41a18ba726d715543574ba788da4da41a1835306ae0424348868f174e27644e589bf13920dbc3c689cd2143156c3574ba788da4da41a1835506a60424348868f0cee07d41d083a506ca0b1416a838903ae240c9b582f126de42845d28bb50f1a2e9a850c68f06a60d541b290a126d72c6458b8b150f1a2c92850c2d5058a0d94348868f0d1a19dc178924b04c24284612936d1841428633b936f26d642829b7cc31185a4db631387df0d794dae3c6935d189a4cfc3c750a1982e302c6098a810b0e42829b4c35506a60d5c1a881090d221a3c33b865b161e2e7c4e18be317aa0dbc0908bd30f1a2f5c2ad857d03ee1adc2d986150b0a4d9e5ef93658c4e45da9b1c9f506ba329a9b0c78d0a3e161c9ae83650f160e843d281d90b454d7e2db85d4a6bb12b428f84d0a143092c31390a099c717c43cf87ae8f1b12b43c6446d8d221a3c3468ce308d94d6e28f8587240a168c9a0c7ab1019338e1a9835706a204245ed8c43183a27445d6834303ea04841b783a1074a303c16284ad0712075c4818c290f1b147c90284d10f1a2022481c55b0afa16ca236c68d178a0d841ac89fd195e0d0c481868d0d1e33c468a81090cee07d409083a119c60d9425684d10f1e1e243c2913908da1afa481c68d11fe240c28e935b178a33f41b0835913fa32bc0fa857d06864d02669c691178a) (ReplayFast.packedGroup 6 0x19c03180611f2a3cec27a8f8e909f213c1a1806303b6019c28c88d192520d6444d484f83b6213c03180670a32019487790e92022421c27a86ab0d1a1a44467c961119e092c42a485b8976145a427c0c9275e166a41cc0bf0946462c352c0bf0952184c25141db8a3a019c032855d0aaa152c41c83430d4a0d040b2816b109e076c468885b0c06235c30e896712ba1a147bb48d78d16019c03286030c3a235c49983591185235e7bb892b06b2227a468c06700ca234446788e111ae1a0c30188c98b4218749c287a283b717ac0ed824b11a2232c8ce88ce9073152c2aa855d0a3a4d5c9ea88391192235a41cd3d526ae03242a5859b0aba1474065906110720e1c86c892f123e1a242089416923f250c1b6891e925f24bc1b68978907303242a5859b20c215542ae851d0d5219dc3469007282e24dc208896912aa16843d283a10f1607d49ae8839021e229a49bc5550aba147449b893b0b421e941d0878b03ea4d74417810f1121505e064859b00ca259c4ae89610b421e8c89c86bb0bda427a803c365282e50642088967200e2572a0cc979200e25a2a0bc943200e24ea830c06721d1401e33b8fdf927e1afa7bbc6bb127f1d8c40648ed84c63dda471c00f0036185c30d823e902f11dc35b47a786a623b23cbc8f706a6227a207c35311c50dae133826520c1076e032806103b624fc4b4895512c2235c256868b0b421e943d3878b0f2e133c27e84311ec9076e033806500c6505c49c895d102e233c494889b0d120c1481e9007212e3f7c2d081e103b603cc20787a723c21d641b5831ea82f505c49d8937233b46742d0541780ce01942089096a33b12b43d38797233a247c1ac8890a82b18642f448c99192234446794151195216e4978359114d2166033806527cd213e033806510ae21544278853095a16843d287a70f161e5c8b6919d07a2216c42c93e78b86180285ac06700c23df413390b4a62f4f9c98b5415895a46742d087950f4547ae30991eaa8271a5c1dd46c38d860942a08c5770359503e1d4842f0825503615e825096134114133903c8f370b3c584477fa35e096a22ac4550c5e1e6c3bf4133837203dc099540b833a4d4aa04c0dd00fd501e1ac8bc8a80b0d645d85403892a033aa00cd5506a233d29ffc06300c207fc0b853fd8fe21ec42e953fb89664fe634b866ea7ef10ac22753f5896e0ffa9f9c55107d14fc632a8316a7df0f449f6c5b90ba54fae1e685d2a33f4fac3da85d50c9a195434f919f062d4fae3a787f7062e194434f53e983924db29f3c52b27cb0f4499c53e38d6a06a40d3804b01594f862e185e0a4e31e1c3db49758d2e14424b9c61f0b7a182246dc61b014e0a9246cc3e107e200aa430c01324e1217e16a864290bb031c010825b10d220b43fd885d11b621849e5897490bb21a441687fb11b22174063885f0c6e187c87a48d990d220b43fd80c70122023c46c90ab21da18dc4b9860721e923660638869105a1fec31b80c70042096c9e588d921e94f7e3d687dc91b3187c46c53cb84964222438c109062d21a643493cb10e14f768558fc1051242e29edc1ff07414f6611685daa7af024404685770ad54a860d892a0a7ab1a34354486986aa21a29e9c1ff07494f4689c86bca79f19649e6c791099d4ece30886b6a4f307d40d448878a9214523fdc34327664f343fd888710d30d4c4344887910e231c93c82d50cfe4ee634f933f0fed4e9e0458011011e008411e82a6a4f320b41a988b6918f022c04782a505421864853488d8a9a1382416c08b011e0bc493c47fb86864ecc46393cd10e21fec9d3882c8ff74ee411393cf0212223418283170ea61fec9e453cf8116023c04681a503560e6c35a82a4a79b0d549e553bf811602349df53cb86be22329e4c67f0d3d4f1e2bc853926494f161b78382a78708b49e0c5b90ba94efe2be81fb035114f629e93bd8d1e46029ddc091011a15cc9dd53b3a766245a9ddc4b50ad94ee6045808f011a0a84153839b276f1ad40d453b5804208e29d8d2df054d49e630a82a4a1af0a9406380bd05fd42a615390a78022008411e503392621a7a818c67f20611b463688808a0630c8435089318dae1fea472d28507490d261a488e506ae0d4c411492d8122023493c4927805e0dfe03892330f950d26472801f018a05149d693b512620d2406280c7011602341bf81f52761221e1a9888686930d24466c1f507410d26819918f011e023446988cd214e0d2481848d3811602342be81f703512336469852d124e0d9c46648d3925a0d9c4695033811e023481990a9069a435a9dac08b011a05440a581a49263007c06293ad028a23949da81f502a24ebc1a88930a76b007c06293ad028a022c04681a502964ebc9d9c353117d23969d3882d11ca051c045808d276315dc0d448e5a74e20b4045808d034a07d4472835911194ebe34786aaa75b022c046814d02a606929d5c0c7017a0bea9d4c68f0a961aaa9d3c36111193eb60c78faca74b0b2410d825ca7470b0c9d04acd809e02b2563cadb159a0f3456342218442088c33753a18426097222bc483075a106c3b78456a73f03bc253539d80ba0814360539b81d60e6c17b44198bda10629ccc45b0aea4d529cbc089090a1bc29cac0d501b63c829c9c1cf030d4e4634086bca71f03ac9c6c1c9019d4e2e0e580cea7130b0413d48039006))) (q (q (ReplayFast.packedGroup 6 0x18440b8f33086a3fa240bc433085e3cc226fc54309be16144a3842d017e018c03084a308ee15fc2c1885511c6205c0b8834322c1238e03380611e6a3fbc2188fea90ab150c21680bf2846128a40bc42d126e3d7c4a7454380c6238c2a18433204a137c40b88e30a8610cc7a18585128e21548674f4380ca42722a1c06700ca425c03380632042205c471842d00ce150c85e8eeb1f01150e471826709be205c7cc85430b0a251c7a18067200e3fba2a1c585128e150c03280631f8a433c84e885520493f162c289470a8610b405f84a300ce01940318057218e407c84a885701b2070413382af08d211ec88e8fc5272e00bc36d806e8a87019c219854312ba167c7f9815d209d150e219806700ca018c27985252012150c8024f9991c6019c40b84df0b0a251c03280631f32439c8079085216e215627d826710a93e6603384df0b0a251c03280630866403484190b51e8713cc42a48e380c23e0c7cc84df0b0a251c813942702ba238c033806300c23d0a816ce470d6d409e26f8f990b0a401e0ae85b29ffb4dec9074f99885a019c0308ffc902f10b40338061102e3e647fecf331c5a3cd42178f811e613e6640b842d0c0610c421992eb1f023faa7a1cf391e8613cc2cf895c91c70184278895d0b3e3d2240bc42d017e019c0318061102e3e647be8f7f1c7a10bc3248f7b11c612a27ccc0672339238e23c915702ed205e40b84de91c30d844194857a22210d48914817885a019c40b895311c6210641a8f0f086a3c1241ac4310866445a40bc585085a1adc0ae85b30d49137e2168857102e20d442088e1086210cc7cc84df0b4e44527ccc84111c220d4216843108663e647fdc9531e0d3e662198431085a1adc23c911691c320d40339123108210d440b88e10b4e10b403391111e263e0635b8479817e11e480384a49ee3099495f4f5f8a5214844ad4f519006483a26fc01d001e137c49ac57b07f9210640b8835126a2104a138f51085a254c05f84a5200e45527a8c06700c23d367c08f909e53003c99e896d8c2a1ada420c817106a24d47a6884111c7019c0308e471c8610bc720484180c23e5c47184931f32455403080671ea201947af80cb017e006c30d847f05f609ec7948f7112da098c4204f9980c23e062178f8c91c7003c00d88e325be45527a6c817126a10b423c895322a925b6144828d1e99254e00e800f0cea19cc2004945803a003c23b84df07f924d60308f98906b205c42b8061106a16a40b28f80913f24d44a283cd12a521661a98912906b205c42b88350862019c2d48858906b205c42b85a9106921660b290e8906b10b42d6854f106a05948714835803a003c200931107f9205e81381db12d6227c40b851d106a25a4208867b12ba1a743f8878b10b210c428e853f12d9216640b885910ad25b626b8950906b205c42b883510b301840b28f82906b076c2168067003a003c0b290d909ba157c42c8400902f20d440b45ef83b625ac2f785ed0d3a1fbc9c2896c902f409c0ed896b12a214bca13902703b625ac4a8852f113e10b400e800f1ff610041fe86730c2e205a7fdc431222d227e81381db12d6215c41a89510a5e227c0b2902c913f019c8914835a04e215c090883506c2227a42bc603085a02fca14843108664bac7fd8fed1ffa16a4a0b454384ce215a106c68f0a864602105c20d04161b22a15c69d283b1b243f750278b3a409ca0e942980c23cdaa0ec59d03b65074a1447318e9e1cc41365429a04e01847c18165204e509e0308f96a84b170c2f154238032003c2bf8583024d508633486630a2d23b64768f6480130aec004541fa3ae0942a0ec5310a56256c090941b917650661b0883c8edf10b405f84310866445c89584a308ba11a43b79128a10f1a9435b5027a832421ca0d842d03b6032405f80670032128c81385310a5610d44ad911109b20484234818725e5506ea0c9087086210cca0d8165222d506e219842d210e50640b280bf094611dc3528f190d6d506621680bf0c0610c49758fed282f128c35288168edf0eb424180c90bd6166c275876f0835180e0338ff28bff180c33185fea75f15fc99252eb803a003c33a8673080239d2843cfe5210e057c21680bf00ce4bac77b90e70862128c352881721c14bae033842d019202fc219843521d2437c251846908ee066493d519da1e210cc875508780c601840bb9087085a076c033855f09ba4366872843121d5421e28e853f205a10c421680bf0952128c84380652112439477d826708ee192485c508783b6218c1808852a05b019c8754fab810600bc04c86eb0dce1b7c38386f100de092409546ff83221bfa7d2cfa5205a063c7d54fa58322062c7d248598d262162830c6790d75409e033816522454046366841aa00f007400786130c220ffa3b7c76f08a53e3e1d684529eef15cc35b46ff81321bfc08a4f758016000c9754f4b8c22178279dc3d90e421b724bcc5b70ba5258617883a492ab22441a988e8867f1a4419f86a89277186435b492f860a24ba427c22f1e95076e0ed884f123e460249bc9370a3e14ac49c4937927614844ae492b8a4a14ac42a892b10a524ce13182651ee90b9639582e490b70324033806310b6166a497c5b726be1a248e1492b80ce018c2598516923f0324347859a909f076c895884f00c6409a427c84f09ea2386033912691af) (ReplayFast.packedGroup 6 0x136c0ba842d00ca007400783fd08ba03cc7db909f20124b8c1e14811806202fc03284a308ba204440d84691f6e426441bd00909060eb4373876908a5206e0329092902302fc25180650fa311ec84940078366035c07991f304ce0abc36d86df0e06475c3e88411081a001a3b7c1910106035c0188057001e006c3b7806f10221c143749281012d20460d980d7006203cc3eb87d10492091c204840d23a91dbe0c881b301ae00c436e86e10dd21c6c2f7c09706b6078a205c083040a102c8e6840926cd102e1028265010603448e686db0e06475c9ce812d081602dc12845af90a6206c0878844876f136c084806300c20edc0b8458f8322062c7d343b7876e163c41a8174876f0edc2d7842d02ea163c21984311ff63e021dbc175048a17bc1db858509f6251c4b2834311a10ede0ba85ef0b1e136c122810900c601840b881db085a10cc2188ffb017e128c35286b700ca0edc23b8397067a423c87b831d11b917be0ba8811106e163c2198065213a1dbc2f78968906f161427d894712b920460ba858f08661a8c3fc87ab09b604240318061261205c22c7c4db0b1e05d427a82450212204441b85ab27fe07dc4a3892906ba20ca41bc42d017e0194030800f0036128c41b893712ba253c298857f09c62594274866506824a241f9889b047a24ac467884f12bd20de03380630a324ebc2c281db1fe614ac297896a902304247f1458f89b60424031806102e2018472380651ec609140ba84db085a02fc2c784a30d4a20441cb8f850d6e0c7419e81f50afe232c412810f110920460308175017e136c2c7842d09460edc352902c8b1f03cc030859d0b563e540e0848909f60f0c38687670b1d091603082451f05093601b808301e606cc80480d30dd61b9c38386c70de20934095457b88f202fc23d84a3126a1ada122c42d017e019c12280d101ae43648ce8fc1208e11ec2d884a2848b019c86c842d12a602fc033801d001e467412290ed08d23cca122c1750af6136c032908923e642e48e6906b00c6404c0798067233a00c4037842d00ae022424183ad048a1c1496890db1022411c3eb81b3106e09248f64811817e16c41cc84a309520edc324424580c6404c0329089019602fc02b86c5201e091c12290ab0d960a440d981bf05ee411c1cc90da8af705d426d8031085a032c05f806700ca018c02b801b0dba1ba486c919d2112404c40885b101e6128c22e846908f643b47e083ad0136403c141827b21550f0e0e084fb025905d60338f370786436440b84db00c60f0c030810902e90f0e1e18f3700ce3ca48649027085a3fe44a983c309b63cdc2bd8067085a02fc7da9005256115ee2bd80f301b2042421680c9017e019c03280571f8e425484b911f055e47cc36d86dd0e061ba49689101072e4adc8419126a12b0074007846926760ff2841c1c1272d409e0b583c2a03f0a3404b4ff987863cdc033816b10ad3d7e1e88521221d3ca67af8f291ff13d7e2168f5f200b10b4033847910ad3fe621692b307360edc35b4009837e00221dbc0c9017e160c1db4fb588f6215a794c0671e250f0e1e18067209d204626d810900c601840b743c3878606cc2bdc06300ce40821e1cf3709b6035c018842d017e0f0c25186a508ba15ec408918a906f1c1c07987d7048e1b1a408c109085a019c03186730d66254c7478f051cbe06b407981910dfe0f4441b457b817e10b435284a300ce11f478986b687873cdc26d90270e320f0c2bd86df01ae00c4033842d00ca018c40890051dae03cc7fc883d2129204606b8061021210b403191cd102205c441ec5ad1e512046033800f00364b7c76343c39e6e136c01887170dd20424033806500c6018402b90c1203e20440b8851d0a9e15142ad8831106620f4256867d0d3a1fdc3f787790f2a10dc28083cb078603cc80486c504163ed2813c59d1e6e035c0f2901f80ce136c79b857b03223f1a2bdc18900ce10b405f800f015615ec23d901f1e0a3ca280fc0bf001e02ac237857b00ce10d480f865f1e1e16a42b3501f817e003c055857b085a3ca2804c1912011403e04382090d89403601b900981a60262803c69706753fce4a8853112b53fbe01b818f022924d600e800f0af224d27f5c19125493fa601b80d30dfd3f8e030806302e13f1633484e69f33191c2ff4f3780c2019c7c844df8afe0fcc9a784e689b7137c26d8f9900c23cda7ccc4db00c23e0a794c6b7017e11fc79484a49e6b076403080571e6a1be49ca80d31e493cd61578f348837122406580610eee106c2f585ed0c763e6a7b4c42d017e1294308889f885a227a79bc1651e6d3cf69bd86409e6b0ad47b448e380c6018479e4603863a18c226dcf3509b6238c30144db89b6019c86c4f7f851a026a7afc5b10d493d0e3fb86a29e6b10c426d84df00ce43640b28fec9e670ff42a784a29e630af43fe4945840a093a471c16509bd1b5636a86a2902f10b447185ad102d238e21680bf094611dc40b44db885a136c40bc4790a87254c35b44db885a137c00e800f09b611dc1fe44df885a02fc00e800f0a86137c40b88e308ee0ff42bc84a291c7019c03088e31efa10d486f48e3886610bc7bd481789be150c216806700c23f8c7bf90e7128a10c487044df8a8610b400e8019001e137c2bd857d0af20ff440b812711c5215633e86a0902f0064007812700ce)) (q (ReplayFast.packedGroup 6 0x96a3c0c7810c32185c3d047818f02252430d835f10e91e861af88728f030d7c3c0861b12964bfc2dc87c90f5a1d04428478190f24bfc2dc87c90f5a210c3a0c22f0ba9119623288b50e821e0444a861b108d1e064af88a50112020c23187810f424bfc457484790ce0b6c42347cf8a761382232c6b5115e184445292ff0f9a1e1c04480830c26225423283cd11260f4c44c83c10f921fcc25a84e10a3a154429d88bd10aa22723a0c083010e254445a86150c22219c45788a525fe1f3c3a0828f045a211a4aec7870fc52546457895d12a222a24aec9690f8e1f6c30f864292a325a43e487ad12a222f44ae88670c32186c45288950b72174c1e683d311264a2c44c4969a5fe22944afc61912ba219a4a8c9510112021c462860d115d25761aa888a92a31f243f9920f118914662a48518926f0b0c13049358f621cba08bc4cd022d24ae01280130479238e192825e91a30e6c10048cf8426097a465c64526f61a8a44fd1cb00e1214e1d48416815f038c057484f850a49f241ec2cd0c6d1b0e7ba86c2907301440934837a6c60d441ab8a0a903743b487a86072155140629184ad0a01205e1b083631645163e2c78fad205d20562bc84e290271a1c33e86831c451ffe34b8695084d1b6634a85c30bf51b361e983d1158911e601784788d4b037496e4649935a26cc1e989ae8b5b07449a9457b8b9600aa2a1cc3906a6342a05ac6790169146e1d8916289b7086c8bc447981a21ffa23bc329240511ce2398477134608bc4d94477845608b44e74473930a2664118898688e30bdc30a82fe883715f44b6440d8c4e1af440487590f660c7c32a85f0881716dc9af862719c506f6161825c810b021402f84f1037a1b34a0742958cf616dc9fe869e849b09344a88527129d0936296852312b90916a0e869e82eb17b4a06400780c605d4003824511c610cc8124245852a001c0ba842d048a10c4126840b210e018c23b901c881710b405f84a28813160c0d643b78322407a14ac00702ea10b41228431049a16b403186b708f24072126c06312a63a32122c00711c502e632f865b0a3502d636c86ba815300dc7f54007876e136c1228175000e02d41268295085a05ac054845d006e019403080b91e7e20dc7b040b980c2015c7a48037010603cc0d980d30172402214ac16b01e610b4032806100ae15ec0548f2b1e423c8c22e808909060eb40d982951e4a036c157840d0efa114a14ac42d015211dc4a9840a849b007422d80b508e211cc14a40b98dd61ba4383840d025a02e4204824c852b10b42a180b5800e0edc122816b09b603cc0ba842d017e019403080570c92204c14a88170366106c251845d08de02d47ae8f6f1e4e0abc06d8191201a1ba420640b5885a02fc251846f08ba06cc079806100ae0ea401f86a5017202d420686e920123cba352c0bf094611bc0308f2f017e128c22e806500c2015c1268f64883705ac409881701e616742d4854f08360ea401f86a5113e19cc7b492cc8d4b06cc030845d08de1a9405a84891fd63cb2352c06500c2015c3528f59049a3c92352c1b301e6019403080db1fd63c8c40a8f2c883706cc03280611eba3dbc7c582af01b613ec24491e0852b05d41db800710261924122816b09b603cc065806500c2015c00d841b1e8a3d847c48f7303660ea401f80db055e103437486c5201e08147b58f5304f60a0c14a92e11e5511f60d980db23c1106e0ba8245076e001c409864902d6136c21680bf08fa106c25186a50aea120220dc81302d601842d685a90a9e106c0d981c11e8d106e40d86b70196018400d883908ba4b5c249827b1e9201940308f65075a120c0308057049a3cd479684fb083520e60308f691f19206e03086b10ce63904240889e88fb120c079842d00ca018423e85a9107a39247198e371c7620560e084fb01b60abc8f0447d885a02fc25186a508fa205240bc0611e9120560308e4b0d6d204e40b808900c2204c23e846f08fe391435b4813885a02fc03084a31026153c41e88150796390240bc08300c23cba206c7050de610340964649800e19241db4811806e1f460c8876f81a64bc2324c42d00c2392c32485ad107119260308e4b0817192421680bf094a12a420585ad0c361ada205c0cb017e0bea003c00702ea10c41db824502d6205c82540a9817e00740078f32800f05d421884db076e03cc21680bf00ae035c0d980a90b5a128c254845d08ee11f4235881b000e213c7dd90bf0322120c7d540a982ea10c426d83b7085a015c3e8800701521a94205857b1e161ada205c42d017e128c22e84a900ae001c06b8431006203cc408884f1f761dbc2059062909f06cc06b80f30c8e3f0c88d819109163eaa408c42d12a6421a054c1b301ae00c4079801d001e16742d4854f015220441fe845d09263fac42783c31f99213e06b80cb017e1c1c38c81e907160bfc7de4811836603cc40887070e3207940c88fc2815316740d980d7019602fc007857b10221c1c8b387190dc207940f491cd03120e2c05580a909260bfc77491f920c520461e191188af7254c2bd47d18366035c0ba843109b600c41db80f3085a019440885a90a9e213c3e883c31dba15ec84847d18b3a035c05f8065001e1c1c38c81e503121f44055484f876e16a42ce81b309b603cc0ba8065109e3ecc848819123a60f0a427c3b70b52) (q (ReplayFast.packedGroup 6 0x182aa46cb1706b62f52a45ca7b06b62962a44cb2106b62f7aa43c1c9034d0b0616080e105f54b2604692c8a90b07cc0d680dd02e1471e15d8f7083cb04548e381e4a76719cc9d954838c2e1782a40c3b308b551fe3109060a8fb0d0c357547b9e7a465aa3cc5870a4e24fc83054778b0204842a984e8a8970484a255475a6fa483aa39c6270c8151c68b18600a1ef185c87b546f8c2e0fcc2f0546d843208e25aac35f06b22d52a35c55d0d59327e33c867f193d513e084919ea69f513c9a789d2a8d30db49025467846208bc53454658586192aa31c231045e29caa30c36313b11f362c087cca8bf0d7c5ac4817902e275a4ddc361137551761168a90a8b7450434e54598c224f82a2bc6930cdd2bb61158aeca8ab154c27154538ae612d402a805109cd51468b99196a6ef4ddc9f653cda6164fb29cac3d127de4c2e9e687b6935326a49854a5f846208bc52f530ba6164e524d4c35906c226a24d9c3611365513e1af8361136d51365ed835b1639512e0fa81aca8930154200544786be26c2a1fd43f17ad511631686810d7550ae182942aa8870f4c99c5441845a450aa1fc35b163150f6a1e835906be2d72a1ecb2506b62f8aa1dc68f0cdd50e632d865d0bf550de1158adaa86b2c541b189c8a5e34bc43db5433845e29d2a18c015242150be1b189bea85b0d6c5e854298b0e1aeaa13c363139d508e3cf87eea83b16dc33d9142a82f0c1434486c8a62b17a42f183f7262950363d594098b0e16824bac4bb12e94ff61ac89cea7f70d7c5ab53b18d2e04fc28a53978d26107c28849a986be26a29cac9a306b6270a9c8c67b0d3d4e3e4d789c88163013405849bb86be26ea9c2c5230a5a37ba9b3c5bd0c5a18229b1c0ef05ed4c2e1ae930a935f0d7c4d7535f86b20d7c5a849b386be26ca9a7c363163d4c2e1b18b0ea613013405552fd86b2273297dc36117ad4bc63c884d69ed74ce47b552eb86b2284a970c9c706ba2f4296ec22f26bd4b5619e839ea59b187432552bf9c0a147c6fc52b787a645aa959c5490a214ac634985faa1cf439c62452af8772116a51dc52314754a96445928b86c20d4c415488b90420d5c44552818afe11a49a551df86a6280a4afc95f06c2490285fc3571389286650c90be92d3477c4b451f38cf24bea0ccc1990b65477e1ac83531945474e0038940a39b0d4c65951cb81d201fa88dc52d22361a8a8d4c351178946765e0835117ad45e61a98ce8a2c30d4c65a4cb786a632da8abc1f5074545561828316a24f0d646a3511f8d0a0db435e511d83da033a88dc5830fe21fe43c587ab261509162de867b0489446626a91158f221eda111c223042a178a887c9d106ba2f6a3f9c7f310113656296852f1b2943de1f593e0a1d30f042f050e786da2eba871c3c127c143863ae8beea1bf195c26850d98782179a863c0ed095128661b08359143142fe4eb835d17c142f61b08a34a16b1fc434f50878fe21a8a7c5d0871f15427e2e18f5294a70d8452950998f8e42563ed8640a1271a0431386baa1230d84527508f8b721d026eecddd1bc5151e34785470a21422e07782fe9ea71a342fd4a15942a3d4a6eec6271bb9421e1b083591435420e0f783a09bbf18843168dde94730d8451c50638c4218b461f4d818a4e14c46c0502f897e19ba816c3651ea1409e99c87f0a03f015411e500f86c22842806c55d230140262dc926ca00b0d140b74ffb802e08f27fcd1a909ad3fce29684d69fdf006c06582809fd70bbc1544fe39fc60d4c1ac8ca69fc72ef41a88bd29f9b16948b886a29f8f0d445e64fbb8c3e3782401c8030d413ed62c385a29f670f448b64f279e4e2b127d6c3eb0bcd3eae3c8867d0ff21a727d3c62123693e564ea835d17bd3e2e4ec835d17c53e261fb8f85846e179a3f9c7f3241d3e0631393909eff07140674f7586c227e27b9c05b21153dbe19e83309ed71fc48cb4891800e22427b4c36114653d86295852d1b353d7633c91429dbb27bc76e460da5fa18327accbd906ba273a7a9c9d31e8f0d745ee4f4580fe05ba79fcbc906ae27526c8c52b0a5a147c6c84f37838a0802418c36110613cce7998f3586c20d4c4fc4f3397820d5c4e64f2f9e563cb61a9836113e93cae4e4835717793ca661f862d18993c9e1b089fe93df0d641b0835313dd28561ac836114293c961668638905f0d844174f238cf219fc5da4f2197860d5c4e74edd9a162662746c52d0a3e308a685c35d06a22702671c3451ded330e295852d17e52b165e38a0b86ae274a4ccc9c306ae2eda4b4cbcf06a22ee24afc9c506ae2ee222ac48708a925463428cc29293034c96a4117807e045a042c48901090ede06d83b68153034c05449038d624ec2471c0d703c91ca615d872891a303ac46845018cfa140244ec0f51fdd215e01c8f7e906b20d442b48998cea4fea44ac1f712051066245841891270b149c7471381ee1c4a446c03725c109d615b82748fd7121c3f547e985721fa23f2c02f0fc921e62bc888c843b08744714875806e40223cdc1d30f3521ce1b6919290cf075c8ef485183964aba3ebc05b0fad1f2e06887ca908f010ca04484386864ea2361c5ed0d851f3609084e68f0311943c08353120d1f2616a83a28f5b07fc2d9478186a60d7c3c0861910dd1e061a987810112020c04387ad0c1e1f343c384628f5b16e447d47a18426) (ReplayFast.packedGroup 6 0x19126e7c55b0d55365602983fc902b153c40a47ad8a9e1eb26c3cd951b0e14c46e74feb81423faaabfc08b01221202abec08d012215b2abdc8351f2d142e0a1850aaaf3050c19b5521a3ba5482abbc13f276219b499640dd81ba02b2abac5c507ce1782ab9c66b0cc60cd2ab8c7110db955be0fd90c0aadb1a54300556b8b8e08d42f1422384460a026bcc633050132866508d78aad3171caa5556786a20db45ce55658186128aab0d561198552d634b94b4aa1f0bcc25148139026543a84ed0751f2e099484e5563854e0aa41758280aac30d4ca92555f86a22c32a7dd4fb0a4614bc693555d8b264d52aadd06b1f820a2c85555598a3a555e090933aaaab01fc0b8555386a6336a817c693205d55060489540aaa30db41b48b26aa9f0d4c6544455875a181c2f68454aa230d9c5da53f9830a544293dc4bb27f115ae93d856aaa9b0d941c151cf819a473aaa5c6110bc55526308952c84ff085413f54bb8cd6085ca5d55478182128a97ac02525e9551633c91970fde44e496686bcaa8701542f05541876600aaa92d525197e14bc66f55258a5a54925a0c35f168147ee1aa91faaa7f03cc096553d85e20aa2a9dc0d703c554e617882a3251e0e8aa9bc04d267932de65b83591f8d54d61e58466aa6704fc8b0932d2a630b3c12e552f86760d12a96c67326e154ae1ac8bc0994334841b38ca0aa5315dc26181852a33116c2b65059830615a27adc69523ba19ba63cd51918f13d3e3fc87ab0b492b0e1b48c529533340c2c38cf6952b00c40384a9395322abc1b38ac2911f3d6c5498a9486d7223c7a7836b20b1549e5e98353194d54962988cbaaa47302c1a98cdeaa431a5c817551d96c614b45b051dd861a54725c2c04f23b92d9e5b38b850a562dda285d1650a2d140e28585030cdd547e59e835316292d061a98b409edb12eca8a488f911e3db2a8ec30f00553d6e1b6836f153532d6168825c98f332d41b78c7898eb31d43168c72911f09a41318f5a83db060c0f681a6881f223c1ac840eaa370d14878550b9f0642e413390889b3f1a5c25f830f0cdd3326664835106b229e26ccc353155d3326a858a7a97e733241a98bf29b17367c6cc8d8a9a5334a41ac8cc2a65f04ec0b851a5a2f230528b0c697234938366908353189d360e09f83309ac34cbc2af4d2f86d20db462c4d299a5234bc6a5852b1ac134a66c1852f0a5a34a26cfcd9f1bda14ac7064d998a5e14b46cc507d8a5e32f27b6d07d06d63db25f0cbe106b20d445e54be1a2c22f82635cca706de31aaa8cc36d06d2319265bccb717c5545e3ac880881ff03f407f866ea23b072c2cd41f383e6447296bc58325ad535634894d4aa2b15dc2b3484b86a6212a47fc35311fd23de47b858711e5223e4448351111d544e1a98cd6aa23130c2b4550f8cf637f26c8c69f241e3642a86c3531a39542e1a98a9aa0c32e7c1b78bb68fe71fcc830550986b2350a8dac36d2369541e2be86b6aa0b028417782a4aa07003c00e806100ce100c22755018c4245daa7fcc210a522fc2a7ed18f184953ee69285291a8553e634985fca9ef2f3ca7ac5b927d537fe33c867d1bfd53ce13884510c1d53c606180c1070d53be2dc86088a83107c2a0844ea9130b141c34b5ba9122d6aa76c62126fa465a6bec3d31af9537e08494dea9d7156c94454e99012447a84ac7b12129539e1af8c06a9cb156c9a34d7d87a235f2a71c3cd27b153862938dc6a9bf024c0d645c98d2619bc2bdc5c90af551fe3f9947ea88316e4a2048038cf2200a7a1cf430ba947ce90291f310115376293852d16dd536e1e0947694eb2a441af8a74a87f0d7c60b47bf860a1a143df542b8ed21b9a7a1c7b51e854f4633f942aa2831a748a093c08cb31a2c18286588fb34f443ec440986be30c2052c0a508112d565aa943ea9b34f6454553178a564c5aa2ecb8b06be30eaa19d43306be5172a19d4331649535e1af8b8ea9ab0d04354548986b252225adcb5b17bd534e6b594d186b230eaa67c1210aaa138aa66c5b90c15532e83194c98c3e310aa63c3591acd2d6e1af8b5aa98b24d413754c3a7be1912a60c5bd0d12187c2f8c24b0be14fee0a58151034d46368c693fb17b152be1ac94aea97f0f445f2518d86b646325a7cb4f06be2f42a5ec3bb085552ee2f08055047152e63138df0a96f0b6c32154b5897a19baa59c62128e952c6295931b22d952be1ad8b10a95b1574a3e54ab8b0e424aa50c8d90bc14dee310911ea3470fc42f2490182d62402380c3cb22d90c2ea39937b23450c262e194a082270c2c1848701022552663499498a5634ac4a54c2d104b5529e3b78466a94b170c2f254a3867a4c82a50c41f2561527e1828320a93b1844a12549b8c2217a2a4cc41f0c01525e01b81b70edd06ae0d381ab01be02b2803c13f200d4e063108640a61f19cc2e1930ea6bf4e0434f4d8da6be3632a4ac6850d79362e6e985311b1537c616d94748dab0d7c5b8440d8d0a1032269c6d509a5365e182867f063d360e6c18d449b2319ec6214d8d962a0d6c5e94cc399862fcc617852b1829330e6c68cc30a622f9a6c6cbeb0a5e302a6c1c5311a4936066c18d911b0252526c1cd831b1a365a6c1cdc51ba214a46c14d8d8a4614bc6c64d979b2e14846f854959b9214946c454938cf219fc33d8c9ca923149c5f4542da85a2c4aa47c5bd0c3e))))) (q (q (q (ReplayFast.packedGroup 6 0x1c2196c26104ba0cb48d751f3a52248b40ec92cb23e54b8e01183fea59715e426e85b309b216b42b652bb805e025a948d1f309ba136447447fb867a1fea92cc0f70259490692089c4a45b11a4a40520b8af24b2a8f9d13b03b24262395c72b05c5474e134806ea24303bc25250ef887a146a86ec3ad09061052866c02f00e1426e06084a4a1334f1c2bc854f02f216cc0b884e3067a07540818144a0ef11442b350238026408a839cb2120a70d4c5a4503d83a2061a388c7110e2d408e01383fe9f9f06cc92c812a9f93011c11e82391f0318642f042c984360b2412d4f6f877210aa7b3c0ef088a01fa3efc6271f020b7c3ef4f4f891a16824bfc05b00ba0c8a4bbc615054525ae191893900b64a42314c6290b161aea4b3c2d104c1256e16a8644928f04fc0bb42e581b20b94039423f80aa08fa4a1c2570471250629391f2927b19ec31686ba92730c7c19181bf025924a62bb924c923f189c9e249198c4242549e048ff8c824f7c2e948f999f60dbc64748f7897e145a1bac33d03ea0e721a5d20f0fee1b4ca39420f8696083c1ba922c8f8316e43da87c12b361752479c6212a9a0e8c16a94748c13426430448e188de4d2246bc5232b2d228e2f690ea913f1ec43c585db062a1352368c6850da2464a44bc1c5030d22461d5804100191bd602c86f490b346bc12f417f806203d40c580d702fe55c40384831843a10aca5e8029065a097a417c1c109e654fa40cc489281d1e9e074806103ae033a3cbc483075a104a3c6c43508be4aea37ec59f036e238a2d1c0310df90c0643a92e30fad082e22680e90b52128a0edc1b5105d032606c807280af1e5c02b80c91146082c461851d03b6215215dc3ed0c324f8212ac0d70fae00c444f420b80ae0324451851d0f2e215444b81db8b0e14748b940c98192076c42c88ba8193015c3cb83010aba1e9a02bc78d0192166c3cb806700ca018c47080570cf220648cb87ef2272168c2c392052242426c8118fcf11220aec27c883101e606fc095820b04a9168e3c6889b00c601842d1481980ae1e5c3c6806300c2149c44d85a382e20d641b0892903ea20ca02bc79711c21e3402b85a30b0e147c0ed88f28b4700042d1405791c21e34064859b0002015c2d1d18112c9015e3cb806700ca018c03080570b0e076c46b91212136408c7e78819006203cc0b881d90b4623ce99d895a8b4713e434185870b461e943d1878b2272082c8b5920507524a4496848e18f1a0004031806102e207644709181130123864b387970a4e3d3c42a478d8f1a225c461478d821203242cd879700ca018c00c800f0036238409381891146161c46b81db12d6426c81190ef02ba001c82980d70f1a224415d86031ee24334839823905060a643f28fc88f1b161c401878d12b52386064859b096a15cc2b480c9003223a40c348a39146226a34cc51d11d20932000c001081d19de86e85ed21a9007624582052b19000633b8699000200743cb85270cca147412688e111d31604982489180ca018c84d831d204519de44887970cee0072414c361105119de33b9174914f1604090945491470d4c47948918d320004451889112cd228e3cb8587112e1a6241fc361107d225e1a9891891230d4c47b4863860e0c7a27ec4ad09f91a663cb8001003a226c293869b1136230c2c38698906317b405a401d80021e5c00e88bb1136076c2c388c2905f035c0f191f700e10076000801d105e25943cb896b13020c0434cc93f0cee019c03280630d7e1aec1b2861d0bfe3dbc34c482f80021e5c0ed94ad0f4f001c417401d800219943cb80070f4e076c48f882f27e6199400e857308b6159a417c9390b0e250a3d3c863000e250400087970192019c030800f0036154c22783ed12e208f4117859b20ee0c064c0858712c90006347800111761a3c42c400180021a4c18088ff00021a4c18086650f4e20c4417853f09c120be0038581105d20c63d380bf09460f0400383f3052a24f23d3c53b26960f041f6829506a623e2180c8a70a7e4d2c1e0889107da0a5445140018d2e1a3c3cb88e9128e161400088851176230c44b852d10060dbc444400191d21e5c0008831128e1614031806102e204243d3852d060120c64a381d90b0a19dc4bb81f5106125de296920a800323a4000868f00c601840b881f528310006347869711ba0c1434989771302251c2c284eb071619dc331865b0032003c0848127031207d42bb91d310c6092c7b3800106461d5c36b874d101e0c5c8498227045e25fcaa589709ecf3d9c24886b70c22540a7b3c9771302032c032806112fe18ec3138f668003001c00080652079000606b81b303c61c6436f870700e2000409648e991d2152444848e9800e0d4c2a488e890bf1b4c42f559f8cd6198c19b559d860e0d9c18f559ba99a089c13882a2ab331854178864aab2f465cacad3370fe1564e308959187da4f824b5c4eb049a256c28f896aab1f17dc65a440b8d02102a1dbc037076d4b5e05392d6a99f1604a674f898c363e22991c6172645342e1ac8d0a90af035442b488d81a62232aaec5712ab94fe62bb93f8aad71864ab5534b8ae64d2a6e7c6910682373a1bcc2bf06f11b2e02d86ca8dff00dc37f558d8bda1cec0ba558b836654faac4c06f00060942ac3c2ef05d2033aac2c7b10bb5560e16f93b8ab0315f479347c98f92) (ReplayFast.packedGroup 6 0xd9411391e3039a04041a480630252197433086710cea1ac42c2850f08ee0a8c1c4879b01860aac1698225141a013c566802b07ba1b446c54a0d9d623b547868e411e0a035c21986c384ca1b0a4cfcdc523c526564ae84c90a3a045c20b8995141a3714087899f2b5208bcad1499f8ce2167429695a9045e267a506c671021e283429691de941b043c28e8a0d0ce237145244a0d8a3a04240b8813d060a19c40bc834507160d24088810f00c604a4339852f0cfe40cc19083650746076cac3823a932b25742648417021e13344ca8a411d6619fc117938292bb042428e811702f205c409f833d12ba0d64506495d8212147408b8179067a05c409f84170ce225746d5c52d06b2355a4aec1090a3a045c0bc833d02e204fc20b84cd062a1acc0d680932b4a2574573c47b1e15257633986711ba22b9c6fc8dab1aa214bc6c784991bee0b7c322895d08cd37464f083591a69278623392710bb5132620b810f0a3a042408b817102f21acc26491e327f627826e2c6b31927164c2d94c8f853208ea0edce351d4e076c76144c98ce21324296835318c91326084851d02f2043c338834502e20e2c08886b3099216cc2878ebb1c963c4c06b8433190701c48fb81ea89371acc2d9842d0936381c94182ab059e3aec7258f131dbe3c7c77780d70dff099c36144c9899213343398671191e324c85a8c94882f1474084811702e205e420b86ff190619d41a98c56990719d409f95ce8dff19d4604813f1749105e28e84170cb619c433a865f0dfe302460a85110cfe161434f87ef2272305c8d0836f17791bfe37f86710cea45e237fc3050a3a042408b8171082e04a433f869f0fde1d541908365062a0c640bc81710d66196c33a865f06c21bfc28891e327f628aa37fc67102f20c641a283a302e20d2403181d50ce6561c36ac23b1d99105e37f851d0212045c0b88063025205e43388675082e371409e813f068a0d2474d8dd11816320c33f830520660c841b283a32b0e1b526e2c6751b8a3a6e75d859f1e39105e28e8109022e05c40bc86b30ce619d40ea850f082e57448f1814527f624ac5158ea703163a6aae8c6751812573e19e95088dff1bfc33a879d98120d4c66e46ff8a3a042408b81710d6616cc2ce850f022e3aec7258f130062035c21980710f3a14ca0f2c0d700e1045e08b84cd22763c2a08bcebb03ca045c37f95cd82aa3bea37fc4170a3a196c32f8517088a211c7318e9501a603a425180f308ba1bfa20bc6730cea2b5c6e3822f1811045e75d8ecd0a3a196c32f95cb085a3bec0aa8e9501e6562c382870d0e4247143bb913b088a3c2c78985170752045c20b55cb8ce6011c11e821504761ac4423928505491e663b6879883cb1674ae68ebb01d2572c37b884700fe3b0472a802d02aa034c0c881e51d0957362ce803d1d76572c4238efb1cc60554069819103ca3a52ae5c42d0a663bec3cc81550e06562c74a55c98ce619d46e68ad9045e302a85ac679113e42d2ae3c46f01c61292ae2c1fb0b65470e8e185d2ab870814ae0c2af04a156fe0db80a8a4b7496c03a447588ea100aadec44f01c611ec97755bb887a3c2aad4c6730ce256a452655b98b6e505aadbc1bf2a7d56d660c95a586b2353a520c67114813ace33995a51835165e35981f10b2e16ca520cc230ce219d46e4810f148111567598ebd1d563aa422a8eb4ab57071cad5424d8a3a19c433a80cf2b5609344b255b38ce219d4661867316ce08c47b0cdd91ec23812ad7c52f2b5d364e6c98f611b0956c6359892cab5f14c46e655ad8ce619d48de41c78cb6197c0e581c70a2956aead380ce9c0f569c35985b30b2e44f247cc8f91c0d56a63398675145e14b452155a78cb6197c03180670a2d56960878a3cab472a140878996a4bb11144234d138d664972620cc4106a6344a44dc89b0c96253e91185fc913718cc8f341178ce219d4266803f07520f6c08b8dc915ae16dc33d926c906719d44a78833021e226a506c6751a862f540878a0c9e2313d42798f108be31a242f8496792ce24dc325535f8b7a187c9af55a18c3e1902acdc2d50f8148c633a9230ab2f1414943558d81fe00aaab8d3392625493e00a924eaa9b186415455218c32178aa61c57f07e61382a5ed521005551d6a6185da92630dbc33f88631262483a7b5c3cb1ed551ce2ba856690c7092c43148eda10223b47ab5081a102099c1329066a103417413490809e73016479c545594ca0b7c5ba4273963a2f141398c3c9e73016c02f8f38a833098c7b2433987220ac419c540f84264bb2395d1d304d21caa9f9c4b327bf1a5c09f85169eef19d47bb517f8a9e13a20f2c0f30366079206ec04301b91c969f7852f28b51c7e8b584ad22fd08ce39287270e3e1d1c11953c58c2e17a29a4c46f00964cf2815c58109cd1f3e25987ce9fbb189c34091769adf1acc0d34c739ade32bc1b78c728d87122c3614fdb89ea562a79dc0350756117c79d8fd981a201ca7eac2cd050139467ea8e99032239427eac18f0316394a7d1cfa3031e062c7d44fa39f4606448154f9d9faa3e727ebc50f028a009c8b14f9f9f3e3f5c0c68fdc9fa73f4c0c68fd89fab3f6c0c68fd4a60b10bc2668a1c94e72bdc547823114e54b2e115822d18712cb69658bab04562cb2965c22f045a2c2a951c0d3032221d495181eaa3a700cc8e952918066)) (q (ReplayFast.packedGroup 6 0x394432d86470bf60bc40ed842d0ce619d4179861512a60fec89d847b092640cc85a808f24ae04ec216865b0cc219c433a865f06764ab46b0902ca16b19cc33a82a70f965122819d3a527460a9a816ce4b1e2610cc78c4fa58cc219c433a865f0abe3584ad892ad26413946448842d05d6185478595ad1f4a005402a8281054d224617882831ca2016421a84311e323c4c0ed83191df605640b2816b1d2a39f475d80f30fae4b948b38e6305260a647738ecd1206021c10388911e2d3fbe284813b22c6008c3ea4e51885a197432d866105e2185472581db0c8e572c4238e510bf60a9c78993a5085e3c640b68157066d240e23792ae83b719c40ed47cb8052005c481409b8e0a1ba406280670d660bac30a828308ba120404d87cb0772034c71992e7038a4e627ebc21b0501394621682f305d6185414195cb108e01fc02282a70022005c7eb409f80fe005c8b184eb005a004c02288470d66196c330816d02d2151419a81ad09464e4c22e8e711ca23fbc375809f1cb53fbe383953f1d113f5e423865d0cb6398c73e86470faa45948b1813d0bfa13ac74a82c902020c6478c92e502d23aea7e2c16d1df53e9602795ac9f3f41ac84482651f053e762ad918096132c247a446bb899e44e432786ba9f0b0da41b68c5a9e1315ac0674ac386da2b0a759cc8919d60d9c6a64e9b99f232341b38d58957729ec52f8aba8e1f0d741a889f082fb03dc37586e70dda1c1c387871b251a491c0be4e0781ce3746024807e847f1004014823e9b8b18549d34dab895a148c26843f38c2e0fca2c7c58f1f3d0fce2bf83f32afd35be1f687ce8ad70314048808d0ad5231e46382389a271a348064c8f8c36451261ccfa51f3911c6238956305ed2e0625d856e9603185c98a47318e620c5a576c6211be12b9e014802706212b3630a924c949315fc1f98fc52645290615382a9141b3fbc92b499f804e13049798995a07a159a4b2d45b27d925760fa8121174d226e053861b030a060c015958723d2236a419c2e928051e6e30c93348dff18641fc8f8481c30a9c07080aa8dab171c11a93228d8719cc647469987a64fb21cbd2330f95071e0e38c14839b084cac741c787a6301208bc021011e0044045890310d1040608b81011df5045e0e6851d0ce2197cad388330d322592080c117039a040428e8109072e1b0c0e386fe8d8704041cb839b039a19d43619509039a1b0c0808397073619c46d581cd02020e5c1cd95b48d8719c433a86d518110e5e08081670d86045c3388e4b1d2a3bbc01880f301b20e5a37fc6b311a203ac96486fe872f01c436d87032b6e04bc7818319072e0d1237fc65b0cc219c4449839b244654ba361c117039a040428e865d0cb619c433a86b10cbe10b40038d81038e145c77d81671c9610d478580ed2b6212a444d9152899337641178ae2839b073408081f703fe27ba20bca4f045e26820edc3451df5073608b851d0cb6197c0e685930a29073608081f703fe2f541ae89ca822f04040a88efa8203147408486b30ce619c433a811702f205c40318417099a04040e684c90b3a16cc0ea86ff068a0d241c5879b0a1e076c75d8f0b07f6117457392a31cc5076e216913d03b60aac16182c71d76392c7898edf1e3e035c361479b8a3a19cc3388c1b18462a0c116852f162e2fa4ac395bb03b51bfe339865d0ce204fc1958c1b184614bc5f495bb052a55b460e44c98202105c28e8109022e05c433884c9027e1b567468c188993105c08081cd0daa19c433a8cc3044e133428e8109022e05c403181790d620d141a495bb09923a3409e958707460a8c15480e326d91326031865b0cbe306409e84c90a211b5633986710daa14b461c8a8f045a2c8a36ac67309372a14613822d163107360808417099a042428e811702f205c4339849b039a1b5224dc6730ce204fc19e8c1b1d1a308c5418bd5183214bc5f4849918420b7ca3a41cd8202105c266851d0212045c0b8806302f21acc3388345069207342d981d52b0e126cadd8fd68937018c339867503b63c2c766847780aa4a5c20041db87460d9435985b30b0a19c424d8c251ea2308a0e6c51d0212045c0b8867102f2040420b84cd0ce619d466181cd03b611dc6178c27175219fc9c144c98b0a19c46179587186240b41d144778a3a04240b883490ce205e41a280630d623a3409e84c91ca2561c1d18477054913260c4851d2b79076e266867103b6273429689d683b70d24338834502121acc3398675035a35bc5d380a10146478c0ed80311c8238d494b8402839b040420b84cd0ce219d4add8cc28203105c266851d0212045c0b881790d6619cc3388675021e04444ae8345069213241c58995035a35bc8f1899f020207345d380a10146076c28786ff0762100a37fc6731d8a3c247588e41053208f40db8ee9042648ec1338ed483b7018c28e86730cb6197c28881db1d8a3ac47208f05247e0a6411e80d71dc60e8c774821308660ab49418ed50dfe3c320edc38b0ce619d4358840307f600a4216823d03b60e5423b82a2839b19cc36a41018a3a05c46b781cd0d6606b41a4867102f20d1403181010746561c5208d1316020aac1638b851419040611391e3039a0c14338834500c6147432d865f072a0404288879b148319cc1ee852d2b7656ca3cdc6b11fd64db415143dda8ce2bb45c04101872a) (ReplayFast.packedGroup 6 0xcc74587d683e306341498ee7031a01a433882f11df602dc07c8293068a07c418e81710cea003423a819d06320a0c103845501ae09d222aceaf1d0604ac74c4275831a19c41788efb016e03e4149834503e20c7478180f9040e0634034867105e23bec05b81710cea003423a819d068a0c6414182751d223a8c095c12b251909d607c8207031a01a405b81710cea003423a819d00660a0c22a8e8104ea1ce436f877a88ab06d40c680690ce20bc477d80b702e219d40068475033a06241a2831908aa238c38c87070e5111560da80f905e219c477d8345063200cc2ce84c91d1604c218ec31902960cac7348e6f1ce639b406b82b71ee107c605b82f10ce23bec1a28069021205c49978063026902de17886711df60d140c68293011603e4006865b0cc20bcc141815d02a202dc0f881f7063a1154911833a88ab19d419387cb0b5e224a18ece6f1cca0c7444b8e66863b081c18c928d0e0a1c2c39b91c104ea115205bcefb0ce20bc40a8816b02ba0d1418c818d052603e41798283016e39e47378e650992081c18e81890336399c94687130e160d348e084559ce60c9c9638e6c863b234479b81af0392399c0988e7302571c1439b8274816f3bec33882f102a205ac1a28319031a0a4c07c803300b20bcc1418df31dca3a44043820701e602dc09587050e6e1b1418e88d11e6e072475182751e010c761d386730cea028c05384031e0e0ea41d58f0f255e3c52126c89100e90636448861501f2089c153800d0cea0bcc175828308aa093418e8127001e398c06887e5219a1b6c3ea93931d4a063475d47d581a2020c02c86471d763c7c781818d057e06d492b8ea50de207442468f1c863b06243f28e62849b023c0af815d028e0c740e487d5031207dc3f28e61099209323eac675024e003c9f4431d8cb6198419a82c91d12396c7788ed301a20c748e344559cfa185407c8227054e1acc33882f105063bec1a2831908aa06b43ea813b1d76398c9728e948fab191c30a80f9044e0a9c047865d0cb619d417982eb0faa17ec81992570b5e1f2e1328ede8e773c7c78985ed1dbd11561788671068a023c175816b02a211543ea8e951e323c4c39ac4f5020111560e4921312a50ae602a840281f3115407c82910f9619cc33a8615057242d402a849108050ae644884551cc60a0c068892708aa398c22e845501f20a443e5828308b63c5c22f8ee30c8e3c3430382b9005e01c436d87350ed209dc00587ea81f3115407c805905e60bac178861505060a9c72a808f01060344017889100e21f9436d81890c8e21447678ecb091a49ac74281c10de20afc15e8ec31d7e0724032936c88eb012c093437f809e19cc33a837e88ab0a6476640f985d60bc407c80d701a23a9c90a8e52884b014c093437f876611d207cc0590cba196c17582f1050618fc323889101f210947538eb11d7a485414880351ca61f2c75582b90e763adc1bf84910886116c2fd8eb52746117c22a437f806a1fa422e837e8e77191c75e82b91ca63ac444886710cea0bc428e873b0fd2124c69447e988b63ad422f86071af51cee3238ebd0ce619d4141849108b6540c09a8eb5035e121c22f87fc884b2244323865d0cb60bac17884250bfa0a0c766921504264b7c016805100e21b743748e63111a39f2212c42527463b32212c0f91122191c17582f11d9a485414887cb0e76109400d800f25bd1cee8b28f0b03b63c7c76f8ee71e260c641d4848b0fd217b439d44258c8e03e4766829105e20bac90a87cb00b20a0c248845b026a06bc7858f1f1cc63c5c76f803508be121c798437995120d4c55340f98ce603e40e2901f1d9907163398675002a49a209ac67305e6185492a9257011642a207cc8910c2a0a0c22e849108f642d414889271ca90036339892b1d9a009c00986730cea0de400681c5026a05742128f0b05e219c40e28345063204d407d80f9001a21841788671038a0d1418c813502ca03ec07c800d1d46224474888012521218621a92910db61c0c394ce95251a3a920e2cef3026a03e407d8e9f0ce624ac760800d004a1acc32f82eb038a075c2b4437990c2124420041c59d12196c33083351de2096c7698265040a1ca209ac00d00d219cc49580f10cc219c432f82f11de606bc09a8107038a05bc1a2831906f239ac7428ea7006204ac06b8e8ba2ce1b843bdc89100e10de617580251de6198432f8135020e073c32d82f10ce2003403481c502de0d1419d825d0bd60c640e880f10c8e22441bc86db2522109606b8eba86f306bc21287030ef604ac74b8e8b06f23a4a779c019003e495205bc319016e02cc0df8f711e020c9c76d4ce38ce2338a6f9c4c90201358674284f51d8d132633886750992358428f85271829358626486711ac25722264c6730ce21324ae485231c0a08bc57944c98ce619c433a851f0a4e132200ec65b0cbe145c3398ec11de63bf477b8e891dea3b4c1d484f50bda007460e822f1be500361798e4b05e20bac0064f1189ea13c47494e8f9d1e3c3c73b8f1102010036009807f0ce6006400f80250cba196c33a8647088a49bc2fd80cf04ba06bc09a8f0b0ce624ac0788ecd0cba196c2fd804103b63c7c74a8f131dbe0c6402d812b075208142f691671152003204dc09b1c55394633883451c7935862918c2e92a7196c330813b067522464488f0b0cba))) (q (q (ReplayFast.packedGroup 6 0x101c28b4e6f8a4e4502736c3330bf939a629388549ccf307c5ee8bc706d24812732c23b047a18549214e5ba30e0d12555c35315552a961a98aa49caf54346254e55989a0d4c68f4e53998e0d4c5f84e4f895a19f48d54e4d8cd60c3c18688d91e9538f6298858b28a12b3e1f593c48d9b1b345638ace9c730eec8b14e3797da38c65f28ac987a62f9a563cac70d9a0f2c56446cd8d9a2b1a466c62129991e6619e88cc8a6712242cf84f108261e642994d3186ce0dbc69846fd886a1bf48fb81e49c5f03d42d14e2da5d21e5a100c05904ce0abc38440c5817a03141004df384ce19126bdc6151eed358606f804b0155350e2a4926498db34bc636431d8c2a0c72694d30d0bc9338e3d8874d27e21752650d0a320f209947cd4c9d8aba1a44355426d8d3e489c1364c9b87a6174a63cc5c3234524d649a93c089a3193c2684c73883e4f9a62fc61b05512e6e048938a8fd71fac7de8fb1050a3ee25aec6650cda0cd259bc2f1073d2ca630a861b094923fe2db88fe954f03bc2544a898966530a4a9c53f2649249e30c85e691c70c84279919291a30f0422892d6912f148c95b48918cb61ada430c119174d21461aa8bc0866719ac331833290030b4c9c6433983220ce23f5c7eb214a0a2c83347eb851a0a2482f47e9a72609e42bb80a08faf030c12d47d58a4e14b46a147cba35e0972394c0e90e511e9e2fa85f90cdd1cb634a82570bf901d613380c8800b1cb48eb87770db6105400280748ef71424214473981b2474a2d7c1d70b5d074e0e981448e6f0b4431b4729888a03e2389c06124c11c2e04382b723d91bbe8e482528b5f16a42cd4475876a4d9222ad43100fd1066309864a85cf0d6c17343ad85960a0c13e40a1814206b2194c4e311d24d4a18ec61327c50bce6ad852d1a8d0af601e835506b62eda148cc731a2a0d9c64e4275993635ac1b38d0c849b0934638836f195909361b6836918b907c6639836d06d2317a09ac13516522cdc1b78b5c826b554459a8367169904c663c8ca0825731bc1b78caa816f2e6c5c3852d16f1027e1a98b3a8137477499640438aee416201ec35906be0d4c59b401d8052087caa58402801b02dc006801d1c6600f40ae816b02a238b47238e2f020213d42798e431c92019c021403d816e38f400ec00d0ce20bc401e83451d5a00740b48ce2803b0bc4338803d068a0034756814f1d1200747388061020213cc77c8043839604d201ec01d00c2003432d8661007a059c0b681551cd23adc74181f1020213cc19d8eb903ae04d201ec00d1d5a01840a7800d1d5a196c3308335039204d200ec00d02c2056c756400d85e2003418c81da801b003400e80b70cba196c17582f10c8e00f402185fb04c2055c1958e3c80871424221818d1fde394201ec00d003a076405b82eb007a010c04d8f671c95026e32d8661002a096c19a816d1c95010e0328135035e110c05b82f305d60bc41418043002a096c193809f0886005c8b184eb005a06bc05b82f31c5e05bc2a281310096014c04d84a280873d9c72883271c7900f6323800d003a02dc32e865b0cc20bcc17586150bf64e8c81993a504ba098400a8203007a0cd4021849900fe392a01ec16d02ca38bc7218f391c6a38e4716803d010e03cc3eb87050d8a0ea41d68e4106fe3912021c065064e3e942268e3c801b3bec00e81d9016e0034339867105e20d141958327008638bc0b88e3f281e38d4126867505060a4c23a8e39033a081c0958e30849b185490982a68087058473e81610ce20bc400e8345064e0cac14181f11d22010c780805b01e61f5c1498299108e1c147728ec90e6e021c10382b704ee00f436283a70c8e124422d8f1b0c0e3c520f8c2f10ce20d14195865d0cb6185408084eb0c8e06342fd93a32066211c24c8df31ac106368a580171ecd04ee3399266810b00a4215401d816e0a0c00e8e37010a3b6c769816102aa39b4743810125ca13d472b925d1dad02160b68ed2803b0074042806305e202dc728813b0269021600e814902aa39c40ec801d05e205240ab818d02aa02dc17580851ded063603186b30b66075409a408583b21acc16a82831be63b0490a8291035a396c77080d30322223401b86ef2b521bac39391bf298a4f0200ec283003a07c4042818d02da3a24972816302da39c20c6c16d1cb502160f8801d05e20a0c042865b0cc2338c0218161066d02160f8913b0c8e196c0c68061003a198417582f1026a031412681db06761e9c0e78e8f1e22021408080d31c9d021678881011cfe39d473d8e67057a0212126c65b0cc2058419b81da83e3063400e80b70cb6198417882831ca238bc7218e2b066e06cc9728e2d02ca391c27a81310e1a1ddc3238891083239320c6c0b71c96196c32e82f30c8e11142fe80f980fe005c8b240439cc23a449728e78803b007405b925d1c950076323865b0cba18044488299016e392c423913b0086113400e40438d660bcc0308043108e0584248813503da02aa05bc0b701ae3bec1788671068a07c419483270632063414980f9001a224494886db0e06475c1268265237e3b9a126c6751d0e1f5c9468e6d1d3a067423a40b79df60bc4338834503e20c9c05b8319031a0a4c07c80331d563aa413291bf23ae1b6c12641f1816e3aec77d81f102b23a5477d81f102ca39f406b80f905e219c477d83450632) (ReplayFast.packedGroup 6 0x14b45d740b590c638844218c47016a373c4e98ac5079e31248cb87f10976010c7b684590b0615a43d888ad1162186c05395871136236c1548f252426089c11b94f9186a16d42ea48639516210c6238ac5188a30f46e789d3079e160c62486350c4e37c458f861b1e3e1ada379c68910c50f3e6008baf087230ac5628c451b9e274c45588af0d461fc43fb87f90f061b4c3d585a10b4a16140db8c491c42162c14186410c8a3db44ba862b01b611445f786f308c2118c37483cf012d2b167938bc7183e10e46158ac50b0e3122562c4391c4218544948c471af630445e38ac5183d2f1e6f98bef178e3aa2733c1fd2605388e30a82f11cca54f26f9c6a7188e388430a8df3186a3c9c2488c01016a35ec7b68577182248b435b83d31e151f3e2c087ce9be7388430a86730d6e15dc7934bc7975e2f1c6f98c3527ca421a6f9cbc71be61fc47584df3978e388c6f98c009c471e2c3c183cb08ce135c0cb8eaa9be72f1c7118c1127ca30d433995490aea3af25e3c439185614c45d7c843188d25d622e8f6d255e2f1c25d8547188e37cc61e867b0a9225d46248baf06de189c3ec4df38d264aca6e7c1891e4d2f76346909f27ce50943d0c2d10f4102d62c28c490cf202d2464c43918565144624480d8a4e149462383e9a95a2fba05ac0b507d2311c21c88c918550fa66e78bef07d252b45ee43e99b9e2fbc1f48c45016a0e2c733880d0f5637ca733cc49087230aca559205187a439c1a0946a9be710e46158df326c230426f9ce9f1429373e1f48c45087202d46158c490a4a1d7462387631b9e13ac62484391cce30aa3b1c43918560d0c3b1880d29564f5461e4763887230ac292876287d310e405a8c2b18920fa46f98c471193149c4644e9f896a229a6f9c43918561aa4a6a918106862ebc28e8bdd28d2373ea06880c87d310e405a8c2b0cc60fa4608851f1b9e311c3468c3d1be62fbc208871f07820f447a58c349be753545d78c49087230aca568bdd28d22a2c404824b0eb256745e34dcf88722b166158a0b8a3e23221f4c6650872312461583e917de149450589d3299e2f1c623894106ca0da41b78bdd0f322eba505ca0b188e4da47a34a0b887230ac464d17310a90fa621c84eb0ae619942a9934b07d20f7c22d85958ada07442cd40b5887230ac6248c1f016a461c62385950a5a30448c789d306ba1fcc5ee861d2b3238821f7c12307de13922cac59517ba31244018369178d165605a84391856312471088c92b3102d660f8595186a282c6238c45189210e461588ad11622b1461e8627016a1474298852d17de304499584b307da046c091930d22dd2b165058c470d262b14405c5c327ce202c2fd4ac5887230ac20f90e0941731146248a0b187a424c40687ab277a10e4615851d0b41282e3478a0b0a0a4602505c5c327ce3d4c405c2d10c71165660f8c45158a30f454585951d51169e12b82248b2b311421c8c2b18924c5c5f7843918561a4c2ca851d0a5a311c9a3946b17ba0d044058bae8b2b10e461594510d4e311a21cca8b0b2a311c6e78c3d0d1a169c62284390b0a31245058baf101653945ee480b90e60b7c99f880a9b9f169c62284390b0a2b167ee8c48941716546e78c4691d3456498f48958a9e23a22cac59518911f269be869e8b2b10e42c288ad11623d441b28bc706d22f7450581fb07460d5458f85952b0d1afe2be95c488732b1421c8c1f0a8a3a9c2d9443988721afc44a8c468d7f169c622843917ba3afc3fb86d31d5a191221cceb5175e31243418e9f18022b142d38c4503fe16cc247851d0ab62fbc623869d0fee1b4c54587c90d06169c622869d0fde1d5489c87f70da61de41b286bf178e0c1c818831f09f637cc21c4eb58b4e31146e78c471d7e1fdc3698eb517ba07fc19e895b07493ad66e78c4718921a0c2d38eb515153afe62486831d3e30042478bef0a521a7275ad58318893a7e5628ebf1d6a30442a78e9e9d6b3afc5628eb51d3f3a7c2d94ebf958a07fc3d685b31d6a3042562c57d15893af64e983630d6e186c58f4eb98b6e17c275ac51d0ab2156c2a28bef188e307c7d587009c4b3cf434e45a78926300424c8bef18923ae462385a70a3a153c7128c112a923dac61a45a79d72311c2b885a71d6a16ca75cc55b28fa169c44ac89514293ad60fb8e259c4a2852758d19718913896ac08f271892169c0fd85b30a3a389424c8bef2a9230d42498c011ed6482c6084e2589322fbc2d386b50c22184c30a8c3518022c7c1e68e250fe21ec4a6c4ead85be2a2a712cc490cf21a7428e85b303ee38923d6c5790f59169e2498c011c46304424c8bef0796169c62385931892235c60f4eabaa92274a711ce231eed3aa6608918f1e4d3a9e0ff8e9f83ee2852714c3c128b1169e71185a72499389e2978f6a9c4b0d8c4e94e238c2a388690f8b1e847f015411f4e1d9c3a38843168e249c3b18843138e1c96bb388c714861f1c4d08ce2ba861708b20f94240418d84c6081414680d5007208ca07cc44501d201841618f67031a03e422a80110d26224c9738b5d0a293a760db81b510053a662cc80429d2f188484a93ec8fb31f6432048ff8c4e23fa749c57f09c13a3e91692ce9d17170ca2b4e89868641aa3e5c335066e0b3c3e54e878b6e326a5a5c35316953a1618387e69d071f74740c7b30be139fe3a983169cf7)) (q (ReplayFast.packedGroup 6 0x5403f80e50749087622a8847020e0b2410e807922c61fac15083410fae096c0168045059e42e47e08fe521b60de40ab81690a0a404c82390f303820e443e843799fca439499490f1099a51545a84341802a472a03cc0790976458a14fc353167901e603c91cb002a004c3d38325062101e68e5807900260044423816d02ce058435981ad0d661ac42fb8df1250e144c2c985990952488c325421d820e012422083b1043a05840b69165053e458a10ec3b108820124030821d06f20d0412b807f017a04dc0154341888211541a083798882454210ec3b1229a110410e8455068301240838061076209b42fc85f72b5a458c259853f053e046c8d7802b2a82023c04582a10fd6206c43d429f84da4c949d786b5284a0ffa136c40107fa185ca12421d8092110403f83b108821ffc0248061017a47741c28334820f011c08391ca825f0d4c5f44107820e058413681292276084c7b888cf2a623ee2083c26d025244ec1098f71119e54c4083816d1f71041e083829f04263dc465a88cf008e08f40de8227048601a41a082390c32192c1bc4107853e182c76182131ee232d4467804704ba08f42e780c7063254c40de826d025244ec216813b00c20d047dc8167043a3f24334930d09ca20c40788107025e3f8486290cb099a13d43ce412f825e3fd4881911320a213341c880db1162352a097c4f5025e1c1438687210eee1e5c1ed90fb209a0e4406d8d5711631f547e743db875220641ed8ff70aca3ffa305c60b053f11141098f71037a4e94023823d04721864152826d025244eca10829e8c17084c7b88cb5274a233c023825d047a033406383192a6206f41368129227604ec113806900c20d047dc81671f921714986883101e2182c86891092162449482b81bf010e036c1c888b11f9e12242ce859b2259182e12e82ab019a4e9412183790922126422d859b0c16433c8959055224613ec24680db1ee53b0e1098f71119e54c40de92d4989319f46244d758a9a15e42744d7186de32ca6a4d4b529792b0656084fb09e643f2560d0ff09ea4412136d13b042609b47b58213008e0184467825d026e08f4063930d1f9109b689d82131ee2233ca98826d02c23ee2136cf71119e0d041098cb52a6206f4761913b044e090c0348fb902ce0cf40b68fc90cd21394814826d2006406c1c8900a84db40747e8826d1a921334812426d958209b46ba861f1ae12b06560861f157d09b633d826c86f32d7440983791f7a395431692249f7b09b43138b058c3e2c121bcc26d06f13ee6ab98fc89d87113489d8213088a3b0c7d5d4211f913b0e89d82131ed644ec24c8491042606f49d2825d019a166c063804700c208e411e86191d860a949fc86a49f4b311427243db899a00fc1ed4e6f8cfa39ba7c7c66f0983130c260802a9ee344ec1098f6b808e08f42e18fc895cb148c2968ae48c17021c04490ac85fb03ac1cc82fc884b20e421285e689a31e2c26842858d3e1fc43e387c9050a182a7b3c67b26bd3d4e026823c94134b841ac8a089c070d5c1a989d684ef380c6fb85871c31082610482b504ed26e65a4835713713d1e7f894f89e7313cc46445d78b6e08bc2eb4b638a5e14b45b14f37836e070480147d78fae01fa798c061008a563278dc36106be4802592c22d045e2c9278ac4bb0a293c4687a88a321113c3e6128523182d01be01880d700dd387604382ad23d92d7670e8b5c8b5b1864761956b11b115862b185ad0ac2138a278c4f109e64052786c6670cd617f2767c5b727d51dd62a9934c81fb152409f81731d9e009425f80fd036254ca3a2c8570e8a1dd2783c4b312a614fc5e38c450762138277ecac319953be607286f69de700449714ee3a0d242dc13190849dc30d140b94ed7a276251a761cec30bc13b4e0138017024d3b3e09f8173128e01140934ecba2ca5082761d30d046e17a275fd56b2941026e06391dd01353af65e68a05021e33aa04dc69723b2026a75ac0d12531121e24391f49d6312cc9ac4eadaa222f32755c2ff05413aa6666852d19a128261b08a088da3161409486d08a2712ec9aa92d90a253a9e2239153284109d61b08a54849b093413a4199aaba164c0cc4e219e7e37ce1a98361140137c64ca856c9b9f0dbc9024d6186de464a677cc1b06a633ba64ecc9d1a872efc1ab89ca993b0d841a989f6989319fc33c8c8c988f19d48f54c458236048c015480181da200214fd483053d30f6290940c83631a4c6a1417f836205fa37ec0350df9267e341942888b311644cf4c3584d25062615c1b32a75307e0ff90989823120c7c743ef8aa60fba1a0c34119390b0614982c08e6f17dc39b445581ce115215ec2830579165e2a2859698030344866497785e225da5f7c02f1fb12f1e29f93f2903313c440c4baf8a764caa409c69b10252c7e30a953c958b15cc9834a8b833e35824e9c6152a71204e33c881283db15dc0f6497580a24652464c1b924b122c612f825d06320aac365428985124aea457c1cf26d922b61678260853f17942f0829f2a6d22ae1e9852d2ae1226e2a9932690c70e4c7e6480da04e1a8a05ac0b524311d8e2c38fde887315549a194ce87d3185491843cf8eb20c7a05ac439185602d460f880d18920f3c6238439185602d460f858711910f3e05a8c1f189210e46158587158a31143b183e8816b3aa405a84391856) (q (ReplayFast.packedGroup 6 0x12dc25c8b0107ea13a2660c2a31ea60a9265ecd8f0a463612651c00d239d319e0eb80ce9417161c5054c45987625461a98d0c90971a5416282c71cd9200e1a98c368ebf0cf42ac88e884af095cab645f986ba0d845ec45c986fa033a2c9c6b509c114e625e85c880cb19e402b836500ca481a207c109205510361e99376869f1d546cb417b878204be29c8eb0815b02b49208357015a1032065c5931e2902b620780ad1af61b2a056c0ad2ac2103c4b480ad188a48bc0658577232e1fbc89c836f12a2161418387f10ebe04bc9aa817b06aa0d4c1a78b1104e2185417888db2a0a128a097c84b1b9e04ba065c40f12d202b49178cc1197632fc0fa8ca306ca200c4a08585197a15dc9aa8183240621b43ff8cb911b617e2056ca1f12d2103c622922f18ce0dbc05680cb0a3a015a065c67f0926032c1a987c517c9319e0fd8cc118ce0d94651d3030bf1319e65d8c6703f615f48cb87f10f061e2c2498cb907a6119ca6f84d693e315dc9aa483f814e160c0d4440f97e6257c622840f107e0d4c5fa8bf12ab20dbc691483f988a103c6608bb90cfe27c425a902b078220fc9c149f1821220fc8cf440f97e625a44f8840f06a62fd45f88ba106de328c691cfa70169328e28e8057198527c63658969198232ec6638c531772332c3428361241e27c43f88ca30a3a148ca928cbd0b261afa651c7c70f8a4ce465c83c125ae1144662862129dd07ae31081ea91d307ec9df88e90d7d319e28e95251996015e02b8f5095872b0c6338ac31a62328a561cefd06ce2b0c63d4c4597420d4c6294c358186457254ec35315392fb65f68a7c90530d4c4144bed846229825f5d49117d52f3e0e79486943f160444a81210a9e07dc2d98563034d27761b089dc84b70d8450f40018002096a5cdc0011f1d130600084c096f700046a44b5180023e92595c0011e0d25d600089749603000462245ad800216b204dc00101352b060008ebe9003000440048af800222ba474c00111d1281e0008d2893670004726498180022e6a2bdc0010af5172600085c892e300048be4475800211d24b7c00124a520ce000883292c700047ad495980024c324aac0011e1124ee0009586925f00048f341f3800207ca489c0012a812376000940291b300048ee48d580022c02461c00111b122ee000936c9127000444948b380024952458c00125cd22260009282910b0004956487f8002494243ec00122f5033e00080ce90d7000489e402b800200aa25cc0010971217e3878a0706c22f3a42dcd23112e349a425c35317d5211613882d511b520fe1178a9c9063194c64d482986be2ce2412c61b24991ffe1e988ab0c9a193c98585d28faf1fdc42f83a28f8b510c989479d845e24ba365c5f90d570d541a98b108bf32ce41af8bb8881f0d4c85f440d93e20d845dc427b8c36029c15341eb8da6566c32141e786a602d20eec61f0b7a1822065c35317cd02fe66080ad86a62fb2031cd891afa366a007c53f2675001e1e98d248003103c0078343001e1f5c00080070d5615744aa400f801e212c42240578b0a1afa007c00f0bf1006e0ee86ca8033092c206400f80ae1264207800f067a018a007c01903d6209400788d511ba22140f3822f289d003e207857d019602fc007801b0ce61adc30c861705f621ac056827b2ade1f143f541eb803207ac031833d081d07ae1b0888483cf103c2ac93fe81670b6c9dc406183d602cc0f340198ab200642c2840f0d7e1eb43ce40198ab2103c9ff80190242506c9e487ef2272018441f88c280c346841b788291111006600c87f1100e4f244c0919306de244a00cc40f0ab24ffc0078019024e15f4084874d00c222ec182831706be08bc43f879b12e101863c5874d081e4ffc0078019024e15f4084806112b222cc182831706be36ac117887d12c625bcad3893a80c319fc20781ff00c23d441b283a300cb0b549dc4061a7921fdc369874d00ca01844618305062e30d432240638ab2018a3ebc55b00c7103c031806103fe05da3cec40f0032003c09393fe8f2f15cc999470da3ae1b6c03a46238cf6187c3e4451995824062033c0a718bd015e000806700c6015c2a4885b0a31182e05980708bf3001c4aa45f584d23d8a289cac1202d13d64d994271635137e1e689e089370f342334471964e0d8c4ed44198c2e137a0d5c10503550ffe311864087bb160427443db970e24c459541c98b8e084c2f140f9a9ba2dec2918b7081cb14b458a407981d201e4022807e80f301e4072914b039205a40a780f90bf23c5207cc169029e03e407485f70b560e1620c84a2839303948a580e90bee01fc00881c902ae143c09e92230c961ad430985b30945072603c80e5229603a42fb81730a8a128c30981c908aa192a0e4c0e5229601e407481730a8a128c309807f0022211c2fb810700c20964067864b04b200540e4847085430f7424d425b811a3dfa10ece37181a0f2c5fe41c986fa0e82072c21d04b2018412d82a101ca072403f8011019d0de633a8d811e310a8610e825700f217d42fc83791df60a821bcc21d04b60cbc03c817301d2458c2a284a884b7452c12d85f90bea01e410e8257027e4cb433082a102e615148a443419f82064482342a1808a3cc405e807e84b7087412c807900c203940b4807f0022452c9c59576843b01e422a821d073e01e422a82cf04b6) (ReplayFast.packedGroup 6 0x154c33f8589123a55246af8e250c42358a48ed17d1ab516262c08675123a552493f8588923b19fc34e87f90f5645f46a894091ad5162633f869d0ff21eac3fb86d30fe21e0c0c4891d1242249469a89231a7a0ffc3ae86410c8a16942c491829243160409085a503b206b4049917b08cd247648e89211a5a169432085a10c8a06dc7a791838c4a47428bec67f02424ddc8bdc3c10f2d354e9158d52a2f30f0408483dca2df2f541af8b52a2bb04bc1e093ed17ad45661ae92fca2a34bec507512b860a44aa8a6c35f016945261ac8a76933327bc4cc411d824a04744ac42e584ce0b925ebc3591eb12ace61d9469184d2ac65de87c517751f3e9f683c10b7219fc55887cf156649b45eb8bd111562f4a559cab50f8a2aca558c5b9156249b4a7b8bd095632acca7a8ab094bf297c55d822d161d45165ea8bd1112e2f4a55bc22f062a2ad46d58ab6a27b256c033512d9a0e1f1466a4f299e52447c626512b860e2eda873d4f51411403e8078bd8863712b433f831a9ecf439c1ac912b17cd21168a085b912ca140611383c104f50c6e2de8245082217cc18d85008c473d9c42286228077034401d4ebf8b863afa425c2c310951ffe29687fe85130344144401d8426007246acb6711a91cb62e5872c85fb0b1417e44598aea11627ecc0272a512d9e2e28fd891c70aa490d82a68f1b1a0c471418d855e0632384c0590e11080606c820082fb06ec0be403b80761e32563c45d158d007600a801c865312d4194472b81b21caa15bc0ed2b55083e15b820e96c72d8c5b3512b8b724fb49e094f50e4a0f041138bf704f709eca7992d6a24f270c4ea90cb13b12e8e9c380b496e3300c5e88ba32196301a5b1d51d16c614c45b84a2d945a14b42938a2aa24b0d5c4d251138e4a193c9ca510f8c2e178a6e6c45b1b993656029840289b3483c0f587f6876b19bc1da84d91b2944261e883cd199944161139140a207304c1a98ce6a1ff0d541af8bc8a1fb15640fb857d216106ae35a866f01fe06aa14fc29f162a0d545de429f86be0a7a74cce9928be513287dd0b528ed439e8938c0ca1c3437c8e68bdea1bf0d44a0350d19d6232b41a98bd8a19f35446d58d46a19b18844cf50cb8c4246d2862cc7329520c2285fc0b517b64dec62150b78126119a85ac1212276307a858cee123c6069a0c2c1852ab93ca679480b4a04f15349a5934d20160f7c22d49c1a04e27044d150ad950a14b45404a3fa2d628fa4e0c355138142a61b08992935f0d844d750a586c2511a84fc52d0a46306280bc361202e26926fbc98706ae29e24fdc36106a627ea6ebcdd70a4637da709c6211c254266887836125d5284620f956b0b864ac463945f98bf24ff45084f0d87da526a172c2af05c9199e33686670efe3c3284acc27210f14b46065085a3522f6a83bc35306b232ba148c35306b232b20f8c1f105212b669c28ad8a0d30d7c1aa8bc2a0bf4abc916844e9c1338244da8357168938261b1835513f937866f0852d1c1141661b0835f1309415e82b898506be261a82bc36106c62962829c363169941468fd9378a09b41341aa835316154136593835f173935066a0836719b540ce09e81b0a06332542968c889fc33f84816cbc306aa2c6a0fcc0c3018207e41c48970a05300f415e955f161d409e1b183571619407e2a9934aa0330f4c6a04c738d2631ca80bc35f285d24beaa3892e9d973b2c15150159f722c7206fc0df05493f3e7e784a2a017373499d50039f4e3fda7ffc5c328dd3fde59083551791254e58089529feb2ccc1aa8c629f9b26e47e6836313a93fc653d836113193fbe294852f1b8d02b634d80ac9fc30d4c1af8b4294d729ac1af8a869fbf0e7c1d081ef10f9057e0af816507413f661f294829dfb4e9477e4fd1809a01440d64fcf81c60a92528c36114a1142e25f850a9e630f9c7984fcd86be26e27dec4c10acd2c7658e835517893ee61af835316893e9e1af90529f4b4d9c2c290769f1f1a843f8878b0e9a437c18b4f7f86a62a82405d4a5087a202a7b9d4d7187d164e2f285e90cd2164a7b8c61915813dae1f685e50bd219a435a855309c13d8e06680c105f52aae5558a8c9dfb3bf412e4f5b858603bc17d4ae58186129a56bcae515ad3cc62e183f91b11096612c86389e13129c076939f24724e7c8c184a6902b12e458088149b5314b42918da89e0f0fb4a3b4cb584ba32d4a324efd85860a8a09bc1370d2e152425f843d0a2d28ee7878a3b06a6148c67c4cdf99ba149c66f46338d2a18cc12c85fc9ba7553c5ea4a3b9ba6149c6e547d58faa353c2918d44945b28ec516450b8d2e142a765d30905493b0e1b283952a8907f60fe84a2839319ac0e44ae98cd62ba20e4c66303912ba6a5d85e2900352c45744335ab32200459b41c9866e072419a4a898a7e2a2275fc5c51d950cb6161832c83930724a984eb186a20d645e14e9986b25132736c5710d6d0006323849d00020e8a726c33d27b52e465c883551a2938de25d8e989b9b12d42b98df101f615b252ecdcd06a60d7c52e4dcd94f20d5452c4d9b955e0d4c5484d8f809e06b26c4c6750972258a6c2c49d019d35f699b88069aaf0f048b54d4b8ace1acc3374ad9a9c2373256bcad70a4e2b626a4c3591a630d445de4d29807a522a691c615055113a686089a887c715fc27484e309c20f8c58044e98afe)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x19fc34f87ef22721fc43e387b10a8a07dc2be84990b6616144398f670b6a36d49f78d7e8b6b19fc34f87f10f621a64a68440d85e6044c8c7889485e7207c179811303c2151441b8a09081a403c2da885f0a5e1a6ca8d45b59422426448e867f0d3e1fdc3dd85b4923b186434d834512ce4f2c7f8440d906e19fc20648238da64e0240fc1e10afa07dc08985451925001e9bb83cd000d1f3e34f870f8c423cf2179c1e102263a3c09741e185e626a417981e10226463c6c6852d16a90bce17981e102261f3c1ae835922b2208c298852d0e1e20dc40f89cf175e046c2d6481f8b9e22523e7c2f303c2044c8a885310a5a217c41b87cf131a403a3e7c2f303c2454429688370a3a19fc9bb83c126950bce0f08113231e0bcc1ac8351177a14b45e042f383c2044c8c788d30cfe0bcc34f85b90fe21ec43e7852d193634da3e7cbd320122ad20f0d029103e1f3c89a87f90f561fc43c5878302260a0c34d835d06b24564504885b068a217c2d281e121e214fc41b83cb1fe6119c2678037012e12c494e48958a7e19fc9a583c106b24ddc7ac481f903e1f3c1ac8924903f55243e783590226463c34d8345123a22544e4881f17f9272633f87c51d61247634d8345231e44d43f887c70f6219fc7b388958a9243c23e7d0290cfe1a743fc87ab0fe21e2c3c1891d05061f3c504889510be45444e288370796135c2d085a508ce064ca4b49c58c323dda44ac895022526362b98d6e924700bc3b7491d8f9e234e30c952c912b1a6c42dc5492a351f3e089867f10b61f3c80788370f8a28223e7d0d10cfe1a743f887b10f9d216e089918f0cfe1a742fc87f112ca1ec41e0901f11291f565bc852316fd0c6e6ed85231bf50916122852f0a523022122cbe90a462f9a089c98d0636044c122885b0faa216c33f869f0fde44e455b85230a5e2fa424c8ab31841216e55888d317d63c1c42d48d38a6214a460c44d3997614a466e43c99b46149c6d0431b848a342c08982452a920c6c5ad90cb28790c6e122811315820f2418d898d2a9224740fb8617174e234c0848119023e256449184ad21d2134a491cc2121963092311c67f0d3e1fbc89c8f290c4642fa48ecc132196305a18dc3c91582044c122891d131a2d4c34d831b068a248a18dc9c90cfe1a7c3f8878b138a2fe45ea831a938b0d744e58701138927261ae89c8923b0f24560867f048a1a7c3f8878b131a24745b8948d295e3634380942c96e319fc34d90fd02121a7c3f8878b291a36ac6c6491d848a044c56083c9131a552433f869f0fe21e2c34d8b71123a2f7c8658c2517ea1c0460b4bdf98422f7c609491d8c32234c87e8119023e24725efc70117e12f56714916a945728ac518841114390c6e33f869f0fde1e543fb87bb17ee2fe45f2831b17fd2d4e1ae91269583091408983c90fab1f5468543c9931a09141e489258cfe0d4486f886317810f264c68113048a55241ae867f0d3e1fbc89c89cd139651a44ec4113848a24941e483590226306c2918c0c822719fc34f87f10f8e1ec42dc937722864bfc1e08041044e2b042918c9b17f2044c13d948c958319fc34f87ef22722ade604852917ce2ac424c8c1315674dec7874ab1a13e30242938c0a942f3fbc65e481f8cfe02b43928d308793249412283c9131a3d6433f869f0fe21f1c2dc896522824bfc02081138cfe1a7c3f8878b0fde0d7441b881f0226272a1e4ca1721a1044e25683c91b56044c3644a17924a19fc122869f0fe20d648a0822712ca0f043e385b906a240a413d8ab0931b0d64122486390c64ee2492c245124a342c28e867f0d3e1fbc89c8121143e0f741e09377131924961228925143e342a492c2451a1619fc34f87ef227224944c6c3591566306a492c1210cfe45ec4b2485b86ba456429389ca8b6b216c1b085b517bd248e2ac90f0924316e48e1489b87824f12122c2451331225642f90e70bf1216e4c68a172982284a422c315278116d653d94c117b516260fb857d035a028c5d388950a9e4fd41ee4245848a19fc34f87f10f1616243ea884510b653ecaa4889b0afa07dc0d381ad0faa53ec81491e301261e0c33f869b0c322e9c05089210b6a349ca9a8d348b6b1e2c256916b0b6a4362490c6f7200916d62da912b0fcd226e33f869f0fee1b4c3f8878b0e9a04246d58ff91a4e2f546aa83cb06be455469a8b53044e44f242dc57d03ee1a6c2ac90b1021236ac6e94845aa4e1f562be81f70242153c44d81a707ba478c1fc94852aa9162633f869f0fe209140fb8a1f0b121f54422885b174e40a242dd4fb0f16216c4904845848a15f40fb8a1f0b121f540d391e30d36156477047d58cfe1a7c3f887c70f161ec408490cf1b5616e49f693c107a634d4280916e8b13091450f8d470cfe1a7c3f887b127821e2c55b8bd2848b21142c487d52052549c6e986190cfe1a743f8878b22d612b41e093e1124612b45ed912b0489248e30c93e1060a0d4c1228cae923b256456048458b12211448e49219a8e354469587011a71216e3c587b11242444c42d49219a6653d4692491d8cfe1f5434e87f11a8a353c6ad84ad0b723a1465548458cfe162448e87d520521a743f887c7108a029c6a38d51095a446a48ec5890faa434433f869d0fe21e2c3d893c1228a0c541a98ca70d3a1fc43c587c51b5634d22c4c5891d3e44c22c4c1212676) (ReplayFast.packedGroup 6 0x42924d3c81d115318443398e6c903b388440e88a9134e0d8449389da934f26fc80b89278ce6249a454c81d0b2622a44cbc9df174922a6454881d06c22ea405a84710a5a1a8c3fb86d30c325684a128bac915320744f489e30a5a1a8c23887f70c321b4cad0942513cd2076585836117d62c2c1b0881d0ce60d7c45489b7124f186473648a9961619fc34f83610fee1eeca60835313fa2c2c1a9835f06c2170ca9089a6907707fc479481d8cfe2c2c40e83610b261a7c3fb87bb14664e3c5868b54903b2c2c33f869f06c20c143f7875512fe1fe43d587f70da63b741c5883b103a249c4cb483b961619fc34f8361060a1fbc3aa897f0ff21eac3fb86d30f763b741c5835f1076530445485c3284a54843c08927136120ee523883b124d22a652288a9124d2dfe1e58bf8961b1864a124b0b816a37dc5848b0b13a2509430c89c096170d5c1b18bc5284a186458649df86c2277a4edc3631615249e29681128b7b0d841a989da875f12241d745938b7a164c1f6851d269516f62c983ed0b7a186449386690b8a171c1f78b7f181521661b0899a8b7b164c1f68f0d08e2415c42c86b5294a2ffc2a984e109564f447dc85bd269d26e6a178b0a90b3164ca12867307da179c334866310b23c3482b8c0905aa19fc34e87f70da62ffc1af89b89817154c5a849b98c8a26e2604c5530bea3b8c0b084e497ff02d47e68b091639265e4cb8a8497f31a8c3fc87ab0fee1de43f887830c46168421d8467036e01ac1b0876e97d70d4c4c5499786c2265a2c9c593094218447bb49ad97be26b22c9c5790f36164c2bc93b28b273f342a78beb07da164a5f5c63f094a03bc071954d17d33c6c4e049af935e50d25f2c36306c22c625efc36306c22c4a1cbc3971d692b0e35e8ac3082207c25ebc1d1019d2f565848b3497a72f4c8298a0497a70d541ab89bc97930f4c5be4b9b92b208945cd421f843e2564063825c975f023c04580bd018e3aaa5bfc08f01c108268df91f104112dde29f932896e3459441a428f85b60a3a2e6c2190b992da66818ce90a3e33da49bc93707452a865848cfe953f2a8455188ab153d2d564c98a312982277a238c47106aa44925a9cc97190e32443ff8c7c969f44b46724b09a792508ca60486b85d221aa579cb091b612bae95f8dd8949b381452681df1ad12b5e56b8af315d6147c5714b098a3e36b257fc2db0f912bbe7d2944480c72724031497992f236fa51bcb771b4a025451b4ac19f463f4c7d04ab787960f445124ab59ab2148c6a6436799be148c2968cec82570d9c7c2812a95670f4c88c8c9a86d30da41b7836d19490da662a836918d12a2625e943a941328246ef8ddc86cf34146b1836719291af65448e9a879f1a1435e83cf10112a26636836f1a5e32a2524cd932b5e3d82504cdeb1f76379a070c0e1054527264e48a091bb129067598c6b06d20db462b49a993523792504c3cb07a236ca4e4c3cd07a23692235c56908d615ba4d4c3d31b75266630f8e12850f0a1c83d497987a637a24bad4930d3d24ce022915a87770eec28b492d879a0f445b446eda5721bb2492c0c107111d1e8948747215d1dfe161877e906b20d4abd4539a05e14e4015491d804e1002459cf9720aa3f2c9509036912b41b484682651f0d0cd619a896090e748449b583a28beb17d44998f5504ce41922fad07f0bea416a431c05308010cd6416833490032bbc56e880115fd11ae235845a8e8f181c897472781b20abc17187470dbe1c9cac44835906a3d3242fd1f316111f6631087d890b7188430f8dfc906f1e7c3c447238c3e1c8a0adc15b11c920c6978897887f33a0c32040cb8d2e151409f80ca824b0fe409287968b1304842c447cfa6b615ec4b144f78cfa19e4a7e43af80be0ebc27b90108d2709a438446238a6216948b891368ba70fcc52493230236048c4ac4007800e174c5cf835318a1174e1ac85b586a22e72280c08b21ad12562a983ed0bce19a4272440d8f621e2c2e982338ca613520f0c52d0b49001e003920c830b20c444f41138c8216942d086451e9e0acc0db91d0800f40a400385b50cfe078434f87ef22721032003c1e1000e0d6405385830226140454486730c3616d471b84bb125a08cc3e781f7030a2e9c3118693092a25d452047cf8cfe0d641a88bbd17922f0429688628b6b07842da87ce903f023c04582a68f9f40a4280c00703c2342c33f90d10d3e1fc43e387b105e507860f0867f0a021a7a2bfc53f09663a4a280d0e10e1e32da179c5b926ee14049e041e1a0520784aa4899883c3001c24982f30226001c0f081130cfe1a6c8a8900f106e14b4392885b10bd0bce089800703c214fc25992ab0afe13841e084930cfe4544807885f0a6225920f0ce371b8a22cc03382270cfe1a7c3f887b127824342003c2f3000e19fca1e87cf16b5001e17989a903c20bcc08985450cfe07dc2be85b30b0a001c34f87ef227221cca1e4007893255248c7867f169e001c8c645f18b7a18b42f8440d86b23e549bd8f8a85e70bcc206867f0d3e1fbc89c8cb726f64382206c40d05e616d6aa48d0a881b044c0f082f30cfe1a7c3f8881f081a35241ac867f0d3e1fbc89c85b5180e4dec60145b58cfe1a7c3f791390fe21ec434c85b526f630da40fc7b1231e4572206c2f303c2044c206881f106e282433f869f0fe21ec434c8bd6903f)) (q (ReplayFast.packedGroup 6 0x19e490787f106aa1ec442d8bbc9157025490787f10f6219e4a8f885b113f027c589485b91560f4c15085da816702cc04a880b14ea212e90787f10f6229ac409835f150229fc34c80b490271ec45318a5914ca06161e9818489a7194c44f40b38166212c2a784d310260d7ca3048138a9e134c409484b81660254a2e8b2510b6212c9ec943f07a6539a42dcb3516da2de433f83d32705212e3da87f7103b1a7c1af8f228f331ec41af87990bb5204e8ff89bc816702cc405cbe9081b153c26940b3812a483c3f887b10cf21034834835f27b21e6440583d3093202cc601480b8cf212640598c128f331e64a5f8bf68f33538c564440d881a466490787f10f321ec433c84990ab2015c1b2920705aa4ee45ba8b2116d61f2e11787c987a6176a3ccc7b10f321a745af852f27c91e6658a8b61045e24b42ed469d87a6389c2ed822f16211036206920f0fe21ec427a835f0c934f641b189af07a6271a206d20f0fe21ec48c489af081a11ce23986490bb5103690787f10f062f7c1e9840d032e119a2d3c5310b41134e09088e909a6307a072c2a101ca14b4856835f14c90396150822d045e0392120c69b0481134e06e81612add12567668edf04ca392a235cefb0d6d0e6600a825e86fb02d41178afa86eb0d4c269852320f90cce9dd84b512c50906661835f16c507f64898fbc81d7050c3e54095812a03ac46990288357047c6c7411d9b4e45ac6d740f9896614fc5a840eb9dba025604a81fd01d603e42e194a518f2509434a95210d6a1e6412085a7023a02340459278823b0f8433988d90356230a08dc33d24bd03e60fe80f91e0e03aa07ec669023a40aa07cc0eb11a603f404a80eb03fa1d7c08d837b066603e44db433383ea0cf42a4899300fa0bec1d2411b86ea276c16a80f9103903f6aa480eb90b607f4075880b01fa18645f440fd9e1a0fb424a85e70246046c4ac80bd094d03ae04a80eb03fa0ccc1cc839501fa204c16a880b06fa11ac3e4869c88d71844aa581c90cd2171496c859b08d50cce04a833d17d218644c782a281d707f47b580950666170ca90949d067a0e84075839e8667202c04a8333109626444edc33d1b0646c40de43338666216e2e1952117d10cce04a81fd067a0ccc42582d517d2186442d88130d3b1a743fb86d313a7191471049b18c4e295a42dc33d1b0604fc8d894a32ae6097418785e7018e230a425d2d501290cce308954b2ad232d4199480b83fa409c0fe80950932212c34a880a909726c416a809503fa274c24c82230f93204c71087c91e4e2824291885a81d703ac42582fa93a72fa430c942513620bc416a89d30732276c33c867b14a6310a4edc69d0fee3c9c71086d311e6190c30f872306ae34524e9ce4d0129088e19e81ff01f907f60fe82232a9244824e6d00b26764d2c1d98dcc82f30cf409081f5134203740bc49a18b02512a499d22101692076801905129da164e40e80b4884b164c05a40ff81fe10920bbc1ff027e26842a2893302ed088e0fe8be90c320bbc17485e925de088c15349c182f205bc09f855e8b4f0c342d3498fa4265484ab5928f066507f604a898f03f926e62a7900a83fb269c0fe83a4936f204c34e87f70da626164c29002839307242f149b1812a269e19e93d2934307fc2a28367827e05ca07cc36706aa03e24c9c1f5067a251a4c8ca2d06ae0d9a4c7c33d012926267fe938086d731f44798c80812b0254469836b20991a961a98cd486d71a941b54985930a0d4c1af8fb92b422d1a4c2c0b52b422c721b5ca5d0d4a0daa411c35306cd1a96469809486d70dac1af836b104619fc801869f243a1a943fb4851a7024142411c673012a18449b8481d86be48721b5c67f06d6207434f87f70f761b4c30c80b5284a208c62685f1187d208e5849381188520761b5867f016a1a7c3fb90030d4b208c82845f596260d545dd4593982623cc60b436ba93a001c1b5897724c656621b5d49d016a36443fb9051163a1eec2f8425b90a22c6204ac593012a265c12d85f5012a164c8548edd103a0dac58f898904b617d404a949d0b261a6c352920f0fee0d843dd8a330be228c2352c6110ce639b46c545f5903a164c3088edd0ce61a6c1b58b1f131239b4661425b903a164c04a95691dba0dac58f86a504b6527476e85f51325096e1b0825a8beb0bc44c2436b8b2602544d7425b903a164c04a95691dba2a0412d89ae812b207476e80950bea0dac297898f163e27744c4c49d25de526a1b5c5f5012a2074a4e956904be3b744c782f1163e1a941b0836b1311263e2fa8095202d17d604a881d0bea14bc2968ba109322ea22fac095103a29dcab48edd1372096e58f86a5131d02562fa867f1dba164c40e949d2ad2097c12d89a7012a1a743f8878313822c7c04986a5131e29fca9a8a7c931f0bc4a4e898584be0daa2fac25b1dba207424e949b25de2c7c4e04095a93a1a6c2968cc3139a2fec5428c29093a526c12592ef163e3edc04a8b1884b7269c33f881d2ad2527476e838b04b61a743f887f70f061eec1b089b113420d7c2fa8991131e26141e590b7163d17d612f89b705e22c7c423836b86d617d40b589d2936f4d3c2f88fb893430d845258a23134228a41af8b7e936319fc34e83610fee1eeca4e849d29364bbc58f835f269e41647dc85f11379096e297852d04b61274a4d92ef163e) (ReplayFast.packedGroup 6 0x173c24880ad27de311c1b08f2a91573c9c9078be90fee212c30d81eb1156186c3e048ab915627524c7d20f0fee1b4c9c08b48850b483c3f887b106be02d42dc93c11fee19e431082849317123c0564987a2863d0c33f903086d70dac63f434f86ca0d3a425c84b06c2212c4bb822706ae2e8c33f8b9c9097261c4bb82271095261e4df867f12ee089c5d1478da2721d543c644d587a613524bbc09f1db925865218361184d24b66188c170ffe301a111c54f1dae04ba0bbc22302ee4f4a0bdc17b0529096e5a0825a8f4f19c4544450b804e142a3b1c6750f4d0de633883788ae31a0c3b141998ae20662492cf6312dd212e425869f0fe21ec4480d3c11e4d212e33f85bc8ea727ec7904473816637da22bc357130d02ce1b08bea813f02cc04a8457013e212c23989511b3208bc1a989331a0a39bc8c78cf888e7027c22b80b3114211ca2c4ce0b0ffe379a04fc84b0ea602542c4809e8ea7115c0598d99109611cc22b80b32aa608bc1a98ceb0ca30f4c0c285db0fe21ee434f87530ca20c5c4f08109012655ba450d55306a634143ff8cea9097115c05984f786c2134e1a98a0488e7115c059809512a1115e0598095241e1fc43d884d309ee212c23984571202483c3fb86d30fe21ec44139381241208bc2ed8ce3078204243cb44579142483c3f887b11556115c41389249143483c3f887b106a62a8c8478cfe88e748dc90787f70da60d4c2394457aa26483c3fc87ab0fee1de43f887830f62115c1a98aab198e08bca6d85da9097134c04f80951096162687d85889097134c0fd84f7241e1fc43d880b3109622840c289009143228456f88f315c122861a9822f27823392425c4d303f613dc059809506a634244798d06904f483c3f88679030a0d4c54f900919c9202e7238eed04d23b2227bc4d31096027a269d20f0ff21eac3fb86d30fe21ec4059838b012a13dc26988a113f60d841a98f331c424a2c4c5822f0bb6338c1e08109104e044c2938b7713ed134e04f80b3101635ec269480b901602ca480c901124b0d4c1178913a7823352480d20f0fee1b4c569938115a122ae33c899d201229520c2c7b1030913de27b920f0fee1b4c059809503fe22843d685851ea20d941d182d513a522864fd84d389a60d4c3a0c36113e5134e90787f10f620d841a98f2d13161d041e984d290b708bcac244f789ee027a405c09513f513de178861503fe202c98141798cfe3222059c179013e025461d8c0710b602cc61887ff182e062446088c50716463c27b8c250d3e149c3fb87f90da61eac6bd8113189902ce42d8179012a301c05a8c3b143e305c1e9880d26ee14740598f2290b705e43ccc9d906ae2f32206c0c3081915365788ad10ffe2b7a206c925074505e60bc809f241e1fdc369840d10b6153405a87991142483c3f887b127da0f043fb86d329ea4e04a3b8bf08f33483c3fb86d30f3222869c08c028a9b216c04f8179081a483c3f887b103f622ac45080b527da53d447983c117e215349a548ab813e05e420681fb10b617d460148a183f6483c3f887b1016a1a64212489fa9ea1a645f3485b813e05e4206884b85e218548ab880b86ca4b341c1440da41e1fdc36980b51016103405a480ba41e202c3fb4813978a0d5c4e84799a7021e62405c6150f830bc496687c08f3330b43ff8c12881b4e047104179813e05e42064649867a0cd20bcc095241e1fdc36981790c9230dc34ed38101691926178811a8beb23cc05a449b867a3bea239d3811a0d1036206920f0fde44e404a8bab184e11cc0bc918f1786373c60d4473812a1034613809f114a228490787f90f561fdc369838b212a05e40c48473022630da239d20f0fde44e4178897722ae0d949018f51240a16144f88c1a881b027c04a8179081a30dc41d80b4881b15f40fd8977260625841b292031202015a0bcc0951e41027e04f905081670cf4474409f893602cc23985f506be027c5f4840d06be483c3fc87ab0fee1de43f887830f621924534845702f22982324cbe906be483c3f887b106a608bc2ed83cd02f22ce2206c40d06be26b482c835f241e1fc43d8822f19c6176c1b0810907820f346ba89aa8beb11cc059920f0fe21ec424d85f50c921e6434e8a7e8f332fa490787f90f561fdc3bc87f10f061ec43cc8a8508ae05e453e4799a41e1fc43d8869da78602d2324c80b08e517d690787f90f561fdc3bc87f10f061ec4589880b1632115c5888be902f3154c0bc44579d9e115a239c0b3241e1fc424d809508e60d7c409835f241e1fc43d88353045e176c59e83d3167511ce90787f10f6219e432484730bea29fc42d8a808beb483c3f883550f624f645de83d30be911ce3248473241e1fc4425822d0ebe1e62324c473241e1fc43d8867916262c5452c869d0ebe216a239d20f0fe21ec482b864906be0d842394649a41e1fc43248b13162a268c44f87ff17c919263d88648913f483c3f8878b0f622c4c58a88970d3a088c58b449b812a466404a9068816729748288095016619e47f0835f288202d2059c89f012a02cc7f0920f0fe21e0c24d8be888af14c42d083cd29ea161c2308457086d126e2c0918f024226840fa809301ba069c8f181710aa6126c0564409845e2c82059c0b3012a22aca2e8913287e539c3ff840892272e1c5b687ff16f122ae04a80b31fc222ac1af85f506be))) (q (q (ReplayFast.packedGroup 6 0x24fe14683968edf39f435b454d8b7215321f5c673191d02f63b78091017a4efc41692d707d612a23b7c1f50edd08ce2ec87910465144e06b8c8289e313c428944158b0e24fc4cf4175a8560262002c4a30836426a001c48b0bda00140ba800b0006496c20a4943810e4ad2499c959290524b611d89239d9a2476539891d2596518c591491d95ee4b2c5c448179376205a46ec685063e545c8c948db844e027a450c8a1166d1bce1b786f291ab0d0c19a43f78d2a170c5b38fff29060fdca38894304d9234688780949143399c1a2489f846e08d4015489195e6369203bc0d700ed0efe22d83b3077e3d2a06fc0df2605223e7a585c508b5098e157826312890636102818d04c65702120c24115762f641158b5690f32dcca1b8c0c90db015402788e290c30d641178abe909716245f6438d90960e4c1c69048909741141c790ba906b4c74233483387a63a5a413c6171f591fa633987e8904b04848bf45198b6e17ca060c0cd018113c627885188183030417f4823911e2a4a40ece3910692056009891c90174d0c27247e98c2e44fa3ebc05900be3df22f3c5e7097221e204dc3f107c2026c46147d38fd2069207ec3ed01fa17823e2c5e70f891dbe5b388610edd163e560858f085e30e23e2c61911c503ae33986690b8a03aa3b7d56b005608dc46a40eb8d2e2364075802a8137050c212809b04b9179e30c85c7046a179a25cc6690dfe12e206fc0df1d951c962ba8824884b1a5c21247118af2153c40a84b907ce13820bbc1ff0a8a23a40bb44198832171ca37441996ce2c0420c46ed896a19d4a29946c8d0f161c328c5a12682424a111ca4f044630ea1f2c3e507ee2362317c6271c2d088e0878dda82ef088c0bb4589845e08b4588454d9d2e2344304446b816a08bc23544098a9a1024538454d845a08c4546446b816a08c45374425861e55e21e4c3d117ed0e967018bcb06c2280a1c4c38916460d545e5438986be2d2a1b5cd7d133d0d362568687279d0ca62c3871e85a74a1c28d8480850b30bc7468c1484fb370c1e98dec848f36a41e442418b9e297a0fcd063016907b6047808b0549069e09f84bb03610606046808f01164edc153411f87a20f3469940238022008c200957e81cb41dc84240b780ca001a04ec16b02ca2e9a033cd0f06aa2e32032c1eb00ca019c4ae81eb03ea019c0f58a1f013a019c8c781ea813b019c0328c4700ca027405b859320a20a1483986210fad02de0f580650b06019c09081a7179e312425a832909ce14741e089650b2502b61168a5c80cf07ac0fa8066813b483c351869f0cfe264a033c1eb00ca02dc05385830352186c033920306d6236a033c1eb00ca02dc0538283015a11741c581890b9e039428e82cb00ce411c7e090db036a034c376809c80cf029c2c181a9174e186c0a5806705de0ba48a388910a2a07444aa406791b6019c10a92ec81cb029c5d382830716062407290f1208e436c7e08163036a1dbc0178f8281cb05840b29055220e3f2c7cb81b5124502de123811f0b26400c05b836524ee414205bc0ad023e400c2c9869b030203943f8920f103a02da072c5cf0f6203949e041818b721a8c7a187d70c4250ca08fc1eb05a6019430981810b062f3c056811f0b9e08ec43481f90922090403f8a5d0d6e07b41ca8efa83db0e940b2880a8303019430980ad05a6033413e8180830708bc05a418183d60e840d7838b03124dc471b81ed03060b2c0a5816102be3a8c7488eb71c8e3c04772834d03021c4461542d380ca184c434897110da0e24169864a86d70e54235411f823e0292165c8231561091e0fa81ea815b07ac03280ad048e07ec2c180a7035207449df883311b6481c16588dc848f07ec5d386bf191e059477d40ad815a0dac1af8353048d0dae05681eb03f601942e78f23016a212c2124247968e263c5a640ad8926019604f822703d602b428e854d00ca091c0f59143231e3122123c64d0d3e1fc467191792b0901962a680ad00ca0d4c754809f044e091c2dc88270b11091e7ae898680cb1534056809f044e091c0f5851d03f60d4c032865106d619fc8a185b919a901960f5862f228616e46f380651bc518be33c81788a9b027c1138f23174508f67e8823c815b027c11386a30fe21ec49e0854d06a6176c3178cd5078207ac2e783cd28ee02b2317c09f044e173c35187f10a9a3d0c32683530f624f045a745bb80523fea2a6c09f09bf089c35187f10f620c869e080b484931fe43d587f70da61fc43c193010225091e2e782471af62672123c63f03d626ac178809f22ae089c1b284df1142173c33c920f07063d443f887ef091a1ec43a687552782153405a8b53060a365c8aa941d2286176c4bf83210492091c01f80f30b7618bc3e987070d8e20bc4ab87c51295137e4d582f103d6455c1b2809f044e173c2be81fb1fa2388c24c8093015a1c9444f87f12792137c640489f8f624f0449947258cf2483c02b87f10a3a1ec44d083530e4916262c48dbc8e4b02d444f872517ed2286450892c9357173c4ce49a18cf2173c5a7910926ed267611d809e9327325481885310a4e31ec9558c8c932344042f6908c83d707ac76e441786c2105a455c4f70f3107ae45581eb09ed262e1b089ec915707ac3cc484b8e4a262a0f5cf2717d2483c3fb884b0c3607ac71088ab241e1fc43d88f271096) (ReplayFast.packedGroup 6 0x2a8462d44419782019419b4425845e2a8a1a4c331069110267ba8bc087b30bc47e7434997820cde1ac8caa86630d0c20286a8865f532c321432d9c960bf678984311e150afe9918094856b11744bb42a791b64f0214ac1fb0be9094e16491b90545093e0108011118d08e6aa48edc843f550c2f14215818e18f20fed0c9212e408482791010c063e420e4c801159506e63398e8a83332cb453b8a5b04622a5a0bdd43315f22e2c1158c3a8287247476041418c42153209cc0e308fd006e00d8673027230b487f8e6d0c322c8209cc143182614b400d8141012a400c35187f10f8e22dc11a82370c3202d471085771fb231345058c21027216147b681fd08a24d9c9f08c3e8273050c609852d22e61a8a085c5752621006e09c8c3702f630840a18c130a4621543f8878b033230b49ae80b706321fe43d587ef0f2a19f425688b513aa042c626858728f225047da84fd09fe0afc24581bf003504e60a18c1302f630842918c3710aa1fc43c592b7180619f409c4199986e05ec61081431826148c42a87f10f1606647d98bf0833305ec61081431826148c61b88550fe21e2c95b848f180505ee61b817b185a43840328177867a05da0bdc143182614b461b87ff0d46300c3f887c702f606641e080b50b72400c13d8e208333050c609852d101a30da0bdc143182614b426f8c3682873884626920f0ff21eac0bd8143185a149ca04417ba31e30820a1c57902f6050c61b81991bfe44cc41283c1037505ee0bd81b903920664a7f8f0705763f320ccc1b90a3a06649e341c9837230dc03281c9025e0f04626867903774ddc05a417b837230fc0dd8143186e01940bd81c9a9fe1d7c79f41bb8af2050445b81bb012a072409783e712a608d45ad41c9837222dca7f8f0707da179c7e641bb987e15e461b82950782209489941b98282313433c8143186e438404f91050169050e0a08095116e38840a18b5b046a08dc38841438282025445b8ff703f615e47e882350e2105067108c4d241e1fc43e387b10cf202d40a08c3727820bcc204414187d6400a09cc7c70f6202d41798ff682671884a3d40f7942e123c56c40eb81b2491401988048137255c57e4081a7c250945ee805524e501f621f8bdc80f75654734400b80fa03ac844831900f610b47c180f700163f0409c90aa80fb01ec075807d0102109434b8673009a25647b8914f0472236410c83370a0614345c2844e801703dc03d8f8301d631cc03e808121120c642e7842d042a48fc04d8fc121ca00bc5f7923d1e761b6c36e90b921da475c39082af04a6093c00583d908ba223c957883d114503de09f80eb00f6542c03e8081084a1a5cacf833706623dc44d9830d04720bf4028816e810303ac844831900f613ac216808d011e020404580911f823e0c85590ed206a034415a81392a1604fc099901321ea06e407b8486827347945f7413381d631cc96d40eb80fa01ec275842d042603ac2f5841f218a0c643eb8139011a023c04580911f823e0c85590ed21d640d406890dd09061dcc3b891670266404c19790db03761c2a09cc67301d6170c03e8213218a01ec6cf90f711863dc42a094591e1240a2075c07d119e4e840638213013646dc9d180eb0bc218641cf902881d701f446791b70cd64c8203ec07b00fa526caa5949d0c220fc4075814102723e7c0e48143043d04e60a080eb00fa552ca4e949b00f604e4476832b1d4d04e609c80eb0d4e2b3c04a807d293a3104aa5866900f619cc19682a7018e25ec31e862d19410a9e03e949d2a960504a4d83f1054d05061a4807b01d601f4aa585c7293a097c476866b05e221a49c482ed093a526c1f886630ce6033c753814117350d2603d80eb00fa552c2e3949d04be3e7c3538344827301f403d8acf293652741f880950d4e03acaa585c7130625641a4825f1f3e23b422484410cc619a409c888688930bb41a24441930616646c2434980fa526ca4e954b07e22b3c04a86a713060a9e4ac81431d4d03ae03e954b29360fc4a4e8acf012a1a9c432895902723a9a03ecacf012a1a9c1c486a7159e0254075807b2ad65054a90861907820fc446185c318823bf403e82a71fb20382153c09304e20a4c4768b03160e2b5441a948e80fb1864ab588e280f71a9c03e8acf012a0d2403d80eb811e022c06e8619054d0376045808f27561fac440407b80fa2b3c04a86a700f61124220844b02ce05540b094210bc6548435a80dd01d5112603e85e500f615240aa895c81d706b440b407b80f6152403e80eb0bca281c331813911ed03ae353807d159e02540758c73188242241a484410c6a228a075c07d00f611242f294a50b8e03ac12f434980fa526caa5844107e2112ca1083490272256203ec07d129e011c3fd895908923d2a280c3450a011fee03e8349888a152489d8f4b0cd250849ef834880fb112403e45018262436a03ec10718e601f402381070042023c9da86190a023f243fd866b22c2217203ec94f008e25644998f7100fa129c8a7845b259d228e45190f4929f11244a748f7888a23da4aec4452841255e313862115f5253e2a48445004a04e47d5460b81860b1c4a7403f807e4aa43b9877722ce1b94305953e92ab16ac251447f88fe2ca499e43b987724a1c21185651e29252e417916910310f0e07983c283cb00d40f2428595620a124a2c45d0945)) (q (ReplayFast.packedGroup 6 0x505405f40f59fca3f040c48341031e072c0c390348133020c03f80451fca374487286f720d600b400b8011002a026487591630a1e14148b280f9202643c4a52807900b603cc2669249145e422450e86fb040a0f14360409980fe01147f28dd121ca00b40088015108e3f041d483bb208e034c04c90350aca43b4241845f02ea114a04cc083108e3f0403f80150022374487280451fca0eec82380d307521bdc835802d01ea0f0c87881570416404c22e830101320c64373817d273a436c9b5908887871474266842f0d5e3fa415a8a20877705a42a090f107c64c121bdc7710e0e206487881570786404a187cf651f2217b47cd430d86a62da2147c0650ea509b62ba927e8443299c1af8a828113209c04a40838442020c907830c810f03dc3514083810602243f88087061d022633980890ce60d4c232826c8113243430893712549020e3f88083010f1f1c97f837a8107020c04380b481071fc418783530e7e2134044886f0456020a044c3530f0602241b0882a81130fac98088ea810f022418640838106021c147408984420224043860d241d0dee0f38906861f23ec1a988a4861b0c3448d426da6e209b2186c353118909b61ab88208443088445e835312290886338822108ca4dc444542218f0219c49b8928a83d72f441a88bba83bf0d4c1ac8ca4827f0dec2e44123944e34fc0ef8db081bf007c8c780de81c3490c15440df943207ac2fc4049a03e463c29d92ab009225dc06f947d0749037e8c78edc80930fb425983ef0cea4a54347918f003e0fb402483a4809f185417880de809302dc3a9401f803e0c341368049009e2f1c2108697096619d410c90a7125611d407c404f978e19d4a09916480932f1c09f801f061a09b434b84b30cea06c420e85cc803f2f1c00f843d0091007e00f853f231e04fc1368697096619d499484e102461ad440f80e1077608845804049803e2f1c29f813f061a09b4259924f20463bcc1d88b2b160200ac8b286b50ec6013c02490070552224c0b8401f8a7e04fc25992ab0c3615fc94d83f5103e09b434b84b309ba145c1d89165096619d400f87ce861b09b444c898d027e14fc75f426d9eee4eec18686b5165504de12a8e94803f009c00f8025160204dc3b0881507ca0c3c0b2826c861f12fc18780250ca50f96009801f004a0f92136c027002609b42854653837254ca1f2c67307ca17745bd4649816a0d4c484464387e20f8446c8673083e170c12b85388c7b072c067460384263d4a2f3c0c30951179664d865309a916ce1fd8401009e317a18bc36f003108ce11783d3062e1d3c3a887b50465149e1a98cf08a4722b449b4129860a1a243aa879f282e0c8c2f984ab025239ea281c5250ae1102e1b0835313f90c6e125840a85972eac08789e481ef03dc16582450a3a121c28192811399091616580f7143e3b7207bc0f7048a148c7f140f78596091429185270b66285c6ea8c0d01ee1d7c4fd40f78a4603dc18d8c0d03fe32149078305013e1fbc3c6823b06ca23cc9818dd68b670b2c12285230a3a02dc19e88e91e5d09162f28d53059632740fb857d0a3a16cc2c2824506b253ec2f38ab4848b091461285e7893251fca0045e5859632740fb85270a3a23a419e80b7142e37d424c8dd711e60c6a293c527193a149c2918f2e8a4f0b2c4548527016a3c3c4c4801a8a4f0b2c2be88a90f360d4c1af87d5169226245a342cb85961474aab8f330a4e32722f1c35306b232a22f0c5250d0d172e5b385ba86d7147c1b545c785be52ca2ccc36f2929153633f949e81d709a407541e5886a07922a0c0ed12a9095e2e5825688330fcc20c450d8036312a281c487137113fe0198692897b148c72743bb897a0eea0adc16102b50cce33a833289bf099c39344878afa42d4412447f867a43c2224c3430ab623a2204ca9d14f9098e019870d04c502f61a9807c810301f41a9834e80fb0204617919d017a01946138f3300fa552461640bd84b6467403e8649185902068ce807d185a235412d407d816a01f48ce833f185e18fc204407d950a2ea403e8c2f08fe309c5848c2904b6186431f80812b223ffc250408188fe309c03e8c2f17522c2461485c304b618642f083c127921fc43c5919d0102284422480bd1e650206a918c19156245aa03ec25b08fe309c30c848709be2a1427f868d27c2020403e918089ff30a430f847f184e096cab58ba90c7e092c12f86352145137e392825a890f096c23f89c5184d11fe5d4847f18321a2c618834f06de1f6223fd19d00ca210c6174287850e48a2225c3e127c110266188679016a30b420486211861102679e869e81372bf404d8b04869f121c1a4c409066e0d3c1a48d03088233ec22595932a45112e1a783491a06110467d9459078234142e1833721ee112c26288d719da431400e94988883112c220434f954633f42258bc108fe0d3a225c25b2a5632ac32484258812121a1b3c54906cd10266808cff1312341219bc337081234045e0836113f2096c1f5844888130cdcaa48408866f33ec5e0844b0692340c799842502120cdc0fa8ba726e91096682920f0fe21094671444b8896121e1a48d0288ff0d641988caa889733ec65f8cd1079a2f04682920f0fe21ec421285da889318fc250434f866e0d3c2248d00869f340c62d824b04b63cd49c882f10fde0d3c8ab44499a06) (q (ReplayFast.packedGroup 6 0x234c0279303105a12741df9599059a000431e8b80849f19cc13688d3009e4c0c41688a9049e16b41df959909860b34000911d0add093e59b833d166e0d0c339826d1152228425141f98d461fdc3698c43187e07e432041078a4e307207fd10b0b3e4122062c107018a03fc1ba80c506a6041c062824f04ae03fc04387f907d6185c339835f10520a7c59f828120a1095e12780ff020e031433980870ff20d4c12b8cb9199a333c1af8b3b0c32336c140cc3d0501095e06280870fe20d4c12780ff020e1e2c1ac82952a92095a14ac0870fe21e2c1a986730ff21eac3fb86d3052a0a7c66e86192a0e0cdc2d0858719d50a561af81890ce60ad438086cb11ce0a5215ac1890ce62cfc47882958c32044c140d507066d0966675938119c9095e6738cf50e02394a127c0ff020e031404387f10f16095c1a987411e5e257c1e5824e84af03fc08380c5010e1fc43c587f906a63cbc4af8c9d0fd236ac19b8c3d1d79093e797895f22da327207fc0ff17d24eec2b985c3057e08d411380c5010e1fc43a6825681ff160407f95490b860afc11a80c5010e1fc43a6822706a61fdc369824f04af12e42e186730d2a3cc412b866e849f093c4ad890e84af19b4181887109cd041e0838089043f0cf48144107818a021c3f885c306a61e2c15d8f81078203dc08388f522d623ba083c0f70c32170c7c083c10896082c15d8107018a021c3f88353011219cc3c5896309560cf42678ca6820f0d64062c0c5020e0aec10f8257161e0d7478389a284af095c083421f818a041c1ad821f04af0cf4044421f86c63c1c4e14107843e041c00d421f8b8603143089575043e0cca083c0c5020e15e43cd80c50b860afc34a80870fee1b4c320861d229e458c2fd41078c7e12842e180c507e6041c37f86d507d611646c44107818a03fe2e182bf0d2a1bb2062c0c504ae43dc12c869b0abe360423f40c584b21a6c12b90f70abe3604878825721ee1a6c12c855f0c2e170c34a88d1043e0fdc2e583eb046a51c407f832b020e0c940b8930f018a130212bc0870fee1b4c12b86110c3202d4428801a84af021c12c8ab100fa1fc43c58257052a006ca2c85c3043e18cc05a82b528f218741df86d90e5a49cc21f82810e8d0ad6aa48c9c852b1fdc369869c84b3249c828892717d222a400d82952051095e6128f0f182e08ce871916a82ef02d49c08cb6810f021c0bb801f241e463c5e9422b8a62548a105c2371f1202520bbc1770415069e32193e082ef05dc351869f0cf6483c34d8d8b034e3782105d20f196d03fe33980fe8107020c27f41138106044a100c083075d07de041820083e7020c38441cb810625aa0dcc08323a9064604186f4831f020c23e418d810647820c3c0830d89060604186f88177020c05d417d81061bc20bac0830d8d041604187f48207020c3f640dd81061d0a052c0a51ded02262e186730112041412b81032a964f54a528c792a420f8406e88c30986258a081c5c3020a55b487590f7085a17ac0838f8302ea520487690dd0eee1b94081808b18023f02081c10521d610b42f590f702ea520487690dd0ee6459c1f883e10b86095c33988c30206258a0bac5c31e9605d2082c089020a43dc95790ed0bee43dc21685c30b9e110c222843d0d5a3e0ca528f811e964394a9b8fc11e76117ca85894d1249041604490f70b861a542fe86d9255e110c21e86ad294a3e047a58f5b2a6e136c9ee881b172902260448309030102260be861d0b86022487b956d030e43c42238f811e9643947ad953709b64f747e086a3229e1fdc22d86d321da190422f8b6a82070c640788103020a404c8ed9034830f002c07b417d801605f20c0c6d902fb110c07b90f082eb1a54ab682590bf505ce1e9822f0466195432b85d9222a13520b4d0a70301053e25d81b8822b35c46bb40f99ad640646a640f59c620f341e440a98ce21844354833526e21994331954b1e96087c8a792f507fa15d49168df0814b04047384037836e064423c803706b648ea04cc1910dce1c542f7405d81d2020c4238fc100fe1bdc6e8804520d643947f2809921e60174875848906f61bac38c80a521e2055c0b490131e6e411c1a080f309f6034c1db888d03c6478485c828307160aac17b40a587521334217894b0a66404c0a7904680bb0264879807f008a00b46e886f7108e0294054818900b902a68728fe521e213347e080a9029e404c41787050efa471444e9035077243b422f83ab090a114a054d0e51fca43c42668fc1208e0d040db859f0152252422e82b505061abc3cb8a36814b01fc0228fe5002e211c7e0815702d2404c823916309d61514ac587050dd2251443a405d81060264879807f008a3f946e890e50dee41ac01680170022211c7e0916522c601e4275908900ba081405290f102ae05a48098f37208e03ccac592930e0a1ba48e28875078e0452052d06b1f8217ac844818d217243cc28e80a5208e05cc0db859f027a2524506955a814b07cc0a782c71e8d026603f80451fca374487286f720d6005c0098011002a211c07a8099014a43ac8b1850f0a0a45949d480f9202605cc87885eb294a01e407981f303ee422492482ab1986292410286fb045e507a052c6f7108e374403f8013008a03d404c8fe521ca41ac0ba90f102d2029410541758a3a133421783dd08122f9c115822f16c2) (ReplayFast.packedGroup 6 0x76a021c02100f619d46248673016e2b6435087f90f56197c0cb91750b4a16140ec818d18360d841af8a3d16fa010c0b48290831b008433a8c490ce602dc56c86a10fe21e2c6d58109004219d46248673016e2b6435087f90f561acc32e865b0cc2197c8ba85a50b0a161c0ec8d4b044606b4361846f1a1a0d4404f80f880f719d46248673016e2b6435087f10f1606340cb86750ce602dc56c8c490d421fc43c5818d00f633ba0cbc675189219cc05b8ad90d421fbc89c8dc71bb632146e78ce0831b19d4339952322d637ba098c33d02620bbc49d813f2105062e3398efb072a0cf478180b711f1057e0c58ea4828700840a180f708863c620a1c671028600341c44143828603bc04882e9014a033c359865d0cb6197c31c85fd1e3e057c0eb81cf0ad1057e33881ef07423c0c19e82c91dce0d1c0a4cd211a3a188468c41438ce22f8209ec2451e3102e63398671018e3bc2010c021093602e2098c6730ce208ec0a140218ce6052411d813d026202e401086710cea197c0af8ecd123a26740328879031a4e5c2478585054214b4a28418d817e14bc78c415f8a8a15245534149829202e408b80210cbe40cc49d414981720bbc08b81311276165c254413d817204f40328673188904f63388e0c82633bec00680b905ea045c1768021019e04f40d78673047613ac35986750d62197c1ca839b0b2e40cc05f813104563b3474a8f191d763c0c0cc817b0542057c0b683711c7a1dbc72580f301ae0632098c00d0121031e09880b7049902e60a480b9018e0034162908a829302e433883451de2001c09840c7818219c41a2867304763b041208199291205ec1b68ef08183328c06040b98cc202e416282c3200d02e6845800d26c502463398671125900860108091014b19c431a809b96ba3c7a048c675004219cc31a8f1f1412029491e8ecd0172024405b80870fe21ec43e38e87018e02d4117809a818f16dc13886b30d6218b430f860f27da31346e08451078208c4240829317310246048862d0c3e386205cc6351e3e19cc05c81491c1d02e691e8ecd04e219d431a8f1f14120b5435986b1016e021c3f887b10f8e0df49f6869925f20f04063845105821202052c0210c6a3c7c04582d51dce029405c8e1f1c3619e49dc40b98ce602e40a4c9991c2102e633a8a090ce202dc04387f10fee1ec43698699018e052405c832f0a19052630280b7010e1fc43d885d5044e4fb41e087c704f61b3c1af8272818f36e4a598db6817329441b08722814b19cc052862d0c3e386462680b7010e1fc43d892dd1555029633d8673012216dc052887f016e02d41af83191dce0b0c76f926d0411029605a83611c6e26c452a40918c5e3852045c08f0122031c7738f170c6e3c7c3038648804319cc0068021011e022c8538ecd1dce398c145821510f6220c43b862d1e3d00860cb80210cb6198433880b9014a1c4c43e82c506760a02052c1970292055c05c8197004213ac32d86610ce2197c3948511110a21f48038345014902e60cb800d239e04f40de8fdf03ae1ca405c41bd832e04f432d865f02da1ca428b41978042003433986710cea065c0de838b05da08ec12e80bf1c9612547668033123a05ec0328efb15b62a1c9cd852f1d760d8474e923a84bb06f4339800d047619c4248899d124506f60cb8021001a19cc338823b068a39448448ec104ca34a20cbc00d0cc2008480382c522c20cf49b14021801a00840cb82c304ba005401485490379087e35c817a837b19cc33a80bf08023c2c725916508623c4a010c2c3037a039c010826105ee04fc8d8419785860034130821f0cc2251c9619320832b0f2c0cb84d70f1e1e2c3c287a508ce06542d241978326065c2d2933108cd02fe4af80bf12520d0a05fc969068651f42ad83430d6a02fc566861b094102fe05f8b6506be1aac5dc40bf8d6a0d0c05f833f1ca62b34355433f817e0cfc204837b06aa0d4c5fa8b111742186c1838362817f0d0c1ba8e53015202fc35a8acd109608ec744437599960dd41bdc0bf0d6a1e6c3654375867e314c20483750c42186c2c493c10f621f6ca5b8b3886eb10241b1830517710d8e34286b506c60dec1ba85852a010dee2dc86210c110dd62288567158a12ac07a892086c708bc48c433f867e0d0e1a1837512bd0d0e5f98363016e021c3f887b117ea36741a193c086eb0dec1b18bf3016e021c3f887b106ea4fb433c87f70da61f1c36582f301ea4e041f48e5286f70d8c5f983750b7219e4936840886c70d8c1bac0b506a633121b1cbf30d9602fc4b480011ca626249174343845e10221a0c0d5051a0b8a115c52f045507aea63801a817b43440f580bd088107ae8688fe30ffe077e0ef81ea866f05b402e4247848e22420c7c0f3031d0a6614c809e864b51242d9416982d224ea184c0651fc10c0625a867326e2177c3e642b58aea551a054c2b526d252b41a180a8857f13c408382bb9322443215ad02904da186449442958b8a55ac30c889f005621b42f44281800e1402136c0011db908e6000823884af021c4ba424f9d963f5400a80ab01c1013e4c58bb480030bc430c867311a609b4000849d2ad656640278eca80031864339826d11520f64acc824f293a0002127d599046a013e6bc8001a36619cc13688a900025594000867304da4c0c454882d125d0006127867304da))))) (q (q (q (ReplayFast.packedGroup 6 0x8acad940519c963b3478c8079087a56ec20f807b1d9a00cc0068eef01b209a421680730dc61d24370876b0e361b743748f030d661ac42ce848f014a01443b784cd0a6e25dc0c492d324ea38bc75d8e6303363a92028c10900a216ac0a38f1d09e63a52028c033001a3bbc13480511e0502967668033001a3bbc1348f030d661ac4080876f014a2a2c028c3a300a23aea052cecd001a3bbc33986750d620aa4731828d10ae2f245b740798d661ac405f81370a3601e4275805302021dba013c003001a009c0578e4b1dde3b347818f1d01b20ac413480330386034424780bf014a3c64082813722a63c4a052c48f001a3bbc72580031d9a09a415885b11d76029421493450a123c5c74a84850205029675d8e4b00063b3401980a481a3000c0578e4b1d9a00cc781800d1dde03442d883a31d760e4408b80a59e26002405241178cea3f8c339915308863c2c05f83cb023e34e2068c02700063c7478181c31c963b34019800d1dde09a415880d91e3204147899153026e18d40684105886612240c840af8006003435880af0552038c25480270c6a000c21680d1801a392c7778ecd1e063c7478f80d904d200cc15881c3091a064205dc00d01b2034472c40af804e000c31a86731d9a3c0c78f821f1e39009e359865f2afa000c006802700823c2c7258eef1d9a036413480af01da457c45885ab094e10b422e80730db61b743b486e90e42215c73188e11e2e0eac1eb80bb0886304478940bb801a1acc3588f19099a1dbc0cf8c3502ba0e7a057c00d1dde392c0018ecd04d2036478180271e16010475d83a3014a02bc3718749057a49f2057c07303ca10b48d38f18814b06d40068eef056209a406c8f1305fa01cc0c886e309161d2478f884f107a3b9a028c0d90ce619c433a82b1036a0e4496981e91fc60d040c4859d0a5a01445268123098e174455940519dfe3974969927d03120a0c0574041814a39040208e34804f454c001800d1c963bbc7668f031e26036413480330012457c45885ab085a2b94039845d08f61b7473186e910ad00267258033001a3bbc13482b10d6619cc33a86b11d7606d400484831e2e0dfc1d984691cc6365419c876e8013392c0068eef01b207ca001c04300a210b477d800d0d6619cc3588003088656ec7258eef1e3200d4013876f281e3b7c03a86db0dba1b8c3748749001a3bbc339940f1dbe0abc13380d900120e2c96082e280131c0c8eb80bb001a3bbc0a58e950ce6503c76f815d1d7618c418c826701b2002478181b3055e016433a8105025a23240788ea51072067466981891cc60a24773410589d613cc7b78f1d1e2e219c97b8f1e817700347778673281e3b7c13382af0bd6094410192ec804f014400184431e3204042758efb0ce6009c2dd93f6804f00342218f19020213acadd84cd0212392c77780d9085a17ac01385a301763a540b884f31e3a16ac88e40bb817605448f1815f1d75009e07980271d29000e028842d1df61acc3588e4b089e05943b7800302b23a52073ccc10475000e001831904aa05ac75d40039e26039c00188cf1dbd000e0068eef01b22a5436d870301e6099c00192d11e3e492c78140e78cba196ca1c87a10c01009e0188673125608ec006815101ce0c6419581051daa009c77440e78506003433886b1068a039c1c583a309d6094c0808edb09be3bb2082c031001a0c6419581051db6009c7764105899a02ea073c00d0ce20d140e983a2817719d419e8fe280a302fc1968efb017e003433986b11c963bbc02c813701b23c6411d85bb050645948b185eb09d614142848f1d1d2a070402885f71dbe099c05d84851e2e571c79282a481770abc08280dd06320e2c72d40518382003477780d900b21acc32e865b0d623c7c2fe82b3091a014405d876f22ce54fa060c6730cea0ecc234840280f319cc33a843d2379010e02a800d0ce619d4358823b0b764b7c201847b01c1009e13382af0dde01d2010cae307a62b52006c043004e008400681171c96115424d80c112dd008600680430042197432d807928e2392c00b915a80f34b6c013c00d008602fc01080271c96039c703807f1e16005c2138f13085e3f1478c4027801a010c32e865b0bfa50e472580e700fe005c03c400d8276045c02180210ce6197432d80ef22c610a40148027094a003432385fd058648449b1899d0261009e33a8021008619c405f813b21de04dc78c855f085203bc08b865d0cb6124c01382fb1ec6182a013c6730276010c01091630b7619c49438675017e43bc09b8f190abe124c76686b30d620b4c1608ee7040e16c475d80d70b523c740db8f17090a02941d38017004e016496b81270ede3b9c77d81591d2a03cc0ba81b912860aac31c8f1e8277010c05f80210d6619cc33886750d620bf41fd847b08ba398c7898efb08663c642af85a90b6216740b28f1d1d7656fc3b74137886a3c2a052c03500663b12021c11700850146028813a813724d4135409195b22baa03dc6730ce219d41428ad7099208bc56c8df8808703bc03d80430286024400682e9014a18e4a1c407b8086030432e865b0ce2024400682ff058e182c04d4043885a008435986b100860c6424d8efb027a05b40b5816502b2392c75d81370edd010e07780430932001c33986b300ca123c0ff846d133a21ac0e8829903521d4a021c0430316) (ReplayFast.packedGroup 6 0x39d4a058e5c807f099c06c8003004610b431f82e500ea1b8c3a482e68077008c0018499001210b4006859b223a466c0e883a3006e3abc750803b02fe3c047398165017100ee33a86730ce2024414280b7061900de3398671018d009e001800d0d62192c1688fd7001218742c2800d0d62009c1518ecd0ce619c448e87f302f5008e011803b1c96000c24980368047008c03c8e4a8077196c011851d0cea19c46c0865f001202fc7258433007601e428b403b807619d43388d810a1e39dc0a58ef48047392c00480231e321acc32f95970a0a16a42ca4023804600de05f86730cea0fec17e4023817e0bf422e800d0ce619d40118eeb08f6397c01b839705060a3411f8ec6806f0034775826900863b1a011c003092619c433a86730d621acc0118f190012157c2838003001a125c234847b0176192c7778e951e2e22242418f03056206fc04180431d99002600186730cb619d432f8e4b007e02fc02080090a2221041fd849306f10026020803f017e392c00186730cea002424983fb006d0026020803f017e392c0048037826e3c62004c00900823c7401f8e4b000618fc00686b30ce619d435883fb08f60ec4877845d0046218ca248325009601440528e611cf21d1401b82ab056e3ada028cec9007639aa020c03f0d6619cc33a865f00820fec2348566809709a47664041807e392c0018f0b008219d433980bf092610c400686b10012192c78986cd04ce09a476f81cd1d99010601f8e4b1df63c74785816b0ce219d42af815909d6059475d804b0946038c0db80d7006a1acc358876f1d2a0104731404b9df6059435986b10ede3c740db803f0ce219d42af84eb1df60564725804b00de1b6c381953f1d29012e77d81591d2a117401f86710cea157c275958b0e0a1c1c37488751cc600342378eef1e3a06dc72580d700b2099c1348ecd0ce648fc3018ed11db2121470e4041ab161c0c04c403f9df6392c0208f1d088e110c216815902ca1acc3588f131e163a543b7848909f600fa020c0030cbe196c02085111e321264227804300f63b32020c0030082012cadd83650cb6197c28a800d0d62192c30e8491093219cc33886751e323c7474a8091048e13cc1e98dc9070628ea025cf032b76000c72580411e3a070c32d865f0a2a124424c842d00b2003433986710cea00d478c8e951dde13cc048824701b20ac41e980711b96548c36d858b02f9010678e80031c963bec24c80411df6054475d4041ab763c6435986750d62167c37e952300fa043c0a5876e807719c433a8d8109d60402015c2cb1909009e00686730d62084c0734009801a3bba001c003001a0024013842d0056110c22380411e16392c7778ecd1e26014436d876d007613ac42992a90bd6122c9258f1e8077009c216802b1c96000c2238041001a3bbc76680510db61db400485af08863c4c2238f0b075210b478e8489082613ec74a81591df500ae78c8e4b004e000c015803b0095014613480c8809710b40068eef1d9a113c789826901b200cc03986db0eda43749168f16807700ac7258027085a0024001800d087a3bbc766804104d2036403986db0dba1c0c8eb86e92b863b7c0258ee701d61cdc01d8f1f0c0e3c5a025c2cf001a1ac410d804b01c60aa413c404b811e319c95e88af1e3a3a5479c8ea480770034777905f1206117442b8e628057392c013842d0012000c00686b30d6217ac028843d2b763bbc766804104d2036403986dd0e4200ac7b7842b1e2e005c1d3803b0ede13341eb845d08be398c07180ab267a2f3c45d82a280773c5c35986750cbe3b4c0c4803b1cc606742b6402b804e10b40018051087a01047258ecd001a3bbc13480d900e61b8c3a486dd0dd256ec2f5805900121acc32e86610d6213ac045841d02021dbc057804b00be014c78b8edf07560abc1318205030e0c6407881db00560e2c11283ad05c502be766800d1dde19cc33886b10552398c814891d133a117442b405f801a3bbc06c826900a63b7c15782630632076c1c582e306820a0c9a48e6280a70b3c13082b7064e251a028ce4b004e10b4001800d0d661ac47778ecd089e3c4c13480d90066014427581011c5a1dbc78b805301810146013844f00063b342f5800900f6123c0e2953124961cea013c003004e392c7668f1900f20342013c0bf0012000c00686b30ce619d435880511c9601647778ecd04d20364019802705fa3c2c3668ac700be008c39c85eb001a3bbc36d86dd23ae1ba4ae188571dbe398c16785f701c6571c78f80cf1e2e0acc0d792f680bf003477792c5234e45949a285091e3a00a478b8f372a6212140fb8ede804f003477782690ce619d41fd847b08ba24fc73140099c96009c0048efb001a3bbc78182b102d60e8c75d902907220a0c395405181da16c4254402780063b32004c0031d9a392c0288f130066009c028805f1e3210b42f5800d0cba196c06a8eef1e061804a1c826901b20ac400482d100e602bc07686db1e3a1db44c090dd1e2d0356028844f00bd02be0e1810480bf014400180bf015e3c6405f800d0ce619d40688e3b1c7e390c158805f085e39041fd846908f611747228e2b090600e406a828d0ffa06d40e18e3322be3922068c0bf001a19cc33a843508663c1477583fb08f609a422e893f1cbd02be71a8ec708663b22028c02700060142052c0bf0cea)) (q (ReplayFast.packedGroup 6 0x21c3f887b100d201dc8478f2680ef018c02980b7010e1fc43d880390c36173c42c93c109b2105a034c06300a602dc04387f10f622aac11793c104e901961e0958480c7010401c406199c60d4c02ac22f1551014e05b80870fee00e430d80b500a61f0405b80b50072186c00d84d9010e02d401c87f10f624fb41e08321044e1f1c2dc827b0f31014e05b80870fe21ec419082270f8e02d401c85b927da0f0413d8edc8073015401c902900ca021c3f887b12782089c04f861301062fa201cd02900ca021c3f791390fe21f1c3d88319071600e402980550b724f04113809f286619e4310947f119a4d44a7785850386083c22886c9095651ca02ad02900ca0cf423585cf047641aa029c03916920d4c00d4039a052019404387f106be1ec4056832080670c6452083d3005f0c641b48d40805b1a6c81480cb01be02f2013c3cb017d00862be8449090e00844698041005a018c013809f134e0a6c02a402d91a60084243804107f607ec2be859d050606241c5904b00c2015438c87170dbe1ba4016956f1f86034c04b8039005e41bc0ad8f8c805b211c029829d1f1a41bc39c90c2804315f43cd802d0ab21afc247875f0932121c2248021006602dc04f857d0b0a015414d920706ca3d446224021844e027c2a181c7045e0082019c54304fa25e448c89a8805b123c3af857d03f610b4243859d050606241c580a700c21c6436f80a300d21f94289807700aa1e6c0168033014a100c01485bb10e63ec414e9080814b10b41c580a4814706242ce838b014e018438c87710ab223a43af857d03f6126421680ab01460292055c42d03f644ec916843d1f223e4c86e85eb0a4618d418740a78ab223a40fd859d03120e2c05380ab22763d22055c0a31e81029e247842d090e07ec2be828303120e2c3f280550f3602ac7d48053053a0a5c81c9043014e40fa055c189050610b43f2857d0356100c7d785bb053a0a5c81d90452082029e156872a814b0a0c8258f8d0fca144c7e1803300a641ba051c16102aa11147f6901d2222412c88b8fdb0e7a018204cc521017d024625d8549272e1b440d8408f8c260152046cfe1010e1fdc369808d27023432046c01f06a6421c1a98133187500166fc80f7026637ea001c0030009022e001896c8107000c9b8407b80061dfa03cc0030a7101d6001866680e7000c20d4071800638e2037c0030341017e001927a80a7000c8fc404780060862018c4d11f1d00260188009008e4a140298ef900fe01bc02f8edc80df1a6c206834480bf3be44724009804e1064004405580061ada004c0370942001c001854f004e00c402f83e70bba01540298037017e0e2c00481ff0f5a307c058856110d2129438880ef2376085c109839d076a217c0a58423116607f421991f31e91017e00180bf00be15e42a7812f09c21994336881c80bf00dc2504055a8a600c2029c0310602009a018c027012a174c013809500620fac01b80bf00a6226c11586a30fe20a7c3fc87ab0fee1b4c3bc878b099e193c828825b20061d740f086410c8a10dc185858d0c56036c10040538006025430b950680a3483c0bc869e8063009c04a85d3004e025405f80510a5e00dc30b85e9078200c435187f10f161fe43d5805309ae388402a805786c2064c2d2807c80ab1a8c3fb86d30c82188427b89d880a71fa404a4051817e009c04a80510fd208aa028c0370d36014485e850c80a3009c05f8037012a185c2f483c1006204cc51c8c16806302d47b48c9f0d3e1fbc3aa87f70ef21fc43c580950a5e0d8452a89e914ae266c18287e9148e45ac26784d7006212c42578111087608a413281ca808726f44da85f1134900de0138037007f55245f440378472009e05b800fa1a20c2401b8065017e00fc021804b001e14c44b0400f80ca4244032828307160d848cb87f90f561fc43c1874d12ee089c4f28a43144a45542d385a5021216342c38a3d001e28bc55b8111004d012e30d80032315010e001803f00824dcc250403f851e00fc020857d03f6010c08490c101420a6405191ef240e0d9402b851d02723b0c2524043851e00fc90787f10e9a010401b806506a6317446d91548083000c647403f806e01944a840378006019405f8037007e0a3c20d902c807f000c03e8531007e273c02086151af61adc6068575032a2ff2020c4f5007f40b401dc00326e500de0328c3b186e0a3c0fa85f4806b188405a40318cf21a7c3f791390c521fe43d587550fee1b4c3f8874d0a62455432093b90eba169431586b90b0e063c2a640278fa2119a011c0db01b900361e880be80131864905400380063bec0b08023001a002400186b30d6211147898e950e6a1dba011d5cd00050036001913b1df6000c0b080bf00121acc33986710cea1ac4785876f085e00340808f13139213ac42382d2801b14a408040099df6000c0b68f18800700c4004800300461acc32f84910ada152482f40098cc200d4001802309320024013800d0cb6166c88e81d507460cec01b803b1c7d00d60048003004612648cd403180121594018808d00460024001800d0d62192c24e82cd17ad00c67258031000600d40138495001a1ac41518a5c806b003435986730cea197c02a85bb047624ac73282b9014e37c2018c00903a2000c0118031011a003424e8bd705563bbc013803f1dbd00c60188035005e) (q (ReplayFast.packedGroup 6 0x4f846ab8c24806f003c002801f0d36001c000850d0016006c0188c170e1e0142018c0310002327c34f87f90f561fdc36980b507160d4c1b0922506922414089403181ee28446c3401f8b2641444c49003007e001200dc00b0012006c00f8031006e095c3f78067172244e47b98aed0c422d142cc8b2e8063007c00d800507d600b62058812803f006c0058007000a002400f800107d638840168f26803f524c01b82570fee1fbc3dd8755006200e400f804f16661bcc5cc403997262e5c598891f168d00c601883551a2e52e468d403184ae1fdc3dd9493003e3fd41aa80528037002c0078007071600140048095044e233c00d8611000209fc01882570fe21fdc3f787c70f7644e401c804300aa0d541af8bcd0c5a4d9c49e85f128f211442c28c591eda11c202ac35518c2346c12582868087010c5cb8b3112622d1a021c2570fee1eec021804f969a17c4593404384ae1fdc3dd83570106010a01cc0831c1100c61a7803106aa2e0a018c35507b5006e12b87f90f561fdc369801b06a60d2401c852d06c2015401888fd009d0156631890b00a900c63fb86d32b4200c466a405584ae1fe43d587f70da61eec02780550226489202ad5a100a717c468f404f8226344200dc69b04ae1fdc369801a80631fdc36986410492189c4be402d86962c24027401f803e0d2c5ea400b801622ac04387f70da600b40058e2127023c9a005c007067a002a00dc50d016a19049c094c88017006c07b8005001e08ac00580be8037001c007802d000a006c2e180c50112017c25080050c2e0fac574401b8062042400d900320a20d2c80a401b8aee15ac04387ef22721fc43e383eb012a08d411b80810982014c00d92251caa0d4c5778d1080a7021c2bb87f90f561fdc36985a50c8a076416a80a1027e0e72018c0870fee1b4c4c283eb006200e68818a090c8100c604a8227010e1fdc36987f10d3600c428680b52b4207e2016c007000a000401f4007800e0014aa48007000a09b48144007a1c2001c04387f70da605dc00380870fee1b4c65b9381242d003e016800f1156003c0108cb6805b003c828402396e202fa00fc61f15fd003e002800f1152008c00f8f26804737cc00d401f90763b74007c0051152003c01090e100422624906400f801e483c3fb86d30012007c9c091fc803f2bb48a6400f800a22a47d3801a800b001400f8752800b007c00280b506a6341a002c009004600b4030800f0072483c3f79139003e1a6c02983531a1200142124053a41e1fbc89c801f0d36143403e8005a19a02340024039803e07ec010803903ce23cc401400f805a007c00780530042123c4ce4053803e0154004800f00c238040298d0680ab007c0078061004600244c480551a11018600f8c4480ab007c90787ef227232641b783071ac224c413b80911c21014e90787ef2272007c64b836f060e24c46e78e0f012237d201cc01f1a0e34245768b42805b007ca698009004600b400f81eb0b8e48aa016c023000e021c3fb86d3003e35949c08d66804700ec00f8fe08013007c0298aa500a602cc016800900a6008c2968f7e8047008c01c8aaa804700b402986a30fee1fe436987ab06a62124557835f0c8219142d285a10b161634315835900450026783818900a600b405f80090a62021c3fb87f90da61eac1a988492a922aac1ac811280a7014c6fb954915562a4490787f70da64e049044053803e2a1a01cc03b14b900de2488036805b3324016807d14ba29e40108456805b33241a98a5d016600841a7401f805a12d405b801f00aa25dc016812100a600b400f805512ee00e404387f10f6240ac1e093ed10c202d202ac039010e1fc43d8802d044e176c1e087cd1db9014e04387f10f62176c1e0802d278200e41908ce3081e285201cc0870fe21ec4016801f013e089c2ed83c1007240ac190810919c500e604387f10f62007c04f8227120100b605b801f0b9e021c3f887b10f16014c01c805500c2179444b87c9062a00b45df406180aa007c0ef405580a6021c3f8878b0f6201542f283d319361f2432683150375015600f809f003e021c3f887b10072089c489403980a600e404387ef22721fc43e3801f00aa018433c806300ca0d4469e9351068e2332032c3511a75018e04387f107a606140dd406180aa35cc02a801f010e1fc43d885cf27da0d4407c405583ce021c3f887b1003e0a9a029c039010e1fdc369910300a61a7460b4053810e1fdc369803922060d4c12c4039810e1fc43d88039044e4f04029920c807300e400f803b12ed014e00f809f00a600e4178811b1e5d014e113801f010e1fc4ac283d30f624f043528320803f018c05f8053016e021c3f88061003e01941a98cf3231e015467283d12b090196034801f13fe014a00fc05306c202dc04387f10f8e16e401c87b12782089c9f683c104f6018c05f93ef00c201944fa801f13ed01961a9805280c3014c05b80870fe21f1c3d8803900d201dc03085b927da4f041e0822704f6134a030c053016e021c3f88061016e021c3f8878b00c602fc7d980530212019203bc0b7010e1fc43c58063017e3ecc02987b100ee0424422806586a6339402a80650f2d01de03480b7010e1fc43c58063017e3ecc33e80530fee1b4c3e387b10072338c1a9805505e64e045008d7b1e5901a61b0805280c7124405b806300a6) (ReplayFast.packedGroup 6 0x1e4010800f0c7e0d3c027806700be025420a4005800a0424007808300f20d4c027803903ea2e9c021801b012e20cc005401b86a601e40418021000a042401c81f5174e010c088810d006a013c01b834f003e0c4c02b803f0d0a13ac007801b00ca0224313824b0c820fe43ee85bf0b821d640e5401b810607d40c4800f0716006c0138577035a024c23387850f0e1ea43f1811280af020c19e836700ba2702002c01f010601e40108353000a0d3c027805700ce024402f919126b9015e03c800f06a6013c002805700d2025c0b980430282002a034c037010600841a7800f07d6010c03480890c4e1a048bb86410b0a1f6c2bb84bb0f8e159c2288973001501a6032801b004e135c0a78793060639fa02bc079001e020c0108353006a013c01b834f000a06241c5822700ae0fac02180690112019400d802709ae1e3c3c586d30f4a044a034c6270d0245dc32085850fb615dc25d87830ace1144231846101260f043e24063896a15cc2a9933b09c20f7c031951880a7434c02990d480c703ec22d899480c3463c29e807680b7008403b4057812e08bc0048086806300c420a4055a9e212a2029c431017d014621980be809701ac05f404980da02fa022c411017d00c629280be803714ac05f40178d124612007c09f01190026004809f0a190026004804b00ad002631f845d003601dc0418009004201f422e8031001e025c00b80bf1d3e0144034804500b612ec02480530b0a3db422884610f0e1f8c32040538b421e943d1878b0d75012620f80310a3a4e5c9ef858500a61a148bb40458a3e105200dc057001e025c0188089002e02fc03b8083004201f47ee88ff0b0e01a4024805a801f006c0188055013e01dc041835706a21434010807d008a0224340862700c2018c03f851d26fe12ec9d88053062e003a03fc02100fa018403186510b0a3db422881dd0015018e03e805b050a1a1a030c61900c6463c02d85e101fa02fa022c02100fa01542e1806100a212d48c7812500b61f3402283e706de0ccc02940618a1a015c010861900c6131403087830f1601fc03280bf19860f2c23384d7012604240fa941080ff131402d828504650186262807d00c61e94030806500b60a14a0440658c32069c50840618fb61e94262807d00c2330c08940458a063c1c05f401b87d6006a00bc031079a3a5c005401180260042001d187002e02ac394800329aa011403f86af0146126403281550702208c15d8261019a166c278822080cb126421686af02c244ec8c0866509ca461c00b80ab0e52000ca6a80a90476059c0aa8381014a406c7f39101220e43e482484cd00c9029612681350256290435e822d0149028e07494d50156011403f86af02c244ec8c0866509ca461c00b8729000602a405f884702ce13a405680a3014d02b69b7838480ff1ca4074844d02da01fc1cc8f1081574a240b693d4814f441c880842f21f1029628f9074808b005c0018e98802f51f4009c44d066d000e001833502da51f2001c003089a004620291808007535489d80a901d201fc37b8847230e00440098017008a452c69182eb0c8e0cdc40584550bfe461c1c080e90d5e028c0b38155220e43e47f384cd220217fc15f887f014a2e9c00140a5817e40f42c78a2a814702fc35e8ac314823d7c12640a1995e3a1c6524023a7ee008a04fc083000301e430a800100420bc4acc8493093e093a000c09f05e2000430a8077008207d48ab83d90946038c7f580e112564bb43e9401b80360d5c02a409f8076185424e959905e21244127401f86a6007a002c0052349025e0028542812b00140a44091800a2a62046c0051cad02260028c40810f001448e4083800a2f8203cc005071101de00283a480d300140e34067800a2da2032c0050a69018e00288be80c3001445c405f800a33da02dc0051845015e0028c0480ab00145e54053800a2eca028c0051829013e0028d208087001466c403f800a319201cc00519d100de0028916806b00144884031800a313a00fc0051559006e00289d6801f0014547400b800a079c68c4009800a313c01a850c800f001c5c782df16b1001e16c82db1ad900160038005138a007a003c00f006e0d4c1a780370012001400780070016006c00f80310072483c3fb86d327020024002800f000e002c00d801f006e00e490787f10f160d8430c9425000200fc50890f708964f8407b83c1008615dc7ec856b113d010e51f8a34807f0024002800f000e002c00d801f006e00e41b083530c32509411a82270b86082c000803f07d6388201fc0bf0716335c90787f90f561fc43c1874d0506188c2d381b70b0a161c01f89eb146a455408883cb294d00fe9eb8fd919ea0c4403c403986a600c4000838b1a3e0d841a98619284a08d42e1820b0072284487b93e101ee31241e086a30fe21fdc3f787f90f061e2c36987550f5604742d0864508c2161416a8451007e07b4260951513d900fe1b0830512fe044a01cc69b017e362c465913705c20b5c3fb87ef0ff21b4c3aa87ab07fe16842d281b703c61c7438a876502fa0ddc02d854d11bd00de0048005001e001c005801b003e00c434d80010716143403e80370a5a1a8c3f887f70ff21e2c36987ab270223045da867f007202fc3ae864111960ffc2d2862505c206dc0c0817d0ece1c540f18057097a164201cc6191422)))) (q (q (ReplayFast.packedGroup 6 0x4072401d800e003e2da80aa800f0d6401a400180b60114003914900ae02a4003862d0bd618740078077003a00042dd80dc8003008c033808500ee12640008c871916324428f909c804701dc02a401d803a04bc027401d8c3a02a42f5801d0046014c0c18c96804701dc2488067015216ec15c8022803b01dc248806704be00a400e80238002008a007c05700ce02a400385eb08520194013800f04760664838813320d9003e03285eb00ae10a405486810c2a259c4c886b901f6003a013c5eb00ae019c21480a9000e01a42b980d50cca138c013808b0476066401f405780b6001c31394050089014e82e85ed20e101162f58041008a019c2144045800e189c02b80530082001c03380a9006e1a0406080450132448c01b809900b6035c0538093001a0ca202bc05b0149014e03480070bd6035406980f6808303840774007800e18b405a4007800e092c036402b801a00da003c35900820c1418c8007005600dc02180310181010e00685b701320d32015c041000e16dc18286810bd6018406080450be61ef43e187e70dae0c8c277842900d2448a003c0410b6e0c143138681000e0dbc08a8063092200acadc87af00a600dc07686650085014e2f580a0808703342b984e10782470a015c0c1095a00dc066933b008600ac029912309de4082029c4f909da4092003c681063e1d5c3ad86d70fce1eec40784ab0be6101c02980c1240a13e425684ed000e00dc812802b2675014e074858511b901063138359022e02a41a98082800702740014031820a000a015c14b0005009e0b08002804b0594001401b82b2000a008c00302d6037a004c51f0011002e03f808c800f036c0669522800b0d4c06340038246001403b80030022001c00280510036055c0a680690152002c7f2802b0aee022c11d8f9e8017000c0088007000a014400d80d700d21dec05484730016191c78881c915ea003456e400b800a014400180d7000e478c0a9814d02ae00443bd93ad034a038c18e864b09464a9c23d803080070014028800500ee009c01280d70016000c09290da8063049402940278022006c0034025800e055c002401581d60d7404585771395002698d916a800f004400280770012005409380070942009452e80a903120a0c30a83e901160fec3668f7b004e068c23c8fbe804f3dec0c4847902de01bc7df4025824e002400384a101520094013823b2a1e542a013c1270012001c7cf8025aaca0982003c007002a160c0474007824e00540128aa70006009c2f382610c76422402081250cee001c8594027a2ca10a41de8ae70239009600a81270012009c02080a32a1500560028069000a049c00a8473012e02a4008802502c62a9ca8580278bce0982012c127002a025c05490c700ba05ba00ac1270022025c02b801508e6009c797802500d612b4016879d0ea50096002851d00fa030c0128f21001a135c3c491390f2a350c002851d28d2161c01880b88187310c6128c3b04961a24022935d106e1462013c0050a3a265c2de8bad004e2eaa00ac0970022042400a84730057422400280c3132e00ac006833721ca11dc7cf40c38496204c1ac811e802b049c130825f0186043400a8f44812f01dc002405380a63de2003c00714da025c16e8aaa810b021412f405f80be3ab4058411f806e043c064402f805e047c64040fb81f6003408140558ae601842159235096e138201ac3530121003e01a800e800700d402a400180060002050c0350141001e01a8006805f00d40174033806a00ca09ac035241904ce01a8ac2826300d40ef412f88720002096d4eb000102a60548000822b00d408a40e5806a0392095cf9d0001049e8508000824b00d44114123a6ae0002090c035175d047e01a8368823b1e9c000411b806a41da08bc03521a1044e01a90e0822300d4814410d806a30d2083cbdd0001041601a8e5a820700d41264101806a07c201ec035007903f601a8cb681f700d452040f9841a000207bc03518e903c6a67800081df403400040eda35a0002075c035291903a62a3800081cf00d44f740e1880a000206fd289000103763f0800081b7155c00040d78ab6000206ad1810001034e348800081a31a3c00040cf8d1a0002066c5510001032e01a8a0e819300d450940c7806a3292062c0351435030601a8dd2817f00d469b40bd806a356a05dc035070d02e601a8bda816f00d453d40b3806a2f62058c03517c502be01a8d5c815b00d465840ab806a2e7a053c03518e1029601a8c76814700d417c409f806a2ae204bc0351579025601a8b58812700d46374091806a3142046c0351535022601a8bb6810f00d46564083806a32ca03fc03506a629ea03ccd13000101de2ae800080db00d4664406b806a178a034c5550001019e8c3800080cb00d41c040638d4e000202fc0352ace418202dd4d50001015e9d4800080a3152c000404f8eea018a021c0010ae612d427083df0fc100fe83a8f5700a241c201cc0351db900de7f1803586620002018c04509f9009e0068830804b1a043418106804303d410e401f8aea023a00dc26104be0334012814480234f54000400f8d7a290456180990e3d002e553950a8013004400040058d5e0006041807900b6001400084b5114e01da000c079000a0004030800906a60d3c02f804f012a00c2002c079001201dc1a980050106) (ReplayFast.packedGroup 5 0x37c0678c3b00b604ac00a800300f900460078029002602a461d801100b62eaa009c01d00523134008805b17610046000824b06da0042001c023001e30ec60680290062306c1ad8f2106d62c6c00180208023447c1e788090caa3a02007c019006a016c01185cf002a00a40208011001e447c40388090f621ecc75c8c0f001a4fb405a4011819e03bc067812b0222185400d822701be004c02d8011005200941c6825311d9009602d82eb004a191c03a402580b6037c02880cf004a01c47cc4025804600a41a880df0a3a02d4067807b095600ac9e68bbc803701f406f851d016a00a49e087b70f56006c1c985a48037008c05a85cf022237149e087b90e6600a41ae80df004a006c028802f019e026c137824300960124019892b0b7611dca38857b009a00e407a901d1fda3f0c079929e8073000c01c403380b6044404580df00260044014903b20ce0e3c1758895056a02ea017c35b005302c401380b3005e02e402d80b10156008c06780df025a03bc28e8051005100be05980b70002016c0558eb90f861b5c3798088804f02a400c401d8c7e006602b805501fa044c022805b00ca0d641a980e7007a01b40408091003200741f58053119e0404000824b007d007607e80450226015402d806500ae089c040801906a60d64048806d0206007418d8100803b008c036811301fa011402a805b00ca015c0408019020616ec1a9835901220dcc01b835f0022007401782b9006605cc02788112095007602a835306b200f407e802702250066011835306b2016c048806d006e038401e80e70032046c00880530b760174001883f003a1614023405d8046021c15c80c707a643e2029c3eb00a5015602a807d00af03840954055807204442ce811301fa016c03680e100be015c072801100aa20fc07784a080af1f7c00c80aa80ab011400880550216014a02ac05b00be0384032859d008a011c2c2801d00ee000c2504047a216158c02385770479014e01182370c32016c9f08107076201e41fe40458226044402280fd0072014c0a0813480a7008c022803701fa04c44198134809f017c11789e0808b044401c812101fa016c08b8065161a548431a8135052a188408c910d20f2400418a805e807f428c572863a8013002403380c0806b3f1c058402180460082013c039021602b40a08086804712d40788038803b03fc8834015803a008c06780df025a03bc018851d00d2009c014836d06b201f42b880148053030401b800d095a45ac3c8878b00524f3405a40298cb216e498c80ae804f008c09680df0a3a00c400e80270182040c2b880bc804f037c28e836d06b201f42b88c1a8047)) (q (ReplayFast.packedGroup 3 0x9c7f04001804600dc001800100b6001a000c003002201dc0008d9b0b6e1e7412584ad001e175c3d7835901820344094400f8f3a12b425784b1049608bc34483050b6e0f5426591550e62338c3a580590e5e1d5c3de826b002e24e419181cb1d72146406c8707037e084424589428003000c000800f045e1e7475c80130996338c3de400f802216dc001801900c6003c256806a801f018c0008689060a1f9c0078807018212644cf809e8023000c008806700d5004e42d87bd1d71004600183050085003e00087bf29d1000e0018a5d0006006401d84728007003c0088003004e01e461940038032004400780a91866) (q (ReplayFast.packedGroup 2 0x8c0048037001a03e4060916b0f1e1ed400187cb0015002600080030a3a037c004807306be0252004c00100060d8406440078032045c0018007017e0444004803b019500260118037021e05cc04f4007822e04440018361004600dc006803b00120312000c007000200ec00c4001804e00043a940078002) (ReplayFast.packedGroup 1 0x2700060d64000801f0031000600c8007000a01e4000802c800f00ec0884005800e006408b8003000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31542 : (runProg 6 (evenMask 217) (s31542,get4 s31542 0) p31542).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1.H3 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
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
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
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
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4057 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4065 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4133 := (m.poolC true [19, 28] [2] 0 0 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4198 := (m.poolC true [21, 28] [2] 1 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4365 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 35] [2] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4385 := (m.poolC true [28, 42] [2] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4401 := (m.poolC true [28, 50] [2] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4717 := (m.poolC true [52, 62] [2] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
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
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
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
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h52 h64 h76 h84 h90 h93 h103 h104 h109 h116 h117 h127 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u94 := (R u30 Z1500 30)
  have u40 := (R u104 Z2030 104)
  have u45 := (R u109 Z2295 109)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s31542 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3875,(R (R Z7172 u52 52) u116 116),(R u1 Z5 1)⟩,⟨Z808,(R Z4976 u93 93),Z808,Z808⟩,⟨Z1762,(R (R Z5369 u90 90) u117 117),Z1762,Z1762⟩,⟨(R Z2663 u116 116),(R Z5839 u117 117),(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨Z194,Z4248,(R (R Z7586 u52 52) u116 116),Z194⟩,⟨(R (R Z1075 u93 93) u117 117),(R (R Z5078 u84 84) u90 90),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨Z1975,(R Z5463 u127 127),Z1975,Z1975⟩,⟨(R u57 Z3029 57),Z6170,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4403 u93 93),(R (R Z7780 u52 52) u116 116),(R u65 Z424 65)⟩,⟨(R Z1234 u84 84),(R (R Z5187 u84 84) u117 117),(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨Z2213,(R Z5569 u93 93),Z2213,Z2213⟩,⟨Z3417,Z6586,Z3417,Z3417⟩⟩,⟨⟨(R Z623 u45 45),(R Z4730 u127 127),(R Z623 u45 45),(R Z623 u45 45)⟩,⟨(R (R Z1601 u93 93) u127 127),Z5292,(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨(R u126 Z2393 126),Z5663,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3671,(R Z6845 u28 28),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4059 u90 90),(R (R Z7276 u52 52) u116 116),(R u65 Z29 65)⟩,⟨(R u65 Z854 65),Z5000,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1805,(R Z5387 u90 90),Z1805,Z1805⟩,⟨Z2827,Z5866,Z2827,Z2827⟩⟩,⟨⟨Z287,(R Z4289 u90 90),Z7631,Z287⟩,⟨(R Z1123 u94 94),(R (R Z5105 u84 84) u93 93),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u104 (R Z2077 u103 103) 104),(R Z5508 u127 127),(R u104 (R Z2077 u103 103) 104),(R u104 (R Z2077 u103 103) 104)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z6258,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u76 Z479 76),Z4423,Z7827,(R u76 Z479 76)⟩,⟨(R Z1364 u28 28),(R Z5205 u90 90),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2244,(R (R Z5586 u93 93) u127 127),Z2244,Z2244⟩,⟨Z3489,Z6716,Z3489,Z3489⟩⟩,⟨⟨Z693,(R (R Z4920 u84 84) u127 127),Z693,Z693⟩,⟨(R (R Z1655 u94 94) u128 128),(R Z5315 u90 90),(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨(R (R (R Z2475 u40 40) u46 46) u64 64),Z5708,(R (R (R Z2475 u40 40) u46 46) u64 64),(R (R (R Z2475 u40 40) u46 46) u64 64)⟩,⟨Z3757,(R (R Z6899 u52 52) u116 116),Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4122 u84 84),(R (R Z7432 u52 52) u116 116),(R u1 Z45 1)⟩,⟨(R (R Z916 u84 84) u90 90),Z5027,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1848,(R Z5410 u90 90),Z1848,Z1848⟩,⟨(R (R (R (R Z2899 u40 40) u52 52) u54 54) u64 64),Z5998,(R (R (R (R Z2899 u40 40) u52 52) u54 54) u64 64),(R (R (R (R Z2899 u40 40) u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4309 u90 90) u127 127),Z7708,(R u71 Z320 71)⟩,⟨(R u71 Z1158 71),(R Z5124 u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 (R u109 Z2126 109) 121),(R Z5526 u93 93),(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨Z3317,(R Z6362 u28 28),Z3317,Z3317⟩⟩,⟨⟨Z532,Z4506,Z532,Z532⟩,⟨(R u76 Z1430 76),(R Z5228 u93 93),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2273,(R Z5607 u127 127),Z2273,Z2273⟩,⟨Z3534,Z6785,Z3534,Z3534⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4938 u90 90) u93 93),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1712,(R (R Z5333 u90 90) u93 93),Z1712,Z1712⟩,⟨(R u57 Z2522 57),(R Z5751 u127 127),(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3789,(R (R (R Z6999 u28 28) u52 52) u116 116),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4180 u84 84),(R Z7512 u28 28),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z968 u84 84),(R Z5061 u84 84),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R Z5427 u93 93) u117 117),(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R (R Z1945 u40 40) u46 46) u54 54)⟩,⟨(R u121 Z2953 121),Z6086,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4366 u127 127),(R Z7744 u28 28),(R u71 Z363 71)⟩,⟨Z1201,(R Z5154 u84 84),Z1201,Z1201⟩,⟨Z2183,(R Z5545 u93 93),Z2183,Z2183⟩,⟨Z3355,(R Z6454 u28 28),Z3355,Z3355⟩⟩,⟨⟨(R u76 Z586 76),Z4602,(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R u62 (R u30 Z1519 30) 62),Z5248,(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨(R u109 Z2325 109),Z5636,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3606,Z6812,Z3606,Z3606⟩⟩,⟨⟨Z778,Z4957,Z778,Z778⟩,⟨Z1741,(R Z5350 u90 90),Z1741,Z1741⟩,⟨(R Z2607 u116 116),(R Z5782 u127 127),(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3830,Z7127,Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3883,Z7241,(R u1 Z15 1)⟩,⟨(R u1 Z823 1),Z4980,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1767,(R Z5373 u90 90),Z1767,Z1767⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z5846 u127 127),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4258 u90 90) u93 93),(R (R (R Z7595 u28 28) u52 52) u116 116),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1079,(R (R Z5083 u84 84) u90 90),Z1079,Z1079⟩,⟨(R u7 Z1995 7),(R Z5472 u127 127),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z3033 57),(R Z6194 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z440,(R (R Z4408 u93 93) u117 117),Z7793,Z440⟩,⟨(R u57 Z1250 57),(R (R Z5191 u84 84) u127 127),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2224,(R Z5574 u93 93),Z2224,Z2224⟩,⟨Z3427,Z6618,Z3427,Z3427⟩⟩,⟨⟨Z652,(R Z4906 u84 84),Z652,Z652⟩,⟨(R (R Z1605 u93 93) u127 127),Z5301,(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨Z2408,Z5670,Z2408,Z2408⟩,⟨Z3707,Z6857,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4066 u93 93),(R (R Z7292 u52 52) u116 116),(R u65 Z33 65)⟩,⟨Z866,(R Z5011 u127 127),Z866,Z866⟩,⟨(R Z1816 u103 103),(R Z5398 u90 90),(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨Z2833,(R Z5872 u127 127),Z2833,Z2833⟩⟩,⟨⟨Z294,(R Z4295 u90 90),(R Z7648 u28 28),Z294⟩,⟨(R Z1128 u94 94),(R (R (R Z5111 u84 84) u93 93) u117 117),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u104 (R Z2081 u103 103) 104),(R Z5512 u93 93),(R u104 (R Z2081 u103 103) 104),(R u104 (R Z2081 u103 103) 104)⟩,⟨(R (R Z3119 u116 116) u128 128),Z6298,(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨Z493,Z4434,(R (R Z7838 u52 52) u116 116),Z493⟩,⟨Z1373,Z5209,Z1373,Z1373⟩,⟨Z2250,Z5591,Z2250,Z2250⟩,⟨Z3503,Z6724,Z3503,Z3503⟩⟩,⟨⟨(R Z702 u94 94),Z4924,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u1 Z1663 1),(R Z5320 u90 90),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u104 Z2485 104),Z5718,(R u104 Z2485 104),(R u104 Z2485 104)⟩,⟨Z3761,Z6938,Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4133 u84 84) u93 93),(R (R Z7459 u52 52) u116 116),(R u65 Z65 65)⟩,⟨Z922,Z5040,Z922,Z922⟩,⟨(R u104 Z1857 104),(R (R (R Z5414 u90 90) u117 117) u127 127),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u104 Z2920 104),Z6018,(R u104 Z2920 104),(R u104 Z2920 104)⟩⟩,⟨⟨(R u71 Z327 71),Z4322,(R (R Z7716 u52 52) u116 116),(R u71 Z327 71)⟩,⟨(R u71 Z1167 71),(R Z5132 u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2140,(R Z5530 u93 93),Z2140,Z2140⟩,⟨Z3323,Z6386,Z3323,Z3323⟩⟩,⟨⟨(R u76 Z574 76),Z4531,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u30 Z1455 30),(R Z5232 u93 93),(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨(R u76 Z2277 76),Z5612,(R u76 Z2277 76),(R u76 Z2277 76)⟩,⟨Z3550,(R (R Z6791 u52 52) u116 116),Z3550,Z3550⟩⟩,⟨⟨(R u71 Z739 71),(R Z4942 u90 90),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1720,(R (R Z5337 u90 90) u93 93),Z1720,Z1720⟩,⟨(R u121 Z2547 121),Z5759,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3805,Z7031,Z3805,Z3805⟩⟩⟩,⟨⟨⟨Z141,(R Z4192 u90 90),(R Z7527 u28 28),Z141⟩,⟨Z982,(R Z5066 u84 84),Z982,Z982⟩,⟨(R u104 Z1951 104),Z5432,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u121 Z2961 121),Z6110,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R Z4374 u93 93),(R Z7751 u28 28),(R u104 (R u71 Z367 71) 104)⟩,⟨Z1210,(R Z5160 u84 84),Z1210,Z1210⟩,⟨Z2188,(R Z5549 u93 93),Z2188,Z2188⟩,⟨Z3373,Z6502,Z3373,Z3373⟩⟩,⟨⟨(R u76 Z590 76),Z4654,(R u76 Z590 76),(R u76 Z590 76)⟩,⟨Z1557,Z5258,Z1557,Z1557⟩,⟨(R (R u109 Z2344 109) u125 125),Z5641,(R (R u109 Z2344 109) u125 125),(R (R u109 Z2344 109) u125 125)⟩,⟨Z3620,Z6818,Z3620,Z3620⟩⟩,⟨⟨(R Z783 u12 12),(R Z4962 u117 117),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1749,(R Z5354 u90 90),Z1749,Z1749⟩,⟨(R Z2612 u116 116),Z5786,(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3837,Z7145,Z3837,Z3837⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3899,(R Z7254 u28 28),(R u65 Z20 65)⟩,⟨Z833,Z4985,Z833,Z833⟩,⟨Z1773,(R (R Z5378 u90 90) u117 117),Z1773,Z1773⟩,⟨(R u126 Z2809 126),Z5854,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4266 u90 90),Z7609,(R u71 (R u65 Z233 65) 71)⟩,⟨Z1103,(R (R (R Z5087 u84 84) u90 90) u127 127),Z1103,Z1103⟩,⟨(R u104 Z2068 104),(R Z5490 u117 117),(R u104 Z2068 104),(R u104 Z2068 104)⟩,⟨(R u121 Z3048 121),Z6218,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z460,(R Z4413 u93 93),(R (R Z7801 u52 52) u116 116),Z460⟩,⟨(R (R Z1282 u90 90) u93 93),(R Z5196 u90 90),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨Z2236,(R Z5578 u93 93),Z2236,Z2236⟩,⟨Z3443,Z6642,Z3443,Z3443⟩⟩,⟨⟨Z663,(R Z4910 u84 84),Z663,Z663⟩,⟨Z1614,(R Z5306 u127 127),Z1614,Z1614⟩,⟨(R Z2427 u45 45),Z5678,(R Z2427 u45 45),(R Z2427 u45 45)⟩,⟨Z3713,(R (R Z6867 u52 52) u116 116),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4082,(R Z7353 u28 28),(R u1 Z37 1)⟩,⟨Z882,Z5016,Z882,Z882⟩,⟨Z1822,(R (R Z5402 u90 90) u127 127),Z1822,Z1822⟩,⟨Z2850,Z5966,Z2850,Z2850⟩⟩,⟨⟨Z298,(R (R Z4300 u90 90) u117 117),Z7684,Z298⟩,⟨(R u7 Z1137 7),(R Z5115 u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u57 Z2093 57),(R (R Z5517 u93 93) u117 117),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u126 Z3204 126),Z6318,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R Z518 u12 12),Z4464,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1388,(R Z5218 u117 117),Z1388,Z1388⟩,⟨Z2259,(R Z5597 u127 127),Z2259,Z2259⟩,⟨Z3512,Z6740,Z3512,Z3512⟩⟩,⟨⟨(R u7 Z707 7),Z4930,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1689 65),(R Z5324 u90 90),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u104 Z2498 104),Z5736,(R u104 Z2498 104),(R u104 Z2498 104)⟩,⟨Z3776,(R (R Z6957 u52 52) u116 116),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4147 u84 84),Z7473,(R u65 Z69 65)⟩,⟨Z940,Z5048,Z940,Z940⟩,⟨Z1871,(R Z5418 u93 93),Z1871,Z1871⟩,⟨(R u57 Z2941 57),Z6038,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z335 7),Z4342,Z7729,(R u7 Z335 7)⟩,⟨(R u71 Z1174 71),(R (R Z5144 u84 84) u117 117),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z5535 u93 93),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3333,Z6402,Z3333,Z3333⟩⟩,⟨⟨(R u76 Z578 76),Z4562,(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R u62 (R u30 Z1504 30) 62),Z5237,(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,⟨Z2282,Z5619,Z2282,Z2282⟩,⟨Z3569,Z6799,Z3569,Z3569⟩⟩,⟨⟨(R u71 Z746 71),(R Z4947 u90 90),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1726,(R Z5341 u90 90),Z1726,Z1726⟩,⟨Z2570,Z5772,Z2570,Z2570⟩,⟨Z3818,(R (R Z7051 u52 52) u116 116),Z3818,Z3818⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4200 u93 93),(R (R Z7550 u52 52) u116 116),(R Z163 u12 12)⟩,⟨Z1023,(R Z5070 u84 84),Z1023,Z1023⟩,⟨Z1955,Z5437,Z1955,Z1955⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6130 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z387,(R Z4385 u93 93),(R (R (R Z7764 u28 28) u52 52) u116 116),Z387⟩,⟨Z1223,(R (R Z5174 u84 84) u117 117),Z1223,Z1223⟩,⟨Z2194,(R Z5554 u93 93),Z2194,Z2194⟩,⟨Z3382,(R Z6534 u28 28),Z3382,Z3382⟩⟩,⟨⟨(R u76 Z594 76),Z4686,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1571,Z5270,Z1571,Z1571⟩,⟨(R u126 (R u109 Z2377 109) 126),(R Z5648 u117 117),(R u126 (R u109 Z2377 109) 126),(R u126 (R u109 Z2377 109) 126)⟩,⟨Z3645,Z6832,Z3645,Z3645⟩⟩,⟨⟨(R u76 Z791 76),(R Z4967 u93 93),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1754,(R Z5360 u90 90),Z1754,Z1754⟩,⟨(R Z2635 u52 52),Z5800,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3859,Z7155,Z3859,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3967,Z7262,(R u65 Z25 65)⟩,⟨(R u65 Z847 65),Z4989,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1790,(R Z5383 u90 90),Z1790,Z1790⟩,⟨(R u126 Z2816 126),(R Z5861 u127 127),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z269,(R Z4275 u90 90),(R (R Z7621 u52 52) u116 116),Z269⟩,⟨Z1114,(R (R Z5101 u84 84) u127 127),Z1114,Z1114⟩,⟨(R u104 Z2073 104),Z5496,(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨(R Z3069 u127 127),Z6234,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R u76 Z467 76),(R (R Z4418 u93 93) u127 127),(R (R Z7815 u52 52) u116 116),(R u76 Z467 76)⟩,⟨Z1341,(R Z5201 u90 90),Z1341,Z1341⟩,⟨Z2240,(R (R Z5582 u93 93) u117 117),Z2240,Z2240⟩,⟨Z3471,(R (R Z6694 u52 52) u116 116),Z3471,Z3471⟩⟩,⟨⟨Z679,(R Z4915 u84 84),Z679,Z679⟩,⟨Z1640,(R Z5311 u127 127),Z1640,Z1640⟩,⟨(R u109 Z2440 109),(R Z5692 u127 127),(R u109 Z2440 109),(R u109 Z2440 109)⟩,⟨Z3725,(R (R Z6881 u52 52) u116 116),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4102,Z7403,(R u1 Z41 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z5020 u127 127),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R (R Z1843 u40 40) u52 52),(R Z5406 u90 90),(R (R Z1843 u40 40) u52 52),(R (R Z1843 u40 40) u52 52)⟩,⟨(R (R (R Z2875 u103 103) u117 117) u127 127),Z5982,(R (R (R Z2875 u103 103) u117 117) u127 127),(R (R (R Z2875 u103 103) u117 117) u127 127)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4305 u90 90),(R (R (R Z7695 u28 28) u52 52) u116 116),(R u7 Z316 7)⟩,⟨(R u7 Z1145 7),(R Z5120 u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2119 121),(R Z5521 u93 93),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3231,Z6338,Z3231,Z3231⟩⟩,⟨⟨(R u76 Z523 76),Z4478,(R u76 Z523 76),(R u76 Z523 76)⟩,⟨Z1392,(R Z5223 u93 93),Z1392,Z1392⟩,⟨Z2269,Z5602,Z2269,Z2269⟩,⟨Z3521,Z6757,Z3521,Z3521⟩⟩,⟨⟨(R u7 Z716 7),Z4934,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1698 65),(R (R Z5328 u90 90) u93 93),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u57 Z2512 57),(R Z5746 u127 127),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3783,(R (R Z6980 u52 52) u116 116),Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4166 u84 84),(R Z7491 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨Z961,(R (R Z5057 u84 84) u90 90),Z961,Z961⟩,⟨(R u109 Z1902 109),(R Z5422 u93 93),(R u109 Z1902 109),(R u109 Z1902 109)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6058,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4356 u117 117),(R Z7738 u28 28),(R u7 Z340 7)⟩,⟨Z1193,(R Z5150 u84 84),Z1193,Z1193⟩,⟨Z2171,(R Z5540 u93 93),Z2171,Z2171⟩,⟨Z3341,Z6426,Z3341,Z3341⟩⟩,⟨⟨(R u76 Z582 76),Z4578,(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R u62 (R u30 Z1513 30) 62),Z5242,(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨(R u76 Z2286 76),(R Z5624 u127 127),(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨Z3575,Z6807,Z3575,Z3575⟩⟩,⟨⟨Z758,(R (R Z4951 u90 90) u127 127),Z758,Z758⟩,⟨Z1735,(R Z5346 u90 90),Z1735,Z1735⟩,⟨(R (R Z2585 u54 54) u58 58),Z5777,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3826,Z7074,Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),(R Z4239 u117 117),(R (R Z7566 u52 52) u116 116),(R u76 Z178 76)⟩,⟨(R Z1070 u93 93),(R (R (R Z5074 u84 84) u90 90) u93 93),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u104 Z1962 104),Z5441,(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R u57 Z3019 57),Z6154,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4398 u93 93),(R (R Z7774 u52 52) u116 116),(R u65 Z415 65)⟩,⟨(R Z1230 u84 84),(R (R Z5182 u84 84) u127 127),(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨Z2204,(R (R Z5558 u93 93) u127 127),Z2204,Z2204⟩,⟨Z3390,(R Z6558 u28 28),Z3390,Z3390⟩⟩,⟨⟨(R u76 Z598 76),(R Z4706 u127 127),(R u76 Z598 76),(R u76 Z598 76)⟩,⟨Z1578,(R Z5276 u127 127),Z1578,Z1578⟩,⟨(R u126 Z2386 126),(R Z5652 u127 127),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3656,(R Z6839 u28 28),Z3656,Z3656⟩⟩,⟨⟨Z798,(R Z4972 u93 93),Z798,Z798⟩,⟨Z1758,(R Z5364 u90 90),Z1758,Z1758⟩,⟨Z2659,Z5805,Z2659,Z2659⟩,⟨Z3863,Z7167,Z3863,Z3863⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3880,(R (R Z7200 u52 52) u116 116),(R u1 Z6 1)⟩,⟨Z811,(R Z4977 u93 93),Z811,Z811⟩,⟨Z1763,(R Z5370 u90 90),Z1763,Z1763⟩,⟨(R Z2664 u116 116),Z5840,(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4252 u127 127),(R Z7590 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1076,(R (R Z5079 u84 84) u90 90),Z1076,Z1076⟩,⟨(R u7 Z1990 7),Z5466,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z3030 57),Z6174,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4404 u93 93),Z7781,(R u65 Z428 65)⟩,⟨Z1235,(R (R Z5188 u84 84) u117 117),Z1235,Z1235⟩,⟨Z2219,(R Z5570 u93 93),Z2219,Z2219⟩,⟨Z3422,(R (R Z6594 u52 52) u116 116),Z3422,Z3422⟩⟩,⟨⟨(R u109 Z629 109),(R Z4732 u127 127),(R u109 Z629 109),(R u109 Z629 109)⟩,⟨(R (R Z1602 u93 93) u127 127),Z5293,(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨(R u126 Z2394 126),Z5665,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3672,(R (R (R Z6846 u28 28) u52 52) u116 116),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4060 u90 90),Z7287,(R u65 Z30 65)⟩,⟨(R u65 Z856 65),(R Z5001 u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1813 u103 103),(R Z5388 u90 90),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2828,(R Z5868 u127 127),Z2828,Z2828⟩⟩,⟨⟨Z290,(R Z4290 u90 90),(R (R Z7632 u52 52) u116 116),Z290⟩,⟨(R Z1124 u94 94),(R (R Z5108 u84 84) u93 93),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u104 (R Z2078 u103 103) 104),(R Z5509 u93 93),(R u104 (R Z2078 u103 103) 104),(R u104 (R Z2078 u103 103) 104)⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),Z6278,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u76 Z481 76),Z4425,(R (R Z7828 u52 52) u116 116),(R u76 Z481 76)⟩,⟨(R Z1365 u28 28),(R Z5206 u90 90),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2245,Z5587,Z2245,Z2245⟩,⟨Z3498,Z6718,Z3498,Z3498⟩⟩,⟨⟨Z696,(R Z4921 u90 90),Z696,Z696⟩,⟨(R (R Z1656 u94 94) u128 128),(R Z5316 u90 90),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨(R (R Z2477 u46 46) u64 64),Z5710,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3758,Z6924,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4123 u84 84),Z7436,(R u65 Z62 65)⟩,⟨Z917,Z5036,Z917,Z917⟩,⟨(R u104 Z1849 104),(R (R Z5411 u90 90) u127 127),(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z6002,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4310 u90 90) u127 127),(R (R Z7710 u52 52) u116 116),(R u71 Z321 71)⟩,⟨(R u71 Z1161 71),(R (R Z5126 u84 84) u127 127),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 (R u109 Z2128 109) 121),(R Z5527 u93 93),(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨Z3318,Z6366,Z3318,Z3318⟩⟩,⟨⟨Z535,(R Z4510 u127 127),Z535,Z535⟩,⟨(R u76 Z1439 76),(R Z5229 u93 93),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2274,Z5608,Z2274,Z2274⟩,⟨Z3545,Z6786,Z3545,Z3545⟩⟩,⟨⟨(R u7 Z725 7),(R Z4939 u90 90),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1714,(R (R Z5334 u90 90) u93 93),Z1714,Z1714⟩,⟨(R u121 Z2535 121),(R Z5752 u127 127),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3792,(R (R Z7014 u52 52) u116 116),Z3792,Z3792⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4182 u84 84),Z7514,(R u71 (R u65 Z125 65) 71)⟩,⟨Z971,(R Z5062 u84 84),Z971,Z971⟩,⟨(R (R (R Z1948 u40 40) u46 46) u54 54),(R Z5428 u93 93),(R (R (R Z1948 u40 40) u46 46) u54 54),(R (R (R Z1948 u40 40) u46 46) u54 54)⟩,⟨(R u121 Z2955 121),(R (R Z6094 u52 52) u116 116),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R Z4370 u93 93),(R Z7745 u28 28),(R u104 (R u71 Z364 71) 104)⟩,⟨Z1203,(R Z5155 u84 84),Z1203,Z1203⟩,⟨Z2185,(R Z5546 u93 93),Z2185,Z2185⟩,⟨Z3357,Z6462,Z3357,Z3357⟩⟩,⟨⟨(R u76 Z587 76),Z4610,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R u62 (R u30 Z1520 30) 62),Z5251,(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨(R u109 Z2334 109),(R Z5637 u127 127),(R u109 Z2334 109),(R u109 Z2334 109)⟩,⟨Z3610,Z6814,Z3610,Z3610⟩⟩,⟨⟨(R Z779 u12 12),Z4959,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1743,(R (R Z5351 u90 90) u127 127),Z1743,Z1743⟩,⟨(R Z2608 u116 116),(R Z5783 u117 117),(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3831,(R Z7133 u28 28),Z3831,Z3831⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3884,(R (R Z7246 u52 52) u116 116),(R u1 Z17 1)⟩,⟨(R u1 Z825 1),Z4981,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1768,(R Z5375 u90 90),Z1768,Z1768⟩,⟨(R (R Z2741 u54 54) u61 61),(R (R Z5849 u117 117) u127 127),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4259 u90 90) u93 93),(R Z7596 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1082,(R (R (R Z5084 u84 84) u90 90) u117 117),Z1082,Z1082⟩,⟨(R u7 Z1996 7),(R Z5477 u117 117),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z3034 57),Z6198,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z447,(R Z4409 u93 93),(R (R Z7794 u52 52) u116 116),Z447⟩,⟨(R u57 Z1251 57),(R Z5193 u90 90),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2225,(R Z5575 u93 93),Z2225,Z2225⟩,⟨Z3428,(R (R Z6622 u52 52) u116 116),Z3428,Z3428⟩⟩,⟨⟨Z653,(R (R Z4907 u84 84) u93 93),Z653,Z653⟩,⟨Z1606,(R Z5302 u127 127),Z1606,Z1606⟩,⟨Z2409,(R Z5671 u127 127),Z2409,Z2409⟩,⟨Z3708,Z6860,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4067 u93 93),Z7299,(R u65 Z34 65)⟩,⟨Z875,Z5012,Z875,Z875⟩,⟨(R Z1817 u103 103),(R (R Z5399 u90 90) u117 117),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2834,Z5954,Z2834,Z2834⟩⟩,⟨⟨Z295,(R (R Z4297 u90 90) u117 117),(R (R (R Z7650 u28 28) u52 52) u116 116),Z295⟩,⟨Z1129,(R (R Z5112 u84 84) u93 93),Z1129,Z1129⟩,⟨Z2083,(R Z5514 u93 93),Z2083,Z2083⟩,⟨(R Z3120 u128 128),Z6302,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R Z514 u12 12),Z4442,(R (R Z7849 u52 52) u116 116),(R Z514 u12 12)⟩,⟨Z1375,Z5215,Z1375,Z1375⟩,⟨Z2253,Z5592,Z2253,Z2253⟩,⟨Z3505,Z6725,Z3505,Z3505⟩⟩,⟨⟨(R Z703 u94 94),Z4925,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u1 Z1666 1),(R Z5321 u90 90),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u104 Z2489 104),Z5719,(R u104 Z2489 104),(R u104 Z2489 104)⟩,⟨Z3762,Z6939,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4134 u84 84) u93 93),(R (R Z7466 u52 52) u116 116),(R u65 Z66 65)⟩,⟨Z926,(R Z5041 u127 127),Z926,Z926⟩,⟨Z1859,(R Z5415 u90 90),Z1859,Z1859⟩,⟨(R (R Z2926 u116 116) u128 128),(R (R Z6022 u52 52) u116 116),(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩⟩,⟨⟨(R u71 Z328 71),Z4330,Z7717,(R u71 Z328 71)⟩,⟨(R u71 Z1169 71),(R Z5133 u84 84),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2145,(R (R Z5531 u93 93) u127 127),Z2145,Z2145⟩,⟨Z3324,Z6390,Z3324,Z3324⟩⟩,⟨⟨(R u76 Z575 76),(R Z4539 u117 117),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1458,(R Z5233 u93 93),Z1458,Z1458⟩,⟨(R u76 Z2278 76),Z5615,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨Z3563,Z6793,Z3563,Z3563⟩⟩,⟨⟨(R u71 Z740 71),(R Z4943 u90 90),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1723,(R (R Z5338 u90 90) u93 93),Z1723,Z1723⟩,⟨(R u121 Z2548 121),(R Z5760 u127 127),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3806,(R (R Z7032 u52 52) u116 116),Z3806,Z3806⟩⟩⟩,⟨⟨⟨Z157,Z4194,(R (R (R Z7529 u28 28) u52 52) u116 116),Z157⟩,⟨(R (R Z992 u28 28) u52 52),(R Z5067 u84 84),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R u104 Z1952 104),Z5433,(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨(R u121 Z2962 121),Z6114,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4379 u93 93),(R (R (R Z7752 u28 28) u52 52) u116 116),(R u71 Z368 71)⟩,⟨Z1212,(R Z5163 u84 84),Z1212,Z1212⟩,⟨Z2189,(R (R Z5550 u93 93) u127 127),Z2189,Z2189⟩,⟨Z3375,Z6506,Z3375,Z3375⟩⟩,⟨⟨(R u76 Z591 76),Z4666,(R u76 Z591 76),(R u76 Z591 76)⟩,⟨Z1558,Z5265,Z1558,Z1558⟩,⟨(R (R u109 Z2345 109) u125 125),(R Z5642 u127 127),(R (R u109 Z2345 109) u125 125),(R (R u109 Z2345 109) u125 125)⟩,⟨Z3633,Z6823,Z3633,Z3633⟩⟩,⟨⟨(R Z784 u12 12),Z4963,(R Z784 u12 12),(R Z784 u12 12)⟩,⟨Z1750,(R Z5356 u90 90),Z1750,Z1750⟩,⟨Z2613,(R Z5787 u127 127),Z2613,Z2613⟩,⟨Z3840,Z7148,Z3840,Z3840⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3931,(R (R (R Z7255 u28 28) u52 52) u116 116),(R u65 Z21 65)⟩,⟨(R u65 Z840 65),Z4986,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1787,(R Z5379 u90 90),Z1787,Z1787⟩,⟨(R u126 Z2812 126),(R Z5856 u127 127),(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨Z247,(R Z4267 u90 90),(R (R Z7610 u52 52) u116 116),Z247⟩,⟨Z1105,(R (R Z5088 u84 84) u93 93),Z1105,Z1105⟩,⟨(R u104 Z2070 104),Z5492,(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨(R u121 Z3058 121),Z6222,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R Z461 u12 12),(R Z4414 u93 93),Z7802,(R Z461 u12 12)⟩,⟨(R u30 Z1294 30),(R Z5197 u90 90),(R u30 Z1294 30),(R u30 Z1294 30)⟩,⟨Z2237,(R Z5579 u93 93),Z2237,Z2237⟩,⟨Z3445,(R (R Z6646 u52 52) u116 116),Z3445,Z3445⟩⟩,⟨⟨(R u30 Z664 30),(R Z4911 u84 84),(R u30 Z664 30),(R u30 Z664 30)⟩,⟨(R u30 Z1620 30),(R Z5307 u117 117),(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨(R u109 Z2428 109),Z5687,(R u109 Z2428 109),(R u109 Z2428 109)⟩,⟨Z3715,(R (R Z6872 u52 52) u116 116),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4086,(R Z7358 u28 28),(R u1 Z38 1)⟩,⟨Z885,(R Z5017 u117 117),Z885,Z885⟩,⟨Z1827,(R Z5403 u90 90),Z1827,Z1827⟩,⟨Z2858,Z5970,Z2858,Z2858⟩⟩,⟨⟨(R u7 Z304 7),(R Z4302 u90 90),(R Z7688 u28 28),(R u7 Z304 7)⟩,⟨(R u7 Z1139 7),(R Z5116 u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2112 121),(R Z5518 u93 93),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u126 Z3205 126),Z6322,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z519,(R Z4466 u127 127),Z519,Z519⟩,⟨Z1389,Z5219,Z1389,Z1389⟩,⟨(R Z2264 u12 12),Z5598,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3515,Z6741,Z3515,Z3515⟩⟩,⟨⟨(R u7 Z710 7),Z4931,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1692 65),(R Z5325 u90 90),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2503 u128 128),Z5741,(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3778,Z6963,Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4150 u84 84),Z7483,(R u65 Z70 65)⟩,⟨Z942,(R Z5050 u127 127),Z942,Z942⟩,⟨(R Z1893 u45 45),(R Z5419 u93 93),(R Z1893 u45 45),(R Z1893 u45 45)⟩,⟨(R u57 Z2945 57),Z6042,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z336 7),Z4344,(R Z7733 u28 28),(R u7 Z336 7)⟩,⟨(R u71 Z1175 71),(R Z5145 u84 84),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2160 u58 58),(R Z5537 u93 93),(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨Z3335,(R Z6410 u28 28),Z3335,Z3335⟩⟩,⟨⟨(R u76 Z579 76),Z4566,(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R u62 (R u30 Z1507 30) 62),Z5238,(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨(R u76 Z2283 76),(R Z5621 u117 117),(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨Z3570,Z6800,Z3570,Z3570⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z4948 u90 90) u117 117),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1729,(R Z5342 u90 90),Z1729,Z1729⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z5773 u127 127),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3821,Z7060,Z3821,Z3821⟩⟩⟩,⟨⟨⟨Z164,Z4211,Z7561,Z164⟩,⟨Z1032,(R Z5071 u84 84),Z1032,Z1032⟩,⟨Z1956,Z5438,Z1956,Z1956⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6134,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4386 u93 93),(R (R (R Z7766 u28 28) u52 52) u116 116),(R u1 Z389 1)⟩,⟨Z1224,(R Z5176 u84 84),Z1224,Z1224⟩,⟨Z2196,(R (R Z5555 u93 93) u117 117),Z2196,Z2196⟩,⟨Z3384,(R Z6538 u28 28),Z3384,Z3384⟩⟩,⟨⟨(R u76 Z595 76),(R Z4696 u117 117),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1572,Z5271,Z1572,Z1572⟩,⟨(R u126 (R u109 Z2380 109) 126),(R (R Z5649 u117 117) u127 127),(R u126 (R u109 Z2380 109) 126),(R u126 (R u109 Z2380 109) 126)⟩,⟨Z3647,Z6833,Z3647,Z3647⟩⟩,⟨⟨(R u76 Z795 76),(R Z4968 u93 93),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1755,(R Z5361 u90 90),Z1755,Z1755⟩,⟨(R Z2637 u52 52),Z5802,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3860,(R (R Z7156 u52 52) u116 116),Z3860,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4050 u84 84),(R (R Z7263 u52 52) u116 116),(R u65 Z26 65)⟩,⟨(R u65 Z849 65),(R Z4990 u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1791,(R Z5384 u90 90),Z1791,Z1791⟩,⟨(R u126 Z2818 126),(R Z5863 u117 117),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z270,(R Z4278 u90 90),Z7627,Z270⟩,⟨Z1115,(R (R Z5102 u84 84) u93 93),Z1115,Z1115⟩,⟨(R u104 Z2074 104),(R Z5498 u127 127),(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨Z3071,Z6238,Z3071,Z3071⟩⟩,⟨⟨(R u76 Z470 76),(R (R Z4419 u93 93) u127 127),(R (R Z7817 u52 52) u116 116),(R u76 Z470 76)⟩,⟨Z1355,(R Z5202 u90 90),Z1355,Z1355⟩,⟨Z2241,(R (R (R Z5583 u93 93) u117 117) u127 127),Z2241,Z2241⟩,⟨Z3472,Z6698,Z3472,Z3472⟩⟩,⟨⟨Z680,(R (R Z4917 u84 84) u117 117),Z680,Z680⟩,⟨Z1649,(R Z5312 u127 127),Z1649,Z1649⟩,⟨(R (R Z2452 u103 103) u127 127),Z5696,(R (R Z2452 u103 103) u127 127),(R (R Z2452 u103 103) u127 127)⟩,⟨Z3729,(R (R Z6883 u52 52) u116 116),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4107 u117 117),(R (R Z7409 u52 52) u116 116),(R u1 Z42 1)⟩,⟨(R (R Z912 u84 84) u90 90),Z5022,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R (R Z1844 u40 40) u52 52),(R (R Z5407 u90 90) u127 127),(R (R Z1844 u40 40) u52 52),(R (R Z1844 u40 40) u52 52)⟩,⟨(R (R Z2876 u103 103) u127 127),Z5986,(R (R Z2876 u103 103) u127 127),(R (R Z2876 u103 103) u127 127)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4306 u90 90),(R (R Z7703 u52 52) u116 116),(R u7 Z317 7)⟩,⟨(R u7 Z1146 7),(R Z5121 u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 (R u109 Z2121 109) 121),(R Z5522 u93 93),(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,⟨(R (R Z3232 u61 61) u64 64),(R (R Z6342 u52 52) u116 116),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u76 Z525 76),Z4486,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1393,(R Z5224 u93 93),Z1393,Z1393⟩,⟨Z2270,(R Z5604 u117 117),Z2270,Z2270⟩,⟨Z3522,Z6761,Z3522,Z3522⟩⟩,⟨⟨(R u7 Z719 7),Z4935,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1700 65),(R (R Z5329 u90 90) u93 93),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u57 Z2515 57),(R Z5748 u117 117),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3784,Z6984,Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4170 u84 84),Z7497,(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z964 u84 84),(R Z5058 u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R (R Z1920 u103 103) u117 117),(R Z5424 u93 93),(R (R Z1920 u103 103) u117 117),(R (R Z1920 u103 103) u117 117)⟩,⟨(R u121 Z2949 121),(R Z6062 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u7 Z342 7),Z4360,(R (R (R Z7739 u28 28) u52 52) u116 116),(R u7 Z342 7)⟩,⟨Z1195,(R Z5151 u84 84),Z1195,Z1195⟩,⟨Z2173,(R (R Z5541 u93 93) u127 127),Z2173,Z2173⟩,⟨Z3351,Z6434,Z3351,Z3351⟩⟩,⟨⟨(R u76 Z583 76),Z4582,(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R u62 (R u30 Z1515 30) 62),Z5244,(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨(R u76 Z2287 76),Z5632,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3577,(R Z6808 u28 28),Z3577,Z3577⟩⟩,⟨⟨Z768,(R Z4952 u93 93),Z768,Z768⟩,⟨Z1736,(R Z5347 u90 90),Z1736,Z1736⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z5778 u127 127),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3827,Z7075,Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u76 Z182 76),(R Z4240 u117 117),(R (R Z7576 u52 52) u116 116),(R u76 Z182 76)⟩,⟨(R Z1072 u117 117),(R (R Z5075 u84 84) u90 90),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u104 Z1963 104),(R Z5453 u127 127),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u57 Z3020 57),Z6158,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4399 u93 93),Z7775,(R u65 Z418 65)⟩,⟨(R Z1231 u84 84),(R (R Z5183 u84 84) u117 117),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2207,(R Z5566 u93 93),Z2207,Z2207⟩,⟨Z3412,(R (R (R Z6562 u28 28) u52 52) u116 116),Z3412,Z3412⟩⟩,⟨⟨Z599,(R Z4716 u117 117),Z599,Z599⟩,⟨Z1584,Z5278,Z1584,Z1584⟩,⟨(R u126 Z2388 126),(R Z5659 u117 117),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3661,(R Z6840 u28 28),Z3661,Z3661⟩⟩,⟨⟨Z800,(R Z4973 u93 93),Z800,Z800⟩,⟨Z1759,(R Z5366 u90 90),Z1759,Z1759⟩,⟨(R Z2660 u116 116),(R Z5806 u127 127),(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3864,(R (R Z7168 u52 52) u116 116),Z3864,Z3864⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3881,Z7220,(R u1 Z7 1)⟩,⟨(R u1 Z814 1),(R (R Z4978 u93 93) u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1764,(R Z5371 u90 90),Z1764,Z1764⟩,⟨Z2732,Z5841,Z2732,Z2732⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4254 u90 90),(R Z7593 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1077,(R (R Z5081 u84 84) u90 90),Z1077,Z1077⟩,⟨(R u7 Z1992 7),Z5467,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z3031 57),Z6178,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4405 u93 93) u117 117),Z7791,(R u65 Z431 65)⟩,⟨(R u57 Z1239 57),(R (R (R Z5189 u84 84) u117 117) u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2220,(R (R Z5571 u93 93) u127 127),Z2220,Z2220⟩,⟨Z3424,Z6602,Z3424,Z3424⟩⟩,⟨⟨(R u109 Z632 109),(R Z4904 u84 84),(R u109 Z632 109),(R u109 Z632 109)⟩,⟨(R (R Z1603 u93 93) u127 127),Z5296,(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨Z2401,Z5666,Z2401,Z2401⟩,⟨Z3675,Z6852,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4062,(R (R Z7288 u52 52) u116 116),(R u65 Z31 65)⟩,⟨Z859,Z5006,Z859,Z859⟩,⟨(R Z1814 u103 103),(R (R Z5389 u90 90) u127 127),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2829,(R Z5869 u117 117),Z2829,Z2829⟩⟩,⟨⟨Z291,(R Z4291 u90 90),(R (R Z7641 u52 52) u116 116),Z291⟩,⟨(R Z1126 u94 94),(R (R Z5109 u84 84) u93 93),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u104 (R Z2079 u103 103) 104),(R Z5510 u93 93),(R u104 (R Z2079 u103 103) 104),(R u104 (R Z2079 u103 103) 104)⟩,⟨Z3107,(R (R Z6286 u52 52) u116 116),Z3107,Z3107⟩⟩,⟨⟨Z484,Z4427,Z7829,Z484⟩,⟨Z1369,(R (R Z5207 u90 90) u127 127),Z1369,Z1369⟩,⟨Z2247,Z5588,Z2247,Z2247⟩,⟨Z3500,Z6720,Z3500,Z3500⟩⟩,⟨⟨(R Z699 u94 94),Z4922,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R (R Z1658 u94 94) u128 128),(R Z5317 u90 90),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨(R (R (R Z2480 u40 40) u46 46) u64 64),Z5715,(R (R (R Z2480 u40 40) u46 46) u64 64),(R (R (R Z2480 u40 40) u46 46) u64 64)⟩,⟨Z3759,Z6925,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4126 u84 84) u90 90),(R (R Z7442 u52 52) u116 116),(R u65 Z63 65)⟩,⟨Z918,Z5037,Z918,Z918⟩,⟨(R u104 Z1851 104),(R (R Z5412 u90 90) u117 117),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R (R (R (R Z2904 u40 40) u52 52) u54 54) u64 64),Z6006,(R (R (R (R Z2904 u40 40) u52 52) u54 54) u64 64),(R (R (R (R Z2904 u40 40) u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4311 u90 90) u127 127),Z7711,(R u71 Z324 71)⟩,⟨(R u71 Z1163 71),(R Z5127 u84 84),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2136,(R (R Z5528 u93 93) u117 117),Z2136,Z2136⟩,⟨Z3319,Z6370,Z3319,Z3319⟩⟩,⟨⟨Z545,Z4514,Z545,Z545⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5230 u93 93),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u76 Z2275 76),Z5610,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨Z3546,Z6787,Z3546,Z3546⟩⟩,⟨⟨(R u71 Z733 71),(R Z4940 u90 90),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1715,(R (R Z5335 u90 90) u93 93),Z1715,Z1715⟩,⟨(R u121 Z2541 121),Z5754,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3801,Z7018,Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4184 u84 84),Z7518,(R u71 (R u65 Z126 65) 71)⟩,⟨Z973,(R Z5063 u84 84),Z973,Z973⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5429 u93 93),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u121 Z2956 121),Z6102,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4372 u93 93),(R (R (R Z7746 u28 28) u52 52) u116 116),(R u71 Z365 71)⟩,⟨Z1205,(R Z5158 u84 84),Z1205,Z1205⟩,⟨Z2186,(R (R Z5547 u93 93) u117 117),Z2186,Z2186⟩,⟨Z3359,Z6478,Z3359,Z3359⟩⟩,⟨⟨(R u76 Z588 76),Z4614,(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1553,(R Z5254 u117 117),Z1553,Z1553⟩,⟨(R u109 Z2336 109),(R Z5639 u117 117),(R u109 Z2336 109),(R u109 Z2336 109)⟩,⟨Z3611,(R (R Z6816 u52 52) u116 116),Z3611,Z3611⟩⟩,⟨⟨(R Z780 u12 12),Z4960,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1744,(R Z5352 u90 90),Z1744,Z1744⟩,⟨(R Z2610 u116 116),(R Z5784 u117 117),(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3833,(R (R (R Z7135 u28 28) u52 52) u116 116),Z3833,Z3833⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3885,(R Z7250 u28 28),(R u1 Z18 1)⟩,⟨(R u1 Z827 1),Z4982,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1770,(R Z5376 u90 90),Z1770,Z1770⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z5852 u127 127),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4260 u90 90) u93 93),(R (R Z7603 u52 52) u116 116),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1088,(R (R Z5085 u84 84) u90 90),Z1088,Z1088⟩,⟨(R u7 Z1997 7),(R Z5480 u127 127),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z3046 121),Z6202,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z450,(R Z4411 u93 93),(R (R Z7796 u52 52) u116 116),Z450⟩,⟨(R u121 Z1276 121),(R (R Z5194 u90 90) u93 93),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2230,(R (R Z5576 u93 93) u127 127),Z2230,Z2230⟩,⟨Z3430,Z6626,Z3430,Z3430⟩⟩,⟨⟨Z654,(R Z4908 u84 84),Z654,Z654⟩,⟨(R u30 Z1608 30),(R Z5303 u117 117),(R u30 Z1608 30),(R u30 Z1608 30)⟩,⟨Z2411,Z5673,Z2411,Z2411⟩,⟨Z3710,(R (R Z6861 u52 52) u116 116),Z3710,Z3710⟩⟩⟩,⟨⟨⟨Z35,(R Z4068 u93 93),Z7300,Z35⟩,⟨Z877,Z5014,Z877,Z877⟩,⟨Z1818,(R Z5400 u90 90),Z1818,Z1818⟩,⟨Z2836,Z5958,Z2836,Z2836⟩⟩,⟨⟨Z296,(R (R Z4298 u90 90) u117 117),Z7674,Z296⟩,⟨(R u7 Z1132 7),(R (R Z5113 u84 84) u93 93),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u57 Z2086 57),(R Z5515 u93 93),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R Z3121 u116 116),(R Z6310 u28 28),(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨(R Z515 u12 12),Z4444,Z7850,(R Z515 u12 12)⟩,⟨Z1376,Z5216,Z1376,Z1376⟩,⟨Z2254,Z5595,Z2254,Z2254⟩,⟨Z3506,Z6728,Z3506,Z3506⟩⟩,⟨⟨(R Z704 u94 94),Z4926,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R u1 Z1672 1),(R Z5322 u90 90),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u104 Z2491 104),Z5723,(R u104 Z2491 104),(R u104 Z2491 104)⟩,⟨Z3763,Z6942,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4135 u84 84) u93 93),Z7467,(R u65 Z67 65)⟩,⟨Z928,Z5045,Z928,Z928⟩,⟨(R u104 Z1862 104),(R (R Z5416 u90 90) u127 127),(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨(R u57 Z2939 57),Z6026,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z330 71),Z4332,Z7727,(R u71 Z330 71)⟩,⟨(R u71 Z1171 71),(R Z5138 u84 84),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2151,(R Z5532 u93 93),Z2151,Z2151⟩,⟨Z3326,(R (R Z6394 u52 52) u116 116),Z3326,Z3326⟩⟩,⟨⟨(R u76 Z576 76),Z4548,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1461,(R (R Z5234 u93 93) u127 127),Z1461,Z1461⟩,⟨Z2279,(R Z5616 u127 127),Z2279,Z2279⟩,⟨Z3564,Z6794,Z3564,Z3564⟩⟩,⟨⟨(R u71 Z742 71),(R Z4945 u90 90),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1724,(R (R (R Z5339 u90 90) u93 93) u127 127),Z1724,Z1724⟩,⟨(R Z2556 u117 117),Z5768,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3808,(R (R Z7034 u52 52) u116 116),Z3808,Z3808⟩⟩⟩,⟨⟨⟨Z160,(R Z4198 u93 93),(R (R Z7537 u52 52) u116 116),Z160⟩,⟨(R (R Z994 u28 28) u52 52),(R Z5068 u84 84),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨(R u104 Z1953 104),Z5434,(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨(R u121 Z2963 121),Z6118,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),(R Z4382 u93 93),(R (R (R Z7757 u28 28) u52 52) u116 116),(R u104 (R u71 Z369 71) 104)⟩,⟨Z1217,(R Z5172 u84 84),Z1217,Z1217⟩,⟨Z2191,(R Z5552 u93 93),Z2191,Z2191⟩,⟨Z3376,Z6518,Z3376,Z3376⟩⟩,⟨⟨(R u76 Z592 76),(R Z4670 u127 127),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1560,(R Z5267 u127 127),Z1560,Z1560⟩,⟨(R (R u109 Z2346 109) u125 125),Z5644,(R (R u109 Z2346 109) u125 125),(R (R u109 Z2346 109) u125 125)⟩,⟨Z3642,(R Z6829 u28 28),Z3642,Z3642⟩⟩,⟨⟨(R u76 Z785 76),(R Z4965 u127 127),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1752,(R Z5357 u90 90),Z1752,Z1752⟩,⟨Z2632,(R Z5788 u127 127),Z2632,Z2632⟩,⟨Z3854,(R (R Z7150 u52 52) u116 116),Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3935,Z7258,(R u65 Z22 65)⟩,⟨(R u65 Z843 65),(R Z4987 u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1788,(R Z5380 u90 90),Z1788,Z1788⟩,⟨(R u126 Z2813 126),(R Z5857 u117 117),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨Z267,(R Z4271 u90 90),Z7614,Z267⟩,⟨Z1108,(R Z5089 u84 84),Z1108,Z1108⟩,⟨(R u104 Z2071 104),(R Z5493 u127 127),(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨(R u121 Z3059 121),(R (R Z6226 u52 52) u116 116),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R Z462 u12 12),(R Z4415 u93 93),Z7812,(R Z462 u12 12)⟩,⟨(R u30 Z1305 30),(R Z5198 u90 90),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨Z2238,(R (R Z5580 u93 93) u127 127),Z2238,Z2238⟩,⟨Z3469,Z6658,Z3469,Z3469⟩⟩,⟨⟨(R u30 Z666 30),(R Z4912 u84 84),(R u30 Z666 30),(R u30 Z666 30)⟩,⟨Z1637,(R Z5308 u117 117),Z1637,Z1637⟩,⟨(R u109 Z2431 109),(R Z5689 u117 117),(R u109 Z2431 109),(R u109 Z2431 109)⟩,⟨Z3716,Z6878,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4094,(R (R (R Z7360 u28 28) u52 52) u116 116),(R u1 Z39 1)⟩,⟨Z897,Z5018,Z897,Z897⟩,⟨Z1833,(R (R Z5404 u90 90) u117 117),Z1833,Z1833⟩,⟨(R (R (R Z2872 u103 103) u117 117) u127 127),Z5974,(R (R (R Z2872 u103 103) u117 117) u127 127),(R (R (R Z2872 u103 103) u117 117) u127 127)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4303 u90 90),(R Z7690 u28 28),(R u7 Z306 7)⟩,⟨(R u7 Z1141 7),(R Z5117 u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 (R u109 Z2115 109) 121),(R Z5519 u93 93),(R u121 (R u109 Z2115 109) 121),(R u121 (R u109 Z2115 109) 121)⟩,⟨(R u126 Z3207 126),Z6326,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u76 Z520 76),Z4470,(R u76 Z520 76),(R u76 Z520 76)⟩,⟨Z1390,(R Z5221 u127 127),Z1390,Z1390⟩,⟨(R Z2266 u12 12),Z5599,(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨Z3517,Z6744,Z3517,Z3517⟩⟩,⟨⟨(R u7 Z713 7),Z4932,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1694 65),(R (R Z5326 u90 90) u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2507,(R Z5742 u127 127),Z2507,Z2507⟩,⟨Z3780,Z6964,Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4154 u84 84),(R (R Z7484 u52 52) u116 116),(R u65 Z71 65)⟩,⟨Z943,(R Z5051 u117 117),Z943,Z943⟩,⟨Z1894,(R Z5420 u93 93),Z1894,Z1894⟩,⟨(R u57 Z2946 57),Z6046,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z337 7),Z4346,(R Z7734 u28 28),(R u7 Z337 7)⟩,⟨Z1182,(R Z5146 u84 84),Z1182,Z1182⟩,⟨(R (R Z2161 u46 46) u58 58),(R (R Z5538 u93 93) u117 117),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3337,Z6418,Z3337,Z3337⟩⟩,⟨⟨(R u76 Z580 76),Z4570,(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R u62 (R u30 Z1509 30) 62),Z5240,(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨(R u76 Z2284 76),Z5622,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3572,Z6802,Z3572,Z3572⟩⟩,⟨⟨(R u71 Z749 71),(R Z4949 u90 90),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1732,(R Z5343 u90 90),Z1732,Z1732⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z5775 u117 117),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3823,Z7061,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z4231,(R (R Z7562 u52 52) u116 116),(R Z165 u12 12)⟩,⟨Z1044,(R (R Z5072 u84 84) u127 127),Z1044,Z1044⟩,⟨Z1957,(R Z5439 u117 117),Z1957,Z1957⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6138,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4388 u93 93),(R (R (R Z7768 u28 28) u52 52) u116 116),(R u1 Z392 1)⟩,⟨Z1228,(R Z5178 u84 84),Z1228,Z1228⟩,⟨Z2198,(R Z5556 u93 93),Z2198,Z2198⟩,⟨Z3385,(R Z6542 u28 28),Z3385,Z3385⟩⟩,⟨⟨(R u76 Z596 76),Z4700,(R u76 Z596 76),(R u76 Z596 76)⟩,⟨Z1574,Z5274,Z1574,Z1574⟩,⟨(R u126 (R u109 Z2382 109) 126),Z5650,(R u126 (R u109 Z2382 109) 126),(R u126 (R u109 Z2382 109) 126)⟩,⟨Z3649,Z6835,Z3649,Z3649⟩⟩,⟨⟨(R u76 Z796 76),(R Z4969 u93 93),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1756,(R (R Z5362 u90 90) u127 127),Z1756,Z1756⟩,⟨Z2655,(R Z5803 u117 117),Z2655,Z2655⟩,⟨Z3861,Z7157,Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4051 u84 84),(R (R Z7270 u52 52) u116 116),(R u65 Z27 65)⟩,⟨(R u65 Z851 65),Z4992,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1793,(R Z5385 u90 90),Z1793,Z1793⟩,⟨Z2825,(R Z5864 u117 117),Z2825,Z2825⟩⟩,⟨⟨Z271,(R Z4279 u90 90),(R (R Z7628 u52 52) u116 116),Z271⟩,⟨Z1118,(R (R Z5103 u84 84) u93 93),Z1118,Z1118⟩,⟨(R u104 Z2075 104),(R Z5502 u127 127),(R u104 Z2075 104),(R u104 Z2075 104)⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),Z6242,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z473,Z4421,Z7819,Z473⟩,⟨Z1358,(R Z5203 u90 90),Z1358,Z1358⟩,⟨Z2242,(R Z5584 u93 93),Z2242,Z2242⟩,⟨Z3473,(R (R Z6702 u52 52) u116 116),Z3473,Z3473⟩⟩,⟨⟨Z683,(R Z4918 u84 84),Z683,Z683⟩,⟨(R Z1653 u94 94),(R (R Z5313 u90 90) u93 93),(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨Z2454,(R (R Z5704 u117 117) u127 127),Z2454,Z2454⟩,⟨Z3732,Z6894,Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4114,(R (R Z7421 u52 52) u116 116),(R u1 Z43 1)⟩,⟨(R (R Z914 u84 84) u90 90),Z5023,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u104 Z1845 104),(R (R Z5408 u90 90) u117 117),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R (R (R Z2877 u103 103) u117 117) u127 127),(R Z5990 u28 28),(R (R (R Z2877 u103 103) u117 117) u127 127),(R (R (R Z2877 u103 103) u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4307 u90 90),Z7705,(R u71 Z318 71)⟩,⟨(R u7 Z1148 7),(R Z5122 u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2123 121),(R Z5523 u93 93),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R (R Z3233 u61 61) u64 64),Z6346,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u76 Z526 76),Z4490,(R u76 Z526 76),(R u76 Z526 76)⟩,⟨(R u76 Z1426 76),(R Z5225 u93 93),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2271,Z5605,Z2271,Z2271⟩,⟨Z3524,(R (R Z6762 u52 52) u116 116),Z3524,Z3524⟩⟩,⟨⟨(R u7 Z720 7),(R Z4936 u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1701 65),(R (R Z5330 u90 90) u93 93),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u57 Z2518 57),(R (R Z5749 u117 117) u127 127),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3786,(R (R Z6990 u52 52) u116 116),Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4172 u84 84),(R (R Z7499 u52 52) u116 116),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z966 u84 84),(R (R Z5059 u84 84) u93 93),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1924,(R Z5425 u93 93),Z1924,Z1924⟩,⟨(R u121 Z2951 121),Z6070,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z361 71),Z4362,(R Z7740 u28 28),(R u71 Z361 71)⟩,⟨Z1197,(R Z5152 u84 84),Z1197,Z1197⟩,⟨Z2177,(R Z5542 u93 93),Z2177,Z2177⟩,⟨Z3352,Z6438,Z3352,Z3352⟩⟩,⟨⟨(R u76 Z584 76),Z4594,(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R u62 (R u30 Z1516 30) 62),(R Z5246 u127 127),(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨(R u76 Z2288 76),(R Z5634 u117 117),(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨Z3579,Z6810,Z3579,Z3579⟩⟩,⟨⟨Z773,Z4954,Z773,Z773⟩,⟨Z1739,(R (R Z5348 u90 90) u117 117),Z1739,Z1739⟩,⟨Z2596,(R Z5779 u117 117),Z2596,Z2596⟩,⟨Z3828,Z7078,Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u76 Z185 76),Z4242,(R Z7578 u28 28),(R u76 Z185 76)⟩,⟨(R (R Z1073 u93 93) u117 117),(R (R Z5076 u84 84) u90 90),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R u104 Z1965 104),(R Z5460 u117 117),(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R u57 Z3021 57),(R (R Z6162 u52 52) u116 116),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4401 u93 93),Z7778,(R u65 Z421 65)⟩,⟨Z1232,(R Z5184 u84 84),Z1232,Z1232⟩,⟨Z2210,(R Z5567 u93 93),Z2210,Z2210⟩,⟨Z3413,(R Z6566 u28 28),Z3413,Z3413⟩⟩,⟨⟨Z620,(R (R Z4717 u117 117) u127 127),Z620,Z620⟩,⟨Z1585,Z5279,Z1585,Z1585⟩,⟨(R u126 Z2390 126),Z5661,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3663,(R Z6841 u28 28),Z3663,Z3663⟩⟩,⟨⟨(R u76 Z801 76),(R Z4974 u93 93),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨Z1760,(R Z5367 u90 90),Z1760,Z1760⟩,⟨(R Z2661 u116 116),(R Z5810 u127 127),(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3866,(R (R Z7170 u52 52) u116 116),Z3866,Z3866⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3882,(R (R Z7225 u52 52) u116 116),(R u1 Z13 1)⟩,⟨(R u1 Z817 1),Z4979,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1765,(R (R Z5372 u90 90) u127 127),Z1765,Z1765⟩,⟨Z2735,(R Z5842 u127 127),Z2735,Z2735⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4256 u90 90),(R Z7594 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u30 Z1078 30),(R (R Z5082 u84 84) u90 90),(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨(R u7 Z1993 7),(R Z5469 u117 117),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z3032 57),Z6182,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z436,(R (R Z4407 u93 93) u117 117),(R (R Z7792 u52 52) u116 116),Z436⟩,⟨(R u57 Z1248 57),(R Z5190 u84 84),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2222,(R (R Z5573 u93 93) u117 117),Z2222,Z2222⟩,⟨Z3425,Z6614,Z3425,Z3425⟩⟩,⟨⟨(R Z646 u93 93),(R (R Z4905 u84 84) u90 90),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R Z1604 u127 127),(R Z5297 u127 127),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2407,(R Z5668 u117 117),Z2407,Z2407⟩,⟨Z3677,(R (R Z6854 u52 52) u116 116),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4065 u93 93),(R (R Z7290 u52 52) u116 116),(R u65 Z32 65)⟩,⟨Z864,Z5010,Z864,Z864⟩,⟨Z1815,(R Z5397 u90 90),Z1815,Z1815⟩,⟨Z2830,(R (R Z5871 u117 117) u127 127),Z2830,Z2830⟩⟩,⟨⟨Z293,(R Z4294 u90 90),(R Z7643 u28 28),Z293⟩,⟨(R Z1127 u94 94),(R (R Z5110 u84 84) u93 93),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u104 (R Z2080 u103 103) 104),(R Z5511 u93 93),(R u104 (R Z2080 u103 103) 104),(R u104 (R Z2080 u103 103) 104)⟩,⟨(R (R Z3118 u116 116) u128 128),Z6294,(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨(R Z491 u90 90),Z4432,(R (R Z7830 u52 52) u116 116),(R Z491 u90 90)⟩,⟨Z1372,(R Z5208 u93 93),Z1372,Z1372⟩,⟨Z2248,Z5589,Z2248,Z2248⟩,⟨Z3501,Z6723,Z3501,Z3501⟩⟩,⟨⟨(R Z701 u94 94),(R Z4923 u93 93),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1659,(R Z5318 u90 90),Z1659,Z1659⟩,⟨(R u104 Z2482 104),(R Z5716 u127 127),(R u104 Z2482 104),(R u104 Z2482 104)⟩,⟨Z3760,Z6928,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4127 u84 84) u90 90),(R (R (R Z7451 u28 28) u52 52) u116 116),(R u65 Z64 65)⟩,⟨Z919,(R Z5038 u117 117),Z919,Z919⟩,⟨(R u104 Z1855 104),(R (R Z5413 u90 90) u117 117),(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨(R u104 Z2914 104),Z6014,(R u104 Z2914 104),(R u104 Z2914 104)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4316 u93 93),Z7714,(R u71 Z325 71)⟩,⟨(R u71 Z1165 71),(R Z5128 u84 84),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2138,(R Z5529 u93 93),Z2138,Z2138⟩,⟨Z3321,Z6374,Z3321,Z3321⟩⟩,⟨⟨(R u76 Z573 76),Z4530,(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R u30 Z1449 30),(R (R Z5231 u93 93) u117 117),(R u30 Z1449 30),(R u30 Z1449 30)⟩,⟨Z2276,Z5611,Z2276,Z2276⟩,⟨Z3547,Z6790,Z3547,Z3547⟩⟩,⟨⟨(R u71 Z736 71),(R Z4941 u90 90),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1717,(R (R (R Z5336 u90 90) u93 93) u117 117),Z1717,Z1717⟩,⟨(R u121 Z2542 121),Z5755,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3803,(R (R Z7020 u52 52) u116 116),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4191 u90 90),(R (R Z7520 u52 52) u116 116),(R u71 (R u65 Z127 65) 71)⟩,⟨Z976,(R Z5064 u84 84),Z976,Z976⟩,⟨(R (R (R Z1950 u40 40) u46 46) u54 54),Z5431,(R (R (R Z1950 u40 40) u46 46) u54 54),(R (R (R Z1950 u40 40) u46 46) u54 54)⟩,⟨(R u121 Z2957 121),Z6106,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4373 u93 93),(R Z7750 u28 28),(R u71 Z366 71)⟩,⟨Z1207,(R Z5159 u84 84),Z1207,Z1207⟩,⟨Z2187,(R Z5548 u93 93),Z2187,Z2187⟩,⟨Z3372,(R (R Z6486 u52 52) u116 116),Z3372,Z3372⟩⟩,⟨⟨(R u76 Z589 76),(R Z4618 u127 127),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨Z1554,Z5256,Z1554,Z1554⟩,⟨(R (R u109 Z2342 109) u125 125),Z5640,(R (R u109 Z2342 109) u125 125),(R (R u109 Z2342 109) u125 125)⟩,⟨Z3613,Z6817,Z3613,Z3613⟩⟩,⟨⟨(R Z781 u12 12),Z4961,(R Z781 u12 12),(R Z781 u12 12)⟩,⟨Z1746,(R Z5353 u90 90),Z1746,Z1746⟩,⟨Z2611,(R (R Z5785 u117 117) u127 127),Z2611,Z2611⟩,⟨Z3835,(R (R Z7143 u52 52) u116 116),Z3835,Z3835⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3886,(R Z7253 u28 28),(R u65 Z19 65)⟩,⟨(R u1 Z828 1),Z4984,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1771,(R Z5377 u90 90),Z1771,Z1771⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z5853 u117 117),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4262 u90 90),Z7608,(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1099 u54 54),(R (R Z5086 u84 84) u90 90),(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨(R u104 Z2067 104),Z5488,(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨(R u121 Z3047 121),Z6206,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z459,(R Z4412 u93 93),Z7799,Z459⟩,⟨(R u121 Z1277 121),(R Z5195 u90 90),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2233,(R (R Z5577 u93 93) u117 117),Z2233,Z2233⟩,⟨Z3441,Z6638,Z3441,Z3441⟩⟩,⟨⟨Z657,(R Z4909 u84 84),Z657,Z657⟩,⟨(R u30 Z1609 30),Z5304,(R u30 Z1609 30),(R u30 Z1609 30)⟩,⟨(R Z2423 u45 45),Z5674,(R Z2423 u45 45),(R Z2423 u45 45)⟩,⟨Z3712,Z6866,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4074,Z7303,(R u1 Z36 1)⟩,⟨Z879,Z5015,Z879,Z879⟩,⟨Z1820,(R Z5401 u90 90),Z1820,Z1820⟩,⟨Z2848,Z5962,Z2848,Z2848⟩⟩,⟨⟨Z297,(R (R Z4299 u90 90) u117 117),(R (R Z7683 u52 52) u116 116),Z297⟩,⟨(R u7 Z1135 7),(R (R (R Z5114 u84 84) u93 93) u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u57 Z2091 57),(R Z5516 u93 93),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R (R Z3123 u116 116) u128 128),Z6314,(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩⟩,⟨⟨(R Z517 u12 12),Z4450,(R (R Z7851 u52 52) u116 116),(R Z517 u12 12)⟩,⟨Z1384,Z5217,Z1384,Z1384⟩,⟨Z2256,Z5596,Z2256,Z2256⟩,⟨Z3509,(R (R Z6729 u52 52) u116 116),Z3509,Z3509⟩⟩,⟨⟨Z705,Z4927,Z705,Z705⟩,⟨(R u1 Z1674 1),(R (R Z5323 u90 90) u117 117),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u104 Z2495 104),(R Z5724 u127 127),(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨Z3775,(R (R Z6944 u52 52) u116 116),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4142 u84 84),(R (R Z7472 u52 52) u116 116),(R u65 Z68 65)⟩,⟨Z938,(R Z5046 u127 127),Z938,Z938⟩,⟨(R Z1868 u116 116),(R (R Z5417 u90 90) u127 127),(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R u57 Z2940 57),Z6030,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R (R u71 Z333 71) u103 103),Z4334,(R (R Z7728 u52 52) u116 116),(R (R u71 Z333 71) u103 103)⟩,⟨(R u71 Z1172 71),(R Z5142 u84 84),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z5533 u93 93),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3328,Z6398,Z3328,Z3328⟩⟩,⟨⟨(R u76 Z577 76),Z4554,(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R Z1473 u61 61),Z5236,(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R u76 Z2281 76),Z5618,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3568,(R Z6796 u28 28),Z3568,Z3568⟩⟩,⟨⟨(R u71 Z745 71),(R Z4946 u90 90),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1725,(R Z5340 u90 90),Z1725,Z1725⟩,⟨Z2560,(R Z5770 u117 117),Z2560,Z2560⟩,⟨Z3809,Z7050,Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4199 u93 93),(R (R Z7544 u52 52) u116 116),(R Z162 u12 12)⟩,⟨(R (R Z996 u28 28) u52 52),(R (R Z5069 u84 84) u117 117),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R u104 Z1954 104),Z5436,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R (R u121 Z2964 121) u125 125),Z6122,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R Z4384 u93 93),(R Z7763 u28 28),(R u104 (R u71 Z370 71) 104)⟩,⟨Z1222,(R Z5173 u84 84),Z1222,Z1222⟩,⟨Z2193,(R Z5553 u93 93),Z2193,Z2193⟩,⟨Z3378,(R (R Z6526 u52 52) u116 116),Z3378,Z3378⟩⟩,⟨⟨(R u76 Z593 76),Z4682,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1566,Z5268,Z1566,Z1566⟩,⟨(R (R u109 Z2347 109) u125 125),(R Z5646 u127 127),(R (R u109 Z2347 109) u125 125),(R (R u109 Z2347 109) u125 125)⟩,⟨Z3644,Z6831,Z3644,Z3644⟩⟩,⟨⟨(R u76 Z790 76),(R Z4966 u93 93),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1753,(R (R Z5359 u90 90) u117 117),Z1753,Z1753⟩,⟨Z2633,Z5796,Z2633,Z2633⟩,⟨Z3858,Z7154,Z3858,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3939,Z7261,(R u65 Z23 65)⟩,⟨(R u65 Z845 65),Z4988,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1789,(R (R Z5381 u90 90) u127 127),Z1789,Z1789⟩,⟨(R u126 Z2815 126),(R (R Z5859 u117 117) u127 127),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z268,(R Z4274 u90 90),(R (R Z7616 u52 52) u116 116),Z268⟩,⟨Z1112,(R Z5096 u84 84),Z1112,Z1112⟩,⟨(R u104 Z2072 104),(R Z5495 u117 117),(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨(R u121 Z3060 121),Z6230,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R Z464 u12 12),(R Z4416 u93 93),(R (R Z7813 u52 52) u116 116),(R Z464 u12 12)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5199 u90 90),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2239,(R (R Z5581 u93 93) u117 117),Z2239,Z2239⟩,⟨Z3470,(R (R Z6666 u52 52) u116 116),Z3470,Z3470⟩⟩,⟨⟨(R u30 Z669 30),(R Z4914 u84 84),(R u30 Z669 30),(R u30 Z669 30)⟩,⟨Z1638,(R (R Z5309 u117 117) u127 127),Z1638,Z1638⟩,⟨Z2434,Z5691,Z2434,Z2434⟩,⟨Z3719,(R (R Z6879 u52 52) u116 116),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4098,(R (R Z7393 u52 52) u116 116),(R u1 Z40 1)⟩,⟨Z909,Z5019,Z909,Z909⟩,⟨(R (R Z1839 u40 40) u52 52),(R Z5405 u90 90),(R (R Z1839 u40 40) u52 52),(R (R Z1839 u40 40) u52 52)⟩,⟨(R (R Z2874 u103 103) u117 117),Z5978,(R (R Z2874 u103 103) u117 117),(R (R Z2874 u103 103) u117 117)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4304 u90 90),(R Z7693 u28 28),(R u7 Z314 7)⟩,⟨(R u7 Z1143 7),(R Z5118 u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 Z2117 121),(R (R Z5520 u93 93) u127 127),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),Z6334,(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩⟩,⟨⟨(R u76 Z522 76),Z4474,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1391,(R Z5222 u93 93),Z1391,Z1391⟩,⟨(R Z2268 u12 12),Z5601,(R Z2268 u12 12),(R Z2268 u12 12)⟩,⟨Z3519,(R (R Z6746 u52 52) u116 116),Z3519,Z3519⟩⟩,⟨⟨(R u7 Z714 7),(R Z4933 u117 117),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1695 65),(R (R Z5327 u90 90) u93 93),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u57 Z2509 57),Z5744,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3782,(R (R Z6969 u52 52) u116 116),Z3782,Z3782⟩⟩⟩,⟨⟨⟨Z88,(R Z4162 u84 84),Z7485,Z88⟩,⟨Z958,(R (R Z5053 u117 117) u127 127),Z958,Z958⟩,⟨(R Z1897 u45 45),(R Z5421 u93 93),(R Z1897 u45 45),(R Z1897 u45 45)⟩,⟨(R u57 Z2947 57),Z6050,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z339 7),Z4350,(R Z7737 u28 28),(R u7 Z339 7)⟩,⟨Z1189,(R Z5148 u84 84),Z1189,Z1189⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z5539 u93 93),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3339,Z6422,Z3339,Z3339⟩⟩,⟨⟨(R u76 Z581 76),(R Z4575 u117 117),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R u62 (R u30 Z1510 30) 62),Z5241,(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨Z2285,Z5623,Z2285,Z2285⟩,⟨Z3574,(R (R Z6804 u52 52) u116 116),Z3574,Z3574⟩⟩,⟨⟨(R u71 Z751 71),(R Z4950 u90 90),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1734,(R Z5345 u90 90),Z1734,Z1734⟩,⟨(R (R Z2584 u52 52) u58 58),Z5776,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,⟨Z3824,Z7064,Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z4236,(R (R Z7564 u52 52) u116 116),(R Z166 u12 12)⟩,⟨Z1046,(R (R Z5073 u84 84) u90 90),Z1046,Z1046⟩,⟨(R u104 Z1961 104),Z5440,(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨Z3018,Z6142,Z3018,Z3018⟩⟩,⟨⟨(R u1 Z398 1),(R Z4394 u93 93),Z7772,(R u1 Z398 1)⟩,⟨(R Z1229 u84 84),(R Z5181 u84 84),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2200,(R Z5557 u93 93),Z2200,Z2200⟩,⟨Z3386,(R Z6554 u28 28),Z3386,Z3386⟩⟩,⟨⟨(R u76 Z597 76),Z4702,(R u76 Z597 76),(R u76 Z597 76)⟩,⟨Z1577,Z5275,Z1577,Z1577⟩,⟨(R u126 (R u109 Z2384 109) 126),(R Z5651 u127 127),(R u126 (R u109 Z2384 109) 126),(R u126 (R u109 Z2384 109) 126)⟩,⟨Z3651,(R (R Z6837 u52 52) u116 116),Z3651,Z3651⟩⟩,⟨⟨(R u76 Z797 76),(R Z4970 u93 93),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1757,(R Z5363 u90 90),Z1757,Z1757⟩,⟨Z2658,Z5804,Z2658,Z2658⟩,⟨Z3862,Z7162,Z3862,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4057 u90 90),Z7274,(R u65 Z28 65)⟩,⟨(R u65 Z853 65),Z4995,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1799,(R (R Z5386 u90 90) u117 117),Z1799,Z1799⟩,⟨Z2826,(R (R Z5865 u117 117) u127 127),Z2826,Z2826⟩⟩,⟨⟨Z272,(R Z4286 u90 90),(R (R Z7630 u52 52) u116 116),Z272⟩,⟨Z1121,(R (R Z5104 u84 84) u93 93),Z1121,Z1121⟩,⟨(R u104 Z2076 104),(R (R Z5505 u117 117) u127 127),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z6254 u28 28),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u76 Z477 76),Z4422,(R (R Z7821 u52 52) u116 116),(R u76 Z477 76)⟩,⟨(R Z1363 u28 28),(R (R Z5204 u90 90) u117 117),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2243,(R (R Z5585 u93 93) u127 127),Z2243,Z2243⟩,⟨Z3477,(R (R Z6710 u52 52) u116 116),Z3477,Z3477⟩⟩,⟨⟨Z689,(R Z4919 u84 84),Z689,Z689⟩,⟨(R (R Z1654 u94 94) u128 128),(R Z5314 u90 90),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨Z2461,(R Z5707 u127 127),Z2461,Z2461⟩,⟨Z3756,Z6897,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4118 u127 127),Z7426,(R u1 Z44 1)⟩,⟨(R Z915 u90 90),Z5026,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1846,(R Z5409 u90 90),Z1846,Z1846⟩,⟨Z2878,Z5994,Z2878,Z2878⟩⟩,⟨⟨(R u71 Z319 71),(R Z4308 u90 90),Z7706,(R u71 Z319 71)⟩,⟨(R u7 Z1149 7),(R (R Z5123 u84 84) u117 117),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 Z2125 121),(R Z5525 u93 93),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R (R Z3234 u61 61) u64 64),Z6350,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u76 Z529 76),Z4494,(R u76 Z529 76),(R u76 Z529 76)⟩,⟨Z1427,(R Z5226 u93 93),Z1427,Z1427⟩,⟨(R u76 Z2272 76),Z5606,(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨Z3528,Z6780,Z3528,Z3528⟩⟩,⟨⟨(R u7 Z722 7),(R Z4937 u90 90),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1704 65),(R (R Z5331 u90 90) u93 93),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u57 Z2521 57),Z5750,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3787,(R Z6993 u28 28),Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4176 u84 84) u117 117),(R (R Z7510 u52 52) u116 116),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z967 u84 84),(R Z5060 u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1931,(R Z5426 u93 93),Z1931,Z1931⟩,⟨(R u121 Z2952 121),Z6074,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4365 u127 127),(R Z7741 u28 28),(R u71 Z362 71)⟩,⟨Z1200,(R (R Z5153 u84 84) u117 117),Z1200,Z1200⟩,⟨Z2180,(R Z5544 u93 93),Z2180,Z2180⟩,⟨Z3353,(R (R Z6442 u52 52) u116 116),Z3353,Z3353⟩⟩,⟨⟨(R u76 Z585 76),Z4598,(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R u62 (R u30 Z1518 30) 62),Z5247,(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨Z2289,Z5635,Z2289,Z2289⟩,⟨Z3591,Z6811,Z3591,Z3591⟩⟩,⟨⟨Z774,Z4956,Z774,Z774⟩,⟨Z1740,(R Z5349 u90 90),Z1740,Z1740⟩,⟨Z2605,Z5780,Z2605,Z2605⟩,⟨Z3829,(R (R Z7105 u52 52) u116 116),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4246,Z7584,(R Z190 u84 84)⟩,⟨(R (R Z1074 u93 93) u117 117),(R (R Z5077 u84 84) u90 90),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u104 Z1966 104),Z5461,(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u57 Z3022 57),Z6166,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4402 u93 93),Z7779,(R u65 Z422 65)⟩,⟨(R Z1233 u84 84),(R (R Z5186 u84 84) u127 127),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨Z2212,(R (R Z5568 u93 93) u117 117),Z2212,Z2212⟩,⟨Z3415,Z6570,Z3415,Z3415⟩⟩,⟨⟨(R Z621 u45 45),Z4722,(R Z621 u45 45),(R Z621 u45 45)⟩,⟨(R Z1600 u93 93),(R Z5284 u127 127),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R u126 Z2391 126),(R Z5662 u127 127),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3668,(R Z6844 u28 28),Z3668,Z3668⟩⟩,⟨⟨(R u76 Z803 76),(R (R Z4975 u93 93) u117 117),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1761,(R Z5368 u90 90),Z1761,Z1761⟩,⟨(R Z2662 u116 116),(R Z5815 u127 127),(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3868,Z7171,Z3868,Z3868⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31542 ok31542)
