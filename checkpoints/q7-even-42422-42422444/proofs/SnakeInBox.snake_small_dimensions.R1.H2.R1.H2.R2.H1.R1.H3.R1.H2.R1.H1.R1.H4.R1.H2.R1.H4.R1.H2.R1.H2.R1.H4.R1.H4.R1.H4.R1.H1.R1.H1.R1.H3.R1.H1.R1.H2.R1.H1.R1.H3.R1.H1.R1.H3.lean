import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def s25932 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 7379517368183718068248) (lf 57349) (lf 57349)) (node (lf 105563922038928) (lf 1026926274868363328) (lf 105563922038928) (lf 105563922038928)) (node (lf 127007083520195) (lf 8191327228716233981974) (lf 127007083520195) (lf 127007083520195)) (lf 16175194321)) (node (node (lf 7379382255801213173892) (lf 105558217064476) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 8633913991695749628042) (lf 15301640288) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 6375989319) (lf 8191210142822503530532) (lf 6375989319) (lf 6375989319)) (lf 3260681)) (node (node (lf 1543675923) (lf 136350985551916) (lf 1543675923) (lf 1543675923)) (node (lf 12148170899) (lf 7453178234893030866952) (lf 12148170899) (lf 12148170899)) (node (lf 50033282596890) (lf 122059750096976) (lf 50033282596890) (lf 50033282596890)) (lf 3211591)) (node (node (lf 972865490711117960) (lf 9150485880549023481910) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 106115691372719) (lf 130851279847436) (lf 106115691372719) (lf 106115691372719)) (lf 1892581) (lf 1116998270033264704))) (node (node (node (lf 1597573) (lf 900803494398197784) (lf 1597573) (lf 1597573)) (node (lf 55528894275589) (lf 1117002666804346952) (lf 55528894275589) (lf 55528894275589)) (node (lf 48933703852041) (lf 111061009776666) (lf 48933703852041) (lf 48933703852041)) (lf 135255098540210)) (node (node (lf 774698310208405636) (lf 131948912148508) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 96768634421388) (lf 139653681234026) (lf 96768634421388) (lf 96768634421388)) (node (lf 62127843434569) (lf 7969930279830390702118) (lf 62127843434569) (lf 62127843434569)) (lf 3195157)) (node (node (lf 29139004465157) (lf 9150404814656219037748) (lf 29139004465157) (lf 29139004465157)) (node (lf 12148048020) (lf 122054918258696) (lf 12148048020) (lf 12148048020)) (node (lf 53332690018337) (lf 8191246189211708604484) (lf 53332690018337) (lf 53332690018337)) (lf 3211615)) (node (node (lf 18143888187405) (lf 1080963973643976758) (lf 18143888187405) (lf 18143888187405)) (node (lf 9371810785588483047582) (lf 6272631656766815633428) (lf 9371810785588483047582) (lf 9371810785588483047582)) (lf 60480320978986) (lf 15301959780))) (node (node (node (lf 1409392645) (lf 131951596797976) (lf 1409392645) (lf 1409392645)) (node (lf 10847144907794593103878) (lf 9150611991234194735176) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 13490495625) (lf 96767761055776) (lf 13490495625) (lf 13490495625)) (lf 8121139288)) (node (node (lf 1302667) (lf 1117018059967332380) (lf 1302667) (lf 1302667)) (node (lf 12819226795) (lf 1035953265466703968) (lf 12819226795) (lf 12819226795)) (node (lf 1080978823360086160) (lf 108863462883376) (lf 1080978823360086160) (lf 1080978823360086160)) (lf 3211553)) (node (node (lf 10256632915856606773254) (lf 1144013269854945332) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 9076653868811560468630) (lf 7453151215494289850380) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 15772459235) (lf 83572212580376)) (node (node (lf 6375858207) (lf 109963645616186) (lf 6375858207) (lf 6375858207)) (node (lf 5033730115) (lf 7453340371076686266388) (lf 5033730115) (lf 5033730115)) (lf 62129856897071) (lf 125353654517856))) (node (node (node (lf 73735) (lf 9150666008041444212760) (lf 73735) (lf 73735)) (node (lf 1351817) (lf 131948912312396) (lf 1351817) (lf 1351817)) (node (lf 1053955576127045770) (lf 7969903254934091546656) (lf 1053955576127045770) (lf 1053955576127045770)) (lf 140204243271870)) (node (node (lf 3288473609) (lf 7084387488397454164012) (lf 3288473609) (lf 3288473609)) (node (lf 12953460909) (lf 9372026978707803340900) (lf 12953460909) (lf 12953460909)) (node (lf 66526963769417) (lf 108864805060676) (lf 66526963769417) (lf 66526963769417)) (lf 3244337)) (node (node (lf 48930482233365) (lf 7379535399074901999670) (lf 48930482233365) (lf 48930482233365)) (node (lf 855786745484361882) (lf 90169349013516) (lf 855786745484361882) (lf 855786745484361882)) (lf 125909249589412) (lf 12080021515)) (node (node (lf 53328528777241) (lf 9371981919621785370682) (lf 53328528777241) (lf 53328528777241)) (node (lf 97926681079912863791333380) (lf 107762206408726) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 131407411994799) (lf 1143997876691763224)))) (node (node (node (node (lf 548869) (lf 9371765728147973521432) (lf 548869) (lf 548869)) (node (lf 3422855203) (lf 1116998268757999680) (lf 3422855203) (lf 3422855203)) (node (lf 1035941177416278150) (lf 7453205266386399789082) (lf 1035941177416278150) (lf 1035941177416278150)) (lf 974947)) (node (node (lf 614411) (lf 1026926274868150300) (lf 614411) (lf 614411)) (node (lf 24741897609229) (lf 16643981408) (lf 24741897609229) (lf 24741897609229)) (node (lf 14027448519) (lf 7453250308979743342630) (lf 14027448519) (lf 14027448519)) (lf 3195149)) (node (node (lf 10134659219) (lf 1035922479141044268) (lf 10134659219) (lf 10134659219)) (node (lf 12550824099) (lf 91268592222216) (lf 12550824099) (lf 12550824099)) (node (lf 69825498701903) (lf 130856782774366) (lf 69825498701903) (lf 69825498701903)) (lf 3342663)) (node (node (lf 32437673615379) (lf 1116992771199696950) (lf 32437673615379) (lf 32437673615379)) (node (lf 140200686117023) (lf 7453376395475658784780) (lf 140200686117023) (lf 140200686117023)) (lf 1892553) (lf 1080973871060746312))) (node (node (node (lf 1204363) (lf 8633977029991542095896) (lf 1204363) (lf 1204363)) (node (lf 12148056227) (lf 126457259802696) (lf 12148056227) (lf 12148056227)) (node (lf 110514274869385) (lf 8191210137324945391642) (lf 110514274869385) (lf 110514274869385)) (lf 8121147447)) (node (node (lf 139275) (lf 15301640220) (lf 139275) (lf 139275)) (node (lf 4228259887) (lf 125351037239386) (lf 4228259887) (lf 4228259887)) (node (lf 62128917192781) (lf 7969786166841337839658) (lf 62128917192781) (lf 62128917192781)) (lf 3162391)) (node (node (lf 99516071190675) (lf 864790090541957172) (lf 99516071190675) (lf 99516071190675)) (node (lf 531458844581576742) (lf 7674728314962298044424) (lf 531458844581576742) (lf 531458844581576742)) (node (lf 53332622901280) (lf 7969930297422576746566) (lf 53332622901280) (lf 53332622901280)) (lf 3162479)) (node (node (lf 15944663597068) (lf 8486529194683838267446) (lf 15944663597068) (lf 15944663597068)) (node (lf 4362584112) (lf 7453232284685629177876) (lf 4362584112) (lf 4362584112)) (lf 130857656139978) (lf 16643981319))) (node (node (node (lf 4630683653) (lf 1026904284635856920) (lf 4630683653) (lf 4630683653)) (node (lf 12282355879) (lf 9150639012831959007304) (lf 12282355879) (lf 12282355879)) (node (lf 14564270217) (lf 111061412429856) (lf 14564270217) (lf 14564270217)) (lf 16712122584)) (node (node (lf 1433735) (lf 1144050653250650140) (lf 1433735) (lf 1433735)) (node (lf 1450033) (lf 1117019159478976608) (lf 1450033) (lf 1450033)) (node (lf 1728707) (lf 122057602613296) (lf 1728707) (lf 1728707)) (lf 3162407)) (node (node (lf 711652314142883974) (lf 126455917625396) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 34088820293674) (lf 6272586616372495335436) (lf 34088820293674) (lf 34088820293674)) (lf 15504007363) (lf 229387)) (node (node (lf 14966595743) (lf 1080966172667117626) (lf 14966595743) (lf 14966595743)) (node (lf 14161584323) (lf 8191264177221939052564) (lf 14161584323) (lf 14161584323)) (lf 69826438291535) (lf 1144039658738401380))) (node (node (node (lf 1122439) (lf 1035922479140667420) (lf 1122439) (lf 1122439)) (node (lf 58827831877675) (lf 1117018059967332428) (lf 58827831877675) (lf 58827831877675)) (node (lf 44535388872717) (lf 91270471270436) (lf 44535388872717) (lf 44535388872717)) (lf 3162371)) (node (node (lf 5436219409) (lf 8412580083304722071596) (lf 5436219409) (lf 5436219409)) (node (lf 12953460881) (lf 9372063008604333998182) (lf 12953460881) (lf 12953460881)) (node (lf 1549291054346862616) (lf 122058944790596) (lf 1549291054346862616) (lf 1549291054346862616)) (lf 3211583)) (node (node (lf 84122774184073) (lf 8412553067204515938358) (lf 84122774184073) (lf 84122774184073)) (node (lf 35738356211743) (lf 93467883945996) (lf 35738356211743) (lf 35738356211743)) (lf 531485236082262086) (lf 12214255627)) (node (node (lf 53330676293657) (lf 9371846814931498893376) (lf 53330676293657) (lf 53330676293657)) (node (lf 13490495621) (lf 118757322850326) (lf 13490495621) (lf 13490495621)) (lf 9372026984762366017742) (lf 774702703892070424)))) (node (node (node (node (lf 286739) (lf 9371783742546483036184) (lf 286739) (lf 286739)) (node (lf 15235063971) (lf 9371972915721065496640) (lf 15235063971) (lf 15235063971)) (node (lf 48933166964805) (lf 7453223280784909303834) (lf 48933166964805) (lf 48933166964805)) (lf 811059)) (node (node (lf 1663115) (lf 1144019866924613660) (lf 1663115) (lf 1663115)) (node (lf 97318390292645) (lf 136354743648356) (lf 97318390292645) (lf 97318390292645)) (node (lf 14966972619) (lf 107763280150566) (lf 14966972619) (lf 14966972619)) (lf 3326221)) (node (node (lf 12013723795) (lf 9150611975841031946284) (lf 12013723795) (lf 12013723795)) (node (lf 3557179412) (lf 96766150443016) (lf 3557179412) (lf 3557179412)) (node (lf 12913288357932668928030) (lf 8191264200311683235902) (lf 12913288357932668928030) (lf 12913288357932668928030)) (lf 3178833)) (node (node (lf 85232590957989897410068490) (lf 126456051843126) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 140200551866543) (lf 84672327663636) (lf 140200551866543) (lf 140200551866543)) (lf 16712081609) (lf 9328918604))) (node (node (node (lf 1597587) (lf 1035911484024651800) (lf 1597587) (lf 1597587)) (node (lf 11611185285) (lf 139651399532616) (lf 11611185285) (lf 11611185285)) (node (lf 14564270279) (lf 8191291202118238208026) (lf 14564270279) (lf 14564270279)) (lf 17114800375)) (node (node (lf 385031) (lf 131948912263196) (lf 385031) (lf 385031)) (node (lf 7449468971) (lf 136347495694426) (lf 7449468971) (lf 7449468971)) (node (lf 101553901350691461298487312) (lf 114360618450986) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 3293463)) (node (node (lf 12147925125) (lf 900818887560986676) (lf 12147925125) (lf 12147925125)) (node (lf 100617327796375) (lf 7969885227341442498568) (lf 100617327796375) (lf 100617327796375)) (node (lf 6913040483) (lf 8191327260602071187536) (lf 6913040483) (lf 6913040483)) (lf 3187075)) (node (node (lf 2214846487) (lf 9372062982216054931510) (lf 2214846487) (lf 2214846487)) (node (lf 106115691323553) (lf 96766955749396) (lf 106115691323553) (lf 106115691323553)) (lf 1071985919098699946) (lf 17046757502))) (node (node (node (lf 13221568645) (lf 1116976278525444120) (lf 13221568645) (lf 13221568645)) (node (lf 11879637157) (lf 15301640268) (lf 11879637157) (lf 11879637157)) (node (lf 58829174317131) (lf 130852622024736) (lf 58829174317131) (lf 58829174317131)) (lf 69826908110910)) (node (node (lf 1695919) (lf 6863008545114027376684) (lf 1695919) (lf 1695919)) (node (lf 62126769446929) (lf 1144046255204073568) (lf 62126769446929) (lf 62126769446929)) (node (lf 1728709) (lf 8191327243009885143088) (lf 1728709) (lf 1728709)) (lf 3309863)) (node (node (lf 1253401) (lf 139650057355316) (lf 1253401) (lf 1253401)) (node (lf 105015911276715) (lf 7453178237092054122508) (lf 105015911276715) (lf 105015911276715)) (lf 8634112179769926238370) (lf 131950724382748)) (node (node (lf 12819095703) (lf 126456320278586) (lf 12819095703) (lf 12819095703)) (node (lf 15235342531) (lf 87970996813846) (lf 15235342531) (lf 15235342531)) (lf 140203907735787) (lf 1117024658312331376))) (node (node (node (lf 1122313) (lf 98962489376796) (lf 1122313) (lf 1122313)) (node (lf 90068884532267569981440010) (lf 1117024657037197388) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1695823) (lf 7969786163542802956324) (lf 1695823) (lf 1695823)) (lf 3252619)) (node (node (lf 14026940557) (lf 9150485875051465343020) (lf 14026940557) (lf 14026940557)) (node (lf 1466419) (lf 76974940848136) (lf 1466419) (lf 1466419)) (node (lf 14564270233) (lf 118760544075846) (lf 14564270233) (lf 14564270233)) (lf 3350935)) (node (node (lf 119307280507017) (lf 864791189114060854) (lf 119307280507017) (lf 119307280507017)) (node (lf 69823216705591) (lf 7674638245168773726220) (lf 69823216705591) (lf 69823216705591)) (lf 16577847527) (lf 12483387450)) (node (node (lf 87046201075363972919787536) (lf 12885688384) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 56629748359235) (lf 8191210135125922136086) (lf 56629748359235) (lf 56629748359235)) (lf 9372026984762097385646) (lf 8855211858086892765208)))) (node (node (node (node (lf 1106053) (lf 9150449835259330035736) (lf 1106053) (lf 1106053)) (node (lf 8338730055520019054755) (lf 9150666030031676768320) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 48933166964745) (lf 7453250302382673575962) (lf 48933166964745) (lf 48933166964745)) (lf 2023603)) (node (node (lf 81000833945388945089052676) (lf 109957605818396) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 792728653582860428) (lf 136354877866086) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 16040845519) (lf 118758396592166) (lf 16040845519) (lf 16040845519)) (lf 3260687)) (node (node (lf 1220629) (lf 9372062976718496792620) (lf 1220629) (lf 1220629)) (node (lf 12148162724) (lf 108860778528776) (lf 12148162724) (lf 12148162724)) (node (lf 139652943691934) (lf 8191327250706466537534) (lf 139652943691934) (lf 139652943691934)) (lf 3293521)) (node (node (lf 837756402512576650) (lf 139650191573046) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 7084410014100092207262) (lf 87970862596116) (lf 7084410014100092207262) (lf 7084410014100092207262)) (lf 1117024664420122824) (lf 1106016))) (node (node (node (lf 872488965) (lf 10201333784) (lf 872488965) (lf 872488965)) (node (lf 125905692565637) (lf 1026930672914923592) (lf 125905692565637) (lf 125905692565637)) (node (lf 14027399365) (lf 7453232291282698944544) (lf 14027399365) (lf 14027399365)) (lf 17114783927)) (node (node (lf 1187975) (lf 131948912312348) (lf 1187975) (lf 1187975)) (node (lf 11879702699) (lf 1117018059967332442) (lf 11879702699) (lf 11879702699)) (node (lf 131955422773448) (lf 8191210146121038413866) (lf 131955422773448) (lf 131955422773448)) (lf 3244315)) (node (node (lf 30238650343447) (lf 12080218164) (lf 30238650343447) (lf 30238650343447)) (node (lf 1107989974220161190) (lf 8191327221019652587528) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 6913024067) (lf 837753102903230488)) (node (node (lf 4228112411) (lf 8412580091001303466042) (lf 4228112411) (lf 4228112411)) (node (lf 106115624206496) (lf 111060607123476) (lf 106115624206496) (lf 106115624206496)) (lf 62129856929871) (lf 9328918618))) (node (node (node (lf 11074183301) (lf 9371972893730832941080) (lf 11074183301) (lf 11074183301)) (node (lf 1450151) (lf 16643981388) (lf 1450151) (lf 1450151)) (node (lf 129206509461699) (lf 8191210140623480274976) (lf 129206509461699) (lf 129206509461699)) (lf 140204310388927)) (node (node (lf 2214731789) (lf 819749696624312364) (lf 2214731789) (lf 2214731789)) (node (lf 11879702701) (lf 9150621013826612281444) (lf 11879702701) (lf 11879702701)) (node (lf 14564237461) (lf 114361960628286) (lf 14564237461) (lf 14564237461)) (lf 3260715)) (node (node (lf 18143619768329) (lf 1080962874132398132) (lf 18143619768329) (lf 18143619768329)) (node (lf 104466155454634) (lf 7453205258689818394636) (lf 104466155454634) (lf 104466155454634)) (lf 6778798116) (lf 94567328907308)) (node (node (lf 1318945) (lf 1080966172667232314) (lf 1318945) (lf 1318945)) (node (lf 1613893) (lf 91269531746326) (lf 1613893) (lf 1613893)) (lf 140203907735759) (lf 1026904284635299864))) (node (node (node (lf 9740205143286557491204) (lf 100061598367772) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 6862972516324592599178) (lf 15435874394) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 7449747535) (lf 114360215797796) (lf 7449747535) (lf 7449747535)) (lf 3350935)) (node (node (lf 11879587985) (lf 11543511084) (lf 11879587985) (lf 11879587985)) (node (lf 3959873587) (lf 7453151213295266594824) (lf 3959873587) (lf 3959873587)) (node (lf 50033349713947) (lf 118760812511306) (lf 50033349713947) (lf 50033349713947)) (lf 3260741)) (node (node (lf 720660063086346376) (lf 8486367065097252634678) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 96114251522628260181950494) (lf 111060070252556) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (lf 9076870067985174806694) (lf 1080966174479351866)) (node (node (lf 88521290481808) (lf 131954281152576) (lf 88521290481808) (lf 88521290481808)) (node (lf 98531217785703672605851654) (lf 7969903249436533407766) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 7584202832) (lf 98966247473176))))) (node (node (node (node (node (lf 90117) (lf 100065759117336) (lf 90117) (lf 90117)) (node (lf 1335331) (lf 1080969471202115648) (lf 1335331) (lf 1335331)) (node (lf 927851487757353094) (lf 6272613645666841002010) (lf 927851487757353094) (lf 927851487757353094)) (lf 132507191877809)) (node (node (lf 106507) (lf 12885426204) (lf 106507) (lf 106507)) (node (lf 1417261) (lf 15435874400) (lf 1417261) (lf 1417261)) (node (lf 7449731143) (lf 7453367401470543560740) (lf 7449731143) (lf 7449731143)) (lf 3293449)) (node (node (lf 1812111379) (lf 139649520484396) (lf 1812111379) (lf 1812111379)) (node (lf 12550856883) (lf 7969687068957837836296) (lf 12550856883) (lf 12550856883)) (node (lf 1826911) (lf 130855843250256) (lf 1826911) (lf 1826911)) (lf 3227975)) (node (node (lf 1269787) (lf 9371846809433940754486) (lf 1269787) (lf 1269787)) (node (lf 106115691372703) (lf 7453340366678639755276) (lf 106115691372703) (lf 106115691372703)) (lf 16175128777) (lf 1144019867797536832))) (node (node (node (lf 1204359) (lf 900803494800850968) (lf 1204359) (lf 1204359)) (node (lf 10773132750418740527108) (lf 13422510152) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 114912455614661) (lf 114359544709146) (lf 114912455614661) (lf 114912455614661)) (lf 2023543)) (node (node (lf 79174300680324) (lf 136347495530524) (lf 79174300680324) (lf 79174300680324)) (node (lf 1433647) (lf 136355548954736) (lf 1433647) (lf 1433647)) (node (lf 62128917192783) (lf 8191327237512327004198) (lf 62128917192783) (lf 62128917192783)) (lf 3227925)) (node (node (lf 83417800140907063963435012) (lf 102266661453876) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1499191) (lf 130851011411976) (lf 1499191) (lf 1499191)) (node (lf 53332689952801) (lf 7969930296323065118788) (lf 53332689952801) (lf 53332689952801)) (lf 3277151)) (node (node (lf 144131132739452940) (lf 1026920777310273590) (lf 144131132739452940) (lf 144131132739452940)) (node (lf 9371806279240076607646) (lf 6493992585651732906004) (lf 9371806279240076607646) (lf 9371806279240076607646)) (lf 58830449360938) (lf 15435874315))) (node (node (node (lf 2483134469) (lf 136349643374616) (lf 2483134469) (lf 2483134469)) (node (lf 10847144912193109417990) (lf 8634112164368642523208) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 14564335817) (lf 104464342564896) (lf 14564335817) (lf 14564335817)) (lf 991350)) (node (node (lf 1433739) (lf 1144039658134208540) (lf 1433739) (lf 1433739)) (node (lf 16040452267) (lf 1117018059967332448) (lf 16040452267) (lf 16040452267)) (node (lf 131955422724240) (lf 111062486171696) (lf 131955422724240) (lf 131955422724240)) (lf 3244321)) (node (node (lf 100615582834835) (lf 12080332852) (lf 100615582834835) (lf 100615582834835)) (node (lf 1531963) (lf 82472767504396) (lf 1531963) (lf 1531963)) (lf 15369789635) (lf 83572212629528)) (node (node (lf 10805829787) (lf 8855337977568157040698) (lf 10805829787) (lf 10805829787)) (node (lf 5033746499) (lf 8191210134026410508308) (lf 5033746499) (lf 5033746499)) (lf 69826572574799) (lf 136348770959456))) (node (node (node (lf 188423) (lf 9372062965723380514840) (lf 188423) (lf 188423)) (node (lf 1450121) (lf 136347495694412) (lf 1450121) (lf 1450121)) (node (lf 44535388921925) (lf 8191264183819008819232) (lf 44535388921925) (lf 44535388921925)) (lf 140204243140798)) (node (node (lf 5435957257) (lf 9150422824656682041388) (lf 5435957257) (lf 5435957257)) (node (lf 16174686381) (lf 9372063007504822370404) (lf 16174686381) (lf 16174686381)) (node (lf 53332287234073) (lf 111063828348996) (lf 53332287234073) (lf 53332287234073)) (lf 3260721)) (node (node (lf 48929945329673) (lf 837769591349788726) (lf 48929945329673) (lf 48929945329673)) (node (lf 1564735) (lf 7969732107153134878732) (lf 1564735) (lf 1564735)) (lf 1892455) (lf 98965375369268)) (node (node (lf 35736342732817) (lf 9150666026733141884986) (lf 35736342732817) (lf 35736342732817)) (node (lf 11953940561512599404548) (lf 108861718052886) (lf 11953940561512599404548) (lf 11953940561512599404548)) (lf 140203773485263) (lf 6715389545532692463640)))) (node (node (node (node (lf 155655) (lf 7084387477402337886232) (lf 155655) (lf 155655)) (node (lf 2886000675) (lf 1144019866924875840) (lf 2886000675) (lf 2886000675)) (node (lf 1035941177349128326) (lf 7674566195271317061658) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 974931)) (node (node (lf 1155211) (lf 1035933474257109020) (lf 1155211) (lf 1155211)) (node (lf 26941055082509) (lf 17046683744) (lf 26941055082509) (lf 26941055082509)) (node (lf 14966989007) (lf 96768163708966) (lf 14966989007) (lf 14966989007)) (lf 3244301)) (node (node (lf 10403094675) (lf 1116987273641672748) (lf 10403094675) (lf 10403094675)) (node (lf 12550824083) (lf 7453232278088559411208) (lf 12550824083) (lf 12550824083)) (node (lf 69825498701855) (lf 8191237178713918963774) (lf 69825498701855) (lf 69825498701855)) (lf 3162443)) (node (node (lf 85231410240267290920763402) (lf 12214550582) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 105015911309487) (lf 8191327223218675843084) (lf 105015911309487) (lf 105015911309487)) (lf 1974501) (lf 1117002666804314119))) (node (node (node (lf 1335435) (lf 8855337958876459368472) (lf 1335435) (lf 1335435)) (node (lf 15369281699) (lf 128656283091016) (lf 15369281699) (lf 15369281699)) (node (lf 119311039013063) (lf 7453376403172240179226) (lf 119311039013063) (lf 119311039013063)) (lf 8523800679)) (node (node (lf 253969) (lf 15435874332) (lf 253969) (lf 253969)) (node (lf 7449485359) (lf 126450683084890) (lf 7449485359) (lf 7449485359)) (node (lf 62128917192777) (lf 107763548586026) (lf 62128917192777) (lf 62128917192777)) (lf 3211543)) (node (node (lf 12147925139) (lf 9150449850652492824628) (lf 12147925139) (lf 12147925139)) (node (lf 531458844581576726) (lf 7969876220142187741192) (lf 531458844581576726) (lf 531458844581576726)) (node (lf 53332622835744) (lf 8191327255104513048646) (lf 53332622835744) (lf 53332622835744)) (lf 3285391)) (node (node (lf 17594132365324) (lf 8855464076158700388406) (lf 17594132365324) (lf 17594132365324)) (node (lf 4362584096) (lf 6494019607249497178132) (lf 4362584096) (lf 4362584096)) (lf 130857656139946) (lf 16644104312))) (node (node (node (lf 9463472261) (lf 1035911484024815640) (lf 9463472261) (lf 9463472261)) (node (lf 15503646887) (lf 9371999941716876279880) (lf 15503646887) (lf 15503646887)) (node (lf 7969930299079227113608) (lf 114359947362336) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 2089087)) (node (node (lf 1695879) (lf 98967589650476) (lf 1695879) (lf 1695879)) (node (lf 35737416622125) (lf 1144040757645852768) (lf 35737416622125) (lf 35737416622125)) (node (lf 1728659) (lf 130853695766576) (lf 1728659) (lf 1728659)) (lf 3211559)) (node (node (lf 819738705199775878) (lf 128654940913716) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 34088820293658) (lf 6493947545257412608012) (lf 34088820293658) (lf 34088820293658)) (lf 15504007331) (lf 1138716)) (node (node (lf 10671579287) (lf 1116994970222952506) (lf 10671579287) (lf 10671579287)) (node (lf 15235326147) (lf 8781559987581718446100) (lf 15235326147) (lf 15235326147)) (lf 110620845065368920025317422) (lf 1117019160485757030))) (node (node (node (lf 1237127) (lf 1116987273641295900) (lf 1237127) (lf 1237127)) (node (lf 90067113590792198824411146) (lf 1117019159478976588) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 43985633099844) (lf 93469494558756) (lf 43985633099844) (lf 43985633099844)) (lf 3187075)) (node (node (lf 9731940489) (lf 9150449846254446313516) (lf 9731940489) (lf 9731940489)) (node (lf 16174817457) (lf 9150666053121420951658) (lf 16174817457) (lf 16174817457)) (node (lf 1549304248486395928) (lf 130855037943876) (lf 1549304248486395928) (lf 1549304248486395928)) (lf 3244351)) (node (node (lf 119307280507029) (lf 8486340043499488362550) (lf 119307280507029) (lf 119307280507029)) (node (lf 69823350956087) (lf 7453250294686092181516) (lf 69823350956087) (lf 69823350956087)) (lf 531485236082262054) (lf 12214951990)) (node (node (lf 87045020344130017658339344) (lf 12885524544) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 15369543813) (lf 122055857782806) (lf 15369543813) (lf 15369543813)) (lf 9372026984762366017710) (lf 94568200896536)))) (node (node (node (node (lf 548883) (lf 105563317338136) (lf 548883) (lf 548883)) (node (lf 11476983971) (lf 9150620994035402981440) (lf 11476983971) (lf 11476983971)) (node (lf 40136939708425) (lf 91269800181786) (lf 40136939708425) (lf 40136939708425)) (lf 64877763379250)) (node (node (lf 1155085) (lf 109956263641116) (lf 1155085) (lf 1155085)) (node (lf 97318390292621) (lf 139653278580836) (lf 97318390292621) (lf 97318390292621)) (node (lf 16040714443) (lf 108862791794726) (lf 16040714443) (lf 16040714443)) (lf 3162383)) (node (node (lf 14161207443) (lf 8634112148975479734316) (lf 14161207443) (lf 14161207443)) (node (lf 29140413874196) (lf 7969786148149640167432) (lf 29140413874196) (lf 29140413874196)) (node (lf 17047478478) (lf 7969930293024530235454) (lf 17047478478) (lf 17047478478)) (lf 3211601)) (node (node (lf 86871821664394) (lf 128655075131446) (lf 86871821664394) (lf 86871821664394)) (node (lf 140200551866527) (lf 7010456383720266088468) (lf 140200551866527) (lf 140200551866527)) (lf 2040049) (lf 136348770959436))) (node (node (node (lf 1597603) (lf 1080947480969445400) (lf 1597603) (lf 1597603)) (node (lf 15369347237) (lf 109957605965896) (lf 15369347237) (lf 15369347237)) (node (lf 119310502125705) (lf 8191327230915257237530) (lf 119310502125705) (lf 119310502125705)) (lf 16712130791)) (node (node (lf 385055) (lf 136347495645212) (lf 385055) (lf 385055)) (node (lf 4228243495) (lf 1035953265466703962) (lf 4228243495) (lf 4228243495)) (node (lf 101553901350691461298454544) (lf 118758665027626) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 3326231)) (node (node (lf 810731505810817156) (lf 8486403092794760036404) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 105015642742935) (lf 8191246156226359771144) (lf 105015642742935) (lf 105015642742935)) (node (lf 7181475939) (lf 8781650096957661364312) (lf 7181475939) (lf 7181475939)) (lf 3219847)) (node (node (lf 4228128799) (lf 7379562422871689527354) (lf 4228128799) (lf 4228128799)) (node (lf 106115624206496) (lf 104463537258516) (lf 106115624206496) (lf 106115624206496)) (lf 1957999) (lf 17046683659))) (node (node (node (lf 10000375941) (lf 1143997876692320280) (lf 10000375941) (lf 10000375941)) (node (lf 11208532105) (lf 15435874380) (lf 11208532105) (lf 11208532105)) (node (lf 58829979623499) (lf 7453340377673756033056) (lf 58829979623499) (lf 58829979623499)) (lf 69826907979838)) (node (node (lf 7600842271574581133446) (lf 7084369473998944649260) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 11215908654132681342992) (lf 1144050653250650208) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1728661) (lf 107764890763326) (lf 1728661) (lf 1728661)) (lf 3162411)) (node (node (lf 18143619768341) (lf 98962489688116) (lf 18143619768341) (lf 18143619768341)) (node (lf 105015911276699) (lf 6272613637970259607564) (lf 105015911276699) (lf 105015911276699)) (lf 1876069) (lf 136348770959388)) (node (node (lf 14966579351) (lf 131953878499386) (lf 14966579351) (lf 14966579351)) (node (lf 14161633475) (lf 7453205264187376533526) (lf 14161633475) (lf 14161633475)) (lf 132507192090831) (lf 864774695634042904))) (node (node (node (lf 9739988966106397196292) (lf 1035926877187244060) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 102815948431523) (lf 1144050653250650188) (lf 102815948431523) (lf 102815948431523)) (node (lf 5436465227) (lf 107763145932836) (lf 5436465227) (lf 5436465227)) (lf 3260675)) (node (node (lf 10805715081) (lf 11543347244) (lf 10805715081) (lf 10805715081)) (node (lf 3691421747) (lf 7453115184498247565320) (lf 3691421747) (lf 3691421747)) (node (lf 16711884953) (lf 122059079008326) (lf 16711884953) (lf 16711884953)) (lf 3178821)) (node (node (lf 88520954912905) (lf 105565330604086) (lf 88520954912905) (lf 88520954912905)) (node (lf 96111964126363120197550110) (lf 7969786150348663422988) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 16040911047) (lf 102263910252602)) (node (node (lf 106113677910169) (lf 125357211287616) (lf 106113677910169) (lf 106113677910169)) (node (lf 56630151028807) (lf 7453367393773962166294) (lf 56630151028807) (lf 56630151028807)) (lf 9372022478413690945710) (lf 9150359763266782461976)))) (node (node (node (node (lf 1138821) (lf 9371810764144247308312) (lf 1138821) (lf 1138821)) (node (lf 1351717) (lf 9372062987713613070400) (lf 1351717) (lf 1351717)) (node (lf 48933703852101) (lf 7453277323980437848090) (lf 48933703852101) (lf 48933703852101)) (lf 1859795)) (node (node (lf 81000834017446539126980612) (lf 1117002666804314140) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 96768634470564) (lf 139653412798566) (lf 96768634470564) (lf 96768634470564)) (node (lf 1712209) (lf 122056931524646) (lf 1712209) (lf 1712209)) (lf 3293455)) (node (node (lf 15944596496403) (lf 7379517383576880857140) (lf 15944596496403) (lf 15944596496403)) (node (lf 12148162708) (lf 111059801817096) (lf 12148162708) (lf 12148162708)) (node (lf 139652943691934) (lf 8781623061066245931070) (lf 139652943691934) (lf 139652943691934)) (lf 3342673)) (node (node (lf 18143888236565) (lf 100062001315894) (lf 18143888236565) (lf 18143888236565)) (node (lf 9371810785588751548590) (lf 7010483405318030360596) (lf 9371810785588751548590) (lf 9371810785588751548590)) (lf 1925227) (lf 786443))) (node (node (node (lf 1409359877) (lf 125354526933016) (lf 1409359877) (lf 1409359877)) (node (lf 8412526040113556504708) (lf 1080973869248675912) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 114912455598217) (lf 93469226123296) (lf 114912455598217) (lf 114912455598217)) (lf 16577781943)) (node (node (lf 1302673) (lf 136347495694364) (lf 1302673) (lf 1302673)) (node (lf 12819243183) (lf 1144039658134208602) (lf 12819243183) (lf 12819243183)) (node (lf 114912791167120) (lf 8191327239711350259754) (lf 114912791167120) (lf 114912791167120)) (lf 3277083)) (node (node (lf 84022336846697872777953286) (lf 98962489573428) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1107989974220161174) (lf 6272559594774731063308) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 7181459523) (lf 10201653272)) (node (node (lf 6375596059) (lf 8486367067296275890234) (lf 6375596059) (lf 6375596059)) (node (lf 12953452704) (lf 114359142055956) (lf 12953452704) (lf 12953452704)) (lf 62129856929839) (lf 131950724382810))) (node (node (node (lf 13221666949) (lf 8634112137980363456536) (lf 13221666949) (lf 13221666949)) (node (lf 1368201) (lf 17046683724) (lf 1368201) (lf 1368201)) (node (lf 113263322349706) (lf 7969876233336327274528) (lf 113263322349706) (lf 113263322349706)) (lf 140204310257855)) (node (node (lf 3288473613) (lf 8855256905078282829868) (lf 3288473613) (lf 3288473613)) (node (lf 132503030849709) (lf 9371981942711529554020) (lf 132503030849709) (lf 132503030849709)) (node (lf 1613973) (lf 118760007204926) (lf 1613973) (lf 1613973)) (lf 3309867)) (node (node (lf 48930482233367) (lf 8486529193584326639668) (lf 48930482233367) (lf 48930482233367)) (node (lf 104466155454618) (lf 7674566187574735667212) (lf 104466155454618) (lf 104466155454618)) (lf 55531914428452) (lf 1080958477897957420)) (node (node (lf 35736342749213) (lf 1116994970223116346) (lf 35736342749213) (lf 35736342749213)) (node (lf 55530505150531) (lf 96767089967126) (lf 55530505150531) (lf 55530505150531)) (lf 140203907735727) (lf 1035911484024258584))) (node (node (node (lf 9740205143287027277830) (lf 12482723868) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 8633859947400709554314) (lf 16107044954) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 5302214727) (lf 118758262374436) (lf 5302214727) (lf 5302214727)) (lf 3178761)) (node (node (lf 14027071633) (lf 126455380754476) (lf 14027071633) (lf 14027071633)) (node (lf 12282405043) (lf 82472499068936) (lf 12282405043) (lf 12282405043)) (node (lf 51683154083914) (lf 122059347443786) (lf 51683154083914) (lf 51683154083914)) (lf 3293509)) (node (node (lf 972865490711134356) (lf 9150449851752004452406) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 106115691405495) (lf 114358605185036) (lf 106115691405495) (lf 106115691405495)) (lf 16175128805) (lf 1116994971498381370)) (node (node (lf 105563922088088) (lf 136352327729216) (lf 105563922088088) (lf 105563922088088)) (node (lf 12027736546106405347334) (lf 8191264178321450680342) (lf 12027736546106405347334) (lf 12027736546106405347334)) (lf 7584202800) (lf 8855247886883911794712))))) (node (node (node (node (node (lf 155653) (lf 819738701508034584) (lf 155653) (lf 155653)) (node (lf 2617548835) (lf 1116998268757950528) (lf 2617548835) (lf 2617548835)) (node (lf 8486430125394151096454) (lf 87971265249306) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 16174948529)) (node (node (lf 221195) (lf 105559156588572) (lf 221195) (lf 221195)) (node (lf 26941055131685) (lf 15704342624) (lf 26941055131685) (lf 26941055131685)) (node (lf 7449862223) (lf 7453376408669798318116) (lf 7449862223) (lf 7449862223)) (lf 3326217)) (node (node (lf 1812127763) (lf 94564443177004) (lf 1812127763) (lf 1812127763)) (node (lf 12282388643) (lf 87970057289736) (lf 12282388643) (lf 12282388643)) (node (lf 53332690034767) (lf 122060286967896) (lf 53332690034767) (lf 53332690034767)) (lf 3260743)) (node (node (lf 32437673631771) (lf 12214435894) (lf 32437673631771) (lf 32437673631771)) (node (lf 140200686117047) (lf 8191210129628363997196) (lf 140200686117047) (lf 140200686117047)) (lf 1974503) (lf 13422878792))) (node (node (node (lf 1335431) (lf 8412616101106624823320) (lf 1335431) (lf 1335431)) (node (lf 10773348923200854310916) (lf 13422559304) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 119310502125765) (lf 118757591285786) (lf 119310502125765) (lf 119310502125765)) (lf 8523817079)) (node (node (lf 94567664820362) (lf 737308) (lf 94567664820362) (lf 94567664820362)) (node (lf 3288719403) (lf 139654083887216) (lf 3288719403) (lf 3288719403)) (node (lf 53331750395977) (lf 96768432144426) (lf 53331750395977) (lf 53331750395977)) (lf 3277077)) (node (node (lf 10182728842672787832836) (lf 837768493180338228) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 34638307581975) (lf 8191210127429340741640) (lf 34638307581975) (lf 34638307581975)) (node (lf 53332287299617) (lf 8191291225207982391364) (lf 53332287299617) (lf 53332287299617)) (lf 3318163)) (node (node (lf 17594132414484) (lf 1035927976699232310) (lf 17594132414484) (lf 17594132414484)) (node (lf 1581121) (lf 90169885884436) (lf 1581121) (lf 1581121)) (lf 131407411765419) (lf 15436177510))) (node (node (node (lf 4630618117) (lf 139648178307096) (lf 4630618117) (lf 4630618117)) (node (lf 88859811120685952352403462) (lf 8855473093253559795784) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 119311039013001) (lf 107762877497376) (lf 119311039013001) (lf 119311039013001)) (lf 991320)) (node (node (lf 1695883) (lf 1117021358502264860) (lf 1695883) (lf 1695883)) (node (lf 12819226791) (lf 1144039658134208608) (lf 12819226791) (lf 12819226791)) (node (lf 1728595) (lf 114361021104176) (lf 1728595) (lf 1728595)) (lf 3277089)) (node (node (lf 100615985504407) (lf 12080382004) (lf 100615985504407) (lf 100615985504407)) (node (lf 34638576050203) (lf 7453160222693544607756) (lf 34638576050203) (lf 34638576050203)) (lf 15369789603) (lf 1116976279800709144)) (node (node (lf 10805829783) (lf 9150485882748046737466) (lf 10805829783) (lf 10805829783)) (node (lf 13356277955) (lf 7453376399873705295892) (lf 13356277955) (lf 13356277955)) (lf 69826438324327) (lf 1080989264223535204))) (node (node (node (lf 319495) (lf 94563100622876) (lf 319495) (lf 319495)) (node (lf 96768164659336) (lf 139646433230924) (lf 96768164659336) (lf 96768164659336)) (node (lf 44535388921869) (lf 8781559994178788212768) (lf 44535388921869) (lf 44535388921869)) (lf 140203706269886)) (node (node (lf 3288604689) (lf 9371783753541599313964) (lf 3288604689) (lf 3288604689)) (node (lf 132504104607917) (lf 9150639029324633423974) (lf 132504104607917) (lf 132504104607917)) (node (lf 66526963769369) (lf 114362363281476) (lf 66526963769369) (lf 66526963769369)) (lf 3309873)) (node (node (lf 48930482233353) (lf 102266795671606) (lf 48930482233353) (lf 48930482233353)) (node (lf 35738356244535) (lf 91268860657676) (lf 35738356244535) (lf 35738356244535)) (lf 65428391780423) (lf 864791193341919286)) (node (node (lf 53330676293661) (lf 9372062984415078187066) (lf 53330676293661) (lf 53330676293661)) (node (lf 13490495683) (lf 111060741341206) (lf 13490495683) (lf 13490495683)) (lf 140203773485231) (lf 6862963498122637312024)))) (node (node (node (node (lf 548871) (lf 102264782405656) (lf 548871) (lf 548871)) (node (lf 11476967587) (lf 8486529200181396406336) (lf 11476967587) (lf 11476967587)) (node (lf 1646665) (lf 6272631660065350516762) (lf 1646665) (lf 1646665)) (lf 974899)) (node (node (lf 1269899) (lf 1080969471201902620) (lf 1269899) (lf 1269899)) (node (lf 24741830492172) (lf 126459138850916) (lf 24741830492172) (lf 24741830492172)) (node (lf 16040730831) (lf 7453277330577507614758) (lf 16040730831) (lf 16040730831)) (lf 3260685)) (node (node (lf 12013707411) (lf 1035922479141093420) (lf 12013707411) (lf 12013707411)) (node (lf 1482805) (lf 7969741112153366380552) (lf 1482805) (lf 1482805)) (node (lf 69825364451407) (lf 8781541996272953114686) (lf 69825364451407) (lf 69825364451407)) (lf 3195211)) (node (node (lf 85232590831888008332066826) (lf 12214599734) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 105015911309471) (lf 82473304375316) (lf 105015911309471) (lf 105015911309471)) (lf 2040037) (lf 1117002666804314123))) (node (node (node (lf 1597579) (lf 9150485864056349065240) (lf 1597579) (lf 1597579)) (node (lf 125905692565667) (lf 131954818023496) (lf 125905692565667) (lf 125905692565667)) (node (lf 14027399367) (lf 7674755346455666966554) (lf 14027399367) (lf 14027399367)) (lf 8523800631)) (node (node (lf 385041) (lf 16643981340) (lf 385041) (lf 385041)) (node (lf 3154468903) (lf 128649974775898) (lf 3154468903) (lf 3154468903)) (node (lf 101553310987325458780586000) (lf 108863060230186) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 3227927)) (node (node (lf 99516071190661) (lf 900818886621462580) (lf 99516071190661) (lf 99516071190661)) (node (lf 105015642841255) (lf 8191237149027105013768) (lf 105015642841255) (lf 105015642841255)) (node (lf 53332220182560) (lf 8191291228506517274698) (lf 53332220182560) (lf 53332220182560)) (lf 3309935)) (node (node (lf 1302559) (lf 9371972910223507357750) (lf 1302559) (lf 1302559)) (node (lf 35738289045536) (lf 93468420816916) (lf 35738289045536) (lf 35738289045536)) (lf 130857655943338) (lf 16643981323))) (node (node (node (lf 10000343173) (lf 1053925882802733080) (lf 10000343173) (lf 10000343173)) (node (lf 127005875298467) (lf 9150666034429723279432) (lf 127005875298467) (lf 127005875298467)) (node (lf 1663051) (lf 118757993938976) (lf 1663051) (lf 1663051)) (lf 69826438225983)) (node (node (lf 1433759) (lf 810742497369554988) (lf 1433759) (lf 1433759)) (node (lf 62126769446959) (lf 1117021358502264928) (lf 62126769446959) (lf 62126769446959)) (node (lf 14564352197) (lf 7453340386469849055280) (lf 14564352197) (lf 14564352197)) (lf 3227943)) (node (node (lf 819742003801809030) (lf 131953475846196) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 34088820228122) (lf 84671790792716) (lf 34088820228122) (lf 34088820228122)) (lf 15772442819) (lf 9328869404)) (node (node (lf 12819095707) (lf 12482986042) (lf 12819095707) (lf 12819095707)) (node (lf 13624729795) (lf 8191291198819703324692) (lf 13624729795) (lf 13624729795)) (lf 110621361578709332567638062) (lf 1080992562758418538))) (node (node (node (lf 1368199) (lf 12080021532) (lf 1368199) (lf 1368199)) (node (lf 90068884478223274941366282) (lf 1144040757645852748) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 43985633099788) (lf 7969759141945038684196) (lf 43985633099788) (lf 43985633099788)) (lf 3195139)) (node (node (lf 10805715085) (lf 9371810775139363586092) (lf 10805715085) (lf 10805715085)) (node (lf 16174686353) (lf 9372063010803357253738) (lf 16174686353) (lf 16174686353)) (node (lf 12691900407449987383320) (lf 111063962566726) (lf 12691900407449987383320) (lf 12691900407449987383320)) (lf 3277119)) (node (node (lf 88520954929289) (lf 9150422830154240180278) (lf 88520954929289) (lf 88520954929289)) (node (lf 69823350956079) (lf 7969759128750899150860) (lf 69823350956079) (lf 69823350956079)) (lf 16040911075) (lf 1035927978913873974)) (node (node (lf 87046200935750735069642768) (lf 1116998268757835840) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 1026930679425286276) (lf 130851950936086) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 8855513644349823500462) (lf 774702704831594520)))) (node (node (node (node (lf 548899) (lf 8412580072309605793816) (lf 548899) (lf 548899)) (node (lf 12013887651) (lf 9371981922920320254016) (lf 12013887651) (lf 12013887651)) (node (lf 48933703852103) (lf 7453232287984164061210) (lf 48933703852103) (lf 48933703852103)) (lf 2023651)) (node (node (lf 42334217805837) (lf 13422362652) (lf 42334217805837) (lf 42334217805837)) (node (lf 95119232770189) (lf 128658296356966) (lf 95119232770189) (lf 95119232770189)) (node (lf 14966972615) (lf 111061815083046) (lf 14966972615) (lf 14966972615)) (lf 3211535)) (node (node (lf 12013756563) (lf 9150620983040286703660) (lf 12013756563) (lf 12013756563)) (node (lf 3557064724) (lf 104462731952136) (lf 3557064724) (lf 3557064724)) (node (lf 14966964382) (lf 8191291221909447508030) (lf 14966964382) (lf 14966964382)) (lf 3244369)) (node (node (lf 102265185853578) (lf 131953610063926) (lf 102265185853578) (lf 102265185853578)) (node (lf 140200551833775) (lf 7453178241490100633620) (lf 140200551833775) (lf 140200551833775)) (lf 1974473) (lf 737291))) (node (node (node (lf 7158066364012550996100) (lf 1116976278525280280) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12148056197) (lf 1080973869248626760) (lf 12148056197) (lf 12148056197)) (node (lf 13490512009) (lf 90170691190816) (lf 13490512009) (lf 13490512009)) (lf 16712130743)) (node (node (lf 81605370723245044590002182) (lf 125351037239324) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 7449468967) (lf 1053967664244621402) (lf 7449468967) (lf 7449468967)) (node (lf 132505178595529) (lf 122057199960106) (lf 132505178595529) (lf 132505178595529)) (lf 3162395)) (node (node (lf 1237015) (lf 8855337974269622157364) (lf 1237015) (lf 1237015)) (node (lf 135801968320663) (lf 7969930263337716285448) (lf 135801968320663) (lf 135801968320663)) (lf 6778806339) (lf 100064618266635)) (node (node (lf 6375612447) (lf 864793388137316410) (lf 6375612447) (lf 6375612447)) (node (lf 12953567408) (lf 107762072190996) (lf 12953567408) (lf 12953567408)) (lf 62129856929895) (lf 17046790270))) (node (node (node (lf 11074117765) (lf 8634103130781108699160) (lf 11074117765) (lf 11074117765)) (node (lf 1368229) (lf 15704342604) (lf 1368229) (lf 1368229)) (node (lf 99739700883462732043010058) (lf 7674701306558673305632) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 69826371108926)) (node (node (lf 1187857) (lf 100067101294636) (lf 1187857) (lf 1187857)) (node (lf 11216124826914795126800) (lf 8634112179761805312100) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1777861) (lf 108864402407486) (lf 1777861) (lf 1777861)) (lf 3195179)) (node (node (lf 13745439023113) (lf 1116991671688183860) (lf 13745439023113) (lf 13745439023113)) (node (lf 105015911211163) (lf 87970325725196) (lf 105015911211163) (lf 105015911211163)) (lf 55531981545509) (lf 11543830572)) (node (node (lf 14966841503) (lf 136351925076026) (lf 14966841503) (lf 14966841503)) (node (lf 15235375299) (lf 90170020102166) (lf 15235375299) (lf 15235375299)) (lf 132507192090799) (lf 900803493189877784))) (node (node (node (lf 79791760533807327459983364) (lf 1116991671687872540) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 129205167038635) (lf 786522) (lf 129205167038635) (lf 129205167038635)) (node (lf 5436465223) (lf 108862657576996) (lf 5436465223) (lf 5436465223)) (lf 3293443)) (node (node (lf 11879456905) (lf 1116987273641558060) (lf 11879456905) (lf 11879456905)) (node (lf 3959857203) (lf 7969624018563054534664) (lf 3959857203) (lf 3959857203)) (node (lf 136354006106264) (lf 130855172161606) (lf 136354006106264) (lf 136354006106264)) (lf 3195205)) (node (node (lf 119307280490633) (lf 864791190053584950) (lf 119307280490633) (lf 119307280490633)) (node (lf 96114251527134608856825886) (lf 107761535320076) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (lf 16040911015) (lf 102263910301754)) (node (node (lf 106113677861009) (lf 126456722931776) (lf 106113677861009) (lf 106113677861009)) (node (lf 56630151012419) (lf 7453376400973216923670) (lf 56630151012419) (lf 56630151012419)) (lf 1974385) (lf 9371720692151699734552)))) (node (node (node (node (lf 1204357) (lf 900803493458673688) (lf 1204357) (lf 1204357)) (node (lf 55528894275619) (lf 109957203198024) (lf 55528894275619) (lf 55528894275619)) (node (lf 44535120437257) (lf 104463939911706) (lf 44535120437257) (lf 44535120437257)) (lf 1859763)) (node (node (lf 81000834017453136398098442) (lf 1144024264971190300) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 96768634470540) (lf 131957099724906) (lf 96768634470540) (lf 96768634470540)) (node (lf 53331750412365) (lf 130853024677926) (lf 53331750412365) (lf 53331750412365)) (lf 3326223)) (node (node (lf 29139004465171) (lf 819754094268170292) (lf 29139004465171) (lf 29139004465171)) (node (lf 99517749035156) (lf 114358336749576) (lf 99517749035156) (lf 99517749035156)) (node (lf 139652943691934) (lf 7674737355146901635140) (lf 139652943691934) (lf 139652943691934)) (lf 3178841)) (node (node (lf 18143888236557) (lf 1035927976699183158) (lf 18143888236557) (lf 18143888236557)) (node (lf 9371810785588751548574) (lf 7453205263087864905748) (lf 9371810785588751548574) (lf 9371810785588751548574)) (lf 61030076604459) (lf 1138784))) (node (node (node (lf 2483101701) (lf 126454038577176) (lf 2483101701) (lf 2483101701)) (node (lf 1368103) (lf 1117002666804510792) (lf 1368103) (lf 1368103)) (node (lf 14564270277) (lf 7010528447911373914144) (lf 14564270277) (lf 14564270277)) (lf 1144050661371723958)) (node (node (lf 1433745) (lf 139646433230876) (lf 1433745) (lf 1433745)) (node (lf 16040468655) (lf 1117021358502264922) (lf 16040468655) (lf 16040468655)) (node (lf 1080978823360086160) (lf 104465416306736) (lf 1080978823360086160) (lf 1080978823360086160)) (lf 3293467)) (node (node (lf 10256524826167014998022) (lf 1080962874132234292) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 1107986125593821334) (lf 81373255860236) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 7181459491) (lf 10200743947)) (node (node (lf 4228112407) (lf 9150449853951027707962) (lf 4228112407) (lf 4228112407)) (node (lf 1597507) (lf 118757188632596) (lf 1597507) (lf 1597507)) (lf 69826572574823) (lf 136347495645191))) (node (node (node (lf 13221798021) (lf 8855473066865280729112) (lf 13221798021) (lf 13221798021)) (node (lf 11879620745) (lf 131948912263244) (lf 11879620745) (lf 11879620745)) (node (lf 128656686538890) (lf 7453376406470775062560) (lf 128656686538890) (lf 128656686538890)) (lf 140203773386943)) (node (node (lf 5435957261) (lf 9150404810258172526636) (lf 5435957261) (lf 5435957261)) (node (lf 12953460911) (lf 8855491123045232099428) (lf 12953460911) (lf 12953460911)) (node (lf 118761350267028) (lf 122058542137406) (lf 118761350267028) (lf 118761350267028)) (lf 3178801)) (node (node (lf 48929945346057) (lf 9150639001836842729524) (lf 48929945346057) (lf 48929945346057)) (node (lf 104466155389082) (lf 7969714092754625363980) (lf 104466155389082) (lf 104466155389082)) (lf 6778552356) (lf 1116987274916986924)) (node (node (lf 53328528793629) (lf 9150611983537613340730) (lf 53328528793629) (lf 53328528793629)) (node (lf 55530505183301) (lf 7453277321781414592534) (lf 55530505183301) (lf 55530505183301)) (lf 140203773485287) (lf 1080947480969052184))) (node (node (node (lf 13490069641) (lf 1116994970222805020) (lf 13490069641) (lf 13490069641)) (node (lf 8633913991695816810634) (lf 16643981402) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 6375989323) (lf 122056797306916) (lf 6375989323) (lf 6375989323)) (lf 3211529)) (node (node (lf 14027202705) (lf 128654404042796) (lf 14027202705) (lf 14027202705)) (node (lf 12550840499) (lf 7969669054559328321544) (lf 12550840499) (lf 12550840499)) (node (lf 51683154083866) (lf 130855440597066) (lf 51683154083866) (lf 51683154083866)) (lf 3342661)) (node (node (lf 972861642219094152) (lf 109963377180726) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 106115691405471) (lf 118756651761676) (lf 106115691405471) (lf 106115691405471)) (lf 16711999717) (lf 1144016569262653498)) (node (node (lf 105563922088080) (lf 139650862661696) (lf 105563922088080) (lf 105563922088080)) (node (lf 12027736546106338197510) (lf 8781559988681230073878) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 62129789599792) (lf 6863008534118911098904))))) (node (node (node (node (node (lf 286725) (lf 9150404799263056248856) (lf 286725) (lf 286725)) (node (lf 2885984291) (lf 1026926274868412480) (lf 2885984291) (lf 2885984291)) (node (lf 1035937878814244998) (lf 7010483408616565243930) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 132507124760752)) (node (node (lf 352267) (lf 105559559241756) (lf 352267) (lf 352267)) (node (lf 26941055131661) (lf 16107044960) (lf 26941055131661) (lf 26941055131661)) (node (lf 14027448523) (lf 93469628776486) (lf 14027448523) (lf 14027448523)) (lf 3178765)) (node (node (lf 5570256915) (lf 1026915279752085548) (lf 5570256915) (lf 5570256915)) (node (lf 12282388627) (lf 7453205256490795139080) (lf 12282388627) (lf 12282388627)) (node (lf 69825498701915) (lf 130856380121176) (lf 69825498701915) (lf 69825498701915)) (lf 3293511)) (node (node (lf 50031738724379) (lf 1026920777310109750) (lf 50031738724379) (lf 50031738724379)) (node (lf 140200686117039) (lf 7453367388276404027404) (lf 140200686117039) (lf 140200686117039)) (lf 2040039) (lf 109957605818379))) (node (node (node (lf 1597575) (lf 8486403077401597247512) (lf 1597575) (lf 1597575)) (node (lf 11611185315) (lf 125357748158536) (lf 11611185315) (lf 11611185315)) (node (lf 13490512069) (lf 122056126218266) (lf 13490512069) (lf 13490512069)) (lf 8121147495)) (node (node (lf 94567463469188) (lf 786460) (lf 94567463469188) (lf 94567463469188)) (node (lf 3288719399) (lf 139654620758136) (lf 3288719399) (lf 3288719399)) (node (lf 62127843418185) (lf 7453277332776530870314) (lf 62127843418185) (lf 62127843418185)) (lf 3293461)) (node (node (lf 10182836929063844724740) (lf 9150422829054728552500) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 65425170161703) (lf 7305793433487435923464) (lf 65425170161703) (lf 65425170161703)) (node (lf 53332622901328) (lf 7674755370644922777670) (lf 53332622901328) (lf 53332622901328)) (lf 3342687)) (node (node (lf 17594132414476) (lf 1116992771199860790) (lf 17594132414476) (lf 17594132414476)) (node (lf 35738356162593) (lf 91269397528596) (lf 35738356162593) (lf 35738356162593)) (lf 129207851638955) (lf 16107233392))) (node (node (node (lf 2483200005) (lf 1116976278525394968) (lf 2483200005) (lf 2483200005)) (node (lf 12282290339) (lf 9371981927318366765128) (lf 12282290339) (lf 12282290339)) (node (lf 14027399305) (lf 108862389141536) (lf 14027399305) (lf 14027399305)) (lf 16712130777)) (node (node (lf 1302663) (lf 1117024657037197340) (lf 1302663) (lf 1302663)) (node (lf 16040583343) (lf 1080990361923141728) (lf 16040583343) (lf 16040583343)) (node (lf 6107586627) (lf 118759067680816) (lf 6107586627) (lf 6107586627)) (lf 3195173)) (node (node (lf 6715326495144419672198) (lf 125356405981236) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 32439015923739) (lf 6051225687487578062860) (lf 32439015923739) (lf 32439015923739)) (lf 15772475619) (lf 1143997877564981272)) (node (node (lf 12819112095) (lf 9371846811632964010042) (lf 12819112095) (lf 12819112095)) (node (lf 13624713411) (lf 7674755343157132083220) (lf 13624713411) (lf 13624713411)) (lf 61030076833839) (lf 1117018060974129252))) (node (node (node (lf 581639) (lf 11543085084) (lf 581639) (lf 581639)) (node (lf 1400875) (lf 1035953265466703948) (lf 1400875) (lf 1400875)) (node (lf 42336231399437) (lf 8191291205416773091360) (lf 42336231399437) (lf 42336231399437)) (lf 1148553160883421374)) (node (node (lf 5436088337) (lf 864785691555921964) (lf 5436088337) (lf 5436088337)) (node (lf 132503030833297) (lf 9150666050922397696102) (lf 132503030833297) (lf 132503030833297)) (node (lf 66526426767385) (lf 118760409858116) (lf 66526426767385) (lf 66526426767385)) (lf 3162431)) (node (node (lf 88520954929301) (lf 837769592691966006) (lf 88520954929301) (lf 88520954929301)) (node (lf 69823350956091) (lf 7453232280287582666764) (lf 69823350956091) (lf 69823350956091)) (lf 61029808136231) (lf 12214919222)) (node (node (lf 35736342700049) (lf 109964048269376) (lf 35736342700049) (lf 35736342700049)) (node (lf 15369543875) (lf 114359276273686) (lf 15369543875) (lf 15369543875)) (lf 140203773452463) (lf 7379472332187444281368)))) (node (node (node (node (lf 548875) (lf 9150422813661565763608) (lf 548875) (lf 548875)) (node (lf 12013838499) (lf 9150611986836148224064) (lf 12013838499) (lf 12013838499)) (node (lf 44535120453701) (lf 6493992588950267789338) (lf 44535120453701) (lf 44535120453701)) (lf 811091)) (node (node (lf 1400971) (lf 1116998268757737500) (lf 1400971) (lf 1400971)) (node (lf 26391299260428) (lf 131956697071716) (lf 26391299260428) (lf 26391299260428)) (node (lf 13893198023) (lf 104464745218086) (lf 13893198023) (lf 13893198023)) (lf 3293453)) (node (node (lf 10403111059) (lf 1116987273641721900) (lf 10403111059) (lf 10403111059)) (node (lf 3557179428) (lf 7453250292487068925960) (lf 3557179428) (lf 3557179428)) (node (lf 12913153249393756454942) (lf 7674755366246876266558) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3244363)) (node (node (lf 85232590957989897477251082) (lf 125356540198966) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 140200551866551) (lf 6272586620770541846548) (lf 140200551866551) (lf 140200551866551)) (lf 1876169) (lf 1117002668079775816))) (node (node (node (lf 1335443) (lf 83569326784536) (lf 1335443) (lf 1335443)) (node (lf 12148121765) (lf 136352864600136) (lf 12148121765) (lf 12148121765)) (node (lf 114912455614601) (lf 7969930273233320935450) (lf 114912455614601) (lf 114912455614601)) (lf 7986798647)) (node (node (lf 647185) (lf 17046683676) (lf 647185) (lf 647185)) (node (lf 4228243499) (lf 131948912312410) (lf 4228243499) (lf 4228243499)) (node (lf 101553901283135817486237712) (lf 111062083518506) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 3277079)) (node (node (lf 12147957909) (lf 109963242962996) (lf 12147957909) (lf 12147957909)) (node (lf 105015642841239) (lf 7674737322161552801800) (lf 105015642841239) (lf 105015642841239)) (node (lf 1859683) (lf 8781650089261079969866) (lf 1859683) (lf 1859683)) (lf 3252619)) (node (node (lf 2214846491) (lf 9371981917422762115126) (lf 2214846491) (lf 2214846491)) (node (lf 4362469408) (lf 7453250299084138692628) (lf 4362469408) (lf 4362469408)) (lf 129207784521898) (lf 17046683655))) (node (node (node (lf 11074084997) (lf 1080947480969609240) (lf 11074084997) (lf 11074084997)) (node (lf 8486322024707295297670) (lf 786508) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 50033081294923) (lf 122056528871456) (lf 50033081294923) (lf 50033081294923)) (lf 69826908110942)) (node (node (lf 1695903) (lf 9150395803058917769260) (lf 1695903) (lf 1695903)) (node (lf 62126769446957) (lf 1117024657037197408) (lf 62126769446957) (lf 62126769446957)) (node (lf 14564352149) (lf 7969930285327948841008) (lf 14564352149) (lf 14564352149)) (lf 3260711)) (node (node (lf 819742003734659206) (lf 136351522422836) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 32438948806682) (lf 7010456379322219577356) (lf 32438948806682) (lf 32438948806682)) (lf 15772442787) (lf 9328918556)) (node (node (lf 14966579355) (lf 12483035194) (lf 14966579355) (lf 14966579355)) (node (lf 14161600707) (lf 84672461881366) (lf 14161600707) (lf 14161600707)) (lf 132507192090855) (lf 1117021359777448042))) (node (node (node (lf 1630343) (lf 98962086723612) (lf 1630343) (lf 1630343)) (node (lf 90068884532267570048622602) (lf 1117021358502264908) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 43985633050636) (lf 96768029491236) (lf 43985633050636) (lf 43985633050636)) (lf 3227907)) (node (node (lf 11879456909) (lf 109962706092076) (lf 11879456909) (lf 11879456909)) (node (lf 8855301943827497320592) (lf 9372063014101892137072) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 16711885001) (lf 114362497499206) (lf 16711885001) (lf 16711885001)) (lf 3309887)) (node (node (lf 119307817394327) (lf 7379562420672666271798) (lf 119307817394327) (lf 119307817394327)) (node (lf 69823350956063) (lf 96766418878476) (lf 69823350956063) (lf 69823350956063)) (lf 15504007367) (lf 1144014370239397942)) (node (node (lf 87046201075363972919820304) (lf 12885639232) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 1630279) (lf 7453340372176197894166) (lf 1630279) (lf 1630279)) (lf 9372026984762365821102) (lf 774702705234247704)))) (node (node (node (node (lf 77978150488493595035746308) (lf 8855301930079440338968) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15235113123) (lf 9150639008433912496192) (lf 15235113123) (lf 15235113123)) (node (lf 44535120453641) (lf 93468823470106) (lf 44535120453641) (lf 44535120453641)) (lf 2023635)) (node (node (lf 80999653353768227677749252) (lf 109957203165212) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 97318390243469) (lf 131956831289446) (lf 97318390243469) (lf 97318390243469)) (node (lf 16040714439) (lf 114360350015526) (lf 16040714439) (lf 16040714439)) (lf 3244303)) (node (node (lf 14161240211) (lf 9150666019036560490540) (lf 14161240211) (lf 14161240211)) (node (lf 99517816152213) (lf 107761266884616) (lf 99517816152213) (lf 99517816152213)) (node (lf 17047478430) (lf 8781587032269226901566) (lf 17047478430) (lf 17047478430)) (lf 3260753)) (node (node (lf 102264984453258) (lf 136351656640566) (lf 102264984453258) (lf 102264984453258)) (node (lf 140200551833759) (lf 6272613642368306118676) (lf 140200551833759) (lf 140200551833759)) (lf 2040009) (lf 1138778))) (node (node (node (lf 1089541) (lf 10201284632) (lf 1089541) (lf 1089541)) (node (lf 15369412773) (lf 1117002666804461640) (lf 15369412773) (lf 15369412773)) (node (lf 119311039013061) (lf 91270202834976) (lf 119311039013061) (lf 119311039013061)) (lf 17114783975)) (node (node (lf 1187979) (lf 126450683084828) (lf 1187979) (lf 1187979)) (node (lf 7449600047) (lf 1080989262411497562) (lf 7449600047) (lf 7449600047)) (node (lf 132505178546321) (lf 130853293113386) (lf 132505178546321) (lf 132505178546321)) (lf 3195163)) (node (node (lf 30238247673875) (lf 9150485879449511854132) (lf 30238247673875) (lf 30238247673875)) (node (lf 855784546461073558) (lf 8191291192222633558024) (lf 855784546461073558) (lf 855784546461073558)) (lf 7181492323) (lf 819738704393715736)) (node (node (lf 2080595991) (lf 105565599039546) (lf 2080595991) (lf 2080595991)) (node (lf 12953567392) (lf 108861583835156) (lf 12953567392) (lf 12953567392)) (lf 69826572574827) (lf 6443188231))) (node (node (node (lf 13221601413) (lf 9150611964845915668504) (lf 13221601413) (lf 13221601413)) (node (lf 11879637129) (lf 16107044940) (lf 11879637129) (lf 11879637129)) (node (lf 99740291179273090748661770) (lf 7969849211738563002400) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 140204310388959)) (node (node (lf 1140957193) (lf 819749696221659180) (lf 1140957193) (lf 1140957193)) (node (lf 11216124835161333678096) (lf 8855473108646722584676) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 1777813) (lf 111063425695806) (lf 1777813) (lf 1777813)) (lf 3244331)) (node (node (lf 48929945346069) (lf 1035926877187604532) (lf 48929945346069) (lf 48929945346069)) (node (lf 102816351084699) (lf 7010483400919983849484) (lf 102816351084699) (lf 102816351084699)) (lf 6778798148) (lf 11543863340)) (node (node (lf 8191210140627843104918) (lf 139650460008506) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 8338874188302428700867) (lf 7453223278585886048278) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 140203907735783) (lf 10200776728))) (node (node (node (lf 9740205138888510980100) (lf 12214255644) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 129204361715875) (lf 15301640282) (lf 129204361715875) (lf 129204361715875)) (node (lf 6376005711) (lf 111061680865316) (lf 6376005711) (lf 6376005711)) (lf 3318163)) (node (node (lf 14026940553) (lf 1144008871808434220) (lf 14026940553) (lf 14026940553)) (node (lf 3557187603) (lf 81372987424776) (lf 3557187603) (lf 3557187603)) (node (lf 52232909840411) (lf 114362765934666) (lf 52232909840411) (lf 52232909840411)) (lf 3227973)) (node (node (lf 119307817394313) (lf 8412580088802280210486) (lf 119307817394313) (lf 119307817394313)) (node (lf 96114251527134608588390430) (lf 108861046964236) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (lf 16577781959) (lf 1053944576715079738)) (node (node (lf 864779649745617040) (lf 128655746220096) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 12027628456416746422278) (lf 7674755344256643710998) (lf 12027628456416746422278) (lf 12027628456416746422278)) (lf 62129856716849) (lf 810731500911099928)))) (node (node (node (node (lf 1335429) (lf 109961363914776) (lf 1335429) (lf 1335429)) (node (lf 55528894341157) (lf 109957605851208) (lf 55528894341157) (lf 55528894341157)) (node (lf 48933166948361) (lf 108861986488346) (lf 48933166948361) (lf 48933166948361)) (lf 1728691)) (node (node (lf 95117487743109) (lf 6443073564) (lf 95117487743109) (lf 95117487743109)) (node (lf 95119165653132) (lf 136355146301546) (lf 95119165653132) (lf 95119165653132)) (node (lf 62127843434573) (lf 7969885243834116915238) (lf 62127843434573) (lf 62127843434573)) (lf 3178773)) (node (node (lf 29139004497941) (lf 819754094670823476) (lf 29139004497941) (lf 29139004497941)) (node (lf 99517749035156) (lf 118756383326216) (lf 99517749035156) (lf 99517749035156)) (node (lf 53332690018385) (lf 7969885260326791331908) (lf 53332690018385) (lf 53332690018385)) (lf 3277145)) (node (node (lf 15944730714125) (lf 1053942375477100598) (lf 15944730714125) (lf 15944730714125)) (node (lf 9371810785588751483038) (lf 7674566191972782178324) (lf 9371810785588751483038) (lf 9371810785588751483038)) (lf 60480320979018) (lf 15301927012))) (node (node (node (lf 4630585349) (lf 128653061865496) (lf 4630585349) (lf 4630585349)) (node (lf 10846928735012479320070) (lf 1144024264971386952) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 119310502109321) (lf 7453250305681208459296) (lf 119310502109321) (lf 119310502109321)) (lf 2039929)) (node (node (lf 1695889) (lf 1035953265466703900) (lf 1695889) (lf 1695889)) (node (lf 11745452199) (lf 1117024657037197402) (lf 11745452199) (lf 11745452199)) (node (lf 131955422773392) (lf 107763951239216) (lf 131955422773392) (lf 131955422773392)) (lf 3178785)) (node (node (lf 10256632912558071889926) (lf 1116991671688069172) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 1107989974220062870) (lf 7010429357724455305228) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 15504023779) (lf 10201686040)) (node (node (lf 6375596055) (lf 900822185156345914) (lf 6375596055) (lf 6375596055)) (node (lf 4765294659) (lf 122055723565076) (lf 4765294659) (lf 4765294659)) (lf 62129856897103) (lf 136348770959450))) (node (node (node (lf 1105927) (lf 9150638986443679940632) (lf 1105927) (lf 1105927)) (node (lf 1450149) (lf 136347495645260) (lf 1450149) (lf 1450149)) (node (lf 128656485138570) (lf 7969885240535582031904) (lf 128656485138570) (lf 128656485138570)) (lf 140204243271902)) (node (node (lf 2214731785) (lf 9371765739143089799212) (lf 2214731785) (lf 2214731785)) (node (lf 16174686383) (lf 9371999957110039068772) (lf 16174686383) (lf 16174686383)) (node (lf 1777753) (lf 130854635290686) (lf 1777753) (lf 1777753)) (lf 3211569)) (node (node (lf 18143619751945) (lf 9372062981116543303732) (lf 18143619751945) (lf 18143619751945)) (node (lf 102816283967642) (lf 8191075021639542636556) (lf 102816283967642) (lf 102816283967642)) (lf 15369543845) (lf 12080701492)) (node (node (lf 35736342732825) (lf 9371972912422530613306) (lf 35736342732825) (lf 35736342732825)) (node (lf 11953832472922519257092) (lf 104463671476246) (lf 11953832472922519257092) (lf 11953832472922519257092)) (lf 131407411994831) (lf 1116976278524887064))) (node (node (node (lf 13490135177) (lf 900825483422728220) (lf 13490135177) (lf 13490135177)) (node (lf 8633913990596238000266) (lf 17046683738) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 7449731147) (lf 7453340379872779288612) (lf 7449731147) (lf 7449731147)) (lf 3227913)) (node (node (lf 1204243) (lf 131952938975276) (lf 1204243) (lf 1204243)) (node (lf 12148170915) (lf 84671522357256) (lf 12148170915) (lf 12148170915)) (node (lf 51683154018330) (lf 118761215164496) (lf 51683154018330) (lf 51683154018330)) (lf 3162439)) (node (node (lf 972865490711134344) (lf 8855337975369133785142) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 140200686117051) (lf 122055186694156) (lf 140200686117051) (lf 140200686117051)) (lf 15504023753) (lf 12885426187)) (node (node (lf 864779649745617040) (lf 105559559454784) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 113812943986883) (lf 7969930271034297679894) (lf 113812943986883) (lf 113812943986883)) (lf 7583957040) (lf 7084369463003828371480))))))
set_option maxRecDepth 524288 in
private def p25932 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xb4c1d281f69c8b01ac0b681c50299381604381b9068a3aa40c546b7810e1b14360872b0e661b6435b8e7c991b381436a4bdd9c8a09ba356ccd71d5a306c6468ca717ba02140dc8345020a0194159820b064a1ab41384ead992a32bc610820b010e0aa41a282710dae1cbc366806505523a946e54191810a0642755c64b0a2537f66fe81410a1a1ac437783788d5b1ab436b440b80de102a356c72f0d5a05020c8c1911d531aec1384ea78392146a735cd7d0a3539262e886648d77392435d46ef8e4a1bba375c2b300ca06e47358dcb0d9a1cbc3754ea5992a3a8e1928be49d431cc435a46d1854e036c6e582870da13a7e04180db0516010c04b4e9d838a034a715ce2b04e135360478d4c9aab01446aa4e9b858617ca27cc4f90c25090603282409c1b01a470646998d3202d274cc0fd1d2f122c0694e9590e6026a749c2dd01a50b7e16f80d28d4b1cac3524e91882e3a3e2fb84ae9d1b0e9c0f54e8b8dfe19ea73bc0611ced3a2614182d29bf737ec05a4e87855a372a386c7330e193a1604782b901a51176048845c9d0703e40fc4e8186660e8a230c09108c139fe20e84ac80f701ec71281f09cfb09c4008818a9cf700e404d4e799c461b5a73bc2d71b0e372a73ac061082e0fe2739c711095d1a7634e80b49ce302d434987310cf601da737c36503d535662918d589cdb388c38a4e418d2602d26e7cdcf04811b4604b8e410da1398e0308e629cd70d141b94e699c461b82733c0df1ccb018403d4e63807a01ca730c15901be0a9c6ee4df380c237ca72fc3a705ad382e29184b29bbb018470587250da208fc00880071bb9382e03086830d62382a6fdcdfb04850dde32683768ddb1cac3764de3816a378c0f84de9802e02d46f4866c9cbb1c9436d4e5b8212395a72cc0d10981395e03581d302911bde39786f68e131bc4384487390e602d272ac6950169356605a84b31ab21a4a729ce2503d5394603080d7012e01d4727ce230d1509ae1a2826a9c9b0aec1cf4e4b810e09aa724c72b0db1391e38d86f10d21391604b8e438db63906392868e9c33022c07782971c3119de33b871a8d371a6c05a4e3f85ea0c426c2c6d31b0a0b4a71ec251067138ee0e683a29c73097c1da4e3781da37d2350c6a10e6619f271ac2f5069538ce24680d29c6303ac3834dc7817603046e34e2f81e607da716c2f5061d38ae05a8de90da938a639886d29c4f1cbc3664e258d86388e397867e9c3b019470e4dfd80c602d46fe81409c43033c1d14e1f8daa381416a4d7b809a35ea70ec03b00e51a2639986889c3703c470cc0550141385e04380650416383c13686cb1c2b1ccc36a4dfb9bf61b326fbc0651c1d22fe0d7819d016a0264439c6930e621a1a434c0db05160b52383c08b0096028233cc86910e6087c45f4677816a19e434e466b8d921b4433586770cf61c1c6fb46978d2e02d26fbcdf700ed384e05a83f90d2e1c0e39787029c231b4439287069c1f082c1204e0d888e0202705c073000a04ea704c09705a6381e3448e058e661b7a701c0911c03121c0694df99bf202d26ffc72f0d5937f63568dfb8e5e1a5a6fcc6991aee04ea372c6770dc937de00483f89beb022c6e346a98e621aa26f0c0631bc137ce0398dc9816a372433d4df18e561aea6f7c1b7027537b639886c89bd71ccc35b46ff8e621bfa6f4c7330d29379e1d8839e9bcb1afc0f64de39b921afa0cac08d032937860828671816a1a5c33886ad0279377e08481468d5f1abc39586ce9bbb04ec0398ddb8d521cc433d4dd983d6048c6ebc6c11bab1ccc3504dcd811e37326e9c6770da13746299859e9b9f1b4405a86770d353736160827c833302340cc4dcb841608fa0ccc10f0331372639886929b8f014c0504dc58176370e05e83a29b8318ac3284dbf846e0c626dec08d03310e76312864287370e74066839a9b77175c3304db989c219026dbc1f51b6b0ba41dd4db383c214a26d8c187034936be31286529b5b0bec18d4dab8c6a1922108c211006936a631686529b4f0bf418d4da583ca0eaa6d1c2fd1b4304bc18d4d9f8c6219826cec0fb0775366e3108d99805e00c42a84d97858209e20f3c2d103ce0eba261c2bf04f512e625c80bf09850ca6316836b065136561ad835f011e0834160827a9b2712546b24d9186fe0d6a6c7c1fb03f2071c1da4d8d862e04340994d53879a354a6c5c091091e0f342304d89821204ca6c3c6c91b0b1cc436e4d83817602fc28a4d81892a35fe0e985148dcf1cc43734d7d817e033c0fc440380de100a6bdc06901e605cc0404d798e0a35de39586ae9aeb10146b9c56f0aee18826b8c2fd063135be06280cb0069084610782110c4135b6037848f080535ae31885129ad312640694d67891635960e485149ac703cc0e2816d03f10806079806902ee10fc04041fb840202ec0fd4d618c6219226afc48b0981357606681fc9ab712b437f8d598e621c426abc2bd0be1354e048848f08b5145e04883c71aa5144e28b80cf0a25355603480f7087602026a9c48708b53546244842f0805353e22984fa9a9b0b0c13e4d4b842609e26a4c61f0c2e092c19e4d478c3e185c0e581cd0675351622985009a87045c0c94d418992132c01a4d3f8c1a0c3a69ec2cf0bfd34ee17c8365069134e610982bf049d27c64f384e113e134de4be84e1131934d625384ab14c5) (q (ReplayFast.packedGroup 6 0x9b473c80728a0b141427d4ca78086081c644c0971c8609b261fc087050a081c0a54c3981f607e21e5c3ab02950f261e583c90c4130b60dd871e985701cc6ed86c898370bcc1874ba9833e2ea25b3c0db00860a2c5b34c1981f612ea60ac4a708d530460848148981310342044bdd80a63a22374c2711c2a1ba25d4c10315f102d664a80b506462ea46668c1b194e0cfe1578345041609c436b8e27047d0cde19b8619067d2ea65d48cae978b0a0c0504baf9c220fe25d4cc95054e02d4191820b0d9a1b2c70a82711d72335a5cac1c11bf901ee030807a82970a940a54b6781063822368c0830da12d460418e94968301946e74b0f80ca37ea45fc0d9117d2c2e0378d74960f03a47484b01854e39da335c0670cd52be61578e0484d7021c1354af381c639fa399c4771c151cc61548e5e8e5f020c728472d93e227ea395c1b11cc11ca623a8e748e4f020c73d4725855a385a03bc06100ed01ce030807280f3018403c407580c201d20c5c085031508fe032823e8137020c04d426d810e09b20c6c08503190fe603383f8812f020c04b44578112115a1fbc06707ed0ff603383fc87f7019c1fd418f810a063a122c0650489090e03282428283018c0a0413d80c604f209fc063027d04ee031813a88ab022422a40998106026204ec08301391c8e254846a84e3021c138466f8e5e19ba351c72f0d451c7e3988e408cd31cc4334471b8e621ca2385c7310e151bc637887268e0f1bc438d46fd8de21bf237ac7250e591b7e39587228db71cac38f46c58e561b12336c7330cd91b1e39986f48ceb1ccc36340178cea005a339c673002d19be33780168cdb19b400b46698cd2005a0b5c0df00c205aa36ac34503720abc1b946cd80ca3a1a364c10500c637ba35dc1af160d130e04784c28d6b023c6cb46ad80b2363234ac06f1aa11a4e07d8d5e88b7024422d40a78116029a22fc09108bd093e036824e8503023c1404279811e09e213dc08f04f509f6047827c8cff023c6a5427f811e09fa202c06f0809051e0358146829f01ac0a7408180d20202050c08b0141029604580a4829301ac0a44539811a350a0c9c08d0325065e0468196880f01bc203440980de10221fac3cd1ad90806028820086d301b469c4327858e38ca05ac0b519ad052e6c2826c823703940d7820b010a0a9c032810302be066c01d8e1d0cf61cc433486b50d92005c583818d1c1e372c29c84c7068e18bc30940b58d5a1c1c1938cc3055202d408d8c1516a230646048083050e082c759411b8372046c032814b161e2dac61f80e100720e9c0ce8693175e05ac137c1510da505ae729807282970aa4035820b02d63ac40a5411b810a0aa46448b0b18722d9c1a280e1033a00e41438bdc816b32bc5ce81c5055201ac04380b5172a30545808b510076019410580e1050e09b436b86d50db61cbc39987250cfe1b3436f868f1d6a372c169809702a2046c1b48147006230aa05ac087173a0714154806b03720d14137820b04e21b5c39780b5028e054475b40b58552021c1a2820b04e21b5439986950dae1cbc366867f0cde01940dc803101fe381435d80e1016a383c238856315e6067c01d801700ee0fd4206840517112bce2b18471168200e400b807707ea10342028bc48d772be40cf8af284df021c5b38ba9050e040c0cf826f0d76062a5cec1c500d6059c6ef4327864e330a583c0850206066c0c54327864e32ba03dc525084201ea375c54d00691b4e08486b780d6052a349c0e102be066c7298e1c864f1c1c3568ebb0d263254610816b841601940a88087055201ac0dc8345160e09c436b86d50e5e1ccc36686950d821b7c37486b702d633e46248b1b01be0e9c0f88e5f0dd6383c05a83750a420c9c2df864e8d6f0d140dc806502a2021c1548af9173a03841d381f11cbe02d43758e0f06ea0c9c2df85098a12193a349c06b0d6e39145808c090d263af45ca4693874e06cc070820b00ca021c154808b02be387433d867f0e621cbc34986d30d861b8405a826d03e2397c14182850946304470d8c2c9c8b01ac5838ebd1c892c1e154808704160d1413886d50e661a5436b872f0d9a19fc33781b900ca040c702819b160e038401d80b51c1e005c03b84710ac60ef41f8840d080a3172722c2a9010e082c1a282710daa1ccc37486df0d2a1b5c39786cd037201940358af9173a03841d380b51c1e397c1ba84710ac617d42df864b179617c405e80cd1c8a051a35bc2a900d62c2c60a8c3901c206e41a283a70d6e2ea475ec10902951ade0af819b0d6e07aa75dc08705521c1c3568c9504163abc0a881671d6e1cbc36b82711d730d146104eb78cfe2c6c5dc8eb581c23872615c20b00ca021c36b86d50e5e1ccc337867f0d9a1a5400b80771c1e02d41f8840d0ac611c42028c2a9d5f07140a6c06b02993a2607680a38116028a722c01d068a021c154808b04e21b5439980a10dbe3a22383ccc30d5a325465782a9010e082c72287071d5e2d4460482871d6709b436a87330dbe3aa2757c20b05522de462480db050e06747574eb181fe04247028eb1033a066c5a04eb196b2067c5ce4eaf810e0d1413886db0e4a1a3c7028005012d3aa61548ea88e0f3084105808705520d1438382709d5b141467d470781d61c1c14186d50e661b7c1548c491d5303941d382d29cfb09b436a87330dbe) (ReplayFast.packedGroup 6 0x71c7298e630657386463b413598423b2c64a807b026a03bc07c832b19ad127601c841d08d20d1e03a8e4f01310cae76082ad04160d142828270852f2ea45bc418583a6051a09acecb192a0ab4105807b168a04d41a381b91d820a5c5c1803900e619ec33e8ded1c5237543668271064606140c48b9d024a2f0214bc1b91d820ab410582971c6e2f0401d832b00e50d1e03d8c951d962d14156820b010e01941a3850504e20d145c1803900e619ec33e86811bda1c7c3448dd50d8a1b34238832317ae2f045ce8c53033a02640f6849d1a1e2e1e30284be8a0b0ab404380650dae38547118e271caa01cc7328df708e200fc01c840d07e6158c5c38e1d17110d1e03d8c951d9631fc66b432b8cf637b471486cd1bee09c431783470655131e156820b010e0194081803b033601cc33d86811d4219a4362818d03da131c2824c7f855a082c0438065068a09c436b8e151c32388c7138e551cc601cc7328df708e200fc20683f30ac6320c70e8c8497af040c0cf812497532ea45dc4b45855a082c63f8bef068a09c436b8e231cc601cc5eb8039168931fe1568ec31bba0c9466b4b459c322d1214bc283052e34e463f4ecb9d9601ea766c5e30cbd3b2e1318b1a9d9317442d64ec78d9a3b1619186b69d3b01ac74e4ec3837206dc5f74ec1837206bc6294ebf81ae00e40394ebd85621a5a75dc0d109753ae61d286d506462e74752450580c2141438f4eb7868a06e40c54eb387423ac6181835e9d330aec0ea8e989d5b07545e24e958be217bc748c5470b5d3a1e29284ac9cf70efc1fb4cc38ba6034a03dc07b1985397e084814e864f074403583269c4b158c2024ddf829200c42014dcf83da02646c2c6890d8101ee03d8cae9ad300e40ce816a9abf12646c24c89892a102a5e2c2c71ad1127e24a8408879715042d7414b812e048c05ac6a30d1501ee61080b502a2325410582a700f60a1c1368e5d0d1e036c0438065079606bc0ce8e7b0d36322404e80451636338c6aa8cf7093e376a05acc21192a082c153807b050e09b472e868f0db21b1406d808700ca0f2c0d7819d1cf607b434d8c89013a0114238849d19c62c6c67b80f7087612ea03dcc2116f20f2c64a80b502962c6c03d815102be05645dc8be50e4b0744608411b9c4a07b203dc11b035e03941538725017a02ec0788cf700f633e45e28073007e13646714bc581ca021c15380651abd1c9608d8053035e1c945e28e5e8e4b2f143924cfd878a16fe24a84028237046c5dc414b81160f2c0d780e5192a0a9c05a80eb009616fc0a880810296373c034808700ca2f940e88109028e0c8c3668dd30d3611c406982c719fa11e42418cf7085e33b26e7c15b089233e26c2c65d1b0916fe1e58c951d0e16fc64a83cb1b9e377a743c0eb029516fe07585bf02d22f926efc1af054e082c13686d71bfe377a653c289194d38267048122991300e406b8c889cff12247054e7d88d2026273dc0e5033a0a1c6444e798912100a73bc13d1aee19ca73ac489097539ce17a83489cc303c40514e5f81ca03c41058065054a021c1368ddb0dae38542fa8e231caa3994238840d0979357e33d86810d061c7c72286c50dca0e946af407b80f610841d28e651ca7391433d4e0b878a100a693c03307d91c960d780e504160194152808704da1c9470586d71c2a158c7118e551cca11c41f9840d0812349a70bc2f90695382e152808704da376c36b8e151c4639542508e649c131aa434f4de58e3e37926c6c71f1ce516fe0258081035e082c03284470b7d361616385f08b7f012c0408bc50b7d2f1e017823a8b7f0394152808704da385472a8cf708ea10d4676414b8796039464a820b016a052c5e381511b0a03940d7820b00ca0a94043872504da376c36b86d91c2a389c6f886c51caa2ee411f86bb0b7e066c0818323068633f40f6818d073619747564bc780960204223804b079603940d78c95041601941528087178e1a6c72e8e16978f012c040806901160f2c05a8bc71b1a058467b8cf908ea10cc6764d8d879602d40458069178e066c0258c95041606bc5e280e5054a09b46ed86d90d8a33dc25181ec9797197428e4bc983aa14522e6c6f50b992f1e2388bc708ee11e45e48bcb03aa36326bace0b073133361e2840a879732541058087016a0d8c6ba80e11c120f2c7048d75192a333407d8e529ca3391433d8e509ca7038410582a519ee2de4143803904da376c36b8e5d1c461a3c03b84a70e4d3946039803916f139161058ded1c5208fc138832306860e62666ce091aea038464a820b054a02d4722815116f20a1c01c8ccc9c8b082c0e38b7901c20a9404382871cf939060e8814c9c1338246244e118686062a704cd75016a03841b18e091c2231da70fce2300ed38761e284049c3703b40fe4e17978a09b2708c0551d11382e163865e9c130eac61f4d759aea38247054e0f877e0fe2705c0db16f138266ba8b1b01aa381602580a287972d6414383ca9bfb07446fdc109028d37be0db8ddf820a04f26edc2a51c3e09b20a5c087074a052c6e7c2831c6135d66ba8b1a9b971c442564d759aea36161428d849b2f00bc088831b0475363616380d29aeb02d46ba8c949b0b098463b4d758416021c0a58d6d86c60eaa6afc1f109460b5a6a8ce2300e5352e0d7819b007605aa6a1c0f1014134e6103803d199b))) (q (ReplayFast.packedGroup 6 0x22c047808d1692300c0d08b8e8ecb1e0c3b783670ec91e0e1b283710f052d5e048808f1d912d3e2998558967f2d3c59f8b9b033e2d5a5a7cb4f180d3be601480c1029d2e4e2e88606969f2e4c0d08b4e967f066c0ce8b3e8ee7141c3b94ef780ae028277ac5c51b810d2613483489de7085410b86209de3188410b835e9ddf021c152869a9ddb03f425f4eeb811211f438f4ee9825a0c82773c0ef05260282772c59b04f53b8e07c8ee1838e034a76fc0f91dbb07240694edb99ce107467f4ed9892e102276bc2b905223b5610682789da7071c15d83b107313b4602780809d9f14cc2ad4ecb859e0ea2054c59d01513b1e01c846501313b1627b84549d870a1c04b8e431c953b0615d83989aa335443454eb99c9e025a755c04902493a9604782c101a53a8e2d58d8a9d2f107c03a86a18d420492729c1151b7919c603186709ca303cc0bb80809c8b152471dc63b0c41323615282d3191a392a715c2a5040e0a141364e1d8396043c0a74e1b86aa1ad26eec5a11bb70d8c13383589ba70dec18183589b0b0aec1d14d698a62184a69cc5310ab1344617083ba9a1f08bc18c4caf821636f2644c5b70ca1321630c831a99070b041d04c7f8c3a1582631c2fd06bd0c7611b831c98bb08dc1904c5385f60c72624c27506bd30862a085a89813141c27f4bfd8c4a19025fdc2eb07752fe6304855697ef176c0694bf584ea16aa5f9c27506b12fbe172860697cb0bd41a74bd3841a09ea5e0c089010e2d625dcc2e107692e56254846c96e3021404181a783ca069a5acc5330b452d1616083551c752be6044847f0e3d1bb604580ed01a51bae1e2842508051ba60f58d85012d1b6602b80a28d5f038c06b80e116e117261fc8e8b00ed14360e480fb1d2d11c60d0809686e7151c2d44297807e104c1fc8e8b00e906660e5819884e3025c6c281ec83ef045417e8dbc827706f4192813a8283070c6de410781ba0114234809a81530a141038dda80f732bc054807b192a041c06a8ecb01be035c6248c21052e31dc5bc4107984207dc76580a902a20dcc08387250281063e0e88148820f01ec0548c951d9607dc0c78cd702a2041c1b98471019e075c08482711d823b142864271855a082c629834504e21b5c7138ec688e3054460884708a1b0ab4105834504e21b5c36c8e270dda091436a83790ac6077c325850d0c06355a238cec101fa082c0328b450d5e11c42e4816502b22fe45fd848509022ff45fa8603085612f22e4c345055a082c032808717a62d64631418f83ee3b040548c951d96041c19f81d3168a063c0ac81d317c9153e2a786ea867f122c28a41918916146a0c7c20b055a0d1413886d90dda2f4c1928eab06f1041e083818f03a205020c7c37302a230440a0cc4902b22f92083c373055a019404381511d82041c0a0810903a6063c6878d1108ee1a6c6e98ec6831f0544762833e82830dcc08380cf1d820ab41058065168a0d1435782710dae388c713814102b22fdc23a8bf51bee063c2b1803f08160f145f9418f855a37dc03b85631811050610582ad068a09c436b8dff17a604141928140820f05446088ec1055a082c0328087168a0d143578107178204140ac832503222e54631410784160ab45a2834504e21b646f88ec100ca1abc28186e90b92077c57c818f020e13ea2e4c20b055a0d1413886d90dda11c45e983250b920de25a2cc5302b22fba374c2ad041601941a286af04e211c436c86ed06ea1726325851a86e72ee40af8c4883ef308403d80f91d963254054815106e61ba462e807b0152325476583730dd207dc0d681c50392335c156820b00ca021c1a28ea519f62d145f241f781f207da286c2ad041601941a281b90d5e09c436b86d91c4e37c43768245031e0de428685c91a5d1ba6156820b07621ba20fbc15103ed1ba63748cd698ef03e45ebc05301450dce07c829782a22f5c0e28297076207fa14bcbd7038a03e40a88cd703ee082c1b98296968b04145a24c65819a07da62ec1c703fd2f5e5eb8be486e7082c156834504e21b6437681b9074a0dcc1918ea3038a051c00e8e8897af05545dc4bc197ee11dc5fd4b59820a0c945a2cb9503211ba61a286e91d710f461e883cf0c411abe04382af068a38aa054ccaf015230821f8c0531cc104d619281010d9a1abc09d40a9826a3b2c06b8b79026a3b2c06f807b015231241d881c71c3502a605481351d96037c64a80ad1892082c71b828304da1b5c71386cd06462e747528cd6815304d4765807b0152037c62481c7076203540fe40a9826a3b2c07180a9015a325467b8bb9020600ec66b820b00ca0d1413886d71c46389c33780791bee0ef420683f10ac614146764669803a0522282c4890809131e37686d48657176432f4135826a32ba0c4c2fb063104d664a807b1d9604d461084c7037606bc0d682bb055a082c0438065065614145ac8c63007201cc33d8ded1c521b346fb82710646158c1a18189074619a432e83bd18ca159c6448c5c8a0b0cac26381ad05760ab41d88e508657131c19581af035a0aec1568e630cf639141d88c48898f131c2828b44975311dc38f4b4586c60b245bc8c49075235a2282c4c705760ab41d881c71ca1131e28282ad168a19ec1058e2904da0a0c6248b89098e2ee25c4c0ef1be92e0e03581d101a52d16731825f18ed141615d82ad0762) (q (ReplayFast.packedGroup 6 0x1a402f806f004605540ab8b1e804701bc011806b00d22bec20c8be880df009c02f806900461034035806f15f6105c79c8f3c80df009c02f815509aa01a4011840d0f4e103c79c8b1c80bf01a402f8f771eca2c74011840f09aa2c5a02fc05f01c2035c0378f7516dd01be20680cb017201bc30284bc80df008c20b806f1eca1354695405f804e00ec039805f1eee13547b247359a1233ec2ce8cb48e3706c409ec101027903260df813c80bf008c209806d1922105c67286830dca19ec38d8ded081a032c06480b900de01a401284c11e5a17d43028c17197e120c2b382ab05aa37dc2e582831dca32aa011cf6300de1034013806b17c6055479c8cef01c604040368c9300d2017c0128b3319e606fc23b8735004633041538eb50cf61c7c0438083010a32b45bb8c1f04ca0a5470d40239ec6009c035806f17c60554080840d00463ce467780e3166633cc0df84770e6a031c05c83b103f91cd6035806f17c601b4649805f066e335415983250e6a37e2599c06f081a3ce4677850316653dd605c801901453d7e14580969cc3137c322411b859e0eba011c06f188e008c7b180df004e00ec037806b1ebe398408d8be29ebf3ddc7bd4023804e3d7c063802303253d7e0cd806f183d046e0d8811a9cc3148c5994dcf8342036404c4af18d461ae234ec1a11b9d04e602080d91ebd009e06580b9081a3df42608f75004e04e4037806d00d601a402f801916322c2457d8b17090206fc1df8f2d0c0a305c588856707fa1c2434e8e6115e13df67ba802700de01a458c8b17081e2c7234ec083054e036c34e4f77881a3ce27bac0cb1eea02e420684ba9eeb3ddc20e8f751ef701bc677411b82b2046c0394f798516026a7bbcf75004e01bc6704f75882e009c206806f1e7234aa7b9c67709613dc6102823e9ebb09a469d4f578b7a0dac6e046f195ee3d5c5db45118d661bc4288402789aa103406580b9004e00647b28f711eba01bc0348f731632107c6704f738832104458b4f7180de01a45de8b1f19e2136c2098ce69edb07942964f6580de3d947b684191edf105c67f4f6d99e23dae2108cee9ed3087c18a4f5d9eba12f27b3c03918553d96037806916322c7c20a8b1c9ec701a40378b189ec3312c20b8c469eb31834188413982721e627abc417177522fe04288be82732ccc09c8f590a4d3d4e5f08159188934ae6778d2188263392599cf53166634ac20e806f1eae13546904f5f834202d2695c4210196031c6954f5d8b160fb27adc6250c9d3d6627087aa96673d4c034806f16663d5e06580c70a292d061028b409ea7103c20b80cb018e01a47a9851516593d561e184549bc306dc6f04f53882a032c06384d51a5714546954f51843e157205ac099016a04922e4cf4d1631001e00a80070b913d3e01f80751e6f0f84363867c9e630b941dd47a780d22c5a09ccf3709de1e1479887990956164c3d34137827204dc6f44f4d882e10746704f458cf61bfc1fb4f43882e33ca695c06f00d22ce420b8d2a9e6f3d147988f430b2e1e1420a8f36852f0efc14b4f4b9cd20b527a3c6c707bd3cc679880691e862c847988f431e8d3d2631585bd0c9d3d1e0378d0519e610642cb87849e87032c0638f429e8b032c0638d051e871924318851a9e832c7c0ad8afa9e7f054c57d4b99973205640af8b8c97332e640aa8bd09e7b05545f34f3b82b2313a79cc0b9019612ea79bc06f19e53cd61b58da89e670dfc1dc4f318b2e13cc06580b900de01ac034859309822f9c6778b1d0e7605545dd84d919ca104c3c24f2f80da01ac17d833c9e5b032c05c8efe9e5701b40358385066d2d061538b408cd719ac1204f2983963c9e0b881489e4b0efc20883f69e470ad41204e1f895a387c38a4f21809603ac0404f1f8042009c01680331a82137278ecd6f0809125e24b84049d87151c2d84e81858a3a026f8c3c708b51af631c866080230aac06d8696800b0d1414386bd031600140088ec28d7b1af46f88e5d0d1a09ac00380969d870a947614f1b80c606fc34d4f1987aa18820b3c1670291091615682449e2f061c27e4f15812a06aa2ebc5d71e2718dc32f4f118a66155a787c639070a198a786c3dd0aad3c2e0e38ea49e1314c42ab4f07812a11ba782c30102560c7a780c057014d3bf61da8dbb859217ea60bcceb1646104c67a4c07961232442098c9296d3321c64a859d19391ed603d808b011e0b843cec22f05311e5e11783208ee313cc324476b8a0614aa03dc7710ed601ec3df875d0ea61e4c045808d012a061c5a647578c6e36ea3a5c62306c6198239fc28b16d101ee03d874b018a030404687970a2a3c0203dc7b50eae1e5c77e864901220234047807b09ee030405b808d09e61e743a58c070e7d1d5e3cb8757011e0234134874b030e305a781c4a70bf11ed631887970f3a141c3da4f01830e309a77fc60109813bf6061802b0b0e093a3b5cc030ed53bee28185b30cc9303e28a8664981b2e645c8819d1679301e0fc81e11809300e31486429737022c04782e505392e5e1798b4a96a70bcc1884b4b823e0c4259dc21f1c591dbe047876f167606740cf8b9696771dbc045808f1676066c5a94b478116023c0468187012a2d1c5a5828516912e3e299826908a6168a5a3c08b011e02345a38c0d050e303a3c1c08b011e0a722b6c56d0c410d3e134834e8edf) (ReplayFast.packedGroup 6 0x2872148d033052141b61458df69ee717dc7b9506b8c562a62834c0bd01760e82833c4631c3d41961e28406a0c7114c52c5061a0ae0c6282fce47096141763868712933b161c4ce505b8b6a2b42803c391200e0d6282cc5370b4120ee272883a9d73152475c4ff39fe600d2813c503204d415e11482350069415631685a2a0a718a44c750519c8e12b2827c70b0d0d2b465a785fb050a4102037c2a500dd1b7e3168a8a8d331a6436f850e95970c3c10f88f8958f2b1c5658ad0a09b052412a833ca09712a429650498a0e29ea823c5b72081411628388369de33bc47e35043843e184618786110ab1410629985a0a07f367c24c8f7ca07b124428a446b88a611aa81dc3d1081540e606784baa06f16cc2818fd0a06b03441618c0ea067124422e5031890e1172817c50306c63df2816c5b71f3940ae1788fb899070d7c641835aa05318ac5144acb8b6a2b2a813c5b30cbd392e103866f0dae392a280c4530a0138ee29f8e3a86130c241ac502582920cda811c54504561582810c26102f9407e25484ab1259407624884931fa1406e29b85b50b4140662298d2ca02f25442838942a02b251427287f8a0270d6c1ae808f06114046046808f06b9403e24c8d64a01b1394270881e9a2720e42738a2498ab315468a852518b13156290851f18a9315e62b8d130a463462184c309061600d27fbc303071e18e47fb4fb79f6e4002805c37f076d402615c827aa00f0b0c33050058c522632801c0d10a29375e0928dd703d940061bf86629bbb13845184a358952129451a4dc18a6e17146ee8dc09fff12a42fc4d2d894a34b27fec5b50bf13f4e31d8fd28afb15f45554ffb8b6e17e27fcc5bd0bf13fde1ac84c31e713fd62db859f0c1219427f6c1831f9f0c0c1c7835a9f430c0c1c783589f330b3c48a446d895202542364ae3859e17ea56cc4a90bfd24560f283ae8c1f0ccc1b045a38a0e194a1eac50714ed0a462c9845d0c1e0cac30c85d71f32117c22e83c707aa00c42498487019e11340c9891506be181c13382910ac2168a48ac0331f8d183e7cc860f129d168e5ac85a30a6e2b62307c45d0926121c48a8bef08be00c406780d11f32113475982671f9e2d647d08ae314d22b0c7f685070c1d3f3e22e8493090e24545f780cf08be00c40688eb3078e0f547e749159f32162c226858515223f2448a4ff38c763fc62a586209fdf141c5444fcf8ac20a443034fc786be0d6c160827a9f333f1c22e8f991f9e0caa7ccc45f0062117406780d1089a3acc1338f989fdb3acc13385a29fd7137c320460f8c1e353a7f4c61d06b13f9e02d83ec9fcb0c0c1c583589fc703945a04ee58c763b927f0c36b07513f7e18186350c413f761d083589f87092c7e14fdb812a2dfa7e3cfc708b93ace0c98eb306b93f6631a83389faf0bac1da4fd58c760cf2176c2eb0c0d0b7e17682de9fa7092c19c4fd18c62197a7e7c6230c853f3631786429f9701540534fc9843e2d3a78cc3d31e313f1e1758f8a922b246448a85370b8a167a7e2c30306f60d6a7e1c63b1e710a3604a828c9f8301540514fbf85c60a6a7dec2c905353eee0f2835f06b2060c1b181a7075a024c164829c9f73086c1874f8b890e3e2a7dbc6191b213ed604982a09f6712942964eb383263aca7d8c303071a0d627d7c35f1f5b0d640e68192909307940ef88489f5707842964815902a22227d4c4e109ca20927d3c0cf07413e962708a849f4713845fe4dbd805e36f2571cb5915c53e865ac8ab89f3f0b8c1504f9d8c5a3e6e1b5865097cb061c5f245018a02168a7ccc5a30c12190a7cbc3630ca13e5619d8f938396043c0c94f9181f613027accf590c853e3e6628c410a463322563c5b70b8a2b1a6c6c0e91b193b6e76d8b1e9f1b0b941da4f8b8926181a5e5cbcb02fd3d6e2db8f5a9f130b841504239847215827c3c5bd1b813e160e180d29f07098c150481583c220527c0c4ab0a593dfe0f281a4857f084c15f82809efb18c43314e1f81c6387a002c2a9000909c606c82709b2f04246cb46d180ca1b4234ec0e50d39032e06c80ca8023020c0084f7b87ba3c2209ac1bd02692c1e23c8b06960303845804bc581162f127bcc1c303253dde0218f789cfb037473e4ee385763b8a238c04108e1127606e849c9a97057c6a5426b855e09aa399c0e70e651cc607287308e5f00e4397445588e611527bac1cf0325373e0208dce82cf07140b34e8183a23a02794c10f1e511c9e06b87269ecb0bf41ac4117839e045a33fc2bf0cfd10162c285950809001e2b380068a03183c2804f6389320b0c0694f5f892a1baa79ec21f05193ce618183389e5b0e1435e4f2381c2001a72fc2fd06b52f2e0a68e5f0301292e1428ea88cd7124c16185a50bd9001e003866a948f12640ea8bca848b082c1224a439486291c2da8a4a948716f42db8a4294db291c1ee8a6c9bef00e46fb4117822e36f25e2c06901d62f12702c0eb1c093b9631083c91d73152c01a44558782118c22a4e0d86be0e8a24bc573092d37e607b8e0c8987084c2614df781ae3ae403945eb83a20e822f4c5e901a217aa695c275053532b62de86509957106c234804508ea0efc7928f470e012cce028844101011e9e31386428dd3159c791469d83423d7a065c0410d39009e0d8802680df392c72e8eee80bf068406c86e8804f03943384023804e)))) (q (q (ReplayFast.packedGroup 6 0x310c0ac8bde9e7f031406085149d63023c0468eb098c709a439f48918122023c2d747cd818a3cfa3bcc08f011a318a3adc75b0f9a09a43bc488d8c6e3fc2445c88d11223e1c44551398a8200c413a8bf50796124c22d5137811e02441e5423987d608e289ac2751a5644ce14f80ef01450bde17b811d062144c62c483f4a25f21442548834a25b03cc768413f820204fa895c6ff0e3944a674590e0a24f121c25e4dd384ea374a45ec2590769221e44388bc84830a9c12051258d12373a891c6ff0de544860de813ca153038c85450d988ca387a850c04921b141168228844869f0bd41a7462d8c5a0dc4328503f8a8e16aa7dbc1c903863eda6cfc37f207e3df46cf90a12015447e1b28d3b07523ef61338fbca23b0e5c0a4508986720cf40e890890291446e1c28bb8a2330dfc1da510d871e3f0a772c21f0e41349e00f8d269dbf014c0534e9981e607e2734c4991dbd2db60e78b6c9cc741fc77241ef8a4607ba5b3c3a705522d9a6ebce691cc522e645c83850d7a0ecc0fa85d8980b3f4474c8d9e969b04040d88dd6942b16dc2d0453589324432112ca15180a2d3200ac28b002a002436586890cea3ddc112853507b6155a2e7c5cf06e5445e0d781b5036630a250ac1a1169926ee159824292f328544dd837112f1001e24180069e6f00fc1e084671e6e445606b8076a22717a42f684990cc544461618280a21f12242044b4d96aa066c5a64c05833e3012886c2c70bdd1b8e36286e29e833d040b2815917d1442e0178132a21300b41f651078072025a882cef304f1440e14382a505a539fe77986b49cd339a41694de38552378a211c4231cfd0fe61e1847b07f1440601c8074a1ff14bc2d750fd8c5225f287dc0bb019e12f284bc01d212d37ae0e9814c8d8337ac3604c8d840e0a14646509780620fb245bc6fd0d2122762cb8f208fb722dc3ed81e9111507fe07981c503fd225e44e88990a0e225a62bcc5518ad36260879096941701346c44883829a1adc05d8813803a0202205c48f079a102a3ebc81303d207943eb48139026078444147e18fc2282c40d81e111211f863f088bd03be214a3f0c1e903ca1f82743c4151d0d170e79082648a13170c28450f9825e0c82390c7210c853d2e0708f4b00ed43de23984aea1eb017411d50f3a10200d4094831aa1df0bec6d04f8b8c821c8630485588a1f124422d418d8a1e06346f587208ba73e2c2e985a8917307cc1c183b2910f22e444350ed846e062245cd0ed11720e7445d8587116e16f46dd90eea1db164c87650f186c63bf2877c39d1176161c45b83b506c6164c7c388b8a1db0e7445d50ad8a6642b42ac43b985ca0ee2875c05d16e5404e0359013021e00d2874c4f718253c8e1538f229c03070c04680fb1c013a3e0748e8e9bcf071c6f34e7180c239c2873c03b0206066c06f818d20d601d2872c1bf0279438e2408f24a1c311ec1e183f6a1bf108c67e50dd820606bc0c64347883e119c1a3421784fa09e410b85a8a1b7043c7ba4e9780763a5a86cc3bf08220f7a86bc0a321ab008422d50d38a8216aa868c4a90a55433e2e885aaa19b13cc6b050b3a1661eac3cc873b09ca1912865cc99064a336a864c1191c7d431e2c4876ca18b151c5fa50c38c4a3faa860c30306793d9e06b8f669e772fac79d8b20a17f337c2b38cd4975f120c1028baea17b11342d450bb8b4a118285cc21f1a7142de272873aa16b163c3cf50b38b2e008e0118784a163187430a833ca15f2c242b38b18a15b410410d8267053542ae05182a09fd32fd413a8fe88d3b010434e471b82a61c6a5e2c1d517893dde06d8f7688e3036423841678212059a09bc063026d2ebe2b38baf0dd142a620e803f00e9429e02680808bcf18dc2f38660a14b0b242ff50a3829e401e180831a97ef1984161900706ba04540c943ad859e0eb25a5c2f5169517662ec8bf6a1430ed476fc2bd1dbd427e1c4838701a542765de8b1f02aa2fa284dc5ab0cfe15e2849c1430679001606d80048a8b187430a833a845715141158247043141ae6f5867c9e7f030428d4dbd8c4a41aa3fec3670ff926c64d88a1a99530a7c15082db0501329617d8e4498d7175415c860697332e645828f3f15ed1cfe652873f18d531c66de827898db32cc663828716f92dce048909296db07541ad4b6396c632a45b9828918e12d8e5b1828505162db25b1cb63050e31b2468c36b06ce234215cc2b9057a16aa84cc2b904f140e605d9038a12f072c0a44e7d808a39f284ac1cb021e051a831ca7d20c62a7a849c3c70069424617282a0a11f0b04140508d8b3a09b21e9c3d308b5422e19e818f067133467f78a7c99770b1c2f949b193ca0d944d84ca386ce0eaa580cb39197633445808ca29ec33d84582507786ce272a395cbe9163e331c64c872b1899403631d907f0c4125ee83b897a92c30d9c4b04d13a01a344a844c33d210f044c3105085817a02ec1cf495d924e09a44ae5083a0fa3402840c2ff060200d283fc30520fd350e02b8d42a0ff0c1c01a49bd891612ea4bdc9bd06e225ea782cf05063e0bfc01a507d9a06193466c507b86ce0dac4b2507999b6331c1d38c4c90230d944085045a08a20e283bc36b06ce25b283ac63520e141ce05f80cf03fd41c6183833892cf0bd41798966a0df129c2ff50338c4e2a6a49ac93d094a24d250ec4ab146a) (q (ReplayFast.packedGroup 6 0x34b2312c6290c4a2662696d18709e213cc7318d2d1f4636e48618a8a9b7336e43128c7e9b73100c24a84071cf20fd46dc850718fd36e66dc8a312032296a6dccdb90b0a3d6c5164fa3950a28ac7d18aa09a5b0fd420184951cf22a248318aa7145e29646688d2ca30f398c2798a7f218629f2731c4f10806125420384971e25050e0a18e6295db03ec576437783820dda873c1af21cd455e159915687f712041fd510381b6440a6cfc7791b3d39960708e649d1f11e47475035819a40d2002c1b900093d5623d8f54a0bb10ac82e422381fa088a8a2c475228945f619991868c0703f43015165838a459229ac65d0a69282e0b48a0aa203035c880514385ca0a6a88ac039222907fe0b681fe9bcf0aec6f350e582ae439286ec19b21b9441e222917c97ef03c436c439187222fda6f0c4811bc140d61c390349b2f00746cb50338c4a40ca82ec4891831347e07686d8842301641084d1d88fa118c291845520ba2bca19ac0310d6d0cc601886b706620cd41e84b2f850e441a594c263198d0dde15b8376964f07347524aeb858616945e948ed95d623b420c841508222ca2575caeb164e107c20d8b2e964f34742108b2695d72bac68f45c98b9233ba852c6150c3a2972813c6410c123c32735c4ab0bf2409c293424d839239aa10cc24d04313d06124824b0bd93b8631c8fcf06060e3c7ca4ccb84960cda5efd0a507752e06319864895db12347704aeb9e8234a2574ccb717020a1c6654ae795d22b9c2e28aea95d316dc2de8ae48d972ba457785b515d919d65ef8b1485ef31445f681591645088e2469142802b0814032828b0086020c36580150d1219d43368e9f05ee088a096c12d1b5946e62ee8372a23b18e419c911d067946de2a3854b050146d62d785a9058617c28d9c5bd0ad546c661b8bd902b22c228d7cc87068a323a8d6c265058b0b1412743a1839a0e828d5c1df1b6146a618c86190c91469e1c28e3ca34b465433151a386fe465480051a18bfe14941d7476b8b6617dc3b58666a33f11d425748b7808a0f7c45b8098a33b110c25c519b836207b28ccc1611d55439e0af90e6a32f45cc2a88d99003e04ca8cac3b7076a39a4330519381260a1c39f519187a2100a8c7c0ed014946362e88f2ca317120429083f7225613a28c4c6370cc535d66ba8662815f1c0433e83f7015e01d28c3c1d1058a0e624f4c36506e227a28c2c48708b5460e2168e749d2f040c74b4ec588fa3b125c3c0cf01762e1a89cc0b7018207f27f9c26920353ebe13a91391f5d3a6e74d8cbb06b1329617d8ca51fe53c160858f7898ff39845538a5b115e137c27784f3108a2a2c51881e11f6529761e88406863f3c1463f831e946b41ec4b94a1d943a28d452e51818b5e124c6f8517f99a22b4a588cb11198a107465f517d82ea1d6a08bc355022d45ee28981d50ead45e613a829e9f3f08c47cf51778ba21982661c5d5198545d611781889c7b0bec0c48e3d076945ce01880210265243e48b890f095223d276ec09109223b7284ecbe71776055458e503d8952296a57dc1cf20792bde84e8af7171a058c57d4af782ba055c57b51719b1213d47ecc63506753d06476841d16612f462a385410b3122f645e8fd8869f3d045e8431385ea087c1a782691e7a067c1894f0587ce0fac26d8f048a37075428d516184ea16ba638c1c318e2202c6d34ee1858e3b82405c10b0325202607291608ffb1ff4404836b06e2202a8b7c1a116cd180e15e860305dd2ea60738ba8a2db17a42f884930b5d45ae20683f492d700fc20e896aa2d310b41fa51678ae63b628b2c16f0291458e20b896aa2c30aac34b4e0f88ea103c707515f8e060fda8aec5410ac1421e07d8601091a421a2ecc3c50bb1456e0da8eea9c6703f47194d65892235928acc5a52221455e192823ea2ab1c0c870515386b60a028a8c65f0c2a16a2508c1b51421453e23c82b70d2d38ce15e8e32a29b037c8a5c16500e94236158908ca29310cc1fa5147804202028a2c40f1cf5450e30184c0a2833bcc140513f8856443a89ec42b07e9421e22184c09b1b038c7384d8783a2053a6acc0f91d39348e23983c108ad30362fb8d8c965704448434a1188ee35624f0c5f705a926e603480f501a526be0d982a90e3d25e62b9840a8d2b0f3434a4977821e05224b5c0e300ed090e6c3824292d303a415a8417000d15b62b8856c8bb3109c24b432b81a61764195848b0c0d23b64768b2b082e348a476c40f08262cd2472c2f9069108961128c0c91c325e44f08365135d237e4d68a1106ca277a468c8d112ee0dc44dc48d186d60d9c4b4481b92f20dac1b3896a9023204446988e106e223b2408c8d111be0d9447248098ffa204440d47fd8ffa20225e8cc4d160a05745e849b192f626c27a9cf53162d43de0e281489cdf118c737859d0e261c3422b4e6f88c643da5b5c0e3084212cc73680749693004c1fb47ff86be07341ac47fd8ffa1ffa4ebc0f1137925861ee8f068edf086c695475b81ee429a346c36b12c1062e4eb899906ca27f2082c1050d161a1c3468dff1d421b143648e6f03151d463a8875b0edd1dde13480910116023c046809516d62d2422981870eed32365dd8ba517622eb40748c8ca277140c7874ba385120a1c5d14e8b80723a2c88a47b58ef21ed2761c091011e3b0a7f8c21b05313a5674a85ac97bf) (ReplayFast.packedGroup 6 0x646a04ec98ba22fd413a861d0c2a3b241af8afb0cbd40de0f49036a137047c7ac50378a5640dc2fc506183ca0bf408d88f11f7609d4133904114913e2e17e8d0e9e5f07948254f2b8c8a28ba77ec3f50af13b3630c861d05fe45dc35a90ce9c8744ec78b4bfd8502444416086608e97151c84d46138a662b441a486130b661d2a5fccbcb070a3cb42d98efc9797300c4be4baf8c72469a595cbf90c851ec616082170f6239fa3afcec90ebe433a3e5c4531ba11f2600c863923291f1e6bd83ba8f63185c1e98f631d991eae2a385dd0b611e7e26f8d608a9f00642a7412982521e123ccc5dd21891e1600c90608edb07f45e5476795f616a23afc54d0a1d1d562ee8f1284d70d540ca420b80860a2410380971c8609aa011cb2b029100660118597003242ca036c2b5041501ae1df83de80d30efc5d740198f5601a400c806b05c21e643d584df09c2361c3af87550f0a3b9485a406980d61d9c5fe8f2b0f6100960ec852c803300643e3802300d61e6403480251b0e42dc32040258c463cbc012406989be1f1c011806d00d2163c132821b1f161e7a012c6290c4e431a00cc7c700461f2c00c806b00da01a4012911b04ca163c10d8721073a1f22012c5890ed90066036806900320094132858f04751f2e60187c78046163c2c487c70f9601b403491a304c9475e61a8c7d0a4631e28eac2fd02951cee2f6865e818f11d41fb40b98ed63ffa055c0ab00e901ae8ea873b0046031c05c806b00d213c40fe817e8edb1e9c3b651d582a242ca865d0cb17d1474e30f831aa347086c69c43578c420d5c8824feb86fe40448d147678c8218a43b349619b0e13cc7f58a910f2e361c27984f1115a24045178a5912c22a227f5c7971b0e13c46d68feb0c5240144c7897d130a235443b8961894a2582810c4910926197a7f5cfeb1b0d368684f91a49b0f04bc1908da11b5a38e46c39020a3a316a42d782c32209270e1608e62937f47444df84a91385474625284ab1391247e17c82f5123d37ae6f58e411ef9053e2da814f0bf1473e1c79176a39711943934b9f8542130a5adcb5b033e06745cf4b5b967a066c5ad4f85811a3e1280bd017128945f68be8b7b01d22dba8bec0db01ba33125b0c28516c1456e32f83a2a1770f1421480bf080541ae3108f6389220f4a6a3cd47101519ce29186729e47313c5bf819d184d3b5e0608779073d391e2398465095a391c04d4de1810a3782709c0670906384a75bcd070bee331a28ec6610a393ad623c85f70965394e07c83b105dd382631a87709bcf45842498bf49bb3437483591cc9b9709d414e4c2d8cfe373419c4c0d892642ea5d1c08f1ec51b260428c2c8ce711cc073915b1b950d4e1a98e528b3f105c791420b81ae001a0fbc5071461053e231859e82970dfc1ac414186660b1209dc6150b55048e23c8c0c822b2e8c59e4055838a053a002cbbb1b4e04540cc8c2300d60c346d6832106363be41808005198a386476b825116f632c464b8041033e082c0328055077a415a02ac103010a19bc33986b90d4a3adc0918cd902a207440a34005864208bc6d6831b060204540028cd903a2051c0a886190c3e0c845dd8da70332308c081830d00aa39fc5bd8cb10082067c06d82870295001618d8301064236b45dd8da7022a06646118103010a0c3415481b90f2e01545bd8041033e036c0028cb10cfe3b5464b80cd058601940a38d0302a2048c34f871f15f2120c67b8d5319dd045608a8dd9064104d63308e690cc50456190822f177604ec5f38da7022a331476b82511962325c0a081f7026a33620fbc1c707620aec6f3839905f618e419e414184ba427208acbbb16f6010409d8be71b4e0c341648115041a19fc76a86b5192e033466c83250282308c0cf81f7076a45f20fbc1011c121b220a0c1f7063504565bd8bbb0276369c1868cb11d6a067c6118141022a0c6a8bec1511c5e427275ac28701b62eec0208be70202025c34586a30246054484e8157225a112467f405580aa3ad4050413b97762f9c6258da7061a0c8418d861f0c3204ec5bd8dd980aa3ad411780a0827706c40a981010082068406c81231bb204ec351868b012e0a0c8e583a8827706cc08081231bb21a7c1d386a9198a04ec1288c969d6b03b46258bbb01d62c740af803b01de331406a8da7061a473c5f381991846040c0cd81af0246376435283a5074e1a0466c8eb522fa325a8e7c0ed18962eec0758b1d02be00ec0778cc501aa02ec05e81b1177604046d3830d1b5a0c6c0fb8c23033637641d283a7073233628e6c03b01be057c03951cb8202036c02081230d3e1a8c354868b012e0a1c658867f1cfe325c09d8cd8a393021c1528696a38f03f426046cb95ce1b2a8cacf0f070a46528e2cd13108628bc2718a88a38746442bc51c19c7e21f28dfc62b0b4546f606d8670a3770d8c6d2518783c236c27fec4ab1ff9455e2e88fd0a283073c0ca4ff181263fc2703cf771c0e21a24e3c68d138d442600d9108a18714fc2b0506381160a6280cc2c7073d337e0148132997b089c11880348dc7039416986e303e10ace66c8cbd0bee337a157c2b3055e321a7d1c205002a455a40bc84f102e07943ee487f8faa21fc0f4889891bf066c65148d191a2237a7adc3671c69398e30c861f2281361e0888d869b7304540cb4d2d89e20fd424b861d0b52))) (q (q (ReplayFast.packedGroup 6 0x2f473144e7825216048ba858916da17820b4c63702d104a62c08585025104b66018d36825318941bc81290c4a139c096910d025e3e9489c87508c4b184c273c1292006190a0b4ceb913d104a609484e70c4a0de4096c2fb0c76092c19c833d03a204b46b88c531c9a05a4132412d8c76092c17d8339025a0f3e0618ed6825b36b411482fb0c76092c19c833d03a2246c096893120ae3ae46a383cf1f8e40642bc462589ce184e17d863b04960ce419e81d11305139e09485890bc2139c6d183790c4a27c432044e78b1204a42f0864509ce0e744224129825243bc31b812905f6092c3094fa5825e314c114812d1a8224c2309c339072e28721c9c23500b60c82094c6370c261de417e8393205e04a46b885491b2a14e431049f193e234dc2708fa511f23d744e7502f8b12079c5b6c64509ce300c4014993926e415c190439387262db48c44785a10240ba265c61f099613243c249658c8a190c314900509ca200a309c6430c161834314862511aa264c4c7861312c941563128642907720ec540502fa16600bc3c241298252369a789c48b091a3c4a774c2351dd1400e31489949bb316dc56d45ef891a17ba0ebc39b03f6075a1eac3d51501335e1b4829a983b307466b8b1519ba310c5d988e189ee3762113c01f044e42aa40dc81b11c13fb63208eed8c4e3bb27b3ca790a0e2a0a1f4c3e907ca4202795c0bd03f13c5e03f812f09e206040be81c503f90e8617e8d711e2e0e846ca4f1785fa35c45e983589dfb033413d8efb86fa3d92776c62913212d365a6829a9d6f03b414e4e4387ce0bfc49b4e17846e43e26e1c0cd200536ce31389489b3b434c1e58d758bc6116a652c3950bb61af2619c3031b81300605e80d1097d2fe67768d9d097d2e2e1a7904517162ce46008f6718652f2e1c18145066d2d367e0829c94932c7c5de815f1899291605f80cf03f928ee272883c896b0e5c25a4a3986f63f5a51bca8107aa194a512c03304f1085e10b85ac943b260c19e49e99a8218824e3c1871a8912de08f88a6896b12d425b80d2938b0b048db49b387160e34069498385f60524084831a926f04c449b415997ce056458e498195161394422497f83aa034a4b7c10b032d258678784991e59210654384e5108124de0958034926318ec125891b025a329248dc307212523c61bd8fc29137042419e48959d6e33fa43fc153169920861b890549003178451747b1838e370c0fc478f9446141c51245e1873a079c60189828bbf177c2f080d28d1b1a344b7868d13d226ca346c9c706ca1a344c1478d9dfa0dca3c5cef304fd1e260f28f14869717441a591768baf175c863875683cf079c2c984a28ecf14546ba475f8ba245dc72486190c2a1d9c1ad44a3945e079c3d3858514510d2e3d8875e83cf128c866881f03ce1e2444a8b97125d079e3c484a3112a079c866881f05f2358426f8a2503c23eac29485031efa0d8c1a581871439079e25181e71b3e27023c4c1e712fa13f67878f3f0f91128e2518a4d09fa300c4bf44fd83ce128c3c487c88947079c2518379144e13f444d878b130224dc179830f11e22ee41b1837f138a385c0c38a368f171e3c3e444fd97f2079a251ca2703ce225425184fd105a24dc08f8b97062a260488d88f089fb190c30586230c521e2c3c689c12002140c5e58fed09f91e36721878c8f1724c484d8820894728bc51386430c12156410d818921f90de6097896083cf279c8178d6103ce29343c586431806189c4bf910d1489079e0f38a27112a1e2c1bc838f0c723cac2518a3d126e07948d0861105921dac10d88f11a562922251c7a7221a28a21bccbcb147a07946d28363179628842548fff1df614aa0f3c1e71b461e2a0f3d02f1ac2079c5268a3b105613941bc41e78f1628e481784a30c9647140f344a383f621fc2518c4c8f17279c8178d610f151e364008b4b12351e2e5178895145a1914321860b0c462704512891503ca36941b18a230ed63c5c28f85f88947226c3ea84e511310de63228a4c83cf0d0c322878d0f1620b451e81df1eda36cc6d281e7075e128c2fb81c10552418434d89370dde2e5c1bc502f93ce43ac87984df144a079481750f389e6137c44c887f205f14a481783aa949342b452450eb89be3caa863c1d520060e626aec0bd1ab93cce1708f32826b0ec409a500f8a9e16c2671d00f16f32de4232846316e92de6671846916f1403e5bd8cf708ce33927d4c38500f6427a520c663201e198251cca4114723ea432250c5a0fe0cf2478c8f1126d3a4e07a80809cbf186c30f91c291e3087c4784c7185d23a4a5d1c37f1cbe475417e91192016343c16e8c70803300645d14f8580323e126d0c0191b413fae00c8fea842300641084135803204d265ec0191979050e00c814295db00645764b2780322c9a85bc01923490b7e00c82de9dbb006476e4eb980323ae218fc019063d329600c8ca4998700646614e038032380a85ac01921d538ce00c8e3286570064195500d80324032749c0191d2522e600c88b8980b00646024d9f8032367a184c0190611427e00c909e9c03006470050b3803243ca734c0191cd12dce00c8b72a1030064840507f803241fa82bc01920ad3c2e00c8f0a9d0b00647424ea580323a92771c0191dc51bb600c86ec8a1b00642864ead80323ab2069c01901a500d600c80349a83) (ReplayFast.packedGroup 6 0x2ce663d8b08950b338c53749d38ef201ea414c59904aa274a271c4e30642136c271818906322a1458b91a90c3a158440083791052471476d4b1789ae0c823d8c7b10a6a079a542c4e30642136c2718a8523520de48e28319097218742b08189162d18b6671898889c7138c5fd83791fae2ce431684f5238a35f460c8237196e20041bc81c703f202dc114823517fe0f1464f4cb79672136c6d64b3989c62fec1bc8fd70c5a13d46be8c1905d608dc2c28607081232ec47681e69053181481c8c39077518b62c984e389c618b459c4825904a20a2271c129150a2e04517812909c52a161bc84f50c5b18fc1d2862d1509328622e8c2f9afa0eea5ffd0811eb520ce25284ab10652f7e8e984dc89c70e942718a84967308dc2cc406d966a2ce40ae8be3168601b45f64b3996fa33c40368d06966b32640ae8bd8966323b41fa857306e52c4e6c68e7101ae2dea416c5e110592c0e29a88ef0f1e2dfc63e828919692bf625e848d1c0603148074af59db216c254ec8ed10011abe5ef8a9d0d5e2cd45818b3115ea2c4c57e8b3901b60a9c6f04b35882e33c2357cccf166a2ffc6948c2f1a620a9c3578de098d7062418c8d71076a18740e38c390c0e31ac2e883a2993f33c47b78b1e98f7324c20b8c96982f45b42d54bdf8f1e341258ccb191aae45b42a68d6e963316ac2d680910a9d2c5e76d8800948736b45214b0d9c1a312a563cc6916ca0a246434a9d961a327c20b8ca090b733745f583251935215642a885a9487428c0be4a23817a03340fc4a1d8c760ce24e9c2fb0c760ce41c182fb0c7628724b4c57707a235bc8c8478f8f1e288c0fb8a3e91cb00ec01c8b3c90c73ae420488ec904b20944154849a35a0ed23a8c3bb0f620ed2271c62d09c51896768808102620c822e4cffb10c5167671b8db5014114d62e48b171a422c72271c3790a6a2a2427188428a93152458e84151631152620c8f6a8a6b14d41bc84f51092158c1bc854919e21d4458f8f2104c2096c1318b7d18f632646638241840a0054120454986f218941fa85730aee33e4683859d1966023c2a484cb0c420bf43c54751882e3b5a29ac37909ea3d0c29a87511e26203669a8cfe8ea30de42cc8c5d21da36fc3da82e90262390c04087508c5b18b426f8dab235219246b0861906f22a72316c80d0c5a19246b086330bd2341c43dca43145918b62c38f4d06f232a45638a2d148625f4518862d1381203640691a90c92358431985e904c2341c12a825f163e339c76b8c99198e25a48328cf0901b203443d880d0b0e17a456383791952161c47283b7076a35f4204858713a52b1e26b8da691cb161c7258e210812161c1bc864711ca071c1dd89d384be098c19084d9182e2f7c56348f99d6a2a1a472cd8522b63cac1dd487b86f2161c2c68625154a2a5c54788ff0b8a410477a826704d20d8c7b289d2901b23941bc84fd130618c46cf85870c4a1ed471e90b709960e1c6e6880d1f4a16d443d85ed203a35f41dd826304be3e2c5cc487b9fa232dc28188f910ce09a443d48f991f2273c25581e10a5523e61348bc111f13e965418bc1115520362c383790c4a23946cf880c9f1704c426c8319210218741eb45498c3a15242a58f5b926e0c6a472c37909fa18c46cf86250f6a42dc1b1899513a6239447f4e3d893e3b647e8482785f618ec71e838304962872412c8270fce416c412480d907a1fac7f9880c9e9b16340f3489590c62b4c0f088c88b3f31342bac843151207844564535876a0eec6638387071235f40fc8eb901e633fc44a8b1f0a6a17b468285630aea15cc23b8c990b3e33c27a1cd6115453c4e7898eb89ddb12945384ed7897233fa75cd1c71f220eea75ad04915492c5e7a6840f162d38860688e209c97075428d80d10745383620e8c449a6f3d0c6804a859a6e2a126c3c0fb097d215669c885490931b2c4244d378b2e2a7a542c9f7150a2a7c2798d8699cf339c76d8261221e2c7c2098cf0950b27dc5428a9f09be36ac8d48d610c92186454ec31b0c4a097c1dd83b5038e07e405e8bd31e0a3832542c9f7153a2a145154ca98c6a0bec0c48e3d0706095450e4a85950a2f7e2558bdf03b23e025e0c4ab1f55281e7fe8a4e92e7189c4fa48df9eb6237c71f4877940e028c654476b9dda190a2c1cc0312e641542c186430c464014801898510ee12a47ff81e51b4a17fc1b1876a8b07190c3228eed0b0634da5acc453178237445ac82b11c953a5e30c911113861982743c3ef0895212e42584a91061398e1f39080940f02f41738e63053521262f48d06902b0b8c2e14361a2a60d822e1c29b05420da42e147d98fb2212440a8a06868f035c1a34e6f86fe3ea2729c0e91d692cbe06b8b2e916b039c45a41ef81ce07ba70bc1cd04d5375e15d8e5293870d444e14d47a30216aa629c4731cdd048e1558122820b06e40824391819a0e421a3c045068d06360dd818c97530b248c94b6d82c63a5a4d7c0e5135d27c60da8ba8856b03846eb4007856a001a45ac4751d0d07be0da81ee911340448094309a0220c223ecc8890fb207a445a49e9894e34f21bcce1706f1260e36990070d6d18967c5862489cf185c72f41298252139c48dc22f21f11e763ff8fdc8c4b0b843cb81310c490a7e150829f05b20a02312c22f05360afc312475189723b6a312cd0f045e099479080810f3a)) (q (ReplayFast.packedGroup 6 0x144c16f80cf1b8e43ec2ea859d0c66411420486470fce15244b445d580621adc8e284f5069e25a441645c9846a04ec13080310d6e07ec2e4824f9732029c12745c9873600c435b854d03f60c5c31085130c4611642ce87fd208a316432987e08b3b191c1a744598736471427a834f0ffa075a177c0cd01760bba16fc19319050b7684a8dfd06b5093e3fe839b03f6065c2e48b3f0fa61f543ee882f1a79075e28990451a31043618c8321021a390c8ae410d86320c840868d7105fe24dc0cb81310c3a186430f813b049e474422c86d30a26075c16f82dd017a175431285ab0cfe099216ec0a7073609e42c984f50565093e18c8321021a35c417f813102760e6c30c82dd017a02ec05f8279028e1464053824f208a17243fe8b8519720a24640424f8262029c6b8827902760e6c0fd824f069e26e432482b383f620048e28b6320f2239c480902711d1093e6b882790262029c25c813b073607ec28c84df09ea13642c3824f0be210242ce89b90c820acc40d88d10d1a20443a887e10b7a2ba23a8cf7b1f02293a320c8f910b626522cecf3b0a6a1e3a16ec13b1ae20e6c16e83ff8ffa144c8228cdc85bb1894190813b03f61b4c26b834e82770b745d7813a86f32d3c69c8ae4858b217c423880f10ae20d45c787f282770de43da82c5045208d45ff83ff0c320c6c31182c5045e04ec11a823709c6165c2ce859507ca086c12f8c2f19422fe43a8864110761e145a7883e8f0b338c3f743ff89c60b743da82c5027642dc1c483870b12097c61785150cbe16542f6413b8f6a0b7409d8ee9174636dc3c289930c32343c18c8e3900660ffa4c9c54d1b42132e2f184590b510ffe32c86b50996427a09dc3ff05ba0b141178229174638e432c86b50275132e22c85b087ff0b747f582c5045e138c2cb89930f6a42dc1c482290d6a08d411b821b17fe132c2a6862107fe14543aa8a3d952234e454c499385ba1ed485b8389058a08bc1148feb0d6a08d42718bff09960f942a68621062e0ffc26e84df0a2a1d547f649838d96342216ec37905b926061708589112b335c132484b84f2305a413c1bf184d1d466718a5885bb0b746d38dad0ea10b76271859505b91fd6289884a8f63098422542dd8f620b741bd898085bb04ac3d88827058a08d41178229014e225430a898313020e0c1c086b509b6305c8b6851309c6165c1628237045e086c12f8ca1077630e43fa82dc9303260416249838f6204ac26b82c5045e2254311861509c6165c413822913020e0435a8c1722da1904289862d0d9634ca44ac895058926064c08255066d26060b3825f0765225618b88950706413244aca3d02ce0cea2d8c54d0b611f8e28987e28fcb16d46ec47518fca1d4242ac261069d212e3168d048fc723e468247b18fca1ed41628317045208bc27184cb0256264c3f185970c7a1d44310854d0f61210648c87ed9192225478a8a728fcb097c16243a39ece2a6a16ed0450e6a2152162c3190c3206243da82c509c601f416e83a3185e3682316ccd1154d0e8e16e81891ae21d4216ec263058b138c2ca84e30632062417f82dd04ca162416283b485bb35c418c82ff05ba0b8413c82c909c618642cb81890f6a163c30e832117120e8c0ec8b9d076204d43f1824f182e1f943f6840b084e10b431687f5208a172442086cb153e215c5688860908321044c085ff1e92212a3facce30fde1b2c53788f514d22b4453847ef89ca293a316d0cb1fda18b23f6c4e3063218642cb83a303b235c40c487b5026a0b743f1861f0c3a0b8417f8279182e1f94180899307d20f5c818844a8fcb138c0c485970592137c7f68aa30bf62a9c66885bd0a522b223f1c58909c517263f187e50fde1fb441087f487470c8409883a287ff187430c85e30cbe12442d843a385d20c6430e86190c3e06243da84e321020fa41d18da107fe40841eb43a3863206243da84e306420fa416e82e10b12260c6b882ff06020edc1d18af5076e3884725836317120b2426b8b8708ba0d3c8228a9d16022a14551912f0b912c066d7898095eb09e458c4a9d9fda2a8c2ff912f1e7645fc668903c947b0ce412883b293a7136429a482b88c6287a1d1c1891ae20e8a40eca4d144212a451e47b18f623bcc7788efb10151ec617e8fc71dfa202a357c82b103a12a441144e386f2138c31282e901e60eea271c379074a138c3d885f517f60bac7eb8d8f18d6071c6be8c190a2a02dc076822f046a08a417684cb17fe164c2c282550ba23b64018854d09ea47140a481930d5e2bdc18b84db0c420f5c476863d15d61e3c1918b0087270e4c04883c717fd20a67e2837b1b120cda3d8c7b11052136c19049698a2620bc8228d309053138c3d8896917a20e4c1bc822f046e08a441487b517fe132c1e389d31b4e0c6c30c91d093a7136c3d849698f621354324861909b60c6a419c549193d20be419884f094e20ba3d8c4e30f6225a40c4915d1002166458b84b9166125a63d88379046e08d411488290b321ed45ff803113a62f7c18b84b912d22a724e9c37909e91ec63d8832109ae46a2431c3f515e91ec6271858d0b0e0de411782350452095412f8c7b13a6029c6a083bb076a260c5ff854d0f6219246b08a231afa35ac2f8840910c61e3c3f3806d16411ec6323919d1afa188420482fd0f611f9e3f3881d1fb61f5263dc3791951) (ReplayFast.packedGroup 6 0x4ec09482fb06021adc0fd878104d2137c16e8807101e34ec40c42dd85ba0d3a134c4cf13da09a48258a08899f133c3f38806899f077c52c904b0ccd10063c4807b825200ac17f86190f2e147403d8321043628f203dc5d51b3900ae18d81191a1e04a409d812b026236fc03d86390e961d0488e834b0056023c05b80c108b21d142cb825b03ce4424200407b863604c40958d0f0fda358431884cf0c4201ec2a747ed8636343c3c4c13b025204643d885af0faa1e221f4c3e903cd1f9e69d880e8fbf1e2440c47d5849e22b40ef8f148fa72d6c60547898fe620d43ef878910a10fa61f48f0d1ef614cc57246259432283c3128a128f1735346e686608b8706ac0ef85c28ccf276c88f89a68b5f1f4c475436586ca3b2c2d783aa8bab0f9c1d0451d84f21ad406680d10bca14721b2c5d506c9147628e86668f03231c4f188610f1628622eac1df0ba90d961d5811b11c60d9446e47458ea61d143bd878123561efa3e9c88f13da09a478a47b191d6238c3f9886b2356242a3c5d1ab157d1dae2d585ad0a9a116a0e6c195039a073c33145d5901e0d9440345af8baa1fca14dc29b0b5e16ac0108d748d5f20bc35741298252160409490ed0ed51e1604085348efb00f48b1476d822a2e823b2c6570a1e16a23a8c639223a3664844427d8a262e2a094c27d05f604a43a8821b0c8a1d943b6477381820f3c44881490a891db641d85590a6228ec5414765a1de09f239dc5150e751d460c4827c8e9718e41ca824906711d1e8198642825318ec12581290a8e43bc84447438c4e2a323a0c6390a9e188484482471a811ce62de8ae28e6f162472f464789e204bc09d807f1e2e02ec52146419a2619121b9c6370bba19041b9434b8ba20d2c32f4641a2621d2a0efc1e903be22ea31ecfc70c7a202a134c81904d2223a31ec0cd04f61ffa312ca1720b623aa2eac1df10d5172685288628b870794428451980a202021f5c3eb1cc50dc628c837106d626d228cc96306ce25c21f4c3e9139511661e88d6f2075100657e853487ff03447d343e993da262447a8f5d14dd0eb67848f1115c90e8611b915c873702f405f85f08693165440a418b831628d41b8907b136d0ace05f80cf0ed904361598da302190ace086891b05650c660c381a6853744cc14d42f98aba34e453642df9a6a2072159c13b0736043409790f90636186413e877113623f2c6dc862d0a2630a45e18b85033e22b213ec13b0b0509a60f081df1411075e30d88911a81043608685950566098413482b3046a08bc114810d027609f418d812b03ae1de449b8d4107ca0b7c06680bb019e0e8425f854f0f62188420085970c79075e09581fb0736075c49b83e512de1adc289834f0ffa41146858c2918b22c945f887e101be00fc6d48c2a84fb0bf418b81d707d22f7a134c26909ae0c6a134c2b3045e04ec17e810d06021adc18b84ef03f6137c224827d173209a216ece051f050ace0868b1706420acc2cb813b03f635c41cd84470a260b7462b896515110b764b289b0856704ec0fd8d7107361f4c1ff41d78736075a13ec6451361093e12788a284d319141d6410d8276043405b8779079e18940ebcef9018a03040fd851903ae19d479d87650eea1dcc3be41d78e6e1d0c3a3873910421d02086c10d1a1e08bc30c875108b20bfc3cb813b03f624dc0eb87b50c9212e42ea41d78c82043609d810d0b0607ec0eb826905fa35c46d38d950742046416e8183017a189419a8593069e1f7c4288f7f103109a60eb813b021a07ec1cd86470b2609a4190831b046a0bc41808349014e1adc8e285c884d3075c323859302760e6c086858303f604ac09882b31c6202846e380bd028e09f41a787fd0fe61f7c40788511032217c13481e518790ace09581d70c8e164c086813b03f60acc3ad82f92072051c1a742b3825604ec0eb86470b2604340fd82b305f21adc42a42b38276075c3238593021a0e6c18c85c30c3e18643da862501ea1e2c15942f98b06203c40382f90691170e095811902760e6c2c181fb06320bc42c983490b860d3c0c28c5713b62ac450491ab11750d262c187fd0fe6203c1a4885e8c8f075c19ac59309e9093e4e58a5f235627b20ebc10d0276075c17e8da7074204ac06682de83af1e141308785045208d45ff810d049e08dc09d839b03f60cd41a787fd0c8e161c0eb8824849f1e14114823517fe00c409d81fb0faa135c12747d5866a2ffa3c2c13b073604342c181fb06420c6430f86190f162c5c3da87850fa6189407a87d50c9216623eacf210276161c8e28b6320f223aa3e9c6d3069d1ed630e8e430ac11e16324864683af12e4417851303ad191e3fe8583075b1fcc3ef886110a220640f283ac8b8720444bd87ec83af411468a410d821a075c22cc22f0b0a20520ebc10d1a1e0bf4117875102760e6c18081fb0c8e1adc2898459069e161c3fe90450b86075c25c825918aa216c40247518c4a3c84346c0f50541191e086864189ae1e5a2e4c31b0c32187c6d38b990c4a097412980bd20f2432c8828c6d11a515266cb86b6821b043413085490b26043411a822917fe15346a085c905fa18842c2863c8b9315242c9810d045208d45ff8031027607ec35b84588b3b2c345824549821a08a411a8bff0a9a00c46a082370276172417e8da70c42152431280bb05bd152601886b703f6))))) (q (q (q (ReplayFast.packedGroup 6 0x3ffc47f42699ffe15642988a96835305f47728c0311a905f60028321012a084c49c800502fa44641648ad9129905f600288cb000a248c4a480051a7205f44a68fff15b216cc142866106c60b741a6417d8c2a25344368fff1fe611b42d990bd12950256322821306f20c8416d809505fa3b943ac87c8812b137c0028959119a255c49d88710c4e14c404a817d1e5a16cc78181e71e1217e403f83d909363a1c2b4417d8c4e001443884df035224947f5900b0c3207cc6c882691c3a01fc405817c8353247c7848d6907b2131426e89530232061c0d442db842619141908005058a3cb42d982db09ca0bfc265883121721fa2265cfff0a390bfe3fd8fff0fed0b6e2d78ee50f4e2432162c4cb05fe190a109c64506420de417582130b2a44640f384e1058a22e43ac874f0f221dd45a387b8858b0b14322837906420bac2ca81e709c244644b38aca858b19141bc83210b2a001416d85550589084e10986448997139426542fd9dca0bf22d7c645000a40522a5c59900fe152a2aac5951ef6079a190c7470b120c84322454b85c222521d6c5590a62294a0a0c4df0281084e2ca8d1282834244702914305d63cc47c683ad04ca2f742c28213028205f22a4c5312365147642e90b90fe1134e1ce8950899f3b943d388fa8997200c7e6883c88b3085474b42198a960862200c54d09950fae0738a1087d30f0462943d795822b5c7ff8a66879f06b428a43cba0a6190a1e4c275226a007401083c90c3a3eb462443c9a2c2379c22d43ad9e623e346be80ed1e150e8613a8bf50ffe177c60b439385563dca1bcc581069d0dce06e8e4686cb3c0c60a85b321790d3e322858f0c86189c1a4ca8309c228a2190c39d06410cee4e4893d11be2282190cddd15150c7e0e2833684330c1410c43198632099218ed0711cae0cda18cc3b302da0cda180c5131a0a33c467f8b1f082e1e3a17fc6270c52269217ecc0311b10b764a1818710d90b6e49d84e112590b1649984e112ad0a7e51f84a714c909a64a284e1125d08a60f981f50451094e13a8d46849f0aa41d386e280ab060402a817c846f081400a86e8845f11342d98c20845344dc0a241df891a122c33241698a8e1e320a2c5e50bc6034a086c6370bba1d54330810d179104ee7798bfc82630e1c2f3412b84ce11341e54129817a0b6c1608b4c821b12448dc402b9202025452c40058056001417e810d0c76092c7ea8dad0212368c845410d805600143bc82fd021a04a4098812b02d2134c44641299b4e00160158587005604ec0ef8005021a0bec31d824b1faa28740a283cf073e24c406882c70e6d00160ef90ef03be191c0978229100204a409d802b0bae2a8c25c8d350009077e01581df0c2604320efc02b03be0bec125911d025636b20efc02b0276175c09d8129046e077c4fd87970232343c17f822f02520a7c04985c3115908de094802b027617742c28aa306e608bc81f858904ce471413442358c6e151c3aa906b237108a62c0802a83bf2a8c1b289fa83af02dc040414f954612e44068a2e805700ac6d38d71045208d417e8d0f0c7a053c17e8779025635042a786211fbe18c4086414f825200ac17e8d0f0276369c08c8da303f61f7c0a7802b1ae20bf46878da7027604a411b81191b461f7c0fd84d71dc2152442a41899a722a420a7c5130c5a16bc0ef8c4e80f718ac546402b805604340c4863500f60bec095812f211609540a7418982520624015810d22ea01ec76f8119027604bc0a78237058a18b428981fb0b5e077c4568b5f1082240404a8dbd0ca641dc4f64189825200ac086917505f601ec0978131025604ec3b9854f031218d43118edf023218b428981fb10821f7c2d781df16be240432988ad06ce02544e5407b805601ea0c4d0890c42091c0eb414f80560624086407b9b5a0432015c02b025e36b403d813b0f2e00ac09490cd13f6093c323825307d2053a129c237063d06ae25584a7113d01ee01586470f2e0c6c766802b219a01ec2cc414f94d227744608ac31572244404a831880f70e8489b83eb063900ae015814f05f601ec0d5858d0b26165c6b08e3d0ea2467412d89d303cd06ae094802b029e45d4127807b1dbe046409d863905f630b40fd812b026244741238459126e350478c83c907ae150c16281ab060205042ca84f5238a0b741a788eb04a6095c5b143018c720cec72b866285bb077c0f384f5238a316c6308c5f16ba22b4233840f1eda298a0d5c2c50c4a077c4568901035602545388a6b13963fcc537424f8f9e1d4c3bd875d0f261ddc3df414f80f604ec0158131029e16342c985971ac218c471e919d03ce13641808784829f04c43698119027607ec094832115220d241178d0f05fe21dc4218aa3049e27ec0ef82dd075a0de426f855520962b240a78acc869304644fd87b10faa0b12190c13b025204643a282370f6a210c68789fb0faa1ec203dc02b00f616342c985971ac238f40f384b90642098418bc4d50a6901ee3cb813b03f604a44fd890118ba0b1445681df14b202541908fcb16a900ae03d8d6109ae00aa180c0bb017e1d9a015c13b00f635840fd802b05fe0bec30c858d0b2e079c2c9919d1c7a36e418086b70f2e147419082351f9609845cc882f0a6a0e4c1f685b10b6617e40fd88170fa61f7203dc02b05f6187403d8119062e100414d82670692) (q (ReplayFast.packedGroup 6 0x47345de83ad182232bc099805304f905ae74181f901da331c8818b7c814b092c64c863b05ba23c42b183a50646336c66583191376362417090990d9e30942638cb280f7144c2f4887b0f1e3422003c29f04e60e0c31a82dd0aba001c03d85e11a2101ee14f863504e60e0c2c380070ad20cf418382f10aba065428983a500f60ba41d88263063e04646fa8133006e02941889016814b08d45908c4f1e463cec0b5407b84e60a7c003838306c601ec74c83ba80f7157431a85870ad20cf46d5819509be0b741d28265043608ec87a86ad18fe008418f8c39080e076429a807b0f1e40a417c4007870636ac28983810b26161c05282e11a2235f47c886ed1d32135420485f122fa14d43c78c9b164233cc0038d08814b166c2ae83831b5618d40ca851307020b742c98587074a1ad42e48339068a0ba41d882630ab212e405285350f1e326c5908cb516fe31f479182ad01ae329a1a2c59b0aba18d40ca85130b26161c1d28265113a3a6460b861d2162422c505801d044a02046fc888701aa475c7c78c3f0e7e219a19cc63505ba164c11d801d182e1874845429f84b230bc14f431f8a262e648228b21189e309c6a58bbe853f164c139832d0aba3a0412d825504b218d42c38a5d053e0b7419c83830702034c06a851b0be20d8c6d583a508ba16ac63f83a31f0e23e214fc38307020a7c7c486ed1a210a7e2cd83830702034c06a851b0b26161c6d5863505ba15741d286b5068a0eec1b184df03b23e4482283a30f1e23e429a85b11f0e136414f909c84e709cc131825b063e0eca139c5450bae15745dc85930b0e0e9433f825504b209cc1d985e91afa09347c8918f081245f42d5878f0a6a0f641eb83d48b571cd41a245458bae09641d98d7d08ba09ce2c982490b0e09641d98d7d0be23e4412681d904aa15745dc867f1b56137c1d2859b0b5618742a291711d3a059c06a8273068a411480b878f11f2047c7c088a6868b332465a8c3f18f909ce5d98bad17220d14646421984e608622f3c4ef1b55179637682a08bc3288c74182810a51170e2e183b68473186c11c8d408bbf45cc78f45299d6e2d3203dc3d500f614a4562407b80f6194a2ebc31f076d175603d8a368ba716f456f43d587aa405c82288c3023e230c4ef8ac51576461c42c43898c760e222e1ce83076916c62948f810f1d045659e811505162eaa18fc31f09a516be435811f0fe515e60c38e348ad3008c6cc81488abb0c0c1bd88bc85f3194c17c45598a2612e484b84d902922e64357904518ce30c45e68d4b166d155631685548a970e0c5dc80cf019a085e2f8821708b600cc2a6884a89cb13942a5862d0a3a0d8c2aacaa71b7a194a2a5c9610a2a3c3a28ec51d0769139631d85850a8e008c66583850b12139228ec3b71afa31c2272c5130c5a12e416f91c509ea34c2269d0752049133e1d18ff911f1132e31a861b0c3e4222251c3ed09b90eb6183810907590a76376829c89370c0c5f942ff8c720bfa16fc2df159e3bb452643db9296087c47e43d79e221574784894b043e244a1d6c24b1fa90e3e02c823a87133f54084908a869b448c0354339a11e0afc19c4319849618ec1d98ccb20e243da121c24305a50bfe1c78f3885fb023c83142dd805e0c14123908a85b70b8c6e542c59c9e445214dcdcb04be45e2134c4310af108d611a8827179d08d60db81bb17d508861c48387213e0cac30a85d2842701fc4c041a980b22f1c099417d821a086c390410d86f2043452880b986f20254086817d13e60e7454088a9152607946d28639075e0d8c32187430eae02e4547417d86f20f2c086c10d073a296c3d383790c7e19145298a4f09c2162425141418c721774125858902d104b631c91ce821b0014086812d02820e3c18183790c7e2cac1ee84a302fa06a41ad81831f262cac1ec8f590232190c32287a70c16137c1098d4509ba352453c41a9825a05040be8ee5021a0f243d3910d11f5050608684d3073a0d0c77287211eb22cac11083db03520f2445787af154229fc08e8b58821b050408683790c7e2cac1ee84a30c861e9c3058213046a09a44e3858914f109a62c488aa846b16244e842138b122a520a0c141025a09a404a839d13f90506086894b0c86182c491894305ba3512086c14102fa084c5958f5907b2046411a87a70c8a137c26e861b021a0a6c4558a7904ce2f9211acf5902322cac1ec86450f4e137c26e861f046a27420a0c17d025a09a40a042858a8e4032134c39d16563d641ec81190c86191426f84dd0c3e2a2c81988af23763f4a109c17d0352043426741a99dca0e74481417d89a62cac1bc863f07ba128c32185891b65050604a839d0c8625cc08689fc825b04b46018984825b300c1bc8b2b07ba17843d3858913210256190817d02620de404a8585025a050412583851e5a25845e583190b660b2417485fb0f8a034a0bec379012a0c8409681410c8a05f41bc911b1e5a16cc31c8feb12c23c3c1c283d70c4e06a416485fb151d06a62d98319076608f4124867f1e8207d42b58edd21fd05f617585951172079c27087c082830de404a83ca825b0de404a883b0c8902561908095025a092c1c28f0f12c235fc19b412d812a19142c4812c812b18fc1908645012a05041bc911b0a960b1204ac321042602540be81a904d223cc10f83ac84d33cb42d98269043e) (ReplayFast.packedGroup 6 0x28b42de8ae311de36ec16b8a290aa6079c5188d2b0436306c7c3897d06c6126a122c55303ce0b5c51482ad145e164c69c821b043e23bc6e982451a550ab62a982ac85b3001449742d78b0e28bc2c082ad83ce0e7451841d78036075a14fc2751d6509f6472807484e7019c044847b0d2d095e58d8b2109ee2bfa11dc20d000a08ea124c5810bd1091613a82d905c2305c30e879c846b11a46ad8e0e8447036c8e4421788e6118c57941d1881e467a0e6c42720c9070635486ff09022d2406441ab838e07247be416ba0e60e6c63285f0829f1f5c41c41139b0626f2053c0bd1d7501a62048407017e451a01ecaf7038a052400e80310226128a01bc641006d008e1538022806f00dc2c2858709ea47140a7403780d2079c01e8007006e18e4122807b1c7a0164026805b04ca14d41118c04806f01a400380371ac2091201bc4f502d609841318f21000e07ec01e80a7072e132c2c9863905fe073411284d5054200da053c639063a3df201bcf21097245f40f382ff0c720c8c26983951cfe029c04080d3006e40740d58c97198a2dec3688cb0814f39fc0fd80bf1b061cec7e8859b0b66070405387d907ba22044508ae310c907060fd8e7f046a029a0b5c4f51c7a164c0b581e680d301a40e091c50fe907060348daa80f745cc099907f113501a627a858700d213d431a803d000e01ec505804d22e6431203dcf2100f606a61318261054101ee27a863505ba132c2c984f503f63c8431a84d5097201ec1818fdf21160cf46cc8d89044a0d7c2d381a916f206ac44941a983f6312c0d487e0835706ac5bc88a08353144c2678d0080f713d431a851303f63c840e0833721620cf41b190851cfe36e40408225004207441cf884b22da033c03d845d035107461b1851301a20b1c22d876b00f606a663f81a90baa0f5c30883db11160f7433c8a070675070625c84d50a2607ec79084f51b1208940e080cd019e07442f8821700f631fc84181ab114211745bc41c189a60524842881280d3001c01e84f5099609242c9863503f6070426c917304e601a465e86ad113501a628982650972095c29a878f00d23cec6ab80cf182109ce31a82dd0b260e3c13282ef09a630448608e4c8383001c01e84f509960704124d0a508123f7c06880cf073e134a0e0c00709ea164c0e0403d807a0954086403d800e00f42c98244848f127c76c865e848b471427a81fb0b3d00f61258599007a09140f38d611c7a096c0b54245800e095412c825b0972092c0fd824522e6101c7f38535103e12e429a851300f61e3c1e48b21189e33a46808cf31e7633244b7806101be00fc03b84750666309c33d8cdd010a26ba122c1fb0382101c1988b9904ad07060fd84b90a26095c0e0878f16422efc121c15f189d070628981fb1ec21bc40e09017208a1f5c25b41c19a6e2c8201ec24b04b6166401e81e71ac238f40b5c4b9062d029e6208c3518762d541528ca6807b029c12585990c6a187c52e84c904aa096412d8249048e001c01e82790485029e0b5824b0b323f7c12a825904b6091c00381fb04e6130c2a89197038200845cc80a7048909ce003824b0b323f7c31a830314ba095412c825b0a9a00f60fd84b90a26095c13985350f1e2c846648c7d189e3cec680806101c200f403b87e11b120ccc71190290c9e309c88b8cdd010a453a139c25703f60c0c7f38b991b120ccc1ad42578a2612e4357824da08a34020e0c3031b12183a0cbc48d0be105ae124824704f2092c2cc863504aa096412d8007049a07040fd84b90c6a144c03d8243032e102c204840720ca0f4419880cf22e62c442ce832d02d60e9c60e424d800e092412382790496095412d85c90485091625c86af0fd633145d48b7a848712e4289824322e63b7c7f38b028487144c0fd84b9048614d43c78b21177e313c680815f0d5d090e0fd83d9212e3c040cb8225046a3d8444b8c4e846b1f6478487da83830c1c6cd41a99296405c39a4007800e163c0038379000e16340b4c4f5238a162c0a74023802a3dc2003c7c9000e16240114069993631f46848cf300d233a2011c0070046165c03e809505d6095c12e8829021a090c2728168812b363c1dd40238f92001c2c48235000e09144148023012a165c17083630352070204ac2eb066e304408488290b2e090c09980590129008e1708597074a09341b1838307620704011816a849b0bac2cb851d0486097c04a424584b208d2121c54b02d108d60038597076a0d8c3a38554838304342aa416b832a0c7a0b4c5e90a2618b44c140078f92001a052cc930902326a011cd970291001e00391c509ea0e9419180231e422df4052838107060dec74c8c4d01b205a42b1863b04960b7464c816b05060b8466382a7048505ae1d2832304f232cc1228e270dc2440c59441699d322fec2cc40a5a38a13d47908b7d014a16642fa82eb198e0ecc06d8d6302d2018c5f44023800e471427a8b1f00c2008c2cc85f505d6331c070816907062fec27a91c51afa07e420480fb060105a666383a50646336c1d982a9144635f412682d70812341436e86e519e207043738eeb09020ddc67c8eef1a0e32cc2d285f280470c8c31d824b11e20b740528381070605ac65986b5138a0a04170802302d21cac2b98aed060105ae0528383049632644788b1f074a0c8c3668e271bda1b8433d816b189a))) (q (q (ReplayFast.packedGroup 6 0x3c464b8e5312f23272006c0f1192e326c23b80fd01aa020c0068bd900c606fc38f8711095a1194196400d81e2325c64d847701fa035405f80bd016e003461b80f31ab22c24645803900ee387c34284690e0e324472982d38bb2327203ecb09007203c464b847701fa4362006c08301e2325c64d847701fa02f4169870b13e20184000800d161203d4645807d192a11941b9845705060a2c143859b18d22f4c643407d80c22c2403e83f485a703f40788c9701aa02fc33d8711095a11a42328c91192a1bac1fa8c9908522c2401c914a81fb03c464b80bf081a03f464c841b082a32447058c9281fb03f4206916701fa02fc64e82d30dd63242169c319193603c464b847901aa107458480f501d603cc6458b65186e17dc23482d30a46417a18cc0f1192e11e407e840d01aa02fc05d8f5f07ea324464a8403083a0224231803100422c2472880f501d63c9c61b8c8b16ca2f6416982ab00c606c443940fd881a03c464b80d51672324c07a80eb01e6019c23a840f19162d9461b8c9101060c6434480fd193a0aac72a8347835e06c41a2cc131e522f6207ec0f51916019c0788c9708ea03cc61b80eb16ca020c18c8687135e323c07e8a47193503f607a8c8b01d62d9402880f1192e03cc61b83190d0e38a41a286910e0e11d406a8523036a12c42fa80fc868b03c464b80bf08ca32541a0c3c7181a11841f68c870b36157c7158c68863301441698465192a0f1c1a0831885a73ddc1308c6881fb03c464b847500ce03f41698c9486830fb434e855f18d10b4e0758b65010603cc61b80f519160984634828b05a61a1c238831989b22e9a169c3c701aa1c7c1528c0d190d03f60758b65010603cc61b80f5191603c464b847500ce035405f80bd08ca0f0c1308c6900863ddc145868716a21c2c4d782a508ae323c643859b0bda270c266856c81e303c407b8b6516120c6475f82d3193a03dc07e8b09063a3264300919c866f08ec6434331881a459a18ec41f083232442ec8c9281fb03ec61b80fd036a06bc0d88c9b066e304a07ec6810d8a19f4344867b1d420c6407b8b0901f630dc0788b6501fa322c06a80bd063a2e9c0d0869d08e207ac5978c6905060e9c6438ed5041a323c1a18e1b0d76304a18ec67d0d120b4c64e80f7161203c45b2803901f630dc07e8c8b01aa02ec18e833f012e3a7c597828306610cfe0ce880b18250cc66348aeb190d0c7664a9129192610b464a9129192632541698c9d01ee2c240788b650bb218042b98c9107363cdc2a981e6863303dc58480fb186e02ec18e42d381ee2c240788b65007203ec61b80d506320cfc64d82d3180e0cc403a833d82a246c40af8e5b174d0cc61698c9309060cfc64d80fd19160aac07b8b0900c203c45b2808301f630dc06a867b06621c7c0d78c1285a70b4c64c833f19360c6464880fd19160aac07b8b0900c203c45b2803901f630dc215833d07ea325423f8467117e304c1988ebe867f0b4c64c831901fa322c15580f7161201840788b650072020c07d8c3701aa02ec24281b50022388c221833b180e37cc19ec0f701f602fc05d81511bbe46c219dcb09186e0ce6880831d82a246c40af831c85a70c6464880fd19160aac07b8b0900c203c45b28039010603ec61b80d5083e453433d82d3193612140da871e85a7035407e80f701e22d9407d8c37063232445848039083e453416986810d8a19f43448e2302ca018464580bf017a0cc4609819d035e0d1c597809703d6004464a8c8705060e9c2418f631daa323c6498351079a10b458543318cf603f464582ab01ee2c2403080f116ca020c07d8c3701aa0cc438f81b1066f436c5ec433386aa321a198c48308fe324c196cd5319290b4e34186e50cfa1a247118c8b05562c240308c690d3a3a7c1458ba7033a0b4c60981db021600447ba848519350c662118c93090603f464582ab01ee2c2403080f116ca00e404180fb186e035405d83190022388c6f991cd063f05448d8831d98222e9a18cc0fb186e02ec0da833f19350c1e61b8b092362057c6fd8ba6860338b410d911e85ff0d8c33186610a0616cc29583a70bf90be6716821b07523ef473942bf857e329422c89611e1e2ff43c5834103a608341dc86ed212109268ae824885df20cc12242e98b2a091216cc3c108ce3b148278098822b04543b642d7803e442a043c0871d790ae61318b230ace096458442778b8e115a115c22b0b16163c2c0911b0b1a12e416b422b8b1e16342c5858109fa0ae4182822b204609dc16c819705af144c16b42d98a26308428b82d7869e0b6215cc58b0b02150416b884b07020ae41da418d820613dc0c642d98c5a0b7c68042d786f63f141da8f9304b20cda156cd3f0c85094e2a0825322b9091616c82d7145209143d38a2e848b09142c68a26848b0b5c514855303ce28c4814824513820ab417782e914590bbe1b38cac85d3154c0f38a31073a164c51742ad85ae154c0f38a312052279c15682d70aa6079c51890291452164c51685bd1a72087c4778f97177109161228a2b05d23f2447742e9848a0ba44f38a2b17720d8c16b8a290aa6079c51885c520521942174c24514560b5c514855303ce28c42e2902905d23e6c4be42e985ae154c0f38a31186628a2122c2d70aa6079c5189029048a0ab63218a2e848b164c2a981e7146209144f382d71452) (ReplayFast.packedGroup 6 0x3c464b852308ee000c07e80d5017601f464380430506399c127867b0d021a1464786c50e0e0d4c0f8873318260b34364407d80c206d423b91c91c46399a021c00116ca03ac584806101de322c6c18c9b00ee30dc0da80f1192e148c23b80030c3a186430f80d5017a085413c835706a2304c6478085074e378a000cd83193601dc61b80f1192e148c23b80fd01aa020c04d84ad0e261c4438b86890d8a01f40f780990002010c01c89f118d22c2412e8c8b0596027203ec07d174e01dc61b80bb067d026e0788c9708d2026c648407d81e2325c6c18c9b00ee30dc291847701fa035402081a100fa324404d90510131026e0788c97017e119408840779b06326c00180bf017602f437680f916ca322c04d8ba701ea1ae40838283050e01dc6438c130376085413c819f02063842083c0f50d1602ec05e80bf0dda2d940798b0901e2325c08391cb04ed04466f88c9481eb026c5d380bb017a02fc3768b6501e62c2400180fd1c4644040aa816317b203d464c409b9b06326c7828c130376000c04d820f017602f405f86ed16ca020c0798b09007203e464580f1192e360c64d847701fa4454589867d05520aac1528689191e327464389c306a209e42d282832396325204dc0bb017a02fc3768b65010603cc584803901f2322c0788c971b06326c23b80fd01aa31a488a8b13051619f415582a50d12327464391cb01360c7c64a40f58222459203ec46920a239f203bc0030c3a186430f80bd05060a1c1ab8c868007360c001400f887a0912006cc37067a2c22001c0f1192e02fc64d80030a3e32640068c930862459c20484e71ae5003605d80bd017e03c464b8c9b0a4630dc3768b6501e62c2401c80f9191603f40068c95001e12a407a8c9d05563d2c64b84691922322c141828b050e31a4643805d0475003e0068c95017602f405f80f1192e148c61b86ed16ca020c0798b0900c203e4645847701fa003c141828b050e31a46438aeb17a632742cd82ab0bee048c583850b0b9a1c62007c0bb017a02fc0788c970a4630dc3768b6501e62c2407e82c50e4d00360788c970a4630dc07c8c8b017602f405f86ed16ca03cc584847701fa0f0c00691cb22aa1a2a006c0f1192e119407e80bd05060a2c1438c69190e2f4c2cd845706321c3a001cc9b001a324c0018b65001e30dc079807700fa325203bc0f3161200e403b80f1192e11dc07e8e1f01eb03e464580f31612020c03380f1192e11dc07e80d5017e02ec234831f1922321c1e382a508c2166c07a86d71c2a39747118e551e3644040dd8bd902a225dc60940f5850e0a94033826d1c56080c63490b50632088c0dd81bf1826043c5ec400f80ee020c03380f1192e11dc07e80d5017e06d400789f10d2e395438882351c2a12b4584846508d203d464a8c91191601442208340801f01dc0788c9708ee03f414a8b0901ea322c15482a5191e321c00787150e261c0c34482d321c23252169c0f1192e035405e85a5063e3ddc634820d17a64564141835505a6027218fc469181a0f1c648400f81fa03c464b80d5095a12cc23285f5001e325214ac0f1192e11dc07e80d5017e08d438a84ad08ca11a413bc32d192908d603881d901fa02ec19c407780ce03c464b847701fa035464e8077191603e461b8235192a0f0c23284ad0ce61c54389831f0e1a09da11acc9d00ee322c07a8b0901f230dc03380fd01e2325c05d8295046a1ccc38a83399c460ce211ac0f1192e11dc07e80d5017e170411a832d9be2324218fc0fd0e060fea14acc37010603c464b80fd017627c433d833a80ef020c03380f1192e11dc07e80d5055617dc72983eb0e2a1c4461b8e230e3e1b2407981bf18262c245ec9101001305446c44003801a324c64d8003192a03ac58480f1192e326c07e80770012324203bc477007e419a004cc95078603b461b81b501de322c03380f1192e11dc07e80d50012321c8af91c88013015c64a80eb01e2325c0048077052a08ee2af823a80ef2c243be8c6880130f0c0788c9708ee03f47a2400381da30dc0da80ef1916019c0788c9708ee03f406a80030cf61a1471186ff0e0e472403b8e53190e0ef46068c9c800703b461b81b501de322c03380f1192e11dc07e80d5000612cc72985f5193a003c64382a5239200243818076801f303433585711e3100260768c3701de322c0758b0900ce03f406a80bf001e00241df8e55229a324470a8c9900ae10f41a0407781fa03c464b847707ed000e0768c3701d62c2403380f1192e11dc07e80d50e2a1c44381800301de322c0758b0901e2325c05f82a905560a946478c9d190e16942308033077a3c648ac87290cb2158c74d400d993601dc00643199c46445203bc07706590b4e0ce8c1280ef03c464b847701fa02ec03b87150e26388c386868905a6322c07780f901ea2d9461b8b0908ca373c18f910085a703f40788c9705520a946478c8705a62d9418c8c91222a42ec584431988aa13dc70b8c1285a703f407580ed161230dc73291cd02a246c43928ba680ef03f40788c9701aa12b4232846316ca32440778c8b05560b4a006c0f1192e326c07e800d16ca03ac07780ed1612322c18c8e5300ee327464a85d9042e324218ccb0900c230dc0788c9708ee03f406a87110007000c364815123623624609400380c21c543888e2313e2000c03a407781fa)) (q (ReplayFast.packedGroup 6 0xc8368c8a841f01ac5d38c13033e2c2406b8003192212745b68c971932083624384431831082e0358ba70202068402080030e361aac6ea812483e3121c0008443097507be03591cd174d06760358ba70336040c0018eab0339068e0008e03090e01ac5d386b90d76068c6458e85057646ba0d1c1af0002380c0d18c9d000603940ba81ed191e0b040f78c9903e2324c1e6842b1b163a8c2a3850483e306bc0428067090620220f7c4870a42145464d41a380060af41638c8b02ea323a0c7c06b174e063c58480df16da067628b8c90831f076403584df02f62f645d38103000635546488eab0d3e1aa438d417f8d2a324a0bac0e51d19059e08085110191058e000808f1d5a326c0358ba700062bb42468c37164e03940da8c13033613dc0f686c121b905860358ba7000600048b7824f16ca0a0c77b415780d62e9c00181d30392073c5ec8c371826066c8cd4155a15239b410b412388620fd201fc03f229904462208244820f32741558c8a81fb17d4302860119163274155886880f32c24001807881eb126406940f1884e3242077c175214d03ae20a824481370f0c13983f908ae0a8c2e0859b193a291c889406b8232000c0358c9709ae326407580f117b203d407e8b090136208c0bf889903b213a438e86db0d521a046f791010345026e0778c9301360f140358c9709ae3264075851f0b7e326a04dc0fd161201ac64b84d7193203ac0778c931922027400190a90d0a1c1c10b809a81fb01ac64b84d7193203ac0778c9301e22f6407a80631af630dc073852503621e1c0838c9101fa0f344158c94820f01ac64b84d7193203ac0778c9301e22f6407a8d7b186e14943c381b101ce018c1e280fd84c6125c6458c9d1ca611e4155867681e3135c64c806b192e03c407ac41b09b63242078c4d7193201ac64b80eb01de324c6c08c9b0a3e0fd464a8c9b14663e4c87440ef89ae32640358c97082a0914075c4d701d632442068c9900d6325c00180ef192610d458490a90d021b6c04e84e881df03ac648840d09ae32640358c9700060fbc8a2844b0e0a1b6c27485250a3e30dc64d817303923a62075c40d09ae32640358c9700020f9422084271612324c0758bd716c903ae00191010d021b6c00484e9192a147c2878c9a81834514022846906990276292851f186e364c64d409b87ea325203ed0a908c60f047a3867c80d7000426d8c9100d639d403e9107180e091203ecc93193201ee208824480d7136c648806b192a0f040018001081a2f5c5b2804508ce0f7c37986fd0dfe1a148808b09085e4384649406b8002121c25d806b08863262035c001090e12ec25f84db1aa60fc45b28c93081a324400184470c022c2464e9101090619ec37f8f24809f44ac2754009883244a48804003800630dc0048b09009e00245848003186e00040a881f9038a2f640aa84d7174d00260048c97000630dc0a8800100d601de22281f9066a43ea035c009192e111c64c8009192e000c61b815100021d6c0408ba7003a055c87b8bd8808719a404040098012010c7028b088087000c61b8151000207e40048003186e05440e381c517b207ec0aa83b518ee2e9a007cb39001d00260048c9102a200045998003186e2c24021804f99322cd40b18167174d010e0048c911612000c61b8151000213645d3815517b207140fc400996ca03740a8800108d20024206840f083a324c58482610102098c634802119160a2c7bb84970d1e327437282ab13c100265b28469008a013c03580430012024464a83c107bd00261648b0900c211a406e8083000630dc0a8800912d619f43428e230d121c1c39384af050617d47418dd7035a323c8a785fa8087013c5848b650dfa010a035c04f1612322c5b2831908d21a2c38787150e4e3ddc7478283050e31a464e8c87041a2bac161827b192a166c691404f96ca01dc010804f00d631a2038d16517b101ae234804500e2098c6458f770d161a4437b87071d1e327424b806b192501de5b2815100020204038c449086a32646558c92801311e423b8c9d1cd2326a001c1510002000c584800917b2056c0a98c99174e013401c400d88d222da004c1511b12000c5848151000200245d381611932003400e803988920202006c449174e0004609819b1da23c846348b6504c6322c5b3818f191d0026084815100062c2402680050265000e0ec815100e2057c0b291b1174e3264084800d1936000c00486b7029236241c480cf1826333420584091922325421584f71a3a325a004c07103b2059464c800d1936057c5d391b10212037c0a88c930012304c26c8c91180e00fc1df8005026645cc0298b65033a0b6445b8469192a461464b400980e2076400491b0800701c40ec81651932003464d815f174e46c406f81510c3e186430e800316ca00e403d832f06060c1417d8c8f09b2324403e809b1926029403b409b821205246c480c11826067416c8c95079a102c1fa821104d231a48ac820b190d01f626c8c9100e21034603841d192e45cc73c407b80e207640af8ba704de46c203bc07709b2324203bc3bf1d160fda021c6852229000e03881d902be2e9c8d881510da6014c08482fb0265000605b80bb0006186403b8c3700022d940758b09008605440af8307174e0bec029807a808700045b280eb161201840778c8b1b06326c03b8c37036a) (ReplayFast.packedGroup 6 0x3ab464e80b3161200ec0aa8421229a2dac648867b0bee015c7148c8b01423b9c70c8283190e31a4103908c8167020c5b280431932325c29280e7193600e464a806b174e026c0598c93016a324423180c7018102d622080b48183118c85040b58086326c64b809b048902ce000808b1d5a32740ea8039192a125406080d31d4a0a8c15d8c871916394c2fb871907d21bd464885cb078a10a4712409b9932103420d8415192201c667e8c928087326c01c8c95011201ac5d380030086324c033847b00e2026c0598c9701062ce42078b65068e3244790826304c205c46458c6917b2040405a8c8f178a32741558026816b00e464a808902c212ac05a40c1807200045e281d51d4a2da205ac731135e1b72059cc9b00e2029600089bc8137326c0388244810701ac5d381a1001901e6363846307c2154c0f3851280e310f42218c91081a00e464a804319260f0c23d8003192e039c2318449161242a414b867b0d0a388c2b186ff0e161c1c22b81d10bea16d42898c9d0cae12641e7809a80870764218849f0b0e12542018021000201ac02184f51b0214540518179039e2d9411280ca808712542158235098100e60218b65007230dc0358ba7034202cc0064043807230dc0358ba7000600040598c9701ce01c406784911936010c0da852303da066c0518c13003a064a038c00121ad010e0608c910086000c3618e2321522c240389149192501c60608c910d861c0c8a24039808608340218c970072048c6494039800603046488039161242a471180e300c201e45b28043000201c45ec916502de02d40e2814d003a304c0428083037606e464d8c8f09223b741ca8ea6810711d404880010d2e0a8c0698493193a021c1558c871dce322a038c475008601c400180c1192200e458490a90cf61aa471180e300c200040648c9b15f63b7460982a3010a06dc34b407180d62e9c07f810100e100e603c8b65008600040258177007101e6000806b008603045d380791826067c006820f00ef05dc03b40798106010c0358ba7000602d45ec81011aca326c0df80791c020a8c06e80a50ce2035c06d817f9612059e1318c8a81bb44f40214079808602d45ec8d65193606fc0358ba70202018c04180c1192201240018001192e03740b384771926123c1fa8f85081a10cc1518dc900f1059e20784750223032435987091cf50306021806b174e000c0278b650446324c0598c97001a03740d0819f186e304c1008b09167209f433d80b517b2070406040b5821e4592059c1f10085013e02b81108087010c5b2804f00960442027c1671936010c5b28c99089a2c2405980b501c2325c64591691c32324c20c800317ee0434648804f21c5059e24890d500862d94088c0010145031e37b8715116902d658480e30165010e0218c37018e326c05a8afb182502d60218c37018e326c0358ba70342003464c818f03a602d4351819c816b1b0c0d14043889a010c05a80c19aca326a021cd531932324c0218c910a2e325c20a81108087324c64c817f00862f640358ba703b2000c20881430182059c0888c9b1e4a1a4c24186011939010e00081c502da010a0bfc40d088e04420b3c7050db614ac2744143a1ca35e48714111992632640358ba70006325c6b18bd91aca326c28f8475037e07040b3871d073a13b2063c44d016a01ac5d38c99000603640da81a10a4200340f685170d86324438190e302fd02d658480d70167326464a806b174e2c2401d80030166325c210851f00ea1a0436d84e8816701ac5d38b090076000c00084870976103403a867b0dfe10e40008c991922438c8c18c92813344a403a40938846324a039c00f081a31a41458c8b001a004e30284b8801f003421c8244801b024c645807316120034009805d00d62e9c0078103182604045ec80030abe02643978283050e0cda04ccb0900ba023464b840d167210841e28c99080e362470e84cd0285024e12f801280e70984009c01318d201ac5d3800f0206304c046810117b2003464b80dd0082000c00082631666322c0b8816d05163a7c64c8c370d1e1494138916f0dca02cc0da8c8f05aa326c75680988027004c58480031bed004e1088b0900d62e9c007810117b2040c60981cb0026325c06e80410126000c0008ac71d0a01cc33d867d0dfe1a247638c95042a123c0638c92801f325c0358ba70082000c0078c99016a08ec0888b090d424402088cc97001a003c64c80b5022208ee20a916b192502d664b80dd00d62e9c0208003192a119405a40998bee3272007cc9701ba01ac5d3804100060264584800f192a3544763400f81320034111800e8133003464b80dd00d62e9c000843f04022ccc61b817117b2032c64984750476325404c804110fd02660488c9701ba148c64d849115f6304c04c8105894a091204cc06300d62e9c02080030002026445f8105054625fc647423b81ba010423280990d1637fc38d40cb801a080461b8001166605c45ec81b1192e01ac5d380031ebe326c1118523192a1194065400d992e01ac5d380410006324424e8e7d16121a2c351800d0836326411d8124801b325c648800300d600345d3423b80d62e9c08081030689003673e868b0d4603747558013001908d624f849522f61452111c42507e9085e1e284f5099a34b43104215881a00048b58b390c0a449a108cb0918d2)))) (q (q (ReplayFast.packedGroup 6 0x347c648400b801e020c5b280cb007e003c0418b650016325c29180e70072325423e81b5011201ac5d380030782118c0aa8b091e42010420d840f1932324c0b8826317b2322c031839322ce3272020c04901ce010201fc00b001e325c29180e70072325423e806b174e103401f8c9100920f042318041895a1c5437b83de807f003c041804f16c9003e00581b5007232540358ba70006003c6488049008600fc020840d088a10ac5848c9301be01d47118272808301ac5d3800f192201240058039192a000c0208c130206066c27b80730249010681c800f192200e464a806b174e000c0008193003a03fc0518040807f010c01c8c95001e3244005847d036a02240358ba70002326401f8b09010e304c046808b00c2072c12284111926122405380d2811700e464a8089001e3244005847d036a010c01f8b090782000c206842f2316324a043c103033613dc8cc807395e24372021c0ad00d62e9c0078c91009200e464a800300862f640398b09010e022c6498c070131022e1518001091239e4204802d1706323c2b982b71939021e0358ba7001e32440248039192a002c23e8003081a01d433d86810dfe1b6c73d8c930856326429084e880e7010c5ec816700020aa415282ab191e321c64e808f064d010e0588039192a003c64883c100d62e9c024800b036a022400181010e3639dc0218b0904162d940438c8b004e01ca043c04b04ba31a41038ee7190d01ce0058039192a000415482a50556323c6438c9d02c6123429084c1088a3262021cd770d0207ba013c6050c02041a007c04317b2009c007840d0002082c5b28d43097212ec171848d020d009e005804317b201ac5d381010072325423e81b50112000c338802701be05fa038c08d00020a8c069848d193a0adc1588333191d010e0078043161201c460981cb011a037c0358ba70076103401c8c95001611f40da8089000600046f982a301a6123464e84b9055618146454071961201ac5d38039192a23840054043808600e464a800b08fa01ac5d38d5502e232642908071031a304a038c08d0126002c6aa8171193214840218039192a11f40da808900060004033826104c631a464580e502c2379464782ab064e3272007cbf716ca003c021c06b174e06845fb8b64801700e464a8c9b001611ec2398c93192e010c86f8c908087326c0218039192a002c23d8c9308e6325c23f8c9d066232640358ba700e22c2401d914d0cfa1b1c33d8e2900020f041ef846708a2113c5b290e70116304c0e780191c66321c6458e2b1f8231a2038c039192a002c23d8c9308e6325c23f8c9d085e459a030c06b174e076401c8c9500062f640bd81011e4201060608b648017010c64d800b0082026c64b4041808232740218c9900160c7458480b5081a021c64781b31936076401c8c95011201ac0008061192235540bd81d319fa00646498c87055e019c34d86e504c2098c6348a4b191501860208c9d00863264005840d0822459c649400b808232740438c8f0366010c64c8c9b00723254044806b174e00040058b090076037c8a680610cfa1a0415482af0d121b14645801900e2055c0e78b650a4a304c1498c9703362db46a18c908017021c64780b5001601cc15481668017010c64d8039192a018c005806717b2324c04b8c970166324423180c6812f019c649806b21be10bc78f8e7880e7326c0208c9d0932021c64781b300723254044806b174e000472a869b0e3e1a2437286bf00e22d94045804b00e6066c0508c130506073c06982bd1d52322a039c1b300723254044871f0d7e000c0ba816680e306cc0358ba700060684041847102ea07ac1418c8b074a180a020c087191e06cc0218c99193600e464a808900d62e9c00185b3056e025c64880dd16ca010406c81a1010601c403090df1926019c1e18e1315f20ae435f817519150186030812280e3025c64880431932326c206807316121064038407381ba2d94041806b174e068406c80971922021c64782b70366326c01c8c950112437c64980671caa1a24130807308e1048e6e4914c81bb025c065c04f192102ce2148cfc812f021c64782b70366010c64c8039192a02240358ba7000600fc58480b30016030404b40c7807232541e0806b174e012400183df0df21a94092819b1f26304a060c467027102ce01c8c950112010c64c8087191e06cc15b806b174e02cc20d8c9701822d9406c8467224a3952060c40d13ae326a059c039192a02240218c99010e323c0d982b7007e2c2405980b581ca059a059c039192a02240d982b7007e2c241e0806b174e012434b86f707be119c04bce0516c900fe030841f01be372401f40878086326464d81d9007232540358ba700020754059848b1d4a321c04b8c9100920f0405a8b090302018420f80df007e19f471186c707be119c5b2808b1d5a327404381af0362304c5ec8199021e26cc0c240b5993602cc2458001088e12ea04bcc9b0166025c584843b03aa00042458ea5190e00e4130826318d2322c05a8c9d0c020b1c32e85ef1d22357a05ac0e50072325400080a90bea12f204bc0b30086326404b84190125025e06f806b174e00ec64d81d5000202cc2458ea5190e010c64c914d0cfa1a245fb8b650342025c5978ac704be322a059c0431932326c01c8c9500d62e9c0018001192e020c2928b650116) (q (ReplayFast.packedGroup 6 0x419478f405f8b26001402f8d6112a201ac03b85bd0c92188c041406b80d6017e2c9805f010e192430b8d6100f2165c12240798a2623e4206807909721f8c03e841f08362cda03ecd2508422cb202fc59300be021c2c68a8e80bf021c02f8dab00fa164c0458f6911b5022e03b85310aa60f64045821b0ab5022e1708d110b2e2e046d58d27109203cc36c82a0810f35846d5807d1332163403b807d00be36ac4c78f8706c62ee47b488d4810743c4328407984c601e203ec05f16a501e63e384dc80ef2e0403b8dab00be2d4c4c84077970200144a4405f80ee192430c81190636185c5c08d61074a252426e88ab1506294c1d183d90242047c2c98a970952017c29540778b26165c12286490232188c30b8b811ac2137425c83d920ca16344198263076a0d8c03b8f871e122a4a03bcaa5150e168c53d405f9e0e11bc0ee805e80eb12a47fc407384c614d2038c00500e21384122810d043601cc156894b169e251a038c00500e22512039c2ad0c8615fc6d94071855a086c086406b800a2532033ce3f139d018e0d58e2e80c338d40cd8e3e809f0014025c597006d01261b58fe107560b4402040478b160922021c6150ec901061798f9d1e6a306c1948485036a2d0201fcf0d07ba14bc1b2403b843e0b3c14783150342046a015cedd2371009e01588ac803313bc0138ab1003200ec0f088b2807713bc2ca8027157e137c558904b14bd00e63b7830e804f00e427780050032009c4a7403989de13c42ba4027915a047c6d881a5172e27540c18fcf132d006673084ef09e2210a00bcff1034d00462a18560801b286c56981e51191002e1198252801342bc591400385ca0e144b08f0f0c7232948c683b903920afc14e400180160024078806b174e000c0008b0900723254004800b0076103403e842d192d002e1228011192e00240068c9100022c240058c37083e417464c4011807232540068c91078201ac5d38001161200ec00180e3083a42a40aa84631e9e19ec33e85530e1601e40f3845503ee326a007c41d048900360068c97001200045849065048a15dc2b784211932161c10b400d88460022000c009001a10a40058c3700020144040816d17b201ac5d38101007232540078c9708e6022400185d904c2098c64e8c6919160aac07485f70ce202a40df81bd190e326c64784951e1500360048435192200e464a800f192e003464c841b08c6002404e8a1e801b003c004800b186e01ac5d3843302ee3944790801d16ca00340cf8f791825003e0058c37000201dc0048423001210bc244800b186e003c5ec81c502da377a007cc9919220024217800b186e0984634800f16ca012c744400f80d62e9c0808063007232541e08049001630dc0448011002e19b437286ab001d004601c8c950782119c0358ba7009200641f18101001630dc001821d024e1a7c00886a6803301ac5d3800b186e1bec37980118dca1aa4007d0e5193603f43494009801e324c0058c37007232540358ba70006002464b8d6316122ce401d80e3013100260058c37001e071401c8c9519260f0c0358ba7000600046b181f9161205bc01d8c99001210645b290e1015e2fdc38286c719221b6c85084eb1f8202e2007c011001e2f6401c8c95192600fc87080270d561c347aa8019193613dc609800b186e070c0df840d00d62e9c0808039192a11ec04480030326065400e8e511932050c20a8c91192e098c5fb8071191646f45b24019992600e464a83c308f62f64007803f07fa009c355870d08ae14dc2cd86b10dde158c0058c37000207240208019190e010c0238c8f009e304c0c99141003a00c4184404f874a16cc36a862f0ad5011e24c865d197501066498039192a0f0c23d8bd9001e00fc1fe80270d561c3422b85371eaa1ac4377801100d62e9c0808067011232745b485c70aca17141308c69008e19b4104804109f2304a021c00b186e072400081fc8083019c01c8c95011201ac5d381010786011c3368203001630dc0e4847b0e1a115c2cd80010082323c0de81fd074a0dd41a1819480830d548474027807232546498bd9001e0f0c23d801100d62e9c08080670112000c09e813f019237bc89081ad0646326c6098c8f04c231a4023802708ae1c3c337820704d6321a013c001011a3ab401c859b004d00fe0358ba7020200e464a83c308f6000c00087010e0a1c346bb8457027e03246f791210b360c8c64d8c13191e0234756802796d2045c5a283550cb604ea008cbd9192600e464a806b174e000c584803b0022009c870401180d62e9c584803b001e2f640808039192a324c1e1847b00ce002c61b80890006103459c84191932421c64e80a5193606fc0648e770d561acc101870d0e12115c1fe859b16d2171c33880e101ae322c5b282932011003e0358ba717b2040401c8c95192611ec0058c370006003c64b80111922119c5b28e05180e04446b38c9a804f1c143848d770d0a02ac09e401197b2003c64b8c93000200fc5b28041161210ec4de8c9b037e004406d816680230104584843b00d62e9c0808039192a11ec03380890006000409e86711bfe098c0138c8b097a00442468c9c808300e464a80030082002464c404181ae01ac5d381010072325423d80890006000421b84b9137a326c0df80270ce100fe0078bf7192d003e01c8c95001630dc232846316ca) (ReplayFast.packedGroup 6 0x794033805d1f5e36941b1836f06da0d6c1ac818304ce03f43de8abd0b6e16840d280ab0c1214ec29e8121023a0b4428480ca81fb0c0c1ad8f931fb10176485855300b9019e0f28a7f00ce242c483863507560d8c7e18f39121208f4315854880cf079453f830300ce03f41d5836306b60d647c98267208e3f6455e40fd83ca2ad41d5836318663f0c55940f7800e001449489450092255431a83031b4a0d8c078cf9506b5013e53f8007000a013c4a28f991251013e00380f12086013c7cc87390afa2aa2078ca051f322ac2033c1e51ada126a02ec58d120d013e2c68a00800f03d402e859301e2179c122800700be137c2ae858d106e03dc033874d009d019e002811f1782019a07bc7bb009d001e07880050ec6001a07ac0e314f903c60718a7d00ba00144a1898b114a2e5c41b40e981ee123477f40e7935a16f44d540e181c217142da8ae081cb2b543f28ad681c3174c56e40b5800a001a051c36705f101fe3268ae280f302d44a2403d9eae00f2036c2e3065500ae30a86190055010e00c900a80572fcc32c8bf480330dfc07281f51f6e002400c86190296364481a8193005e2ee413d401986fe40448008661072201e2004c0090b0e002401581f501c60064421402b8eaa04c40154019801218dc2ee866106fe3b0c09a8755026214345c9850303b2038c0028019128a24fc868894c803327545a588ac8013002431c838514810026071804300fe03c40028843003e1664206801901ca192c05481d91d5e002403680a315ee046407091c110e9028e2f1826104c603cc7c48e6f076900260218eaf01c601fc07880051086007c2cc8019001201b65ee8e0515ed00260218eaf00fe038c07880051086007c2cc8a99003203940368009081610d4216842719c62bdc49f90c9139501b6071825504b20da47c480a31201002675780e31086103400c806d0012098c04ac0f3012903961bf8fb70b8503864a7811f1b622e5c4b6407f8c62165c12380f103ce06ac02f85930086467474c83168087433407880e70b2a038c0fa81f3008616cc0a287d10f263ffc3e1404381e2039c07a80e30b2a2a64021821b0311010e796807f01c605441d282130086245c4878b1d1a0631e42ff85c10569010e8c78f2d03e6010c0728ed301d20992021c37f20223fac07080430cc903d62ca81f503e630046c3848b1c0612348a840e783ea16642e882ed01ce077c60c40f181c6162c115858d0b1e2a64078822909720b7c8698c211a060da420580010ace33ba078c58d01c6163c0b440e98cfe028e39f80a316c22dba073cb57231a0dfc769822081c70de407140e58cc2199460780438802010a071c04902fa0f2a070c0e11f6e402a070cc712231037e2f58888808301040718a8c8083010406f80491531037e0208e09008200142a987a50095010607089f500822a6c541817d1532294c06f8a970952433481b883c81bf22ac5418041153605f454c80e113ea164406f40c99f3a3cd4242836b05e60ea41d58c1b065203940da80c8808303844fa899106d600144a483a90756039402040e38b1a0372070c0dd01c2163454640e1800a2524070904311f5038606e85931a222a5c0ec8a8301ba017c26f904b14a5037606e8a9881bf079453c824514a612941ee8fb30a5611ac1a48503152a455c54c40dd8092300c4c8401187ce004206dc6010226197a06cc0cd01a20e1c2ed8c0e80e308e41168218809319141908071028205f432183790e8500f601e8048808300f402040d7807a3f8a069c03d0d31032e01e8de8819300f45a040c7807a04da061c03d161d03064df89ce81732e640bc8842816b407c49a40b392022a8c0598a910b1e0b3c122906f14b102ce5518901007622b2058c771025e3212057c507131902b653f86311ac2137c53d80a91cd629d2055cab1122a2812054c0a906f202a40be8a76815329fc53e85971e9902962c6804e81471cfc5d4828918dd028617a8fb9013b12a48ae83d90e4608bc2fc409b9ef6091204cca151bb6322204bc9e9048902261f98244807b00f404c86430c4e1e8c0448141012e00f204cc03d18061da204bc39d0f65022e129821b061e0bc47d74089807a01c4322403d8e9200f43bf8b710f35021629a8244807b1e6c3d6800500ba1e5439e87610112021427f850318121ecc787803d0e910176279805e807b2e5c3b4401f82a2164c2ca84f50b0a16540a8801f007a162c7eb837d17f628e417581f91afa3a64076808b1a4e425c424814700ba04cc57b408b8b2a164c2ef840508b620cc671808a807b3f5c1be8c3917f5007e0a885930b2a47140a88099012e165404c81510b26007c00384f503ae292200fc01f0b260264115859502a2001c0eb803c8133054400f82eb07760ed404a80fb1726371200fc1510b26007c5fd80990b2a162c01ec15109ea00f204cc5850b16025c7eb82eb05ae21248478087071d025e003801b19bd007e5fd82610b2a0544790909101e6020400f827f166635ec2c9858b012e2004175810d0132026c46788f5122216bc1ee8bb481371cfc08a811f12b90266462886b18c621f204bc59503ae001a033c0671289023e04780910186031474a4093914627b40f28a628117289c0be8a20810f0b942948f3081073c84346808080fb330466a83a7188d01e60e480f480ef02f472c406b880e))) (q (q (ReplayFast.packedGroup 6 0x1c609c80e4801704b4005858b0115002e2c5830d0016039409b830300e2370406e408b800a04f4045811b01ca03fc08e830d026e0c0c03880dd2036099c7dd810c826f044409e808b026e039206cccd301b23352095cb150256003c06980cf19a6333466a412b98862c5433a815f1bf62eca075cbe719fe05740ad8b1d1af6312a070c3d7018323440708d0d1a2e03ac68d4079818238fc03c409d813a086c236812b051905862a080cb2056094a092c03f028a3b2c07e412182420dac0924087810e253209dc03f016702cc09e406f836a01ba09cc111026f051401f902d0285041e0838cf68263114c072412d800a04f2094c94d002e04da089cbe702a6312a083cd0109ee308a080d06907fe130207dc14b022103ce00280f3009e155a079c137208604e2074c40f0489036e250824481b3104c12240d3882e0912055c4190489029e25582448147111c07440938a7e18ec06940878e720372039d10d01b901b60518100803f164c2c585850b2a091406e80e3003e0d8c0398086809f0f74122401f80da007c3af85930b16013c00280e501c62d3c09e80e3043e03f2039c06d0086007a036c59500da013c2c58593012616cc0038ff700e5024e35e8f2d06c609142c5858501ba038c043cf0907ba021a039c0e501c61f2c049406d809e18e4096834a809f01cc0558ca5014e013c8bb81d516ae360c03640ab80e63b2400f40a78c7200ac00f407380e6186431c8631003e0024072835904ce161406e859505c641642d9860702261992039c58b00e6007c2c982e30012039407186610b6642b2039c58b0b26038c0538b4f0436161406e8ca51e120f6403986010c0a036c33082fd096901ce2c280730b2a091c04240738b26029c2c28073086a091a039ce050b16038c5a7821b05d2161406e80730532181c13385b320b1029e2c980e48127001409c8107167604da00fc5930126007c07285d10696185486785a9014e02ac01991850a1e116c3038e49019e3b02055c2790d6a370c72440a785da036451291848127007c072800305c62e4c2ca9039014e0e640898e48803f001409e82e9012602ac2c580e30b0a007c06e40ab9f9202aa049c2e90b0a162c07180dd01263dec08340938b0a037407180930006001409e8301007d024e7bd813a803f3dec09c400986c6000c049800901ca162c0438fbf01c6086c01c8ece8013024c76480f31d620e34181835f030600246e582e7198616b4226800702c213fa004c09301e63814181835f071a0024405801e81e73b24001906905b603b67e083c88157162c071409384ea03941b180030b2a09142c580e30a663c34043c093075604c200fcf9301710026171858b0006071c004801f01c635740fe839f01da03cc5c980e5169e086c14c8b9f04c9007e0e380030f0635740fe8a4501da02ac6e5821b01ca162c5a780e28013071c00180fb03f9000e00380091472000c5dc858506c6037408891bf027d00267c6859505ca007c68881f50b0a03740b38bef183204a4043822702da002413a8e2082db0d8c0038595048a162c071828106fe04fc8df8f7b022d059e00f8d1103e607d42c580e317360b942d98cc3215a039200fc59509c6007c0b3416982c2039409a80070522144c2298cfa81c7038c54840b381c602ca05cc0e30171059e07188428127038c049402781c6009a006c0e30019058e07182de82c3038c316415781c61b2a0aac0e315cd052e0718fee828f038c3d4414581c62a8a0a1c0e3132d050607189d4827f038c544413d81c6253a09dc0e3131104e607188f4826f038c49f413581c62962098c0e313d904be0718a70824f038c435412581c624aa091c0e3124d04860718920823f038c48c411d81c6286a08dc0e315dd045e0718a72822b038c4f2411181c62a9a086c0e315a5041e07189ca8207038c4af410181c621f207fc0e3119103f6071890081ef038c43a40f581c622b2078c187000d03960718a9e81c3038407240d386061882065c6211bce0f4c8b040ad9c8a0a12055c1c71dc61792054c2ff05f1006600c8f3280e33ac418180711c75019e2c3840680bb23b42258244807f00fc4fc859300b900fe4f5806713e602a412283dd1e2200fc4fb40a98b2e0172033c58d00bb27ec02e817d13e501761bc89fa809f174432f404984ea0d643ce83ff058e1daa01cc3dd05d1005e2538244800f03d42c9801714ea00e40038abf06f205f455b400793b2001c50188b103ca328c0564039800e27bc00b8a75114a079401c8a7f015212ac02e8a7d0f3e14b201cc1e51946273200bc03900ce005c557800713fe00144a2803d015900e6027801700ce001c4f78da506d602b200bc067009e01240038005123a25d44cd89a103ca00e44cf8f991b4a0ebc46b83630592005c133901b1339005e1ac835d05e2060c00b830e8073001448e800712ea26840f28da51f320d8c46b8bf3075e0bc4164803880cf001c024858314f9017625584e10a59013e0248879009e300c459404f809222c4056800510de21e4003803d110901264528049000e27ba024c04906060174558863501e229ec02e80491dc2013c48287b9000e29fc181836307160e340338aad18920a7c29c801d00620a147c38aaa80cf1edc2db83ab1fea0ea40f181db059a195423e80d280bb03dc0248ee114f6013c53f80070606) (ReplayFast.packedGroup 6 0x2f9c03183250b26161c0b5907d133100e629680a7154900d60368243164100ce2cb8002804f141c45340138006017c26a80128043163400140138006017c279801304c602541dd40138006017c27785930972000c2c3805f09de004c71e80848027000c2c98021000e161c02f84ef09e6137c04283f522ce102420390a50b5203140678d7d006202d41db814906c62e6435780130a4e214c427884d100a1b7c64440218006135c02f401999d6340c0748cf48027211428388388023000c2cb80030026163400840138006006432486170026136c704858d212e009c02a4019800602c402f8e090b26161c866858d0c9212e428986170c3218543118019007600d46a9806b080e10248b385a9023200cc0688a45004209ec027879d007229541b88c8918ae298201dc0030162001c1b1802107b2013c26e81190072168c527403992823da447b40198006017c01c8019128e00fc01d89ab1346261c0738ffe807700f4547403993522b6c4ad8ad7007a283201ac0030c92185c2c984b90b0e0084001805f07b2137402e817304c600fc03e807b20f1008678480408023000c02f80110042358432486170c321854319863509ba1b4c08c80050b26177c25c840700ba01340408133017602fc834839b0216116c8da8c8301820f5c027803500f203aa01ac7f91ed21fa2015c5870005008600180110c9218cc0e685930006349c26d86490c320c6c02f86350c6618546b0909707b212e401080510a322dcc05e80bb073641a42d4819306c20382008c0110006004c30b86488023000c2689109212e349c0088035078a00e4130802a8073000c84b910909a200446938035078a020c015c593004312e4177401389ba008400180050c92161c31a85970026009e70281a88043000c2c985970971004e001805f00ba101c20482b322e5004600185970006008400984dd009a019c008401380ae004c7cf84b88027000c02880130c9100660208a5b01362a4a009c0030c664194177401180b60164029805d00260a82004c59300070014015858f0056162c00c80710c9604f400180090972058c00880070296144c698872d00c203d2008c02709aa00ac00880710c96001c861915d008e36f40aa8048804f0064119802a8033001401d800701fa009c01c814501ba006401587391a7a01bc08b402781fa00ac0138043129a0b3c2bf81290bfd010e2bd802a804f158c00c80270056044409a80c90286024c262804309f6353c22680e50b9e02ca021c0030032044407e802b0b16049403f81448073162c01540278072009c00c811e804f00ac2c5803900860064081811b1c5a009c08b40438032045201cc141000600ac1b3858b024900ae02180e3026a03f40158005027a00e47a84043825a010c0018019001201cc01d407180320442015c03b005601c2039c11106ce0502030c11111be0502021c0030032002401d8043028201841d5404380060024021403b800600fa015c00501c600ac82180f68057038c015807300760512039c36700060d8c09081231f86021a015c01901c6046c015810280e305140018ecb007d000e00c800280db2efc6088f3a800701b4038800302c501c6003806d00e212e4001c589000501c607d85131a0101b62c280038006165400c80dd026a04fc0a280750221000e00c800302c603740888ff90289000e2c580e301ba14c400180f28093039422f80fb0a2634bc3278453022d010e03680fe805700ec08f4027843e01240714019827e006400f8005027a04d40a280f50086009c07e8b95089a00ac0718f3d21720c4c13380dd0f560392015c02b000d010e02180f50032001409e8bb906c603c471a4043800a04f409f8043026a2b6401f813f026a010c167807100e6137c79780f480e704fc00c813505ea0c4408c8007008612a426e861705fe02a42bc812680e304fc00c8135008612a41ec8723089a001c23580e50142038c78491b901b901be2c780168093163c04b4043803e051200cc0430032001400f813a8087010c0a0402b813a04c423640198056050400c80e50092001409e801f026a051409f814301ea00fc60d81e5000e086c1d7845305923ed45ca404981ca007c7d0826700de0124097406f81ca3e841338fcf030614040034049a03601ca015c141000a04f43cc80dd00560f2410d8d3902c2038a006c1070017095c0698cf3183e13dc6764009800a00240b4800a8013002c0048275001a02ec1718b4c801b3fa480880491985002e005800d0606312403791790116042c02c80708117002c0378dcb04ea00347f2917904ba0c0c047808b017203e41d082512161022e005806f22f200341818c49021e08c4038406f801601bc04f80ec80df002c006806f06063124038810f1c0a3a2405c40718606312413a8fe51f62023c2a78c170a7202b2037c303189209d47f2808f0216014c2a78c170c76032a006c00d0015012613a8359061601bc1ae400d84ea0124185800d06ba0a6c076806f8176064a006d06901da0a6a005c0710606002c071806f023a03fc0a280e50646003413390412036055c2dc85bb04963f0c1b183a907560b440ed80c30001003608e835906c600341d5406f828a002c07180e500e20c0c00285b70a660a0c1a1813d1ba24104133809906b218341b1830f007e051c32a83a90756081c23e82d100dd)) (q (ReplayFast.packedGroup 5 0x540098553000200fc00282dd001e00dc003808d003600a4016809103ae3c740054017800200140eb8036802700840198001000a1e8401b400f800200143e680368003002400880230002053401990fb001e0052006c00d000d003e00086b70062053406780330806007401780cd008e0134720804f0042425c029400180ae0004008802300490006008803d002e192c00080070a26003c62780af00760dac00480131885003e0088023007a003c0009107002e192c00385131e4200645a18b8d17d606840134019802e192c0088023001e0004883802b007a01a40a9800904b6028c02a80410026012a000c01500560044011803d001e01a479080170c96002412d826304c200048be80350072010c00c8c41188a2d5461a8519046e0e6c62840438022008c01e8f2117c22d0c5ed8bd50a3208dc1cd8bec8033005423a8011004600f40348f2102a6010c65f8b75176a31cc11b80ef07360062021c1b10022008c01e806909b214645d88ba500aa0e6c02190bf01ad00e60088be319c2311c26c8153176d00d603280e917c6311c5bb8cc118ea06c42348045054e0a2c70380db16a1003e0088023007a005c325802b173213647a98035002a0214007849f08123b645908b2300921934095403580120044015913f004600f45cc84d9002e192c87d80770026065c0c8805105ee193401a4017806600e400f805900b6029c00b8a4e80b7007c543810514ad00e601980090076016c54581e90022137c01c405b8022008c42240578012015a02cc4b90029015e0088023007a12e4357801480ab3c8459e826104c6096c5d28bb11f460002029ccd301d23352028c0d91629012e85f80008027004c08040038096000a027c0130315013600980de8093004c1ff40479bd6000a021c01320d100fe31a8002807b13bc001403b802600fa012c01303f5008e2798002802b000c2cb8003002a13cc0084015800600546b08cff0056008c67780ab00f62c746728f210a32098c5bd859304b609841cd8cc5000231e411b8d02804700ac011401589be00ec00a8025107100ee0098015029e312a011c003002a127c71e824c802b004c00a8c4b02a207ea00ac033002a2c740a8816502be056467f8bbb09b204240428e5707ea36240838006802b000c2cb800302a2008c01d8113177601347498cc51e422dec85380d517ce004426c8ce5008a161c12d826100d2000463c8cef040a09041538015077e0224063823e8077000c0a8801109de075c05288828047000c01d832302a2165c8968f2104b6098c63c8b7b0002008c662403b8076096c000403b8026000c0a88e2f038e33640e48d0103fe) (ReplayFast.packedGroup 1 0x198021000e000400880050046000a003c007003e0044046802d012202dc06284c10042008c79f801708060032003c02b0022008c01980090972))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25932 : (runProg 6 (evenMask 217) (s25932,get4 s25932 0) p25932).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1.H3 := by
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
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
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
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
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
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
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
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
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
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
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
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
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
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
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4613 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4617 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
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
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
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
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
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
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h28 h30 h43 h46 h54 h58 h61 h64 h84 h92 h94 h106 h107 h110 h116
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u42 := (R u106 Z2136 106)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u125 := (R u126 (R u110 Z3198 110) 126)
  have u128 := (R u126 (R u110 Z3202 110) 126)
  have u122 := (R u126 (R u110 Z3205 110) 126)
  have u118 := (R u126 (R u110 Z3207 110) 126)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u214 := (R u190 Z3878 190)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3882 u208 208)
  have u109 := (R u126 (R u110 (R u106 Z2380 106) 110) 126)
  have u112 := (R u126 (R u110 (R u106 Z2386 106) 110) 126)
  have u102 := (R u126 (R u110 (R u106 Z2391 106) 110) 126)
  have u78 := (R u126 (R u110 (R u106 Z2393 106) 110) 126)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u166 := (R Z3675 u211 211)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s25932 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4801,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R Z810 u78 78) u112 112),(R Z5626 u109 109),(R (R Z810 u78 78) u112 112),(R (R Z810 u78 78) u112 112)⟩,⟨Z1794,Z7287,Z1794,Z1794⟩,(R u116 Z2910 116)⟩,⟨⟨Z189,(R (R Z4980 u78 78) u102 102),Z189,Z189⟩,⟨Z1075,(R (R (R Z5796 u43 43) u107 107) u112 112),Z1075,Z1075⟩,⟨(R u7 Z1995 7),Z7536,(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3355⟩,⟨⟨(R u1 Z389 1),(R (R Z5283 u43 43) u107 107),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1271 121),Z6773,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R Z7760 u28 28) u92 92),(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,Z3644⟩,⟨⟨(R Z598 u92 92),Z5452,(R Z598 u92 92),(R Z598 u92 92)⟩,⟨Z1584,(R (R Z7000 u28 28) u92 92),Z1584,Z1584⟩,(R u116 (R u84 Z2696 84) 116),Z4464⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z4841 u109 109),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z884,(R Z5661 u102 102),Z884,Z884⟩,⟨Z1836,(R (R Z7356 u28 28) u92 92),Z1836,Z1836⟩,(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,⟨⟨(R Z294 u78 78),(R (R Z5009 u78 78) u102 102),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R (R Z1128 u94 94) u118 118),(R (R Z5813 u43 43) u107 107),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨Z2036,Z7623,Z2036,Z2036⟩,Z3413⟩,⟨⟨Z457,Z5325,Z457,Z457⟩,⟨(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R Z6845 u28 28) u92 92),(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R (R Z1340 u92 92) u94 94) u122 122)⟩,⟨Z2461,Z7800,Z2461,Z2461⟩,Z3752⟩,⟨⟨Z663,(R Z5485 u109 109),Z663,Z663⟩,⟨Z1604,Z7083,Z1604,Z1604⟩,(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R Z4600 u43 43) u107 107)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4873 u43 43) u107 107),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z940 u20 20),Z5696,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u116 Z1860 116),(R (R Z7434 u28 28) u92 92),(R u116 Z1860 116),(R u116 Z1860 116)⟩,(R (R (R (R Z3092 u52 52) u58 58) u64 64) u188 188)⟩,⟨⟨(R u71 Z324 71),(R Z5045 u78 78),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1169 71),(R Z5838 u112 112),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2081 u112 112),(R (R Z7690 u28 28) u92 92),(R Z2081 u112 112),(R Z2081 u112 112)⟩,Z3470⟩,⟨⟨(R Z519 u43 43),(R Z5372 u102 102),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1393,Z6895,Z1393,Z1393⟩,(R u121 Z2538 121),(R Z4020 u109 109)⟩,⟨⟨(R u7 Z725 7),(R (R Z5523 u43 43) u107 107),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u1 Z1666 1),Z7139,(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2832,(R Z4652 u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4901,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u116 (R u84 Z1012 84) 116),(R (R Z5735 u102 102) u112 112),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨(R Z1923 u109 109),Z7475,(R Z1923 u109 109),(R Z1923 u109 109)⟩,(R (R Z3259 u125 125) u128 128)⟩,⟨⟨(R u7 Z340 7),Z5222,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u84 Z1219 84),Z5861,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2259,(R (R Z7741 u28 28) u92 92),Z2259,Z2259⟩,Z3547⟩,⟨⟨Z559,Z5419,Z559,Z559⟩,⟨(R Z1499 u125 125),(R (R Z6949 u28 28) u92 92),(R Z1499 u125 125),(R Z1499 u125 125)⟩,(R (R Z2611 u118 118) u122 122),(R (R Z4279 u43 43) u107 107)⟩,⟨⟨Z771,Z5580,Z771,Z771⟩,⟨Z1735,(R (R Z7249 u28 28) u92 92),Z1735,Z1735⟩,Z2864,(R Z4750 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z4812,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u1 Z819 1),(R Z5636 u112 112),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R Z1816 u107 107),Z7301,(R Z1816 u107 107),(R Z1816 u107 107)⟩,(R u57 Z2939 57)⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4985 u78 78),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1082,(R (R (R Z5800 u43 43) u107 107) u112 112),Z1082,Z1082⟩,⟨(R u71 Z2010 71),Z7572,(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z3373⟩,⟨⟨(R u65 Z415 65),(R Z5287 u109 109),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1279 121),(R (R Z6808 u28 28) u92 92),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2409,(R (R Z7767 u28 28) u92 92),Z2409,Z2409⟩,Z3651⟩,⟨⟨Z611,(R Z5462 u102 102),Z611,Z611⟩,⟨Z1589,Z7016,Z1589,Z1589⟩,(R u116 (R u84 Z2702 84) 116),Z4504⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4845,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z892 84),(R (R Z5675 u43 43) u107 107),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1848,Z7367,Z1848,Z1848⟩,(R u57 Z3022 57)⟩,⟨⟨(R u7 Z302 7),(R (R (R Z5023 u43 43) u78 78) u107 107),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u7 Z1137 7),(R (R Z5817 u109 109) u112 112),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2044,Z7639,Z2044,Z2044⟩,Z3422⟩,⟨⟨Z469,(R Z5344 u109 109),Z469,Z469⟩,⟨(R (R Z1363 u28 28) u155 155),Z6858,(R (R Z1363 u28 28) u155 155),(R (R Z1363 u28 28) u155 155)⟩,⟨(R (R (R Z2477 u46 46) u64 64) u176 176),Z7823,(R (R (R Z2477 u46 46) u64 64) u176 176),(R (R (R Z2477 u46 46) u64 64) u176 176)⟩,Z3818⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),Z5494,(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z7101,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,(R (R Z2766 u118 118) u125 125),(R (R Z4613 u43 43) u107 107)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4883 u112 112),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z948 84),Z5703,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u116 Z1864 116),(R (R Z7447 u28 28) u92 92),(R u116 Z1864 116),(R u116 Z1864 116)⟩,(R (R (R Z3120 u92 92) u122 122) u128 128)⟩,⟨⟨(R u71 Z328 71),(R Z5056 u78 78),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1182,(R Z5845 u112 112),Z1182,Z1182⟩,⟨(R u121 (R u106 Z2117 106) 121),(R (R Z7694 u28 28) u92 92),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,Z3498⟩,⟨⟨(R Z541 u107 107),(R (R Z5385 u43 43) u107 107),(R Z541 u107 107),(R Z541 u107 107)⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),Z6920,(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,(R u121 Z2547 121),(R (R (R Z4087 u43 43) u78 78) u107 107)⟩,⟨⟨(R u71 Z740 71),(R Z5539 u102 102),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u65 Z1694 65),Z7160,(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2842,Z4690⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4932 u78 78),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1032,(R Z5741 u102 102),Z1032,Z1032⟩,⟨Z1937,(R (R Z7491 u28 28) u92 92),Z1937,Z1937⟩,Z3317⟩,⟨⟨(R u7 Z344 7),Z5241,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u84 Z1225 84),Z5868,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R (R Z2264 u42 42) u43 43),(R (R Z7745 u28 28) u92 92),(R (R Z2264 u42 42) u43 43),(R (R Z2264 u42 42) u43 43)⟩,Z3608⟩,⟨⟨Z574,Z5425,Z574,Z574⟩,⟨Z1559,(R (R Z6972 u28 28) u92 92),Z1559,Z1559⟩,(R (R Z2634 u52 52) u179 179),(R (R Z4335 u43 43) u107 107)⟩,⟨⟨Z777,Z5597,Z777,Z777⟩,⟨(R u106 Z1753 106),(R (R Z7253 u28 28) u92 92),(R u106 Z1753 106),(R u106 Z1753 106)⟩,Z2872,(R Z4773 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4825,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z847 65),Z5642,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1820,Z7314,Z1820,Z1820⟩,(R u57 Z2946 57)⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4990 u78 78),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1103,(R (R Z5805 u43 43) u107 107),Z1103,Z1103⟩,⟨(R u71 Z2018 71),(R (R Z7589 u28 28) u92 92),(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3380⟩,⟨⟨(R u65 Z427 65),Z5301,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R Z6829 u28 28) u92 92),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R Z2426 u43 43),Z7784,(R Z2426 u43 43),(R Z2426 u43 43)⟩,Z3689⟩,⟨⟨Z625,(R (R Z5476 u43 43) u107 107),Z625,Z625⟩,⟨Z1594,(R (R Z7058 u28 28) u92 92),Z1594,Z1594⟩,(R u116 Z2709 116),(R (R Z4528 u102 102) u112 112)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4854 u102 102),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z902 84),(R (R Z5679 u43 43) u107 107),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u116 Z1852 116),Z7389,(R u116 Z1852 116),(R u116 Z1852 116)⟩,(R u121 Z3045 121)⟩,⟨⟨(R u7 Z312 7),(R (R Z5033 u78 78) u109 109),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u7 Z1145 7),(R (R Z5821 u109 109) u112 112),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2054,(R (R Z7647 u28 28) u92 92),Z2054,Z2054⟩,Z3428⟩,⟨⟨(R u106 Z486 106),(R Z5355 u109 109),(R u106 Z486 106),(R u106 Z486 106)⟩,⟨Z1381,Z6865,Z1381,Z1381⟩,⟨(R u57 Z2509 57),Z7843,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3866⟩,⟨⟨(R u7 Z710 7),Z5508,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1640,(R (R Z7118 u28 28) u92 92),Z1640,Z1640⟩,(R Z2771 u125 125),(R (R Z4618 u43 43) u107 107)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4887 u112 112),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z997 84),(R (R (R Z5719 u43 43) u102 102) u107 107),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1874,(R (R Z7452 u28 28) u92 92),Z1874,Z1874⟩,(R (R (R Z3233 u61 61) u64 64) u191 191)⟩,⟨⟨(R u71 Z332 71),Z5208,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1202,(R Z5851 u112 112),Z1202,Z1202⟩,⟨(R u110 (R u106 Z2167 106) 110),Z7727,(R u110 (R u106 Z2167 106) 110),(R u110 (R u106 Z2167 106) 110)⟩,Z3505⟩,⟨⟨Z546,(R (R Z5389 u43 43) u107 107),Z546,Z546⟩,⟨Z1484,Z6926,Z1484,Z1484⟩,Z2556,(R Z4112 u78 78)⟩,⟨⟨(R u71 Z748 71),(R (R Z5554 u43 43) u107 107),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1701 65),(R (R Z7192 u28 28) u92 92),(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2853,Z4724⟩⟩,⟨⟨⟨Z141,(R (R Z4945 u78 78) u112 112),Z141,Z141⟩,⟨Z1049,(R Z5750 u102 102),Z1049,Z1049⟩,⟨Z1977,Z7518,Z1977,Z1977⟩,Z3322⟩,⟨⟨(R u71 Z364 71),Z5256,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1235,(R (R Z6721 u28 28) u92 92),Z1235,Z1235⟩,⟨(R u106 Z2283 106),(R (R Z7750 u28 28) u92 92),(R u106 Z2283 106),(R u106 Z2283 106)⟩,Z3613⟩,⟨⟨Z581,(R Z5432 u102 102),Z581,Z581⟩,⟨Z1566,Z6987,Z1566,Z1566⟩,(R u116 Z2644 116),(R (R Z4388 u43 43) u107 107)⟩,⟨⟨Z783,(R (R (R Z5618 u43 43) u107 107) u112 112),Z783,Z783⟩,⟨Z1768,Z7262,Z1768,Z1768⟩,Z2876,Z4781⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4836,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z859,Z5650,Z859,Z859⟩,⟨Z1827,Z7337,Z1827,Z1827⟩,(R u121 Z2957 121)⟩,⟨⟨Z269,(R (R Z4995 u78 78) u112 112),Z269,Z269⟩,⟨(R Z1123 u94 94),(R (R Z5809 u43 43) u107 107),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u71 Z2023 71),(R (R Z7593 u28 28) u92 92),(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3386⟩,⟨⟨Z440,Z5312,Z440,Z440⟩,⟨(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R Z6841 u28 28) u92 92),(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R (R Z1336 u92 92) u94 94) u122 122)⟩,⟨(R (R Z2451 u109 109) u112 112),Z7791,(R (R Z2451 u109 109) u112 112),(R (R Z2451 u109 109) u112 112)⟩,Z3694⟩,⟨⟨(R Z651 u109 109),(R (R Z5480 u43 43) u107 107),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨Z1600,(R (R Z7072 u28 28) u92 92),Z1600,Z1600⟩,(R u116 Z2713 116),(R (R (R Z4594 u43 43) u107 107) u112 112)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z4869 u43 43) u107 107) u112 112),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z909,(R Z5687 u112 112),Z909,Z909⟩,⟨(R u116 Z1856 116),Z7417,(R u116 Z1856 116),(R u116 Z1856 116)⟩,(R u121 Z3057 121)⟩,⟨⟨(R u71 Z319 71),(R (R Z5039 u78 78) u112 112),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1158 71),(R Z5826 u109 109),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R Z2077 u102 102) u112 112),Z7657,(R (R Z2077 u102 102) u112 112),(R (R Z2077 u102 102) u112 112)⟩,Z3445⟩,⟨⟨Z499,(R (R (R Z5364 u43 43) u102 102) u107 107),Z499,Z499⟩,⟨(R Z1389 u92 92),Z6878,(R Z1389 u92 92),(R Z1389 u92 92)⟩,(R u57 Z2521 57),Z3996⟩,⟨⟨(R u7 Z719 7),Z5515,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R Z1656 u94 94) u128 128),(R (R Z7131 u28 28) u92 92),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,Z2828,(R (R Z4624 u109 109) u112 112)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4893,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u116 (R u84 Z1003 84) 116),(R (R (R Z5723 u43 43) u102 102) u107 107),(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨Z1909,Z7458,Z1909,Z1909⟩,Z3255⟩,⟨⟨(R u7 Z336 7),(R Z5215 u112 112),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u84 Z1209 84),Z5855,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u106 Z2177 106),(R (R Z7736 u28 28) u92 92),(R u106 Z2177 106),(R u106 Z2177 106)⟩,Z3522⟩,⟨⟨Z551,(R Z5400 u112 112),Z551,Z551⟩,⟨(R (R Z1495 u94 94) u125 125),Z6940,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178),(R Z4228 u112 112)⟩,⟨⟨Z758,(R Z5563 u109 109),Z758,Z758⟩,⟨Z1712,(R (R Z7217 u28 28) u92 92),Z1712,Z1712⟩,Z2859,(R Z4745 u78 78)⟩⟩,⟨⟨⟨(R Z165 u20 20),(R (R Z4958 u78 78) u109 109),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1070,(R (R (R Z5791 u43 43) u107 107) u109 109),Z1070,Z1070⟩,⟨(R u7 Z1987 7),(R (R Z7526 u28 28) u92 92),(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3328⟩,⟨⟨(R u71 Z368 71),(R (R (R Z5278 u43 43) u107 107) u112 112),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u57 Z1248 57),Z6742,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2313,(R (R Z7755 u28 28) u92 92),Z2313,Z2313⟩,Z3637⟩,⟨⟨(R Z593 u92 92),Z5438,(R Z593 u92 92),(R Z593 u92 92)⟩,⟨Z1579,(R (R Z6995 u28 28) u92 92),Z1579,Z1579⟩,Z2665,Z4412⟩,⟨⟨(R (R Z806 u78 78) u112 112),(R (R Z5622 u43 43) u107 107),(R (R Z806 u78 78) u112 112),(R (R Z806 u78 78) u112 112)⟩,⟨Z1788,Z7279,Z1788,Z1788⟩,(R (R (R (R Z2899 u52 52) u54 54) u64 64) u184 184),(R (R Z4790 u43 43) u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4804 u43 43) u107 107),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z811,(R Z5629 u109 109),Z811,Z811⟩,⟨(R Z1813 u107 107),Z7295,(R Z1813 u107 107),(R Z1813 u107 107)⟩,Z2914⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R Z4982 u43 43) u78 78) u107 107),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1076,(R (R (R Z5797 u43 43) u107 107) u112 112),Z1076,Z1076⟩,⟨(R u7 Z1996 7),Z7540,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3357⟩,⟨⟨(R u1 Z392 1),(R (R Z5284 u43 43) u107 107),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1274 121),Z6775,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2401,(R (R Z7762 u28 28) u92 92),Z2401,Z2401⟩,Z3645⟩,⟨⟨Z599,Z5453,Z599,Z599⟩,⟨Z1585,Z7003,Z1585,Z1585⟩,(R u116 Z2698 116),Z4468⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4842 u112 112),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z885 u20 20),(R (R (R Z5672 u43 43) u107 107) u109 109),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1845,(R (R Z7357 u28 28) u92 92),Z1845,Z1845⟩,Z3018⟩,⟨⟨(R (R Z295 u78 78) u102 102),(R (R Z5010 u78 78) u102 102),(R (R Z295 u78 78) u102 102),(R (R Z295 u78 78) u102 102)⟩,⟨Z1129,(R (R Z5814 u43 43) u107 107),Z1129,Z1129⟩,⟨Z2038,Z7627,Z2038,Z2038⟩,Z3415⟩,⟨⟨Z461,(R (R Z5331 u43 43) u107 107),Z461,Z461⟩,⟨Z1341,(R (R Z6847 u28 28) u92 92),Z1341,Z1341⟩,⟨Z2463,Z7808,Z2463,Z2463⟩,Z3754⟩,⟨⟨(R (R Z673 u30 30) u142 142),(R Z5488 u112 112),(R (R Z673 u30 30) u142 142),(R (R Z673 u30 30) u142 142)⟩,⟨Z1605,Z7084,Z1605,Z1605⟩,(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R Z4603 u43 43) u107 107)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4874 u43 43) u107 107),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z942 u20 20),Z5698,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u116 Z1861 116),(R (R Z7444 u28 28) u92 92),(R u116 Z1861 116),(R u116 Z1861 116)⟩,(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64) u188 188)⟩,⟨⟨(R u71 Z325 71),(R Z5046 u78 78),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1171 71),(R Z5841 u112 112),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R Z2082 u102 102) u112 112),(R (R Z7691 u28 28) u92 92),(R (R Z2082 u102 102) u112 112),(R (R Z2082 u102 102) u112 112)⟩,Z3471⟩,⟨⟨Z522,(R (R (R Z5382 u43 43) u107 107) u109 109),Z522,Z522⟩,⟨Z1447,(R (R Z6907 u28 28) u92 92),Z1447,Z1447⟩,(R u121 Z2541 121),(R Z4024 u112 112)⟩,⟨⟨(R u71 Z733 71),Z5529,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u1 Z1672 1),Z7142,(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2833,(R Z4668 u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4903,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u116 (R u84 Z1015 84) 116),(R (R Z5736 u102 102) u112 112),(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨Z1925,Z7476,Z1925,Z1925⟩,(R (R Z3260 u125 125) u128 128)⟩,⟨⟨(R u7 Z341 7),Z5233,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u84 Z1221 84),Z5862,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2260,(R (R Z7742 u28 28) u92 92),Z2260,Z2260⟩,Z3548⟩,⟨⟨Z561,(R Z5420 u102 102),Z561,Z561⟩,⟨Z1553,Z6955,Z1553,Z1553⟩,Z2613,(R Z4284 u109 109)⟩,⟨⟨Z772,Z5584,Z772,Z772⟩,⟨(R Z1737 u42 42),(R (R Z7250 u28 28) u92 92),(R Z1737 u42 42),(R Z1737 u42 42)⟩,Z2865,Z4769⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4813,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u1 Z823 1),(R Z5637 u112 112),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1817 u107 107),Z7302,(R Z1817 u107 107),(R Z1817 u107 107)⟩,(R u57 Z2940 57)⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4986 u78 78),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1088,(R (R (R Z5801 u43 43) u107 107) u112 112),Z1088,Z1088⟩,⟨(R u71 Z2012 71),(R (R Z7578 u28 28) u92 92),(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3375⟩,⟨⟨(R u65 Z418 65),(R Z5290 u109 109),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1280 121),Z6812,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2411,Z7773,Z2411,Z2411⟩,Z3661⟩,⟨⟨Z620,(R (R (R Z5473 u43 43) u107 107) u109 109),Z620,Z620⟩,⟨Z1590,Z7031,Z1590,Z1590⟩,(R u116 (R u84 Z2705 84) 116),Z4505⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4846,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z894 84),(R (R Z5676 u43 43) u107 107),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1849,Z7377,Z1849,Z1849⟩,(R u57 Z3029 57)⟩,⟨⟨(R u7 Z304 7),(R (R (R Z5024 u43 43) u78 78) u107 107),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1139 7),(R (R Z5818 u109 109) u112 112),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2047,(R (R Z7644 u28 28) u92 92),Z2047,Z2047⟩,Z3424⟩,⟨⟨(R u106 Z476 106),Z5350,(R u106 Z476 106),(R u106 Z476 106)⟩,⟨(R (R Z1364 u28 28) u155 155),Z6859,(R (R Z1364 u28 28) u155 155),(R (R Z1364 u28 28) u155 155)⟩,⟨(R (R (R Z2478 u46 46) u64 64) u176 176),Z7827,(R (R (R Z2478 u46 46) u64 64) u176 176),(R (R (R Z2478 u46 46) u64 64) u176 176)⟩,Z3823⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),Z5496,(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z7107,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,(R (R Z2767 u118 118) u125 125),(R (R Z4614 u43 43) u107 107)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4884 u112 112),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z952 84),Z5704,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1866,(R (R Z7448 u28 28) u92 92),Z1866,Z1866⟩,Z3211⟩,⟨⟨(R u71 Z329 71),(R (R Z5199 u43 43) u107 107),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1184,(R Z5846 u112 112),Z1184,Z1184⟩,⟨(R u121 (R u106 Z2119 106) 121),(R (R Z7696 u28 28) u92 92),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,Z3500⟩,⟨⟨(R Z543 u107 107),(R (R Z5386 u43 43) u107 107),(R Z543 u107 107),(R Z543 u107 107)⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),Z6921,(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,(R u121 Z2548 121),(R (R (R Z4088 u43 43) u78 78) u107 107)⟩,⟨⟨(R u71 Z742 71),(R Z5540 u102 102),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1695 65),Z7162,(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2848,Z4702⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4935 u78 78),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1044,(R Z5745 u102 102),Z1044,Z1044⟩,⟨(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R Z7502 u28 28) u92 92),(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R Z1945 u46 46) u54 54) u166 166)⟩,Z3318⟩,⟨⟨(R u71 Z361 71),Z5245,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u84 Z1226 84),Z5869,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R (R Z2266 u42 42) u43 43),(R (R Z7747 u28 28) u92 92),(R (R Z2266 u42 42) u43 43),(R (R Z2266 u42 42) u43 43)⟩,Z3609⟩,⟨⟨Z576,Z5426,Z576,Z576⟩,⟨Z1560,Z6976,Z1560,Z1560⟩,(R (R Z2635 u52 52) u179 179),(R (R Z4336 u43 43) u107 107)⟩,⟨⟨Z779,(R (R (R Z5599 u43 43) u102 102) u107 107),Z779,Z779⟩,⟨(R u106 Z1758 106),(R (R Z7254 u28 28) u92 92),(R u106 Z1758 106),(R u106 Z1758 106)⟩,Z2873,(R (R Z4775 u43 43) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4829 u43 43) u107 107),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z849 65),Z5645,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1822,(R (R Z7322 u28 28) u92 92),Z1822,Z1822⟩,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩,⟨⟨Z247,(R (R Z4991 u78 78) u102 102),Z247,Z247⟩,⟨Z1105,(R (R Z5806 u43 43) u107 107),Z1105,Z1105⟩,⟨(R u71 Z2019 71),(R (R Z7590 u28 28) u92 92),(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3382⟩,⟨⟨(R u65 Z428 65),Z5303,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z6835,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨(R (R (R Z2448 u107 107) u109 109) u112 112),Z7787,(R (R (R Z2448 u107 107) u109 109) u112 112),(R (R (R Z2448 u107 107) u109 109) u112 112)⟩,Z3690⟩,⟨⟨(R (R Z647 u78 78) u109 109),(R (R Z5477 u43 43) u107 107),(R (R Z647 u78 78) u109 109),(R (R Z647 u78 78) u109 109)⟩,⟨Z1595,Z7059,Z1595,Z1595⟩,(R u116 (R u84 Z2710 84) 116),(R Z4548 u102 102)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4856 u102 102),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z903 84),(R (R Z5680 u109 109) u112 112),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1853,Z7392,Z1853,Z1853⟩,(R u121 Z3046 121)⟩,⟨⟨(R u7 Z314 7),(R (R Z5034 u78 78) u109 109),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1146 7),(R Z5823 u109 109),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2055,(R (R Z7648 u28 28) u92 92),Z2055,Z2055⟩,Z3430⟩,⟨⟨(R Z487 u78 78),Z5358,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1384,Z6866,Z1384,Z1384⟩,⟨(R u57 Z2512 57),Z7850,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3868⟩,⟨⟨(R u7 Z713 7),Z5509,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R Z1653 u92 92) u94 94),(R (R Z7128 u28 28) u92 92),(R (R Z1653 u92 92) u94 94),(R (R Z1653 u92 92) u94 94)⟩,Z2825,(R (R Z4619 u43 43) u107 107)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4888 u112 112),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z999 84),(R (R (R Z5720 u43 43) u102 102) u107 107),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1879,Z7455,Z1879,Z1879⟩,(R (R (R Z3234 u61 61) u64 64) u191 191)⟩,⟨⟨(R u71 Z333 71),Z5209,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R Z1203 u20 20),(R Z5852 u112 112),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u110 (R u106 Z2169 106) 110),(R (R Z7733 u28 28) u92 92),(R u110 (R u106 Z2169 106) 110),(R u110 (R u106 Z2169 106) 110)⟩,Z3517⟩,⟨⟨Z547,(R (R Z5390 u109 109) u112 112),Z547,Z547⟩,⟨Z1485,Z6934,Z1485,Z1485⟩,Z2560,(R Z4116 u78 78)⟩,⟨⟨(R u71 Z749 71),(R (R Z5556 u43 43) u107 107),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1703 65),Z7196,(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2854,(R Z4738 u78 78)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4947 u78 78),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1054,(R Z5752 u102 102),Z1054,Z1054⟩,⟨(R u7 Z1981 7),(R (R Z7523 u28 28) u92 92),(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3323⟩,⟨⟨(R u71 Z365 71),(R (R (R Z5259 u43 43) u102 102) u107 107),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u57 Z1239 57),Z6725,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u106 Z2284 106),(R (R Z7751 u28 28) u92 92),(R u106 Z2284 106),(R u106 Z2284 106)⟩,Z3632⟩,⟨⟨Z583,(R (R Z5434 u43 43) u107 107),Z583,Z583⟩,⟨Z1574,Z6988,Z1574,Z1574⟩,(R u116 Z2645 116),(R Z4392 u109 109)⟩,⟨⟨Z790,(R (R Z5619 u43 43) u107 107),Z790,Z790⟩,⟨Z1771,Z7266,Z1771,Z1771⟩,Z2877,Z4782⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4837,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z864,Z5652,Z864,Z864⟩,⟨Z1829,Z7347,Z1829,Z1829⟩,(R u121 Z2961 121)⟩,⟨⟨Z270,(R Z5000 u78 78),Z270,Z270⟩,⟨(R (R Z1124 u94 94) u118 118),(R (R Z5810 u43 43) u107 107),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨Z2030,(R (R Z7594 u28 28) u92 92),Z2030,Z2030⟩,Z3388⟩,⟨⟨Z441,Z5315,Z441,Z441⟩,⟨(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R Z6842 u28 28) u92 92),(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R (R Z1337 u92 92) u94 94) u122 122)⟩,⟨(R (R Z2452 u107 107) u112 112),Z7793,(R (R Z2452 u107 107) u112 112),(R (R Z2452 u107 107) u112 112)⟩,Z3696⟩,⟨⟨Z653,(R (R Z5481 u109 109) u112 112),Z653,Z653⟩,⟨Z1601,Z7073,Z1601,Z1601⟩,Z2719,(R (R (R Z4595 u43 43) u107 107) u112 112)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4870 u43 43) u107 107),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z915,(R Z5690 u112 112),Z915,Z915⟩,⟨Z1857,(R (R Z7424 u28 28) u92 92),Z1857,Z1857⟩,(R u121 Z3059 121)⟩,⟨⟨(R u71 Z320 71),(R (R Z5040 u78 78) u112 112),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1163 71),(R Z5827 u109 109),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R Z2078 u102 102) u112 112),Z7682,(R (R Z2078 u102 102) u112 112),(R (R Z2078 u102 102) u112 112)⟩,Z3446⟩,⟨⟨Z514,(R (R Z5366 u102 102) u112 112),Z514,Z514⟩,⟨(R Z1390 u92 92),Z6889,(R Z1390 u92 92),(R Z1390 u92 92)⟩,(R u57 Z2524 57),(R (R Z4014 u43 43) u107 107)⟩,⟨⟨(R u7 Z720 7),Z5516,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R (R Z1658 u92 92) u94 94) u128 128),(R (R Z7132 u28 28) u92 92),(R (R (R Z1658 u92 92) u94 94) u128 128),(R (R (R Z1658 u92 92) u94 94) u128 128)⟩,Z2829,(R Z4640 u109 109)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4894,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u116 (R u84 Z1006 84) 116),(R (R (R Z5724 u43 43) u102 102) u107 107),(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨(R (R Z1919 u102 102) u109 109),Z7464,(R (R Z1919 u102 102) u109 109),(R (R Z1919 u102 102) u109 109)⟩,Z3256⟩,⟨⟨(R u7 Z337 7),Z5219,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1212,Z5856,Z1212,Z1212⟩,⟨(R u110 (R u106 Z2180 106) 110),(R (R Z7737 u28 28) u92 92),(R u110 (R u106 Z2180 106) 110),(R u110 (R u106 Z2180 106) 110)⟩,Z3524⟩,⟨⟨Z553,Z5403,Z553,Z553⟩,⟨(R (R Z1496 u94 94) u125 125),Z6941,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,(R (R (R Z2585 u54 54) u58 58) u178 178),Z4244⟩,⟨⟨Z761,(R Z5570 u112 112),Z761,Z761⟩,⟨Z1718,(R (R Z7238 u28 28) u92 92),Z1718,Z1718⟩,Z2860,(R Z4746 u78 78)⟩⟩,⟨⟨⟨(R Z166 u20 20),(R (R (R Z4970 u43 43) u78 78) u107 107),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1072,(R (R (R Z5793 u43 43) u107 107) u109 109),Z1072,Z1072⟩,⟨(R u7 Z1990 7),(R (R Z7527 u28 28) u92 92),(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3351⟩,⟨⟨(R u71 Z369 71),(R (R Z5280 u43 43) u107 107),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u121 Z1265 121),(R (R Z6754 u28 28) u92 92),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R Z7756 u28 28) u92 92),(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,Z3639⟩,⟨⟨(R Z595 u92 92),Z5441,(R Z595 u92 92),(R Z595 u92 92)⟩,⟨Z1580,(R (R Z6996 u28 28) u92 92),Z1580,Z1580⟩,(R u116 Z2693 116),Z4416⟩,⟨⟨(R (R Z807 u78 78) u112 112),(R (R Z5623 u43 43) u107 107),(R (R Z807 u78 78) u112 112),(R (R Z807 u78 78) u112 112)⟩,⟨(R Z1790 u43 43),Z7280,(R Z1790 u43 43),(R Z1790 u43 43)⟩,(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184),Z4796⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4806 u112 112),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u1 Z814 1),(R Z5630 u109 109),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1814,(R (R Z7297 u28 28) u92 92),Z1814,Z1814⟩,(R u116 Z2923 116)⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4983 u78 78) u109 109),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1077,(R (R (R Z5798 u43 43) u107 107) u112 112),Z1077,Z1077⟩,⟨(R u7 Z1997 7),Z7546,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3359⟩,⟨⟨(R u1 Z398 1),(R (R Z5285 u109 109) u112 112),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1276 121),(R (R Z6783 u28 28) u92 92),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2403,(R (R Z7763 u28 28) u92 92),Z2403,Z2403⟩,Z3647⟩,⟨⟨Z602,(R (R (R Z5455 u43 43) u102 102) u107 107),Z602,Z602⟩,⟨Z1586,Z7006,Z1586,Z1586⟩,(R u116 (R u84 Z2699 84) 116),(R (R Z4478 u43 43) u107 107)⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4843,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z887 u20 20),(R (R (R Z5673 u43 43) u107 107) u112 112),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1846,(R (R Z7358 u28 28) u92 92),Z1846,Z1846⟩,(R u57 Z3019 57)⟩,⟨⟨(R (R Z297 u78 78) u102 102),(R (R (R (R Z5021 u43 43) u78 78) u107 107) u109 109),(R (R Z297 u78 78) u102 102),(R (R Z297 u78 78) u102 102)⟩,⟨(R u7 Z1132 7),(R (R Z5815 u43 43) u107 107),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2041,(R (R Z7633 u28 28) u92 92),Z2041,Z2041⟩,Z3417⟩,⟨⟨(R Z462 u42 42),(R Z5333 u112 112),(R Z462 u42 42),(R Z462 u42 42)⟩,⟨Z1358,Z6853,Z1358,Z1358⟩,⟨Z2472,Z7809,Z2472,Z2472⟩,Z3756⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),(R Z5489 u112 112),(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨Z1606,(R (R Z7085 u28 28) u92 92),Z1606,Z1606⟩,Z2761,(R (R Z4604 u43 43) u107 107)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4875 u43 43) u107 107),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z943,Z5699,Z943,Z943⟩,⟨Z1862,(R (R Z7445 u28 28) u92 92),Z1862,Z1862⟩,(R (R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64) u188 188)⟩,⟨⟨(R u71 Z326 71),(R Z5052 u78 78),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1172 71),(R Z5842 u112 112),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2083,(R (R Z7692 u28 28) u92 92),Z2083,Z2083⟩,Z3472⟩,⟨⟨Z525,(R (R (R Z5383 u43 43) u107 107) u112 112),Z525,Z525⟩,⟨Z1461,Z6911,Z1461,Z1461⟩,(R u121 Z2542 121),Z4044⟩,⟨⟨(R u71 Z736 71),Z5530,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u65 Z1689 65),Z7152,(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2836,Z4684⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4926 u78 78) u102 102),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R u84 Z1017 84) u92 92),(R (R Z5737 u102 102) u112 112),(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,⟨Z1928,Z7478,Z1928,Z1928⟩,(R (R Z3261 u125 125) u128 128)⟩,⟨⟨(R u7 Z342 7),Z5234,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1223,Z5864,Z1223,Z1223⟩,⟨Z2261,(R (R Z7743 u28 28) u92 92),Z2261,Z2261⟩,Z3550⟩,⟨⟨Z564,(R (R Z5422 u43 43) u107 107),Z564,Z564⟩,⟨Z1554,(R (R Z6961 u28 28) u92 92),Z1554,Z1554⟩,Z2630,Z4320⟩,⟨⟨Z774,Z5586,Z774,Z774⟩,⟨(R u106 Z1740 106),(R (R Z7251 u28 28) u92 92),(R u106 Z1740 106),(R u106 Z1740 106)⟩,Z2866,Z4770⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4817 u43 43) u107 107),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u65 Z843 65),Z5638,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1818,Z7308,Z1818,Z1818⟩,(R u57 Z2941 57)⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4988 u78 78),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R Z5802 u43 43) u107 107),(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨(R u71 Z2013 71),Z7582,(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3376⟩,⟨⟨(R u65 Z421 65),(R Z5293 u112 112),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1288,Z6814,Z1288,Z1288⟩,⟨Z2415,Z7781,Z2415,Z2415⟩,Z3663⟩,⟨⟨Z621,(R (R (R Z5474 u43 43) u107 107) u112 112),Z621,Z621⟩,⟨Z1591,(R (R Z7043 u28 28) u92 92),Z1591,Z1591⟩,(R u116 (R u84 Z2707 84) 116),Z4507⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4847,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z897,(R (R Z5677 u43 43) u107 107),Z897,Z897⟩,⟨(R u116 Z1850 116),Z7383,(R u116 Z1850 116),(R u116 Z1850 116)⟩,(R u57 Z3031 57)⟩,⟨⟨(R u7 Z305 7),(R (R (R Z5027 u43 43) u78 78) u107 107),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u7 Z1141 7),(R (R Z5819 u109 109) u112 112),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2052,(R (R Z7645 u28 28) u92 92),Z2052,Z2052⟩,Z3425⟩,⟨⟨Z480,(R Z5352 u102 102),Z480,Z480⟩,⟨Z1378,Z6860,Z1378,Z1378⟩,⟨(R (R (R Z2480 u46 46) u64 64) u176 176),Z7834,(R (R (R Z2480 u46 46) u64 64) u176 176),(R (R (R Z2480 u46 46) u64 64) u176 176)⟩,Z3824⟩,⟨⟨Z705,Z5498,Z705,Z705⟩,⟨(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R Z7108 u28 28) u92 92),(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R (R Z1630 u30 30) u64 64) u160 160)⟩,(R (R Z2769 u118 118) u125 125),(R (R Z4615 u43 43) u107 107)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4885 u112 112),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z958,Z5705,Z958,Z958⟩,⟨Z1871,(R (R Z7449 u28 28) u92 92),Z1871,Z1871⟩,Z3231⟩,⟨⟨(R u71 Z330 71),(R Z5201 u112 112),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1191,(R Z5848 u112 112),Z1191,Z1191⟩,⟨(R u106 Z2164 106),Z7699,(R u106 Z2164 106),(R u106 Z2164 106)⟩,Z3501⟩,⟨⟨(R Z544 u107 107),(R (R Z5387 u43 43) u107 107),(R Z544 u107 107),(R Z544 u107 107)⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R Z6922 u28 28) u92 92),(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,(R u121 Z2550 121),(R (R Z4092 u78 78) u109 109)⟩,⟨⟨(R u71 Z745 71),(R (R (R Z5551 u43 43) u107 107) u109 109),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1698 65),Z7164,(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2849,Z4712⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R Z4943 u43 43) u78 78) u107 107),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1046,(R Z5746 u102 102),Z1046,Z1046⟩,⟨(R (R (R Z1948 u46 46) u54 54) u166 166),Z7508,(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R (R Z1948 u46 46) u54 54) u166 166)⟩,Z3319⟩,⟨⟨(R u71 Z362 71),Z5246,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u84 Z1227 84),Z5871,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R Z2267 u43 43),(R (R Z7748 u28 28) u92 92),(R Z2267 u43 43),(R Z2267 u43 43)⟩,Z3610⟩,⟨⟨Z577,Z5429,Z577,Z577⟩,⟨Z1562,Z6978,Z1562,Z1562⟩,(R u116 Z2640 116),Z4350⟩,⟨⟨Z780,(R Z5606 u102 102),Z780,Z780⟩,⟨(R Z1761 u102 102),(R (R Z7256 u28 28) u92 92),(R Z1761 u102 102),(R Z1761 u102 102)⟩,Z2874,(R Z4776 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4832,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z854 65),Z5646,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1823,Z7326,Z1823,Z1823⟩,(R u121 Z2955 121)⟩,⟨⟨Z267,(R (R (R Z4993 u43 43) u78 78) u107 107),Z267,Z267⟩,⟨Z1108,(R (R Z5807 u43 43) u107 107),Z1108,Z1108⟩,⟨(R u71 Z2021 71),(R (R Z7591 u28 28) u92 92),(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3384⟩,⟨⟨(R u65 Z430 65),Z5305,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R Z6839 u28 28) u92 92),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R (R (R Z2449 u107 107) u109 109) u112 112),Z7788,(R (R (R Z2449 u107 107) u109 109) u112 112),(R (R (R Z2449 u107 107) u109 109) u112 112)⟩,Z3691⟩,⟨⟨(R (R Z649 u78 78) u109 109),(R (R Z5478 u43 43) u107 107),(R (R Z649 u78 78) u109 109),(R (R Z649 u78 78) u109 109)⟩,⟨Z1597,Z7062,Z1597,Z1597⟩,(R u116 (R u84 Z2711 84) 116),(R (R (R Z4591 u43 43) u107 107) u109 109)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4857 u102 102),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z904 84),(R Z5684 u109 109),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u116 Z1854 116),(R (R Z7401 u28 28) u92 92),(R u116 Z1854 116),(R u116 Z1854 116)⟩,(R u121 Z3048 121)⟩,⟨⟨(R u7 Z317 7),(R (R Z5036 u78 78) u112 112),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1148 7),(R Z5824 u109 109),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2062,(R (R Z7649 u28 28) u92 92),Z2062,Z2062⟩,Z3441⟩,⟨⟨Z493,Z5360,Z493,Z493⟩,⟨Z1387,Z6874,Z1387,Z1387⟩,(R u57 Z2515 57),Z3915⟩,⟨⟨(R u7 Z714 7),(R Z5510 u102 102),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R Z7129 u28 28) u92 92),(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,Z2826,(R (R Z4620 u43 43) u107 107)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4890,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u116 (R u84 Z1000 84) 116),(R (R (R Z5721 u43 43) u102 102) u107 107),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨Z1893,Z7456,Z1893,Z1893⟩,(R (R (R Z3235 u61 61) u64 64) u191 191)⟩,⟨⟨Z334,(R (R Z5213 u43 43) u107 107),Z334,Z334⟩,⟨(R Z1205 u20 20),Z5853,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u110 (R u106 Z2173 106) 110),(R (R Z7734 u28 28) u92 92),(R u110 (R u106 Z2173 106) 110),(R u110 (R u106 Z2173 106) 110)⟩,Z3519⟩,⟨⟨Z548,(R Z5395 u109 109),Z548,Z548⟩,⟨Z1487,(R (R Z6936 u28 28) u92 92),Z1487,Z1487⟩,Z2570,(R (R Z4218 u43 43) u107 107)⟩,⟨⟨(R u71 Z751 71),(R (R Z5557 u43 43) u107 107),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1704 65),(R (R Z7205 u28 28) u92 92),(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2855,(R Z4739 u78 78)⟩⟩,⟨⟨⟨Z163,(R Z4950 u78 78),Z163,Z163⟩,⟨Z1058,(R (R (R (R Z5789 u43 43) u107 107) u109 109) u112 112),Z1058,Z1058⟩,⟨(R u7 Z1984 7),(R (R Z7524 u28 28) u92 92),(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3325⟩,⟨⟨(R u71 Z366 71),(R Z5266 u102 102),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u57 Z1242 57),Z6727,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2293 u107 107) u112 112),(R (R Z7753 u28 28) u92 92),(R (R Z2293 u107 107) u112 112),(R (R Z2293 u107 107) u112 112)⟩,Z3633⟩,⟨⟨Z587,(R Z5435 u109 109),Z587,Z587⟩,⟨Z1577,(R (R Z6993 u28 28) u92 92),Z1577,Z1577⟩,(R u116 Z2646 116),(R Z4396 u112 112)⟩,⟨⟨Z801,(R (R Z5620 u43 43) u107 107),Z801,Z801⟩,⟨Z1777,Z7272,Z1777,Z1777⟩,Z2878,Z4783⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4838 u102 102),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z873,(R (R Z5655 u102 102) u109 109),Z873,Z873⟩,⟨Z1831,(R (R Z7353 u28 28) u92 92),Z1831,Z1831⟩,(R u121 Z2962 121)⟩,⟨⟨Z271,(R Z5001 u78 78),Z271,Z271⟩,⟨(R (R Z1126 u94 94) u118 118),(R (R Z5811 u43 43) u107 107),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨Z2032,(R (R Z7596 u28 28) u92 92),Z2032,Z2032⟩,Z3390⟩,⟨⟨Z446,(R Z5319 u109 109),Z446,Z446⟩,⟨(R (R Z1338 u92 92) u122 122),(R (R Z6843 u28 28) u92 92),(R (R Z1338 u92 92) u122 122),(R (R Z1338 u92 92) u122 122)⟩,⟨(R (R Z2453 u107 107) u109 109),Z7798,(R (R Z2453 u107 107) u109 109),(R (R Z2453 u107 107) u109 109)⟩,Z3725⟩,⟨⟨Z654,(R Z5483 u109 109),Z654,Z654⟩,⟨Z1602,Z7076,Z1602,Z1602⟩,Z2735,(R (R (R Z4596 u43 43) u107 107) u112 112)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4871 u43 43) u107 107),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z917,(R Z5691 u112 112),Z917,Z917⟩,⟨(R u116 Z1858 116),Z7425,(R u116 Z1858 116),(R u116 Z1858 116)⟩,(R Z3069 u107 107)⟩,⟨⟨(R u71 Z321 71),(R (R Z5041 u78 78) u112 112),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1165 71),(R Z5833 u109 109),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2079 u102 102),(R (R Z7688 u28 28) u92 92),(R Z2079 u102 102),(R Z2079 u102 102)⟩,Z3447⟩,⟨⟨(R Z515 u43 43),(R Z5370 u102 102),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R Z1391 u92 92),(R (R Z6891 u28 28) u92 92),(R Z1391 u92 92),(R Z1391 u92 92)⟩,(R u57 Z2525 57),(R (R Z4015 u43 43) u107 107)⟩,⟨⟨(R u7 Z722 7),Z5519,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1659,(R (R Z7133 u28 28) u92 92),Z1659,Z1659⟩,Z2830,(R Z4641 u109 109)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4895,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z1008 84),(R (R Z5729 u102 102) u109 109),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R (R Z1921 u102 102) u109 109),Z7468,(R (R Z1921 u102 102) u109 109),(R (R Z1921 u102 102) u109 109)⟩,Z3257⟩,⟨⟨(R u7 Z338 7),Z5220,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u84 Z1213 84),Z5857,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R (R u106 Z2186 106) u122 122),(R (R Z7738 u28 28) u92 92),(R (R u106 Z2186 106) u122 122),(R (R u106 Z2186 106) u122 122)⟩,Z3545⟩,⟨⟨Z555,Z5413,Z555,Z555⟩,⟨(R (R Z1497 u94 94) u125 125),Z6942,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178),Z4248⟩,⟨⟨Z762,Z5575,Z762,Z762⟩,⟨Z1724,Z7242,Z1724,Z1724⟩,Z2862,(R Z4748 u78 78)⟩⟩,⟨⟨⟨(R u84 Z186 84),(R Z4977 u78 78),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1073,(R (R (R Z5794 u43 43) u107 107) u109 109),Z1073,Z1073⟩,⟨(R u7 Z1992 7),(R (R Z7528 u28 28) u92 92),(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3352⟩,⟨⟨(R u71 Z370 71),(R (R Z5281 u43 43) u107 107),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u121 Z1268 121),Z6760,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R Z7758 u28 28) u92 92),(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,Z3641⟩,⟨⟨(R Z596 u92 92),(R (R Z5445 u43 43) u107 107),(R Z596 u92 92),(R Z596 u92 92)⟩,⟨Z1582,(R (R Z6997 u28 28) u92 92),Z1582,Z1582⟩,(R u116 Z2694 116),Z4420⟩,⟨⟨(R (R Z808 u78 78) u112 112),(R (R Z5624 u43 43) u107 107),(R (R Z808 u78 78) u112 112),(R (R Z808 u78 78) u112 112)⟩,⟨(R Z1791 u43 43),Z7282,(R Z1791 u43 43),(R Z1791 u43 43)⟩,(R (R (R Z2902 u54 54) u64 64) u184 184),Z4799⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4811,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u1 Z817 1),(R Z5632 u112 112),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1815 u107 107),Z7298,(R Z1815 u107 107),(R Z1815 u107 107)⟩,(R (R Z2928 u118 118) u128 128)⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4984 u78 78) u112 112),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1079,(R (R (R Z5799 u43 43) u107 107) u112 112),Z1079,Z1079⟩,⟨(R u71 Z2007 71),(R (R Z7568 u28 28) u92 92),(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3372⟩,⟨⟨(R u1 Z405 1),(R Z5286 u109 109),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u121 Z1277 121),Z6787,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2404,(R (R Z7765 u28 28) u92 92),Z2404,Z2404⟩,Z3649⟩,⟨⟨Z609,(R Z5458 u102 102),Z609,Z609⟩,⟨Z1588,Z7010,Z1588,Z1588⟩,(R u116 (R u84 Z2701 84) 116),(R Z4487 u112 112)⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4844,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z891 84),(R (R Z5674 u43 43) u107 107),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u116 Z1847 116),(R (R Z7359 u28 28) u92 92),(R u116 Z1847 116),(R u116 Z1847 116)⟩,(R u57 Z3020 57)⟩,⟨⟨(R (R Z298 u78 78) u102 102),(R (R (R (R Z5022 u43 43) u78 78) u107 107) u112 112),(R (R Z298 u78 78) u102 102),(R (R Z298 u78 78) u102 102)⟩,⟨(R u7 Z1135 7),(R (R Z5816 u43 43) u107 107),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2042,Z7637,Z2042,Z2042⟩,Z3418⟩,⟨⟨(R Z464 u42 42),Z5338,(R Z464 u42 42),(R Z464 u42 42)⟩,⟨Z1359,Z6856,Z1359,Z1359⟩,⟨(R (R (R Z2475 u46 46) u64 64) u176 176),Z7818,(R (R (R Z2475 u46 46) u64 64) u176 176),(R (R (R Z2475 u46 46) u64 64) u176 176)⟩,Z3757⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),(R Z5492 u112 112),(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨Z1614,(R (R Z7097 u28 28) u92 92),Z1614,Z1614⟩,Z2764,(R (R Z4610 u43 43) u107 107)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4881 u109 109),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z945 84),Z5701,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u116 Z1863 116),(R (R Z7446 u28 28) u92 92),(R u116 Z1863 116),(R u116 Z1863 116)⟩,(R u116 Z3105 116)⟩,⟨⟨(R u71 Z327 71),(R Z5054 u78 78),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u71 Z1175 71),(R Z5844 u112 112),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u57 Z2100 57),(R (R Z7693 u28 28) u92 92),(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z3489⟩,⟨⟨Z540,(R (R Z5384 u43 43) u107 107),Z540,Z540⟩,⟨Z1464,Z6918,Z1464,Z1464⟩,(R u121 Z2544 121),Z4048⟩,⟨⟨(R u71 Z739 71),Z5531,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u65 Z1692 65),Z7158,(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2838,Z4686⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z4928 u43 43) u78 78) u107 107),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1023,(R Z5738 u102 102),Z1023,Z1023⟩,⟨Z1931,Z7480,Z1931,Z1931⟩,(R Z3263 u125 125)⟩,⟨⟨(R u7 Z343 7),(R Z5236 u102 102),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1224,Z5866,Z1224,Z1224⟩,⟨Z2262,(R (R Z7744 u28 28) u92 92),Z2262,Z2262⟩,Z3606⟩,⟨⟨Z573,(R Z5424 u112 112),Z573,Z573⟩,⟨Z1557,Z6965,Z1557,Z1557⟩,Z2632,(R (R Z4334 u43 43) u107 107)⟩,⟨⟨Z775,(R (R Z5589 u43 43) u107 107),Z775,Z775⟩,⟨(R u106 Z1746 106),(R (R Z7252 u28 28) u92 92),(R u106 Z1746 106),(R u106 Z1746 106)⟩,Z2869,Z4772⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4824,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u65 Z845 65),Z5641,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1819,Z7309,Z1819,Z1819⟩,(R u57 Z2945 57)⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4989 u78 78),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R Z5804 u43 43) u107 107),(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨(R u71 Z2016 71),(R (R Z7588 u28 28) u92 92),(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3378⟩,⟨⟨(R u65 Z424 65),(R Z5296 u112 112),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z6823,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R Z2423 u43 43),Z7782,(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3665⟩,⟨⟨Z623,(R (R Z5475 u43 43) u107 107),Z623,Z623⟩,⟨Z1592,Z7056,Z1592,Z1592⟩,(R u116 (R u84 Z2708 84) 116),Z4508⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4852 u102 102) u112 112),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z901 84),(R (R Z5678 u43 43) u107 107),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1851,Z7388,Z1851,Z1851⟩,(R u57 Z3033 57)⟩,⟨⟨(R u7 Z306 7),(R (R (R Z5028 u43 43) u78 78) u107 107),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1143 7),(R (R Z5820 u109 109) u112 112),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2053,(R (R Z7646 u28 28) u92 92),Z2053,Z2053⟩,Z3427⟩,⟨⟨(R u106 Z482 106),(R (R Z5354 u43 43) u107 107),(R u106 Z482 106),(R u106 Z482 106)⟩,⟨Z1379,Z6864,Z1379,Z1379⟩,⟨Z2507,Z7841,Z2507,Z2507⟩,Z3854⟩,⟨⟨(R u7 Z707 7),Z5502,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z7112,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,(R (R Z2770 u118 118) u125 125),(R (R Z4617 u43 43) u107 107)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4886 u112 112),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z969,(R (R (R (R Z5718 u43 43) u102 102) u107 107) u112 112),Z969,Z969⟩,⟨Z1873,(R (R Z7450 u28 28) u92 92),Z1873,Z1873⟩,(R (R (R Z3232 u61 61) u64 64) u191 191)⟩,⟨⟨(R u71 Z331 71),Z5206,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1197,(R Z5850 u112 112),Z1197,Z1197⟩,⟨(R u106 Z2166 106),Z7723,(R u106 Z2166 106),(R u106 Z2166 106)⟩,Z3503⟩,⟨⟨(R Z545 u107 107),(R (R Z5388 u43 43) u107 107),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),Z6923,(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,(R u121 Z2551 121),(R (R Z4096 u78 78) u112 112)⟩,⟨⟨(R u71 Z746 71),(R (R (R Z5552 u43 43) u107 107) u112 112),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1700 65),(R (R Z7178 u28 28) u92 92),(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2852,Z4716⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4944 u78 78) u109 109),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1047,(R Z5748 u102 102),Z1047,Z1047⟩,⟨(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R Z7512 u28 28) u92 92),(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R (R Z1950 u46 46) u54 54) u166 166)⟩,Z3321⟩,⟨⟨(R u71 Z363 71),(R (R Z5249 u43 43) u107 107),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1232,Z5872,Z1232,Z1232⟩,⟨(R u106 Z2282 106),(R (R Z7749 u28 28) u92 92),(R u106 Z2282 106),(R u106 Z2282 106)⟩,Z3611⟩,⟨⟨Z579,Z5431,Z579,Z579⟩,⟨Z1563,(R (R Z6982 u28 28) u92 92),Z1563,Z1563⟩,(R u116 Z2642 116),Z4368⟩,⟨⟨Z782,(R (R (R Z5617 u43 43) u107 107) u109 109),Z782,Z782⟩,⟨Z1765,Z7259,Z1765,Z1765⟩,Z2875,(R Z4777 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4835,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u65 Z856 65),Z5648,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1825,(R (R Z7333 u28 28) u92 92),Z1825,Z1825⟩,(R u121 Z2956 121)⟩,⟨⟨Z268,(R (R Z4994 u78 78) u109 109),Z268,Z268⟩,⟨Z1114,(R (R Z5808 u43 43) u107 107),Z1114,Z1114⟩,⟨(R u71 Z2022 71),(R (R Z7592 u28 28) u92 92),(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3385⟩,⟨⟨(R u65 Z431 65),Z5310,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1322,(R (R Z6840 u28 28) u92 92),Z1322,Z1322⟩,⟨(R (R (R Z2450 u107 107) u109 109) u112 112),Z7790,(R (R (R Z2450 u107 107) u109 109) u112 112),(R (R (R Z2450 u107 107) u109 109) u112 112)⟩,Z3692⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R (R Z5479 u43 43) u107 107),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨Z1598,Z7070,Z1598,Z1598⟩,(R u116 (R u84 Z2712 84) 116),(R (R (R Z4592 u43 43) u107 107) u109 109)⟩⟩,⟨⟨⟨Z35,(R (R (R Z4868 u43 43) u107 107) u109 109),Z35,Z35⟩,⟨(R u84 Z905 84),(R Z5685 u109 109),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1855,(R (R Z7413 u28 28) u92 92),Z1855,Z1855⟩,(R u121 Z3055 121)⟩,⟨⟨(R u71 Z318 71),(R (R Z5037 u78 78) u112 112),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1149 7),(R Z5825 u109 109),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2075,(R (R Z7651 u28 28) u92 92),Z2075,Z2075⟩,Z3443⟩,⟨⟨Z496,Z5361,Z496,Z496⟩,⟨(R Z1388 u92 92),Z6875,(R Z1388 u92 92),(R Z1388 u92 92)⟩,(R u57 Z2518 57),Z3992⟩,⟨⟨(R u7 Z716 7),(R (R Z5512 u43 43) u107 107),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R (R Z1655 u92 92) u94 94) u128 128),(R (R Z7130 u28 28) u92 92),(R (R (R Z1655 u92 92) u94 94) u128 128),(R (R (R Z1655 u92 92) u94 94) u128 128)⟩,Z2827,(R (R Z4621 u109 109) u112 112)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4892,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z1002 84),(R (R (R Z5722 u43 43) u102 102) u107 107),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1894,Z7457,Z1894,Z1894⟩,Z3254⟩,⟨⟨(R u7 Z335 7),(R Z5214 u109 109),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1207 u20 20),Z5854,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u110 (R u106 Z2175 106) 110),(R (R Z7735 u28 28) u92 92),(R u110 (R u106 Z2175 106) 110),(R u110 (R u106 Z2175 106) 110)⟩,Z3521⟩,⟨⟨Z550,(R Z5398 u112 112),Z550,Z550⟩,⟨Z1490,Z6937,Z1490,Z1490⟩,(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178),(R (R Z4220 u43 43) u107 107)⟩,⟨⟨Z754,(R (R Z5558 u43 43) u107 107),Z754,Z754⟩,⟨Z1706,Z7209,Z1706,Z1706⟩,Z2856,(R (R (R Z4742 u43 43) u78 78) u107 107)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R (R Z4957 u43 43) u78 78) u107 107),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1062,(R (R (R Z5790 u43 43) u107 107) u109 109),Z1062,Z1062⟩,⟨(R u7 Z1986 7),(R (R Z7525 u28 28) u92 92),(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3326⟩,⟨⟨(R u71 Z367 71),(R Z5267 u102 102),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u57 Z1245 57),(R (R Z6738 u28 28) u92 92),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2310,(R (R Z7754 u28 28) u92 92),Z2310,Z2310⟩,Z3635⟩,⟨⟨Z590,Z5437,Z590,Z590⟩,⟨Z1578,(R (R Z6994 u28 28) u92 92),Z1578,Z1578⟩,(R u116 Z2647 116),Z4408⟩,⟨⟨(R Z805 u78 78),(R (R Z5621 u43 43) u107 107),(R Z805 u78 78),(R Z805 u78 78)⟩,⟨(R Z1787 u43 43),Z7278,(R Z1787 u43 43),(R Z1787 u43 43)⟩,Z2888,(R Z4788 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4840 u43 43) u107 107),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z882,(R (R Z5656 u102 102) u112 112),Z882,Z882⟩,⟨Z1833,(R (R Z7355 u28 28) u92 92),Z1833,Z1833⟩,(R u121 Z2963 121)⟩,⟨⟨Z285,(R (R (R Z5005 u78 78) u102 102) u112 112),Z285,Z285⟩,⟨(R (R Z1127 u94 94) u118 118),(R (R Z5812 u43 43) u107 107),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨Z2033,Z7614,Z2033,Z2033⟩,Z3412⟩,⟨⟨Z452,(R Z5320 u112 112),Z452,Z452⟩,⟨(R (R Z1339 u94 94) u122 122),(R (R Z6844 u28 28) u92 92),(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨Z2459,Z7799,Z2459,Z2459⟩,Z3729⟩,⟨⟨Z657,(R Z5484 u109 109),Z657,Z657⟩,⟨Z1603,Z7077,Z1603,Z1603⟩,(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R Z4598 u43 43) u107 107)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4872 u43 43) u107 107),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z938 u20 20),(R Z5692 u112 112),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1859,Z7428,Z1859,Z1859⟩,Z3071⟩,⟨⟨(R u71 Z322 71),(R Z5042 u78 78),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1167 71),(R Z5835 u109 109),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R Z2080 u102 102) u112 112),(R (R Z7689 u28 28) u92 92),(R (R Z2080 u102 102) u112 112),(R (R Z2080 u102 102) u112 112)⟩,Z3469⟩,⟨⟨(R Z517 u43 43),(R Z5371 u102 102),(R Z517 u43 43),(R Z517 u43 43)⟩,⟨(R Z1392 u92 92),Z6892,(R Z1392 u92 92),(R Z1392 u92 92)⟩,(R u121 Z2535 121),(R (R Z4016 u43 43) u107 107)⟩,⟨⟨(R u7 Z723 7),(R Z5521 u102 102),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u1 Z1663 1),(R (R Z7134 u28 28) u92 92),(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2831,(R Z4644 u109 109)⟩⟩,⟨⟨⟨Z88,Z4899,Z88,Z88⟩,⟨(R u116 (R u84 Z1009 84) 116),(R (R Z5730 u102 102) u109 109),(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨(R (R Z1922 u102 102) u109 109),Z7470,(R (R Z1922 u102 102) u109 109),(R (R Z1922 u102 102) u109 109)⟩,(R (R Z3258 u125 125) u128 128)⟩,⟨⟨(R u7 Z339 7),Z5221,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u84 Z1215 84),Z5859,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2242,(R (R Z7740 u28 28) u92 92),Z2242,Z2242⟩,Z3546⟩,⟨⟨Z557,Z5417,Z557,Z557⟩,⟨(R (R Z1498 u94 94) u125 125),Z6943,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,(R u116 Z2602 116),(R (R Z4278 u43 43) u107 107)⟩,⟨⟨Z770,Z5576,Z770,Z770⟩,⟨(R Z1734 u42 42),(R (R Z7248 u28 28) u92 92),(R Z1734 u42 42),(R Z1734 u42 42)⟩,Z2863,(R Z4749 u78 78)⟩⟩,⟨⟨⟨(R u84 Z187 84),(R Z4979 u78 78),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1074,(R (R (R Z5795 u43 43) u107 107) u109 109),Z1074,Z1074⟩,⟨(R u7 Z1993 7),Z7533,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3353⟩,⟨⟨Z387,(R (R Z5282 u43 43) u107 107),Z387,Z387⟩,⟨(R u121 Z1270 121),(R (R Z6769 u28 28) u92 92),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R Z7759 u28 28) u92 92),(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R (R Z2319 u46 46) u61 61) u173 173)⟩,Z3642⟩,⟨⟨(R Z597 u92 92),Z5451,(R Z597 u92 92),(R Z597 u92 92)⟩,⟨Z1583,(R (R Z6998 u28 28) u92 92),Z1583,Z1583⟩,(R u116 Z2695 116),(R (R Z4435 u43 43) u107 107)⟩,⟨⟨(R Z809 u112 112),(R (R Z5625 u109 109) u112 112),(R Z809 u112 112),(R Z809 u112 112)⟩,⟨Z1792,Z7283,Z1792,Z1792⟩,(R (R (R (R Z2904 u52 52) u54 54) u64 64) u184 184),Z4800⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25932 ok25932)
