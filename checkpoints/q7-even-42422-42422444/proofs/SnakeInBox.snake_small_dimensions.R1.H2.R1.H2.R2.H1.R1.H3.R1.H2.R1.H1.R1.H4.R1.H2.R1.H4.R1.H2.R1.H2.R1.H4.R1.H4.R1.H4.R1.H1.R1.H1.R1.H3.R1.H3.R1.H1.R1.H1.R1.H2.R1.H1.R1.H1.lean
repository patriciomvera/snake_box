import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s31467 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3506553) (lf 114361557975110) (lf 155653)) (node (lf 11476967587) (lf 7896107278036934131756) (lf 11476967587) (lf 11476967587)) (node (lf 13624713411) (lf 136347495596108) (lf 13624713411) (lf 13624713411)) (node (lf 9224444023324234301610) (lf 138001058758704) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 13490135177) (lf 5100748811) (lf 13490135177) (lf 13490135177)) (node (lf 58827831894059) (lf 8486511179185817124916) (lf 58827831894059) (lf 58827831894059)) (node (lf 44535388921869) (lf 8412724221582542372950) (lf 44535388921869) (lf 44535388921869)) (node (lf 2056403) (lf 16846274670) (lf 2056403) (lf 2056403))) (node (node (lf 1204243) (lf 126450682986507) (lf 1204243) (lf 1204243)) (node (lf 11216124835161333678124) (lf 105558217064506) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 103367511405016791359471638) (lf 137997836812296) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3514795) (lf 7453277316283856453644) (lf 3514795) (lf 3514795))) (node (node (lf 101715631349897) (lf 8265006119719660945432) (lf 101715631349897) (lf 101715631349897)) (node (lf 12416639157) (lf 1026926274868314176) (lf 12416639157) (lf 12416639157)) (node (lf 53332690018385) (lf 1130494776270176282) (lf 53332690018385) (lf 53332690018385)) (node (lf 3522869) (lf 84668301492250) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1204359) (lf 83571944095768) (lf 114361960628286) (lf 1204359)) (node (lf 11611185315) (lf 1026915279752036396) (lf 11611185315) (lf 11611185315)) (node (lf 125907571876035) (lf 1080987063388209228) (lf 125907571876035) (lf 125907571876035)) (node (lf 110620845065368920025317422) (lf 138002266783818) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 11611021453) (lf 981890281211904064) (lf 11611021453) (lf 11611021453)) (node (lf 1351106279510458404) (lf 7896071254737473241142) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 16040730831) (lf 8855491117547673960538) (lf 16040730831) (lf 16040730831)) (node (lf 16712130775) (lf 693629114103578632) (lf 16712130775) (lf 16712130775))) (node (node (lf 46732801155093) (lf 1035947770391609434) (lf 46732801155093) (lf 46732801155093)) (node (lf 12953460881) (lf 131948912148538) (lf 12953460881) (lf 12953460881)) (node (lf 48934106505241) (lf 138001058463756) (lf 48934106505241) (lf 48934106505241)) (node (lf 3260687) (lf 8781650055176219508748) (lf 3260687) (lf 3260687))) (node (node (lf 10805797005) (lf 10201169944) (lf 10805797005) (lf 10805797005)) (node (lf 16711622809) (lf 8486511185782886891584) (lf 16711622809) (lf 16711622809)) (node (lf 7181492323) (lf 1130496975696117792) (lf 7181492323) (lf 7181492323)) (node (lf 3178821) (lf 10738139168) (lf 3178821) (lf 3178821)))) (node (node (node (lf 2483134469) (lf 900814492534374444) (lf 720966) (lf 2483134469)) (node (lf 56628540203047) (lf 9150611975841031946284) (lf 56628540203047) (lf 56628540203047)) (node (lf 48933166964805) (lf 1035945568885194836) (lf 48933166964805) (lf 48933166964805)) (node (lf 62129856716849) (lf 1130534361105285182) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1187979) (lf 1117002667811340360) (lf 1187979) (lf 1187979)) (node (lf 8707709976289488486540) (lf 12214435894) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 132505178546321) (lf 131956697071716) (lf 132505178546321) (lf 132505178546321)) (node (lf 2056427) (lf 7674728314962298044424) (lf 2056427) (lf 2056427))) (node (node (lf 84023517546408279848181766) (lf 16107044871) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 819754100241744018) (lf 1053962166686400570) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 6107586635) (lf 1130496974890811412) (lf 6107586635) (lf 6107586635)) (node (lf 3277083) (lf 81369766608916) (lf 3277083) (lf 3277083))) (node (node (lf 2080595991) (lf 8412724187497681911832) (lf 2080595991) (lf 2080595991)) (node (lf 34638576148511) (lf 1117002666804346952) (lf 34638576148511) (lf 34638576148511)) (node (lf 195719848296484) (lf 1130500274499485732) (lf 195719848296484) (lf 195719848296484)) (node (lf 3391829) (lf 11140644902) (lf 3391829) (lf 3391829)))) (node (node (node (lf 73735) (lf 12080021515) (lf 73735) (lf 73735)) (node (lf 11879637129) (lf 7896071253637961613364) (lf 11879637129) (lf 11879637129)) (node (lf 50033081294923) (lf 1053967664244621396) (lf 50033081294923) (lf 50033081294923)) (node (lf 1153054011597390000) (lf 138002265997386) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 3288473609) (lf 131950455947340) (lf 3288473609) (lf 3288473609)) (node (lf 12819243183) (lf 8265123229802647207990) (lf 12819243183) (lf 12819243183)) (node (lf 14698569923) (lf 1130491476527284232) (lf 14698569923) (lf 14698569923)) (node (lf 17248952513) (lf 6125012663782550487052) (lf 17248952513) (lf 17248952513))) (node (node (lf 18143619751945) (lf 9150404799263056248856) (lf 18143619751945) (lf 18143619751945)) (node (lf 65424633159703) (lf 900825484228100160) (lf 65424633159703) (lf 65424633159703)) (node (lf 696397) (lf 1130496975025029142) (lf 696397) (lf 696397)) (node (lf 3195179) (lf 8191210135125922136086) (lf 3195179) (lf 3195179))) (node (node (lf 10805780625) (lf 819749695819005996) (lf 10805780625) (lf 10805780625)) (node (lf 106115691323553) (lf 8634085142770878251080) (lf 106115691323553) (lf 106115691323553)) (node (lf 1108016365720846502) (lf 16443031590) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3391851) (lf 11409227818) (lf 3391851) (lf 3391851))))) (node (node (node (node (lf 286731) (lf 3416479) (lf 111063023157322) (lf 286731)) (node (lf 12013887651) (lf 9150485875051465343020) (lf 12013887651) (lf 12013887651)) (node (lf 15235375299) (lf 1026938369496236108) (lf 15235375299) (lf 15235375299)) (node (lf 15906726117) (lf 1130517867491098672) (lf 15906726117) (lf 15906726117))) (node (node (lf 221195) (lf 119856096297018) (lf 221195) (lf 221195)) (node (lf 90068884532267569981440010) (lf 136351522422836) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 5436465227) (lf 125358687682646) (lf 5436465227) (lf 5436465227)) (node (lf 1728691) (lf 7231790284410349322248) (lf 1728691) (lf 1728691))) (node (node (lf 1812127763) (lf 136347495596043) (lf 1812127763) (lf 1812127763)) (node (lf 11216124835161333661712) (lf 1026926274868150330) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 1108007568553951382) (lf 1130534357481406472) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3211529) (lf 12349177868) (lf 3211529) (lf 3211529))) (node (node (lf 828746454143238280) (lf 9150449835259330035736) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 106115288719513) (lf 1116998268757901376) (lf 106115288719513) (lf 106115288719513)) (node (lf 141302345490641) (lf 1130507970409906202) (lf 141302345490641) (lf 141302345490641)) (node (lf 3522871) (lf 7453250305681208459296) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1335435) (lf 1008889888475185176) (lf 130854635290686) (lf 1335435)) (node (lf 125906229436579) (lf 8265105209906579554348) (lf 125906229436579) (lf 125906229436579)) (node (lf 1026930679425286276) (lf 1117018059967332428) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 132507192090799) (lf 2007224) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 139271) (lf 12886040640) (lf 139271) (lf 139271)) (node (lf 97318390292645) (lf 105565330604086) (lf 97318390292645) (lf 97318390292645)) (node (lf 1071978771065200842) (lf 8486529217773582450784) (lf 1071978771065200842) (lf 1071978771065200842)) (node (lf 16577650871) (lf 87970057289736) (lf 16577650871) (lf 16577650871))) (node (node (lf 12147925139) (lf 1117015861950873696) (lf 12147925139) (lf 12147925139)) (node (lf 8855301943827497320592) (lf 123151745450042) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 53332287332377) (lf 1130517865075179532) (lf 53332287332377) (lf 53332287332377)) (node (lf 3195157) (lf 82473304375316) (lf 3195157) (lf 3195157))) (node (node (lf 10805747853) (lf 1035911484024717336) (lf 10805747853) (lf 10805747853)) (node (lf 1414164371814629418) (lf 125357211287616) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 15369789635) (lf 137999447277600) (lf 15369789635) (lf 15369789635)) (node (lf 3227975) (lf 93469494558756) (lf 3227975) (lf 3227975)))) (node (node (node (lf 9463472261) (lf 1026915282369413164) (lf 13556711498) (lf 9463472261)) (node (lf 88859811120685952352403462) (lf 131952938975276) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 48933166964745) (lf 14362001492) (lf 48933166964745) (lf 48933166964745)) (node (lf 132507192107217) (lf 138001863344196) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1433739) (lf 9328820300) (lf 1433739) (lf 1433739)) (node (lf 3288719403) (lf 1026920777310175286) (lf 3288719403) (lf 3288719403)) (node (lf 1080978823360086160) (lf 128658296356966) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 2056381) (lf 74772696842248) (lf 2056381) (lf 2056381))) (node (node (lf 819738705199775878) (lf 7379472332187444281368) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 169328347856916) (lf 15033172026) (lf 169328347856916) (lf 169328347856916)) (node (lf 122610245066907) (lf 137998641971220) (lf 122610245066907) (lf 122610245066907)) (node (lf 3244321) (lf 6272586621870053474326) (lf 3244321) (lf 3244321))) (node (node (lf 6375596055) (lf 8486529178191163850776) (lf 6375596055) (lf 6375596055)) (node (lf 12886466742) (lf 1026930672914825288) (lf 12886466742) (lf 12886466742)) (node (lf 1099004218327990436) (lf 1130525563267301412) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3277145) (lf 1071947978161979430) (lf 3277145) (lf 3277145)))) (node (node (node (lf 1122439) (lf 100064886882358) (lf 1122439) (lf 1122439)) (node (lf 12416491657) (lf 109963242962996) (lf 12416491657) (lf 12416491657)) (node (lf 99739700883462732043010058) (lf 1080990361923141716) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 679987) (lf 1130534361910591562) (lf 679987) (lf 679987))) (node (node (lf 5436219409) (lf 117653516222471) (lf 5436219409) (lf 5436219409)) (node (lf 16040452267) (lf 8486529194683838267446) (lf 16040452267) (lf 16040452267)) (node (lf 5704933397) (lf 1130500272620437512) (lf 5704933397) (lf 5704933397)) (node (lf 3187075) (lf 7453178237092054122508) (lf 3187075) (lf 3187075))) (node (node (lf 10330573015638421454868) (lf 981868287690752024) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 105015777091763) (lf 109964048269376) (lf 105015777091763) (lf 105015777091763)) (node (lf 12913153249393756454942) (lf 1130511268676403222) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3375405) (lf 114359276273686) (lf 3375405) (lf 3375405))) (node (node (lf 15100813457) (lf 864785690750566444) (lf 15100813457) (lf 15100813457)) (node (lf 141300197630113) (lf 8855473093253559795784) (lf 141300197630113) (lf 141300197630113)) (node (lf 1108016365720846502) (lf 1130500274902138922) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3285391) (lf 855780692129726512) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 548899) (lf 774702701744422923) (lf 1507416) (lf 548899)) (node (lf 55528357404707) (lf 1026915279751970860) (lf 55528357404707) (lf 55528357404707)) (node (lf 55530505150531) (lf 1117010363385823308) (lf 55530505150531) (lf 55530505150531)) (node (lf 15906676909) (lf 16845766704) (lf 15906676909) (lf 15906676909))) (node (node (lf 1269899) (lf 475147) (lf 1269899) (lf 1269899)) (node (lf 1053937981860438154) (lf 963870381587251254) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 5302214727) (lf 9150666042126304673878) (lf 5302214727) (lf 5302214727)) (node (lf 2007221) (lf 6493929528659879837704) (lf 2007221) (lf 2007221))) (node (node (lf 12013707411) (lf 1008923973335646294) (lf 12013707411) (lf 12013707411)) (node (lf 16174686383) (lf 1008916274136809530) (lf 16174686383) (lf 16174686383)) (node (lf 53332287348821) (lf 1130491476795719692) (lf 53332287348821) (lf 53332287348821)) (node (lf 3326217) (lf 76971720097804) (lf 3326217) (lf 3326217))) (node (node (lf 50031738740763) (lf 8265042148516679974936) (lf 50031738740763) (lf 50031738740763)) (node (lf 136901614297241) (lf 8486466149786613104704) (lf 136901614297241) (lf 136901614297241)) (node (lf 140752589668560) (lf 1130517866014703642) (lf 140752589668560) (lf 140752589668560)) (node (lf 3473723) (lf 12349341728) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1597603) (lf 1053925884748972056) (lf 111063828348996) (lf 1597603)) (node (lf 15369412773) (lf 8265123224305089069100) (lf 15369412773) (lf 15369412773)) (node (lf 56630687899719) (lf 1117019159478976588) (lf 56630687899719) (lf 56630687899719)) (node (lf 131407411994799) (lf 138001460543550) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 253963) (lf 109960223162440) (lf 253963) (lf 253963)) (node (lf 130303739125925) (lf 109963377180726) (lf 130303739125925) (lf 130303739125925)) (node (lf 101553310987325458780586000) (lf 128657893703776) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 25233924214) (lf 882806691161735176) (lf 25233924214) (lf 25233924214))) (node (node (lf 810731505810817156) (lf 15301927012) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 3959873587) (lf 136347495596090) (lf 3959873587) (lf 3959873587)) (node (lf 66526963769417) (lf 16845471756) (lf 66526963769417) (lf 66526963769417)) (node (lf 3211543) (lf 91269397528596) (lf 3211543) (lf 3211543))) (node (node (lf 103364831690900) (lf 10201235480) (lf 103364831690900) (lf 103364831690900)) (node (lf 12953559213) (lf 128655746220096) (lf 12953559213) (lf 12953559213)) (node (lf 15504007331) (lf 1130525562998865952) (lf 15504007331) (lf 15504007331)) (node (lf 3162443) (lf 12349374500) (lf 3162443) (lf 3162443)))) (node (node (node (lf 10000375941) (lf 11543863340) (lf 15972810840) (lf 10000375941)) (node (lf 15503581351) (lf 8633895980591412068404) (lf 15503581351) (lf 15503581351)) (node (lf 48933703852041) (lf 14630469716) (lf 48933703852041) (lf 48933703852041)) (node (lf 132507191877809) (lf 138002668585030) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1695919) (lf 123154362794060) (lf 1695919) (lf 1695919)) (node (lf 3154468903) (lf 1116992771199762486) (lf 3154468903) (lf 3154468903)) (node (lf 1728595) (lf 136355146301546) (lf 1728595) (lf 1728595)) (node (lf 2007277) (lf 114358336749576) (lf 2007277) (lf 2007277))) (node (node (lf 963870385950048390) (lf 9150359763266782461976) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 101716973625493) (lf 15301640250) (lf 101716973625493) (lf 101716973625493)) (node (lf 1126021967331868826) (lf 16442884116) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3260709) (lf 91269531746326) (lf 3260709) (lf 3260709))) (node (node (lf 35736342700049) (lf 126454038577176) (lf 35736342700049) (lf 35736342700049)) (node (lf 1581121) (lf 13422461000) (lf 1581121) (lf 1581121)) (node (lf 65428391780391) (lf 1130500274633703462) (lf 65428391780391) (lf 65428391780391)) (node (lf 3514795) (lf 855785095679164458) (lf 3514795) (lf 3514795)))) (node (node (node (lf 9739988966106397196292) (lf 100064886947894) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 96768164659336) (lf 1116991671688069172) (lf 96768164659336) (lf 96768164659336)) (node (lf 129207314768067) (lf 1117021358502264916) (lf 129207314768067) (lf 129207314768067)) (node (lf 2007267) (lf 16846028880) (lf 2007267) (lf 2007267))) (node (node (lf 14026940557) (lf 119856096297044) (lf 14026940557) (lf 14026940557)) (node (lf 8781505959783715651750) (lf 125356540198966) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 5704818709) (lf 1103489669972656136) (lf 5704818709) (lf 5704818709)) (node (lf 3252619) (lf 90169349013516) (lf 3252619) (lf 3252619))) (node (node (lf 84122774184073) (lf 1053925882802421784) (lf 84122774184073) (lf 84122774184073)) (node (lf 105015642742935) (lf 1026926274868248640) (lf 105015642742935) (lf 105015642742935)) (node (lf 123710025162959) (lf 134700241453078) (lf 123710025162959) (lf 123710025162959)) (node (lf 3211569) (lf 122055857782806) (lf 3211569) (lf 3211569))) (node (node (lf 123708011454609) (lf 1035922479140782124) (lf 123708011454609) (lf 123708011454609)) (node (lf 9445602264933595480224) (lf 131954818023496) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 1630363545429098538) (lf 138000118366250) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3359091) (lf 936845485422542896) (lf 3359091) (lf 3359091))))) (node (node (node (node (lf 1204357) (lf 900803497418096664) (lf 107764890763326) (lf 1204357)) (node (lf 10773132750418740527108) (lf 11543347244) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 55531042054213) (lf 1053962166686400588) (lf 55531042054213) (lf 55531042054213)) (node (lf 62129856929871) (lf 138001461477438) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 9887652990688889487364) (lf 105562176651328) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 26941055131685) (lf 12214288438) (lf 26941055131685) (lf 26941055131685)) (node (lf 7449731143) (lf 123159932829786) (lf 7449731143) (lf 7449731143)) (node (lf 8121147447) (lf 675614715594063880) (lf 8121147447) (lf 8121147447))) (node (node (lf 14161240211) (lf 1117010364392734806) (lf 14161240211) (lf 14161240211)) (node (lf 16174686381) (lf 119852807847994) (lf 16174686381) (lf 16174686381)) (node (lf 53332287348809) (lf 1103475376589717516) (lf 53332287348809) (lf 53332287348809)) (node (lf 3293453) (lf 909804096448970764) (lf 3293453) (lf 3293453))) (node (node (lf 85232590957989897410068490) (lf 1026904284635693080) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12416622745) (lf 8265123235300205346880) (lf 12416622745) (lf 12416622745)) (node (lf 140752589553824) (lf 16845586458) (lf 140752589553824) (lf 140752589553824)) (node (lf 3408193) (lf 10737991712) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1409359877) (lf 10201686040) (lf 130855037943876) (lf 1409359877)) (node (lf 125906229436549) (lf 9150593961442522431532) (lf 125906229436549) (lf 125906229436549)) (node (lf 98531217821735768226848774) (lf 16107044940) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1080995317913600174) (lf 1130525565012131902) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 385055) (lf 1008916276754251848) (lf 385055) (lf 385055)) (node (lf 130303739076749) (lf 1026920777310109750) (lf 130303739076749) (lf 130303739076749)) (node (lf 132505178595529) (lf 126459138850916) (lf 132505178595529) (lf 132505178595529)) (node (lf 1153058410315284664) (lf 12349145096) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 47832447000599) (lf 15435874315) (lf 47832447000599) (lf 47832447000599)) (node (lf 12148170915) (lf 1080981565829988410) (lf 12148170915) (lf 12148170915)) (node (lf 103971162662587912732344344) (lf 1103469879568367636) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 3326231) (lf 104463537258516) (lf 3326231) (lf 3326231))) (node (node (lf 2214846491) (lf 8855401009271242670104) (lf 2214846491) (lf 2214846491)) (node (lf 1548461) (lf 963880277192048712) (lf 1548461) (lf 1548461)) (node (lf 1876069) (lf 1130494776941264932) (lf 1876069) (lf 1876069)) (node (lf 3244369) (lf 855775194571587622) (lf 3244369) (lf 3244369)))) (node (node (node (lf 13221666949) (lf 98961684070411) (lf 13221666949) (lf 13221666949)) (node (lf 11879637157) (lf 98961684119604) (lf 11879637157) (lf 11879637157)) (node (lf 114362699776136) (lf 1080987063388209236) (lf 114362699776136) (lf 114362699776136)) (node (lf 1153054011731837104) (lf 2007110) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 2214731789) (lf 126452897726540) (lf 2214731789) (lf 2214731789)) (node (lf 7449468967) (lf 8486466144289054965814) (lf 7449468967) (lf 7449468967)) (node (lf 102157552558725185994768402) (lf 1103464381204840456) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 17249018097) (lf 6124994649384040972300) (lf 17249018097) (lf 17249018097))) (node (node (lf 48929945346069) (lf 819738700165857304) (lf 48929945346069) (lf 48929945346069)) (node (lf 9002857885867424645268) (lf 1080992560946430010) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 745557) (lf 1103469879702585366) (lf 745557) (lf 745557)) (node (lf 3227943) (lf 101165136805910) (lf 3227943) (lf 3227943))) (node (node (lf 10625756967207516225560) (lf 136349643374616) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 175926222913568) (lf 8855401035659521736776) (lf 175926222913568) (lf 175926222913568)) (node (lf 13208400238163494748198) (lf 1130514568285077542) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3506533) (lf 7453367404769078444074) (lf 3506533) (lf 3506533)))) (node (node (node (lf 9740205143287027277830) (lf 12214255623) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 1400875) (lf 1053941275965423668) (lf 1400875) (lf 1400875)) (node (lf 1053962173196812426) (lf 16643981396) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 2023651) (lf 16443490398) (lf 2023651) (lf 2023651))) (node (node (lf 11879587985) (lf 123154631229524) (lf 11879587985) (lf 11879587985)) (node (lf 62126769446957) (lf 128655075131446) (lf 62126769446957) (lf 62126769446957)) (node (lf 52232775720983) (lf 1130514566271811592) (lf 52232775720983) (lf 52232775720983)) (node (lf 3326211) (lf 765688907164893196) (lf 3326211) (lf 3326211))) (node (node (lf 101715094462601) (lf 864774696439644184) (lf 101715094462601) (lf 101715094462601)) (node (lf 9076626847213796245654) (lf 12885524544) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 123160269340878) (lf 16845553686) (lf 123160269340878) (lf 123160269340878)) (node (lf 3375413) (lf 765696604954247194) (lf 3375413) (lf 3375413))) (node (node (lf 2885984291) (lf 864785692092792876) (lf 2885984291) (lf 2885984291)) (node (lf 4765294659) (lf 125351037141068) (lf 4765294659) (lf 4765294659)) (node (lf 131407411962027) (lf 1130525563669954602) (lf 131407411962027) (lf 131407411962027)) (node (lf 3408249) (lf 104465953390654) (lf 3408249) (lf 3408249)))))) (node (node (node (node (node (lf 286725) (lf 3539321) (lf 12348751942) (lf 286725)) (node (lf 12013838499) (lf 8265042159511796252716) (lf 12013838499) (lf 12013838499)) (node (lf 14161584323) (lf 688204) (lf 14161584323) (lf 14161584323)) (node (lf 9224435015574619766954) (lf 1130507971886301232) (lf 9224435015574619766954) (lf 9224435015574619766954))) (node (node (lf 7379382255801213173892) (lf 5637619723) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 58827831861283) (lf 125356405981236) (lf 58827831861283) (lf 58827831861283)) (node (lf 5167996997) (lf 8855446079352376918102) (lf 5167996997) (lf 5167996997)) (node (lf 2056371) (lf 630578719320277000) (lf 2056371) (lf 2056371))) (node (node (lf 1543675923) (lf 128649974677515) (lf 1543675923) (lf 1543675923)) (node (lf 11216124826914795126800) (lf 105558753935418) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 135804653068439) (lf 1130525561388253192) (lf 135804653068439) (lf 135804653068439)) (node (lf 3547567) (lf 96766418878476) (lf 3547567) (lf 3547567))) (node (node (lf 6789122479188201341064) (lf 8412580072309605793816) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 101717107974297) (lf 1035933474257272896) (lf 101717107974297) (lf 101717107974297)) (node (lf 53332690018337) (lf 1130496975293464602) (lf 53332690018337) (lf 53332690018337)) (node (lf 3359031) (lf 10335485978) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1335431) (lf 83568521052171) (lf 999903577189843006) (lf 1335431)) (node (lf 12148056227) (lf 1080958476085788716) (lf 12148056227) (lf 12148056227)) (node (lf 125907571875973) (lf 1117015860944044108) (lf 125907571875973) (lf 125907571875973)) (node (lf 13503521126143666798638) (lf 138002669437008) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 11610988677) (lf 1008911878976176192) (lf 11610988677) (lf 11610988677)) (node (lf 1351106279510458380) (lf 8412580088802280210486) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 14966972619) (lf 128657491050586) (lf 14966972619) (lf 14966972619)) (node (lf 16712130743) (lf 828750301493461000) (lf 16712130743) (lf 16712130743))) (node (node (lf 10182836929063844724740) (lf 1053962168901124186) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 16174817457) (lf 622650) (lf 16174817457) (lf 16174817457)) (node (lf 66526426882073) (lf 1130507969470382092) (lf 66526426882073) (lf 66526426882073)) (node (lf 3293455) (lf 130851279847436) (lf 3293455) (lf 3293455))) (node (node (lf 12684894363) (lf 963853888913047576) (lf 12684894363) (lf 12684894363)) (node (lf 9150449853405433594008) (lf 8855446067257749012544) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 7181459523) (lf 1130500274231050272) (lf 7181459523) (lf 7181459523)) (node (lf 3195205) (lf 1071944679627096096) (lf 3195205) (lf 3195205)))) (node (node (node (lf 2483200005) (lf 94567060308012) (lf 14898937926) (lf 2483200005)) (node (lf 10846928735012479320070) (lf 125355869110316) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 40136939708425) (lf 1053959967663112276) (lf 40136939708425) (lf 40136939708425)) (node (lf 202317723713616) (lf 134703328313412) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 1187975) (lf 13422878792) (lf 1187975) (lf 1187975)) (node (lf 8707709974640019669132) (lf 963870381587464246) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 132506252353681) (lf 136354743648356) (lf 132506252353681) (lf 132506252353681)) (node (lf 2056411) (lf 882780299661443080) (lf 2056411) (lf 2056411))) (node (node (lf 84023517546408279781031942) (lf 16644104312) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1482805) (lf 14630469690) (lf 1482805) (lf 1482805)) (node (lf 6107586587) (lf 1130500273425743892) (lf 6107586587) (lf 6107586587)) (node (lf 3293467) (lf 9932685332) (lf 3293467) (lf 3293467))) (node (node (lf 4228112411) (lf 8486511163792654336024) (lf 4228112411) (lf 4228112411)) (node (lf 96111964126363120197550110) (lf 13422395464) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 125909316706469) (lf 138001058660388) (lf 125909316706469) (lf 125909316706469)) (node (lf 3490133) (lf 114360350015526) (lf 3490133) (lf 3490133)))) (node (node (node (lf 188423) (lf 900819990092513334) (lf 188423) (lf 188423)) (node (lf 12416508041) (lf 8486367063997741006900) (lf 12416508041) (lf 12416508041)) (node (lf 58829979623499) (lf 1080989262411497556) (lf 58829979623499) (lf 58829979623499)) (node (lf 974947) (lf 1130525565817438282) (lf 974947) (lf 974947))) (node (node (lf 5435957257) (lf 136348502523980) (lf 5435957257) (lf 5435957257)) (node (lf 16040468655) (lf 8486484158687564480566) (lf 16040468655) (lf 16040468655)) (node (lf 14698569875) (lf 1130493675550572552) (lf 14698569875) (lf 14698569875)) (node (lf 17248821441) (lf 6272586616372495335436) (lf 17248821441) (lf 17248821441))) (node (node (lf 48930482233365) (lf 100065759117336) (lf 48930482233365) (lf 48930482233365)) (node (lf 11437512784544503578662) (lf 7896107289032050409536) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1826911) (lf 1130500273559961622) (lf 1826911) (lf 1826911)) (node (lf 3244331) (lf 104463671476246) (lf 3244331) (lf 3244331))) (node (node (lf 12953329817) (lf 8043600165833586163756) (lf 12953329817) (lf 12953329817)) (node (lf 106115557171361) (lf 9150593976835685220424) (lf 106115557171361) (lf 106115557171361)) (node (lf 130857387704486) (lf 16845684774) (lf 130857387704486) (lf 130857387704486)) (node (lf 3441003) (lf 130853293113386) (lf 3441003) (lf 3441003))))) (node (node (node (node (lf 548875) (lf 3383707) (lf 13557497930) (lf 548875)) (node (lf 15235113123) (lf 94563637755948) (lf 15235113123) (lf 15235113123)) (node (lf 1017928978064244931) (lf 1035945568885194828) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 15906726061) (lf 138000521166896) (lf 15906726061) (lf 15906726061))) (node (node (lf 352267) (lf 123154631229498) (lf 352267) (lf 352267)) (node (lf 129204361732267) (lf 864791188308705334) (lf 129204361732267) (lf 129204361732267)) (node (lf 5436465223) (lf 9150621006130030886998) (lf 5436465223) (lf 5436465223)) (node (lf 9224480056518695862450) (lf 666607516339306504) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 5570224147) (lf 136348770959444) (lf 5570224147) (lf 5570224147)) (node (lf 11879702701) (lf 1053947873035026490) (lf 11879702701) (lf 11879702701)) (node (lf 135254360342678) (lf 1130484879725854732) (lf 135254360342678) (lf 135254360342678)) (node (lf 3227913) (lf 7453340366678639755276) (lf 3227913) (lf 3227913))) (node (node (lf 828750302635278472) (lf 105563317338136) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 136902151184567) (lf 12885590080) (lf 136902151184567) (lf 136902151184567)) (node (lf 123710025113761) (lf 1130511268944838682) (lf 123710025113761) (lf 123710025113761)) (node (lf 3359035) (lf 792721501253402656) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1597579) (lf 1026904286984699928) (lf 936856480001867844) (lf 1597579)) (node (lf 12148121765) (lf 8855401020266358947884) (lf 12148121765) (lf 12148121765)) (node (lf 1026930679425286276) (lf 15301640268) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 132507192058063) (lf 2056376) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 253969) (lf 109960223096904) (lf 253969) (lf 253969)) (node (lf 97318390292621) (lf 900819986669961270) (lf 97318390292621) (lf 97318390292621)) (node (lf 1712209) (lf 125359358771296) (lf 1712209) (lf 1712209)) (node (lf 1117028512710705334) (lf 747672310840082440) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 10268876933) (lf 1117015862219309152) (lf 10268876933) (lf 10268876933)) (node (lf 1466419) (lf 125351037141050) (lf 1466419) (lf 1466419)) (node (lf 66526426865737) (lf 137998105247756) (lf 66526426865737) (lf 66526426865737)) (node (lf 3227925) (lf 828750302298767380) (lf 3227925) (lf 3227925))) (node (node (lf 12684894357) (lf 1053925882802634776) (lf 12684894357) (lf 12684894357)) (node (lf 1414164371814629402) (lf 8634112159970596012096) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 15369789603) (lf 1130514567882424352) (lf 15369789603) (lf 15369789603)) (node (lf 3260743) (lf 96768029491236) (lf 3260743) (lf 3260743)))) (node (node (node (lf 10000343173) (lf 1053936877918584843) (lf 13959364688) (lf 10000343173)) (node (lf 12282290339) (lf 136350985551916) (lf 12282290339) (lf 12282290339)) (node (lf 48933703852101) (lf 1026940568519524436) (lf 48933703852101) (lf 48933703852101)) (node (lf 132507192107185) (lf 16443277380) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1695883) (lf 117656804573260) (lf 1695883) (lf 1695883)) (node (lf 3288719399) (lf 1035927976699134006) (lf 3288719399) (lf 3288719399)) (node (lf 1080987069898670224) (lf 131956831289446) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 2105589) (lf 999873890375745544) (lf 2105589) (lf 2105589))) (node (node (lf 963853893275631750) (lf 774702704428941336) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 169328347742228) (lf 1053967664244621370) (lf 169328347742228) (lf 169328347742228)) (node (lf 122610245001371) (lf 1130514567077117972) (lf 122610245001371) (lf 122610245001371)) (node (lf 3277089) (lf 828750302432985110) (lf 3277089) (lf 3277089))) (node (node (lf 6375858207) (lf 125354526933016) (lf 6375858207) (lf 6375858207)) (node (lf 12886466734) (lf 1053952271081701448) (lf 12886466734) (lf 12886466734)) (node (lf 9003074083391570215076) (lf 16443015204) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3277151) (lf 130853024677926) (lf 3277151) (lf 3277151)))) (node (node (node (lf 1237127) (lf 100061195714567) (lf 1237127) (lf 1237127)) (node (lf 12416589961) (lf 98961684267060) (lf 12416589961) (lf 12416589961)) (node (lf 99740291233317385788735498) (lf 1117019159478976596) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1666396739890462770) (lf 138002668650576) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 9731940489) (lf 117656804573268) (lf 9731940489) (lf 9731940489)) (node (lf 12819226791) (lf 8634103147273783115830) (lf 12819226791) (lf 12819226791)) (node (lf 5973385285) (lf 134702523547656) (lf 5973385285) (lf 5973385285)) (node (lf 3195139) (lf 693631314334793740) (lf 3195139) (lf 3195139))) (node (node (lf 10330573011789929414664) (lf 1008889885857628184) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 105015777091751) (lf 105558754033728) (lf 105015777091751) (lf 105015777091751)) (node (lf 12913148743045081579550) (lf 137998776188950) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3391789) (lf 999881586957287446) (lf 3391789) (lf 3391789))) (node (node (lf 15101075617) (lf 94563100737580) (lf 15101075617) (lf 15101075617)) (node (lf 7121298999747529801888) (lf 126457259802696) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 1925227) (lf 138001058709546) (lf 1925227) (lf 1925227)) (node (lf 3309935) (lf 104465416306736) (lf 3309935) (lf 3309935))))) (node (node (node (node (lf 77978150488493595035746308) (lf 819738704125280280) (lf 130854232637528) (lf 77978150488493595035746308)) (node (lf 55528894275619) (lf 1035922479140929580) (lf 55528894275619) (lf 55528894275619)) (node (lf 55531042021443) (lf 14362001484) (lf 55531042021443) (lf 55531042021443)) (node (lf 1080994218402152620) (lf 1103512762401538096) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 1400971) (lf 1138746) (lf 1400971) (lf 1400971)) (node (lf 1053936882281627786) (lf 981884780365168694) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 6375989323) (lf 131955757547606) (lf 6375989323) (lf 6375989323)) (node (lf 2023543) (lf 828744803935240200) (lf 2023543) (lf 2023543))) (node (node (lf 14161191059) (lf 1008923970718318603) (lf 14161191059) (lf 14161191059)) (node (lf 132504104607919) (lf 13422362682) (lf 132504104607919) (lf 132504104607919)) (node (lf 48934106603593) (lf 1103472078054785036) (lf 48934106603593) (lf 48934106603593)) (node (lf 3178765) (lf 999876089399001100) (lf 3178765) (lf 3178765))) (node (node (lf 10404224882845061103626) (lf 9150485864056349065240) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 12953526453) (lf 8855401031261475225664) (lf 12953526453) (lf 12953526453)) (node (lf 123709957996704) (lf 137999044771866) (lf 123709957996704) (lf 123709957996704)) (node (lf 3211583) (lf 855771896036704288) (lf 3211583) (lf 3211583)))) (node (node (node (lf 7158066364012550996100) (lf 1080947480969019403) (lf 936856480538820676) (lf 7158066364012550996100)) (node (lf 15369281669) (lf 119858310889516) (lf 15369281669) (lf 15369281669)) (node (lf 56630687948871) (lf 15435874380) (lf 56630687948871) (lf 56630687948871)) (node (lf 1080995317913796814) (lf 1130514569895690302) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 385035) (lf 109956800512011) (lf 385035) (lf 385035)) (node (lf 130303739125901) (lf 100061195894838) (lf 130303739125901) (lf 130303739125901)) (node (lf 101553901283135817486237712) (lf 131956428636256) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 206716307161176) (lf 101164197134344) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 1237015) (lf 1053968763756265483) (lf 1237015) (lf 1237015)) (node (lf 3691405347) (lf 688186) (lf 3691405347) (lf 3691405347)) (node (lf 53332287234073) (lf 1130534357749841932) (lf 53332287234073) (lf 53332287234073)) (node (lf 3227927) (lf 7453250299084138692628) (lf 3227927) (lf 3227927))) (node (node (lf 103364831690892) (lf 8265105198911463276568) (lf 103364831690892) (lf 103364831690892)) (node (lf 1581245) (lf 131954281152576) (lf 1581245) (lf 1581245)) (node (lf 15772442819) (lf 16442982432) (lf 15772442819) (lf 15772442819)) (node (lf 3195211) (lf 104464611000356) (lf 3195211) (lf 3195211)))) (node (node (node (lf 11074117765) (lf 900818890580885556) (lf 11074117765) (lf 11074117765)) (node (lf 15503646887) (lf 9150404814656219037748) (lf 15503646887) (lf 15503646887)) (node (lf 114912455598217) (lf 1026943867054456916) (lf 114912455598217) (lf 114912455598217)) (node (lf 132507057660081) (lf 16442392646) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 927837190414745734) (lf 123154631229516) (lf 927837190414745734) (lf 927837190414745734)) (node (lf 4228243499) (lf 12214501430) (lf 4228243499) (lf 4228243499)) (node (lf 5839167571) (lf 136355548954736) (lf 5839167571) (lf 5839167571)) (node (lf 2007229) (lf 999873890375893000) (lf 2007229) (lf 2007229))) (node (node (lf 1253401) (lf 94568200896536) (lf 1253401) (lf 1253401)) (node (lf 9002857885867424759972) (lf 1053968763756265530) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1126021967331803290) (lf 16845537300) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3309861) (lf 8191120063133374562326) (lf 3309861) (lf 3309861))) (node (node (lf 53330676293657) (lf 128653061865496) (lf 53330676293657) (lf 53330676293657)) (node (lf 35738356162593) (lf 8265105225299742343240) (lf 35738356162593) (lf 35738356162593)) (node (lf 61029808136231) (lf 138001058676774) (lf 61029808136231) (lf 61029808136231)) (node (lf 3391845) (lf 101166478983210) (lf 3391845) (lf 3391845)))) (node (node (node (lf 79791760533807327459983364) (lf 981884783653765174) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 101166211170440) (lf 12080218164) (lf 101166211170440) (lf 101166211170440)) (node (lf 981897982089117834) (lf 15704342612) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 2007251) (lf 1130534362313244752) (lf 2007251) (lf 2007251))) (node (node (lf 10805715081) (lf 123151745449991) (lf 10805715081) (lf 10805715081)) (node (lf 1450033) (lf 8634112154473037873206) (lf 1450033) (lf 1450033)) (node (lf 12544182333624451366932) (lf 1130511267736879112) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 3260675) (lf 7453232280287582666764) (lf 3260675) (lf 3260675))) (node (node (lf 101715094462613) (lf 1080947480969297944) (lf 101715094462613) (lf 101715094462613)) (node (lf 7010591510958326464662) (lf 1035933474257207360) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 122610245099727) (lf 137998776336406) (lf 122610245099727) (lf 122610245099727)) (node (lf 3244337) (lf 130851950936086) (lf 3244337) (lf 3244337))) (node (node (lf 1008911880453030032) (lf 1053936877918699564) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 9445602264933327044768) (lf 136352864600136) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 1630361895557480490) (lf 1130514568553513002) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3391859) (lf 11811881008) (lf 3391859) (lf 3391859))))) (node (node (node (node (lf 1335429) (lf 83567984181255) (lf 104459510792254) (lf 1335429)) (node (lf 10773348927599370608674) (lf 963864884029325356) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 55531042086981) (lf 1117012562409111628) (lf 55531042086981) (lf 55531042086981)) (node (lf 62129856929839) (lf 16443179078) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 9887797105876965343236) (lf 105558753935371) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 26941055131661) (lf 7379562420672666271798) (lf 26941055131661) (lf 26941055131661)) (node (lf 7449862223) (lf 8634112174264247173210) (lf 7449862223) (lf 7449862223)) (node (lf 7986798679) (lf 675614716802023432) (lf 7986798679) (lf 7986798679))) (node (node (lf 1220629) (lf 14362402902) (lf 1220629) (lf 1220629)) (node (lf 106114751766673) (lf 125351037075514) (lf 106114751766673) (lf 106114751766673)) (node (lf 66526963769431) (lf 1130496974353940492) (lf 66526963769431) (lf 66526963769431)) (node (lf 3162383) (lf 8191264172823892541452) (lf 3162383) (lf 3162383))) (node (node (lf 14698111123) (lf 1035911484024651800) (lf 14698111123) (lf 14698111123)) (node (lf 16711622837) (lf 8855419045659984740416) (lf 16711622837) (lf 16711622837)) (node (lf 6913040483) (lf 1130534358689366042) (lf 6913040483) (lf 6913040483)) (node (lf 3440961) (lf 909815091565248544) (lf 3440961) (lf 3440961)))) (node (node (node (lf 2483101701) (lf 810742500255236140) (lf 13556596806) (lf 2483101701)) (node (lf 8412526040113556504708) (lf 123156845821996) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 98531217821735768159698950) (lf 16643981388) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1080995317645164718) (lf 16443228222) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 647199) (lf 1026930675263766600) (lf 647199) (lf 647199)) (node (lf 6936768500368374268044) (lf 1035927976699068470) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 132506252353743) (lf 8855491123045232099428) (lf 132506252353743) (lf 132506252353743)) (node (lf 1153058410315284664) (lf 855758701897170952) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 84022336846697872777953286) (lf 1117021359777448042) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12148170899) (lf 14362001466) (lf 12148170899) (lf 12148170899)) (node (lf 1794139) (lf 1130491477332590612) (lf 1794139) (lf 1794139)) (node (lf 3408153) (lf 882786895523250196) (lf 3408153) (lf 3408153))) (node (node (lf 2214846487) (lf 9150548914451132366872) (lf 2214846487) (lf 2214846487)) (node (lf 1564735) (lf 1008916274136842312) (lf 1564735) (lf 1564735)) (node (lf 195719848542276) (lf 1103475378200330276) (lf 195719848542276) (lf 195719848542276)) (node (lf 3342673) (lf 104464745218086) (lf 3342673) (lf 3342673)))) (node (node (node (lf 13221798021) (lf 963869285364187188) (lf 13221798021) (lf 13221798021)) (node (lf 12416508069) (lf 12080070708) (lf 12416508069) (lf 12416508069)) (node (lf 13490487432) (lf 1117015860944044116) (lf 13490487432) (lf 13490487432)) (node (lf 1085498367919390896) (lf 2056262) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 3288473613) (lf 126450682920971) (lf 3288473613) (lf 3288473613)) (node (lf 7449600047) (lf 8855401025763917086774) (lf 7449600047) (lf 7449600047)) (node (lf 14698602707) (lf 1130485978969063432) (lf 14698602707) (lf 14698602707)) (node (lf 17249018081) (lf 6272568601973985820684) (lf 17249018081) (lf 17249018081))) (node (node (lf 18143619768329) (lf 819738700702728216) (lf 18143619768329) (lf 18143619768329)) (node (lf 1499191) (lf 15704342586) (lf 1499191) (lf 1499191)) (node (lf 745549) (lf 1130491477466808342) (lf 745549) (lf 745549)) (node (lf 3260711) (lf 12349259798) (lf 3260711) (lf 3260711))) (node (node (lf 10625756967207516225552) (lf 810742496564248620) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 106115691421881) (lf 9150548940839411433544) (lf 106115691421881) (lf 106115691421881)) (node (lf 131407143526567) (lf 1130517866820010022) (lf 131407143526567) (lf 131407143526567)) (node (lf 3539301) (lf 882798991359115306) (lf 3539301) (lf 3539301)))) (node (node (node (lf 10268778629) (lf 12214919222) (lf 10268778629) (lf 10268778629)) (node (lf 32438747504683) (lf 1116991671688134708) (lf 32438747504683) (lf 32438747504683)) (node (lf 8634058124478159274122) (lf 8265123247394833252438) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 2023635) (lf 16846143582) (lf 2023635) (lf 2023635))) (node (node (lf 14027071633) (lf 125353386082388) (lf 14027071633) (lf 14027071633)) (node (lf 62125695672337) (lf 131953610063926) (lf 62125695672337) (lf 62125695672337)) (node (lf 48934106488855) (lf 1103496267042521096) (lf 48934106488855) (lf 48934106488855)) (node (lf 3350935) (lf 7453250294686092181516) (lf 3350935) (lf 3350935))) (node (node (lf 88520954912905) (lf 864774696976515096) (lf 88520954912905) (lf 88520954912905)) (node (lf 9076653869361651826838) (lf 963875879145603136) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 122610177982670) (lf 1130534358420930582) (lf 122610177982670) (lf 122610177982670)) (node (lf 3391797) (lf 8781415875692177211418) (lf 3391797) (lf 3391797))) (node (node (lf 2886000675) (lf 7896071249239915102252) (lf 2886000675) (lf 2886000675)) (node (lf 5033730115) (lf 126450682986572) (lf 5033730115) (lf 5033730115)) (node (lf 131407411765419) (lf 16443064362) (lf 131407411765419) (lf 131407411765419)) (node (lf 3424633) (lf 999903583229689918) (lf 3424633) (lf 3424633)))))) (node (node (node (node (node (lf 548869) (lf 3187075) (lf 1507398) (lf 548869)) (node (lf 15235063971) (lf 8486403088396713525292) (lf 15235063971) (lf 15235063971)) (node (lf 15235326147) (lf 981902372551442508) (lf 15235326147) (lf 15235326147)) (node (lf 9224444022773874507946) (lf 138000521019440) (lf 9224444022773874507946) (lf 9224444022773874507946))) (node (node (lf 1138699) (lf 9328820282) (lf 1138699) (lf 1138699)) (node (lf 90067113590792198824411146) (lf 128654940913716) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 5436448837) (lf 9150593984532266614870) (lf 5436448837) (lf 5436448837)) (node (lf 1859795) (lf 828743704423596040) (lf 1859795) (lf 1859795))) (node (node (lf 1812111379) (lf 131950455947348) (lf 1812111379) (lf 1812111379)) (node (lf 91882494649641645491191824) (lf 963875879145439290) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 135254830145746) (lf 16442785800) (lf 135254830145746) (lf 135254830145746)) (node (lf 3383707) (lf 855785093665898508) (lf 3383707) (lf 3383707))) (node (node (lf 720660063086346376) (lf 8486367048604578218008) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 136901614297269) (lf 1053947873035190336) (lf 136901614297269) (lf 136901614297269)) (node (lf 53332689952801) (lf 1130500273828397082) (lf 53332689952801) (lf 53332689952801)) (node (lf 3408183) (lf 747685504979615776) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1597575) (lf 83572212531224) (lf 12751405118) (lf 1597575)) (node (lf 15369281699) (lf 1116987273641623596) (lf 15369281699) (lf 15369281699)) (node (lf 125357748953282) (lf 15033172044) (lf 125357748953282) (lf 125357748953282)) (node (lf 132507192090855) (lf 16845832280) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 774698310208405636) (lf 1116998270033264704) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1351104630041640972) (lf 8486367065097252634678) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 16040714443) (lf 131956025983066) (lf 16040714443) (lf 16040714443)) (node (lf 16577781975) (lf 720650711867850760) (lf 16577781975) (lf 16577781975))) (node (node (lf 10182981044251920580612) (lf 14630838362) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 16174686353) (lf 117653516222522) (lf 16174686353) (lf 16174686353)) (node (lf 53332287332425) (lf 137998105100300) (lf 53332287332425) (lf 53332287332425)) (node (lf 3326223) (lf 828744804740546580) (lf 3326223) (lf 3326223))) (node (node (lf 10403094669) (lf 1008889885857841176) (lf 10403094669) (lf 10403094669)) (node (lf 34638576115755) (lf 9150593972437638709312) (lf 34638576115755) (lf 34638576115755)) (node (lf 15504023779) (lf 138001058627616) (lf 15504023779) (lf 15504023779)) (node (lf 3162439) (lf 130852622024736) (lf 3162439) (lf 3162439)))) (node (node (node (lf 4630683653) (lf 94567060373548) (lf 15972810822) (lf 4630683653)) (node (lf 10847144907794593103878) (lf 126455380754476) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 48933703852103) (lf 1080981565829988436) (lf 48933703852103) (lf 48933703852103)) (node (lf 202317723713584) (lf 138001863196740) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 1433745) (lf 9060384844) (lf 1433745) (lf 1433745)) (node (lf 8707709976289488437388) (lf 981884780365381686) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1080987069898670280) (lf 8855491124144743727206) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 2105595) (lf 107761266884616) (lf 2105595) (lf 2105595))) (node (node (lf 118209782161559) (lf 774702702684110872) (lf 118209782161559) (lf 118209782161559)) (node (lf 29140480991253) (lf 1026943867054456890) (lf 29140480991253) (lf 29140480991253)) (node (lf 6107521051) (lf 138001058529300) (lf 6107521051) (lf 6107521051)) (node (lf 3178785) (lf 9932832788) (lf 3178785) (lf 3178785))) (node (node (lf 6375596059) (lf 9150593950447406153752) (lf 6375596059) (lf 6375596059)) (node (lf 106115691372719) (lf 963880277192114248) (lf 106115691372719) (lf 106115691372719)) (node (lf 1099008066820260036) (lf 1130507971080994852) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3359063) (lf 999890383050309670) (lf 3359063) (lf 3359063)))) (node (node (node (lf 319495) (lf 100064618446902) (lf 319495) (lf 319495)) (node (lf 12416589989) (lf 105565196386356) (lf 12416589989) (lf 12416589989)) (node (lf 58829979639883) (lf 1117018059967332436) (lf 58829979639883) (lf 58829979639883)) (node (lf 974899) (lf 16443326538) (lf 974899) (lf 974899))) (node (node (lf 3288604689) (lf 136347495530507) (lf 3288604689) (lf 3288604689)) (node (lf 11745452199) (lf 119858981978166) (lf 11745452199) (lf 11745452199)) (node (lf 48933972369477) (lf 1130494775062216712) (lf 48933972369477) (lf 48933972369477)) (node (lf 1157561459784024256) (lf 7231817308207136849932) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 48929945329673) (lf 83567984459800) (lf 48929945329673) (lf 48929945329673)) (node (lf 11437512784544503578646) (lf 8265042170506912530496) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 53332690034775) (lf 138001058545686) (lf 53332690034775) (lf 53332690034775)) (node (lf 3260715) (lf 882787996242837526) (lf 3260715) (lf 3260715))) (node (node (lf 15100813465) (lf 9150404810258172526636) (lf 15100813465) (lf 15100813465)) (node (lf 106115557105825) (lf 123158724870216) (lf 106115557105825) (lf 106115557105825)) (node (lf 135255434215590) (lf 1130534359494672422) (lf 135255434215590) (lf 135255434215590)) (node (lf 3457387) (lf 855785096081817648) (lf 3457387) (lf 3457387))))) (node (node (node (node (lf 286739) (lf 117656804573195) (lf 114361558040656) (lf 286739)) (node (lf 8338730055520019054755) (lf 963864884029259820) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1613893) (lf 1053959967663112268) (lf 1613893) (lf 1613893)) (node (lf 16175177957) (lf 1130525564072607792) (lf 16175177957) (lf 16175177957))) (node (node (lf 614411) (lf 136348770959418) (lf 614411) (lf 614411)) (node (lf 129204227498147) (lf 100060658876470) (lf 129204227498147) (lf 129204227498147)) (node (lf 6376005711) (lf 126458199326806) (lf 6376005711) (lf 6376005711)) (node (lf 2040053) (lf 666607517547266056) (lf 2040053) (lf 2040053))) (node (node (lf 10134659219) (lf 688139) (lf 10134659219) (lf 10134659219)) (node (lf 132503030849709) (lf 12885426234) (lf 132503030849709) (lf 132503030849709)) (node (lf 135254830145686) (lf 1130485979237498892) (lf 135254830145686) (lf 135254830145686)) (node (lf 3260681) (lf 104463000387596) (lf 3260681) (lf 3260681))) (node (node (lf 828750302635262088) (lf 900803493995544600) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 12416639129) (lf 8265105220901695832128) (lf 12416639129) (lf 12416639129)) (node (lf 141302345490593) (lf 137999044624410) (lf 141302345490593) (lf 141302345490593)) (node (lf 3391803) (lf 936849888300892192) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1335443) (lf 1026904284635267083) (lf 107758045675588) (lf 1335443)) (node (lf 15369347237) (lf 9150548925446248644652) (lf 15369347237) (lf 15369347237)) (node (lf 125357547602052) (lf 1053968763756265548) (lf 125357547602052) (lf 125357547602052)) (node (lf 132507192058031) (lf 138004682702958) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 385041) (lf 109956263641099) (lf 385041) (lf 385041)) (node (lf 130304007577771) (lf 8486403093894271664182) (lf 130304007577771) (lf 130304007577771)) (node (lf 62127843418185) (lf 126458870415456) (lf 62127843418185) (lf 62127843418185)) (node (lf 2039929) (lf 7453250292487068925960) (lf 2039929) (lf 2039929))) (node (node (lf 12147957909) (lf 15033524320) (lf 12147957909) (lf 12147957909)) (node (lf 3691421747) (lf 128649974677562) (lf 3691421747) (lf 3691421747)) (node (lf 48933972287513) (lf 1130525561656688652) (lf 48933972287513) (lf 48933972287513)) (node (lf 3277077) (lf 87970862596116) (lf 3277077) (lf 3277077))) (node (node (lf 12684894349) (lf 1080947480969510936) (lf 12684894349) (lf 12684894349)) (node (lf 1414162721943142426) (lf 126456722931776) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 15772475619) (lf 1130517866417356832) (lf 15772475619) (lf 15772475619)) (node (lf 3293511) (lf 855785095276511268) (lf 3293511) (lf 3293511)))) (node (node (node (lf 11074084997) (lf 1053936880133685292) (lf 130855843250256) (lf 11074084997)) (node (lf 15503515811) (lf 819754093328646196) (lf 15503515811) (lf 15503515811)) (node (lf 44535120437257) (lf 1035947767908483156) (lf 44535120437257) (lf 44535120437257)) (node (lf 141303419363537) (lf 16845930564) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 1433735) (lf 117653516156939) (lf 1433735) (lf 1433735)) (node (lf 4228259887) (lf 1053942375477051446) (lf 4228259887) (lf 4228259887)) (node (lf 8855446076609906933904) (lf 136354877866086) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 2105581) (lf 9127378952) (lf 2105581) (lf 2105581))) (node (node (lf 7896026202252887867526) (lf 7895981166252251250712) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 101716973740181) (lf 1080989262411497530) (lf 101716973740181) (lf 101716973740181)) (node (lf 120410684874907) (lf 1130517865612050452) (lf 120410684874907) (lf 120410684874907)) (node (lf 3195173) (lf 87970996813846) (lf 3195173) (lf 3195173))) (node (node (lf 1318945) (lf 8634112137980363456536) (lf 1318945) (lf 1318945)) (node (lf 105565935550638) (lf 1080973869248577608) (lf 105565935550638) (lf 105565935550638)) (node (lf 1099008066820014244) (lf 1130534359360454692) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3318163) (lf 828759099868315690) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1368199) (lf 100064618512438) (lf 1368199) (lf 1368199)) (node (lf 828759099600830600) (lf 1008905279020564532) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 129206509461699) (lf 15435874388) (lf 129206509461699) (lf 129206509461699)) (node (lf 2023669) (lf 1130525566220091472) (lf 2023669) (lf 2023669))) (node (node (lf 10805715085) (lf 117653516222475) (lf 10805715085) (lf 10805715085)) (node (lf 16040452263) (lf 8855464076158700388406) (lf 16040452263) (lf 16040452263)) (node (lf 5973385237) (lf 138001058430984) (lf 5973385237) (lf 5973385237)) (node (lf 3219847) (lf 8781343810401557757964) (lf 3219847) (lf 3219847))) (node (node (lf 10330573015638421454856) (lf 1026904284635545624) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 105015777091735) (lf 963875879145537600) (lf 105015777091735) (lf 105015777091735)) (node (lf 123710025195735) (lf 1130514567211335702) (lf 123710025195735) (lf 123710025195735)) (node (lf 3457325) (lf 10067050518) (lf 3457325) (lf 3457325))) (node (node (lf 123705863905425) (lf 94563637608492) (lf 123705863905425) (lf 123705863905425)) (node (lf 9445602264933595545776) (lf 128656283091016) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 61030076604459) (lf 1130507971483648042) (lf 61030076604459) (lf 61030076604459)) (node (lf 3457393) (lf 96762929397808) (lf 3457393) (lf 3457393))))) (node (node (node (node (lf 1106053) (lf 83566776221707) (lf 14899675230) (lf 1106053)) (node (lf 55528894341157) (lf 1080958476085723180) (lf 55528894341157) (lf 55528894341157)) (node (lf 46734412161093) (lf 1026940568519524428) (lf 46734412161093) (lf 46734412161093)) (node (lf 1957999) (lf 1130534360165761072) (lf 1957999) (lf 1957999))) (node (node (lf 1663115) (lf 105562176585792) (lf 1663115) (lf 1663115)) (node (lf 1053937981793255562) (lf 1035927976698921014) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 7449731147) (lf 136353804124246) (lf 7449731147) (lf 7449731147)) (node (lf 8121147495) (lf 7010438362724686807048) (lf 8121147495) (lf 8121147495))) (node (node (lf 10403111059) (lf 1008923973604081750) (lf 10403111059) (lf 10403111059)) (node (lf 12953460909) (lf 5637767226) (lf 12953460909) (lf 12953460909)) (node (lf 66526426882133) (lf 1130493675819008012) (lf 66526426882133) (lf 66526426882133)) (node (lf 3195149) (lf 9395814412) (lf 3195149) (lf 3195149))) (node (node (lf 10404368998033136959498) (lf 109961363914776) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 106115288703129) (lf 9150548936441364922432) (lf 106115288703129) (lf 106115288703129)) (node (lf 140752589668512) (lf 1130525562596212762) (lf 140752589668512) (lf 140752589668512)) (node (lf 3350935) (lf 104464342564896) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1089541) (lf 1116976279532273688) (lf 114362363281476) (lf 1089541)) (node (lf 125906229502117) (lf 8412724198492798189612) (lf 125906229502117) (lf 125906229502117)) (node (lf 98530627489893313900199942) (lf 1117021358502264908) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1080995317913796782) (lf 1130517868430622782) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 647179) (lf 109960491597896) (lf 647179) (lf 647179)) (node (lf 97318390243469) (lf 963870381587398710) (lf 97318390243469) (lf 97318390243469)) (node (lf 101553901350691461298454544) (lf 136354475212896) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 25233924184) (lf 936849886690279432) (lf 25233924184) (lf 25233924184))) (node (node (lf 47830433718291) (lf 1053968765970890854) (lf 47830433718291) (lf 47830433718291)) (node (lf 3691405331) (lf 981902372551442490) (lf 3691405331) (lf 3691405331)) (node (lf 66526963769369) (lf 1103464382010146836) (lf 66526963769369) (lf 66526963769369)) (node (lf 3277079) (lf 855785094202769428) (lf 3277079) (lf 3277079))) (node (node (lf 103364428988556) (lf 8486466127796380549144) (lf 103364428988556) (lf 103364428988556)) (node (lf 12685058221) (lf 136352327729216) (lf 12685058221) (lf 12685058221)) (node (lf 15772442787) (lf 16845635616) (lf 15772442787) (lf 15772442787)) (node (lf 3178833) (lf 11006574628) (lf 3178833) (lf 3178833)))) (node (node (node (lf 13221601413) (lf 98961147199499) (lf 13221601413) (lf 13221601413)) (node (lf 127005875298467) (lf 100067638165556) (lf 127005875298467) (lf 127005875298467)) (node (lf 13960290500) (lf 1035951066443415636) (lf 13960290500) (lf 13960290500)) (node (lf 141303419117745) (lf 16845045830) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 1187857) (lf 125353386082380) (lf 1187857) (lf 1187857)) (node (lf 7449468971) (lf 8043744286519220420662) (lf 7449468971) (lf 7449468971)) (node (lf 5839151171) (lf 1130480481410842632) (lf 5839151171) (lf 5839151171)) (node (lf 1941693) (lf 9127526408) (lf 1941693) (lf 1941693))) (node (node (lf 18143619768341) (lf 7084360455804573614104) (lf 18143619768341) (lf 18143619768341)) (node (lf 9002857885867424759956) (lf 1080990361923141690) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1126020317460381850) (lf 1130534358286712852) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3162407) (lf 792716003695263766) (lf 3162407) (lf 3162407))) (node (node (lf 10625612834976808763408) (lf 9150666008041444212760) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 175926223028272) (lf 8412679177889687191624) (lf 175926223028272) (lf 175926223028272)) (node (lf 13208400242012121219142) (lf 1130507971215212582) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3424613) (lf 12349423658) (lf 3424613) (lf 3424613)))) (node (node (node (lf 9740205138888510980100) (lf 1008906381418037302) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 101166882275464) (lf 963869282075836468) (lf 101166882275464) (lf 101166882275464)) (node (lf 1053955576127045770) (lf 1117024657037197396) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 2007219) (lf 2007128) (lf 2007219) (lf 2007219))) (node (node (lf 11879456905) (lf 123154362794068) (lf 11879456905) (lf 11879456905)) (node (lf 62126769446959) (lf 126456051843126) (lf 62126769446959) (lf 62126769446959)) (node (lf 1761367) (lf 134699301781512) (lf 1761367) (lf 1761367)) (node (lf 3293443) (lf 8191102043237306908684) (lf 3293443) (lf 3293443))) (node (node (lf 88520954929289) (lf 10201022488) (lf 88520954929289) (lf 88520954929289)) (node (lf 9076653869361651925158) (lf 1053947873035124800) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 123160269373654) (lf 1130525562327777302) (lf 123160269373654) (lf 123160269373654)) (node (lf 3260721) (lf 765696603746287642) (lf 3260721) (lf 3260721))) (node (node (lf 1335331) (lf 1080958476085575724) (lf 1335331) (lf 1335331)) (node (lf 9445602263833815416992) (lf 117653516222540) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 131407546245347) (lf 1130517867088445482) (lf 131407546245347) (lf 131407546245347)) (node (lf 3252619) (lf 1071953475720118320) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1597573) (lf 83571944030232) (lf 999903577189695550) (lf 1597573)) (node (lf 10773348923200854310916) (lf 981879282807242796) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 55531042021381) (lf 14630469708) (lf 55531042021381) (lf 55531042021381)) (node (lf 61030076833871) (lf 16845832262) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 81000834017446539126980612) (lf 105562445086784) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 24741897609229) (lf 864791189114060854) (lf 24741897609229) (lf 24741897609229)) (node (lf 14027448523) (lf 8855473103149164445786) (lf 14027448523) (lf 14027448523)) (node (lf 7986667575) (lf 8191029983444245594120) (lf 7986667575) (lf 7986667575))) (node (node (lf 29138736029715) (lf 14362001419) (lf 29138736029715) (lf 29138736029715)) (node (lf 132504104607917) (lf 126450682921018) (lf 132504104607917) (lf 132504104607917)) (node (lf 53332287348761) (lf 1103478675124649996) (lf 53332287348761) (lf 53332287348761)) (node (lf 3211535) (lf 8781559983183671934988) (lf 3211535) (lf 3211535))) (node (node (lf 119857170497674) (lf 1053925882802569240) (lf 119857170497674) (lf 119857170497674)) (node (lf 12953526425) (lf 119859653066816) (lf 12953526425) (lf 12953526425)) (node (lf 7181475939) (lf 1130493677161185312) (lf 7181475939) (lf 7181475939)) (node (lf 3522881) (lf 936836689329520672) (lf 3522881) (lf 3522881)))) (node (node (node (lf 4630585349) (lf 94561892663303) (lf 114355115524166) (lf 4630585349)) (node (lf 1368103) (lf 8634103141776224976940) (lf 1368103) (lf 1368103)) (node (lf 1646665) (lf 1008923970718318676) (lf 1646665) (lf 1646665)) (node (lf 1076488969238724782) (lf 16845881406) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 647215) (lf 1035937874518523976) (lf 647215) (lf 647215)) (node (lf 8707709976289488486564) (lf 1053942375476985910) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 132506252353737) (lf 9150639028225121796196) (lf 132506252353737) (lf 132506252353737)) (node (lf 136905708437688) (lf 104462731952136) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 84023517438318590189256710) (lf 15704580202) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12282388643) (lf 1008926169741606970) (lf 12282388643) (lf 12282388643)) (node (lf 6376087627) (lf 1130493676355878932) (lf 6376087627) (lf 6376087627)) (node (lf 3490073) (lf 882786896731209748) (lf 3490073) (lf 3490073))) (node (node (lf 4228128799) (lf 117657945423896) (lf 4228128799) (lf 4228128799)) (node (lf 35738356244535) (lf 1035937872303718472) (lf 35738356244535) (lf 35738356244535)) (node (lf 195719848542244) (lf 1130496975964553252) (lf 195719848542244) (lf 195719848542244)) (node (lf 3277139) (lf 107763280150566) (lf 3277139) (lf 3277139)))) (node (node (node (lf 7231862348606289805445) (lf 1116991672963498036) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 11208532105) (lf 864790089602433076) (lf 11208532105) (lf 11208532105)) (node (lf 13960290440) (lf 15033172052) (lf 13960290440) (lf 13960290440)) (node (lf 9445818464107209818288) (lf 138004682096710) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 5435957261) (lf 128649974611979) (lf 5435957261) (lf 5435957261)) (node (lf 11879702699) (lf 9150548930943806783542) (lf 11879702699) (lf 11879702699)) (node (lf 14430134467) (lf 1130488177992351752) (lf 14430134467) (lf 14430134467)) (node (lf 17249018049) (lf 675616914617319436) (lf 17249018049) (lf 17249018049))) (node (node (lf 48930482233367) (lf 7896026202248525037592) (lf 48930482233367) (lf 48930482233367)) (node (lf 30239992635415) (lf 16107044922) (lf 30239992635415) (lf 30239992635415)) (node (lf 794709) (lf 1130493676490096662) (lf 794709) (lf 794709)) (node (lf 3309863) (lf 855766397270605846) (lf 3309863) (lf 3309863))) (node (node (lf 87046201075363972919787536) (lf 9150395803058917769260) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 106115691389105) (lf 117661166649416) (lf 106115691389105) (lf 106115691389105)) (node (lf 135805726941351) (lf 137999850078246) (lf 135805726941351) (lf 135805726941351)) (node (lf 3457383) (lf 11409080362) (lf 3457383) (lf 3457383)))) (node (node (node (lf 13490004101) (lf 12214951990) (lf 13490004101) (lf 13490004101)) (node (lf 58827026571307) (lf 12080283700) (lf 58827026571307) (lf 58827026571307)) (node (lf 44535388921925) (lf 8634058128869695373398) (lf 44535388921925) (lf 44535388921925)) (node (lf 2023603) (lf 1130534363252768862) (lf 2023603) (lf 2023603))) (node (node (lf 14027202705) (lf 125351037141003) (lf 14027202705) (lf 14027202705)) (node (lf 62126769446929) (lf 136351656640566) (lf 62126769446929) (lf 62126769446929)) (node (lf 52232641372183) (lf 1130517864806744072) (lf 52232641372183) (lf 52232641372183)) (node (lf 3449251) (lf 8191120057635816423436) (lf 3449251) (lf 3449251))) (node (node (lf 101715631349909) (lf 7896071238244798824472) (lf 101715631349909) (lf 101715631349909)) (node (lf 9076653868811560468630) (lf 981890277923520576) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1843297) (lf 1130491477735243802) (lf 1843297) (lf 1843297)) (node (lf 3424565) (lf 101165405241370) (lf 3424565) (lf 3424565))) (node (node (lf 3422904355) (lf 105564659515436) (lf 3422904355) (lf 3422904355)) (node (lf 5570601027) (lf 128649974677580) (lf 5570601027) (lf 5570601027)) (node (lf 9224444023324234498250) (lf 16845717546) (lf 9224444023324234498250) (lf 9224444023324234498250)) (node (lf 3449251) (lf 12752191550) (lf 3449251) (lf 3449251)))))) (node (node (node (node (node (lf 155659) (lf 3219847) (lf 936859785516154954) (lf 155659)) (node (lf 11476983971) (lf 8855337969871575646252) (lf 11476983971) (lf 11476983971)) (node (lf 14161633475) (lf 1008923970718318668) (lf 14161633475) (lf 14161633475)) (node (lf 16175177963) (lf 1130514568956166192) (lf 16175177963) (lf 16175177963))) (node (node (lf 106507) (lf 119855827861562) (lf 106507) (lf 106507)) (node (lf 90068884478223274941366282) (lf 131953475846196) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1695823) (lf 8855464093750886432854) (lf 1695823) (lf 1695823)) (node (lf 1859763) (lf 7010429355525432049672) (lf 1859763) (lf 1859763))) (node (node (lf 5570207763) (lf 136348502523988) (lf 5570207763) (lf 5570207763)) (node (lf 11216124835161333678096) (lf 981890277923356730) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 122060220809366) (lf 16845438984) (lf 122060220809366) (lf 122060220809366)) (node (lf 3178761) (lf 101164465717260) (lf 3178761) (lf 3178761))) (node (node (lf 828750302635278484) (lf 8855301930079440338968) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 12953526455) (lf 1080969471202066496) (lf 12953526455) (lf 12953526455)) (node (lf 53332287299617) (lf 138001058578458) (lf 53332287299617) (lf 53332287299617)) (node (lf 3424567) (lf 91270202834976) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1204363) (lf 963853892201398296) (lf 1071961172301512766) (lf 1204363)) (node (lf 125905692565667) (lf 11543412780) (lf 125905692565667) (lf 125905692565667)) (node (lf 109964384813188) (lf 1035953265466703948) (lf 109964384813188) (lf 109964384813188)) (node (lf 132507192090831) (lf 138003608961118) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 139275) (lf 12885426183) (lf 139275) (lf 139275)) (node (lf 1351106279510409228) (lf 8855301946572114755638) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 16040845519) (lf 136354072559706) (lf 16040845519) (lf 16040845519)) (node (lf 16577781943) (lf 720650713075810312) (lf 16577781943) (lf 16577781943))) (node (node (lf 10268876947) (lf 14630871130) (lf 10268876947) (lf 10268876947)) (node (lf 132504104607889) (lf 119852807913530) (lf 132504104607889) (lf 132504104607889)) (node (lf 66526963769429) (lf 1130514566540247052) (lf 66526963769429) (lf 66526963769429)) (node (lf 3178773) (lf 7010438369321756573716) (lf 3178773) (lf 3178773))) (node (node (lf 12684845205) (lf 1026904284635758616) (lf 12684845205) (lf 12684845205)) (node (lf 34638576050203) (lf 8855464081656258527296) (lf 34638576050203) (lf 34638576050203)) (node (lf 15772459235) (lf 1130507970812559392) (lf 15772459235) (lf 15772459235)) (node (lf 3211591) (lf 828755800930730020) (lf 3211591) (lf 3211591)))) (node (node (node (lf 4630814725) (lf 981879286095626284) (lf 114362765934666) (lf 4630814725)) (node (lf 10847144912193109417990) (lf 128654404042796) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 44535120453641) (lf 1117010363385823316) (lf 44535120453641) (lf 44535120453641)) (node (lf 202317723467824) (lf 134703328460868) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 1695889) (lf 5637767179) (lf 1695889) (lf 1695889)) (node (lf 1433647) (lf 1008906378532257846) (lf 1433647) (lf 1433647)) (node (lf 1008921229322158224) (lf 9150639029324633423974) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 2056429) (lf 936823494653034504) (lf 2056429) (lf 2056429))) (node (node (lf 118209782145171) (lf 7084324427007554584600) (lf 118209782145171) (lf 118209782145171)) (node (lf 169328347856932) (lf 1080987063388209210) (lf 169328347856932) (lf 169328347856932)) (node (lf 52232909840411) (lf 1130507970007253012) (lf 52232909840411) (lf 52232909840411)) (node (lf 3211553) (lf 130851816718356) (lf 3211553) (lf 3211553))) (node (node (lf 4228112407) (lf 123155503644696) (lf 4228112407) (lf 4228112407)) (node (lf 105565935550638) (lf 1008916274136907848) (lf 105565935550638) (lf 105565935550638)) (node (lf 1099008066820260004) (lf 1130514568150859812) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3408215) (lf 11140792358) (lf 3408215) (lf 3408215)))) (node (node (node (lf 581639) (lf 100060658843659) (lf 581639) (lf 581639)) (node (lf 11879620745) (lf 900818887158333492) (lf 11879620745) (lf 11879620745)) (node (lf 58829979607107) (lf 15301640276) (lf 58829979607107) (lf 58829979607107)) (node (lf 811059) (lf 16845979722) (lf 811059) (lf 811059))) (node (node (lf 5436088337) (lf 136348770959436) (lf 5436088337) (lf 5436088337)) (node (lf 12819226795) (lf 8855446061760190873654) (lf 12819226795) (lf 12819226795)) (node (lf 5704933445) (lf 1130496974085505032) (lf 5704933445) (lf 5704933445)) (node (lf 3162371) (lf 693631313126834188) (lf 3162371) (lf 3162371))) (node (node (lf 48930482233353) (lf 83568521330712) (lf 48930482233353) (lf 48930482233353)) (node (lf 11437512780695877238806) (lf 9150485886046581620800) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 105784551419033653416149022) (lf 1130507970141470742) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3309867) (lf 10066903062) (lf 3309867) (lf 3309867))) (node (node (lf 12953329809) (lf 100067101294636) (lf 12953329809) (lf 12953329809)) (node (lf 106115288670369) (lf 9150611991234194735176) (lf 106115288670369) (lf 106115288670369)) (node (lf 135255904018598) (lf 1103478677137915946) (lf 135255904018598) (lf 135255904018598)) (node (lf 3244399) (lf 101166881636400) (lf 3244399) (lf 3244399))))) (node (node (node (node (lf 548883) (lf 774702707851493400) (lf 13960151120) (lf 548883)) (node (lf 1351717) (lf 1008900880974053420) (lf 1351717) (lf 1351717)) (node (lf 55530236715075) (lf 1080981565829988428) (lf 55530236715075) (lf 55530236715075)) (node (lf 16175177901) (lf 16443113520) (lf 16175177901) (lf 16175177901))) (node (node (lf 1155211) (lf 1105978) (lf 1155211) (lf 1155211)) (node (lf 783720904639398026) (lf 100061195747382) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 7449747535) (lf 8855491115348650704982) (lf 7449747535) (lf 7449747535)) (node (lf 2007269) (lf 81372987424776) (lf 2007269) (lf 2007269))) (node (node (lf 10403094675) (lf 981902375571374166) (lf 10403094675) (lf 10403094675)) (node (lf 12953460911) (lf 109956800512058) (lf 12953460911) (lf 12953460911)) (node (lf 1108007568553951382) (lf 1130488178260787212) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3293449) (lf 909804095509413900) (lf 3293449) (lf 3293449))) (node (node (lf 1269787) (lf 7896107267041817853976) (lf 1269787) (lf 1269787)) (node (lf 16711622839) (lf 8412679173491640680512) (lf 16711622839) (lf 16711622839)) (node (lf 141302345375905) (lf 1130514567479771162) (lf 141302345375905) (lf 141302345375905)) (node (lf 3440955) (lf 101165807894560) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1597587) (lf 1035911486507892760) (lf 13153910852) (lf 1597587)) (node (lf 12148056197) (lf 117659287601196) (lf 12148056197) (lf 12148056197)) (node (lf 125357748953220) (lf 1080990361923141708) (lf 125357748953220) (lf 125357748953220)) (node (lf 131407411994831) (lf 1130511271360757822) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 647185) (lf 109960491532360) (lf 647185) (lf 647185)) (node (lf 95119232770189) (lf 8855337975369133785142) (lf 95119232770189) (lf 95119232770189)) (node (lf 62128917192781) (lf 8855491120846208843872) (lf 62128917192781) (lf 62128917192781)) (node (lf 206716307161176) (lf 792708307113869320) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 12147925125) (lf 1117018061242564708) (lf 12147925125) (lf 12147925125)) (node (lf 3959857203) (lf 131948912214074) (lf 3959857203) (lf 3959857203)) (node (lf 66526426865689) (lf 16442818572) (lf 66526426865689) (lf 66526426865689)) (node (lf 3162391) (lf 90169885884436) (lf 3162391) (lf 3162391))) (node (node (lf 87971266199692) (lf 1116976278525345816) (lf 87971266199692) (lf 87971266199692)) (node (lf 12953559221) (lf 8855491103254022799424) (lf 12953559221) (lf 12953559221)) (node (lf 15504007363) (lf 134700912541728) (lf 15504007363) (lf 15504007363)) (node (lf 3342663) (lf 101166076330020) (lf 3342663) (lf 3342663)))) (node (node (node (lf 13221568645) (lf 1116987274916986924) (lf 14898937944) (lf 13221568645)) (node (lf 12282355879) (lf 819754093865517108) (lf 12282355879) (lf 12282355879)) (node (lf 48933166948361) (lf 1117012562409111636) (lf 48933166948361) (lf 48933166948361)) (node (lf 141303419363505) (lf 138002265882694) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 1695879) (lf 119856096297036) (lf 1695879) (lf 1695879)) (node (lf 7449485359) (lf 1080963973643927606) (lf 7449485359) (lf 7449485359)) (node (lf 1080987069898621072) (lf 131957099724906) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 2105533) (lf 936823495189987336) (lf 2105533) (lf 2105533))) (node (node (lf 963870386017198214) (lf 8264916047727113371672) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 99517816152213) (lf 1117018059967332410) (lf 99517816152213) (lf 99517816152213)) (node (lf 1126021967331868874) (lf 1130525562193559572) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3227941) (lf 747680007421476886) (lf 3227941) (lf 3227941))) (node (node (lf 35736342749209) (lf 9150620972045170425880) (lf 35736342749209) (lf 35736342749209)) (node (lf 12819284142) (lf 1117002666804412488) (lf 12819284142) (lf 12819284142)) (node (lf 1892455) (lf 1130496976098770982) (lf 1892455) (lf 1892455)) (node (lf 3342687) (lf 96768432144426) (lf 3342687) (lf 3342687)))) (node (node (node (lf 1122313) (lf 100061195714571) (lf 1122313) (lf 1122313)) (node (lf 101166882275492) (lf 1053941275965358132) (lf 101166882275492) (lf 101166882275492)) (node (lf 129207314800843) (lf 1080992560946430036) (lf 129207314800843) (lf 129207314800843)) (node (lf 2056437) (lf 16443375696) (lf 2056437) (lf 2056437))) (node (node (lf 11879456909) (lf 117657073008724) (lf 11879456909) (lf 11879456909)) (node (lf 16040583343) (lf 9150611981338590085174) (lf 16040583343) (lf 16040583343)) (node (lf 48933972254741) (lf 1130507969201946632) (lf 48933972254741) (lf 48933972254741)) (node (lf 3227907) (lf 7453205258689818394636) (lf 3227907) (lf 3227907))) (node (node (lf 88520954929301) (lf 1035911484024504344) (lf 88520954929301) (lf 88520954929301)) (node (lf 105015642841255) (lf 981890277923455040) (lf 105015642841255) (lf 105015642841255)) (node (lf 123710025195727) (lf 1130517865746268182) (lf 123710025195727) (lf 123710025195727)) (node (lf 3178801) (lf 1071939182068957206) (lf 3178801) (lf 3178801))) (node (node (lf 123708011454617) (lf 981879282807029804) (lf 123708011454617) (lf 123708011454617)) (node (lf 9445602264933595545760) (lf 9150666034429723279432) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1630363545429098570) (lf 1130511270018580522) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3482023) (lf 11811733552) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1138821) (lf 864774695634010123) (lf 15973417070) (lf 1138821)) (node (lf 55528357404677) (lf 1116987273641558060) (lf 55528357404677) (lf 55528357404677)) (node (lf 55530505183301) (lf 1035947767908483148) (lf 55530505183301) (lf 55530505183301)) (node (lf 62129856929895) (lf 134702926594110) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1155085) (lf 105562445021248) (lf 1155085) (lf 1155085)) (node (lf 1417261) (lf 1053942375476838454) (lf 1417261) (lf 1417261)) (node (lf 6375989319) (lf 8634085152666482901082) (lf 6375989319) (lf 6375989319)) (node (lf 8121147479) (lf 7231799291609604079624) (lf 8121147479) (lf 8121147479))) (node (node (lf 12013723795) (lf 1035945568885194763) (lf 12013723795) (lf 12013723795)) (node (lf 11879686289) (lf 117653516156986) (lf 11879686289) (lf 11879686289)) (node (lf 48934106603545) (lf 1130494775330652172) (lf 48934106603545) (lf 48934106603545)) (node (lf 3244301) (lf 7674755338759085572108) (lf 3244301) (lf 3244301))) (node (node (lf 10404369013426501148682) (lf 83568521478168) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 136902151184565) (lf 117660629778496) (lf 136902151184565) (lf 136902151184565)) (node (lf 1153045214564843680) (lf 16442933274) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3375425) (lf 87966836375584) (lf 3375425) (lf 3375425)))) (node (node (node (lf 872488965) (lf 10201653272) (lf 13154058308) (lf 872488965)) (node (lf 125905692565637) (lf 8855446056262632734764) (lf 125905692565637) (lf 125905692565637)) (node (lf 98531217785703672605851654) (lf 15704342604) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 8855513644349823500462) (lf 138001460691006) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 253959) (lf 963880280480464968) (lf 253959) (lf 253959)) (node (lf 103915460010125) (lf 1008906378532192310) (lf 103915460010125) (lf 103915460010125)) (node (lf 123709085573321) (lf 8855473108646722584676) (lf 123709085573321) (lf 123709085573321)) (node (lf 140754200477940) (lf 101164197281800) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 47830836387863) (lf 15436144742) (lf 47830836387863) (lf 47830836387863)) (node (lf 12282405043) (lf 1008923970718318650) (lf 12282405043) (lf 12282405043)) (node (lf 66526426767385) (lf 1130485979774369812) (lf 66526426767385) (lf 66526426767385)) (node (lf 3293463) (lf 101165002588180) (lf 3293463) (lf 3293463))) (node (node (lf 103364831641740) (lf 8634040080386325397528) (lf 103364831641740) (lf 103364831641740)) (node (lf 1548469) (lf 109956800544840) (lf 1548469) (lf 1548469)) (node (lf 8634112179769926238370) (lf 1130534359092019232) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3211601) (lf 12349390886) (lf 3211601) (lf 3211601)))) (node (node (node (lf 11074183301) (lf 98965106884660) (lf 11074183301) (lf 11074183301)) (node (lf 8486322024707295297670) (lf 864790088797077556) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 114362699776136) (lf 1053965465221333076) (lf 114362699776136) (lf 114362699776136)) (node (lf 1153054011731837136) (lf 138003608223814) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 1140957193) (lf 125351037075467) (lf 1140957193) (lf 1140957193)) (node (lf 4228243495) (lf 8412679167994082541622) (lf 4228243495) (lf 4228243495)) (node (lf 5839151123) (lf 1130484879457419272) (lf 5839151123) (lf 5839151123)) (node (lf 1153058959936815292) (lf 1071931485487562760) (lf 1153058959936815292) (lf 1153058959936815292))) (node (node (lf 13745439023113) (lf 98966247473176) (lf 13745439023113) (lf 13745439023113)) (node (lf 9002857884217955877012) (lf 15435874362) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 794715) (lf 1130488178931875862) (lf 794715) (lf 794715)) (node (lf 3211559) (lf 855785094336987158) (lf 3211559) (lf 3211559))) (node (node (lf 10625756950164884619280) (lf 131951596797976) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 175926223028256) (lf 8634040106774604464200) (lf 175926223028256) (lf 175926223028256)) (node (lf 13208400242012121219110) (lf 137999849930790) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3457381) (lf 104465013653546) (lf 3457381) (lf 3457381)))) (node (node (node (lf 9740205143286557491204) (lf 1116992772475125814) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 101166882259080) (lf 1008905279020630068) (lf 101166882259080) (lf 101166882259080)) (node (lf 1053962173398212746) (lf 16107044948) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 2056439) (lf 138004682096728) (lf 2056439) (lf 2056439))) (node (node (lf 14026940553) (lf 123151745449995) (lf 14026940553) (lf 14026940553)) (node (lf 35737416605713) (lf 8855491097756464660534) (lf 35737416605713) (lf 35737416605713)) (node (lf 52232775721031) (lf 137997836664840) (lf 52232775721031) (lf 52232775721031)) (node (lf 3318163) (lf 828755799320117260) (lf 3318163) (lf 3318163))) (node (node (lf 101715631349911) (lf 7379562404179991855128) (lf 101715631349911) (lf 101715631349911)) (node (lf 9076653869361651925142) (lf 1080969471202000960) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 123160269373646) (lf 16442900502) (lf 123160269373646) (lf 123160269373646)) (node (lf 3309873) (lf 7453250302382673575962) (lf 3309873) (lf 3309873))) (node (node (lf 2617548835) (lf 11543199788) (lf 2617548835) (lf 2617548835)) (node (lf 1597507) (lf 123151745450060) (lf 1597507) (lf 1597507)) (node (lf 131407411962059) (lf 138000118513706) (lf 131407411962059) (lf 131407411962059)) (node (lf 3375481) (lf 130853695766576) (lf 3375481) (lf 3375481))))) (node (node (node (node (lf 1138823) (lf 83572212465688) (lf 12751257662) (lf 1138823)) (node (lf 88255274414894044026257412) (lf 1008900880974118956) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 97926090784102505085681668) (lf 1053965465221333068) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 61030076833839) (lf 134703731900490) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 9887797121270128132100) (lf 963875882702389312) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 26941055082509) (lf 864791189650931766) (lf 26941055082509) (lf 26941055082509)) (node (lf 14966989007) (lf 126458467762266) (lf 14966989007) (lf 14966989007)) (node (lf 16712130791) (lf 82472499068936) (lf 16712130791) (lf 16712130791))) (node (node (lf 29138736029701) (lf 1008926172627337306) (lf 29138736029701) (lf 29138736029701)) (node (lf 132503030833297) (lf 128649974612026) (lf 132503030833297) (lf 132503030833297)) (node (lf 66526426882121) (lf 1130500272888872972) (lf 66526426882121) (lf 66526426882121)) (node (lf 3244303) (lf 9395961868) (lf 3244303) (lf 3244303))) (node (node (lf 10805797013) (lf 1116976278525280280) (lf 10805797013) (lf 10805797013)) (node (lf 16711688377) (lf 8412724209487914467392) (lf 16711688377) (lf 16711688377)) (node (lf 6778806339) (lf 1130494776672829472) (lf 6778806339) (lf 6778806339)) (node (lf 3547567) (lf 999887084515426336) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1409392645) (lf 94567328596012) (lf 13959299142) (lf 1409392645)) (node (lf 56628540137507) (lf 8855464070661142249516) (lf 56628540137507) (lf 56628540137507)) (node (lf 44535120453701) (lf 1026938369496236116) (lf 44535120453701) (lf 44535120453701)) (node (lf 1974385) (lf 1103512763341062206) (lf 1974385) (lf 1974385))) (node (node (lf 81605370723245044590002182) (lf 1053952273028038728) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 8707655931444491223180) (lf 1080963973643862070) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 123709085524113) (lf 128658162139236) (lf 123709085524113) (lf 123709085524113)) (node (lf 140754200461496) (lf 882780298453483528) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 84023517546404981246148614) (lf 15704612970) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 12282388627) (lf 1026940568519524410) (lf 12282388627) (lf 12282388627)) (node (lf 6376087579) (lf 1130494775867523092) (lf 6376087579) (lf 6376087579)) (node (lf 3195163) (lf 107762072190996) (lf 3195163) (lf 3195163))) (node (node (lf 6375612447) (lf 119856968712216) (lf 6375612447) (lf 6375612447)) (node (lf 35738356211743) (lf 1080973869248512072) (lf 35738356211743) (lf 35738356211743)) (node (lf 1603336999258325028) (lf 1103478676735262756) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3342675) (lf 999890383050162214) (lf 3342675) (lf 3342675)))) (node (node (node (lf 1105927) (lf 12080701492) (lf 1105927) (lf 1105927)) (node (lf 12416589991) (lf 864790090139303988) (lf 12416589991) (lf 12416589991)) (node (lf 1663051) (lf 1035953265466703956) (lf 1663051) (lf 1663051)) (node (lf 1153054011731607728) (lf 1130517869235929162) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 2214731785) (lf 128652189450316) (lf 2214731785) (lf 2214731785)) (node (lf 11879702695) (lf 117659958689846) (lf 11879702695) (lf 11879702695)) (node (lf 14430134419) (lf 1103469878763061256) (lf 14430134419) (lf 14430134419)) (node (lf 17248952545) (lf 8781325796003048243212) (lf 17248952545) (lf 17248952545))) (node (node (lf 48929945346057) (lf 8633895965198249279512) (lf 48929945346057) (lf 48929945346057)) (node (lf 34638307581975) (lf 16643981370) (lf 34638307581975) (lf 34638307581975)) (node (lf 794701) (lf 1130494776001740822) (lf 794701) (lf 794701)) (node (lf 3162411) (lf 855766398478565398) (lf 3162411) (lf 3162411))) (node (node (lf 10625756967207516176400) (lf 819749695282135084) (lf 10625756967207516176400) (lf 10625756967207516176400)) (node (lf 106115691389089) (lf 119860189937736) (lf 106115691389089) (lf 106115691389089)) (node (lf 135255904018658) (lf 1130525563401519142) (lf 135255904018658) (lf 135255904018658)) (node (lf 3359083) (lf 909820589123387434) (lf 3359083) (lf 3359083)))) (node (node (node (lf 13490069641) (lf 109960223064122) (lf 13490069641) (lf 13490069641)) (node (lf 58827831877675) (lf 117659824472116) (lf 58827831877675) (lf 58827831877675)) (node (lf 5436448843) (lf 119861129461846) (lf 5436448843) (lf 5436448843)) (node (lf 2056419) (lf 16443621486) (lf 2056419) (lf 2056419))) (node (node (lf 7674638256168252833928) (lf 126452897726548) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 11215908654132681342992) (lf 900825483422728250) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 103367511432038939215151126) (lf 134699301928968) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3482023) (lf 93467883945996) (lf 3482023) (lf 3482023))) (node (node (lf 101715094446217) (lf 8043645190834743672856) (lf 101715094446217) (lf 101715094446217)) (node (lf 106115288719541) (lf 1008911876090396736) (lf 106115288719541) (lf 106115288719541)) (node (lf 6510338129) (lf 1130493676758532122) (lf 6510338129) (lf 6510338129)) (node (lf 3473717) (lf 999900282681540634) (lf 3473717) (lf 3473717))) (node (node (lf 11208532131) (lf 900814489111822380) (lf 11208532131) (lf 11208532131)) (node (lf 5033746499) (lf 131948912214092) (lf 5033746499) (lf 5033746499)) (node (lf 9224444023324234498218) (lf 1130534359763107882) (lf 9224444023324234498218) (lf 9224444023324234498218)) (node (lf 3473785) (lf 1071961177267748926) (lf 3473785) (lf 3473785)))))))
set_option maxRecDepth 524288 in
private def p31467 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1d7437b87ad086e10e41ff84f51cbe128c2bd51758d8641bc6da50d380d61b0c869849f20de034c1738da0a1a701ac6fa8ddb1ca20b9c1e780d306b6128c1238e5f0eba0ffc37b87ad086d39ae07480e50152023c16786c122e6434c73591751bea376c1739179848a45de0fa8294a2eb0204024806b0d921b1c34186810cfe19dc33784530b8a14140a7814b06b60db4016810d048e09bc1aa8dcf055e08ea869c08f0d8237e46d882e70522434c157826ea2e703948b98db121a6389a8b9c0e501520b3c73591711b3e434c6e9517183f60912735c0e901ca02bc054875d0dee1eb47358da921a63872735c43d086e10e41fc84f71cd6114c724516f89ee382a8b6c3ff086d45ae24f90cd00ca1b0c8b28e0722d315ec27a8e050ba60ffc21d5167852e02928b2c08f0d861b0423b516384d2457a8b0c6c90d8a1a0c33b837907ea0f228afc2bd014945761ff84fd0875456e0168294a2b301943608243219e07d46f482e70529455e0d08da2a25707ac2bb50cd8932381285dc0912199214674082eb225644248ab90bb07960f3c1c383711c021b1436483f507a202ac16a808b00da1b0c690829b10a20bfc3b787710dd21bb43af871522b241bc07d914501a6067c24e8099000600fc14385ed1a95456636386c50cba29248aac6411ce142ee740915722564424175806d217643dc1e583cf06e2380469083d10d860a6c89e8487091e126c42880d301f607c42bb8e6ca1770bac36486c521760bac8aa513d81160a6c06d913ca2af44ac88490e705d637ac8aac36b079d454e0808109216e360a8a8c071000204ea182c305017d453e04c82ff0e2a45364038770a25f025424e80d2a25744ac12d912ea10f421c05f514b8fea1cca8a4c4fd1ac9451e39991338fea1c7a843c721210e04ea897c2eb223e44ac047911d00da3a0436486c507960f3c06983d107ea0dc40d09133052e44ba182c723060a44fe37b8776a25f1b1c36286c30d8244fc896912f228a41bc251865d1b3207046b78d6d0c8217b45ac8191194145168a18d950392355a8a1c1c1038a35d289fd13f1c0145060028436a27f44dc243913d01c20974683513d859e432c031913b80ce35aa89cc5ed1ad944de044808b1b0544d607480e119f944ce0299131811e0292895c2eb011e44740368e810d921b1c36282bd07960f3c1e8836b06e2447c1fa80d3034244ac6f58d651c02361c16a81c10112121c0478063219603848708ceca25f36140e08d62a25b360c0e08d60a2573804894cdc3053237aa893c8050e5d4496031803b01be056c891c071017e43168628706a24313f40a1511f8d921b1407690baa23b1b041038294a2370f741b583c8a2330d6c1e8910aa22f423c17f511585c2444e18a83caa22314140a5510f8596019405f90cb0e3e0f4437883c90eb20d6c121510da19e0f441ad83c8a1db43b43aa510b85fe423c12151098d921b1c36082c1058a024c1739104a20f0b14882c2010529440e40287a4a203201c38e50ff85c20f841e550fd8e8a075a86dd0db0e4543ee1e580d307a2121c0ea80bf218a1d1285ec6830cee01ac0368379217943e6374870700e143de1ef83caa1eb04340a450f3848643c639a87e90eb543be09d80710e5e43b64028706a1d7201c39450e98a0a053a873c6c121ab024c86a50e5811e02440d950e3811e438602480a4a1bf068469950dd8e6e07ec86dc24321b31bdc3ae47e190121f8286bc75d017e1bdc39150cd8d86433286ac2e70521434e1b683df0791434604890cc816f02e405b90cf83f6090a866c1150339432e17f90c9817e431e3b790c5900a1c6a861c0e905fe1dbc374871b017e122c72e50c18afa076a85fc4971cb942f606683ce8fdb03141e746ff8dfe1fb285dc3f5079542e61189090a16f1b0c85ac091033942ce17783ca8f131b1c36286c1078a0c8c32c8661094218f2381c7030f114286850878aa16305141bc509ba1361e2a857c32f215b1acc855c34921531fe43bdc8090ef5429634890a48dfb1fec37e879b07a9429e1db86d6a14b0cdc1aa438b8d461a3436e838b0d751ae634686d90d711e5e34686d90d6d1c163828796a1470f5c1b287970f07202c3c150a190161de284fc32d06914276040845c946b04e41b2473d946a157451047018e021cf284dc80b0fed426634686b68f8b07ac2cc477d90161f12193c7fd0ef90c4e193831301a5425e34e851d027213fa84ac2e7051d133e17e81d107b1131626280c7099d424e00c802f084d42463488393075e0d4a35fc6db0d7d423e3aa88050edd42361d886d6a1171114766508980d203cc0bd8082a10f1fa439a42058196033c01942038406081434550858cae19841719083894e034a840c6dd0d7d41fe29d906f20e541f634686bea0f71b045ad507981f20ca283bc7a5100a1ed2286c2e30c75141e286867b0a0d163e2c786d6a0eb162436b507399f2151c68150718d2208c42e6506b812a1004835506f8b16127c2bb506d80d203dc2298082a0d71274239506989ba137c344867306a608a611c82290065419e34c85350d6541961d986d6a0c70ba41485061840e0a3a82fc6b10b7a41763fc87d390121f4a82dc4b7097e034a82cc6970a461aca641d05918b2145464150598a36149c62250578d321aca82ac2f90c8d0ea619883bd0751414e10382e504ad) (ReplayFast.packedGroup 6 0x2bcc4e6813908761ea489b9186a36737cc8d6c2e7234a45848cac387079d174617d85d11c42214405485d122c24694068910c8ba3022c0548e1110a23a041ef8de31af236d40dd80e50ba2126472d510d8d861b040574e2581ca038467042fb9c22389488680e505f60f7c6da42fba21a46748d681fb1d0217b4032808d1c220b3c36386c50d820f241ad90cf0eae1bb43b0828705ee0bec32c8baea21b3a048d685ed232a38948ce8495011a384416785d103760704374829b1b6a34c40d08d988ebf1b045d846e983f60194143875f0ec21ba4376876f0eae443417f51b1873a0e341e445d183f6019416786c1221e02fc14c871f0de21d648b890cf0ba20d6c1ae83c9073e0e4c5428cd1068e46be85486b0a35b46b48738dfca35b37f4884808f052e46548ce8e81092a02340548e1110a21b041738295234a00b40fa90b72356443c0728db4a35706ec0e08d7ca32b02a46bc512b8ec245341814e258152359442880a922c2469406886770d060de41e48e2503921b0c8958e269c4b21440549161234a0b9c33b868306f20f241e88e81092a384436186c10d0237ac2f6913d1a4206846c3919520de389c2a38e250a1213e463e51959d0221440549161234a0b9c6f585ed233a12540468e11059e1b1c362865d1c4603a432091949a2b0a6468a5089809642228d4c6c115f1469e01c8070a15742ac35851a58d0619dc87b8379079d468e6ec91a18ba6393a054c0a92339467e4038714a1934324181519d90a2378a054c0a91d02466e2e98e5aa32b07ec03286c30d8232845ac919503221ba405f876f0e3e0c1c37883d10eb20f248ccc35b219d2fa60478be8a32f1b0c07280e91b3e41bc6ed51958e361d7c05f819105114646045806503f645c414387572313201c3b05133a2661d628bac1eb07e94446047805317d303c405240a990a219fc33b85e917d202a43608b5704fe332264ec053014902a60548be90116214473586770cfe17a485d8e811c220b3c36386c5193a36040fd91710eaa1d5c37486ed0ede1d8414385ed1b1e459432e8d9101d219048ba4c9d8d8e214433b867f0bd23a0470886c5193a19746f7d155199532765f480a910a219dc33f85e91d02459473386c30d8217b42a28c9a815342ec36480a9036502be04a8476815302a47088e810d863274057848f09361264728906f1cad327603586c30d0219dc06a80e901c2036c6948cd520de05d40418019222102be8848be910a239ac33b867f0bd242ec7408e11059e1b0c05780c5018e0f2c52281f1053615dc64e40afa2122fa405488510cee19fc2f490bb1c223a046f780af148a0a6c6928d29088e45cc66a4def9cd642ec16786c320de327414d8a44993b022c68b8d0f1a5a46248b84be990a239ac7408e11059e2fa464e8dcf1be2339c24c80e11bde346c8c6916ca2f71c6c40287129bdf46445f48851193a339c6f8808f22f6111c2218df51bde03c48c9c055014946465f48851193a339c6f8910922f646362248df6993b1b0404982e7052232748844be9815201ac36486c50d822fa404982e705220a541e583cf2212006c1b680eb010605d41fa4be9815242ec5f480f722e701ac3648e4d010605d40b881b09c9b1b24024804b03692fa67408df10152214433b867f0bd2384436386c50cba37d43208be9088a37da054c0a92212439c7268dfca2db00dc8a08075048a1c1c00886e90f4a10da726d0bb015244248739137087a214433b867f0bd23a0470886c30d8246348b98e4d22da463e04a849d08ed45ce36180e501c2036c6888cd520de45ca8c6c0af01d2036c69440a9887a214433b867f0bd242ec7088e810152327489b917b231a44d4057518da2da459624e9164a2db0b3c36186c1231645b407280e119c2337467c907f0bda326a8c5c4950932393a8b6ce6b0d861b048b68dd71b1a393c8b885ed0eb22d4c64d86f1032246128b6d18b22e21d748a086f719f21eb48b6518b8d861b046c08dd90bda0ffc5a98c9b086e064437dc7af017e1bec39251418eaa1d7437486f70e0e1eb48a0517b90a232740478e6b0cee19fc2f490bb1d0238441678dcf1be2339c24c80e122f603c48c580d122ca37cc1ff84370f4a1eb437486f70e0e1d7403a80030489462e85d8d83226e01ac1e780d306b6127c1238df923131d640e291878de2461638f80bea2f71b1c362865d16a9327604786c105ce0a441e782af06da09b25aad135059e1b0c89b8d831be237d467384990c8232745aa8191017e1c6c38f86e90de21c1c3d49141a28201d2054c85121763a0470880a91c9a45ea8c1c0bf086e1c7c8c0c7f50f5145fe1738deaa2fb0abc148517b811e21443608dfd05ce0a441e782af06da09ba726c43d059e02bc2298e6b1cb639346f1849907f245c421b90d38eba1f343d640af811639ac33b867f0bd20b3c36386c50cba02bc86991710eaa1d6437486f10ede1c7c8ba86411ca236447368499038a02fa8bac6c1198a2d5413f8302a1a7022c16786c11bb636046ef848f0c8207146628b55017e09fc391913f060539ae03280671bad02be04582cf0d861b04057848f0c82331464e8b5504fe0c0c3b786e90e361d5405f917103223602057c6c31bb639448b8849922f502a6075808f087a21447408e11059e1b0c05480af01ca03a473590d322ea376c728917122f7)) (q (ReplayFast.packedGroup 6 0x1b1c360878b0dd2213466483ed07e20e4c0d082c520f62a1457c832f23991ba637486c90d0619dc363837d06ee093c88e825b057a21323c5c6e90d921a0c33b86c7109a1e2c1be8377049e4474528478b87a21e2c83d4cc98d823322854c64116b133263c58b0a909b1b0452346e98d921b1c3608093011e0b0442643a580ca1b04867824322ee360a153d1c507961e2409182a71b0a46c46c082cb00ca44d4884808f0152471436083d1074a42f488f83cf01a60d6c25284a11b1e364404680e90dd20bfc6c18773052a1fd40fa87590485294612d82bc8f13048c3c4493f87ba361a49ed1c507951e263c491c50d82444c52347899b3241ec34186770d8242ec3c4825f06fa38f449e878b8d8246a41de8bb08e0b0f54382878a8f1342ec3608789127b0c5452347898d822ec4341867706ee41ec3608e19077a2be2091c12320f51da685483468ddb18fc31a42a7a38a454c3768e0082471b2433786830cee1b04528878b10161da409191c5127e332485d893d233a0de41aa83cb04a60a9c3c480a8854f454c8ce86c90cde19fc36390ff04b206dc2e380970d822a1465f8215054d33266c3893f82460e968e286ec8247048c1d28cc91b1109ee197834682470e94528878b10161de414b835b066224fc49e87291bda09ec0918dd51c32096c12f8dc50532380a091c35b127a0a5c3948ded011638640918299053a380c691826b224a33ba8e7d10d1c65449607790bb1ace024436186c1033a0684010802f1b4e06ec892848701a611ec1718dbd9c661254720472981221b048e941239c32024414b86c11b8a0d1c134826519de380c0918d23053637b41008292824703848e390bb1ace06946a3810302ae1bdc3948122927f0d6c1d28d89127b47141e743a5852e1b2436286c107760e948e8835b06620ef449f893d176236f46c18293052200b410382dd1b020fb41af839d0292355a6dec6c1127e0eec14b8683239e42445428dbd23a70a4c8e5c02d216d36f6337867f0d8e1b048e58dbca3a30e941dd91d094a329441dd83a5075a0cc48e8d1d1199342ec66451d1852e1b046c1809305260a4400d8201018a0b746bf8d85053e029468743a5874a36628e5c2150b8e32fa1d2c3a507761b048e583bd1762473c8e886c1073a274c3419091150a42ec048866f0d8619fc363819d021e474c2e38cbf042a34f46ce51d384f20f9c0d089cd1a3e0a746e051d18d921b141f781a11a420a746e151cf8d861b0465186c90d8a47341f781eb0aae32c28e6c20f0d921b143608265073e0e4c1ce83f119a22a144e9834703d61e04658879f1006419a8e5d0bb077633228e4c52f1599332633786830cfe19dc36386c115f20ddc1be838f0702096c1298cd1150a171c6648695197e08542cd905e94a31b2433786830d820eac198832f15f22a141c08355233a36248e28a50824706940918d46a38f00dc01c8d23034a351a528c3cb0d82361c1c3839314a1471617782e10151470e37683f4a2a742ec34186770d820bcc05482ef0dda0f3c1e5915306f1342e0ad81571a76068468547298e52201c38451c19b0617b46c75073a0e633728dfc4af08c6397a8dac6c30d8a1b1c360906f094e46563308638a26b0bcc05482ef079e439c8ca91b105e602a4177835b07960f448db91b501aa036c07491bd0196128489a90e11a5146f633f86770d8246ee2f2863ca373128406951b785920b2c6e751b59cd60bfc3b987f50eb237f48678dd2a367129c2bb51b185e602a417786c121660f3c8a9c2530f131e2431a512180c637e46f89153039244828d6d10d1c9d46ae24b8dd6a34f0db41e7519d821e42da69ecd3d02aa35728b0c06b22c10c1636086350c7a18fc2438304a32b461c17786eca30f0bcc054517f9b5606ec6b6516186da052289ed1ab1aae06e46ad4d159b4206e40dd8d83217635824e6c9cd1a2a346a887c09305ce1b041488295052e07d4887512d87a20c1a6f7d133219d35a66b08d4119ce33160ab813a9757038406d8cd4939b0a7c14d8dbc92671d243f3c7f50e151bde03291a68de317b46ec43df80c602fc8a3814285f71b0c27a84fd0af6377a054d19d01523a0470882cf10a21b0c36086830cee01941ef837922c20f248d280c901a20b9c17d847b005e0fdc20090b70de235ac6b48d610932174c8b8875d0dee1eb421b84411ae51bc689b83d100ca0b3c6f58e1d1b0e07ec24c85d30382091489e87591a421bc48b2871f1c461d7e07480be85f70f7c17d8e2087bf0f7c17d8e811c22214436386c50cfe19dc32c85e11cce466c3af8a45221245946f7475fa3361d7c5ab827f1bf91d7e17386eda32a0f2a310c4491cc10f7e0548d7910a2378c42886770cfe3a0470882fb07be0f241ad80a90c42018c2f4808b059e07ec86787570dda1d8414386c70d8a1b0432c875f05f2396c2e98cc48c43273431085d11be5188603183c906b63a0416786c30d8219fc33b80950bd20f2c06882e708f6373c6f8802f0932174c85b8bab1266091c89687590de21c7c3f380bf05fa18824e6cd610ba30b9c1e543df815221442e883df235a35821efc5d105f602a470888511d0219fc33b91b30bd20f7c8d68dce87bf1a0c33b83df06f245fc1e743df8d821b0c04a8063059e46c41c383df079e0344173847b1be2368401783f70932174c07281bb216e) (ReplayFast.packedGroup 6 0x3972961c5451ccd487e8d1921e9cef018436186c1258215ec27a8435087611242e7863d1ced4b0624f84a71ce5482603086c3088e10d490484b0a57f025495c52bd812a1b0c36092b9894611da95bc08900c202fc38f87f50f521b0c1ff92b7257603442bd84f5257210d295dc0930e36201438380610d820a541008db9007601d495cc4491bb94ade1ff809300c202fc38f87f50f521b0c36085d3087613d42bd80d1052a07d486b52b580c24a62959c49f0af545f61ff917d2563112473b517d8126018436186c1086a01d427a8037007615ec6998dcd01a245f2957c71f0fea1d6438d88050e0e37fc04991131bca0eec90c80610d82480416e81f7240e0a541218153004600b41ad835f029235ea956d1e11bf94aae1af8736a5534a9c7278df10912495c72852a78922122c6f992571cbd4a9616682d71ba14a8e36286c70d820ba431c925d0cc145e603086c11bae37c404982e922f149566f9925724a94a86253929f8cfe19dc36082e323754a76084835f07bd14fe29f8e7aa46339f491882d509320224030929b83f64a662e990d6a52f1b1436384ab0c8219745ae52959bbe39f433f86770d82395c949c5e92523174c5a951e585ba4792918cddf2462214293bc2e124ee0f2a311c6410c464a2e04a80610d861b0422392890c2e4a2a944c0950d861b04944528b896a15949455289a51249f2947d26121fe36b2946c3cb07ba3872930c0950d861b0424e80fd24c211ea945c43525130fdc23c526d81be03849368daaa50f39a433f86770bd2468c5ab528580c2433a941c7e70ec54a06252910ca11f0c1c84790cea4f7122403083ff24f549fe360863d0b9e1224071808900c20b4c05f871d0e3e201c3fa873f0ec21ea49178e5724fb018493dc447086d49e686787552282498e40285cf0ede498c31a527787ba389a8c9c297232549d607080d71a3d49ce3da84b2a4e31b143638660a4df0c4c1ee90bca4db43fc703526b89421b0431c865124ba49ac93680d300da46f2936ce070d921b1c936525d8d82024c14a802324b949b60478d2705820a6c41f526b9c0e37cc1dd86c90d8a1b1c07d80f11b560fc469382c1053627a292ec6c90d8e1b040498291052a034c100925ca4d312340718061088e12d42b28438a4cf10d4039926589ea054c0a552638c7e0c1a930c02501a5497e0578e32a1b7436c05f525d81e20b1292dc0930d820ba414a80310d86129423d52598b9e435a92ac0610d8237cc72f809322260ba40719254a4af128433f86770d82024c88982e92375495614a84471bb2080416b8dc7248302fc01d9240a4a71b0431c8e050ca23942928ce7d09fa35ea927cdf91a3637d42a391651be5485e3288d1f1c1a459490b524d874e0662925d1e11bd5492639280bea48f35d42a38d6ca48b1fd43774e41a2a237b416a8e40a46b11ec91a84011c5d490e05f92418e3620143838074a47f111c0ab8072a47b055c09e4e2b84be38aa01ac061006a01d291dc4fd1ad948e609191c11b3548de2f6846aa2a30b4c8a852358e3620143838061007a110c03a52338d861b043dc87bb0fea1e543d48725086e02fc1fb83ff05a611ec6f95231a236389a917c2d3074e003c008819908ce0a22916c545168148ae27e83dea4531b0430c8bb0a44f056c89a522582b6475a8c5d18b1cba124473452238e3602fa4f4c3d3074e27a2910d1fd059a37b2863d0c7017d487e0fd90d6a43b02fc1e990c7a18e0c1a90dc3190521486690c82d905b6375290ccde505ae390290bc5471c0d48562e99170a1af435c12252138cfe19dc36085e916a5484624c8da88fe720243f9866aa41f07ec1d38297050947e636191f9077a2d0a906c6c31739481e030920687870e9c1e1520b80c201e2904c4f50afa15d2903c03b00e148160ad80df05961cda901c5cf0c7948066ff91df1b99244e33b86c50d02022c043808d1b42346c6f98df122ca13f428785971bea161448951ff80c2448a8fec2d30592380a59bc58509fa2cda87cc06121f147ee01b80391a2e069469f515185b637fa877c3d3060d42fe2c284b48e6f018439b87cd0eba090c006800321dd1cde030870f0e6e454224dc49b217d44ce8998246a3f31b0c57250f9a1f21c6a8fbc493017d47d6701835f1ac547ce17083cea203004c05f91010dd547c6391828523df1f343b351058d8237046f48093220947b6171863ca3bf08048ef51eb8f5210d28f4c2dd1b9d479e08691608f5f1e543d751e5811e1b041558290a2f745ec05f51e39bd20e9c70151e18126444a8efc6c101260aa414951dd8cfe19dc2f251d980c2035c8ec51db82ae35128ecc09900e61f9c38b51d7821204ea8eac2e10795474e0458284a3a342dc08781b6a39b05940af8d36a3630b7414a51138d82444a8bbd0bb233a060a3c6c8090f1944d603080df0376075409d914b0e91449636490b7021e06dc04b90bb1a1634dc0b08d5aa23f43fc6c2511d8ff61e6a889c20705ca0a52884c7cd0de9431605f90c500e533263f48720950b194431c47fb8ffa1fea528c723017d21366c490bb1acd1f066b28789a176361a374c8090f810a9e19783488247048c3c482a71b321ba471e478b9c061b2436186c50d820f441f8819d034200b40878d231a8e021c06d803f01321c54403877105fe0b1c16482951bd91ba685d86c90d8a))) (q (q (ReplayFast.packedGroup 6 0x10e488d924aa29348c46fc4c7b8a7e19dc34085630a1e45243618c7e806b42f421c911b094e389c85e843905be0f3c1b884a721fe0eec96f91e10a7e022403086c30d8231ec01a80bf26160a04651530b8d862d0a01ac4a5217a10e416f83cf06e20eec87f92df00c21c7c3fa8733006a36ac6b6815b021213f409e40358e3e1fd43d4871d100e1ecc38d88050e0e111c85e843905be0f3c1b883cb018e032c29f808900c21b041ff927b086a11a42e784fd090218d401a8d0d063a029263dc6810cee143c25586c50b2e1b0c6d08d610b0a13f463d5307838638c297ec199000201d22bfc57f0ad14ba61d382d3259f02fc38e88070e7e065a957c1c3038a38e2490c4ab0d8a07342c28597124142f685e843923c237ac70c927d8a7e49de3619255874e2d0a85ec25f08712f7e6d382d31b4124863618c98891b1c7c3fa87a90e3a201c39f927b24fa4954719443988722484243848d253e0b8474084991ca249848c5448d890e12ac24592e90919248621c82e107960f7485e853f0d861b045ef92771242376c07e9261150a034c6ec8e810126248c2f68dce924310e417083cb07ba248470e528d950a388a490d27717be10e417083cb07ba42f429f86c30cfe19dc94f8e810bd2174c711892101fa034a93bcbdf087212ac974927697bf2f7c21c82e1251949de95884ab21fe1b142cb92af24ed4ac617083cb07ba43fc6d252af8a7e1b0c899c58519312f7e21c82e107960f7487f8bdf037236925efcbdf08723a0417083cb07ba374c21c82e1079e0d6c044806105b2174c72a4bdf88720b841e583dd09422f7c7114e55a26602fa5efc43921fe129c72a82e107960f745ef8e1c9cab07140dc8db097bf10e417083cb07ba374c253843905c20f2c1ee8bdf1c4d377616890ce97bf10e425280cb05c20f2c1ee808917be0b4472a8e2107fe377493d4e558d82173c31a831d052237f26eec2e107960f7429f80890f4e201c3d98469090237ac8f28d2097bf111c17083cf06b6018405f871b0e3e20143fa87b50f521d645ef927d002209225efd0ff05c21b042e786351b6a18fc85f4a858d820b8c54244399c7a10e4243929f124b1b0c24386c1015e462a21cc92517be37740e1808900c24a7c90c80bf0e3e1fd43d4843925a21c6c40287450d8615dc2be8e5120de36a472a91e982ce075a21cc6c30af613d40308e5d256210e26eec53f0d8619fc33b849f094e4b0496793071bb524965ef853f0d8637749578ddb01fa2d0c492892701a60e9c8f452af838602240308ddd253e486405f853f0d8619fc33b85e926024be497e4ddda616486490781c30112018405f87210fd21f2c29f867f0cee17a4957856b9bbe37742b552af8a7e1b0c97c81c30112018405f871d100e1cfc29f92aea6172f7c2508e70a6131b0c33f8677260f174c2f48c9ea60b201c3d94e4580c2111c21c4bdf97be3914718448d891a395a722ce4517be14fc94f9300a60703e406953018d8619fc33b86c11cba17a464f8b431946249430b83a7194a37c416e831ea5ff018405f871b100a1c1c03a800321ad0c7e360809305220c7c0694e4597be38c45ef853f00c2391490752fd8e3a201c39f81c30a7e0224957d2af24370e9c0cb520f81a2032c29f86c30cfe19dc3608e5d0bd22d0c6518c9f074e185c6f8921b194939160e1848701a2032c04486c1094a393c6eb82d7017e1c6c38e8805100e1c4c39f87610f6639142348005245e37c48f282911a4a0a5c04e4e4585ae031c065808908fa12047228d2523ca01546f8920f01494bee74092f98ba6327a97bcdcf23ca345a21cc43508720fdc1ff92d7234639a297acd2323ca37b2979c02f08f1377627b8ddca5e3018438e871f100e1fd439f87a924aa10d25efc447095614fc03786c308ba2f7a977ce7b09fa35e292ac1c30a7e022400783ff03320e9c92a52ed81a6023c0d952eba5ca470e74082ef07961b0c36486c520de470a974c6c30aee1b1487f8598a5cf02fc8a3813ca5cb1b1436386c1232b0bbc8ca52e38d864b8a8ddc67f0cee1b0416391baa5c738d48378da6a0ef0bb483b52e1888e122c0309077058e0bbc1748ded1baa07ec970843507ee0ffc96b8e32a5c31b043d287ad100a1f343da875d096a091431f85cf0c654b7e0c781b9227a369c96ec371079d4b6e8f086c30af619dc3408ded079e0dc4285507789161b0431c863d0c7e173c83b528f85c24a3a96cc6c320de43fc71a52d189321b0c2bd84f500c24b441fb83ff25ae468c3108438a5af1b0c36092d5812a11ea969d0bd01a54b4624c86c30af613d40308435087611242e98ddca0ef10e483b84b4a56f19fc33b85dea4130b3c0448061256e381c32090c8859f0b3c16c8dd096ab01840378de91b9e174c5aa47b7806e0ffc240809b0e2e1c543fa88070f521edc90452cf893e3942966c06d05be034a949ce5f1ce617b494952c39a5247946fa4d339bfe479469952938cfe19dc36092931bb514fe29f86c30d824afc96152cb8d8a1b1c36084ab091e3974964c2ed2329392622484431c911186360846108ca2c7a963c3bb0d921b0c36286c11ca238148378da907e249ae1e98b0a92671b0c24385770afa0e9c0e180610922122c8c586211cbe41bc9358dab1cc20b8c0b38e0707a601e449981dca4b3018492c529d8386022494e52c5894e) (ReplayFast.packedGroup 6 0x184360830923fa02fc38d871d091a201440385cf0f6a1cfc31a863f096a11ac90d8e3888d7160493e8e368613129425382cf23c2111c01a808900c237b46fc8c7b1bd10b3e22384ab006a14fc36286c706121974167846b03863a043d286410e16380a3d2c6c319491c2e0308dd12292174c8a0446b806a0c24054803506120b3c2358447006a0b3c29f870b24ee3752385c08925fe174c74042cf859e3a02235c0350d820344065818f0956111c184846b05220a5414b80310112018405f871b0e3e20143fa87070f521c2c254920922fa39a2385c6c30d8211e2235c6770cfe17a436286c70cba2d546ff430981a2111c01a80610d82129c18480b9038a4abc6ef8e0d07960f3c1e8835b08d649e46fc446b81a2032c3608295052207d414b910a8613129c06880350112018471783cf06b60c246ef8e0d059602fc6f79158861300d4184827908d61bb68db82d11ba111ae18480d11c5e0f3c1ad83cb07a2129422380350112018405f871f0fea1ea43ac86ed060a4a146ec43058112018405f871f0fea1ea438e88070f6614fc1ff927b08d6173c182827f26151bb606880611c0e0ffc21a8e0109fa469c6b1430981a238bc1e583d1094a032c22380350112018436090bd052a0a44100829722b244141658dd91b7200ec03a87070e1620143fa87a50ee649ec18485cf0dd94416068803500c2381c88283ff007601d438388050f4a45bc21a51598d820344065844707960f4485e8291052e018405f871f0fea1d64865914981a20f3c1ad80cb22b2374285ec0610d8237a46e782cb017e4bfc931871a9c5f129c73d84a501a2032c2238035011201843608e2f217a0a5410091351baa380c6e282cb248144d625580350112018436286c70d824a9405f848d2237173c886c6610c6938be25280c701a2032c22380350112018436091fd017e1c6c24688050b9e1ed431a863f096649f47198e03090211f48648d23232638ba85ec4a5006a02240308de91bda31ee16680bf25e210e627b8df6806b0bcc21c82df006a121c0ee8c7b24a6249263dc1dd090e0b7c2488c7b24c22a148c54c7ba21a397a0eec487091612248d6403588720b7c01a81dd03864b7c87f92d9255d077601a843905be478403682f30112063c03086c903ba42f487f83cb079e0f441ad837118f6494c740913505aa02fc38f87f50e66446c07e92eca26b36846b0815b021244d263dc08900c237c473b82d5017e1c7c3fa873318f5446e0308dad244a35ba85ec1dd0872478429f8df124ee38c273bce5d1cb7128472841dd806a10e416f91e10a7e022436181dd07760f3c88d835b06e2396c9468e81239e042473b91490af64b6c27a82d507bd396e0ee843905be0f3c1b8835b006a478429f808900c2396c74091cf1cee452424f84a31bea397c16a90bc9cef19dc34085630a1e39da8e7c1dd08720b7c1e78371006a478429f808900c235bc6b0926105aa35b485ec0bf246e4c1438e4e778d8631fe27e8c7e9cb7022436186770d821a0425384a1217e143c6fa8d6f2616042427e8c7d05020f7a0eec03508720b7c8f0853f011201840ee92311c8202fc38e871f100e1fd43d987a9239e396c85e8e7b221a4ab431083ff246e39da72dc08900c210e48f0803503ba48c47208e5aa4632a1473841dd806a10e48f0808900c2077485f8e41017e1c7440387b3006a10e429f8089255a39ec24f84a3258248dc72f50bf894e128473641dd806a10e416f91e10a7e022403081dd1c8202fc38e88070f6642fc8e7cded1c6a3a0493092371c6542fe04480611cb702fc38e88070e7e14fc90d87210fd21f2c38e88070f6600d421c82df23c214fc0448df524c215a46f983ff0abe11a20eec089094238d49748df4806b10e416f806d011200d40ee81c325be43fc07c92af01a6023c04a8e311a461edc71949218b3215da423c50b0af50776490923108720b7c1e7837106b60f2c88d90ff006a478429f86c30d820774740930b0c7249bc18e892304fe211a5efc5ed1c9d248672d80350872478429f808900c2111c4908bdf1c8202fc38e88070f6642f46f68e81246e473a85ec71f0fea1ea438e88070e7e10e429f808900c21b0c73d857b09ea10d4956800f24992f7e21c82df23c241dc5ef8e38a0ef111c03086c30af615dc27a857d20ed2f7e29f86c30d8237e493f83a7217e398a490c0350872478429f808900c21b0c36089211c8202fc38e88070f662f7c6f68e81246e38cc04a923497bf00d421c82df00da14fc36190bd0e421fa43e5843923c214fc3618b430ad20e9c2c28da0924300d421c82df00da14fc3618bdf1242369c07c80d3011e02546918e3323af120446749218ac624825efc43905be00d4360863d0b9e18e431f91e100da14fc3618bdf217b03e449380d297bf158c22384ab0a7e022403086c30d8a1b042cb90bd17be368405f83a7091a42fe4448476a17b1b0c2c290bf123e48ca01ac439217a446c01a8e1c98f735ac9128da883bb02240308deb05aa02fc38f87f50e6635948eb815b1b4900d685e843905be0f3c1b8835b07960f441dd90ff25be446c8f0853f011201843618447006a3a0463d9149094648c416a80bf0e361c7438f8805100e1fd43a287b30f521ccc0a184f50aea15f491b8dab1ada056c0ee523787fe48da0a1c435001e0ffc0a18d6ca463)) (q (ReplayFast.packedGroup 6 0x4af4499492584f21b2436186c71cc645941608d2d0f670a6c4f746f1806a1bc470247afa3f24832378c00f006a124424b8e07257a3832235c46b0de11ce61c683748de3249400744b3a19a3852235c00f006a0c146f88497254e4af46fc4305890e4a8a0a1ce091bd20ba492e400f806a050c00780a8838b37d4173846a801f050c0078005006a1b0417783cf060a0b2425986f1094218f412986c102860bbc01a8005079e003c18282c909661bc425086390c7e0f2c1e88615011201848e18ddf038a431a378c35b0112376c1b882cf1ade396c85f8109038248aa259c00f060a0b240a182ef079e0d6c1e583d1000a022403086c1219e1d743aa87cd100a1c8c3b780bf060e071431f90bf0c710c160a182ef001e001401a846b09420c146fe446b879e0d6c1e583d100c21b046fa80932226439c14a8ddb052e07d4165910a82870014235808900c2003c01a814323c2488405f871d100e1cfc9568e3d0a7e022490d41438966050c93e8e308ad71bc46f24143896638c42598dd709660014235808900c2050c90c800f006a14fc36186c50d8e1b0439c856b1cba328c30b865919491ce62598df08ad7024c05f871b100a1dbc3608e5521ae0d6c0fa91f905260a5c17f44b3800a11ac04480610286486405f871f0fea1d6438e88070e7e12cc2b583a71baa4854740456b8a7e02240cb44b38a7e00140a1846b0112018490c80bf0e421fa43e5871f0fea1ea42598de51b9e1ce4968856a8e73034495d44b3828619dc33f85e90a7e1b0c97d4143800a11ac01a8143096647f4718808900c202fc38e88070e7e14fc90d44b3800a11ac0a18e5b006a4a8c6fe446b838606e497192ae8287050c184803523fa003c29f808900c202fc38e88070e7e11ac90d8dd488d71c7c3fa87590e3620143b784a100c21b04867917106b6173c319863f060e47e471e4309800a39c20a1c00f0286128492b91bb1bda070c8c6846a8287003c00286c11bb637d471a82d701260ba414a8291038607d414b84b2801f00d4007814301510c16173925c8287003c00280351c120bbc25086c10c7a0f3c33f86770bca0dac700400f806a381401a8e030386050c29f830923c2003a0a1c0351c06070c0028e090942050c8f082ed001e494a0a1c005006a38242508e03038614fc0448061254a02fc38e88070e7e4a8c8f18196801f37a400784491c1500160ee800480f30e9c1af8a92800b050c25580350d8a1b1c03c865d000a14fc18244b38112018405f871f0fea1d6429f90cb04860d6c8fc4305891a39720a1c035000a381203cc005095601e417783cf02860dac70e4143806a381497282ef079e0d6c0448061094e375c72b82cb038a443c05f8def1be101e600284ab006a14fc044806100f2050c8f082cf2442129c25292af1c9e38c46f880bf0e3a201c39f87610f6648bc23f846882870014983800500f2050c01a808900c21b041828dd525460b2c6f681fb24b218f431980c9018a18fc864829705360a646918c9d1b890c1625580350d8a1b1c330808900c2001403c82cd017e1c74403873f028614fc3608633060a0e9c0cc800d24b2375a182c00500f2050c360863905d237f20a1c53f0112018436080cb01a2129c9578dd71c620b5c05f871b0e3e20143fa876f0eb2050c2e786350c7e4324183829723f20a441ad90cf1be1050e6eb806122e245e203cc0351c09001625580350a7e1b0c33f86770d8a1b1c002865d00f2214474085e9091a4be46e84079895600d436286c7000a197429f807923c20c142468e8080f312ac01a86c50d8e001432e81430a7e0224030921900f202fc0e18e81091a380a03cd21909561b14363865d088e1b0c38d871f100a1fd438387a90eb2391427a857b06121234928806b00f1123632087a480f313d40308de524a201d403c800302a6090c1ad814e861319dc33f85e90d86374497c8e14800b050c25580350d8a1b1c3609195006a12ac0a182cf0d8600140e192af0af615dc27a857d25c10b3e36286c70d824b22002c143088e00d404480610d820b3c8fe80bf0e361c7438f8805100e1fd4383873f0f521d6418483a71baa4bfc867807500f2173c1ad800502a618f421a80cd09ea04e40a78d66801f0224030803523fa02fc38f87f50f521c74403873f0e36201438382790a7e1b0c8f18887033204040078001021210d403992651ac50b3e01a82cf091a4a941658dd4891b0b3c0a184470112018436080bf08d6496c1749203091911ae0448061017e1c7c3fa87590e3a201c39f871b100a1dbc383853f0d82373c6f692ff00ea173c00080030c660664121863f077a0c1a167c0351c0637a492d82e92269050e25580350a7e1b0c36286c70d820b3c8f0814310a21974182846b03864abc7408ded0946190471985ed194111ae29f8035059e47840a18851060a3904223808900c202fc38d88050f6a3a0432084b50abe12ca184c53f0112018497e43058d86478c5a14143859e03442538143255e4b748a14143894a129c16791e101a2111c01a853f00c21b0c33b86c10d020c241e583cf07a20d6c1b583710a1e11ac0a182c90e1631f41408b348287111c01a808900c202fc38f87f50f521ccc0a1870b1c4e0c1491d470b9c1a13f46b1446b9bf237cc6b083ff224213f439c87af08690c2625284a701a2111c01a853f0112) (q (ReplayFast.packedGroup 6 0x65c05e92191b711bee06880cb000a048c96284a317be1bea6dcc0e3090e034406580610d861b0464e90bb033a00b4080810f052a37c46eb8d6b1a92022c1af8157210d3316243800502460184662808b017e1c7c3fa87331ad217b46ec8d6d1686352a6b4c0611af635545a18de4998b121c06880cb00c201bc29f8dcf1ac202341af80bf228e35a264ec0051b1931fe22380e3090e03440658061006a14fc6b68d4b011600e40ab90c4838b19dc05e81c5217612a406786c301960674016867f01a215ae2ef8b548953034436080cb0d8606740168295021e040485d800502461a0c33b837d0952128c2b58c7d838e35ec6b689398bda35822b5d15101c6121c002812300c224e42bf808b017e1c7c3fa87330ad601842e98d7b1aaa2d0e1af8cc4927319dc33f85e901c6121c01a8dd903ba35b2254c6c101961b0c0ce802f095611e425447aba1be36da378c6770cfe17a473e8ddf1aea174c0ee457f9bfe174c6e742db9b9e35840eec35f15e907160718487000a048c0308d9b05b607148f091372382128c0cb8d95017e1c6c38f8721100a1fd43f487b50f521f2c945857e838b00146cd82db088e038c24381231b02174c0ee91c1094607120eec00500c247948b68d0e838b00146cd8d810ba619dc33f85e905b6038c255848700c2065c2548939017e1c7c3fa87a9251102f600286c90d860b8c443800f017a362471a8091033a008408781dd000a21346c486c3012206740878d4702ae471c0308487094a129c7198e391c620ffc5a140bd910e0b8c00286c90d8602f463e80bd038a00143d586c105c618e4378929e8f571b0c048808f012a343c8eb8d8e8de30c9496640bd838a221c00286c30cee1a0425387ab017a364485f90bb0de235ba3d5c005094e065c24380cb110e003c17180610df6022c16980bf0e3620143838c9c817b001425384a5038a1b0c33b8681017a363c73190bb1ada1bc62878c7e817b1bc48f08005094e065c24380cf0196221c00782e300c21b0c05e90bb033a00b4080810f16aa173c93d80350f560b4c3f48df91ac2350439a8ca589fa48f25aac6830cee095c12f8376817b1bc48f08005094e065c24380c70196221c00782e30d82360c16980bd006a11f424085cf1b16343c31a805506320292378c005094e065c25284870196221c00782e30d862d546ec853f1b1e398c16b808b0de12d5600284a7032e121c06582e30d861b0449290bb033a00b414a8b5505a6328616b8dce96ab0ffc0468447110e003c03080bf0e3e1fd43d492ef086924960028d98838b221c00782e3000a1b2436181c51b1238d4048819d0042043c0ee8005109a36243618091033a043c6a38157238e048c0308487094a129c7198e3916aa38c20e2c887001e0b8c00286c90d8624940e28c7d9b2211de048819d0042043c0eecc7d01a50716443800f124a001436486c3038a07746c68091033a4b340878c7c83bb221c0078925253d071636082e3110e003c49286390c7e18f42e781dd05a6022c00280610d86122c94f9077032e02fc0e2871b0e3e20143fa87b50f5249a46ca8e63012211da492c005094e065c252848701960774169808b110e0b8c03086c3017e1c6c38f88050fea1c1c3998c9d124a364485f90bb033a35bc080810f09fa48f46a64c9d800a01843618d8d217606746b5810f1a92326e01c8c7b82ae01c2492c00500c21b0c0e28d8f1cc642ec0ce8d6d0202043c27e923d1a951bc685d819d1ada04041af922a83bb221c17180050d921b0c49286f123c237d46c181dd012206740878c7b259a31f607780f9036d31ee0028d83217635843618091033a043c6a081570072048c03084a5094e14fc6fc86fb16ab119c5a1c44709fa01cc59ac435150b440c383488789422a12184c0050d861b046c48ded01220c22378d29f124a0b8c00280cb094a129c37886fb0a7e065c16b8886924b035c07192c2910f121c17181c51ce11bee00286c30d8236341848df08de3001436186c11b020c246e7453f800a1b0c3608d8f1be60c268ad819c838b001409184630179065e0e381cb1aea42ec6ca40bd811a111c03086c1006a02fc2e7871b0c6a201431f9272806b018404686fb24f5001600280d501be03840718035017a49d46d18e09011e02a40a1c2ef094243dc96940bd806a001406f92b0806b00d471e40ad9baa3a04361867f0cee1b042f48e310ba6326a01ac6c30a7e495400280e11c22001406b92f5255a001406b92f7006a34cc29f80ad26124c02056c53f006a1b0c33f86770bd24be49074035800a038c07080d50a7e1b2436186c5006a1284542814324ea380c04783a7110e034c1768dd1015a1ebc54983ed23ea0e744b48149021a382c0b28d42815b00d42508a85000a038c07081431c060e9c29f86c301aa49d4047888701a60bb46e880ab015a065a01ac005001f038c7384005806a0c240548309001e121c00280350d82185417783cb079e18f431c83d106b618fc0e286f12502094c05e91c3124a24cc8d58dde9267018484749259c0e124c70646f1806a003c18486c1090e0bbc9388638838b18542438143060a07149408df30926470c6fc446b87a62c1a184c3091c6249f42354197811201841ad90cf0eba1f343a1819686130c24378846b001e121c36186c10922497c0078497092200d429f83a7124a) (ReplayFast.packedGroup 6 0x1c2e0308d41194a37e217dc9391af50b6e0308df31ada352c731808b02ae13f497341c59c0e37a42f68e14827f00d40028925217604fc0cb830d09522f7a09fc0bd006a486449286c3012206740878101005a19dc85d83090d0207144238035243202f4492809121760c24361819d005a040408781c52316018439a80bf0e3e1fd439982fb006a02f490c892521761cd43618091033a0404341867706fa0c248c5813f05b61ca414b870a8e6b1a0433b850f0cfe17a40468e691ada398c8d184fd122d1c2e33b867f0bd2018470590cb0ba62d5c1de8e5485b7381c8fa8d630e1602341ef413f924a024485d83090d8606740168101021e07148c58061027e0b6c5aa808b243d071636080d1052a331201ac0bd000a1b0c01a8c7f038a01b416782ed1b1a02440ce80d3021e35320e2cc7f006a02f400286c3193a024485d819d0042043c6a482e9038a02c40e381bd032e358c69b8d611ab600e40d0906f1ae6343472891cd053611448ec41c5817a00d463f8c9d012242ec18486c3033a00840878d4905d2040495280611c5e15ec27a8d931b9e357c69f8dd90116055c09e872f0e6a20143f487070e42071405f4e37897a19820e2c6830cee0df405e800502461b2436186c5091211940e287af20de0fc2717c0bd006a31fc64e809121760c24361819d0042043c6a482e9254a01846c98dcf23f6357c69f8ddf0116055c8d591229b2702f463f8c9d012242ec18486c3033a043c95286f09a931b1436386c10c72034c6a686608de335ac3788d489a9b1b246a64c7f806a02f436486c3124a02440ce8021021e31fc16782ed01a6353607d80f1036d31fe01a892521760c3405e83090d8602440ce810f254a46f4174813f0eb737646b68d4b0de30d7c0ab8736861b001436186770d02211c0cb430981be03848ab9274827f0ffc248808d254a1b0c048819d021e040485d8061017e1c6c38e871f100a201c3fa87070dd61ccc3ac813f06120bee6af8d3f05f648f2184c6c3012206740878101217601840fd8013007234dc1af90ce827f1b0c048819d021e42ec6a08d61027e373a01ac0bd000a018436186c10196034424384a1094e003c0cb803521760674016810f052a16041848e4f1ad63524046803902ae448a184c0bd01a21b0406586c3006a067401682950b02043c85d8005094e065c25083090b9e0c322c0d1fd244237a2186cc7f1ce10c2636286c70d824432124c00f00c235046b08df5007248fa0e2c00f1bb635bc6a6813f82ae1bda01ac005094e065c250800f090e034403086c11b0a363c6c88d951b1a0b340468035088e02fc2e7871b0c6a201431f87b5096a16046c940bd800a048c03086c30d8202f409f8d89109a3a04048819d238e00bc0878d4702ae071404582d50bda38cc23d8e31090e1274251800f1c6a38e422381c92189071609f830905ba37b209fc0bd0d861b040e2813f23c20b7c23b80af0ad504fe0e280050d861b04378813f012a11ec6c6802f033904fe37880bd24320714002812300c21b0c3418677193a024485d819d08ee0df4080810f05ba0c342bd84f51b7238bc2f68dd91ada352c0fd835f02ae04fc39a87e90eb646841244e2fa17637cc6b081c71afd36e60308d7b1bfe37940e3835f21ba35a2186c2dd0d8602440ce810f020242ec002812300c2065c5aa8d7f1be237646b68d4b03f60d7c0ab8a99027609fc39a89e70fd20c343ad8afb0c2e09226bfc6c3012206740878101217600140918061011a12542f68dcf1a8235840ab835f02761cd43f48721017e037c06b8da10342346a5aac005032e1b0c048819d021e040485d80611bfe39f46b4808b09361cd43f487211b7202fa378c1c5000a1b0c3608b55038a1b0c378857b09ea02f490c86770d0235fc85d850a9aff462c00280611b3636046c7856b0ba60ffc8ef843b1afe1eb40fb87cd0eba0912378c1c5000a1b0c36086f116ab025423d86fb805e42dc6cc46f18cee02f433f85e92432071400281230d061a048c586f116aa42ec23b837d0a1e0b7416d808b1c1617b48d18e630df635b2705c6c30122067408090bb000a065c6bd92511bca0d7c1ef8db981be035c3d54b558cee19fc2f480051b22366c6c0856b01fa174c04982dd126e034a378c0bd231600140cb9219038a048c03086c30d0619dc0718b55012242ec0ce847706fa040408782dd05b61bc404580bf0e3e1fd43d487331c8a35a427e913896ab038c8c580051b3636046c785d3006911de36486c308ed15ae0029238838b07142b580d1019e02f48f08db921761b0c065819d005a4adc5aa4def9ac2489c6d04db9800a048c6c88d9b24c247022b5c005038a2f7c06880cb02461b0c360856b1cee36340ce802d052a37c42f68e4f24c239425efc0d10196001409186c30d82127c96084a31b22397c0ce85ed005a0a546fa456b8cee02f433f85e9038a034400286810ad649847398d911bb639b42e990bb1ade143c37dc4fd191915ae0028197017a486406880cb02461b0c34186770d8215ac85d819d06fa00b4080810f052a331406f80d705b61eac2f68dab0342349a16dc6770cfe17a42bf82da8ad7121c06880cb000a048c3608d9b1b02363c8e0808d23ca0a5468781f501ae4ad20e2c0d1019e032c05e86c30cfe19dc0e286fb193a42ec0ce802d0ad51bee00281c50df6))))) (q (q (q (ReplayFast.packedGroup 6 0xf3c0fa9118816f00146c7800f015602e401a86c10ad6360c17783cb079e0f441ad8933016e18fc3ae86390c6a1f3425085cf0f5a364493d8d8c801f00d4007814304924a044284249806a003c124814305d60f3c1b8835b07960f448f080950d8643fc181819d07ee11dc08084a51bde0b547404303806a0c0c0a14249806a037c0718249251e0c220a1c00f027f02ec05ec035027e02a2007c035000a048c36180bd23c20bac1e583cf07a20d6c1b88143001e49b41248091033a0c2408090ff110e37bc13ec5ed1d01050e01a80bd05d60f3c1b8836b0796478436486c5061a11ec048919d091a21441fa81a103ce050c2549153016600140918d431bd2347c7028e090072055c13e844723b112a66b182c91ac11236361847b012206740808035079e0d6c1e583d1000a048c03786c521fe11dc89291771bde0b54140827d1d0225a44a28887094e0c742cb896512e646fc4b5447b806a0f2c00281230d8215ac6c182c9050209f46c290ff110e11ec31c926f063a20fa23dcd911afa355c33b86c50d02129c6ca850f0b2e2cdc6c6430d806a02f417583cf06d60f2c03680610d921b0c362830d012206748ce810107ee0fd40f380d3090e11ec05f808b011a14fa23dc03505d60f3c1b5835b00c21c7c3fa873308f6476c09d447b806a0bac1e7836b000a1f021fbc6c3012206740808035233a0bac1e7837106b60f2c1e891e100da018487f8477224a37bc0638487011643ec05f8d3b007243e2186c035017a0c0e17583cf06d600146c340bd806a1a0c33b80bd049242ec18482c7a3aa47cc1ee83788493038406f8035000a447c6be40bd806a1b0c34186770d8202f416383cb079e0f441ad8249012242ec0ce91a506f200b408083dd052a1bb46f74249806a0b1c1e580051b020b2c49f8d84817b02ec01a80a90492121c36180bd012206740108035233a02ec17780d31a9a4b92124c035017a47143618091033a040401690bb006a018436083cb079e469414a83d106b644946f7808b017e1c6c38f88050fea1d1439981d50276356a05ec0bb006a00146c28d8f1b0202f42498495091236548e18d90817b00146c7808d006a018405f910f0e3e15ac6c187f505de1d648cc83ce817700d400286830cee0b841e583cf07ba1e241bc4035800a1b0c36080351b1202440ce802f017611e471940bb800a00d44268d890d8602440ce810f1a8e055c05e8309238e048c04680bb1baa47846f685810bda3a0412491ff039206ec71c8da705b7129c83782ce8493124471840bb811a001401a884d1b121b0c048819d021e351c0ab80bd0612471c37b8709100e1c5405d81c9037638e46d392e30342348c240809a817702f401a8e03000a21346c486c3012206740878d4702ae0c2437b8707100a1cbc38d82cb011a040403080bf027a121c24984f50af638e201ac0bd000a1b0c3608035012a02ec03691e10b024a0412492b9032d092636086c3012a001412483031b19092636086c3012a0b6c1248303a5e60672124c00500c21b0c6c28d57226e366c0708499017e1c6c38f8723100a1fd43e687b50f521fac12492d707ee10046c58443086a13d427e857b1b290b6e00280612176361489b8d9b01c2126405f871b0e3e1c8c40287f50f9a1c1c3da87a90fd6092496b802f07ee10046c5803d0886499a124c0051b3612646c280e10d8a1b1c24e84a31b2219746ca8623091902ee3618035000a018412480ab0176065c251857b25ae0c3427a83f7080242ec6c58d8d1c9200f459a8074849302f495286c3006a025400282491c0a36346eb80e12176067408786f0849300d409f86c10d86025434186770d02249485d819d06fa00bc23d84a9093a128c6b78ddb1cda143c1af84fd15bd04fe00284a50df64b5a01ac005024600d412491e10ad642ec63e8035049247842b586c30122067408780bd061242ec0028123038a454409f806100de1b2436282db1cba35b46a58df30072055c04590f9017e121c965849b1cbe398c83783f124220f4c0c2898a85b700d412491e10ad61b0c048819d021e02f418490bb000a048c0e2915100c201bc36486c5011a0bec16d80bf0926125423284891aaa39f4739815720de0fc46db818507a625fa16dc0050246478417d80610e36201438382db0bda326c6a042db8e362014383806119363552124c13f193a42ec12481c71ad5092605e8035027e486464e86c301220674087830921761d6c01a9219017a04fc64e90bb0d0619dc1be824905b6125474042db8e5202343618091033a043c08083092176018405f871b0e3e20143fa87070e6635a416d830323f6357c63d8d3e8607023403080bf0e3e1fd43ac871b100a1dbc3898297000a048c18190cb0c2e47e486b824708c6000c0fb835f013a35741578d0c85b701846b18d4316863742124c6c3012206740878101217635fc6dc413f806a02f40028123027e47842b590bb0612071463e856b0d8602440ce810f217645448c5806105b609246f98d6d1a96022c01c8157017e1c6c40287070c4201ca124c6c3217619dc340884722a2018404680bf0e3620143a28707000a048c85d82fb0d8602440ce810f093e2f7c12487b70bda342c3d583d303a90b6e2b586c30122067408781012176462c002812300c20b6c04680bf0e3e1fd439982fb0e1617b4928923d1aa9) (ReplayFast.packedGroup 6 0x2720eec6830cee02240e1837106fa0c0c33f85e9063e37646b68e692346077218fc00f0d82024c16e8291060602240e1867706e21a0c1be831f028615aa18fc6770cfe17a46f186810cee143c361854515c62b548cd92511cb906468c58e6b000a33e40c8857f063d0dc633b8303231639ac00786c101260b7414a802d00460a4414b91e523be1b2434183710afe12a4310c26b06ea05240b881b48aff03f429fc49f01a50dc6181800f0d82024c16e829506e20c7e33b867f0bd200143618ce51a1233dc83992f88607003c360809305ba0a548f280050d0619dc3408887063e129c1818d951b1a36246c78cdd1b023644687837109020df46ab850f06be13f455a4303801e0c7c25388870d82024c16e829504f2001436186770d020c0c6778e331c6a4bd471c8e3106e212042a38d670a1e13f4602431f8d82024c16e829500460c7c31c430381120c0c44386c1001e024c16e8291052e0a548f291df04f239ac95092a909520dc429f8dd91ada393c72f8d271cc60b5c1af81090acf13f406e83de8a7f4a8433b868306fa39ac04491e5110e1b0404982dd052a07d4148829723be14fc08485670a8e15ae18a87ae8acf39b472b8dc91a5a02761ff80410902037404e8013248a1c5a29fc6c3248e35bc686853d89023072254c005032233e21b8c02d00461a0c33b868104d60dd42828150832300146728cfd19c6335416b804109020374056d17b0139003e33f86770d82003c1819239038638cc6ea8ded1d0217b42f48e31015a174c0c88b5286070c0c6c492a1032d0c0e95092ae8287151c923835f1bbd003e002800f01730c0c677400f8cee02e433f85e9028648e4341800f06fa0e9c1b88dd91ada39a48d1835f15290dc60a180b924721a0c33b800f06fa0dc21d2c6c30cee1a044234371874e1b0c360854516822a4c2f68de506be35ac6bd82fb0ba6484a0a1c0b924721a0c33b800f06fa37b46f98dcf1ac20d7c361867f0cee37c42f4857f0a8a2b8a05cc6830cee003c1be80b91b12363c6c08d5706be1b0c33b8681254236342878d9509fa14f456a40b9801e02e4341867706fa4a8403c8143060709ac70c41438d0219dc950850f074e4c2c92381431bb2393c731835f09fa2a420a1c6c1248e151c6ef835f152e118c54640798d0619dc1be80050d86339466d8cef20e601e205cc6830cee0df46f68df31b9e35841af8d610d8619dc34092a11be2143c6fc84fd0a8e2b52007c143001e48e4181837101ea01ac33786c30d0619fc33b86c70d0202e40ba83a51c9a45cc282826720de09ac2e3845506ea052423dc02f08590c3618780d2817319dc33f85e906e203d403586c90d820c347198dd51c623a042e985ed126a034c72680b903650c3633b867f0bd20e9c1868dd91c9e39a42e98b5688730c44069430d874e19dc33f85e90d823a042f68b532336378a181c00f02860c0c1b883a502ea031c21c857103e60f9c7108e3d0d820e9c71685ed16b50c0e0a1800f090e00d489b8439093e39ac1818dd91c9e0c3494d8e688607003c89b814306e210e4735849f090e031c01a847b1baa38c41818e8107fe174c05f871f0fea1ea421b848d887a45ca23dce6b090e1b0c36083a708ee15145a085ed1b6e039c9674477a526394221cc4391c660e9c9434439887238e473e83a70bda4a5221cc54724ee09f40564371800a19fc33b86c119ca33bc67c8d09074e17b42f4929119ed003e94f800f000a19dc34084a706e210e466e4371894e003c00286770d0211dc1b884391a0511de00286770d0210e467c4371894e003c0a186770d020dc421cc50507490fde2f28634874b05d403586830cee053c135837486e3151c00286c324aa33ba184c73f0a8e001490d8cee801f221c01a83091b2235f4073800f253d0c2694f8887028600d4253800f06060c341848db101ce42fa186ce5f01ce36aa184c3a70a8e4c2a181ce3501ce369a0a1c00519ce09ac6f540b98616029201ac03505a60b446ea4035994237b2007ce6b094e121c4439137000a02fc00780b9006a050c16dccdd04d6361a0a1c4a71c7a0d6c00287af20e609ac710813f8a8e389a01ac4871cd602fc38f87f50eb2032c1718035074a360201ac4871cd602fc38f87f50eb2129c3418677006a0dd48678dd51bb2377c2a387ae817b02f41424035890e39ac05f871f0fea1d6438e88070e7e129c0028035074e02f4135824319c902f600681fb033237642a38dde81730b8c3608323016f477431a4035800a09ac677400f8e421fa43e584871be6360c6f88df51bf236842a385850872159a002c035001e02dc17583cb079e0f441ad8371000a02f487f913d0172128c23b40bd817a001601a813f22a602dc01a800510a204fc04882eb00da0f2c36286c9079e0dac1fa81e701a6129c1b8800f1ac607247064005827e00d405b82eb079e0dc41ad83cb07a2478487f8477000a02e42538e80827f00d405b82eb079e0dc48f0800f0d8644f48a2856b21fe0b6a05dc4a7059d02de09f80b7017600d40a180a884931fa43964005801e00140918d150bda45fa0a1c035217602ec30a82ef07960f3c8d283d106b602e425392ea81731b0c048819d020242ec00780b9244e07246d840b99ab606fc6ba40b78176003c05580b9006a001403086c11b02361405b809321ce0b9c14a82970796)) (q (ReplayFast.packedGroup 6 0x2240028305032a129c06980eb03ba33a20cac6c50d920fc495281c301121b0c0ca81dd01d6034c25085971cd60a146ed8d9f063e377a142c08903864a942b5871f0fea1d6436286c70d82446c12241dd800a33946708e2500ca0f4c8654195800a1b0c3628ce91b463834075854701a612842cb91331c1104fe6ef854706e1029605e8dce80f3003c00286c90d8e01e467c8df3074e041409f80a5057a09a471041438302388209fcdf31c0e1b2436382c11a4e0a6c4fb41059be60e9c70386c90d8a0fc46d583d3161901e600786c90d861b1c09f81dd20de03ec0ca848d0c46023c03c80490b0a12341d386c320de4a940e180890d921b1c2a38ddf00ca0414403871d0f26118405f8143050a0bdc3978e26850b0e9c235414380d21b0c83792a503861b2433b86c50d020f441f683c303020d6c8748142820b0224082407981f61b0c837800f254a070c044800519ca01e48398d0300ca07ec310830902ee201c3ab8793050a46643d7428580d6023c1d381c301120f441e1835b0292006408081990e821fa43b291670509188e1d3800f254a070c04486c90d861b1c36082c10dda188c14d80db13de20f44f9854708ca377c05f81fb23e11bb600286c320e61ecc66a448d874e03ec361906f000a1b243638ce91c1a151c310888904d20af46e089ef053a438468f419581f61b0c83792a50386001436486c719ce37a46e78df900ca124c2a38621032a023c0249162832b001467380891a36036c05f871b0e3a201440387130e7e036c044819504d200044e6809883bb003c36486c30d8a1b041f881dd1b9e37446cf82db874e0b6a0eec6c50d92003c1f8813f09424a9436186c700ca02f42bd84f5060603c437883a70dee1c2c0ee86ed0e5a123423582f71b4a1cbe4fb826905791cb62488da8891b01940e18089017e4a7438e871f1ab6201c3fa873f0ec21ea42468da88e17001436186c119c20b6e1e98b0b05b62c1a37bc00f027e1b2418180f1011e00143638ce90092458c700446b8d8211aa246d22f091a10d2378c6c3094215dc2be92a51bd236841e980e50de107760248069011e1a0c33f86770d0218843d7837d028e0514836840b04d20772378c1c30112076c3a587e90e424aa405f46ed8d8214f61e9846b96160b6e2318b00817b019436286c9001e0fc495281c301121b0416d8dfd074e38441b885471b620f4c0728b0b08ca02fc38e88070e7e1d8405e82991b9209a471343718d8a1b241f886c3160e0f4c6da42db800a1b0c6738ce919c241cc1d3846a827f003c36486c7027e0dc46e783a705b614f405282bd04d2374a29ecdd11b9e376c36486c70582345c240829b13d50b6e1b88dcf074e003c6e886c90d861b141f88d9f07a62c1c2a382db1bbd0dc6007813f254a070c04486c90d8e01941b8853d0dda1bc41d381fb014a0a5c15e86f7050a09a43b387cd0e46388c37dc4890ebd0296024808f01e6029237bc6c90d8e0af41348e008de3129c361857b09ea4a940e180891bd237d46fb80e90de11bb625386c30af613d42bb857d00ca4a9436486c70d820b0437b83a70dda3824694829b13e627bc23189ea8ddb01940e1808909121bec68f8d2b01d202fc38f87f50dda349237dc489074e03cc03280690386022406e8481017e4a744f5871b05360a744028d631b821ed40ba804d096210f404146f7894e1b0c2bd84f5254a070c0448de91a3637d46fb80db0de3122405f871f1be21fd4376c3ff088a47aa29ec065254a070c29e86f1074e1bb473684890ded1bb629e8049011e03cc36486c70dd91bde0448e0d01d202fc38e8807020b1cfc0d481051a9d1bc6024808f01e61b243638df90ddb151c2c2d1630c4114f636486c30d8e0b0429e83a70c4616147048e6d0536151c4f746238d921b1c16086c31a3e34b42a389ef139a09a4310c6c90d0619dc362837507da1eba2c2c6c3090227ac58c829b0a8e383229ec6c31a3637e46fa85470a790dc6007813f254a1b2436186c507e20c0c16d8065038602241b883a703f615ac38e88070ec20a1414b84a88ad715ac7048dad1cda03948fb456b891202fc07480e71b4512a602480eb22610dc636285970d8637a46d08df91bea0c7e1e985470b0a2e62181c6c9036504fe95281c3011200146728cfd19ce33a403280e909120e9c0fd80bf0e3a201c39f8761050a0a6c66a813f0352335c082c105032504fe1d386c30d8a04fc16dc4a7124107761068032827f1b142cb80050d8641cc6818cfd19c2161459e409d827e1eba007c00f000a0b6a007c00f04f2027497a91df1b8a01046ea8065060636f47408e3301124864360809305ba0a540fa8e3107fe174c0ee8d670212070400986eb100e1c743d380bf22ba037406c92e31c71077633b800519de003c360809305ba0a54016802323ca1b24341862083230c7c8d4861715f502760e180890606003c360809305ba0a5401186c30d0619fc33b85e906e20df40ee857f013a37646b68e6923460d7c571855b157502768f2809323be0b743608291052e0a5401180890386064433b867f0bd239ac0fa8279013a12a42b5826b1ba515ae1af8d6f1a1a35ac24085d3186512a68f28279063e15ac97b84a91bb50c7e36186c1063e2b8a2b5c5d31ca23494254c48115810c7e5798463157502760448d7b1ce634cc9008e5d0212) (ReplayFast.packedGroup 6 0x33bc674813f059a02ea09fc08d033e068485d80050d8633a466d8bab19aa335c1668063038e00fc09f80990e2a201c38e86fb017e33f4249906f1a0504fe002829705361ca467340bba17600146748e2519b633840e383d3233a335c0818155000a42ec66d8063011a1b0c0ea87490e961fd43f487330e4204f405f84f5090e124c2bd8d028173040c0aa813a813b001404e825f04c233b205bc0910afd027600690bb0122001436186830cee0df409f819d005a065c01a80b901221b0c0ce802d032e03e40d0818f024642ec0cc809d016e02ec0a140b7a176063c0918199013a0c3c19180b723ba38840c88e2c83330f9c1358198832f1b048d840bb8d8602440ce81010042063c09190bb05c6221c0698487094e065c05d8df31ada397c6938e631c9e022c2b340bb81761eba04ec09d1ac907160028cec83331ebc0028ce519f2336c1af80ba827f001409f80b8820b04143d741439c421ebc17d846315820d7c6e785ed1bc904fe0a1826b0d921b141f7800d21761a0c33b837d1c421ebc85d818f020a048a05bc6c1016d04162318d65013a2b0205dc463158102761af8dd2812f018c0328d5e801b0014006809719ba098c6c34097801a001404e8097001a478436486c7033207441d380bb04c6097415e8e21020a04fc70886c320de38b494b8e22827f0bb48da4105874e1b0c7008e270a8e27bc14c8dc2817707441d38199012e00348f08005027e02ec082825b19d904160028ce90d921b0c3638ce3057a041205dc00520e641fc05d413f800a33a467c86c30d8a1b1c68481c520de197409f41d1a55a0032052c0310859025e04b800d000a027667782631c31025e36286c903320fc400691e1012e381c6d58df307a6029204bc00d03321b1436483f103a2025c04e92ad1c9a03dc8f086c703ba023c12e915e83bb0e9c8f0825d03ba1b2436382c11c2a36dc4e689e8813b1b2400691e103321b141f88097013a0e9c74081dd8bda41ea04ec6c50d8e19743618de91bfe36846fa83d30c8215145cd4097801a066436286c907e207440e191e10b0244dc36386c105da027425584a10c7218f431f809703ba0e9c726825304c609743d782bd048a09f414281f5055e368c06d8d10855f039406c8d1e850b03dc898427d89221194963424580ce38720fac0bf0e36201438981f51b82347c020829d013107d64e690c883bb37a46d092a91be20394033921c812f1b0417684a10c7218f425586c50d920fc48f08303012e094c3d78547249e485c6d883a70a79027600682ed03321b1436483f103a21b1c36082cf094e44341298263013907468f080050d861b046738ce905b633820ccce2b0019050e0028d06801b00346cc40bd8126418a03cc04f20d900360068e3c801f0ba431e400d8112003c00286c303864a9403c800d033241bc05e8cf91bb2381c7348e5f00ca123c0748641017e1c6c402876f0f6a07440a180f300d207cc726857d03b907468968e06817b003c05e85450c4102f60078079001a0664361906f017a3a0470884950d8a1b1c32e92a50386022400281d119ca465c6ed806901e6060432081f31c9a15f4041843d096a1eec3ca872512821bea0e8c00f00f20034361819920de1b14363865d1d02384433f86770bc245540e841dd810610f425a40bd8d8a1b1c361906f0cba4a940e180890d9219fc33b83d107da02f470885e122aa07448cb8ddb060e1ddc3e687231cd61bea0e8d19b199504fe00286c119ce33f41d385ed215102f61e886c320de00146848e151bca39cc134848901d2373405e82991bfe07ac09f8576838b0014673907324ed0666733800f00f23a0433f86770d8a1b1c32c85e11cf61b0c36085470f4a328c30b8c9e820b0a644f740bd9bca0194865400d8d8a1b2400783f100f24a940e180890d8600346ec8e071cd236ac03283d301ca041405e8e63033215dc860874b0fd21c843ba80bf245243ba0ccc487033102f66d581c30112126c05f871b100a1d140ed85831cc102961d38b0c801b003c03c800d017a02920ccc06501261b040688291052e432a09fc06501261b0406892c105220a5c86140bd801e36d436286c907e21b0c1e985451739029636286c907e24a940e18089000a1b0c6748dd11b4612cc70a8065014a383405e813f0aee16640cc8e050ba645ac86981948333024c36081f503ee0a4c1578dc0832b0194122413f80ca368c04986c101a2127c14a8e091c0a07d40739298817b01940e180890d86347c06c80bf0e3e1fd43d480bd01a245a205ec0930d921b1c36091070521029695281c301121b0c34186770a8e18843d78b9d06fa05e44df81d303a215a405f8cc90f95003636286c9001e0fc403c92a50386022436382f1032a029405e80690606023c07580d3093e1974735813f074e11dc37d871d100e1cfc3b081c5001a15140cc41c584fa0a2209fcdff1b4237d41e98641176502f600286c11a12339c67085ed074e49aa052c00f00f2065405283a7017a04fa0cac6c30d8207148f1922c80f3003c36486c70d8201e404982e905220a540118201058a065407680d3094219fc33b86c50d8e1b0433083f6832b01e417486c101260a4414b800f254a070c04481951bb2381c6d5806507a6039418290ca832b003c03c86c70d921b0404982e905220a5410082c503ea008c14b92a50386))) (q (q (ReplayFast.packedGroup 6 0x1cfe03287ad230243648c28009032902660ea873f01311e2e21b8a8500e914fe07d853e8f1316b416747879e3a174c78745738ae6136c1834781818e031437c87778b5a18e2101c68b040600cc2d4823a8edf136c2b683068edb0634082472d8c121cb23b5c05522611d9e044806505ae070c86d41238b6a048a3b2c2e106511d86491855b11bd1d7e1db82ae88d71544246413b86be040c23590f102751d7602a83e9880a109a1f2c3e907ca1b5a3add0850b211d660fb920721da090a388c337055d154e2c581f2896b1c442a984b48eab169c182475380d6034a329c6550ca61b5a3a7c0f9098e1324329858e8e9b0b842bf46f183f20a1c378821c8e9718ec31c87478b5a0d4a3a2c3f908691d0e31380d28e8304340a8473fa33e1d1a39ac40508551cce25386f88e5f0bbc841472d8b4e0d4a395c5ad0bc91ca630383528e4f0d1c3bd879907a90ae606283ca856f0ae415b86d68e4b1c342a381d68e4704f489387268e43173487e471f89de049238ec1250e37092423c471586a6169c2da823a87bf0d6c1ef4713a1da11aa385c7e700e91bee348868d07451be6177863a857f182c15e42bb857e1b5415d46f7859244ac14340ed81da44c208bc02d022e0b1c11d46f581e21322379d28300e9101620284030d151bc62ff87628dcf036c020829f0dcd1bbe07d84c68ddb015c098437ba33e02621b9c3730cfa0dea375d0d3086d025e03280968dcf021c8a746bf80ca435a35ec04b02611aee03391408d6f158c489466f859a43ba335c2d7253919760dd920485a30b448c84623800a41ca310c451211501d6030807480e30184038407780c201da039c06100e5090e0328242850f022c143443780ce10da04cc087013110d603384348877019c21d424780ca091a09ec0630279050603181408277018c09d4469811a11a204dc087013518163fe87868c071ff43ea460190121daa23bc7f508ed17fe3fa874e8bfb1fd439545cd900a488a239c80508e5172e40287b08b931e7c3ce45c78f3e1e022e2c7d10f8516163f787e48b031fbc3ee456b8fde1f5a259c80b0965159e40587de89371e5424d45558f2a1f3a2a9c7950f7515463e6875289271fa4249454f8fd21f222a3c7e90e9511d640384748a7b201c3d144d9900e1d32259c7f10cd5126e3df84d889271ef426c40138df2004a246c6f5002511e6379801288ef1bbc00944758dd6004a239c6e7002511ae0328ddc88cf024c84a44658d1a1afa230c68d21010fde04a847287e71a3c2e343578d220d5a1f5c09508e90f0e04a847886e31b042ff425780da095a14ac09305290a3e049828e8523024c148435981264182149c09305250d56361855086a71b04301431f8d86154a184c6c30aa90c1e361854e829f01ac0a7415180d60542041c06901050536035814c829701ac0a543058d1e1712181c68f0b990bee34785c885ef1a3c2e542f18d82180216dc6c10c090b3e36085fc858f1a441aa42c18d220d62157c69106a50a2634686bc850b1a3435d403588be00d213ec17323cd091634f879683eb01b482941dd800a340a0e8c0051a0107160028cf8833b001467b4199800a33ca0cbc00519d1064e0028ce48323001466d4149800a33720a1c00519dd04fe035816f21e9048e2d98032820b01ac0a441018fde1db205fc2cd01ca0f4c17f40bba29a1d8205cc08903860e9c08482d703f60a243b387cd0e86064a056c5770af2136c2aa409d87e61b3c1f54035801a1a0c33b803521760b1a01ac035001a43fc36481b301ea438c88a800c806b071400682e107ba0f2a006c035001a388204bd0cf04fe445a006c00d006a3862006c0b9001a067c0d0808d031e1a0c33b90bb006a0ddc09186c5013a1b241f6813f0f5e1194231809723c216046b28063038e02ec12e89cd1b863514690804301b602b205dc09d006a380205cc0351c32003404e8035038a02340c786830cee42ec1bb81230d8a1b241f687af08ca025c8f0825d0b0202e42c08e011b4a071c03180e507a644a486540b9811a42ec89d8142812f00340c786830cee42ec01a837702461b1404e86c907da041201ac09d001a42ec002803519f238cc7038d6d04c609a495280631bb2371c1af81f704861d743e68719012e0684693809f810e036c14f80410131025e006809d006a001467c82631bb209a46e381f71c664a9485d8d6d00c60d7c1218755100a1dbc341867706fa381c0c781230d921b141f88dab01ca0f4c54582ff04fe0a5c3948df2806b063c09190bb01221b2433786830cee1b1c05d826304d20df404b80b903420604162819f0e520d5c01a8d79013e273405f83d103d61e2c04686c3038e04048658487092611942bb8ddf06be278a080c0db1a6102fe33786770d8a1adc1d1409f806a1b1c36482c5012e1a0c33b837d011a1b0c6e88d431a3e37046f491f500860a740fb824313c61d7423187cd0e32027a05cce3d0d8a1b241f890bb0d0619dc1be808d031e048c3d7846508ce42ec04b92a502860244361819d0202043c05c8d9f1b3a34ec1af81f70086090c00991090eb902e63618091033a043c0e392a52176025c05c80e507a602fc865871b052e2014394874503aa055469e82991a8102e604b8dd11a8637048fa81f721e602e20a1d0bb1ab6358c6ae81bd01ca0f4c865829705321ca46b040bb800a) (ReplayFast.packedGroup 6 0x3b2267bc447088a33ce0348ed48853009400a860d085111a61ff846899df008485a43db819a0f6c1e64ced8ef60d1a583c59b0b751e2e58386b480070044001878a99d318341824ce78aba22c2672c6110dad338e034845c8e4f0cb43934cdd80d23b5c2e98ec8902733744094ce180da01ac0348eab1e9e056c7c2481399c20e7c0368ce91f8a01ac7b58ce319ca338406680c319ce07cc7cf815b071e204c1af83cd204533a6674806b1ee133a6670839f19c613ec672815f19c2339c1c7806d1f7e0334409835f079a4072673c3a119c1339603580691da63a7427d8eca8eef17943bb85e699c701ac283891a99c3405466ec0cf00d615e42bb86a109b6142a66dceb702ba3a4a66bc1551d25335666a815b02c23c9266acf2b02ae3d2a664c0cf0186131a662c77b06911fae30882350fd60aba652c06d00d60cdc1bc4ca3905215744104ca18b4a179235dc6bb0329070e0e081c3214532760fb8c9b85b20652385c4b10e161ee2024c04901d6020a63fc62f0b5a177a63ec0c7018a18f263dc40107ed15262a490b498371374602c4090d1505be0b7814a8cbf016422e84288cb7196c366865e97bf2cbc2b08b2097571644545905a8bef12942fb840907d5159e2b38778973b1fe43e985ba973716742d08c2697331a543574b558d521a2a5a9c6e321192d0e351838f05092d0620c8b378b3a16ea59ac38312012c6620b85ba925b1b0474082ef0c6924ae2d283048fe30fcc182805b0fe1249e2d3828b06e1247e35485049217185c2d085ee88431084211803288f7006423d4747812a024c3a347db85e619122e3c5c70fb5227604780930c2208d4161488b84560aea2b2c22b0581134626885651146222a2b2c55d1109134645184d10aca24ac2ae890a90eb0ebc1574839853e3bda2b2c565107620e444e88f89073159441d855d0aae23c22b2c565122a157447744ad895a190a2b2c8390ac6159418fc09501220c7a41cc875076613d443e86dd0e2a032c06483cf0af20fbc0f1809301223dfc7fd83a7107204e47a94565924e15944964875914621d2450c1ef07e9134626888a311f21584450489d8ab2247a438c60d0dad13464388095012222742ae8557104a23c4833883b063e0c243fb88ef0ac613443be9096913b023c048889c96170d4c16d86070c752c1e3fc877b054d2c06297812121592bce2de877f8ad61dfa51ac08f012206d2451c3b3011e0244451487590ea21c62ae887091a73c3414e8fb2915316742de48a383d606ca450c8d30aba232244bc69d146921f61d9808f004e005c048839d072604c40da44638b3a09fc23185f290ef21f41de88a88e071a641b286b30e06200a439c26707e91f2634887c89077025404884db06111c564498027020a0544099808f012221dc38a8897114220ec36788729143009c08280c9011e02441e3889d8766078c0d9483b90760ecc0f183ee912f023c04886d510e72bcc0d9483b812a003441d8691214d20ee04a800d160220ec1dc8869160e385c36b4869811e02440f281b290772c0404a88691076227429388a30ede22842ad889690771a64198808f012602441de88a51fa23c141b281cd0f0a18140d7877b0f36046c1ea8349053620ea434c09510e2149c43a876f10e6156c4344b07960e149c44e83bd10e12c1e45183bd10e92c0604980911efa3f4c1d38ff8914b1a6419883bd21451c56013810510ee224c0a880c916021b5436783b907660edc1e3871490ef023c048817702e606ba38ac095011e005c0498ae310ee229442783bd1fa23c1413f829d12761c547d64b01811e02448728af3827e06d2571c6a1050921361d8884c95ab1a8436e828484130824105868a94a3022c1648a50956b0ee45f44495892a0ffc2e9843a952f0b741548201051d2a560268082952741447e385d320812a4682e86b0951b158461d4a8b80d6141a542c59d0b7d235654288ab08322352542c41b082a22ea4f7c561183527ae3cc85f093d319144f1c6ff0ffd27363d79056813700dc240809a937f174c76e497fa33e026a38fc0450e3d25ae04982e701a525a617083cc928303141e6437b80e20dec384493f80c64b9a49cc29b03f6474a49ac05b006524ce35089258db64262491c5af0d4e1a2a490c0c7018a18e205dc2c905fe02ec8e94917859207e414c8286922704540a84901866e0edc16348df85ce0f1a46dc0ef2261221e44383f49113129c28648878e9a1662428c59b0b79213618a83f4908f0e7c230483f825a0b1a41ec22b055d1ae635186b89017136c1aa48098c0e1b5a403c0f10995201630187e28ffb1b6436b442f8c1a1982212c425003a10ba3fac0550fe3100421347efa13219e41f945c78b8e0d1a3f5c68705ed1fa6043808b05451f9611a83568fbf1aa428747dd8d520dda3ebc3af04620b023eac6e30b211f4607c875a8f9f1b7c36b47cd8dbe12f42cc47cb8d0a0fcc182805b0806109a3e4c3af0dad1f0e1d782c68b2707942c943278f1e0c9c15347c18d5205141bb47bf8b4e0b3a3dec1eb07dd1eee36a86cf0cad1ede370832307e91ed63fc86b28f6716ac2d480328f631acc3d7d11d07ad1eae0f480d285470be415147a991b6158448047a58ce20dc23d1c5a707e51e7e19783ac8f3b023404587948f331fec3f14797893e130c06947958b3a17ca3c9c2e7079d)) (q (ReplayFast.packedGroup 6 0x1eac2b8814a86f7035c1bd47238946152c2bb4681822a4582329c3b50fd518d61dc86df1a6518ce0ff82568c4b18cc06886348b9b13643ab4563811204240e091008a0f145c28e852318b510a634a859b173a1ac21f1c3e311ea146c47543e38a4e145448843a59a1e1ac20e4c5d31935000600083e300d6072422484431a2e3d920e4c06b00d210f474d84411a2a3a5a0ddc6250bc503660dd80e5127d02668e991ef14a1017e06c8098800b06ec06f803900bd000668b80010e9e0f8a000c3e30392110422280690002345c7604001800207240ac83e309f600141d2842903ca141c488853107422462283c06b0a0e158c40985cd0a4a14ac494442980d6209c28385630b161a021d2c15909f6046c21e806b00d2061441385070ac60e94340856d1a7634b42148cef0ca51a0641488130a6220d2329c11b035d0726000811b087a01ac03481c90ca6061468a88211d86105440e465380d20f8c3298ecf087e345c7614653887a033c06183e30392131c034858b15163b4c27e81e5104d072603483e3000210f4061815302aa3a9c68b8ec3087e3b3c32981f30b162a2c76984fd0391194e0f58cc8800b01a468083e31a2e001475b44298852033c0618015098e132455a87ce87c7345c67a83e28c47158440e458f85f20f622c4c26507e50f8e034800107c63b2421e8589004a005403484ef1a7d1626034806b1d32056408d86230b123a0c2c78ea10342194a2c7c43d00d201ac74c81590206070409e873121d60494022858e8ca70614410458980d201ac74c810319de3a840e087230b11188e03588eb0a0e158c2b688130b9b23d4298890687c701a421e83e31d8e3b24225858f9a2a3afa2c4c03f02490f8e000806900d63a641f185891d4a055408d858900d201ac76481851a3d1626034806b1d32162c76584f91d910f8e034806b1d323b2427c85190a3e204c49443db80da1a942f243cd887a23ea1b0c563019e01ac034802500421a0433b86c303224b5c85b850f09fa188c48741c991d61054465407186be197202fc15b0e4900d613f83a8800b11242208eb080031624035865300be11247b6843d07b600d4329800519f2017c221844900e235242b18a8b206e3d147f9842907c600042c7815b1f4101c60368fc680bf01b47e0806b1ece00d47f783db0ca633e40028563087a017c0af815b1e82394c7cb83e300e2163a02fc2cb0ca603841ed81c919ee33e42b18a8b0e6e4aac1ad836106ba017c27c882707420e6448c90ab10b5017e002843d1e82394c80d83e300be1b5c038c42919e9017e06686e30799000624b805f039213f440680e10596173449f8707000201c267bcd010ca701a476a83db0ac62a2c67b80691d990f8e36781ab0b2905f637186d707c6165201ac069006a3a3c01a8f4308923d1201ac3db006a16243678563087a033c06181ab0b2a131a01ac03507b6158c545843d019e030c035806902fa34446808eb31d263adc67584410ca63ac426684290b1e062c6868ea29a233504683cd070892111c8064d07a0061144800417d8b120f6c0be86cb006a10f406780c30ca6132267bc3db09ee246a67ad02f089e41020bec43d02fa34b467a8cf38e9e394c2278e428e9f110c224903682fb158c21e817d0b2a33242c4c0690b1218843a78d211d8d1d3e2248ed08b1333cc6a18d2082fb00d406780c302fa0f9c0f9874f0b210f6e67b8d111a4a34f4683844708920f6c825843d088611246a48589000a40dc21486d70356340403582651f6a3e847b6803b0eff037c0ad81bb0e4b1c9403843db9a22349469e8d070892351c0d5806d00d634047d08fc71eda3fcc06f815b0376197416592ab06b60f6c81245c1842a0d2c3bf85c09a8f10f422184491a9216246a38d449a9334b47234d478892110c002843d0dae10a481b4d458892350e223904a9a0f34f469090411a7a340469e844f1a4a410c2c58589000a10f47cc902f1cb2350c21486d71a0e0f6c80f4d0780d63d9c0dd815b01be01b46838fc08853033c06184290991350e0358f670376056c06f806d1f82033c061835b0cba3fbc264806b1ece01b47e08651208a0b6439b45899a8634842c490429a87111c224904f0b12412a6a0c0691d663adc2228eb49a7f109c75f4d3d99e6345c69d477189b21dc269dc0691a6f3b342208ec49a67183c36b4cf580d233fc67a844119e10e96067806b074934c60348035032d34b601280150d1e10aa695c021002a1a440984035819e01b4034802525ae00d40e248fb91aa231420b88fa9a531c949034d2599ee204c494806911ea14ac76a8cf7102624a447a852b1a4a10f40128015084e110c81b4d2599ee204c49488f50a564102691c7f90ef6427a690d03f08a24102688c0691a223a2c21e8f41089e345479d4d1f8a262082688c43d1a22110c2248025002a109c79e4d1180d234442208e891a2f10f468ac025002a109a688c0691d19343e25987f69a1b057427d88269a0707340c24cf78afa33da67ec6e120c933de681881319ee33f421e806919923b3a685c5a507e5342634286790a15341e16b92aa9a0733dc681843d019e030c263903e9a07112421e80cf018633dc263904a8bcf1dec1a545e38bce19e42f14d01a02211248024cf9887a332267bccf908a233dc8204cf9902633e467ec5310a4a241a67cccf700d2) (q (ReplayFast.packedGroup 6 0x3148984a798ac229e2711c017026228d267ac61719e9312e6b98c4a9af71a7c4924c4f818e15ea4f7c9ef0ab235ea4f7c9ef189d388620c8bc09c3b146c61f4ab7958e158455b43138dc20c4c1fa45c78b8e16f26e6c6a50d161cc62d787308b6316c46e64e19810209ca39bc6a50e6d385e26987b49abb1b846ae4e158a36149c50d4e11844608bc0194e0d8d4e094c705c5af0bc9382617782eb0bc5381e2ae855f180538161ce87b69b931aa46e4492389ba248a04cc2c901311ed634c87b49c071abc82e88a8936714bc28a89b29c03157c4cb4349865a04841a44dff8aba31ca6fec18f036136e617c8db8943b155c2ae8a1c9bef16742f8439187220a126facac9134e04e461f4df18c261b5a6f7c1b10366377602881309bb7376c5e2851d13192f4e6ee8bd30a2e2642686c6971a1937b606385789833306462b4deb8a662f3a6f4c399038137961ca81c09bc708c417d4ddf89ba1a2a6eec5130a5a26ca6edc5190a66268a6ecc12f04720d5a6ebc0ed071f01540da4289871e0a226eac2f90c8935b621182fa98bb35b462e4c218ac2308253bc55d0abe29aa536ca770ac229b2611cc231ba715742af8c009847316c2b08c229ba3128c1f54bfd8abe2ff26e7c5a51a79373612685e49b930e348584dc78bca097422d4dc58b4a0bea6e1c6a70bc937063068d0a9b7b0e740c64db983a60f62076c1b101da06d26dbc01b0062109a5dbcbb70abe2f1a6dac233060536c617c86fc9b5736ac6d24dad8a4e14ac297899093d727ac3584ae18ab215745704dab8a5214b45f14da998ba14c45e84da798ba14d44d84b7f96fe14c45b04da5938a264c29289ae9a1b168430b8d649033000440c483f9b4e20fc6868da49b4f36ac6d48da69b5730f462d851f178d36a628a852b17a5369e5f18513190936966238519179d368e34c869515e922e62d5822505ed22ae00088ab0abe22e26d0c4a31b11367e2d086170be136762f285df04a218e26cdd131036d3666077876a9b2b14d428d8531131d364e06081f321c936466c885230a6e2f4a6c8c9910a3e26ca6c7c1e1036e03ac0c24d8d8d321a5c5504d8b85f20f526c4c40107d533b66be83ea946309742f14a0f9462156c507466788120c12332d05f0ff2199c67645c78cca171a64cc1050a1d325e64b8c198abe155c60c4c97992e156c60f4c1d9932155c2af8c1c9b0f157c5604c99984a156c64c4d85a0ba1aba6c1c5ab044a0fca495c60d12553606352868a95e72bcc1a54d7f893a129432d4cab9956157c6154d7d8c1a345a6a6c60d1a9935be5628557158d1bf637e86b098a318346b74c4d8ab62daa5fdcc4d0ab62fea625cc510ab6300a5fccc4b0ab62fe2548ca91166d35ee2ad8c00982b15642b08c149af3351c0574d758ab2157464b4d738ab2158460e4d6f9a2e0f0a3dac32d0fe61ed26b6c561184935ae33686710bbd28462b08a109ad315845264d678ac229ca6b2c4310a3e1acc3ff85810ba9358e2cd869520bd357e19286609abb0c8c1f64d5ba3da19826abc4db123d35162d286a71a89036608180d88ed31da482b4d558db22d0a21cc3250871353e34a86b0980b08541a3c32d068d101e2038c049a9b1b6432b4c818a2a149c6404d4b897a195a2ffc5ff0431352617982bc9a8f12742c84d4584a617926a1c3191a7516de20485b69a8312741f54d3f897a348a69ec6a50bbd34ee11682bc8ed30cb43b447e38d3e17a22f3c5e70d65180e3f18603166d27361de89cc9183000446048bf800222fa699c02d005e0a5406892d494d314ac5344d31805e00740984d2d8d1a1b6c36b4d2589ba00ca691c6df0b21348612985e29a3f1a9428243a58b421a541d24d1788121004182420b841608041f94be18a4e14ac5f04d118d0a19e42824d0f894a18e2350c6a10a092076294881c9a1b146c2988bc48bcf179c3fc44df89be1a2a2f9c59d0be62d023efc4df028e1f7a3fec68d0ff9340636f859699fb19b436b431b86360b1267cc419203120163cf90a104f517ce40285f299ef185c6364cf588621752677cd2320ad33260008852993708b41814beb845a0fca49fc0011161249e0408184840f081c1728294907f1494293851117b520762928511131d1fae28d89a28faf0ba431c4149829233f2385c0e30e15045e08681168e9f037c8f4413b838e04ea35bc697103919be04787ea87bf1d3c67a436183ca1652170c2e12605077636f8e36826704cc35b41c581ca19ba0e0c3b7107d0676305892683270e4c3eb4191811202346c78d8d0116360c8f08d8124b6366c33f8677127d052601186c1019a0a5401090b7226e01ac0348191029204240ce80250d86033c96a81c5092234c4036819305960d840ee857b09ea070400691a51c4a0f7c1e747bf8c121efa44ec3b511392b8e36d8ae2966b04b459a435985ca0d625cec5d300052946044808b0f3d278e25382e901a524fe2e985e90f510a9610a82a492531fec3584911874241f2487c56110a923ee42a856110b1232e34385e490b7169c30483f2906b191c4f186b49053038400146bb853202fa001c0030d75207628a84d30a01204e34d8697199920365f5861717d918862d285de8a93152476886211da915266a28d2086f700dc1bd4119823215223f5c06901d61cba0a0d0f102811cde34584050e6316c4019472583ca) (ReplayFast.packedGroup 6 0x16642ca80b7035d0a4636f81e50b321e5c2ca41e1864a1dac1888323027a1b7c849860d0d1e342c1f9867f0d0e19e42d587cf07d2095c027805904e60e8c0f281af03c2391a0f3c0d3097615bc68041e183ca392472d413da1263ad430687cb027a35140f08ecb0d9e079c0638c7d0cb638d437782910dda06cc85a8d7f1b561aa40a2850a83cf183409e8d4503c23ad476586cf0d1e079c3e5876b052208cc169838d06f620fc808437b871a109c012802b123e39a432d872f094e2e24127863c852318346a28ecb0d9e1b1434781e707e61a1c33c83e9009e016413b8271036e0e341278dea83c304f46a283251d6a1dac1488311064a0c8c30687cb03c20994808883f123e1aa42858f3b028a1b3c169c1f30dd9078618883250646424c30687cb0d1e0fcc33f86870cf20fa400b8015009e01640f08153071a0dec0a283cb0fb907860f0864f0c7a17dc79d83071e9d07860698f4f1cba3b747b2413da12618343e5868f0caa079c1e481e10466170c1128f53084e1fc41a0802b027a00345f982d30e6e36ac6bf8c1c85a7183432a81e10b861fc409e8ecb0d9e1f2c34781e707920034849822506821a2c3558d950c7e30746bf85030bce3f9c80490031fa63fe47ac808d00ce124416981c71502035463e90c90cb603c47034a819fce1dac7348e071e0e403406e90c88bcf1aac2818693041e096c13483a3177631f46c7811b1846179c5498a7715012eee734854883c31a3c30681e71a160fcc33f86870cf216ac2d383e91d96015402780590d9e09dc13881b70746095c0f080d105da377a0f3c3b30dc239b433081e701e23aca32ac65504ca2fcc80845738ae6034a32aceb5064a0c4430687cb0d1e342c1f9867f0d0e19e41f4804f0caa17dc3278f3b176f0c1c60e4655983a3d9432a85498a922edc2ae856117753d9679d8657060e1274263437b907e3c1c1bd8fd3053a3eba7a9c0011185089e2d5822707e5082e10582948ddb06dc0d9810f0dd937ae72e86ef1bd53d3e72e8e5a9e830164098433f867e42d279ec83b1d1a00ca79dce690cae129c31e4e9b9d362ed2744c6df03ca3aca6efc4c70cb532363548dde9027204c646423984723a2277bc3b7036e06cc0948ef69e5701640d3842708060c22150c27f054139262b6880b0346165266bce490a2a14ac5b1480b8ada202a626c5591899335666a8ea319ae3a122b3c5670be13c1614c83d494bb297c2b08a5c89bf1a9426f4ef7812200ca09ece9902793b7636781b69da718341f948399f9a20e47d34e079fa63f9c14d8f069afb31f432d4c5d9c0e3172588c095162131466288d7d1ba235fe30687cb060e35fc6764e538d86395c5aa4a55877a295216ec19b1ca50a4616e829096ab136c5aa4eb39d661b5a768c2dd05c60dc275aceb502793b2e7368c7d0cb13b1610082929d7704540824eb58c1a169c3f88e98900b09fc4024eb3a3a206ca588c40100652c3e5878b110a562ca2587c527161d1e8e1e185a908020bda09ec60d0f45040e081813c9d630b9c14a4e89876e3a22752c3b70d0e34240e082c702520412750c1a1034a063274ec2ef0c7919767d08ed51fe63db432e8fc69d033a045254e9b96be0ef457e4e998b4e18343df8353040239da74bcfb91fd23aec7c9865d1ebd3a36271819b1d1637441844e8b860e0d541f5819b040939b63308e6d0cb13a261148e6b02520b1a5adc3bd16b53a0e586827f17611db63b681829b2b18341498e770f7d36466ca8d90961f14c45874e8199a209fc5af4e7d8d52137a73dc3f30d0e0aba73bc3530c520a3a739c3f30d0e16a42d583571ce304a401949ff9406149c4ff4e6b86720cec0194e57867a39aa504c06d019a395a292ca09147214945124e6d8942131a735c33f006539a624f84c69bd718f432d49919322263429a8bc6932314bc29389909b5715e4253849f0cb536966d58da51bd6316a733c3cb06e931d68ea800c931331d44c44da9a16a06d25f9cbf317cb2f946d44e638d5242c2730cb3304f629f25d2cb5f100a2a225c4c14506e50dee75b837b1e0d2dfe09682c096cf247c354868906e92d965b28b67171214945d24b6596fe14ac2938b6497e72fcc63c852519692f96295852717c9397e7fc8fe707a63e3a6edc3bd12e9207640e8dda8ecf07dc3b341118222044c3454e5d818e07ca72dd0b5035d2fae2d3860b17d5395e03583cb06e5394e2718354991b1a54646452d8c161b045a945139cae394c29685131379395e62489b10a422f424c4c989171139560f287cc98eb31d428a8c750a5e25f2729cbdd0a2e2652728c015004a01a4722c42d08b539060e6859895e7085457949b79ca2145429789b69923148c4d64c7596f6148c4bd4b959c8a3904296851717b5275663a89d50a2e32424c4cb950a2e26224d1c52b0a6e268a711c0271c45253672985150a5e2532729ca1b0a46252a728cc430a4626aa727ce4d0a5614545004e4d9436147c4ff4bd79c9a14ac28a8bd69c9b2f2c28f8c429c932d8428f8b7a9c8f244c0c24e45988e26bc2908bce9c83264c28989ba945b2894516851712a138f6082850a9633167458c4e398d322bea71bc9130361210600088409c6b03c43b54e338b3a17ba718c275152a09ba717c26903091ede1c987b69c5b04e47ac4e2b8d4e1782713ce11055d388620d8e209c4b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1d6a645c6d30361273e64589cf0a2e31aa6efc6a50b62382c0194b9d89322e726ecc0d700e936ae17482948e0b0ea41de87048e5718e4395863a839312641fc8441039124be24c81c890bb24bc427821510b91c662a887189b1f0ebc1a883f48eeb0bbc31c41db83b6151c3ba4cdb99b6059c0ad8f589b1336240b3815b1ea93626748815d1d5d35fe1d981b2886f0ffc24884369afb12746c443ab86620eaa6adc08b01123b8a05dc1f9053202ea6a3c08b05920a64865407980f21662694c61106090a2635182889a030ee43058d2c8d7f1b6c2cc4115822a052a008c00b00221afa566c60915993316031806506cd31f6024826c98eb1b543304477a29611dc26a810298a304340a64c4d82423312332c56f1a8e0c1a331c1450315171e33286630b8d199633286b097c30bb43194bd7846216945e5c2af0daa0fca4a7cbcb129e149c4a54a39944a28e42948950979714d42978a1e945b25345164bbba03e3fbc78a846705363f7247ac3af11e92e961d7823111e92e7e238830697130e240f1809c86ff0dfc85248f586fe1c422dec59d0ad6161447a85bc90530b2c4144b7f973e15745c04b6f8a7e1412030c061248510d624883ff0869160e2c181bf0e9d2d9e1fc844109de107a3ebc5fb0fad2b362d38370957b01b42f142418482175a540c49903ee0722197c32f07552316467855d0abe2312534c55d119d28260ab81551d5124ae036806b0d0e19e41bc491f865e12ca1b1c331077a0d8a47acdf7041e09e415e48d18c1e1b8418e8658919f23442b088f49173082414a483d876e2dfa3dbc3af0f6d1bae1db8dd88723184464d43618db60d82113c611044d05be086816e85031a8c36d8390838706e40e140978502025a24ac0df1a51091e2e9849521a6091a0e4c5d30dd60722402c04b01051f761da883c8f771d3432c47af860a360c2104797959a158455e475d876a1b5a213c059084d1d6e07d91b88e6f1ebc358472585c64c0a364cd5b0cad19765f08bcb0a62315a32acf371d6e055c7ac431b81420c6a01fc68f0c1a00fc1db82311cf60fcc1c983990cfe1a1c3e78dd91b2622ac739464f8122025418445e787be3b522e1c1471a110dde1bb825b06f915fe72b8e7c815b024404a80ad063d144e188862d0cb50b4e18886290cb500fe306868f007e0ee4116831906060fcc162867f0d0e19e43ae4291989a2dbc2b08b7c849715642b088ce84070c0c1f985a9084d078687f800c827b1a1c33c8376816f092c106403f8c1a1a3c3e58eb5007e22e46da892b06060c1433f86870cf216a405b813d0dbe196433084bb0c7a032406682031d1a312a09eceb50c1a00fc6da892b016e144c34787cb11720c0c18285a9027a19fc0f08ecb0d9e0b4c148883f028a3422169c2d30dda03146f54513a2622fa46be42918c1a00fc49580b71d6a1a3c3e588b91b6a0c0c18285a9027a07fe1c6901083cf093c1e5413d8cfe078433c8687027a1b7c32c866118fa12ec5f4863d01920334176820303ce079409381af022a38bc0c341e7874638c20f0c3b30dc21f3c76540b78c1a00fc18286790d0e0c0c191831104b2099473381e10c1a00fc1828db5052202dc098810d1a12144a05bc2910c1a00fc182867f0d1e1f2c75a88b91b6a24ac181820f0b5204f43e786df03c20c9489883110cf202dc28981e70b1614120f3c6df0f76079c2c840b7835e02dc0c78ebb1992230468481fe8523183401f830304ca40420f3c5710c790786306803f0606099412c831106460c1433c86871cce183401f8db5060609941338311060a16a475a88b912561f2c09e86df03ca078409382050c7a195c0c5859500d61c542bf41e183ca063209ecf53183a3a347458f3d040a15e201fceb50c1a1a3c849813d0dbe078462886590cc212ec0f38d450c7a3a74127800d0f9e00fc02c813103563cac1c68595171215ea01fc13d0c1a3ad40f086df0cc212ec32c81e71a8a3a7431e824f001e38d484987cb007e0a442e1858b123e144a2e1c1af0b2a42d42b68512852307840f38eb5027a1b7c3068661097619646a28e9d0d1e314400687cf0f960a440d183418612312a148c1e103ce3ad409e86df0c1a198425d86591a8a18f41278e35001e3a7401f807906b6424c0d790b51afe15b40a5865c807f054c1c681e5171209bc0d7820f031e00fc14881ff1d022e920ffcbd71c9e017c4028b3280bf14ac28a8bdc807f3c1c7fc8e5f1f1e3cdc703803f037a017a0f3c13d0dbe18340f086611c6a12ec32c8eb518a2424c3e5868f03ce3d0403c837b07920e8c006827504ee07fc17685c3068218f4281c5dd0d150dee1d981eb036d079e09e86df0c1a07843308e35098612ec32c8eb518a21a3c74481e71e56312a148ca7d14d22a220f3c1e50dbe1654347860d1d121b2468a9093035e024485a80d30ada18b43558151030e0614134807b07e61a1c1f441e19a2a04f48498323064a07843b5850303ce1b247a081e706220c9419186df0c1a1a3c05b83cb05220fcc343867907d2005c1bd4291a12608cc12c8265084e0dcc015814b0e4a2d9a0f3c311064a0c8c849838d1412079c213802b0521079e0f2801700b206bc0f390b48a071b7c306868f0dae19fc3f88c7483c30c943b58311027a1b7c849860d03c208cc213802b004a0a447a080b706f71eac25d875a816f) (ReplayFast.packedGroup 6 0x376c4c546338c6609da47ccf8f1d46057c7a54751929e28e2124c2490ea123de73f85779cb2174c6f040a580aa01ee347807a80371a3c00d80a4815b15dc05680d2900b03dc40248f38db22442478cad316660ef45c548ef96762b7c1de8b9691d32f142b08bb891972f442b08bc28fe31fc421248c984a609d2394c09501261ca245bc8b70a2a149c48a48b791de146c47c470585f21c12446d05721360ea2125c2311b81007e0478091003e06ba014c01700522232013c24b11e2156c464401f803e023c0158027002e00a477b8130911b0c6411d40ad8d86032c0564885811e024c36686cf0585201e30587468ffb023c049822b0fba097c15d47bb8cfa1a1c2ef47a18e960bc2396c27f1119160e33e88ca8a9f03241e5453d8196032404a8093161514e606580c90c72091431e44ef8cf219f45e5449b845620f2239c60f0ff9115e6c28b36883f024c04a872c88230ed411582bc878f106c59b42e185c239ba08fc11f14f50e9e0798a94868b1b2c368866085c3111c72c411f883629c2082d2cd0bc1011634c91af068d004e276869114fa004c0228e01002614d43468dd300270b840098045187a1a3462d89a50a6e26440828c55023e04746a787f90d1e314c5fb859b0d1a316c34a88f311ee10a482f8411068a084c23c87f30ab6124a170ceb311d5004e022801305c2263434789a7132e109420b8e4a85c31a3463c853717a1004e02289b1008a19c4346869102c6059408e811f05c2004c6208e291b6634140f582631b860e8a009c0450d1a311c3478c3f1cce25346a788030b92004c179831507b22622009c68f187e1a346238d4f0ff21e346b18213068a083c214859b0d2a0114733894d11da23a436986d1057a09e45fa841100262c943cf87f30a86126a170c0451d6a1f44347868d020a31dc6338c6d020631e46b18e67041e0b8451341039d9607a408142e18d2a1b4c368830b057a09e414589eb18e507b6177875a838b07ac2ca417787fa11cc00987a10936156c20f41038d962eac06940d9884a392a03dc40108590116022805f873a38a2022c04500be01ec081868f08561004714815304d6060413181791cb239947078db31bc235dc046849105960362081c1030277392c2208e588207392c022805f09de2f14714866d0ce605e4285407785b20b2c709404580be34140c6804502a60f7c03b87090e1a14f42a78e4b1cb213bc09d8b66808b1a3c01c804519e1017e02f81028277157c29c410382a610f40408d05007201dc38685470e0e440c08d810302763adc72c845b086a07b4732413b823639f2081ce790b0636ca02fc081087a017c0a9811b0cda19cc09d8103038a142c0bb8e1b19d600e403b8707220610d470f83a70946201c1708456874f1b4c39181b485c31c1c881843d086a046c70f81ed8d1e1b4c2008c7b085a152c1c741c5820619b4339850902ee38a2081c68d0d1e1a442768b7b188e30fc53a85c70086040a0bac0f90589040e3468c47039a020421e81531a0a38a403b838d02ee1c1c5618d77224e1c541df8102827715f4040843d02a6341401c80770e1a153c276853880bf1b4c09d81751caa017a0bac1ef1c09017e09d81ed0cda1b2c33982e100be3acc1d387bb01a60f1c284859502ea07123ddc6cb0ae212ec2c843a78d1e02440498017005610ac7258d971bf638ec27783a711090f1e02f813b023615b4336867303ca322c868850a80bf1a3464a805f18910b86170838d1c510b861e387bb05c10f1e06483c68f77000475988b685c307b436586d105c21cbc32b86cb0da21eea170c13b03da1b2c36885950b2212ec06982e105de19620c6c68f084904ee0c6813a8e2b1a6439b413b8d1a20fc0f6811b0da604ec7028db316ca28d438a8eb31dc6034a38ac6cb0da20c44707865907a62fca09dc15302361b2c3688ea91cda0f8c18881c50cb205d417482ed05de35dc6fd8de1027638ea1f1ceb30cda19cc5b7418d83da046c36980811d1606340e28a350d1a034c73d83e3123107160a986cb0da20c4432c82e905da0bbc6fd8de104ea38ec09d81771aed06360a9843d0102341401c80770e1e44fc74581ed0c7e046c36586d1031a06146d9838d00d61c5406983111c1e19640e28bf385de38ea0f6c1ed1abe2fca0f6c6cb098607b25f9c68d17e53b8e759866d0ce63b8c2824e6d8d961b44759866d0ce639b2678c42519e13b8e36586d1093e421273dceb31cf6034a5d5c57117553b2e75986cb20b61662722cc550a6a26a24e1c5270a5e270a082ceb30d1e19c433686730bbe1794285850504a60bb425381050e2a006401780d300fe39126dec1e31b79357e36586d10982357a75bc66d0ce6141424f845c9d6b046c7544eb38cda19cc035850a9d531b4c51a4e918da606da745c4b908b93a26188824f04e939f6645818d030a0e3448947d18d961b443e847258e4a195a3e8c4bd03ba1f443e64e7b8cda1b2c3688673018e12e4736d0850a0939a607880eb08b912fe36584bf03db07b42cc46b98c1616b41b84385870a1ae24f5c5a10c2e27aa6a4c3bd07520f5413c8d489ccf08542e349b39366269272fc22d1cbb18441f9457f8afe00ca392c4a70e49396e30686569caf09bc1388081074538d61e982cd0dcd38be36186d69c0f2d042958d849bef129c3ba471187021c426f5c09305d2)) (q (ReplayFast.packedGroup 6 0x1641c74e158e6640a207fc91301fd11f630b847d0c8528a670a8a290a2a287a742c09101a539de36585909ce740dc820843f2095336e043808d1dd1324634b8cda8aff022c043808d1df5077630781dc80cf0fe40334511991a15fa283c5070a21126624c84fd09f2406a24cd01d09f6408a033c0670932460a345c6c30d1627ae27189ea9733079470949eb89c200ca4f1cfa51f32174c7c345f18d621fe43f089e9053217c205dc6950c2e353c2ed8d6313d21ffc05d86ff01d2190a320c7d30fc22cdc241890a8bb71a544f541fb83f619022b2c3b50ac9071e28a8c908283071c1af81410bb517be04989e288fb11f42f7479997321e646cf4a038a56149c5014add809e10b2568c6070cb1258653f851514f925765688add12c214544ae4add8a2e14bc56e4ad192b62b0c2918ad0996b31e42948cb4932703f4266451d89ea36445f1851d1325392604580871df108de3088237044e1082480c38112012f6e6c889bb17b614cc6424e2d89ee13e47ae4e0b894642dc01792d69c0b19f434385e084f7083c13d40b7851a16d405b420d851a0832700c4af0c8d31d6743815f1e4d0c163678c74846f0c143d982370605295652a8a5a9bfb136c2844dd99f760b447eb43ab877a0eaa6d5cf2d14123d326b2c26306f91bc616486f084131a1c33e86830d1208241038dab0bc1336e34c8ade92730b2c49c45db85ae176a3a2c02d19b50c6e1d9831a88d3124423441c58dc60712245c48b0e89356e3528e0097e703f45f9449b8732126a680c6c11a0100de01b8dd89a871a9470547d7894a1f5a409c6ad10251d5630487549a77021c6ad4d2b876e39ca672c6971ac9158e0318562848f0b641234cdb80323a325cac6cf1c91045e00c811696ab1b0c5aa43db87b62e52666c6111a8518ce3198274961705fc40247c98f922c2c224844508823b023e4c7c9199a113c2258ec6999b40ac2288ebe8f931f248164c3d877a2f125e9c1391c0921c6347887088e70ee423945df8b4a32842ef82ed14f12f1e36d8284978b0cc444b428182960a040a848878dc60ecc44387bc93d327a43584a79894e18e2537c11b1bf91c5e2ff8716937b0e842324137826e04d488049a58d1e33924d1c5231c59263e3078b52931b0d8c16883a8925736742508d3c903b29e453747c999b640f23c0c61107620c5469d4733999a334c30b8cd088df15cc23780d2801f183c1168dc110b6003c6a14725989214bc4de465f86a60b3c174863a8c971b8c3e443db87b6192628f89a287b70f6c291852f17890f6e4c68515131d0dbe392866086d320745e98bc7134a148461e431d81f207ca189c50b021a38f2175c13906cd0abe175825682931b741d78397055e19f414240ff8952060a02bc3310fe5008e02b86cb00463a2c85983b305de0f3c1c3814880af0bbc1e780231d160bbc74290b3076606dc087919d0122129c08c80570af21b8c74986d70d4e03fc345836902930c841fa405785de3a1485983b3036e043c85a80231d16467404884a70d520524399878116aa0dbc1b48e0b1ca6012c02b827282930bbc370831310121b5c1b4863d01fe2d52011c2ef1d0a42cc1d981b700da01a401282ef094e0c748d98579079e1aa439586e1004634ac0a486490c1a197c22c8f52863b01ac1d984a70dc63a8c011857b1d6634241ed8e92804701b401183b305de129c2a583cf07120fd44958dc30e663a7418e864b1ced3a8e1d98d2b1d2601b417784a71ea60f3c35387cd0e553a4e25387331cf63a7207fc7310f02012c324864b01fd3a2e177872f01223a166bf83ca9cfb058c38f442b80b234c42154b69877a2da2028c1b300a206c2692c27f1b3d044e0898d249cc70e347314e7b8dbe2022731c6a504a642c40a28e458d12142a71bc6070c160ca26dac39910790bee3d982fa90131b0440447af8f5e360c3d984211b69387e370860f063a19823a1c6290e85386e1da8e6b06ad35b620d85ba8f8316946b6437f875e23d402b837e87070cdc1c187c09c270ee40d84e058d6a05a438088009c0316bc2ef4ddb866e0e0c73147e5876a1f9260bc3b504561c425fbc27f1fa91fae2b08c168a0f141c3f5852f0a6a30f24e1c9c31c8926ce5fb8f031de20a6477f47eb8a0e32142838529188d14463f589c5135e14444dd46558caa26cc79281651d2526ce0af81591d091fae4d985270fd51ef637183b30f79336e585844d1d9123e666d88f89ba70ed419d81290fc91d76348875c8fb7185c32142f78c220bda35cc60b0d720af430a87da9b5b38dc0c14da5865a31343fc90589abf006409480ec99d71a1c33c837498b718441168d0a98ab0ecc1f84bf797ee3f3c14e8faa97ef0a7c14d8fa897e70b8c328832897972fa400e8d4097730ebc1bf4bab8c4a18ec2528352896b12d45b7473f8c160b1221dc0fd1755004639f80110875176e1af82428a07176c2814bab85c646e2039c0df02ce01ca3a2c43f0e892e760718060926b101449a4b6f81c601d25b3c0e905b2111c5ce46f785de0f3a320c6410ded076e193832e817f02fc1e981bd03b52d961dc80a1036d2c2e5858ec3088e40ca585c43f08863b3a4c8cda5132236b429b8531134929d6297853518a528e630783190821253e5d68b57077a2bd248ccaf117520ef45a8491593fa279c1de89f68def03a437b491192c6) (ReplayFast.packedGroup 6 0xe7443d4905873a228247fd09f10391db619d876c8ddf0c8c377865a91d715b46fe48e18dbe165246cc45f0edd235623882ce8edb07940db863509521db2467c5950ada0a420efc52f03bd231637181eb18a9230e1c9856491431b8c45047778ada071218dc3930936159411583150eee04bc13b86cd0636020a43dc1eb114621ec0e248c183ca06c48688186917f18bc31880d2917b22f454d88bd16d22bfa45ecb13077a2ac22a2c5450f2922ee13f879491630c2c18b80d29157048c16d4895a16a35fa0c4c151031103d6139826f009e03d4041488f86420c320f8c1f10b3117be1078850800300042f7488780023a1243fc00113d514460008510846f000411b446f800211ba0f6c00103d921ee000888686df00041b74439800210e217dc00105f521b60008e1a82270004089473180021cc2432c0011b991d0e000874290c700048974857800224d221dc00108751ece00087b2815b000405641038002040a186c0010619214e0008dde908b00046f547d180021f423adc0010eb51ebe00087ae9087000479e4573800215ca420c0011a5520de0008b10906300047294239800208e2415c0011cd520a60008e10884300042104827800225aa3d5c0010f5514fe000853e8e5f0004397474d80021d32410c001210908a600082289033000483440d38002034a407c00120b500ce0008032895f2fbc5e0868b095e2f8a404c691076e20223e2c20f115112be25790328eef0e4c1d783150456159413b908907e91cae76880ef06511a4e2b08bbe8d172f3c7108be68a5300044f58b9f0065048e00081228a3b000471342558002088c70885b30d15062e28e8bda8187182c36b406d800204bc738406b8dbe352a034c2551c55009607e92cc804304340a540018002211c03540158b4233d2000c025002a0004216806b002a062c01080c302620e4c0368069046209ca061c06b076614a418a80c3002a366c03581eb1189000646a8000819f1b8c3e240018a5201ac19180cf00d2000446789931a2a1f24673400183162064460800100d607ac4584655937e3b621fcc3f9150114d62918bd2831701ac1ce818a83df0e541d786e303de0fba294c52900d601b4034839d04e914a62948535118a01ac0618021002a04c4447913106f5188e370842e8a6b01ac0368069072609d2294c8c10a5200060358001127e0e741c383931032218c429852f0d320484857887e8a5322ac03582f58dc60ecc8ba41df824242ba0ecc4d300ad02ae0ef80ab03b1074e0c783aa8377185c6ea40cd85ea1ec2035c1bb03a61ddc4a180cd00da178c067872b0d4a1954035852910da209a294c6550a461454410406b8d4a1a9c32a806b106e21ec48d83cd82723db21a5c23110b5074e1a588d90ac223fa0ddc34b0caa000403483cd118624dc41b845b08ba1a4c55e81bb0ca235f432a80c303e6233c1a58001112a074c31185350a52241a311c06919c23a9c7cb8f9b1f16124441443cd800209141e688bc869700041a583cd11850d2e4158623069603342e780cf0c761954061806d00d6278c54981f31266203c4188f510ba63dca418c4fb1235203e03580691d9a057c7b34623819a173c067863b00d601a4415880f0c46059c74f482b8caa20da407c15d02b621921a5c34b1285188e0358f6c879b1a4c462434b8caa188c0008695079a0d2c47086b1100617244078819117620c4132822d10562102418c06d00d2216c1388857117d20ae44a806b00d20be46c4858e901f0f3449883cd0d2a0d2c47088950d621ffc37f806908ba12ac82a880f00d2225434a86b10ffe1bfc22e84ab20aa20ac4228561108520ae2e780cf019a01ac5f58e5f0c6e34244368a92901f195403680691056203c5f5822d106209c442bc2f30f610d2e34a865506961fe435988571d161a4c46785351041215e34a834b0ff21acc32a885710310d2e1e6865500021dec47588d5103222ec306830320e2083c664834b024224fa475c65511d620643498ca291d7195444a80c311d624fc34988cf03e614d40e98fa091d729a43498d1491c3238448248e3877a3c141d443cd9a9e1fe43e9859b0b7216ec20683cd11ab01a422d486580da01a466e8eaa90af14bc49f46558c460e3432a47b18d2a185c4f4449989323d820ddc06d037519563d8820f0caa219431183990742241c02288568f63188c1d08655120e235432a88650f621a6442b86b1112a01ac03487f910061dec2e4909f07b2046c68148e18ac2238246ac2f300da01a4138485f87721844696465590be19544a1485f90ca1a64035806914d207940c2811b025a1ac43fc877b213e217a447c06d00d209c41168e508f630e643114693897a338a32ac3a10c47195431188210317062c46246238caa188c2ae88cf031701ac03481e503151956349815300d601a4010801502621952349c06b00d223e47468693120e158447146938f621a4c0e68895111e04e448d47b18186054c7a980690f611a4e06181531ea601a434987b19516154c22e4693839a2254036806b10ca0dcc65283bb0d261ec4436c52f0a4623aa432c86d0ac22192447c8a5111d22c6035806911f109b6118826c879b23541e688b08eef033c066806d0d3e1dda746c46511892a4e0368a929d1701a4293845d097a233a44cc4991ebd225644c856111293a1e13c8a38871f))) (q (q (ReplayFast.packedGroup 6 0x1f0e2958775966631cc5138ad304fe1c145c58731875e07be48291f303dd1b96150806711960eb42d1c5450726155a2b5ca9913ce156413f8ae511b217ca2abc2f523e61ef22a2ca7503b22b4c57c8963083215aa0ecc6990d5e1fe440185450b92076452345458f1a1f4c5a08ccc875b14ac29b89b08543019c4658691075a0edc6f4812d0d060a840f181b7098a109425487c885431ab415043ad8d4a0eb41c984d1195e00c43e143ad876e019c356899111961a4437285450e622b8450786990d5e1fe440187d30f1a1f842e48557192e2d041d68b0312ce36e4594455796fe22345a28557167d019e0c48066891f0cdc353838104a60dd41bc83b706d9062619b86a70702094c1ba8e0d1a421dd417780cb126a0f2a033c067072613443098caf0312123c040812d0b45123e1c986ad19ba40420c4c5af005e1a944958d3d09ba36742538c9880cf019c040812d073237a4343833b12560622150c6e51be1019e21e85cf0c96019c4f38af90d5a25745698aa919221abc40185c910021c043ff86ff0ff2180417c87e920aa3754247861b12c62a6443c8af115be0a8422b858f07aa133c10b821109e2104c0de8b9d026e05aa033cc9100ce253435787f70f0627f44fb8953187a28ba033cc9100ce26dc35788030b9207665d882f916b60f52033cc910e4a1abc3fc878d199a019c5d48b970b3a076458640678d5e200c2e487f70efa1ffc37f87f90c0231ec17c83d90fd241546ea8b3b12ea328c0e780e70c3604e422b80670d6d192e5be86a50c96312a5bec6ad0dca30741db86910a8b1b0c6f843ad866200d413f83ad0a8a2df2593c9f913da286c61e894a8e63283c5938d7504fe1cc2593cc1904fe2c9c2ab8b2895c32b846b7492b8d4a24ac84e4cdd89a2141c634c6a50b621f0a2b5cb370ad61ffc569852f0d69315e0f5837b021e35fa5fec32d112d0d9e1288a791931047608e83668b470ecc1ce81e31b590d9e3c18139112e0d9c0fb82d7032a1d5c23a85a309aa12ca3e1ccc9072642443e1822f19b92f6e2b08bda92632ff462b423391b608c468586d506ae1b1c11985a50d1e31a41268930999b31cc5998b8b006a289a656c56109e6134c605464b8ada338a309c3b7072607ac17a8caf062a0c84017801d0c2644c432590b70365236e3438339067610846f142b5856a236a60ac4f30ac2134c60747c187260ebc348822b062a1f7410482bc846708cc3e049b989b615b468f41c7838e311429789b895bb11ec22e86a5182a2b72643c3b1062a2412631cc630a2a321a64dc6970d322b6a640c67b0d0a3672630c4a10c711d7603f80d28c9b183c51c82070bc6495c326875c97f30c643078c5b045a326c6668bf903ea387c2298270982b100c71e4bf99cae07d415e4b73982a2fe258dcb2b0ac22c6a57fcc8115fd28865648c61144200d45c046c98d2a2dca035c4bd0d9201aa4e8cc6d0a5e27425a4cc6d0a4e32b253bc035169129d66518af0938329d44e04a6d94ee29b2681c7f90fee1e343c18d0919ea340c68a8561144e31cc01a8b329a2b26846098c3d16453426560856115a5340e5548b97161a2f144c54cf591e215845608b79077a2c8a54eca9f0ac22a72673ce8313f92ade6c38ab6995f32ec1178223195d338e26d82dd193133861db8db519920d5c0978cdd82260c4a664c689067638f265dc3b70ebe0b04097882a995f0edc036882b058d32866ae83cf0c5a09442f14c698d4a3282617cc2f0ac231a25e0c8411da61a1c3754ba3876a183c51c822b063207d4162827104de0e640244b738d2e1a6456c4a1394262dcc63d8b1c969b028c1014a3f99762bb451f8b4d18f62e9a5a3c0ef079e2312597c2311b6903fe0db80ff0361288e5e08b4487d3288c63d8b2e871f0e3c6eb834d07d12c8663d8b2095cf0b741124a37995e2e8c5738a3718f62d1a65fc51f0a5630fa3b6c3990d2237a41db812d0d061db2652c3c912323fe2651cba9197e290c5a88c7b84fe2232443c0fb110d2c0634c832d160124fe49f8b8098b3158455c4c558a6e14ac4d3433f867e0df250ec4a9036d283e50e8a0e86d709dc1b5827098a7203c22e4c2b8ac230e2610c6e320c9301e118871097ff0c5417a4bef8c222d4a4f4c9e90aba3082112c233044a00ca5f1c0c501a2132a364c6df17c61b225f3c3b70f9d2f8e25385908f5f1ebc017874518392f6e2938515180d189e3138c7a8a372c9428d8b2897ab1ab401f430386a2109c1814bd3864a1d0a4dac9b51882148c4d4499b8ac2266a5e7cb830ac22dca4dac52f0a2a26d25e4cc5f0ac2309a4e0c9c10a4e269a5e0c55d16552efe02c842c97432e842ae8b82973f00648984b7183c60fd25b4c1211505014602891311afd2cf61b68378962701540db4b11897213040694aff9c3a314a1b6c33706da052c08682c6957b2f5428a8bc88e6315642ae8b3c80d31cc4034803295631b7c72083d695271a146e142b984a61a9c15c4a8b9ace29f2534c93718cd077618c81dc8e4b1c9428a8523136127ae6248561182518ae31585e285730cdc1c083750572475471849e998b2157c5ff41f1901e07c406949bf8ade034a4b5cb870aba2e8a4a1c56d1aad077e5418c671396077c5a8493f8ac22dc249bc561185524d619b8bb9126a04341bc4935905223d2498c1131b01246e26e8864920f) (ReplayFast.packedGroup 6 0x12c205dc1c7023a363405d8bcf046216e41a18d8d0d5e1ffc37f85810aa60c062988fb481772f3c35787f90b420c042a980bb1702134c02b8b0881771abc3ff85810b42185c2eb80650dfe1f6c3d880e90bb610cc3fb87831c0602ec6a383c11789154e5c3856116ed143e4be8b0114c113be28781c7068604746c686af0ffe1bfc2c084ef0b7208c47da896b174214c62d082410bb6185c3d887db03f217c407482ff0ee2086a277cd8d0d5e1fe45d0830109d704e40a78f6c860316844bd89871306134c275411d8602077408e84ef04621834769867f0a4b1a445f344ef860212f421e8513179e13bc09c8d8d0d5e1ffc2c08433127e363422b8e03008e1abc4008701029e15f47b4848516d61c2c278816a8a272dec2b08b6c89df25ec2b08978823b363435787f70d5a0e8c08e85a10a4a18346c184ef0a2625ec70b89548a4b1ab41d185250a2627ec5c78e6714c114964aa89831cce251a289c139029e3d6a180c6ad20220e8c18082310c1a41c4211814f1eda144c44f88408a2704e44bd855d130108de44e8dd3046d0c066c686af0ff21f4c5d08301081a2cdc5bf450f96f615745c643018d5a40441d190371b1a1abc3ff858104820c0422d826b04d212a47f98fb50dce3c7a180c3430c7e0a5c115831914723ed47f981f5008e0c047e38773047e17fa277c9fb160a0a4c5fb447f8c2e242c23f864284df09bc51e44eb80ae02ea219c5a10c3a10cc2ea42418b42187c120447b945600d459c411d8f52298c4c28b910ed20474677423d8b42176c30b87b104f2175c17982bb047a31f223bcaed15d22bac00a8ad6884f03ec2a9440f805e1d1209bc08919b5018e03181368217042c23b438f852e2eea007c3b9001d0d061db8d5e817f039405f4313936a273a0c4c1890a49005634d8014847308e465d430b9632381c535426f91c62d2a08ec0430f060cb4662811c8467103c2cf85ba841301640e3c6ad03270e8c808418993fe280c2988a1e80cf019c297852b12ed019e4bd853716c10166033849b00b1044616282c306160a5202cc06704560ed434880590f820e4c4619091062a1b34104888b03520fd202cc067182e01642b287dd0d1219f4189806700b204443ee833903121a4410486ad032606562839010832708ac0c987dd0f76160c6308a7908ba164413086cd0821064e128830b04dd01660338c1704560ed402c86a50b6233241ab83130d0a17943fe8ce0831328e432685130529016602c811100ce305c1e4806704560a5c1a185cf0e4a0624131845a81eb10145df405980ce305c62d847b029a103408886ad1922016451c81dd040e141c07a405980ce305c6488c5b08f6053420681110326065411583b506ae016421684010806081c12f888b034a0d020c9cc171922316c23d814d081a1eec0c981958e4a03d20c9c25104c6318422e41899f8e40947da903703ee0b5c02382190b9a0652088c06718b6109460b88cb038e0f2467a902481eb0f247b68fc7204a0d7c48c845715f1019e0338b2f00ce08c468586d5180e1b1c6e085a51bc61a440c48393032642e426884ef02220164344833911b620dc07a86210bbe094463087d5176d062603382311a161b546e085a51bc608cc27782c100b2062407a82510c422484041832904ed08ce03382311a161b5460383c90d5a16946f181891b6e0a4c11983db1f6a40947f0891505320a747f98d991e3d08ce68586d50d8e370434886a5071e3aec11984030bbe143a119c4271c8a0d5a0c4c0670462342c36a8c07057208c46e082331b9e03240658638804f193c013406780ce0624353833704a60e041ba837909d623d45dc837f078a0c8c3db8223119205bc0798a931a8618ac3a98d211146210c8d98d1e89d7062403383370d4e0e04129837504a60f2c8ea862d1d1228c413741898312019c3b68c5c8313019c0c483af072632821f4cdf50ac22ae46048139133106260338c5d03120ae664887251a061aba0c4c189119610940e38d090d321abc3fc878d05710db620c841716290ae61e48a7519ea33e466641c78792315429585371222265c20b9018831312f456e8454803f03040f9801e80cf019c59a818880cf06240e3873100ce27a20e3c18900ce071c64d82b906da1abc3fc87d30f1a28fc1db812d1b6a079410781b11152063c57b8b5907562eba1b6cc6318ee326c28a84eb1522323a15ccc830571071e0c480671c72071c4658c770a5628fc7038cce838f0e64752892a83130624033836d038e134463b855d0c2632ca0e3ce39038e2bec35787f70f060fa22b5c59d1522151627384b287d3275c5d98c93187a2d721b6c64b09a231a215cca370aba07665c38acf07d231ba033c1d9166a019a08bc56b17ba14545e8406783b2019c19b86a70702094c1ba83790d220ae41d788f506fe0db408b8c4b05431b0c41d84db10c907be19b86a70702094c1bc8691028e248c41441d980ce232c1508545192207641d7856b0d5e1fe43e981ef19561b942d1c7c51b690766648856b14ea07645698e0715f115ae28f852b1891151615080670a8a232c32485a28a8b0a8403388cb1b22324435787f90fa615141d7839319561b945a0856b15a51b966ff8cb08ad7324435787f90fa62d047018c491362083c4d18c5105810a8603388cb05421b943e1873114ea1dd40ec856b15f1)) (q (ReplayFast.packedGroup 6 0x115a072c32d0ad5018e03190570ff21e34666406380c62f4463390570ff21f4c58c8c0280c7018c63390570ffe1bfc3fc87e100b21a642ce8e0308ae033463b8c0308fa31b2066c43d0ff21f843ff83b5063228e4307827903ea16f43ca83fb1f8e2a0482040998cfa3322031c699002a1abc3fc877b00c6026463386990d5e1fdc3c187f90fc21e343bd87d309ea2cdc454806513b600d452c4065980a019204ccb8113f2301452f40638d3200545c5806303be13d434c86af0ff21f4c4548b37052e1fdc3c187e10f1a1dec04c8065808e1e742ce8699065a427c10987b5198a0ff4083848d08f247bc24985410a8638cc3ca83ab05aa474a031c6ad0746329421e86990d5e1fdc3c187f90fc21dec3e984f50b3a1e7459b88a914fa011c34c832d213e084c3da8cc5020e05da00ac063002a1e5a031c01500c603946214063802a071c02c86c90d5e1fdc3c18065023a018c36480cd0d5d04762b08b7480cb26ac0328b8481cb158460640cd8fee1e0c61e80bb8ac22c7a032cc3d1659018e2b0899c802b02ec0318065038e0164072801517aa033408e401581ca071c02c86c90d5e1ffc2c087f90fc201940318611174607f408e801515b604d456c40158ac22aec00a8afa83fb2ab455781358f62367c1798279082103960e380590d921abc3ff85810ff21f4c032806303fa2e8c46580e50d921abc3fb877d0ffe16043fc87d312b621ac4378ac315922b2c4f08e030b3a08cc6728431042e084430f85d904861d5c23a84d7026a14020fec6c9119611dc703811d95562b0c5658d0d159d03965a08c5880cb018c05d90570ffe1bfc0728209038e01640fe80650ac2047417d8c0e823b415c3fb877d0ffe160450984d30d320472032d0570ffe1bfc03285610d2606ec5de4065940a25245008065140d07f60e381fd0462016410480e520ae1ffc2c087f90dd21a64031861104360fcc34385a906061f9211ec2310431086e1da82310582194c08d840d182a08f46564219913a18441ae83f284131ab4031803f03fb071c02c80e520ae1fdc3be869900c6232c7038bc90ac20fa460484310d6d039605d90570ffe1bfc3fc87e10fa6071c02c81fd041213ac07241fd80c61ab401f82190176415c3fc878d00c607f45108b2a83fb1a640fe84568433071c031822b06320ed430782c5009207442928c5c83fb415c3fb87830ff21e344658b27006a0db204cc30b14cd018e10c82df0176071c02c809900c6033636486af0ffe1bfc2b08abf13be06ec55d4063838e086416f80bb00b2026421e82370d921abc3ff86ff0b021fe41a1821b09a615742b08867157e2e6c55c8abb019a176c3ed87f308ae104c20e843303fa1c2c2788959100617244008701099e018c0b5421b8d921abc3ff86ff0b021fe41418ad6843302640e3805905be0ae43648343052e08ac18c8a3903ea3ed47e38ff303ee0b2c121875709b2086c10c841d08ad0b7e05d81c700b2026456585a10d921abc3ff86ff0ff21f8416f8acf0376278411b8ac9156611f422b42df8d920edc35787f90fc22acc16f89e10ab62adc56286df0d8621c45648457090622ec54742df83ba157c563424185be095a0c9c56112b1026605d90570ff21f4c3f087ff0dfe02640e38059032608243c6843d048208dc23d856105f7302c0dd8a0c84830d0c82b87ff0dfe16043fc869904820a0e3f08e030b3a115c2b0841d181e302c0dd85db0c2e242c0fc85d5086a08fe10c85510f5908266228c410b4206ec2ed87b1143609e4179841117ea184423e8b37187d064e0e380bb0132082411f860d0462064c76984230d0a009c420423f813208fc120c561181108fe34c90570ac21fdc58b83310ad508265928c7b111a3a1c50d40998176415c3ff86ff0ff21f843e981c700b213ac04c80e509a6415c3fc86e9041208c411f832b11b60e94417423f876e134c1ab86eb023604a42798561081a207c17d420993360d0c82b87f90d3216841d28057066a0ccc4b690570ffe1bfc3fc87e10d32380c22b879d0ac2104c20e81cf12e606ec4a241cf852e086440d846a81cb26a44d685a10376176c3d8894b04f20bcc20889970c2211f459b89a68133026482b87f90d32073c417820901ca2722104c4d30b3a015c4b741cf89a61a6482b87f90b42015c0b6c56112c902664d4882501320396306823111b603a204cc69920ae1ffc2c08433048216843fc89a70132015c4b340998d32115c701804720ae200c2e487f70f061fe43c6866909aa259c1de83ab139a223414183d506ca03942b140658272415c3fb8783187a200438087ff0dfe160434c85a1048210cc0dd85db0c2e1ec43ed85d705fa019411f809923a6073c3b1853502da1f9c01c8b6e8327183483840bb9b1a1ab435787f90fa602ec1048a9f15362d04551819315362a846c686af0ffe16043568aa5002a00fc55342098d5a08240c9c059032508266c686af0ff202ec3ff86ff0b021f4c1048b6316f62e445a08b8f0a1e0d0c11883c106022e4a1e0c231113e18345e0435d8d0e03a2104cd8d0d5e02ec3fb877d0ffe1604275897b130a25dc269811d8b420e9421885d906ba1ada05dc0bb153903a637588408177082421e8d8d0d5e1ffc37f85810ff21f8408e84ef0afa02ec5bd8b911726168430b890b0f621f6c2ea8489086a03a48c087b90ac2) (q (ReplayFast.packedGroup 6 0x1fe43bd8347100617243c688e302d9010e0218015802a049409a810901cd010e00a8153008e04d4033881d008a1a6435888030b921fe43c6826f0d321ac43fc878d0fee1e0c19690ab008a010c6628e670426212c4f983bd07560ea41b186fd06ca070c164828705a21d8c2cd810b123d05b634c86b1100617243fc878d008a0cb48558043077a0ea437883d4826b011c0b68015024a019c34c86b10ff21dec09a8b990f1a063c1d58b1e82db019c34c86b10ff2005409280470ef604d45cc86990d621fe43c6818f0756011c2b08b2c826b046c09688fe824b049402381350ac20496023893080cf011c00f40658126023c1614047808e3174033801500ca04260f2812d076e06dc0d884a9030a43443b7856d1796164a033cc5d008e1a6409280670d621fe43c68108824b3174023801500ca0a440f28699172a1dbc2b681770b262f2c0db811b21562972032c69900ca1ac43fc878d008e317403381098ac2312c40581d31645019e34c86b10ff21e34625880b03a62cca032c065008e005462e82910ede15b42c98d111afa34a2032cc5d008e0a443b7856d002a136c68f845f0d32019c35887f90fa61f84032890b1759019e0f286df119d01965c38ba7078e2dda023c065002a011c073806500ce1a640ec81ae81cf079409683b7036e039c0d8410798ce14546444067808e0edc033801503ca04b40d88913036e019425483990305019e033816d008d019e02381af002a019403381ce81cf12a47234065802a126c023c04712c20192023c1070d3206bc35887f90ef6427c08d8045041e0194023801502a604242be8193024a13b40fa80e71c9907d6622851f179904960c981e50c220ee45a681b682131a6435887f90f1a04943568611107e22dc3d741078d3206bc35887f90ef6427c08d8065008e0054356810702121a640ecc6b10ff21e34092ca29006a2f6c28d410782361ab41dc81070213064c01f41078d5a2fe441f40659516317400a857d008e16e434c81af0d621fe43bd8153213e046c0c98bd5020e042407380650ac22862073c6990d621fdc3c1832d198a200c2e487ff0dfe1fe430087e90b1e375417c905501ce186c30c82090df904260ec856116422852083c6990d621fe43bd909f0236064c022820f065a200c2e487ff0dfe1e3430883b91a92316c07281f509d215841d28b1c81cb30ac63b406593da011434c86b10ff21dec84f8043065a1fdc3c1878d18f60ef41d5888d06ca04240fc821d04920492023c015008e258434c86b10ff21dec0a98107213e2bfc08d8193197e2af2023ca8b002a019434c81af0d621fe43bd909f0236054c02380150d3206bc35887f90f1a03945cc81d31635039634c81af0d621fe43c68b1b18f628445104065995606bc00a815314da011e34c8e0308ae011c35887f90fc21e742ce87f70f061e343bd832d213e084c3da80e5198a019426a84d70e39073e5118c7b0e7906be5c5856116f1064e0f28927122606c40d786cf0b322ad400c815082db2cbc00a40678d321abc3fc87d30b45005600a806702da47244af416d80ce073c4e9406780ce05b40c9895a82db00542978ad300cf073c033869904221ac43fc878d042e254c01a816c842f252c01a89668423262c0e7c21b0421041e34c86b10ff21dec84f80450fee1e0c1968cc5020d019e00a821700ce073c4d882370a5626520e7c067002a085c4d889cb0d321ac43fc87e1068616743ce8a9120be106c023841309ca1fcc19a8333039d019e033821b802a08cc2978b3280cf005410b821100ce25ec34c821b046e260a10dca91083625e210bc21b12ae005410b821b0d321ac440185c90fee1e0c3fc878d0ef60ee41968347213e33141078107047a18446a484ed12cd08f627689a6820f010c35887f90fc216743ce8a9104261fcc08383fd0e361c7a10dc699042e1ac43fc877b002a14bc119821b14b108ce34c86b10fee1e0c19883bd06ca057438a421b8a5e427c0ac8163114a2cca10bc6ad074608441e489111ff905de1968176842300542978b8a84130efc3904015802a34220fec1210f15005600a8c73038f158461b41358aba307a05dc97106922cb2031c0bb1659007e5ba8561170900560318699002a1abc3fc87ff0f1a1f8437f8135038e016411e801f03be15742ac81fd04121dbc405845f031e242c1d58b56841328cc0dd8c9e83fb29dc51d401f80c6007c09a81c7047a2d7463d8a4883eb31b45e88617095a300a0efca27037631b209ac01f00c6071c02c823d17662eb46738798823b27e45c38b831a4a2c0a066c6252025007e031860d038e08c4769867f0d0e149400f80e880c7033434c80630d5e1fe43c68ba9148600d45a84063819a04d40318699002a13d42ce81df20ae039470184570ff21ffc2c086ff03ea01642738057023a2d740dd8b56823b27c408e89f483eb415c3fc869908ae03942ce84e700ae296a0efc59d00c61a6435784570ff2139c02b8b0c82ef0cc452b413580c624dc03186990d5e15843fc88030fa617245a088cb16f204d425e8cf5156104d62b0855d18490336066893700c5033600a8063038e01640e380e50d32115c70185611c0e167414b84f5026a03345e141359866415c3ff86ff0b021a6461c811d808e185c2ed87db0baa07e411f848a81cb415c3fb869901c903363578e03019a) (ReplayFast.packedGroup 6 0x143af8bd70fba08cc34880f706b2025c07fc8cb084a05da04bc6c10b5e051c22d85dd012d03de136827708ba109204bc401039d001662e8135000a126c09681e501fd001662e8047026a08cc0028caf146a0d3c06580c90182025404780930d0e19f41e487bb1b3a1d2c4038e37136624545169024800b025c3448c5d026a08cc3dd858305da001453c8d0f060e04fa002c2c10b0609743dd82ed00560cec0a683c90afa18bc3d58cd512223af47ca8f63000a3ce204bc7bb0b060bb404b8d0f0d1229e41838c5d008e08cc00a89ee812f1eec2c182ed069e00ac19d813504663174023862f0f56025c3ae80f683871c9474d40f7846604d419d8583069e317402387bb05da00ac31787ab18a6025a023c6db008d025e42d814d11960f6c0e188f9012e03dc212825683870f244889024827f159419d801d042d04d634882b90ebe07041638bd7044608bc09482a1026a32bc10290b5011e06cc06480c101261a9409f86851902179412e842d08b6070a09ac02b02690ae63528c5d0d120b0c15c8098858715b428242b9825a2302084cc7102122cc2148c0c50c65090e80f824320410a1e18384a70af108e614385e50c4a197c0688238850f0d64176825d06a6318422c41d38c4a048c2fc85f50192074a141c6890d0e0a0a142c42504ed0a0e205853d195d09e6171832884ef115412b88ca84eb17ec149426f98ee33dc639426d8bc62fcc13a42579ce6095c81a8445205d095e2258441207d0946238840a83f3094412b8c64838707e40e1424184ee09041394257882a10646144251882e106460042498e5a213a11fc625047d091e48c8e9b1ac6253a121c43f203108fe3998ffe847b22fc2f14239851e07b2119c39310f6317210bd0b501d9084629e851083f71ccc49641d38b660764102863a83a314bc4e341cf8b660b6a0c9c6171971054628188bf00fe09d20a3c4051b8d04d608988530d4a04d41b38d5a828b32d44ec40e79382358c4e140d5951a31e2066cccb10a2330205ccfc71fc23db47c180b9204902764cf8561135d014e6d186b0805f00bc0294097952a020c02582c0805f1a0c362802f075e0e4c84882c704ce42246c740538726014a031c2bb058a182c45c4053805e039c27a83af07a21a44029806306b623d45dc837f066e1aa4133825d211202746ed8379077601240418805028e305c11180c1018e035428e885708ce14440f786f9183616cc0668097028a3f747e090451fde0e3c0fd409782a2122c21f87a702f62fb48c48fe31f963fdc7918097127105467de9031048e40e2066d04d1f86411c123903e80c700bc1d7806303c604b424d8a1c80c71344657801d005e0ebc0a88083018a0c841e7809c80a71edc01783af2112054403182c0805f0e4c43d802f166a014c1c5819280a700bc02980cd070a00fa066c02f01ce1aa419b837f0d221cd406680c10196131c3e481ce819b00bc1c9833701ce1aa43488053177232bc3db84dd1836067c1848c1c80a700bc5d280cd00a5073e45785611169033606080cb099a1522029c02f06fe0cdc07386a907261a4439a88f5166a32bc0f78c8d0b660e2c312899102ee0842017c39310f60c6c02980e7005e078c04c90b8805f13441c98053047200741d780e71032033404e802f046606da017c031025a00bc157826c819b13441c98053047200741d780e7103203340968217107903361c980e7005e0c3c11881ce805f00bc3528e3c80a713441c983af03a2014c37083ed019a0fd2029c1d107260ebc0e981e3025a20f404e83f51dba014c119ce25079d074e1c980e715aa042e4c8810a83a307441c98de501ce2b544c8901083a3074c1a7833b01ce0ebc11781d103c6085e15a81b68427105c20c8a0a83a70e4c3af83af01ce20f4160812903a319f43448e3c839f21d4139833904ad070e21281d2827f04fc2854197918a065c37b9186832726440e84187893e13220c1cdab02c2056c794417782ee179a09ac6c10b5a04d2085c4c5084a042a0a4c6070cc104d626f891b0065042e10b88ca81cf0ebc0858393026a039c0a881cf04ce05220a8c3a7038504d61c9887b026a0e4c08583af17720b0416382670676060c1fa8edd02a2061c024418383c60e9a09ac39302160ebc0968129025e42244028049026a020c3db80c1018a0c84657809d006206cc6f68193046210941198183216a14a473982128467042c3f68082832723d41e7410b8216064a10fceaf1fe2111c7f6421d80820a7c04f8719043d064e10e83db032508760968dbc843713142574217a06e412c2268ed48317282474f418384a6060a09ac1350315084e0c58625042305ec82841359b2204d2104c8bf04a21e2423680d283f313242508863019622aa0f6cbab06e107661b882f1012a048a0e9c7c91195073e1d783970dba0fd20e1d0890581018e1ca86e1075e099c03188a107ea0fb485284d1019b033437b865a819b07b406686ee83270e4c8084183875e0cdc3538375066e1a9c59e417b901a2fc20bbc3df1a6d05b624f8594828b411481d85ed1fb904d609a85330a3226ea09ac9c50a423212092cd071d71042e1cb8460821309fc51240e7872a1182066c0d1079d019e39980cc80c705ec43940478d3e0e6c14240438d520514475401f8d86269200acd09002a011c40e80430b72007c03186990d62))))) (q (q (q (ReplayFast.packedGroup 6 0x1460b8337180e2cd44808711025e04a411180e7024632bc07a8d55184503d6360811d18461a8c5a180f5080e1b3411c82ce823b1094262836904ae0a2410d4021876e011c02b82330d2239ec0028b3512021c4409781290446039c6578123030627bc43f852908e200842b783090cbe067c366811d00f223e44ec41838d462f1a096c1f90d15025e04b8cbc822716fc542859b198d01660198113021a142202bc059046204b402b415190b60052038cfa31f923b5c7b78ff500e2409a0a6cf9d1f2e3e147c58b671d4d051e5aa85b70edd050e3a18370827b08cc1c181e71bb5047643f825081ff0cdc3af40fb83b2024c09188d50065039e2a7853d029604f202cc01d066e011c11980e70d4e094c02c83750b5a17a431883ca81cf007402380fb023a1c9419b875f041e039c4a18b731ac603fa09ac1f50a2a14ac5ec412d866e011c3af411d966a0072085c33704661a4412a854f1076052c1bb40ff97f615643f540fb808e4042074c4a70cbd035608e8b84812309bc6ea8a26808f0e0400e403586620ef4381401d808e00d400e824b046e2e8a023c233000a0e6c00e80350462216c00a8e9b1da61a1c3068d8307920a4c11880e9011e04d44274035846600d400e8c5d000a0e6c0238e9a806b317411983c9003a001401a860f012100d602b801d18ba1b7c119800507320e6c5af89d919862bf452588091d0200d46688c3b0f1e1e443028585178a1e542318c9508be1dbc65340918d220edc73d86df0a4a38bc0068143231e09ac330405798ba00741198047802a1b043038524803b08cc002839b00ae00741188219008d015e1a5801d803a08cc02b8015000a0e6c39983c91d3618948144057800a0e6c06a80570c160ed4115801d0466368c35887f90fee200c3e9878d0b92024407d80cd1a92342207dcba9171603ec2cd8545160d033659980998ac22c8a048cbad16ae352457a4057800a0e6c02b80d480db31ac2b08c3080af00741198da30d621fe43fb88030fa61e342e4806d012233d402b4091819a29245ae8bb311c62bea02bc78d0122358c2cd84290132139c25980fb07aa0be44f3805713ed03ee5868331155102665998a2715a6238c5c540919752362c521406d975a2914665894f1b1500ae4d08561136100761198005073600ac00e405598ca15846144047802a292c5af8cd3176a2bf47408704805700141db806d008e08ac1ab802b146a19f430585ad00aa21b42f2825f031639a41044055876e08ac1ab80a30316097c2c14047800a011c12d8269045e0edc036802b08ba44442f186310c5e03b444381b6808f0edc0368a35076e01b41ab8005008e098c2c14047800a0e6401583b700da0d5c04c833b0cfa1a2402a882b08ba1eec5f48c7f08b618c42008047036e1eac1434055800a0e641db835704661eec318862f08b6015422e81b701f61eac0f9406d80560244403800500da01fc131823c80db00ac0488807000a0d341a8818300da1a4430585ad0d82116c2018401059e18bc2818176817330442b08c46812300141a683510b5a17ac01585cf07320e6c11983c9021601fc13184a90bca1a94628823d0122024c05c81c301fd042e094812f0d821a4422e810b08b610b40a88404821708cc0a640ff826a3762015c005073608cc07f802b02160edc002839b01fe0e641198343028e0124135826904c6062c0e088cb036e07a41e48083009e04b47d990191fd63eec786829f03ee084c10e41c1825e2c2c4658083084a25040968242828f232c2128005073603fc1cc8233079204b475e9019089e409207fc10b000a0e6407f826904c60edc0e081470096020c49085e283830edc02481c1036e0d5c51a81e9117e38120e0cb0b0509062e1da873e830716b4126820c82ef22c4138414d829a09c20a8c5ad049a0d642ee883705b505365f985e2821700141cc839b02160124135826904c60d0c4c88fb51e3e3fcc7e38041013e0a7c0fb8716828f160c1ab413f8306062c7474047876e011c02a8da8821700141cd8399021504b64788919083204b209ac8d31fad04b64a78e9b122224645838da30a6e3612012c0250b31009e2da8026806b0054525801519a22d7c5da803515f903de76883288057189400a83c90055025e5a7827f148100161db800480573a6c70a40278246074c04981d8800b001462e846504661a4473d801d802a0352002c233003a005462e84651d360f24002823e803b3174232801d058e001404b802b195e14f43428026805704a4355875f045e1a4401582551895025e04b8caf1076312a04bc01d058e04a43af822f044631740158c4b0ada14a200ec00518ba1a1c29e8caf003a025c24d812d107a079409a81b6812f3174232800501ee0cec118834f041e025c0a682330792091c79a90250e4a27640ac8f56826b0ad489884a9052103de16080050d0e14f4657801d06760ce43448c5d0482312c2948471061215bc0cf865f0d9a01e41414097800a1a1c29e8caf003a19f43448c5d0586025c41e8098812f0d3c11580478676085a002c233000a32bc1e48ffd10ee224a002c23318ba011c04b8015000a1d7c3ee8135038203dc74d83c9204a262451689d505f23f9207bc2590bc6248413c40978d8216bc0158005058e1d7c5eb81c10d22025c12e82670bca178c33d8151119610944028256812f) (ReplayFast.packedGroup 6 0xaa400e4019821e050c0a686230cb6183468b842f0db217dc1f9830502a202540b2816d028a397c00c8224828b0e8c0a2901082db18341f98235068208a20a8c1650c1a043c0a6865b0bee0fcc674805b1a2e12940a180950d1e20c40a8857906a90596087814d0cb6183468b85f702861c8c04a82dd0c1a08941f9414d82ca05340a187230c1a345c04a8ae682cb043c76985f71a9a050c0acc02118450536306816507e6183468b8095029a05620b2c60d1a2e1a142d38dd106a9051606a814482b30d540a8c4e30449053625180950871050e08780950c1a1b7c2178657094a10e2087c60d021e049e6a08d7d0ccd043e3aa85a7021e18343f8410f90b6169c04a860d09822c443a18143033a007205ec1b70366043c35e407181760052026c4b9024d007600e814d02b2016c026845a803b02f488881590126080476287550842016c0a88e990d9e1b848358071003a006421386ec817b080454b80bd0cb505660ac86df02a105661008ec5051e031406884c705a50546100828f152e3b143148ad0829b0804002823a829708540028a52829338b424c41478792051c29088ee828f31d40b281591d2904f61c3887b070e0e2c0ca4135849224ea097c4a10cbd04ae3608609184102f605e85f904ea3652094c60b08e203a40384123897a1b7c09141278c0e1d0c32b412382461f3208ec5ad023902de19e80b682470dbc69f40b7844202da08ec8bf0bc103b6146807081871b0406140198032066c09380ec82131dec3c6810881d303a416740bb800a02ea038c2dd00e1035606a8da6822719dc67e4111821a37ba085c3b3073a2dc2084c2a714de0cba05dcc5d0176321c18a88c5077607ac1d981c5079e2a2c17382ef0212312c207856d1bde3244392818f0d5e1fe43fb878d0f060cbc54c897517fa2cea084c60b0f4a14b207dc27d0d0206c2067c4c9019d02ee0358a8a812f094c70c40918292196426184bb0c52034a038c31f0a5101ae73380679432158451340478836105c5e8401f8772007a010c0211a8a3174010800500e2019c02383b900d6388c3928391084639742e187b280d7011c1c8885b00e2011c1dc88690846042472e8047808e216c035802101f6204c35887ff0dfe039404b85610121019e033839100ce0ee4038885b000a108c05d8e231cba04263d980fd881e312a05dc1ff0041019e023885b00d6019c2b086b50ffe1bfc08940718212045c010885b00d6042405d8c4b0772184414b86250afa0d6c34786c3081e007c44280fd1b6e042c08880a3014201243fa887f060e052c2c6856f20ea22c406982bd049e0b9c0388e9702f6053405f821e81fb0ee430880fc821707941dc86110216080a05dc04700d6042440986b10ffe1bfc42d80bb00ce1584089c0911871042e0958b12817704d466b80bb1baa393a084c0fb004103f617b85ab0f66028c08840fb9286312a035c85b0d5a1834035803e81eb05b42cc40ef8b4e18241a98627159902ee137852b02f5011e42d8021070e011c0848780808f011c1d9802101760f1407a83e10642439462e80d300a2203c3ea856f01dd02ee01083870f7a3172054d0d1067d011e08580470d5a00fc5f280cf01fa0712023c10b10b6008435680a90c220ec415e8047132203ec5c440a98216216c01086ad008e19744c88189161e02a41c48b8904fe12a486a8838808f0ecc05d804681df42d45cf80ee821703d418a80211a8a03d4179802106420c3c62e88a301a6014408585710faa12742b987df2169042e356803f10261abc3ff86ff021501460f583b300a1042e625856f0faa12ac32380e481fb03f40c34109840e39741138eb119d503fe3d1800c81f70f1410540f598ba00841c382f481df07ac62b889481770e2445040a9932220fc0f183890cc500866848c5d1896008442d8015038a15b4483872480431a3c05d86110042216c00a87a316a6003437b83150151008605d83b90c221a3c0108beb002902ee625800501ea1a64357885b002a0ecc0f587f901fe2a2c07d88a30f1a1dec84f811b06f606c40c780bb065e0eec46282f301de20d425587d50ade0c3205dc0150ffe1bfc3fc87e10ef6155c6e2839d01762c8c23f8b5681ff2a1c3c6877b213e046c0d8818f17be1e7c667827f149103ee00a86990d5e1fe43bd80fb06f6046c84f8a8a81f71dac0628b4681eb03d41d9815081eb183434787cf0cfe3b4a06ac52703a102e645f80fa8123024450c409798e62e2c0ef8c7681232de461981bb186d019e35a87ff0dfe1fe43f080d5012231da02bc6df1c5d011e1d68bd10a5e2652010c6e31c5d00760cd8340800b00741c08337000a094c01086a506ea08cc2a78005066e08cc352838104a60dd449e81ef01fd008600e8b35000a123c00e4005808e00141448047000a015c0108c23128627ba010c05718461a4411980570042011c0028c17066e0edc6038b351202046c388820f04463b1404b8067097a1f340b7845d04ba099c1b990b30cb5019e04e80b900ce145c63c4097812e27bc0a38c22812f109409683db1fb6042404b81130fb2171427984d30171039e060808280430edc02382330d221b0401080e7000a04f419b89010e2204bc09482230422364c09140e780420edc023805715c6001409e89010e221aa40978129021627ba010c3b7008e015c11986910042)) (q (ReplayFast.packedGroup 6 0xe341ba80f50049018e06d829f05fd01864348e2280bb01bc08540538072014a021c8e3068d00e601c86b10d2e27aa01cc6b10d2a1ad401c8043169100e601c86b51cc60352021c6b10d2a1ad44e88c6d008635ca01cc9b91895001e00380608063001c92440278c221b0407f40199da21cca008c0a300b90036006829d053e379a006cdbb053636fa005c6cb0da60fc437d40078016224408b8007001a1ad4276890c801b1fe4002878d001a220c5288858801b1e342b0885514a22202005c00510c1001e093800718b90026305819b004e00c405c8128800f052c053800701620224046808b0afa1b6c00c8d01077200342398d2d00120acc0058f77034a06847998f8902023f7c2cc843d02c600e40eb8ead0e92114c2fe8e7d1fb1002e68086db01a2340400683b91a5a0acc23980890116103c005854b0ada0a047a48f75011602246bd86251ef23dec27d826f0ac22332005c6db1a02002c0d0813280171b6c2ca40099a02021c04580091a7615fc724800b0a9a152c35083611dfa045476d84fd1239002e2bf86db01a10026057808d010e340400686db010a3c640048f1b0b2a16444228f0f09ee002c77982e5101e0512005c08d010e3c3c05380b5016202cc3c380108013021c04680af026e0ee4680800d1a5a0ac41568f01052e002c7858f0f010e023478c8009040e3bca004c57d011a021c00480bf1ddd002e346811905ce237c35180628013002c004808d010e07a42c580011e2e3c74222892e815f0ee468080090112021c05781b31dce07a41038ee1028e00046d08eeb1dda072477241479a021b6c099c591231e3504270835481a34afc6bc40af9a0202bc2a6854b0d420d8408a8d010db6003435084730fae081c332808707d610243f187a901a204cc0a386551dbd051e04384f909fa3c42099c8cd0ac223b2068cef51e42174c78940af9a6642d2006c08d010e022c3618191001a346c0a38d26801b06448e586c3034204cc7588295001a03440574133832242ec046808b1ac237cc0998e0b1bf100660a580050031040636d81a10d7e03d437a401991f626f400c89330db605c200cc90f0032048408b856111010066043808b102e204440a8a510f22040415282a3105a006441941719136208c476888314a21e3c3028c3d168621ba0a5c847024d051e69990b6828b340442f81451166240c47e88c70f3a105c3014145811a022c2b088ad11ae17cc46e4127921215844724117864e294201ac523027200d2083c093012a032406587a081cb1e4c15d4097824e1c9462e8107022e27ac0388e550a2a1a5c0728c7318061ac42ce87f920be1904107809718d9049e3928b2f0042083c4f585150d2e46bc73040c38772030a091c0050745044e34c8928812f0e3404b403d889e00f2069c6e303e1009e2d68026801f387c46884a1001d02466798d04807f25444ee8121144900760a589e48033007436f85990d1e183404880570032103c36f801d097a12ec01f8ced12661f2c1848281034e1fbc2328269030a04fc0154091812200744704091812200743e6409181a6183436f8091019615ea069c933007d024662792b31041007600e80910032183434786df01a6162c1b786610126023c04a81e107ca099412c8267022600544738145201d044e1ad900f1d7240447848fd51f6e114401b40d38dbe164425e803f003b18340ba8019024e024436f9099022606b412284bb0246119449984bd0b161a3c33b817d0b1219643518be11d3a09a4479814f0356068c00e80d3204a05c4474401d922222f40a3801c82eb183400c86df1a9a14e41b78d2282471b7c33c90988123183436f87ef012212f401f40918dbe396c3068dc100320244091803e81230324065863c8033006436f841f0c1a02420b8cebd0892407a00ed0251f063fcc8248f1f1f8e3db4820904f01b6124400e866a8033006420f8bd30f7d052e0a58aee82df00144ab416d809202f20b2c68f17dd0416070891700761bca062c5071ce900de389803680e703141718104807300e40b2403d807a01ca098c10d009605c4002813082cb01cc38685470e9d05666a98d510dad054613d802080fb0e1c714405d80fa0172076c60b07720b1415f80a301d9052636683b9014205d45b2412b8d1e04aa092c3871099034e0a488988157127c069409b8b3629cc6b68a7c80df01bc1918321073a10f404d80ab04ce118443d825702b21092055c39d06460c84037843d024a026e24f809b0f7a264a037c39d06420c8c037849f01361ef4265409b8e9a228c0a8406f80de026a011c66f0045026e1ce900480df026c037839d06420c3c19183ff01563ae413082671f623edc54090168157078c055872f011e008a055c88903c60ecc1f78a790d9a1d1c45f409b82ca0e74805406f82ca078c1ce815307a205b4905870d0a8e05bc055806f200e161c804406f82a60e740f1816d24161c342a383d102de02ac2be81d503721c248cf87070b96440c037843509ea15d429d855f08d101be1ce900100de026c2c38f111d423e020b7c1e3073a3e420b6c0df01c63e320b2c0950946223a0a8c0cb0995053621d84a70b2d051680584811e11050e1078044821f09fc2b382a681df08b401040e7841e008200ec4f709fa3db200bc01701cd0066306810f1a2e00641e183f70eaa216c25280ef0cb6) (ReplayFast.packedGroup 6 0x165201ec269000500a600184a9000638a4012817f002e3a42012c041002f232c0058e290006006434786d30d1a1b4434880f3030209a48448083002e012402782c5001a00fc00382e90eb607e40128e42801b1b4436986cb02b1002e0018e2900160604006866d0ce639d42828724801b006436986d11c52000c005826901e6000415e81811cea00344a9852f144d002e3698029007a046c02681b10016045427a807c809b006c01e88cb1cea147c009403d9c52000c36986cb0da200f4020817f02b1010600186d30d2205b201ece29000600f40bc817f124d00f601480030da61b2c368800b004704c40ac400b9c52000c00c866d0cea008c6b2800a807739e473a8e5909ee004a00dc0810007000c042801b000600641a240378d1a20fc27a8012803712f462e40038006006c22e88ca803b000415e401b8d1e10f400d8cf10006006c67d844b19fd006e00182e0801b00647078dcb053237ea003c019001a347468982991a31000e0018085096e3172001cd05010a001c001801b087a00647078dcb08b63964070803b00ea1c1c3849103233e10dc7328d7d006e372c00c8e0f104e03c404f8d2e8037021400185cf000e116c00c836b04e2006c1574007803a000c73c8e3b039634146e5803b0032383c16680e11cea001c72c4037806e37ea003c449092e001a01bc5eb020900763698691093e007406080c900c202b200ec041003234140018dcb003a392c6d9803d0e1e44fc01b8270807b00f473a40378032383c71d83d3059a1aec0318dfb1a5e0b9401b40418b16317200ec0031b9638ec72c801d0a7e162c5f1401d9a0a00ec00c8e0f059a36cc0de801d092239940528e351a5d007668280191c1e038400384491ce9000e714801d04b619b4338805b0bca01ec00c868f0082189472c8e651a0a383c6f08e7f00ee124407085d3000610f421240418ce21b4409782ce806f03c405540298d96165462e401d88b6024446540199cb200644658029088600747254029810e3412012c8cb0d1e39bc21f80d8803b063400cce290032024c3688671012a0d4c369808f087a1a3c346825f04d609946f08d051bf634bc6e58065026a0a7401b884906b601c200cc01d004a38a413580290032013466f8041022a014a020ce2904d601340128cdf003a00a400c8c8b0082014e66c815d19fd013600e80251c5200a400c804d00a601046ac815f1b5d014e3698d390362055c08a8d58809b00740128e2900520064369815b02c201340d881151a69013600e80251c5200a40b3815b003235c4020c6d30d220454088402984d600640378db31a0a01342be803b0efe12546bb81b9022a365a012ce2901f20074338866d0d961a3436883e702460c740148ed1004900a612f86710cda1794020857d04d610f40378d05005200ec31f843906222c442438e6f01c612d2020c01900a619c43688ed10032007434683e70246013407c866d0d9600963d5804118fe0ca40f685d10049013634680c48083031c026401d810200740208c5c80a7025c73a4041896e117200ec05f0ce219b433a86d118ba12fc3e8801d11621d9407b92cd0e72005200ecc5d0fa212fc02f88b10ce219b433a868d0da20ca43b2827901ee4b3403987330e723a6c71f401981120064338866d0bc9006600c80410d1e1b4c365868d0da21a4471483dd07ce38ec6d98315070e01bc12f826b073a00746f08d05013a0d7c0b08d7702b2043475d8dee80531a3431287331cfd006627a86d30d961b44714806f04be37840fb801902a60e3473a8969002638ec0ac814102e635da00cce2904d63414132825f008200a404586710d1a1b4404e80531cea3adc0b3850d02ee36cc73f801920f1014e02084f50da61b2c368805302b201f60098e7480a71a3c3468691085604b472540418052029c6178029011a029c02987ff0dfe19c43688ed103da02a403e8d2f0112378417986450c8e31b406e806f008232743ab856112fd02a601480a705e61a3c65b80530ffe1bfc0548ca91c02309a054c0290116023405386710da23b443478c5f0206232c2958e74814f19c4014808d0da23b440f680a70fae39fc0448576814f00a433886d1011a19b433980e90a0901f615586710da21cac03e80ba811b00a43128e7f04de023405385611859029e34780a7032632da053c26f00e200e43fc87d3078e30ca046c68f038e185c660807100721fe43e983c71871022e33886d10126025406480cb10760d4c6fd8e650c6e39fc2f68760805300a4043c26b1c5100a6014806f9b9609947144029811200a4191832506221b4c348820f04e61bec1ad8de11a0a388c7368e750ca20f8c73f8db305b2037c0b3875880530c8c0378029010a1f4462e40298ce21ca400a8028810b232c682818d19e500a618c868f0d1a1a44014885d1b9501be04486751b91009618c860b020e00940378085011219d4338860b1da219b4369869106fa04346f78317010d0216083835b0ce23b44336867503521eac0cf8487010a07b454b808906fa04c471d8d051b9637846978d9701ae1d9a037c0250632182c08386711da21b4c03781e90f5602140f682ab036a021c044c25f1c51021e336867506fa02a42378114810b19b463f406f8632182c08386711da219b436981b716ca0aac0f682530239009618c860b020e079433686750d96))) (q (q (ReplayFast.packedGroup 5 0x2200cc011038e00e43fc87d300221dec59b83c709e20a9c00ac00514e500466018b3300721fe43bd88030b92005c002800f18ba007c2e38c77041e0ee40308c4b0d8600743ff86ff054e046c008860b0d72006400a82ab036d004601c87ff0dfe1fe43e9800f081e31cc59b840d090a011c00886431c1a185403440198772000435c80ed0292006200fc00514f900766368005001e0ee401c87f9002e31740308c4b0ffe1bfc3e9842910a212141078c770fb6191c63982f30c160b1415f80ed0142006614589be802f312c00783b90c1e007462e4015839a0bcc00b83d91715003e035800d800a2a2a004c19b001200ca005c35b002a17ac34c80cd077a002c0028db10d621cdc03387f90fee07341dc87d30f1a1e0c084809b1319002e53480cd077a317434c802101de083c00583ab031e202c4f5803500ce362c17c879b0e4e1fec0b786b3165e2582005c1130f1d000e3718003003e059400786110016211c0068d0b004207ec013400d845a000e5ff83b3190e07ac18a88c5073e1b8c092800507a20034001842502da04b40cc80230032039405080cf03d61b8c07a400d83d61b8c0928005190e003405d8af118ce272c5418da518961ddc644400d83d61b8c09283b3190e001418a800d032e006446280e500162ffc07d839f013a00942078ddd027d00965ff839f13dd00360e28bff04c609a40ee83b3190e07ac18a88c501f60e7c3718125001637dc37181eb00f210f400288a301ea034c704800d01fa1af2006c1eb004a02740368733001a278c0aa8f72804b02ec0068c6716d2272a00cc3b900321bb2000c0010185008e000898e803b000402b401b800218d200cc001056d005e00083e480271a74175400d9e7e3cc47a18f2f07f23d1a003c0451a11000e0d78003000e02ec57889cb1602319a005c0010a59001e4838c5c800702ec0178a82800319cc36886cb0da619b40018e750016001c00180011ad6020473a868d062623dc1318e28801713d428580130045001e3478425119604ec73a4001800638a413480011cea004c00b800b0006006434786d30d1a1b44348801b013a145c53d8c6500fe372c01d8215003a00fa000ce75002e000c00c86d30d1a1b44348801b004a0b1400680bd00fe00a42838a2d000e21140008e768053005c00186d30d2201fc71482630d7a04340168e231a62012c3688019058a19b433a868d00b21cbc000837d000e1bec4628750804b1a34005801b013a000c36986cb0da205640d481311b6605746bb401b8036005e71480030da61b2c368802502fe05647148003007a1b4400c86d300520b1415e80eb002e1b2c73a80370002) (ReplayFast.packedGroup 4 0x714000830f0f7a00941e74009801a158400440018002097c1f3887d0dc6223c00d85e2800300040958847062a00440078023002a1684191801f0006043c0054011908e001400b8847000a0062000c847062a00140118001000600a40108001005a004420d801c805b166c57940298002001c2e0800e8007071400180258dc60174451838705ea223c2b8813c80071b8c02e811b03d60ecc0d8800306f63aec4238025095204fa013c00300a1006e065814c8033158400d4015802a158400c400180020152012c0010139008e000806c8043000408f401f80021cca00ec001142d006e0008a708033000461a4017800229ea00ac00118e100460008a24801f0004525400d800230ea005c00116bd00260008c78800f2a24000c0010012008410780070019002600485611646000401c87f90ef6054400640098002001400480390ff21dec0738e6080130034000802102862b4a000ca690012000405d8b790012000400780710c160ee42f5829715821a6435887f90fee200c3e9878d0f061724591898d0bde3522004c561000202ec5c5800f00e23174360801b18962b4c0058c768003004404c80190022005c01c87f90ef6003c6b9856118ba00044d0852f03fa0052000c3b90002182c0838b3503ca29cc153811b16ca06c476e80b70146)) (q (ReplayFast.packedGroup 3 0x3e196801f002a003c00e801702721a742698517189a1cec3c287c702d205ac44b801309fe14040df80df05ae125c01885550ab215742b4401f803e008c28b8c5d0ac2002c6094023a13e1de43c18c5d00163124010cc3d1665007e62e800b06b6054c0a783cd18ba002c4f5401d8016317200dc7850c0a1dec3c6879b00850036006801b18b9004652a8010800300044784009924a002200dc465001100663518008802f0004289401580022e2a008c00114c9003e00088a6801b0e84004400b92660022003c0010791000e1448008800331744238005000221ec1c38003118a0eec3f68027031e001c0ed800a8003) (q (ReplayFast.packedGroup 2 0x3e004800b02422b4c00e8c4900420052005c00b001e0d6c008400f803a003c00b8a7c801f002c1ad800702a6002c1ad801d029e004c7af400b8016000c527400b800635a2004c005001e29f40078c5d0016002400bc51714fd0026004801900163d143a08f6d0ac22934009c13914fd003e00780031a11) (ReplayFast.packedGroup 1 0x3401580050006002c00e800f001204845698c490272046c0a986050f362b4c00a8001000e2ccc1eb8f630036073408a8e13144d)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31467 : (runProg 6 (evenMask 217) (s31467,get4 s31467 0) p31467).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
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
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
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
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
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
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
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
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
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
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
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
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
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
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4005 := (m.poolC true [11, 37] [2] 0 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4329 := (m.poolC true [26, 41] [2] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4365 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4553 := (m.poolC true [41, 42] [2] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4725 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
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
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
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
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h52 h63 h64 h78 h79 h84 h93 h99 h102 h106 h108 h116 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u20 := (R u84 Z970 84)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have good : Claims4 f s31467 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3863,(R (R Z7749 u28 28) u99 99),(R u1 Z5 1)⟩,⟨(R u65 Z843 65),Z5249,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1692 65),(R (R Z5715 u102 102) u106 106),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2769,(R Z6496 u28 28),Z2769,Z2769⟩⟩,⟨⟨(R u84 Z187 84),(R (R Z4379 u93 93) u102 102),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1038,Z5398,Z1038,Z1038⟩,⟨Z1928,Z5796,Z1928,Z1928⟩,⟨(R u121 Z2959 121),(R (R Z6712 u52 52) u116 116),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z387,(R Z4571 u106 106),Z387,Z387⟩,⟨(R Z1204 u20 20),(R (R Z5510 u93 93) u102 102),(R Z1204 u20 20),(R Z1204 u20 20)⟩,⟨Z2213,(R Z6016 u108 108),Z2213,Z2213⟩,⟨Z3337,Z6986,Z3337,Z3337⟩⟩,⟨⟨Z589,Z4831,Z589,Z589⟩,⟨(R u84 Z1422 84),(R Z5611 u106 106),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2459,Z6244,Z2459,Z2459⟩,⟨Z3570,(R (R Z7379 u99 99) u108 108),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4010 u106 106),(R (R Z7789 u52 52) u116 116),(R u65 Z25 65)⟩,⟨(R u84 Z891 84),(R Z5271 u106 106),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1741,(R Z5735 u102 102),Z1741,Z1741⟩,⟨Z2848,(R Z6548 u28 28),Z2848,Z2848⟩⟩,⟨⟨(R u78 Z287 78),Z4440,(R u78 Z287 78),(R u78 Z287 78)⟩,⟨(R (R Z1098 u30 30) u54 54),Z5434,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u71 Z2013 71),Z5832,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z3047 121),(R Z6772 u99 99),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z456,Z4632,Z456,Z456⟩,⟨(R u84 Z1225 84),(R (R Z5539 u93 93) u102 102),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2251,(R Z6064 u28 28),Z2251,Z2251⟩,⟨Z3386,Z7035,Z3386,Z3386⟩⟩,⟨⟨(R u78 Z680 78),(R (R (R Z4858 u63 63) u102 102) u127 127),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u84 Z1440 84),Z5633,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u57 Z2518 57),Z6304,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3632,(R (R (R Z7484 u52 52) u108 108) u116 116),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4206,(R (R (R (R Z7828 u52 52) u99 99) u108 108) u116 116),(R u1 Z41 1)⟩,⟨Z935,Z5301,Z935,Z935⟩,⟨Z1820,(R Z5756 u106 106),Z1820,Z1820⟩,⟨Z2888,Z6600,Z2888,Z2888⟩⟩,⟨⟨(R u71 Z318 71),Z4506,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1126,(R (R (R Z5463 u63 63) u102 102) u127 127),Z1126,Z1126⟩,⟨Z2075,(R (R Z5861 u63 63) u127 127),Z2075,Z2075⟩,⟨(R u126 (R u121 Z3155 121) 126),Z6858,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨Z518,(R (R Z4725 u63 63) u127 127),Z518,Z518⟩,⟨(R Z1282 u93 93),(R Z5562 u93 93),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R u46 Z2300 46),Z6124,(R u46 Z2300 46),(R u46 Z2300 46)⟩,⟨Z3446,(R (R Z7154 u99 99) u108 108),Z3446,Z3446⟩⟩,⟨⟨(R u7 Z716 7),Z4883,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1565,(R Z5661 u102 102),Z1565,Z1565⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z6360,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3708,(R (R (R Z7616 u52 52) u99 99) u116 116),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4311 u63 63) u127 127),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z1002 84),Z5343,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1873,(R Z5775 u106 106),Z1873,Z1873⟩,⟨(R Z2930 u116 116),(R Z6660 u108 108),(R Z2930 u116 116),(R Z2930 u116 116)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4542 u102 102),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1163 71),Z5481,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 Z2126 121),Z5972,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z3305 126),Z6919,(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨Z557,Z4811,Z557,Z557⟩,⟨Z1361,(R Z5588 u106 106),Z1361,Z1361⟩,⟨(R u62 (R u46 Z2365 46) 62),Z6188,(R u62 (R u46 Z2365 46) 62),(R u62 (R u46 Z2365 46) 62)⟩,⟨Z3519,Z7262,Z3519,Z3519⟩⟩,⟨⟨(R u78 Z795 78),(R Z5212 u106 106),(R u78 Z795 78),(R u78 Z795 78)⟩,⟨Z1640,Z5689,Z1640,Z1640⟩,⟨(R Z2661 u116 116),(R (R Z6442 u52 52) u116 116),(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3803,(R (R (R Z7683 u52 52) u108 108) u116 116),Z3803,Z3803⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3875,(R (R Z7755 u28 28) u108 108),(R u1 Z13 1)⟩,⟨(R u65 Z854 65),Z5256,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u65 Z1704 65),(R Z5719 u102 102),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u126 Z2803 126),Z6516,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4392 u93 93),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1049,(R (R Z5417 u63 63) u127 127),Z1049,Z1049⟩,⟨(R u7 Z1981 7),(R (R Z5806 u63 63) u127 127),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2963 121),Z6740,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4583 u106 106),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1208 u20 20),(R Z5515 u93 93),(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨(R Z2238 u108 108),Z6028,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3352,(R (R (R Z6999 u28 28) u52 52) u116 116),Z3352,Z3352⟩⟩,⟨⟨(R Z596 u108 108),Z4836,(R Z596 u108 108),(R Z596 u108 108)⟩,⟨Z1426,(R Z5615 u106 106),Z1426,Z1426⟩,⟨Z2488,Z6260,Z2488,Z2488⟩,⟨Z3579,Z7428,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4022,(R (R Z7796 u52 52) u116 116),(R u65 Z29 65)⟩,⟨Z899,Z5278,Z899,Z899⟩,⟨(R Z1761 u102 102),(R Z5741 u102 102),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2855,(R (R (R Z6562 u28 28) u52 52) u116 116),Z2855,Z2855⟩⟩,⟨⟨(R u7 Z303 7),(R (R Z4468 u63 63) u127 127),(R u7 Z303 7),(R u7 Z303 7)⟩,⟨Z1103,(R (R Z5442 u63 63) u127 127),Z1103,Z1103⟩,⟨(R Z2024 u99 99),Z5838,(R Z2024 u99 99),(R Z2024 u99 99)⟩,⟨(R u121 Z3060 121),(R (R Z6791 u52 52) u116 116),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u78 Z472 78),Z4666,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1232,(R (R Z5544 u93 93) u106 106),Z1232,Z1232⟩,⟨Z2255,Z6084,Z2255,Z2255⟩,⟨Z3413,(R (R Z7051 u52 52) u116 116),Z3413,Z3413⟩⟩,⟨⟨(R u78 Z689 78),(R Z4863 u106 106),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z5642 u63 63) u127 127),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u121 Z2541 121),(R Z6324 u99 99),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3645,(R (R Z7510 u52 52) u116 116),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4232,(R (R (R Z7838 u52 52) u108 108) u116 116),(R u65 Z62 65)⟩,⟨Z943,(R (R Z5311 u63 63) u127 127),Z943,Z943⟩,⟨Z1827,(R (R (R Z5760 u63 63) u106 106) u127 127),Z1827,Z1827⟩,⟨Z2907,(R Z6616 u108 108),Z2907,Z2907⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4516 u102 102) u106 106),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u7 Z1132 7),(R Z5467 u106 106),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2079 u102 102),(R (R Z5865 u63 63) u127 127),(R Z2079 u102 102),(R Z2079 u102 102)⟩,⟨(R u126 Z3199 126),(R (R Z6865 u99 99) u108 108),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R Z540 u79 79),Z4772,(R Z540 u79 79),(R Z540 u79 79)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z5571 u63 63) u93 93) u127 127),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2334,(R Z6144 u99 99),Z2334,Z2334⟩,⟨Z3471,Z7176,Z3471,Z3471⟩⟩,⟨⟨(R u7 Z723 7),Z4889,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R (R Z1602 u79 79) u93 93) u127 127),(R Z5666 u106 106),(R (R (R Z1602 u79 79) u93 93) u127 127),(R (R (R Z1602 u79 79) u93 93) u127 127)⟩,⟨(R Z2610 u116 116),Z6392,(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3729,(R Z7629 u108 108),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4328 u102 102),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z1010 84),(R (R Z5362 u63 63) u127 127),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1893,(R Z5780 u106 106),Z1893,Z1893⟩,⟨(R u57 Z2947 57),Z6672,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4553 u106 106),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u71 Z1171 71),Z5494,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u46 Z2143 46),Z5988,(R u46 Z2143 46),(R u46 Z2143 46)⟩,⟨Z3318,Z6926,Z3318,Z3318⟩⟩,⟨⟨(R Z569 u28 28),(R Z4818 u93 93),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨Z1368,(R (R Z5597 u63 63) u127 127),Z1368,Z1368⟩,⟨(R Z2425 u63 63),Z6204,(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3527,(R (R Z7285 u52 52) u116 116),Z3527,Z3527⟩⟩,⟨⟨(R u78 Z799 78),(R Z5222 u93 93),(R u78 Z799 78),(R u78 Z799 78)⟩,⟨Z1652,Z5699,Z1652,Z1652⟩,⟨(R Z2665 u99 99),Z6452,(R Z2665 u99 99),(R Z2665 u99 99)⟩,⟨Z3823,(R Z7701 u108 108),Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3983,(R (R (R (R Z7764 u28 28) u52 52) u108 108) u116 116),(R u1 Z17 1)⟩,⟨Z871,(R Z5262 u102 102),Z871,Z871⟩,⟨Z1718,(R Z5723 u102 102),Z1718,Z1718⟩,⟨(R u126 Z2816 126),(R (R Z6528 u52 52) u116 116),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R (R Z4419 u63 63) u93 93) u127 127),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1073 u93 93),(R Z5422 u93 93),(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨(R u7 Z1990 7),Z5814,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6753,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u65 Z421 65),Z4594,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u84 Z1215 84),(R Z5525 u93 93),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2243,Z6044,Z2243,Z2243⟩,⟨Z3359,(R (R Z7018 u99 99) u108 108),Z3359,Z3359⟩⟩,⟨⟨Z615,Z4842,Z615,Z615⟩,⟨Z1430,Z5620,Z1430,Z1430⟩,⟨(R (R Z2501 u108 108) u110 110),Z6276,(R (R Z2501 u108 108) u110 110),(R (R Z2501 u108 108) u110 110)⟩,⟨Z3594,(R (R (R Z7451 u28 28) u52 52) u116 116),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4034,(R (R Z7806 u52 52) u116 116),(R u65 Z33 65)⟩,⟨(R u84 Z905 84),Z5285,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1773,(R Z5745 u102 102),Z1773,Z1773⟩,⟨Z2864,(R Z6576 u99 99),Z2864,Z2864⟩⟩,⟨⟨(R u7 Z308 7),(R Z4474 u106 106),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1109,(R (R Z5453 u63 63) u127 127),Z1109,Z1109⟩,⟨Z2052,(R (R Z5849 u63 63) u127 127),Z2052,Z2052⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z6840 u28 28),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R Z490 u106 106),(R (R Z4690 u63 63) u127 127),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R u57 Z1248 57),(R (R Z5549 u93 93) u106 106),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2259,(R (R Z6096 u52 52) u116 116),Z2259,Z2259⟩,⟨Z3424,(R (R Z7105 u52 52) u116 116),Z3424,Z3424⟩⟩,⟨⟨(R (R u78 Z701 78) u110 110),(R (R (R Z4867 u63 63) u106 106) u127 127),(R (R u78 Z701 78) u110 110),(R (R u78 Z701 78) u110 110)⟩,⟨(R u126 Z1541 126),(R (R Z5649 u63 63) u127 127),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u121 Z2548 121),Z6340,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3661,(R (R (R Z7529 u28 28) u52 52) u116 116),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4252 u63 63) u127 127),(R (R (R Z7851 u52 52) u108 108) u116 116),(R u65 Z66 65)⟩,⟨(R u84 Z950 84),Z5323,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1836,(R (R (R Z5767 u63 63) u106 106) u127 127),Z1836,Z1836⟩,⟨Z2914,(R Z6636 u99 99),Z2914,Z2914⟩⟩,⟨⟨(R u71 Z332 71),(R Z4526 u102 102),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1141 7),(R Z5471 u106 106),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2083,(R (R Z5871 u63 63) u127 127),Z2083,Z2083⟩,⟨(R u126 Z3204 126),(R (R Z6876 u52 52) u116 116),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R Z545 u79 79),Z4782,(R Z545 u79 79),(R Z545 u79 79)⟩,⟨Z1328,(R (R (R Z5576 u63 63) u93 93) u127 127),Z1328,Z1328⟩,⟨(R Z2344 u110 110),(R (R Z6162 u52 52) u116 116),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3493,(R (R Z7225 u52 52) u116 116),Z3493,Z3493⟩⟩,⟨⟨Z775,(R (R Z4897 u63 63) u127 127),Z775,Z775⟩,⟨Z1606,(R (R (R Z5671 u63 63) u106 106) u127 127),Z1606,Z1606⟩,⟨Z2631,Z6408,Z2631,Z2631⟩,⟨Z3763,(R Z7643 u28 28),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4332 u106 106),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R (R u84 Z1019 84) u116 116),(R Z5371 u102 102),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1914,(R Z5784 u106 106),Z1914,Z1914⟩,⟨(R u121 Z2951 121),(R (R Z6684 u52 52) u116 116),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4560 u106 106),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1177,(R (R Z5498 u63 63) u127 127),Z1177,Z1177⟩,⟨(R u46 Z2154 46),Z5998,(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨Z3322,(R (R Z6957 u52 52) u116 116),Z3322,Z3322⟩⟩,⟨⟨Z574,(R Z4822 u93 93),Z574,Z574⟩,⟨Z1384,(R Z5602 u102 102),Z1384,Z1384⟩,⟨Z2432,(R Z6218 u108 108),Z2432,Z2432⟩,⟨Z3546,(R (R Z7290 u52 52) u116 116),Z3546,Z3546⟩⟩,⟨⟨Z804,(R Z5230 u93 93),Z804,Z804⟩,⟨Z1656,(R (R Z5706 u63 63) u127 127),Z1656,Z1656⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z6468 u99 99),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3833,(R Z7723 u108 108),Z3833,Z3833⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4002,(R (R Z7774 u52 52) u116 116),(R u65 Z21 65)⟩,⟨(R Z885 u20 20),(R (R (R Z5267 u63 63) u102 102) u127 127),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1726,(R Z5728 u102 102),Z1726,Z1726⟩,⟨Z2828,(R Z6536 u28 28),Z2828,Z2828⟩⟩,⟨⟨(R Z268 u14 14),(R Z4430 u106 106),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1077,(R (R (R Z5430 u63 63) u93 93) u127 127),Z1077,Z1077⟩,⟨(R u7 Z1996 7),(R (R Z5822 u63 63) u127 127),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z3022 57),(R Z6757 u99 99),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u65 Z431 65),Z4614,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u84 Z1221 84),(R (R Z5534 u93 93) u102 102),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2247,Z6054,Z2247,Z2247⟩,⟨Z3378,(R Z7023 u108 108),Z3378,Z3378⟩⟩,⟨⟨Z625,(R Z4853 u102 102),Z625,Z625⟩,⟨(R u84 Z1434 84),Z5625,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R (R Z2506 u108 108) u110 110),(R (R Z6288 u52 52) u116 116),(R (R Z2506 u108 108) u110 110),(R (R Z2506 u108 108) u110 110)⟩,⟨Z3615,(R (R (R Z7472 u52 52) u99 99) u116 116),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4048 u63 63) u127 127),(R (R Z7817 u52 52) u116 116),(R u1 Z37 1)⟩,⟨Z910,Z5296,Z910,Z910⟩,⟨Z1790,(R (R (R Z5751 u63 63) u102 102) u127 127),Z1790,Z1790⟩,⟨(R Z2875 u127 127),Z6592,(R Z2875 u127 127),(R Z2875 u127 127)⟩⟩,⟨⟨(R u7 Z314 7),Z4486,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1121,(R Z5458 u102 102),Z1121,Z1121⟩,⟨Z2062,(R (R Z5856 u63 63) u127 127),Z2062,Z2062⟩,⟨(R Z3119 u116 116),(R (R (R Z6846 u28 28) u52 52) u116 116),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨Z503,(R (R Z4707 u63 63) u127 127),Z503,Z503⟩,⟨(R u121 Z1270 121),(R Z5556 u93 93),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2264,Z6110,Z2264,Z2264⟩,⟨Z3430,(R (R Z7143 u52 52) u116 116),Z3430,Z3430⟩⟩,⟨⟨(R u7 Z707 7),Z4873,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u126 (R u78 Z1546 78) 126),(R Z5654 u102 102),(R u126 (R u78 Z1546 78) 126),(R u126 (R u78 Z1546 78) 126)⟩,⟨Z2560,Z6352,Z2560,Z2560⟩,⟨Z3691,(R Z7601 u108 108),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4275 u106 106),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z997 84),(R (R Z5330 u93 93) u106 106),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R (R Z1867 u99 99) u116 116),(R Z5771 u106 106),(R (R Z1867 u99 99) u116 116),(R (R Z1867 u99 99) u116 116)⟩,⟨(R Z2926 u116 116),(R (R (R Z6646 u52 52) u99 99) u116 116),(R Z2926 u116 116),(R Z2926 u116 116)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4534 u102 102),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1148 7),Z5476,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2105,Z5962,Z2105,Z2105⟩,⟨(R u126 Z3301 126),Z6904,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨Z550,(R Z4802 u102 102),Z550,Z550⟩,⟨Z1340,(R Z5581 u93 93),Z1340,Z1340⟩,⟨(R u62 (R u46 Z2354 46) 62),Z6174,(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,⟨Z3501,(R (R Z7253 u28 28) u108 108),Z3501,Z3501⟩⟩,⟨⟨(R Z781 u14 14),(R (R Z4903 u63 63) u127 127),(R Z781 u14 14),(R Z781 u14 14)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5677,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R Z2637 u52 52),Z6428,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3782,Z7661,Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),(R (R Z4365 u63 63) u127 127),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1023,(R Z5378 u106 106),Z1023,Z1023⟩,⟨(R Z1922 u102 102),(R (R (R Z5788 u63 63) u106 106) u127 127),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u121 Z2955 121),(R (R Z6702 u52 52) u116 116),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4564 u106 106),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1197,(R (R Z5505 u63 63) u127 127),Z1197,Z1197⟩,⟨Z2196,Z6008,Z2196,Z2196⟩,⟨Z3327,(R Z6975 u99 99),Z3327,Z3327⟩⟩,⟨⟨Z580,(R Z4827 u102 102),Z580,Z580⟩,⟨Z1391,(R (R (R Z5607 u63 63) u102 102) u127 127),Z1391,Z1391⟩,⟨(R (R Z2452 u79 79) u127 127),(R (R Z6228 u52 52) u116 116),(R (R Z2452 u79 79) u127 127),(R (R Z2452 u79 79) u127 127)⟩,⟨Z3563,(R Z7339 u108 108),Z3563,Z3563⟩⟩,⟨⟨(R u1 Z817 1),(R Z5237 u106 106),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u1 Z1663 1),(R (R Z5711 u102 102) u106 106),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2758,Z6484,Z2758,Z2758⟩,⟨Z3859,(R (R Z7737 u28 28) u108 108),Z3859,Z3859⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3864,(R (R (R Z7750 u28 28) u99 99) u108 108),(R u1 Z6 1)⟩,⟨(R u65 Z845 65),Z5251,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1694 65),(R (R (R (R Z5716 u63 63) u102 102) u106 106) u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2770,Z6500,Z2770,Z2770⟩⟩,⟨⟨Z189,(R (R Z4383 u93 93) u106 106),Z189,Z189⟩,⟨Z1041,(R (R Z5407 u63 63) u127 127),Z1041,Z1041⟩,⟨(R u46 Z1929 46),Z5799,(R u46 Z1929 46),(R u46 Z1929 46)⟩,⟨(R u121 Z2960 121),(R Z6724 u99 99),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4575 u106 106),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1205 u20 20),(R (R Z5511 u93 93) u106 106),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2234,Z6020,Z2234,Z2234⟩,⟨Z3339,(R (R Z6990 u52 52) u116 116),Z3339,Z3339⟩⟩,⟨⟨Z593,Z4832,Z593,Z593⟩,⟨Z1423,(R Z5612 u106 106),Z1423,Z1423⟩,⟨Z2461,Z6248,Z2461,Z2461⟩,⟨Z3572,(R (R (R Z7393 u52 52) u108 108) u116 116),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4011 u106 106),(R Z7791 u108 108),(R u65 Z26 65)⟩,⟨(R u84 Z892 84),(R Z5274 u106 106),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1754,(R Z5736 u102 102),Z1754,Z1754⟩,⟨(R Z2849 u63 63),(R Z6552 u28 28),(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨(R u78 Z290 78),Z4444,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R (R Z1100 u30 30) u54 54),Z5437,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u71 Z2018 71),(R (R Z5834 u63 63) u127 127),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z3048 121),(R Z6783 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R Z461 u14 14),Z4636,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R u84 Z1226 84),(R (R (R (R Z5541 u63 63) u93 93) u102 102) u127 127),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2252,Z6068,Z2252,Z2252⟩,⟨Z3388,(R (R Z7036 u52 52) u116 116),Z3388,Z3388⟩⟩,⟨⟨(R u78 Z681 78),(R Z4859 u106 106),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨Z1443,Z5635,Z1443,Z1443⟩,⟨(R u57 Z2524 57),Z6308,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3633,(R Z7485 u108 108),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4210 u102 102),(R (R (R Z7830 u52 52) u99 99) u116 116),(R u1 Z43 1)⟩,⟨(R Z938 u20 20),(R (R Z5302 u63 63) u127 127),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1822,(R Z5757 u106 106),Z1822,Z1822⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),(R Z6602 u99 99),(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4510 u63 63) u127 127),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1127,(R Z5464 u106 106),Z1127,Z1127⟩,⟨Z2076,(R (R Z5862 u63 63) u127 127),Z2076,Z2076⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6859 u108 108),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z519,(R (R Z4730 u63 63) u127 127),Z519,Z519⟩,⟨Z1288,(R (R (R Z5565 u63 63) u93 93) u127 127),Z1288,Z1288⟩,⟨(R u46 Z2302 46),Z6128,(R u46 Z2302 46),(R u46 Z2302 46)⟩,⟨Z3447,(R (R (R Z7156 u52 52) u99 99) u116 116),Z3447,Z3447⟩⟩,⟨⟨(R u7 Z719 7),Z4884,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1574,(R (R (R Z5662 u63 63) u102 102) u127 127),Z1574,Z1574⟩,⟨Z2596,(R Z6364 u28 28),Z2596,Z2596⟩,⟨Z3713,(R (R Z7625 u52 52) u116 116),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4322,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z1004 84),Z5347,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1879,(R Z5776 u106 106),Z1879,Z1879⟩,⟨(R u57 Z2939 57),Z6664,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4546 u102 102),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u71 Z1165 71),Z5483,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 Z2128 121),Z5976,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 Z3306 126),Z6920,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z559,(R (R Z4812 u63 63) u127 127),Z559,Z559⟩,⟨(R Z1363 u28 28),Z5589,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2401,Z6192,Z2401,Z2401⟩,⟨Z3521,(R (R Z7263 u52 52) u116 116),Z3521,Z3521⟩⟩,⟨⟨(R u78 Z796 78),Z5214,(R u78 Z796 78),(R u78 Z796 78)⟩,⟨Z1644,Z5691,Z1644,Z1644⟩,⟨(R (R Z2662 u99 99) u116 116),(R (R Z6444 u52 52) u116 116),(R (R Z2662 u99 99) u116 116),(R (R Z2662 u99 99) u116 116)⟩,⟨Z3805,(R (R Z7687 u52 52) u116 116),Z3805,Z3805⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3881,(R (R (R Z7757 u28 28) u52 52) u116 116),(R u1 Z14 1)⟩,⟨(R u65 Z856 65),(R (R Z5258 u102 102) u106 106),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1706 u99 99),(R Z5720 u102 102),(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨(R u126 Z2807 126),(R Z6520 u108 108),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4396 u93 93),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1053,(R Z5418 u93 93),Z1053,Z1053⟩,⟨(R u7 Z1984 7),Z5809,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2964 121),(R Z6741 u99 99),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4584 u106 106),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u84 Z1209 84),(R Z5517 u93 93),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R (R Z2239 u99 99) u108 108),Z6032,(R (R Z2239 u99 99) u108 108),(R (R Z2239 u99 99) u108 108)⟩,⟨Z3353,Z7003,Z3353,Z3353⟩⟩,⟨⟨(R Z597 u108 108),(R (R Z4837 u63 63) u127 127),(R Z597 u108 108),(R Z597 u108 108)⟩,⟨Z1427,(R (R (R Z5616 u63 63) u106 106) u127 127),Z1427,Z1427⟩,⟨Z2489,Z6264,Z2489,Z2489⟩,⟨Z3589,(R Z7440 u108 108),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4026,(R Z7798 u99 99),(R u65 Z30 65)⟩,⟨(R u84 Z901 84),Z5282,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R Z1762 u106 106),(R (R (R Z5742 u63 63) u102 102) u127 127),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2857,(R (R (R Z6564 u28 28) u52 52) u116 116),Z2857,Z2857⟩⟩,⟨⟨(R u7 Z304 7),(R Z4470 u102 102),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1105,(R Z5444 u106 106),Z1105,Z1105⟩,⟨Z2030,(R (R Z5842 u63 63) u127 127),Z2030,Z2030⟩,⟨(R Z3069 u127 127),(R Z6814 u108 108),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R u78 Z477 78),Z4668,(R u78 Z477 78),(R u78 Z477 78)⟩,⟨Z1235,(R (R Z5545 u93 93) u106 106),Z1235,Z1235⟩,⟨Z2256,(R Z6088 u108 108),Z2256,Z2256⟩,⟨Z3415,(R Z7072 u28 28),Z3415,Z3415⟩⟩,⟨⟨(R u78 Z690 78),(R Z4864 u106 106),(R u78 Z690 78),(R u78 Z690 78)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5643,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u121 Z2542 121),Z6328,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3647,(R (R Z7520 u52 52) u116 116),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4239,(R (R (R Z7844 u52 52) u108 108) u116 116),(R u65 Z63 65)⟩,⟨(R u84 Z945 84),(R (R Z5312 u63 63) u127 127),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1829,(R Z5762 u106 106),Z1829,Z1829⟩,⟨Z2908,(R (R Z6622 u52 52) u116 116),Z2908,Z2908⟩⟩,⟨⟨(R u71 Z326 71),(R Z4518 u102 102),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u7 Z1135 7),(R Z5468 u106 106),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2080 u102 102),(R (R Z5867 u63 63) u127 127),(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨(R u126 Z3200 126),(R Z6866 u99 99),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R Z541 u79 79),(R Z4774 u106 106),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5573 u93 93),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2336,Z6148,Z2336,Z2336⟩,⟨Z3472,(R Z7192 u28 28),Z3472,Z3472⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4893 u63 63) u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R (R Z1603 u79 79) u93 93) u127 127),(R Z5668 u106 106),(R (R (R Z1603 u79 79) u93 93) u127 127),(R (R (R Z1603 u79 79) u93 93) u127 127)⟩,⟨Z2611,(R (R Z6394 u52 52) u116 116),Z2611,Z2611⟩,⟨Z3754,(R (R Z7632 u52 52) u116 116),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4329 u106 106),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z1013 84),(R (R Z5363 u102 102) u106 106),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1897,(R Z5781 u106 106),Z1897,Z1897⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z6676 u108 108),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4554 u106 106),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u71 Z1172 71),Z5495,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u46 Z2147 46),(R Z5990 u28 28),(R u46 Z2147 46),(R u46 Z2147 46)⟩,⟨Z3319,(R Z6928 u108 108),Z3319,Z3319⟩⟩,⟨⟨(R Z570 u28 28),(R Z4819 u93 93),(R Z570 u28 28),(R Z570 u28 28)⟩,⟨Z1372,(R (R Z5598 u102 102) u106 106),Z1372,Z1372⟩,⟨(R Z2427 u63 63),(R Z6208 u99 99),(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3528,(R Z7287 u108 108),Z3528,Z3528⟩⟩,⟨⟨(R u78 Z800 78),(R (R Z5224 u93 93) u102 102),(R u78 Z800 78),(R u78 Z800 78)⟩,⟨Z1653,(R (R Z5701 u63 63) u127 127),Z1653,Z1653⟩,⟨Z2719,(R Z6456 u28 28),Z2719,Z2719⟩,⟨Z3824,(R (R Z7703 u52 52) u116 116),Z3824,Z3824⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3990,(R (R Z7765 u28 28) u108 108),(R u1 Z18 1)⟩,⟨Z873,(R Z5263 u102 102),Z873,Z873⟩,⟨Z1720,(R (R (R Z5724 u63 63) u102 102) u127 127),Z1720,Z1720⟩,⟨(R Z2821 u102 102),Z6530,(R Z2821 u102 102),(R Z2821 u102 102)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R (R Z4420 u63 63) u93 93) u127 127),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1074 u93 93),(R Z5423 u93 93),(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨(R u7 Z1992 7),(R (R Z5815 u63 63) u127 127),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3018,(R Z6754 u28 28),Z3018,Z3018⟩⟩,⟨⟨(R u65 Z422 65),Z4595,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1217,(R (R (R Z5531 u63 63) u93 93) u127 127),Z1217,Z1217⟩,⟨Z2244,Z6046,Z2244,Z2244⟩,⟨Z3372,(R Z7019 u99 99),Z3372,Z3372⟩⟩,⟨⟨(R Z620 u14 14),Z4847,(R Z620 u14 14),(R Z620 u14 14)⟩,⟨(R u84 Z1431 84),Z5622,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R (R Z2502 u108 108) u110 110),(R Z6280 u108 108),(R (R Z2502 u108 108) u110 110),(R (R Z2502 u108 108) u110 110)⟩,⟨Z3608,(R Z7457 u108 108),Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4039,(R Z7808 u108 108),(R u65 Z34 65)⟩,⟨(R u84 Z906 84),(R (R Z5291 u63 63) u127 127),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1782,(R (R (R Z5746 u63 63) u102 102) u127 127),Z1782,Z1782⟩,⟨(R Z2872 u127 127),Z6580,(R Z2872 u127 127),(R Z2872 u127 127)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4475 u106 106),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1112,(R (R Z5454 u102 102) u106 106),Z1112,Z1112⟩,⟨Z2053,(R (R Z5851 u63 63) u127 127),Z2053,Z2053⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R Z6841 u28 28) u99 99),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z493,Z4695,Z493,Z493⟩,⟨(R u57 Z1250 57),(R (R (R (R Z5550 u63 63) u93 93) u106 106) u127 127),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2260,Z6100,Z2260,Z2260⟩,⟨Z3425,Z7112,Z3425,Z3425⟩⟩,⟨⟨(R (R u78 Z702 78) u110 110),Z4869,(R (R u78 Z702 78) u110 110),(R (R u78 Z702 78) u110 110)⟩,⟨(R u126 (R u78 Z1542 78) 126),(R (R Z5651 u63 63) u127 127),(R u126 (R u78 Z1542 78) 126),(R u126 (R u78 Z1542 78) 126)⟩,⟨(R u121 Z2550 121),(R (R Z6342 u52 52) u116 116),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3663,(R (R Z7537 u52 52) u116 116),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4266,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z952 84),Z5325,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1857,(R Z5768 u106 106),Z1857,Z1857⟩,⟨Z2920,(R (R Z6638 u99 99) u108 108),Z2920,Z2920⟩⟩,⟨⟨(R (R u71 Z333 71) u79 79),(R Z4528 u102 102),(R (R u71 Z333 71) u79 79),(R (R u71 Z333 71) u79 79)⟩,⟨(R u7 Z1143 7),(R (R (R Z5472 u63 63) u106 106) u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u57 Z2086 57),(R (R Z5872 u63 63) u127 127),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 Z3206 126),(R Z6878 u108 108),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z546,(R (R Z4783 u63 63) u127 127),Z546,Z546⟩,⟨Z1336,(R Z5577 u93 93),Z1336,Z1336⟩,⟨(R Z2345 u110 110),(R (R Z6164 u52 52) u116 116),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3495,Z7235,Z3495,Z3495⟩⟩,⟨⟨Z777,(R (R Z4900 u63 63) u127 127),Z777,Z777⟩,⟨Z1614,Z5673,Z1614,Z1614⟩,⟨Z2632,(R Z6412 u28 28),Z2632,Z2632⟩,⟨Z3776,(R (R Z7648 u28 28) u108 108),Z3776,Z3776⟩⟩⟩,⟨⟨⟨Z163,Z4340,Z163,Z163⟩,⟨(R (R u84 Z1020 84) u116 116),(R (R (R Z5372 u63 63) u102 102) u127 127),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R Z1919 u102 102),(R (R (R Z5785 u63 63) u106 106) u127 127),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u121 Z2952 121),Z6688,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4561 u106 106),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1182,Z5499,Z1182,Z1182⟩,⟨(R Z2160 u58 58),Z6000,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨Z3323,Z6965,Z3323,Z3323⟩⟩,⟨⟨Z575,(R Z4823 u93 93),Z575,Z575⟩,⟨Z1388,(R Z5603 u102 102),Z1388,Z1388⟩,⟨Z2438,(R Z6220 u108 108),Z2438,Z2438⟩,⟨Z3547,(R (R Z7292 u52 52) u116 116),Z3547,Z3547⟩⟩,⟨⟨(R Z809 u79 79),(R Z5231 u93 93),(R Z809 u79 79),(R Z809 u79 79)⟩,⟨Z1657,(R (R Z5707 u63 63) u127 127),Z1657,Z1657⟩,⟨(R (R Z2744 u54 54) u61 61),Z6472,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3835,(R (R (R Z7728 u52 52) u108 108) u116 116),Z3835,Z3835⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4005 u102 102),(R (R Z7778 u99 99) u108 108),(R u65 Z22 65)⟩,⟨(R Z886 u20 20),(R Z5268 u106 106),(R Z886 u20 20),(R Z886 u20 20)⟩,⟨Z1729,(R Z5730 u102 102),Z1729,Z1729⟩,⟨Z2829,(R (R Z6542 u28 28) u99 99),Z2829,Z2829⟩⟩,⟨⟨(R Z269 u14 14),(R Z4431 u106 106),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1079,Z5431,Z1079,Z1079⟩,⟨(R u7 Z1997 7),Z5828,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z3032 57),(R Z6760 u108 108),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z440,(R (R Z4618 u63 63) u127 127),Z440,Z440⟩,⟨Z1222,(R (R Z5536 u93 93) u102 102),Z1222,Z1222⟩,⟨Z2248,Z6056,Z2248,Z2248⟩,⟨Z3382,Z7024,Z3382,Z3382⟩⟩,⟨⟨(R u78 Z632 78),(R Z4854 u102 102),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u84 Z1435 84),Z5629,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u57 Z2509 57),Z6292,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3616,(R Z7475 u108 108),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4192,(R (R (R Z7821 u52 52) u99 99) u116 116),(R u1 Z38 1)⟩,⟨Z915,(R (R Z5297 u63 63) u127 127),Z915,Z915⟩,⟨Z1791,(R (R (R Z5752 u63 63) u102 102) u127 127),Z1791,Z1791⟩,⟨(R Z2876 u127 127),(R (R Z6594 u52 52) u116 116),(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u7 Z315 7),Z4490,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1123,(R Z5459 u102 102),Z1123,Z1123⟩,⟨Z2064,Z5857,Z2064,Z2064⟩,⟨(R Z3120 u108 108),(R Z6852 u108 108),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨Z514,Z4716,Z514,Z514⟩,⟨(R u121 Z1271 121),(R (R (R Z5558 u63 63) u93 93) u127 127),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2295,Z6112,Z2295,Z2295⟩,⟨Z3433,(R Z7145 u99 99),Z3433,Z3433⟩⟩,⟨⟨(R u7 Z710 7),Z4874,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1553,(R Z5656 u102 102),Z1553,Z1553⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z6354,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3696,(R (R Z7603 u52 52) u116 116),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4278,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z998 84),(R (R (R Z5339 u63 63) u93 93) u127 127),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R (R (R Z1868 u99 99) u108 108) u116 116),(R Z5772 u106 106),(R (R (R Z1868 u99 99) u108 108) u116 116),(R (R (R Z1868 u99 99) u108 108) u116 116)⟩,⟨(R Z2927 u116 116),(R (R (R Z6648 u52 52) u99 99) u116 116),(R Z2927 u116 116),(R Z2927 u116 116)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4535 u102 102),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1149 7),Z5478,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 Z2121 121),Z5964,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u126 Z3302 126),Z6905,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z551,(R Z4803 u106 106),Z551,Z551⟩,⟨Z1341,(R (R (R Z5583 u63 63) u93 93) u127 127),Z1341,Z1341⟩,⟨(R u62 (R u46 Z2356 46) 62),Z6176,(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,⟨Z3503,(R (R (R Z7255 u28 28) u52 52) u116 116),Z3503,Z3503⟩⟩,⟨⟨(R Z782 u14 14),(R Z5198 u106 106),(R Z782 u14 14),(R Z782 u14 14)⟩,⟨Z1633,Z5678,Z1633,Z1633⟩,⟨Z2652,Z6432,Z2652,Z2652⟩,⟨Z3783,(R Z7663 u108 108),Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),(R (R Z4366 u63 63) u127 127),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1025,(R Z5380 u106 106),Z1025,Z1025⟩,⟨Z1923,Z5789,Z1923,Z1923⟩,⟨(R u121 Z2956 121),(R (R Z6704 u52 52) u116 116),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4566 u106 106),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1198,(R (R Z5507 u63 63) u127 127),Z1198,Z1198⟩,⟨Z2198,Z6010,Z2198,Z2198⟩,⟨Z3328,Z6976,Z3328,Z3328⟩⟩,⟨⟨Z583,(R Z4828 u106 106),Z583,Z583⟩,⟨Z1392,(R Z5608 u106 106),Z1392,Z1392⟩,⟨(R (R Z2453 u79 79) u127 127),Z6232,(R (R Z2453 u79 79) u127 127),(R (R Z2453 u79 79) u127 127)⟩,⟨Z3564,Z7342,Z3564,Z3564⟩⟩,⟨⟨(R u1 Z823 1),Z5238,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u1 Z1666 1),(R (R Z5712 u102 102) u106 106),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2761,(R (R Z6486 u52 52) u116 116),Z2761,Z2761⟩,⟨Z3860,(R Z7738 u28 28),Z3860,Z3860⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3866,(R (R (R (R Z7752 u28 28) u52 52) u99 99) u116 116),(R u1 Z7 1)⟩,⟨(R u65 Z847 65),Z5253,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u65 Z1695 65),(R Z5717 u102 102),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2771,(R Z6508 u99 99),Z2771,Z2771⟩⟩,⟨⟨Z194,(R (R Z4384 u93 93) u106 106),Z194,Z194⟩,⟨Z1044,(R (R Z5414 u63 63) u127 127),Z1044,Z1044⟩,⟨(R u46 Z1935 46),Z5800,(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨(R u121 Z2961 121),(R Z6738 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4578 u106 106),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1206,(R Z5512 u93 93),Z1206,Z1206⟩,⟨(R (R Z2236 u99 99) u108 108),(R (R Z6022 u52 52) u116 116),(R (R Z2236 u99 99) u108 108),(R (R Z2236 u99 99) u108 108)⟩,⟨Z3341,(R Z6992 u28 28),Z3341,Z3341⟩⟩,⟨⟨(R Z594 u108 108),Z4833,(R Z594 u108 108),(R Z594 u108 108)⟩,⟨Z1424,(R Z5613 u106 106),Z1424,Z1424⟩,⟨Z2463,Z6252,Z2463,Z2463⟩,⟨Z3574,(R Z7419 u108 108),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4012 u106 106),(R (R (R Z7792 u52 52) u108 108) u116 116),(R u65 Z27 65)⟩,⟨(R u84 Z894 84),(R Z5275 u106 106),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R (R Z1759 u102 102) u106 106),(R (R (R Z5737 u63 63) u102 102) u127 127),(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,⟨Z2852,(R (R Z6556 u28 28) u108 108),Z2852,Z2852⟩⟩,⟨⟨(R Z296 u102 102),Z4464,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5438,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u71 Z2019 71),(R (R Z5836 u63 63) u127 127),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z3058 121),(R Z6786 u99 99),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R Z462 u14 14),(R (R Z4646 u63 63) u127 127),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R u84 Z1227 84),(R (R Z5542 u93 93) u106 106),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2253,(R Z6076 u99 99),Z2253,Z2253⟩,⟨Z3390,(R Z7043 u28 28),Z3390,Z3390⟩⟩,⟨⟨(R u78 Z683 78),(R Z4861 u106 106),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1458,Z5636,Z1458,Z1458⟩,⟨(R u121 Z2535 121),(R Z6312 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3642,(R (R Z7488 u52 52) u116 116),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4214 u106 106),(R (R (R Z7832 u52 52) u99 99) u116 116),(R u1 Z44 1)⟩,⟨(R Z940 u20 20),(R (R Z5306 u63 63) u127 127),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1823,(R Z5758 u106 106),Z1823,Z1823⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),(R Z6604 u99 99),(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4514 u102 102) u106 106),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1128,(R Z5465 u106 106),Z1128,Z1128⟩,⟨(R Z2077 u102 102),Z5863,(R Z2077 u102 102),(R Z2077 u102 102)⟩,⟨(R u126 Z3195 126),(R (R Z6861 u52 52) u116 116),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z529,(R Z4770 u93 93),Z529,Z529⟩,⟨Z1296,(R Z5566 u93 93),Z1296,Z1296⟩,⟨(R u46 Z2304 46),(R Z6132 u28 28),(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3469,(R (R (R Z7168 u52 52) u108 108) u116 116),Z3469,Z3469⟩⟩,⟨⟨(R u7 Z720 7),Z4887,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1584,(R Z5663 u106 106),Z1584,Z1584⟩,⟨(R Z2607 u116 116),Z6368,(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3716,(R Z7627 u108 108),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4326 u102 102),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z1007 84),(R (R Z5351 u63 63) u127 127),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1885,(R Z5777 u106 106),Z1885,Z1885⟩,⟨(R u57 Z2941 57),(R (R Z6666 u52 52) u116 116),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4547 u102 102),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1167 71),(R (R Z5487 u63 63) u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2138,Z5980,Z2138,Z2138⟩,⟨(R Z3315 u127 127),Z6924,(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨Z561,(R (R Z4815 u93 93) u102 102),Z561,Z561⟩,⟨(R Z1364 u28 28),Z5591,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2402,(R Z6196 u28 28),Z2402,Z2402⟩,⟨Z3522,(R Z7268 u108 108),Z3522,Z3522⟩⟩,⟨⟨(R u78 Z797 78),Z5220,(R u78 Z797 78),(R u78 Z797 78)⟩,⟨Z1646,(R (R Z5692 u63 63) u127 127),Z1646,Z1646⟩,⟨(R (R Z2663 u99 99) u116 116),Z6448,(R (R Z2663 u99 99) u116 116),(R (R Z2663 u99 99) u116 116)⟩,⟨Z3806,(R Z7688 u28 28),Z3806,Z3806⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3939,(R (R Z7759 u28 28) u108 108),(R u1 Z15 1)⟩,⟨Z859,(R Z5259 u102 102),Z859,Z859⟩,⟨Z1712,(R Z5721 u102 102),Z1712,Z1712⟩,⟨(R u126 Z2809 126),Z6524,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4416 u93 93),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1056,(R (R Z5420 u93 93) u102 102),Z1056,Z1056⟩,⟨(R u7 Z1986 7),(R (R Z5810 u63 63) u127 127),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6744 u108 108),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u65 Z415 65),(R (R (R Z4587 u63 63) u106 106) u127 127),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1212,(R (R (R Z5520 u63 63) u93 93) u127 127),Z1212,Z1212⟩,⟨(R (R Z2240 u99 99) u108 108),Z6036,(R (R Z2240 u99 99) u108 108),(R (R Z2240 u99 99) u108 108)⟩,⟨Z3355,(R (R Z7007 u52 52) u116 116),Z3355,Z3355⟩⟩,⟨⟨(R Z598 u108 108),(R Z4839 u106 106),(R Z598 u108 108),(R Z598 u108 108)⟩,⟨(R u84 Z1428 84),Z5618,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2490,(R Z6268 u99 99),Z2490,Z2490⟩,⟨Z3591,(R Z7448 u28 28),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4027,(R (R Z7799 u99 99) u108 108),(R u65 Z31 65)⟩,⟨(R u84 Z903 84),Z5283,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R (R Z1763 u102 102) u106 106),(R Z5743 u102 102),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨Z2858,(R Z6568 u28 28),Z2858,Z2858⟩⟩,⟨⟨(R u7 Z305 7),(R Z4471 u102 102),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1106,Z5449,Z1106,Z1106⟩,⟨Z2042,(R (R Z5846 u63 63) u127 127),Z2042,Z2042⟩,⟨Z3071,Z6823,Z3071,Z3071⟩⟩,⟨⟨(R u78 Z478 78),(R (R Z4672 u63 63) u127 127),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R u57 Z1239 57),(R (R Z5547 u93 93) u106 106),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2257,Z6092,Z2257,Z2257⟩,⟨Z3417,(R (R Z7080 u52 52) u116 116),Z3417,Z3417⟩⟩,⟨⟨(R u78 Z692 78),(R Z4865 u106 106),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z5646 u63 63) u127 127),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u121 Z2544 121),Z6332,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3649,(R Z7522 u28 28),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4240,(R (R Z7848 u52 52) u116 116),(R u65 Z64 65)⟩,⟨(R u84 Z947 84),(R Z5316 u102 102),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1831,(R Z5763 u106 106),Z1831,Z1831⟩,⟨Z2912,(R (R Z6624 u52 52) u116 116),Z2912,Z2912⟩⟩,⟨⟨(R u71 Z328 71),(R Z4519 u102 102),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u7 Z1137 7),(R Z5469 u106 106),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2081,(R (R Z5868 u63 63) u127 127),Z2081,Z2081⟩,⟨(R u126 Z3201 126),(R (R (R Z6867 u52 52) u99 99) u116 116),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z543,Z4775,Z543,Z543⟩,⟨Z1317,(R Z5574 u93 93),Z1317,Z1317⟩,⟨Z2339,Z6152,Z2339,Z2339⟩,⟨Z3489,(R (R Z7200 u52 52) u116 116),Z3489,Z3489⟩⟩,⟨⟨Z758,Z4894,Z758,Z758⟩,⟨(R (R Z1604 u79 79) u127 127),(R Z5669 u106 106),(R (R Z1604 u79 79) u127 127),(R (R Z1604 u79 79) u127 127)⟩,⟨(R Z2612 u116 116),Z6400,(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3756,(R Z7633 u28 28),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4330 u106 106),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z1017 84),(R Z5366 u102 102),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1909,(R (R (R Z5782 u63 63) u106 106) u127 127),Z1909,Z1909⟩,⟨(R u121 Z2949 121),Z6680,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4555 u106 106),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u71 Z1174 71),Z5496,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u46 Z2149 46),(R Z5992 u28 28),(R u46 Z2149 46),(R u46 Z2149 46)⟩,⟨Z3320,Z6931,Z3320,Z3320⟩⟩,⟨⟨(R Z571 u28 28),(R Z4820 u93 93),(R Z571 u28 28),(R Z571 u28 28)⟩,⟨Z1373,(R Z5599 u102 102),Z1373,Z1373⟩,⟨Z2428,Z6212,Z2428,Z2428⟩,⟨Z3531,(R (R (R Z7288 u52 52) u108 108) u116 116),Z3531,Z3531⟩⟩,⟨⟨Z802,(R (R Z5225 u93 93) u106 106),Z802,Z802⟩,⟨Z1654,(R (R Z5704 u63 63) u127 127),Z1654,Z1654⟩,⟨Z2735,Z6460,Z2735,Z2735⟩,⟨Z3829,(R (R Z7714 u99 99) u108 108),Z3829,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z3995 u93 93),(R (R (R Z7766 u28 28) u52 52) u116 116),(R u65 Z19 65)⟩,⟨Z882,(R Z5265 u102 102),Z882,Z882⟩,⟨Z1723,(R Z5726 u102 102),Z1723,Z1723⟩,⟨Z2825,Z6532,Z2825,Z2825⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4426 u102 102),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1075 u93 93),(R Z5426 u93 93),(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨(R u7 Z1993 7),(R (R Z5816 u63 63) u127 127),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z3020 57),Z6755,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u65 Z424 65),Z4596,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u84 Z1219 84),(R (R (R Z5532 u93 93) u102 102) u106 106),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2245,Z6048,Z2245,Z2245⟩,⟨Z3373,(R (R (R Z7020 u52 52) u99 99) u116 116),Z3373,Z3373⟩⟩,⟨⟨(R Z621 u14 14),(R (R Z4848 u63 63) u127 127),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1432,Z5623,Z1432,Z1432⟩,⟨(R (R Z2503 u108 108) u110 110),Z6284,(R (R Z2503 u108 108) u110 110),(R (R Z2503 u108 108) u110 110)⟩,⟨Z3613,(R (R Z7459 u52 52) u116 116),Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z35,Z4042,(R (R Z7810 u52 52) u116 116),Z35⟩,⟨Z908,Z5292,Z908,Z908⟩,⟨Z1787,(R Z5748 u102 102),Z1787,Z1787⟩,⟨(R Z2873 u127 127),Z6584,(R Z2873 u127 127),(R Z2873 u127 127)⟩⟩,⟨⟨(R u7 Z310 7),(R Z4476 u106 106),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1114,(R Z5455 u102 102),Z1114,Z1114⟩,⟨Z2055,(R (R Z5852 u63 63) u127 127),Z2055,Z2055⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R Z6843 u28 28),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z497,Z4696,Z497,Z497⟩,⟨(R u57 Z1251 57),(R Z5551 u93 93),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2261,Z6102,Z2261,Z2261⟩,⟨Z3427,(R Z7128 u28 28),Z3427,Z3427⟩⟩,⟨⟨(R (R u78 Z703 78) u110 110),Z4871,(R (R u78 Z703 78) u110 110),(R (R u78 Z703 78) u110 110)⟩,⟨(R u126 Z1544 126),(R (R Z5652 u63 63) u127 127),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u121 Z2551 121),(R (R Z6344 u52 52) u116 116),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3689,(R (R (R Z7562 u52 52) u108 108) u116 116),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4271 u102 102),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z958,(R (R Z5326 u63 63) u127 127),Z958,Z958⟩,⟨(R (R (R Z1865 u99 99) u108 108) u116 116),(R Z5769 u106 106),(R (R (R Z1865 u99 99) u108 108) u116 116),(R (R (R Z1865 u99 99) u108 108) u116 116)⟩,⟨Z2924,(R (R Z6640 u99 99) u108 108),Z2924,Z2924⟩⟩,⟨⟨Z334,(R Z4530 u102 102),Z334,Z334⟩,⟨(R u7 Z1145 7),Z5473,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u57 Z2097 57),Z5956,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u126 Z3208 126),(R (R (R Z6879 u52 52) u108 108) u116 116),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z547,Z4786,Z547,Z547⟩,⟨Z1337,(R Z5578 u93 93),Z1337,Z1337⟩,⟨(R Z2346 u110 110),Z6168,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3498,(R Z7244 u108 108),Z3498,Z3498⟩⟩,⟨⟨(R Z779 u14 14),Z4901,(R Z779 u14 14),(R Z779 u14 14)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5674,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R Z2634 u52 52),Z6416,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3778,(R (R (R Z7650 u28 28) u52 52) u116 116),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4344,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R (R u84 Z1021 84) u116 116),(R Z5373 u106 106),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R Z1920 u102 102),(R Z5786 u106 106),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u121 Z2953 121),(R (R (R Z6694 u52 52) u108 108) u116 116),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4562 u106 106),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1191,(R (R Z5502 u63 63) u127 127),Z1191,Z1191⟩,⟨Z2189,(R Z6002 u99 99),Z2189,Z2189⟩,⟨Z3325,Z6968,Z3325,Z3325⟩⟩,⟨⟨Z577,(R (R (R Z4825 u63 63) u93 93) u127 127),Z577,Z577⟩,⟨Z1389,(R Z5604 u102 102),Z1389,Z1389⟩,⟨(R (R Z2450 u79 79) u127 127),Z6224,(R (R Z2450 u79 79) u127 127),(R (R Z2450 u79 79) u127 127)⟩,⟨Z3548,(R Z7336 u99 99),Z3548,Z3548⟩⟩,⟨⟨Z811,(R Z5232 u93 93),Z811,Z811⟩,⟨Z1658,(R (R Z5708 u102 102) u106 106),Z1658,Z1658⟩,⟨Z2746,Z6476,Z2746,Z2746⟩,⟨Z3854,(R Z7729 u108 108),Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4006 u102 102),(R Z7779 u99 99),(R u65 Z23 65)⟩,⟨(R Z887 u20 20),(R Z5269 u106 106),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1732,(R (R (R Z5731 u63 63) u102 102) u127 127),Z1732,Z1732⟩,⟨Z2837,(R (R Z6544 u28 28) u99 99),Z2837,Z2837⟩⟩,⟨⟨Z270,(R Z4432 u106 106),Z270,Z270⟩,⟨Z1082,(R Z5432 u102 102),Z1082,Z1082⟩,⟨(R u71 Z2007 71),Z5829,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z3034 57),Z6761,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z443,(R (R Z4619 u63 63) u127 127),Z443,Z443⟩,⟨Z1223,(R (R Z5537 u93 93) u102 102),Z1223,Z1223⟩,⟨Z2249,Z6058,Z2249,Z2249⟩,⟨Z3384,Z7026,Z3384,Z3384⟩⟩,⟨⟨(R (R Z651 u79 79) u93 93),(R Z4855 u102 102),(R (R Z651 u79 79) u93 93),(R (R Z651 u79 79) u93 93)⟩,⟨(R u84 Z1437 84),(R (R Z5631 u63 63) u127 127),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R u57 Z2512 57),Z6296,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3619,(R Z7479 u108 108),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4197 u93 93),(R (R Z7823 u99 99) u108 108),(R u1 Z39 1)⟩,⟨Z917,Z5299,Z917,Z917⟩,⟨Z1818,(R Z5754 u106 106),Z1818,Z1818⟩,⟨(R Z2877 u127 127),(R (R Z6596 u52 52) u116 116),(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨(R u7 Z316 7),Z4494,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1124,(R Z5460 u102 102),Z1124,Z1124⟩,⟨Z2073,Z5858,Z2073,Z2073⟩,⟨(R (R Z3121 u108 108) u116 116),(R (R Z6854 u52 52) u116 116),(R (R Z3121 u108 108) u116 116),(R (R Z3121 u108 108) u116 116)⟩⟩,⟨⟨Z515,(R (R Z4718 u63 63) u127 127),Z515,Z515⟩,⟨(R u121 Z1276 121),(R Z5559 u93 93),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u46 Z2297 46),Z6116,(R u46 Z2297 46),(R u46 Z2297 46)⟩,⟨Z3437,(R Z7148 u108 108),Z3437,Z3437⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z4875 u63 63) u127 127),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1554,(R Z5658 u102 102),Z1554,Z1554⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6356,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3703,(R (R Z7610 u52 52) u116 116),Z3703,Z3703⟩⟩⟩,⟨⟨⟨Z87,Z4308,Z87,Z87⟩,⟨(R u84 Z999 84),(R Z5341 u102 102),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R (R (R Z1869 u99 99) u108 108) u116 116),(R (R (R Z5773 u63 63) u106 106) u127 127),(R (R (R Z1869 u99 99) u108 108) u116 116),(R (R (R Z1869 u99 99) u108 108) u116 116)⟩,⟨Z2928,(R Z6652 u99 99),Z2928,Z2928⟩⟩,⟨⟨(R u7 Z338 7),(R Z4539 u102 102),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u71 Z1158 71),Z5479,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 Z2123 121),Z5968,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u126 Z3303 126),(R Z6910 u99 99),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z553,Z4804,Z553,Z553⟩,⟨Z1355,(R (R (R Z5585 u63 63) u93 93) u127 127),Z1355,Z1355⟩,⟨(R u62 (R u46 Z2360 46) 62),Z6180,(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,⟨Z3505,(R Z7258 u99 99),Z3505,Z3505⟩⟩,⟨⟨Z783,Z5206,Z783,Z783⟩,⟨Z1637,(R (R Z5679 u63 63) u127 127),Z1637,Z1637⟩,⟨Z2657,(R Z6436 u108 108),Z2657,Z2657⟩,⟨Z3789,(R (R (R Z7671 u52 52) u99 99) u116 116),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),(R (R Z4368 u63 63) u127 127),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1027,(R (R (R Z5381 u63 63) u106 106) u127 127),Z1027,Z1027⟩,⟨Z1925,Z5792,Z1925,Z1925⟩,⟨(R u121 Z2957 121),Z6708,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4567 u106 106),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1202,(R (R Z5508 u63 63) u127 127),Z1202,Z1202⟩,⟨Z2207,Z6012,Z2207,Z2207⟩,⟨Z3333,Z6979,Z3333,Z3333⟩⟩,⟨⟨Z584,Z4829,Z584,Z584⟩,⟨Z1393,(R Z5609 u106 106),Z1393,Z1393⟩,⟨Z2454,Z6236,Z2454,Z2454⟩,⟨Z3566,(R (R Z7358 u28 28) u108 108),Z3566,Z3566⟩⟩,⟨⟨(R u1 Z828 1),(R (R Z5246 u63 63) u127 127),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u1 Z1668 1),(R (R Z5713 u102 102) u106 106),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2766,(R (R Z6488 u52 52) u116 116),Z2766,Z2766⟩,⟨Z3861,(R (R (R Z7739 u28 28) u52 52) u116 116),Z3861,Z3861⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3868,(R Z7754 u28 28),(R u1 Z12 1)⟩,⟨(R u65 Z849 65),Z5255,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1703 65),(R Z5718 u102 102),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u126 Z2800 126),Z6512,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4390 u93 93),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1046,(R (R Z5416 u63 63) u127 127),Z1046,Z1046⟩,⟨Z1977,Z5804,Z1977,Z1977⟩,⟨(R u121 Z2962 121),Z6739,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4582 u106 106),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R Z1207 u20 20),(R Z5513 u93 93),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R (R Z2237 u99 99) u108 108),(R (R Z6024 u52 52) u116 116),(R (R Z2237 u99 99) u108 108),(R (R Z2237 u99 99) u108 108)⟩,⟨Z3351,(R (R Z6997 u28 28) u108 108),Z3351,Z3351⟩⟩,⟨⟨(R Z595 u108 108),Z4835,(R Z595 u108 108),(R Z595 u108 108)⟩,⟨(R u84 Z1425 84),(R Z5614 u106 106),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2472,(R Z6256 u28 28),Z2472,Z2472⟩,⟨Z3575,(R (R Z7421 u52 52) u116 116),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4014,(R Z7793 u108 108),(R u65 Z28 65)⟩,⟨Z897,(R (R (R Z5276 u63 63) u106 106) u127 127),Z897,Z897⟩,⟨(R (R Z1760 u102 102) u106 106),(R Z5738 u102 102),(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨Z2854,(R Z6560 u28 28),Z2854,Z2854⟩⟩,⟨⟨(R u7 Z302 7),(R (R Z4465 u63 63) u127 127),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R (R Z1102 u30 30) u54 54),Z5440,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u71 Z2023 71),(R (R Z5837 u63 63) u127 127),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z3059 121),(R Z6789 u108 108),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u78 Z467 78),(R (R Z4648 u63 63) u127 127),(R u78 Z467 78),(R u78 Z467 78)⟩,⟨Z1228,(R (R Z5543 u93 93) u106 106),Z1228,Z1228⟩,⟨Z2254,Z6080,Z2254,Z2254⟩,⟨Z3412,Z7044,Z3412,Z3412⟩⟩,⟨⟨(R u78 Z684 78),(R Z4862 u106 106),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1461,Z5640,Z1461,Z1461⟩,⟨(R u121 Z2538 121),Z6316,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3644,(R Z7502 u28 28),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4224,(R (R Z7835 u52 52) u116 116),(R u1 Z45 1)⟩,⟨(R Z942 u20 20),(R (R Z5309 u63 63) u127 127),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1825,(R Z5759 u106 106),Z1825,Z1825⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),(R Z6614 u108 108),(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4515 u102 102) u106 106),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1129,(R Z5466 u106 106),Z1129,Z1129⟩,⟨(R Z2078 u102 102),Z5864,(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨(R u126 Z3197 126),(R Z6864 u99 99),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z535,Z4771,Z535,Z535⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5569 u93 93),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2310,Z6136,Z2310,Z2310⟩,⟨Z3470,(R (R Z7172 u52 52) u116 116),Z3470,Z3470⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4888 u63 63) u127 127),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R Z1600 u79 79) u93 93),(R Z5665 u106 106),(R (R Z1600 u79 79) u93 93),(R (R Z1600 u79 79) u93 93)⟩,⟨(R Z2608 u116 116),Z6380,(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3718,(R (R (R Z7628 u52 52) u108 108) u116 116),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4327 u102 102),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z1008 84),(R Z5353 u106 106),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1888,(R (R (R Z5778 u63 63) u106 106) u127 127),Z1888,Z1888⟩,⟨(R u57 Z2946 57),(R (R Z6668 u52 52) u116 116),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4548 u102 102),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u71 Z1169 71),Z5491,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u46 Z2141 46),Z5984,(R u46 Z2141 46),(R u46 Z2141 46)⟩,⟨Z3317,(R Z6925 u99 99),Z3317,Z3317⟩⟩,⟨⟨Z564,(R (R Z4816 u93 93) u106 106),Z564,Z564⟩,⟨(R Z1365 u28 28),Z5596,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2423,Z6200,Z2423,Z2423⟩,⟨Z3524,(R (R (R Z7276 u52 52) u99 99) u116 116),Z3524,Z3524⟩⟩,⟨⟨(R u78 Z798 78),(R (R Z5221 u63 63) u127 127),(R u78 Z798 78),(R u78 Z798 78)⟩,⟨Z1649,Z5696,Z1649,Z1649⟩,⟨(R (R Z2664 u99 99) u116 116),Z6450,(R (R Z2664 u99 99) u116 116),(R (R Z2664 u99 99) u116 116)⟩,⟨Z3821,(R (R Z7693 u28 28) u108 108),Z3821,Z3821⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3982,(R (R (R Z7761 u28 28) u52 52) u116 116),(R u1 Z16 1)⟩,⟨Z864,(R Z5261 u102 102),Z864,Z864⟩,⟨Z1715,(R Z5722 u102 102),Z1715,Z1715⟩,⟨(R u126 Z2813 126),(R (R Z6526 u52 52) u116 116),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R (R Z4418 u63 63) u93 93) u127 127),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1070 u93 93),(R (R Z5421 u93 93) u106 106),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u7 Z1987 7),Z5811,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R (R Z6746 u52 52) u116 116),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u65 Z418 65),Z4590,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u84 Z1213 84),(R (R Z5522 u93 93) u106 106),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R Z2241 u99 99),Z6040,(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z3357,(R Z7016 u99 99),Z3357,Z3357⟩⟩,⟨⟨Z599,Z4840,Z599,Z599⟩,⟨(R u84 Z1429 84),Z5619,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2500,Z6272,Z2500,Z2500⟩,⟨Z3593,(R (R Z7449 u28 28) u108 108),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4032,(R (R (R Z7801 u52 52) u99 99) u116 116),(R u65 Z32 65)⟩,⟨(R u84 Z904 84),(R (R Z5284 u63 63) u127 127),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R (R Z1764 u102 102) u106 106),(R Z5744 u102 102),(R (R Z1764 u102 102) u106 106),(R (R Z1764 u102 102) u106 106)⟩,⟨Z2863,Z6572,Z2863,Z2863⟩⟩,⟨⟨(R u7 Z306 7),(R Z4472 u102 102),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1108,Z5451,Z1108,Z1108⟩,⟨Z2044,Z5847,Z2044,Z2044⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),(R Z6835 u108 108),(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u78 Z483 78),Z4688,(R u78 Z483 78),(R u78 Z483 78)⟩,⟨(R u57 Z1242 57),(R (R Z5548 u93 93) u106 106),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2258,(R (R Z6094 u52 52) u116 116),Z2258,Z2258⟩,⟨Z3422,(R (R Z7093 u52 52) u116 116),Z3422,Z3422⟩⟩,⟨⟨(R (R u78 Z700 78) u110 110),(R Z4866 u106 106),(R (R u78 Z700 78) u110 110),(R (R u78 Z700 78) u110 110)⟩,⟨(R u126 Z1539 126),Z5647,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R u121 Z2547 121),(R Z6334 u108 108),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3651,(R (R Z7527 u28 28) u108 108),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4248,(R (R (R Z7849 u52 52) u108 108) u116 116),(R u65 Z65 65)⟩,⟨(R u84 Z948 84),(R Z5317 u106 106),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1833,(R Z5766 u106 106),Z1833,Z1833⟩,⟨Z2913,(R Z6632 u99 99),Z2913,Z2913⟩⟩,⟨⟨(R u71 Z329 71),(R Z4524 u102 102),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1139 7),(R Z5470 u106 106),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2082 u102 102),(R (R Z5870 u63 63) u127 127),(R Z2082 u102 102),(R Z2082 u102 102)⟩,⟨(R u126 Z3203 126),(R Z6874 u108 108),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R Z544 u79 79),Z4777,(R Z544 u79 79),(R Z544 u79 79)⟩,⟨Z1322,(R Z5575 u93 93),Z1322,Z1322⟩,⟨(R Z2342 u110 110),Z6160,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3491,(R Z7223 u108 108),Z3491,Z3491⟩⟩,⟨⟨Z764,Z4896,Z764,Z764⟩,⟨(R (R (R Z1605 u79 79) u93 93) u127 127),(R Z5670 u106 106),(R (R (R Z1605 u79 79) u93 93) u127 127),(R (R (R Z1605 u79 79) u93 93) u127 127)⟩,⟨Z2613,Z6404,Z2613,Z2613⟩,⟨Z3757,(R (R Z7641 u52 52) u116 116),Z3757,Z3757⟩⟩⟩,⟨⟨⟨Z141,(R Z4331 u106 106),Z141,Z141⟩,⟨(R (R u84 Z1018 84) u116 116),(R Z5369 u102 102),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1911,(R Z5783 u106 106),Z1911,Z1911⟩,⟨(R u121 Z2950 121),(R (R Z6682 u52 52) u116 116),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4556 u106 106),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1175 71),Z5497,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2151,Z5996,Z2151,Z2151⟩,⟨Z3321,Z6940,Z3321,Z3321⟩⟩,⟨⟨Z573,(R Z4821 u93 93),Z573,Z573⟩,⟨Z1378,(R Z5600 u102 102),Z1378,Z1378⟩,⟨Z2429,Z6216,Z2429,Z2429⟩,⟨Z3545,(R Z7289 u108 108),Z3545,Z3545⟩⟩,⟨⟨Z803,(R Z5227 u93 93),Z803,Z803⟩,⟨Z1655,Z5705,Z1655,Z1655⟩,⟨(R (R Z2740 u54 54) u61 61),Z6464,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3830,(R (R (R Z7716 u52 52) u99 99) u116 116),Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3999,(R (R (R Z7768 u28 28) u52 52) u116 116),(R u65 Z20 65)⟩,⟨Z883,(R Z5266 u102 102),Z883,Z883⟩,⟨Z1724,(R Z5727 u102 102),Z1724,Z1724⟩,⟨Z2826,(R Z6534 u28 28),Z2826,Z2826⟩⟩,⟨⟨Z247,(R Z4428 u102 102),Z247,Z247⟩,⟨Z1076,(R Z5427 u93 93),Z1076,Z1076⟩,⟨(R u7 Z1995 7),Z5819,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z3021 57),Z6756,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u65 Z427 65),Z4603,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u84 Z1220 84),(R (R Z5533 u93 93) u102 102),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2246,Z6052,Z2246,Z2246⟩,⟨Z3375,Z7022,Z3375,Z3375⟩⟩,⟨⟨(R Z623 u14 14),(R (R Z4849 u102 102) u106 106),(R Z623 u14 14),(R Z623 u14 14)⟩,⟨Z1433,(R (R Z5624 u63 63) u127 127),Z1433,Z1433⟩,⟨(R Z2504 u110 110),(R (R Z6286 u52 52) u116 116),(R Z2504 u110 110),(R Z2504 u110 110)⟩,⟨Z3614,(R (R Z7470 u99 99) u108 108),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4046 u63 63) u127 127),(R (R (R Z7813 u52 52) u108 108) u116 116),(R u1 Z36 1)⟩,⟨Z909,Z5295,Z909,Z909⟩,⟨Z1788,(R (R (R Z5749 u63 63) u102 102) u127 127),Z1788,Z1788⟩,⟨Z2874,(R Z6588 u108 108),Z2874,Z2874⟩⟩,⟨⟨(R u7 Z311 7),Z4478,(R u7 Z311 7),(R u7 Z311 7)⟩,⟨Z1119,(R Z5457 u102 102),Z1119,Z1119⟩,⟨Z2061,Z5854,Z2061,Z2061⟩,⟨(R (R Z3118 u108 108) u116 116),(R (R Z6844 u28 28) u108 108),(R (R Z3118 u108 108) u116 116),(R (R Z3118 u108 108) u116 116)⟩⟩,⟨⟨Z500,(R (R Z4706 u63 63) u127 127),Z500,Z500⟩,⟨(R u121 Z1265 121),(R Z5552 u93 93),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2262,Z6104,Z2262,Z2262⟩,⟨Z3428,(R (R Z7133 u28 28) u108 108),Z3428,Z3428⟩⟩,⟨⟨(R (R u78 Z704 78) u110 110),Z4872,(R (R u78 Z704 78) u110 110),(R (R u78 Z704 78) u110 110)⟩,⟨(R u126 (R u78 Z1545 78) 126),(R (R Z5653 u102 102) u106 106),(R u126 (R u78 Z1545 78) 126),(R u126 (R u78 Z1545 78) 126)⟩,⟨Z2556,Z6348,Z2556,Z2556⟩,⟨Z3690,(R (R (R Z7595 u28 28) u52 52) u116 116),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4274 u106 106),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z969,(R Z5327 u93 93),Z969,Z969⟩,⟨(R (R Z1866 u99 99) u108 108),(R Z5770 u106 106),(R (R Z1866 u99 99) u108 108),(R (R Z1866 u99 99) u108 108)⟩,⟨(R Z2925 u116 116),(R Z6644 u99 99),(R Z2925 u116 116),(R Z2925 u116 116)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4531 u102 102),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1146 7),Z5475,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u57 Z2099 57),Z5960,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u126 (R Z3210 u110 110) 126),(R Z6880 u108 108),(R u126 (R Z3210 u110 110) 126),(R u126 (R Z3210 u110 110) 126)⟩⟩,⟨⟨Z548,(R (R Z4798 u63 63) u127 127),Z548,Z548⟩,⟨Z1339,(R (R (R Z5580 u63 63) u93 93) u127 127),Z1339,Z1339⟩,⟨(R u62 (R u46 Z2351 46) 62),Z6172,(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3500,(R Z7248 u28 28),Z3500,Z3500⟩⟩,⟨⟨(R Z780 u14 14),(R (R Z4902 u63 63) u127 127),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5676,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R Z2635 u52 52),(R Z6424 u99 99),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3780,(R (R Z7658 u52 52) u116 116),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4364,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R (R u84 Z1022 84) u116 116),(R Z5375 u106 106),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R Z1921 u102 102),(R (R (R Z5787 u63 63) u106 106) u127 127),(R Z1921 u102 102),(R Z1921 u102 102)⟩,⟨(R u121 Z2954 121),(R Z6700 u108 108),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4563 u106 106),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1196,Z5503,Z1196,Z1196⟩,⟨Z2194,(R Z6004 u99 99),Z2194,Z2194⟩,⟨Z3326,(R Z6972 u28 28),Z3326,Z3326⟩⟩,⟨⟨Z578,Z4826,Z578,Z578⟩,⟨Z1390,(R Z5605 u102 102),Z1390,Z1390⟩,⟨(R (R Z2451 u79 79) u127 127),(R (R Z6226 u52 52) u116 116),(R (R Z2451 u79 79) u127 127),(R (R Z2451 u79 79) u127 127)⟩,⟨Z3550,Z7337,Z3550,Z3550⟩⟩,⟨⟨(R u1 Z814 1),(R (R (R Z5234 u63 63) u93 93) u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1659,(R (R Z5710 u102 102) u106 106),Z1659,Z1659⟩,⟨Z2757,(R Z6480 u108 108),Z2757,Z2757⟩,⟨Z3858,(R (R Z7732 u52 52) u116 116),Z3858,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4008 u102 102),(R (R (R Z7780 u52 52) u99 99) u116 116),(R u65 Z24 65)⟩,⟨Z889,(R Z5270 u106 106),Z889,Z889⟩,⟨Z1734,(R Z5734 u102 102),Z1734,Z1734⟩,⟨Z2838,(R Z6546 u28 28),Z2838,Z2838⟩⟩,⟨⟨(R Z272 u14 14),Z4436,(R Z272 u14 14),(R Z272 u14 14)⟩,⟨Z1088,(R Z5433 u106 106),Z1088,Z1088⟩,⟨(R u71 Z2012 71),(R (R Z5831 u63 63) u127 127),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z3046 121),(R (R Z6762 u52 52) u116 116),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z454,Z4624,Z454,Z454⟩,⟨Z1224,(R (R Z5538 u93 93) u102 102),Z1224,Z1224⟩,⟨Z2250,Z6060,Z2250,Z2250⟩,⟨Z3385,(R (R (R Z7032 u52 52) u108 108) u116 116),Z3385,Z3385⟩⟩,⟨⟨(R u78 Z679 78),(R Z4857 u102 102),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R u84 Z1438 84),Z5632,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u57 Z2515 57),Z6300,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3620,(R Z7483 u108 108),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4200 u93 93),(R (R (R Z7825 u52 52) u99 99) u116 116),(R u1 Z40 1)⟩,⟨Z932,Z5300,Z932,Z932⟩,⟨Z1819,(R Z5755 u106 106),Z1819,Z1819⟩,⟨Z2878,Z6598,Z2878,Z2878⟩⟩,⟨⟨(R u7 Z317 7),Z4498,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1125,(R Z5461 u102 102),Z1125,Z1125⟩,⟨Z2074,(R (R Z5859 u63 63) u127 127),Z2074,Z2074⟩,⟨(R (R Z3123 u108 108) u116 116),(R Z6856 u99 99),(R (R Z3123 u108 108) u116 116),(R (R Z3123 u108 108) u116 116)⟩⟩,⟨⟨Z517,(R (R Z4720 u63 63) u127 127),Z517,Z517⟩,⟨(R u121 Z1277 121),(R Z5560 u93 93),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u46 Z2299 46),Z6120,(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨Z3443,(R (R Z7150 u52 52) u116 116),Z3443,Z3443⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4882 u63 63) u127 127),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1559,(R Z5660 u102 102),Z1559,Z1559⟩,⟨(R (R Z2585 u54 54) u58 58),Z6358,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3706,(R Z7615 u99 99),Z3706,Z3706⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4310 u63 63) u127 127),Z88,Z88⟩,⟨(R u84 Z1001 84),(R Z5342 u106 106),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1871,(R Z5774 u106 106),Z1871,Z1871⟩,⟨(R Z2929 u116 116),Z6656,(R Z2929 u116 116),(R Z2929 u116 116)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4540 u102 102),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1161 71),(R (R Z5480 u63 63) u127 127),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 Z2125 121),Z5970,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u126 Z3304 126),Z6916,(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨Z555,Z4809,Z555,Z555⟩,⟨Z1358,(R (R (R Z5586 u63 63) u93 93) u127 127),Z1358,Z1358⟩,⟨(R u62 (R u46 Z2362 46) 62),Z6184,(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,⟨Z3517,(R Z7261 u108 108),Z3517,Z3517⟩⟩,⟨⟨(R Z784 u14 14),(R Z5211 u102 102),(R Z784 u14 14),(R Z784 u14 14)⟩,⟨Z1638,(R (R Z5686 u63 63) u127 127),Z1638,Z1638⟩,⟨(R (R Z2660 u99 99) u116 116),Z6440,(R (R Z2660 u99 99) u116 116),(R (R Z2660 u99 99) u116 116)⟩,⟨Z3801,(R Z7674 u108 108),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u84 Z186 84),(R Z4374 u93 93),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1032,(R (R Z5389 u63 63) u127 127),Z1032,Z1032⟩,⟨(R u46 Z1926 46),(R (R Z5795 u63 63) u127 127),(R u46 Z1926 46),(R u46 Z1926 46)⟩,⟨(R u121 Z2958 121),(R (R Z6710 u52 52) u116 116),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z386,(R Z4570 u106 106),Z386,Z386⟩,⟨(R Z1203 u20 20),(R Z5509 u93 93),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2212,(R Z6014 u108 108),Z2212,Z2212⟩,⟨Z3335,(R (R Z6980 u52 52) u116 116),Z3335,Z3335⟩⟩,⟨⟨Z586,Z4830,Z586,Z586⟩,⟨Z1421,(R Z5610 u106 106),Z1421,Z1421⟩,⟨(R u46 Z2456 46),Z6240,(R u46 Z2456 46),(R u46 Z2456 46)⟩,⟨Z3568,(R Z7359 u28 28),Z3568,Z3568⟩⟩,⟨⟨(R u65 Z840 65),(R Z5248 u106 106),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u1 Z1672 1),(R (R Z5714 u102 102) u106 106),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2767,Z6492,Z2767,Z2767⟩,⟨Z3862,(R Z7740 u28 28),Z3862,Z3862⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31467 ok31467)
