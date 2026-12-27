import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1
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
private def s27400 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 918820090991050763) (lf 90117) (lf 90117)) (node (lf 29140078338083) (lf 8855301941074556616748) (lf 29140078338083) (lf 29140078338083)) (node (lf 42336231399437) (lf 6124985639985762959368) (lf 42336231399437) (lf 42336231399437)) (lf 7584194605)) (node (node (lf 1663115) (lf 1008911878707740736) (lf 1663115) (lf 1663115)) (node (lf 3288719403) (lf 8265123228703135580212) (lf 3288719403) (lf 3288719403)) (node (lf 121510599237781) (lf 675616912067182604) (lf 121510599237781) (lf 121510599237781)) (lf 7986798647)) (node (node (lf 29139004497941) (lf 9150359763266782461976) (lf 29139004497941) (lf 29139004497941)) (node (lf 4228309015) (lf 8265096213702441074752) (lf 4228309015) (lf 4228309015)) (node (lf 136904298930329) (lf 882786895388737556) (lf 136904298930329) (lf 136904298930329)) (lf 3244321)) (node (node (lf 972861642219094152) (lf 6715425576528734748700) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 14161584323) (lf 1117009263874359380) (lf 14161584323) (lf 14161584323)) (node (lf 15504007331) (lf 936857579513495584) (lf 15504007331) (lf 15504007331)) (lf 3359079))) (node (node (node (lf 1138823) (lf 963864884028997643) (lf 1138823) (lf 1138823)) (node (lf 12282290339) (lf 8855446056262632734764) (lf 12282290339) (lf 12282290339)) (node (lf 8707854107422429315212) (lf 7305586267904576503816) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 16108085478)) (node (node (lf 7527046286980976582794) (lf 13691347020) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 16040452267) (lf 9150666023434607001652) (lf 16040452267) (lf 16040452267)) (node (lf 122610110881991) (lf 855760899175350284) (lf 122610110881991) (lf 122610110881991)) (lf 136905708339416)) (node (node (lf 117110136283269) (lf 8855256894083166552088) (lf 117110136283269) (lf 117110136283269)) (node (lf 4362526773) (lf 119859653066816) (lf 4362526773) (lf 4362526773)) (node (lf 999920078253867162) (lf 7969885233938512265236) (lf 999920078253867162) (lf 999920078253867162)) (lf 3309873)) (node (node (lf 15944730714125) (lf 100066027552796) (lf 15944730714125) (lf 15944730714125)) (node (lf 14295801989) (lf 1008926170412744794) (lf 14295801989) (lf 14295801989)) (node (lf 61029808136231) (lf 8560145025396877279270) (lf 61029808136231) (lf 61029808136231)) (lf 3506545))) (node (node (node (lf 1409392645) (lf 981883684142137396) (lf 1409392645) (lf 1409392645)) (node (lf 15637717129) (lf 9150404814656219037748) (lf 15637717129) (lf 15637717129)) (node (lf 62128917192781) (lf 7453367386077380771848) (lf 62128917192781) (lf 62128917192781)) (lf 132507057856721)) (node (node (lf 1187857) (lf 14630871130) (lf 1187857) (lf 1187857)) (node (lf 11879686289) (lf 112162400469046) (lf 11879686289) (lf 11879686289)) (node (lf 9076798002144061472918) (lf 7674737324360576057356) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3178761)) (node (node (lf 118209782161559) (lf 112160387203096) (lf 118209782161559) (lf 118209782161559)) (node (lf 12752076954) (lf 8855401037858544992332) (lf 12752076954) (lf 12752076954)) (node (lf 53332690034775) (lf 936831191234117654) (lf 53332690034775) (lf 53332690034775)) (lf 3457353)) (node (node (lf 2080595991) (lf 126454307012636) (lf 2080595991) (lf 2080595991)) (node (lf 5973352519) (lf 1080990361923174502) (lf 5973352519) (lf 5973352519)) (node (lf 135805189808295) (lf 7674737355146901635140) (lf 135805189808295) (lf 135805189808295)) (lf 3506557))) (node (node (node (lf 1122439) (lf 954863185621057590) (lf 1122439) (lf 1122439)) (node (lf 26941055131685) (lf 918833287144243252) (lf 26941055131685) (lf 26941055131685)) (node (lf 14698586323) (lf 5534689831825006821388) (lf 14698586323) (lf 14698586323)) (lf 111830139851395718072385586)) (node (node (lf 936845489248239752) (lf 16643981319) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 12282388627) (lf 123157516910646) (lf 12282388627) (lf 12282388627)) (node (lf 8120901717) (lf 8559964871516177481748) (lf 8120901717) (lf 8120901717)) (lf 3211543)) (node (node (lf 18143619751945) (lf 126454038577176) (lf 18143619751945) (lf 18143619751945)) (node (lf 105565935550638) (lf 13691076684) (lf 105565935550638) (lf 105565935550638)) (node (lf 1585320401457315872) (lf 8560226081394077073430) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3424599)) (node (node (lf 87046201075363972785569808) (lf 9150395803058917769260) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 12101532535098593296452) (lf 1044949470611832912) (lf 12101532535098593296452) (lf 12101532535098593296452)) (node (lf 16712016103) (lf 8560289158177139441734) (lf 16712016103) (lf 16712016103)) (lf 963853888912556043)))) (node (node (node (node (lf 155659) (lf 1008892084880637963) (lf 155659) (lf 155659)) (node (lf 12148056227) (lf 8265060173910305767468) (lf 12148056227) (lf 12148056227)) (node (lf 12249124496039062568972) (lf 7231790284410349322248) (lf 12249124496039062568972) (lf 12249124496039062568972)) (lf 16175177901)) (node (node (lf 42334217805837) (lf 1080969473014235200) (lf 42334217805837) (lf 42334217805837)) (node (lf 3154468903) (lf 9150566944242804670516) (lf 3154468903) (lf 3154468903)) (node (lf 990910679573217428) (lf 7969669056758351577100) (lf 990910679573217428) (lf 990910679573217428)) (lf 16712130743)) (node (node (lf 83418980732527781374738436) (lf 7527082313574408159256) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 105015642841239) (lf 9150539929242110165056) (lf 105015642841239) (lf 105015642841239)) (node (lf 1117012018962530456) (lf 972858889278324756) (lf 1117012018962530456) (lf 1117012018962530456)) (lf 3211559)) (node (node (lf 10404098780955983101962) (lf 8264952078723155656732) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 15235342531) (lf 136353669906516) (lf 15235342531) (lf 15235342531)) (node (lf 15906709669) (lf 999913472794427424) (lf 15906709669) (lf 15906709669)) (lf 3441003))) (node (node (node (lf 1204363) (lf 11543830572) (lf 1204363) (lf 1204363)) (node (lf 15503646887) (lf 1080958476085968940) (lf 15503646887) (lf 15503646887)) (node (lf 6376005711) (lf 8559964864919107715080) (lf 6376005711) (lf 6376005711)) (lf 16040902830)) (node (node (lf 647185) (lf 1080980468130512980) (lf 647185) (lf 647185)) (node (lf 1450033) (lf 7822284278442500816950) (lf 1450033) (lf 1450033)) (node (lf 119311441649815) (lf 936825693675978764) (lf 119311441649815) (lf 119311441649815)) (lf 1007677)) (node (node (lf 7822230218758660702340) (lf 7822284261949826400280) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 8120705079) (lf 123158187999296) (lf 8120705079) (lf 8120705079)) (node (lf 15101305051) (lf 8560199058696801173524) (lf 15101305051) (lf 15101305051)) (lf 3162431)) (node (node (lf 86322065875085) (lf 105563585773596) (lf 86322065875085) (lf 86322065875085)) (node (lf 6912860231) (lf 1117012562409242714) (lf 6912860231) (lf 6912860231)) (node (lf 128108608643239) (lf 8191246172719034187814) (lf 128108608643239) (lf 128108608643239)) (lf 3408249))) (node (node (node (lf 13221568645) (lf 1035926879670681652) (lf 13221568645) (lf 13221568645)) (node (lf 1044931881714614408) (lf 7896071253637961613364) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 132505178579089) (lf 7674737322161552801800) (lf 132505178579089) (lf 132505178579089)) (lf 1085498367919587504)) (node (node (lf 5435957261) (lf 126453166194790) (lf 5435957261) (lf 5435957261)) (node (lf 12953460881) (lf 116560447045686) (lf 12953460881) (lf 12953460881)) (node (lf 5973401685) (lf 7969930265536739541004) (lf 5973401685) (lf 5973401685)) (lf 3178765)) (node (node (lf 7896026202252887867526) (lf 116558433779736) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 4362575917) (lf 9150566957436944203852) (lf 4362575917) (lf 4362575917)) (node (lf 123710025195735) (lf 8560036930209727168534) (lf 123710025195735) (lf 123710025195735)) (lf 3391821)) (node (node (lf 6375596055) (lf 131951865233436) (lf 6375596055) (lf 6375596055)) (node (lf 5973270537) (lf 136354877866086) (lf 5973270537) (lf 5973270537)) (node (lf 9076843046387410583718) (lf 7969930296323065118788) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 702645106632753163))) (node (node (node (lf 1122313) (lf 1008906381149601846) (lf 1122313) (lf 1122313)) (node (lf 26941055082509) (lf 7896161325630509187124) (lf 26941055082509) (lf 26941055082509)) (node (lf 14430134467) (lf 6124985642184786214924) (lf 14430134467) (lf 14430134467)) (lf 1859795)) (node (node (lf 1812127763) (lf 6346382606463792283672) (lf 1812127763) (lf 1812127763)) (node (lf 3557187605) (lf 12214681654) (lf 3557187605) (lf 3557187605)) (node (lf 6510288921) (lf 7231817312605183361044) (lf 6510288921) (lf 6510288921)) (lf 3326231)) (node (node (lf 2214797321) (lf 131951596797976) (lf 2214797321) (lf 2214797321)) (node (lf 35738356162593) (lf 8265105231896812109908) (lf 35738356162593) (lf 35738356162593)) (node (lf 123710025179345) (lf 855768595756744730) (lf 123710025179345) (lf 123710025179345)) (lf 3473755)) (node (node (lf 2886000675) (lf 8043600165833586163756) (lf 2886000675) (lf 2886000675)) (node (lf 58829979623499) (lf 5460866824533992112136) (lf 58829979623499) (lf 58829979623499)) (node (lf 16712081641) (lf 8560226109981379395658) (lf 16712081641) (lf 16712081641)) (lf 1035911486239457304)))) (node (node (node (node (lf 548883) (lf 10469212171) (lf 548883) (lf 548883)) (node (lf 1351813) (lf 112161729380396) (lf 1351813) (lf 1351813)) (node (lf 121510062301381) (lf 7969660047360073564168) (lf 121510062301381) (lf 121510062301381)) (lf 1957999)) (node (node (lf 112711552868493) (lf 963882476215304203) (lf 112711552868493) (lf 112711552868493)) (node (lf 7449468967) (lf 8855446060660679245876) (lf 7449468967) (lf 7449468967)) (node (lf 1761367) (lf 7231817308207136849932) (lf 1761367) (lf 1761367)) (lf 1117028512710705334)) (node (node (lf 117110136283283) (lf 8486313005409049673752) (lf 117110136283283) (lf 117110136283283)) (node (lf 135802505322647) (lf 963875880487796800) (lf 135802505322647) (lf 135802505322647)) (node (lf 52232909840411) (lf 7674593213570546450452) (lf 52232909840411) (lf 52232909840411)) (lf 3326247)) (node (node (lf 10537361555) (lf 98966515908636) (lf 10537361555) (lf 10537361555)) (node (lf 5704818755) (lf 8855446079352376918102) (lf 5704818755) (lf 5704818755)) (node (lf 129757943185572) (lf 7969759141945038684196) (lf 129757943185572) (lf 129757943185572)) (lf 3285391))) (node (node (node (lf 1597587) (lf 819754097556504628) (lf 1597587) (lf 1597587)) (node (lf 11879637157) (lf 131952938975276) (lf 11879637157) (lf 11879637157)) (node (lf 7449731147) (lf 891787497707929608) (lf 7449731147) (lf 7449731147)) (lf 62129454063665)) (node (node (lf 647215) (lf 1008923970718318603) (lf 647215) (lf 647215)) (node (lf 11216124826914795126800) (lf 9150449851752004452406) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 135804653068487) (lf 7969732107153134878732) (lf 135804653068487) (lf 135804653068487)) (lf 1941725)) (node (node (lf 47832447000599) (lf 864774698452910104) (lf 47832447000599) (lf 47832447000599)) (node (lf 8120606745) (lf 1116998268758081600) (lf 8120606745) (lf 8120606745)) (node (lf 15101305045) (lf 8781587009179482718228) (lf 15101305045) (lf 15101305045)) (lf 3350935)) (node (node (lf 120956816408724) (lf 9150539909450900865052) (lf 120956816408724) (lf 120956816408724)) (node (lf 117661100425350) (lf 8855473106447699329120) (lf 117661100425350) (lf 117661100425350)) (node (lf 135805324288199) (lf 8781587019075087368230) (lf 135805324288199) (lf 135805324288199)) (lf 3506553))) (node (node (node (lf 11074183301) (lf 1116991672963498036) (lf 11074183301) (lf 11074183301)) (node (lf 1400875) (lf 864790091615698996) (lf 1400875) (lf 1400875)) (node (lf 131955422757008) (lf 8781541966586139164680) (lf 131955422757008) (lf 131955422757008)) (lf 958563)) (node (node (lf 5436088337) (lf 131950724382826) (lf 5436088337) (lf 5436088337)) (node (lf 8855301943827497320592) (lf 117659958689846) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 66526963769431) (lf 5682272796012252938260) (lf 66526963769431) (lf 66526963769431)) (lf 3211535)) (node (node (lf 18143619768341) (lf 117657945423896) (lf 18143619768341) (lf 18143619768341)) (node (lf 4094009373) (lf 8855446073854818779212) (lf 4094009373) (lf 4094009373)) (node (lf 15034212566) (lf 7453367393773962166294) (lf 15034212566) (lf 15034212566)) (lf 3375445)) (node (node (lf 53328528777241) (lf 7527082324569524437036) (lf 53328528777241) (lf 53328528777241)) (node (lf 5436383241) (lf 136355548954736) (lf 5436383241) (lf 5436383241)) (node (lf 7584161895) (lf 8560262135479863541828) (lf 7584161895) (lf 7584161895)) (lf 810731505138958360))) (node (node (node (lf 684626317392527492) (lf 1116992772206690358) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 90673421238059478307602444) (lf 9150539922645040398388) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1744981) (lf 7231790286609372577804) (lf 1744981) (lf 1744981)) (lf 991349)) (node (node (lf 14161191059) (lf 7895909108658213191704) (lf 14161191059) (lf 14161191059)) (node (lf 93091568025196665124454420) (lf 7822338327135587500096) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 136903762043093) (lf 7969687075554907602964) (lf 136903762043093) (lf 136903762043093)) (lf 3277083)) (node (node (lf 84628054144109948558278664) (lf 7822194192156302082076) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 12953567408) (lf 9150566961834990714964) (lf 12953567408) (lf 12953567408)) (node (lf 123709958062288) (lf 936833390257373210) (lf 123709958062288) (lf 123709958062288)) (lf 3244383)) (node (node (lf 15235063971) (lf 9150404810258172526636) (lf 15235063971) (lf 15235063971)) (node (lf 120410282221763) (lf 7231754255613330292744) (lf 120410282221763) (lf 120410282221763)) (node (lf 109412288176133265261609002) (lf 8781650092559614853200) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (lf 1116976279800709144)))) (node (node (node (node (lf 1138821) (lf 864785690750451719) (lf 1138821) (lf 1138821)) (node (lf 10846928735012479320070) (lf 8855401020266358947884) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 130306155323533) (lf 675614713043927048) (lf 130306155323533) (lf 130306155323533)) (lf 61030076833871)) (node (node (lf 112711552966797) (lf 1080976069815566412) (lf 112711552966797) (lf 112711552966797)) (node (lf 12819243183) (lf 9150620987438333214772) (lf 12819243183) (lf 12819243183)) (node (lf 103367511432038939215151174) (lf 7969687071156861091852) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 136905775456473)) (node (node (lf 117108257235077) (lf 7084369463003828371480) (lf 117108257235077) (lf 117108257235077)) (node (lf 1107989974220161174) (lf 8486484164185122619456) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 122610379350219) (lf 7674728321559367811092) (lf 122610379350219) (lf 122610379350219)) (lf 3178801)) (node (node (lf 981870491076804746) (lf 8486322014807327686684) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 14295802051) (lf 14362165334) (lf 14295802051) (lf 14295802051)) (node (lf 1892455) (lf 7969930278730879074340) (lf 1892455) (lf 1892455)) (lf 3408241))) (node (node (node (lf 872488965) (lf 954862082686615563) (lf 872488965) (lf 872488965)) (node (lf 15637815463) (lf 7822239241346715402292) (lf 15637815463) (lf 15637815463)) (node (lf 1712209) (lf 7010510420318724866056) (lf 1712209) (lf 1712209)) (lf 13577312604388730732592)) (node (node (lf 1433745) (lf 14362001419) (lf 1433745) (lf 1433745)) (node (lf 12953460911) (lf 8486421108292781178934) (lf 12953460911) (lf 12953460911)) (node (lf 9076798002144061571270) (lf 7969786150348663422988) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3252619)) (node (node (lf 84023517546408279848181766) (lf 7896125281440327368728) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 12819259547) (lf 136352327729216) (lf 12819259547) (lf 12819259547)) (node (lf 14832803997) (lf 8560289130689348747284) (lf 14832803997) (lf 14832803997)) (lf 3227975)) (node (node (lf 2214846491) (lf 117658213859356) (lf 2214846491) (lf 2214846491)) (node (lf 5436399685) (lf 15033253984) (lf 5436399685) (lf 5436399685)) (node (lf 127008828350631) (lf 8191291214212866113584) (lf 127008828350631) (lf 127008828350631)) (lf 3391869))) (node (node (node (lf 73735) (lf 864791193073483830) (lf 73735) (lf 73735)) (node (lf 11611234467) (lf 7896125296833490157620) (lf 11611234467) (lf 11611234467)) (node (lf 6107603027) (lf 8191291192222633558024) (lf 6107603027) (lf 6107603027)) (lf 1007699)) (node (node (lf 14026940557) (lf 1138794) (lf 14026940557) (lf 14026940557)) (node (lf 12148170915) (lf 8486511180285328752694) (lf 12148170915) (lf 12148170915)) (node (lf 66526426882073) (lf 7453160227091591118868) (lf 66526426882073) (lf 66526426882073)) (lf 3326223)) (node (node (lf 48930482233367) (lf 8855446045267516456984) (lf 48930482233367) (lf 48930482233367)) (node (lf 12953575607) (lf 8855473095452583051340) (lf 12953575607) (lf 12953575607)) (node (lf 53332690018337) (lf 8191246163922941165590) (lf 53332690018337) (lf 53332690018337)) (lf 3490133)) (node (node (lf 87045020344130017658339344) (lf 8264952087519248678956) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 7047159889) (lf 936825696159399948) (lf 7047159889) (lf 7047159889)) (node (lf 16712016103) (lf 8560226107782356140102) (lf 16712016103) (lf 16712016103)) (lf 918817891967762443))) (node (node (node (lf 614411) (lf 918839886428602432) (lf 614411) (lf 614411)) (node (lf 1062946280693907620) (lf 8486466143189543338036) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 12544308436063486509076) (lf 7969660049559096819724) (lf 12544308436063486509076) (lf 12544308436063486509076)) (lf 8121147495)) (node (node (lf 12013756563) (lf 9150287705672744402968) (lf 12013756563) (lf 12013756563)) (node (lf 99517749035156) (lf 8855355995265201438784) (lf 99517749035156) (lf 99517749035156)) (node (lf 136903762043033) (lf 747678904554356756) (lf 136903762043033) (lf 136903762043033)) (lf 3490077)) (node (node (lf 119307280490633) (lf 774704904928591900) (lf 119307280490633) (lf 119307280490633)) (node (lf 4765294659) (lf 123159530176596) (lf 4765294659) (lf 4765294659)) (node (lf 1892579) (lf 972881979022753824) (lf 1892579) (lf 1892579)) (lf 3408225)) (node (node (lf 12013887651) (lf 7896071249239915102252) (lf 12013887651) (lf 12013887651)) (node (lf 119860392116362) (lf 8559919828922833928200) (lf 119860392116362) (lf 119860392116362)) (lf 7584194667) (lf 810733703893778460))))) (node (node (node (node (node (lf 155653) (lf 954848891969896476) (lf 155653) (lf 155653)) (node (lf 29140078338053) (lf 9150449846254446313516) (lf 29140078338053) (lf 29140078338053)) (node (lf 44535388872717) (lf 6272559592575707807752) (lf 44535388872717) (lf 44535388872717)) (lf 7315497005)) (node (node (lf 1155085) (lf 1008911876090232843) (lf 1155085) (lf 1155085)) (node (lf 3288719399) (lf 8486484157588052852788) (lf 3288719399) (lf 3288719399)) (node (lf 119311307415701) (lf 7231799293808627335180) (lf 119311307415701) (lf 119311307415701)) (lf 7986667575)) (node (node (lf 46731190542357) (lf 94568200896536) (lf 46731190542357) (lf 46731190542357)) (node (lf 3691307031) (lf 8486457142587358347328) (lf 3691307031) (lf 3691307031)) (node (lf 1117015867454570708) (lf 891794094777696276) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 3277089)) (node (node (lf 118757524684936) (lf 7084360458003596869660) (lf 118757524684936) (lf 118757524684936)) (node (lf 15235326147) (lf 14227947604) (lf 15235326147) (lf 15235326147)) (node (lf 15638225093) (lf 999907975236206624) (lf 15638225093) (lf 15638225093)) (lf 3457383))) (node (node (node (lf 1204359) (lf 1035922481624170540) (lf 1204359) (lf 1204359)) (node (lf 15503515811) (lf 9150593961442522431532) (lf 15503515811) (lf 15503515811)) (node (lf 8707854109071898083468) (lf 7453160220494521352200) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 131957436235950)) (node (node (lf 7527046286980775231620) (lf 963886874261880843) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 12819226791) (lf 131953475846196) (lf 12819226791) (lf 12819226791)) (node (lf 135804653084887) (lf 882782497342226444) (lf 135804653084887) (lf 135804653084887)) (lf 16712007896)) (node (node (lf 6641530511650192507012) (lf 9150404799263056248856) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 3691421721) (lf 1008911876761583680) (lf 3691421721) (lf 3691421721)) (node (lf 999920078253801626) (lf 8191246162823429537812) (lf 999920078253801626) (lf 999920078253801626)) (lf 3424565)) (node (node (lf 18143888187405) (lf 7896071240443822080028) (lf 18143888187405) (lf 18143888187405)) (node (lf 954875284410613892) (lf 123159932829786) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 108203214782563847118798918) (lf 7453376409769309945894) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3359091))) (node (node (node (lf 9463472261) (lf 1008905281637974068) (lf 9463472261) (lf 9463472261)) (node (lf 15637815433) (lf 100067638165556) (lf 15637815433) (lf 15637815433)) (node (lf 7584096337) (lf 7674728314962298044424) (lf 7584096337) (lf 7584096337)) (lf 132507057660081)) (node (node (lf 1140957193) (lf 1117015861950873696) (lf 1140957193) (lf 1140957193)) (node (lf 16174686381) (lf 8265096208204882935862) (lf 16174686381) (lf 16174686381)) (node (lf 9076798001593970114710) (lf 7674755338759085572108) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3227913)) (node (node (lf 118209782145171) (lf 8265096191712208519192) (lf 118209782145171) (lf 118209782145171)) (node (lf 11946770586) (lf 9150548943038434689100) (lf 11946770586) (lf 11946770586)) (node (lf 53332690001999) (lf 972859988789952534) (lf 53332690001999) (lf 53332690001999)) (lf 3490121)) (node (node (lf 4228112411) (lf 1116978477548781596) (lf 4228112411) (lf 4228112411)) (node (lf 7047094343) (lf 15435907174) (lf 7047094343) (lf 7047094343)) (node (lf 9076870068535266394310) (lf 7969885260326791331908) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3539325))) (node (node (node (lf 1237127) (lf 963870384875814966) (lf 1237127) (lf 1237127)) (node (lf 26941055131661) (lf 8855355988668131672116) (lf 26941055131661) (lf 26941055131661)) (node (lf 14295916739) (lf 5682263784414951669772) (lf 14295916739) (lf 14295916739)) (lf 2023651)) (node (node (lf 1204243) (lf 16644104312) (lf 1204243) (lf 1204243)) (node (lf 1466531) (lf 8855473083357955145782) (lf 1466531) (lf 1466531)) (node (lf 5973385241) (lf 6125012668180596998164) (lf 5973385241) (lf 5973385241)) (lf 3227927)) (node (node (lf 2214797333) (lf 1116976278525526040) (lf 2214797333) (lf 2214797333)) (node (lf 1581121) (lf 9150666036628746534988) (lf 1581121) (lf 1581121)) (node (lf 1585320401457250336) (lf 747682203089240090) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3359067)) (node (node (lf 1335331) (lf 98967589650476) (lf 1335331) (lf 1335331)) (node (lf 12101460473105837752328) (lf 1044949471014486096) (lf 12101460473105837752328) (lf 12101460473105837752328)) (node (lf 16712081641) (lf 8781650087062056714310) (lf 16712081641) (lf 16712081641)) (lf 981868287690473483)))) (node (node (node (node (lf 286731) (lf 1035913685531148316) (lf 286731) (lf 286731)) (node (lf 11611185285) (lf 918828889097732140) (lf 11611185285) (lf 11611185285)) (node (lf 12249124497688531337228) (lf 7305577260705321746440) (lf 12249124497688531337228) (lf 12249124497688531337228)) (lf 1941709)) (node (node (lf 80999653353768227677749252) (lf 1116998270033264704) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 4228243499) (lf 119858847760436) (lf 4228243499) (lf 4228243499)) (node (lf 972894631594852500) (lf 6125012663782550487052) (lf 972894631594852500) (lf 972894631594852500)) (lf 16577781975)) (node (node (lf 86321931657363) (lf 7822230218754297856024) (lf 86321931657363) (lf 86321931657363)) (node (lf 100617327796375) (lf 116561118134336) (lf 100617327796375) (lf 100617327796375)) (node (lf 1117015867454570648) (lf 999880487445200916) (lf 1117015867454570648) (lf 1117015867454570648)) (lf 3227943)) (node (node (lf 85232590831888008332066826) (lf 8486313007608072929308) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 14161633475) (lf 8855419057754612645974) (lf 14161633475) (lf 14161633475)) (node (lf 15637979301) (lf 1044949469739221024) (lf 15637979301) (lf 15637979301)) (lf 3457387))) (node (node (node (lf 1335435) (lf 11543085067) (lf 1335435) (lf 1335435)) (node (lf 127005875298467) (lf 1116987273641803820) (lf 127005875298467) (lf 127005875298467)) (node (lf 7449747535) (lf 693629111553441800) (lf 7449747535) (lf 7449747535)) (lf 1974385)) (node (node (lf 647179) (lf 1117009264881107028) (lf 647179) (lf 647179)) (node (lf 62125695688749) (lf 8265006136212335362102) (lf 62125695688749) (lf 62125695688749)) (node (lf 135804250415255) (lf 972854491231813644) (lf 135804250415255) (lf 135804250415255)) (lf 958573)) (node (node (lf 7822230220957683957892) (lf 7896071238244798824472) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 8120623129) (lf 9150620994035402981440) (lf 8120623129) (lf 8120623129)) (node (lf 14832853205) (lf 7969930269934786052116) (lf 14832853205) (lf 14832853205)) (lf 3244351)) (node (node (lf 121506572230805) (lf 9150503880653881835548) (lf 121506572230805) (lf 121506572230805)) (node (lf 6912925767) (lf 14630600794) (lf 6912925767) (lf 6912925767)) (node (lf 135805726957799) (lf 8781559997477323096102) (lf 135805726957799) (lf 135805726957799)) (lf 3424633))) (node (node (node (lf 10000375941) (lf 98965375500340) (lf 10000375941) (lf 10000375941)) (node (lf 127554490237064) (lf 8043645206227906461748) (lf 127554490237064) (lf 127554490237064)) (node (lf 132506252353681) (lf 7969885227341442498568) (lf 132506252353681) (lf 132506252353681)) (lf 1085498367919390896)) (node (node (lf 2214731785) (lf 15436144742) (lf 2214731785) (lf 2214731785)) (node (lf 16174817457) (lf 8265105215404137693238) (lf 16174817457) (lf 16174817457)) (node (lf 66526426882133) (lf 8191291194421656813580) (lf 66526426882133) (lf 66526426882133)) (lf 3195149)) (node (node (lf 963870386017198214) (lf 8265105198911463276568) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 4362575901) (lf 119860458373196) (lf 4362575901) (lf 4362575901)) (node (lf 123160269373654) (lf 7305766419586253045782) (lf 123160269373654) (lf 123160269373654)) (lf 3440973)) (node (node (lf 6375858207) (lf 136349911810076) (lf 6375858207) (lf 6375858207)) (node (lf 7047012361) (lf 1117024657037197418) (lf 7047012361) (lf 7047012361)) (node (lf 9076870068535266164902) (lf 8191291225207982391364) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 702645114081869848))) (node (node (node (lf 9739988966106397196292) (lf 1035927978913873974) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 33538393350157) (lf 8265096207105371308084) (lf 33538393350157) (lf 33538393350157)) (node (lf 14430134419) (lf 6272559594774731063308) (lf 14430134419) (lf 14430134419)) (lf 1859763)) (node (node (lf 10134659219) (lf 6641530511643681980440) (lf 10134659219) (lf 10134659219)) (node (lf 4094074917) (lf 9150666024534118629430) (lf 4094074917) (lf 4094074917)) (node (lf 66526963769369) (lf 7305604288900155785236) (lf 66526963769369) (lf 66526963769369)) (lf 3490073)) (node (node (lf 48930482233353) (lf 136349643374616) (lf 48930482233353) (lf 48930482233353)) (node (lf 4362575921) (lf 8855401042256591503444) (lf 4362575921) (lf 4362575921)) (node (lf 123709890961617) (lf 882790193923620890) (lf 123709890961617) (lf 123709890961617)) (lf 3490139)) (node (node (lf 11208532131) (lf 8264961094718503436332) (lf 11208532131) (lf 11208532131)) (node (lf 58829979639883) (lf 5534653800828964536328) (lf 58829979639883) (lf 58829979639883)) (node (lf 59930564976683) (lf 8191327260602071187536) (lf 59930564976683) (lf 59930564976683)) (lf 1035911486507892760)))) (node (node (node (node (lf 548899) (lf 810742500255236140) (lf 548899) (lf 548899)) (node (lf 12148121765) (lf 954857686116761644) (lf 12148121765) (lf 12148121765)) (node (lf 130306155323589) (lf 8191020976244990836744) (lf 130306155323589) (lf 130306155323589)) (lf 62129856929895)) (node (node (lf 95118293049477) (lf 1008918473160097803) (lf 95118293049477) (lf 95118293049477)) (node (lf 7449600047) (lf 9150593965840568942644) (lf 7449600047) (lf 7449600047)) (node (lf 52232775721031) (lf 7305604284502109274124) (lf 52232775721031) (lf 52232775721031)) (lf 2039929)) (node (node (lf 86321931657349) (lf 8855247886883911794712) (lf 86321931657349) (lf 86321931657349)) (node (lf 135801968320663) (lf 8855401031261475225664) (lf 135801968320663) (lf 135801968320663)) (node (lf 12765696389844703002698) (lf 7674611227969055965204) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 3162411)) (node (node (lf 120407060603027) (lf 7527091322972686172188) (lf 120407060603027) (lf 120407060603027)) (node (lf 5704884293) (lf 9150593984532266614870) (lf 5704884293) (lf 5704884293)) (node (lf 127558517031076) (lf 8560054952304818077732) (lf 127558517031076) (lf 127558517031076)) (lf 3309935))) (node (node (node (lf 1597603) (lf 864790093830291508) (lf 1597603) (lf 1597603)) (node (lf 11208532105) (lf 136350985551916) (lf 11208532105) (lf 11208532105)) (node (lf 6375989319) (lf 936823494652723208) (lf 6375989319) (lf 6375989319)) (lf 13577312605488510992464)) (node (node (lf 81605370723245044590002182) (lf 1080981567373705302) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11216124835161333678096) (lf 105565330604086) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 122609976533143) (lf 8560027917512914272268) (lf 122609976533143) (lf 122609976533143)) (lf 1933532)) (node (node (lf 84022336846697872777953286) (lf 8855301930079440338968) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 8120705049) (lf 12885770304) (lf 8120705049) (lf 8120705049)) (node (lf 15101305037) (lf 8191327227616722354196) (lf 15101305037) (lf 15101305037)) (lf 3547567)) (node (node (lf 120956816408716) (lf 116558702215196) (lf 120956816408716) (lf 120956816408716)) (node (lf 126457193447558) (lf 9150621011627589025888) (lf 126457193447558) (lf 126457193447558)) (node (lf 128108608413863) (lf 7969786166841337839658) (lf 128108608413863) (lf 128108608413863)) (lf 3187075))) (node (node (node (lf 13221666949) (lf 12080701492) (lf 13221666949) (lf 13221666949)) (node (lf 10994466657705893576714) (lf 8855301945472603127860) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 131956429430928) (lf 7674755336560062316552) (lf 131956429430928) (lf 131956429430928)) (lf 958547)) (node (node (lf 5436219409) (lf 136348770959466) (lf 5436219409) (lf 5436219409)) (node (lf 3691421747) (lf 8265123229802647207990) (lf 3691421747) (lf 3691421747)) (node (lf 53332287348761) (lf 675621310113693716) (lf 53332287348761) (lf 53332287348761)) (lf 3244303)) (node (node (lf 1677910037) (lf 8855419023669752184856) (lf 1677910037) (lf 1677910037)) (node (lf 1564735) (lf 9150593979034708475980) (lf 1564735) (lf 1564735)) (node (lf 14967062742) (lf 7674728322658879438870) (lf 14967062742) (lf 14967062742)) (lf 3391829)) (node (node (lf 53328528777233) (lf 7822230229749414133804) (lf 53328528777233) (lf 53328528777233)) (node (lf 7047159877) (lf 675614719150833672) (lf 7047159877) (lf 7047159877)) (node (lf 8121032807) (lf 8781560015069509140550) (lf 8121032807) (lf 8121032807)) (lf 819738704125280280))) (node (node (node (lf 106507) (lf 1116992772475125814) (lf 106507) (lf 106507)) (node (lf 97318390243469) (lf 116560312827956) (lf 97318390243469) (lf 97318390243469)) (node (lf 48933972254741) (lf 7305577262904345001996) (lf 48933972254741) (lf 48933972254741)) (lf 958549)) (node (node (lf 10403111059) (lf 8043483061248158040088) (lf 10403111059) (lf 10403111059)) (node (lf 99517816152213) (lf 7896125303430559924288) (lf 99517816152213) (lf 99517816152213)) (node (lf 119311441764505) (lf 8191048004439824875540) (lf 119311441764505) (lf 119311441764505)) (lf 3293467)) (node (node (lf 84122774184073) (lf 7895981168451274506268) (lf 84122774184073) (lf 84122774184073)) (node (lf 1581246) (lf 119860995244116) (lf 1581246) (lf 1581246)) (node (lf 123709823844560) (lf 972862187813208090) (lf 123709823844560) (lf 123709823844560)) (lf 3277151)) (node (node (lf 11476983971) (lf 100067101294636) (lf 11476983971) (lf 11476983971)) (node (lf 981896882577490058) (lf 7453115184498247565320) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 109412288176133265261412394) (lf 8781695128555888640080) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (lf 10201653272)))) (node (node (node (node (lf 1204357) (lf 864785695783780396) (lf 1204357) (lf 1204357)) (node (lf 10847144907794593103878) (lf 117659287601196) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 121509793800333) (lf 6124994647185017716744) (lf 121509793800333) (lf 121509793800333)) (lf 110620845065368920025317422)) (node (node (lf 6346382602072256233604) (lf 1117004867103031372) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 16040468655) (lf 126455917625396) (lf 16040468655) (lf 16040468655)) (node (lf 103367511432038939215151126) (lf 747674506507845644) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 136905708339416)) (node (node (lf 117110136316053) (lf 8264961083723387158552) (lf 117110136316053) (lf 117110136316053)) (node (lf 1107986125593821334) (lf 981890278997311552) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 122610245066907) (lf 8191237155624174780436) (lf 122610245066907) (lf 122610245066907)) (lf 3211569)) (node (node (lf 1286173) (lf 819740901202378780) (lf 1286173) (lf 1286173)) (node (lf 14295867589) (lf 9150666042126304673878) (lf 14295867589) (lf 14295867589)) (node (lf 61029942616135) (lf 8191291207615796346916) (lf 61029942616135) (lf 61029942616135)) (lf 3441009))) (node (node (node (lf 1409359877) (lf 954862086377865268) (lf 1409359877) (lf 1409359877)) (node (lf 15637733513) (lf 8264961099116549947444) (lf 15637733513) (lf 15637733513)) (node (lf 62128917192783) (lf 7305658325498614562824) (lf 62128917192783) (lf 62128917192783)) (lf 132507192074449)) (node (node (lf 1433739) (lf 1117012563684425818) (lf 1433739) (lf 1433739)) (node (lf 16174686383) (lf 918834386655871030) (lf 16174686383) (lf 16174686383)) (node (lf 8191327264458147414166) (lf 8560081960708442816524) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3318163)) (node (node (lf 84023517546408279781031942) (lf 8265060162915189489688) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12819194011) (lf 954875278302806092) (lf 12819194011) (lf 12819194011)) (node (lf 14832738461) (lf 747680004065984534) (lf 14832738461) (lf 14832738461)) (lf 3293511)) (node (node (lf 2214846487) (lf 119857237147676) (lf 2214846487) (lf 2214846487)) (node (lf 5973270597) (lf 9150666047623862812768) (lf 5973270597) (lf 5973270597)) (node (lf 135805726941383) (lf 8191246185913173721150) (lf 135805726941383) (lf 135805726941383)) (lf 3416479))) (node (node (node (lf 188423) (lf 864791188308672523) (lf 188423) (lf 188423)) (node (lf 11745452195) (lf 8043699249423435006004) (lf 11745452195) (lf 11745452195)) (node (lf 5704933395) (lf 8560226073697495678984) (lf 5704933395) (lf 5704933395)) (lf 1007667)) (node (node (lf 11879456905) (lf 1117024658043895920) (lf 11879456905) (lf 11879456905)) (node (lf 12148170899) (lf 1008906379203444790) (lf 12148170899) (lf 12148170899)) (node (lf 6510288981) (lf 7674521155976508391444) (lf 6510288981) (lf 6510288981)) (lf 3195157)) (node (node (lf 1677910025) (lf 9150593950447406153752) (lf 1677910025) (lf 1677910025)) (node (lf 12953575599) (lf 126457528238156) (lf 12953575599) (lf 12953575599)) (node (lf 53332689952801) (lf 7674755344256643710998) (lf 53332689952801) (lf 53332689952801)) (lf 3539285)) (node (node (lf 87046200935750735069642768) (lf 8486313016404165951532) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 5973352457) (lf 972891876573773904) (lf 5973352457) (lf 5973352457)) (node (lf 1908967) (lf 8781587036667273412678) (lf 1908967) (lf 1908967)) (lf 954846692946640920))) (node (node (node (lf 1155211) (lf 954868683447631936) (lf 1155211) (lf 1155211)) (node (lf 1062944631225090188) (lf 8855401024664405458996) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 119311307530437) (lf 8191020978444014092300) (lf 119311307530437) (lf 119311307530437)) (lf 8121147479)) (node (node (lf 14161240211) (lf 85772107743256) (lf 14161240211) (lf 14161240211)) (node (lf 12148048020) (lf 9150503900445091135552) (lf 12148048020) (lf 12148048020)) (node (lf 136904298930389) (lf 765693303332274196) (lf 136904298930389) (lf 136904298930389)) (lf 3522845)) (node (node (lf 84122707067016) (lf 8855211860285916020764) (lf 84122707067016) (lf 84122707067016)) (node (lf 5033746499) (lf 8855473099850629562452) (lf 5033746499) (lf 5033746499)) (node (lf 1859779) (lf 936856480001851424) (lf 1859779) (lf 1859779)) (lf 3440993)) (node (node (lf 15235113123) (lf 8265006130714777223212) (lf 15235113123) (lf 15235113123)) (node (lf 1679437) (lf 5534689829625983565832) (lf 1679437) (lf 1679437)) (lf 7315742797) (lf 810733704162213916))))) (node (node (node (node (node (lf 286725) (lf 963856087935844363) (lf 286725) (lf 286725)) (node (lf 1351843) (lf 105564659515436) (lf 1351843) (lf 1351843)) (node (lf 12249124497688531386436) (lf 6493920521460625080328) (lf 12249124497688531386436) (lf 12249124497688531386436)) (lf 1974509)) (node (node (lf 24740957921293) (lf 1035933476740448320) (lf 24740957921293) (lf 24740957921293)) (node (lf 4228259887) (lf 981883681927544884) (lf 4228259887) (lf 4228259887)) (node (lf 121510330671253) (lf 7453160222693544607756) (lf 121510330671253) (lf 121510330671253)) (lf 16712130791)) (node (node (lf 46732801155093) (lf 6715425574329711493144) (lf 46732801155093) (lf 46732801155093)) (node (lf 34638307581975) (lf 954868681233039424) (lf 34638307581975) (lf 34638307581975)) (node (lf 1008925627905638552) (lf 909808493555613716) (lf 1008925627905638552) (lf 1008925627905638552)) (lf 3293473)) (node (node (lf 118757524668552) (lf 7527082315773431414812) (lf 118757524668552) (lf 118757524668552)) (node (lf 13624729795) (lf 9150666041026793046100) (lf 13624729795) (lf 13624729795)) (node (lf 15906660549) (lf 1044943972181000224) (lf 15906660549) (lf 15906660549)) (lf 3359083))) (node (node (node (lf 1335431) (lf 1080958476085461003) (lf 1335431) (lf 1335431)) (node (lf 12282355879) (lf 123156845821996) (lf 12282355879) (lf 12282355879)) (node (lf 5436465227) (lf 7674521149379438624776) (lf 5436465227) (lf 5436465227)) (lf 16108085422)) (node (node (lf 253969) (lf 1008922874092453972) (lf 253969) (lf 253969)) (node (lf 16040452263) (lf 136351522422836) (lf 16040452263) (lf 16040452263)) (node (lf 122610110881943) (lf 891789696731185164) (lf 122610110881943) (lf 122610110881943)) (lf 1007723)) (node (node (lf 7822122132367603810436) (lf 100065759117336) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 8120623157) (lf 8855446067257749012544) (lf 8120623157) (lf 8120623157)) (node (lf 990912328639266970) (lf 8560181044298291658772) (lf 990912328639266970) (lf 990912328639266970)) (lf 3522869)) (node (node (lf 10478020865789331144716) (lf 8855301932278463594524) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1630279) (lf 126458467762266) (lf 1630279) (lf 1630279)) (node (lf 131407277777123) (lf 7674737338654227218470) (lf 131407277777123) (lf 131407277777123)) (lf 3473779))) (node (node (node (lf 10000343173) (lf 1008905281906409524) (lf 10000343173) (lf 10000343173)) (node (lf 96768164659336) (lf 7527136372163099492404) (lf 96768164659336) (lf 96768164659336)) (node (lf 132506252353741) (lf 7969876220142187741192) (lf 132506252353741) (lf 132506252353741)) (lf 132506789224625)) (node (node (lf 2214731789) (lf 15033491552) (lf 2214731789) (lf 2214731789)) (node (lf 132504104607917) (lf 8855392018564662329398) (lf 132504104607917) (lf 132504104607917)) (node (lf 1777753) (lf 7969903243938975268876) (lf 1777753) (lf 1777753)) (lf 3260681)) (node (node (lf 819738705199775878) (lf 8486457120597125791768) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 104465551409306) (lf 117661435084876) (lf 104465551409306) (lf 104465551409306)) (node (lf 105784551419033653416149022) (lf 1044917583901622294) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3195211)) (node (node (lf 6375596059) (lf 10469851164) (lf 6375596059) (lf 6375596059)) (node (lf 5436399625) (lf 9150666050922397696102) (lf 5436399625) (lf 5436399625)) (node (lf 9076870068535266394278) (lf 8560181070686570725444) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3383707))) (node (node (node (lf 1368199) (lf 981884783385329718) (lf 1368199) (lf 1368199)) (node (lf 24741897609229) (lf 9150503893848021368884) (lf 24741897609229) (lf 24741897609229)) (node (lf 14295916691) (lf 666609712812425228) (lf 14295916691) (lf 14295916691)) (lf 2023635)) (node (node (lf 1543675923) (lf 16643981323) (lf 1543675923) (lf 1543675923)) (node (lf 1466515) (lf 126456051843126) (lf 1466515) (lf 1466515)) (node (lf 66526426865689) (lf 6272586620770541846548) (lf 66526426865689) (lf 66526426865689)) (lf 3277079)) (node (node (lf 1677893641) (lf 10201415704) (lf 1677893641) (lf 1677893641)) (node (lf 4362592305) (lf 131955086458956) (lf 4362592305) (lf 4362592305)) (node (lf 1585320401054597152) (lf 765696601867157530) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3391835)) (node (node (lf 2617548835) (lf 7084369473998944649260) (lf 2617548835) (lf 2617548835)) (node (lf 12101532535098593280008) (lf 1071971068376105040) (lf 12101532535098593280008) (lf 12101532535098593280008)) (node (lf 1974505) (lf 7969930299621600002122) (lf 1974505) (lf 1974505)) (lf 1008889885857349639)))) (node (node (node (node (lf 548875) (lf 1080949681804935196) (lf 548875) (lf 548875)) (node (lf 1417381) (lf 8855355984270085161004) (lf 1417381) (lf 1417381)) (node (lf 114912724082885) (lf 7453151213295266594824) (lf 114912724082885) (lf 114912724082885)) (lf 1941677)) (node (node (lf 81000833945388945089052676) (lf 12886007872) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 7449468971) (lf 8486511179185817124916) (lf 7449468971) (lf 7449468971)) (node (lf 990909030104334484) (lf 6272586616372495335436) (lf 990909030104334484) (lf 990909030104334484)) (lf 16577781943)) (node (node (lf 117108257235091) (lf 7896017195049270280216) (lf 117108257235091) (lf 117108257235091)) (node (lf 105015642742935) (lf 8265105220901695832128) (lf 105015642742935) (lf 105015642742935)) (node (lf 1117015867454554264) (lf 1071938082556870676) (lf 1117015867454554264) (lf 1117015867454554264)) (lf 3260711)) (node (node (lf 10404368998033204142090) (lf 8855247889082935050268) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 15235375299) (lf 9150566962934502342742) (lf 15235375299) (lf 15235375299)) (node (lf 15906414757) (lf 1071971067906097184) (lf 15906414757) (lf 15906414757)) (lf 3244399))) (node (node (node (lf 1597579) (lf 11543863340) (lf 1597579) (lf 1597579)) (node (lf 127005875364007) (lf 11543593004) (lf 127005875364007) (lf 127005875364007)) (node (lf 5302214727) (lf 8559982879317617229832) (lf 5302214727) (lf 5302214727)) (lf 62129856913457)) (node (node (lf 385055) (lf 14228185172) (lf 385055) (lf 385055)) (node (lf 62126769446957) (lf 8486367065097252634678) (lf 62126769446957) (lf 62126769446957)) (node (lf 122609976631495) (lf 999876089398689804) (lf 122609976631495) (lf 122609976631495)) (lf 892989)) (node (node (lf 7822230220957885309060) (lf 8265006119719660945432) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 4362510361) (lf 126456722931776) (lf 4362510361) (lf 4362510361)) (node (lf 14832853197) (lf 8191291198819703324692) (lf 14832853197) (lf 14832853197)) (lf 3277119)) (node (node (lf 121506572181645) (lf 112160655638556) (lf 121506572181645) (lf 121506572181645)) (node (lf 98531217821735768159698950) (lf 131956025983066) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 131407277777095) (lf 8191291208715307974694) (lf 131407277777095) (lf 131407277777095)) (lf 3449251))) (node (node (node (lf 11074117765) (lf 1080962875676033076) (lf 11074117765) (lf 11074117765)) (node (lf 127555161342088) (lf 8265006135112823734324) (lf 127555161342088) (lf 127555161342088)) (node (lf 131956429430988) (lf 8191246156226359771144) (lf 131956429430988) (lf 131956429430988)) (lf 1085498367650955440)) (node (node (lf 3288473609) (lf 15435874315) (lf 3288473609) (lf 3288473609)) (node (lf 16174686353) (lf 8486466144289054965814) (lf 16174686353) (lf 16174686353)) (node (lf 48934106603545) (lf 8560226075896518934540) (lf 48934106603545) (lf 48934106603545)) (lf 3260685)) (node (node (lf 963870385950048390) (lf 8855401009271242670104) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 4094074925) (lf 8486511192379956658252) (lf 4094074925) (lf 4094074925)) (node (lf 123160269373654) (lf 8560145016600784257046) (lf 123160269373654) (lf 123160269373654)) (lf 3457357)) (node (node (lf 53328528793629) (lf 6715425585324827770924) (lf 53328528793629) (lf 53328528793629)) (node (lf 5973352517) (lf 16107044970) (lf 5973352517) (lf 5973352517)) (node (lf 1908841) (lf 8560226106682844512324) (lf 1908841) (lf 1908841)) (lf 774702701744422923))) (node (node (node (lf 10268778629) (lf 1080963975187660854) (lf 10268778629) (lf 10268778629)) (node (lf 90673421238059478307651596) (lf 8486457135990288580660) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 14698569923) (lf 6493920523659648335884) (lf 14698569923) (lf 14698569923)) (lf 1728691)) (node (node (lf 10403094675) (lf 7084252369413516525592) (lf 10403094675) (lf 10403094675)) (node (lf 4094074901) (lf 131953610063926) (lf 4094074901) (lf 4094074901)) (node (lf 8120901657) (lf 7453178241490100633620) (lf 8120901657) (lf 8120901657)) (lf 3195163)) (node (node (lf 5972959257) (lf 6641602571436743295004) (lf 5972959257) (lf 5972959257)) (node (lf 4362477601) (lf 9150548947436481200212) (lf 4362477601) (lf 4362477601)) (node (lf 123709958095064) (lf 891797393312579610) (lf 123709958095064) (lf 123709958095064)) (lf 3539291)) (node (node (lf 11476967587) (lf 819749697295401004) (lf 11476967587) (lf 11476967587)) (node (lf 99739700883462732043010058) (lf 5682227753418909384712) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 61030076604459) (lf 8560262142076933308496) (lf 61030076604459) (lf 61030076604459)) (lf 1080947482513244184)))) (node (node (node (node (lf 77978150488493595035746308) (lf 819749699241558060) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12148056197) (lf 8855392013067104190508) (lf 12148056197) (lf 12148056197)) (node (lf 114912724033677) (lf 8559955857719852957704) (lf 114912724033677) (lf 114912724033677)) (lf 62129856897103)) (node (node (lf 112710479093893) (lf 1035940073541779532) (lf 112710479093893) (lf 112710479093893)) (node (lf 11879702699) (lf 123157382692916) (lf 11879702699) (lf 11879702699)) (node (lf 48934106488855) (lf 7453178237092054122508) (lf 48934106488855) (lf 48934106488855)) (lf 8121032793)) (node (node (lf 99516339658901) (lf 9150395792063801491480) (lf 99516339658901) (lf 99516339658901)) (node (lf 855784546461073558) (lf 9150548936441364922432) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 12765696389844703002650) (lf 7305793440084505690132) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 3195179)) (node (node (lf 14698127515) (lf 7822239228152575868956) (lf 14698127515) (lf 14698127515)) (node (lf 117111747289283) (lf 123159664394326) (lf 117111747289283) (lf 117111747289283)) (node (lf 129757540286628) (lf 7969786163542802956324) (lf 129757540286628) (lf 129757540286628)) (lf 3342703))) (node (node (node (lf 7158066364012550996100) (lf 918833289358835764) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15637733541) (lf 7084369478396991160372) (lf 15637733541) (lf 15637733541)) (node (lf 7449731143) (lf 972852292208558088) (lf 7449731143) (lf 7449731143)) (lf 13577312605488510992432)) (node (node (lf 1187979) (lf 1117010364392734806) (lf 1187979) (lf 1187979)) (node (lf 11879702701) (lf 7896125297933001785398) (lf 11879702701) (lf 11879702701)) (node (lf 135804653068439) (lf 7969759128750899150860) (lf 135804653068439) (lf 135804653068439)) (lf 3187075)) (node (node (lf 84023517438318590189256710) (lf 9150449835259330035736) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1405189058732671000) (lf 9150666030031676768320) (lf 1405189058732671000) (lf 1405189058732671000)) (node (lf 15101304989) (lf 8560262109091584475156) (lf 15101304989) (lf 15101304989)) (lf 3162439)) (node (node (lf 990878240020267148) (lf 8855401011470265925660) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 126458200121478) (lf 126458870415456) (lf 126458200121478) (lf 126458200121478)) (node (lf 131407143526599) (lf 8560081977201117233194) (lf 131407143526599) (lf 131407143526599)) (lf 3219847))) (node (node (node (lf 13221798021) (lf 12080021515) (lf 13221798021) (lf 13221798021)) (node (lf 90068884478223274941366282) (lf 9150449850652492824628) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1728595) (lf 8560199052099731406856) (lf 1728595) (lf 1728595)) (lf 1007735)) (node (node (lf 9731940489) (lf 1106026) (lf 9731940489) (lf 9731940489)) (node (lf 12282405043) (lf 8855419040162426601526) (lf 12282405043) (lf 12282405043)) (node (lf 8120901719) (lf 6272568606372032331796) (lf 8120901719) (lf 8120901719)) (lf 3260687)) (node (node (lf 18143619768329) (lf 9150566928849641881624) (lf 18143619768329) (lf 18143619768329)) (node (lf 11732417495893667069982) (lf 123158993305676) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 1843297) (lf 7674737329858134196246) (lf 1843297) (lf 1843297)) (lf 3424597)) (node (node (lf 53330676293661) (lf 7896017206044386557996) (lf 53330676293661) (lf 53330676293661)) (node (lf 5973254153) (lf 74775045341192) (lf 5973254153) (lf 5973254153)) (node (lf 8121098345) (lf 7969930297422576746566) (lf 8121098345) (lf 8121098345)) (lf 864774700399067160))) (node (node (node (lf 221195) (lf 12214919222) (lf 221195) (lf 221195)) (node (lf 130304007577741) (lf 8043744285419708792884) (lf 130304007577741) (lf 130304007577741)) (node (lf 12544308436063486623812) (lf 7453151215494289850380) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 958517)) (node (node (lf 12013723795) (lf 8486204919017992585240) (lf 12013723795) (lf 12013723795)) (node (lf 12148162724) (lf 8043699256020504772672) (lf 12148162724) (lf 12148162724)) (node (lf 136904298930391) (lf 8559982885914686996500) (lf 136904298930391) (lf 136904298930391)) (lf 3326235)) (node (node (lf 119307280507029) (lf 8264916049926136627228) (lf 119307280507029) (lf 119307280507029)) (node (lf 12953567408) (lf 8855446078252865290324) (lf 12953567408) (lf 12953567408)) (node (lf 1859683) (lf 8560226083593100328986) (lf 1859683) (lf 1859683)) (lf 3318163)) (node (node (lf 12013854883) (lf 7527136367765052981292) (lf 12013854883) (lf 12013854883)) (node (lf 112163810721930) (lf 7674476113383164837896) (lf 112163810721930) (lf 112163810721930)) (lf 109412288167125515646877738) (lf 774704900767711243)))) (node (node (node (node (lf 1335429) (lf 954857688062918700) (lf 1335429) (lf 1335429)) (node (lf 10847144912193109417990) (lf 119858310889516) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 8707854109071898132676) (lf 7010438362724686807048) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 13503521126143398363182)) (node (node (lf 7526974222789667537028) (lf 13691314252) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 11745452199) (lf 1080962874132480052) (lf 11745452199) (lf 11745452199)) (node (lf 103367511405016791359471638) (lf 765688905285763084) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 16712122600)) (node (node (lf 117108525670533) (lf 8486322012608304431128) (lf 117108525670533) (lf 117108525670533)) (node (lf 1107989974220062870) (lf 8855419045659984740416) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 122610245001371) (lf 7453376399873705295892) (lf 122610245001371) (lf 122610245001371)) (lf 3244337)) (node (node (lf 18143888236565) (lf 8855256896282189807644) (lf 18143888236565) (lf 18143888236565)) (node (lf 117111747289221) (lf 131955757547606) (lf 117111747289221) (lf 117111747289221)) (node (lf 61029942616103) (lf 8781587017975575740452) (lf 61029942616103) (lf 61029942616103)) (lf 3457393))) (node (node (node (lf 2483101701) (lf 963869285364187188) (lf 2483101701) (lf 2483101701)) (node (lf 11879620745) (lf 8486322028001467220020) (lf 11879620745) (lf 11879620745)) (node (lf 6510223437) (lf 8781397851398063046664) (lf 6510223437) (lf 6510223437)) (lf 132507192074417)) (node (node (lf 1433735) (lf 14630838362) (lf 1433735) (lf 1433735)) (node (lf 132504104607919) (lf 8855355989767643299894) (lf 132504104607919) (lf 132504104607919)) (node (lf 9076798002144061571222) (lf 7969876222341210996748) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3482023)) (node (node (lf 100615582834835) (lf 8855355973274968883224) (lf 100615582834835) (lf 100615582834835)) (node (lf 12752142506) (lf 8855392030659290234956) (lf 12752142506) (lf 12752142506)) (node (lf 8265136760400524181660) (lf 882787994900365334) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 3342663)) (node (node (lf 4228128799) (lf 9150593952646429409308) (lf 4228128799) (lf 4228128799)) (node (lf 7047012421) (lf 131956428636256) (lf 7047012421) (lf 7047012421)) (node (lf 135805726941351) (lf 8560181067388035842110) (lf 135805726941351) (lf 135805726941351)) (lf 3441021))) (node (node (node (lf 319495) (lf 864791193341919286) (lf 319495) (lf 319495)) (node (lf 783720904639398026) (lf 8265060178308352278580) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 6107619411) (lf 8560262102494514708488) (lf 6107619411) (lf 6107619411)) (lf 811091)) (node (node (lf 14026940553) (lf 1117024658312331376) (lf 14026940553) (lf 14026940553)) (node (lf 1499315) (lf 8855446061760190873654) (lf 1499315) (lf 1499315)) (node (lf 66526963769429) (lf 7969669061156398088212) (lf 66526963769429) (lf 66526963769429)) (lf 3227925)) (node (node (lf 48929945346057) (lf 123155503644696) (lf 48929945346057) (lf 48929945346057)) (node (lf 106115691372719) (lf 1080976068272013388) (lf 106115691372719) (lf 106115691372719)) (node (lf 53332287299617) (lf 7969930271034297679894) (lf 53332287299617) (lf 53332287299617)) (lf 3359063)) (node (node (lf 87046201075363972919820304) (lf 810742498040643628) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 7047094281) (lf 972891876976427088) (lf 7047094281) (lf 7047094281)) (node (lf 136905372803303) (lf 8191327255104513048646) (lf 136905372803303) (lf 136905372803303)) (lf 954846689523597323))) (node (node (node (lf 1269899) (lf 981890280943468608) (lf 1269899) (lf 1269899)) (node (lf 1062946280693858444) (lf 9150548929844295155764) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 117112149942421) (lf 8559955859918876213260) (lf 117112149942421) (lf 117112149942421)) (lf 8121147447)) (node (node (lf 7748434236364146507923) (lf 6641602569237720039448) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1499191) (lf 112163071557696) (lf 1499191) (lf 1499191)) (node (lf 123709622493337) (lf 792714901499150356) (lf 123709622493337) (lf 123709622493337)) (lf 3178785)) (node (node (lf 972861642219094152) (lf 9150359765465805717532) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 13356277955) (lf 126458065109076) (lf 13356277955) (lf 13356277955)) (node (lf 1859747) (lf 972885277557686304) (lf 1859747) (lf 1859747)) (lf 3490145)) (node (node (lf 8338730055520019054755) (lf 8486367059599694495788) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 44535388921925) (lf 5682263782215928414216) (lf 44535388921925) (lf 44535388921925)) (lf 7315742765) (lf 819740903148535836))))) (node (node (node (node (node (lf 548869) (lf 981870486713761803) (lf 548869) (lf 548869)) (node (lf 11611185315) (lf 7822338316140471222316) (lf 11611185315) (lf 11611185315)) (node (lf 12249124497688531386380) (lf 7010429355525432049672) (lf 12249124497688531386380) (lf 12249124497688531386380)) (lf 16175177933)) (node (node (lf 42334217674757) (lf 105562445267008) (lf 42334217674757) (lf 42334217674757)) (node (lf 7449485359) (lf 8855419039062914973748) (lf 7449485359) (lf 7449485359)) (node (lf 990910679573217476) (lf 7674521151578461880332) (lf 990910679573217476) (lf 990910679573217476)) (lf 16712130775)) (node (node (lf 46732801187861) (lf 7084360455804573614104) (lf 46732801187861) (lf 46732801187861)) (node (lf 105015642841255) (lf 8855392024062220468288) (lf 105015642841255) (lf 105015642841255)) (node (lf 9150593986187843240088) (lf 936830091722489876) (lf 9150593986187843240088) (lf 9150593986187843240088)) (lf 3162407)) (node (node (lf 1269787) (lf 7822230220953321111580) (lf 1269787) (lf 1269787)) (node (lf 14161600707) (lf 131955623329876) (lf 14161600707) (lf 14161600707)) (node (lf 15906709701) (lf 972891874627551264) (lf 15906709701) (lf 15906709701)) (lf 3391851))) (node (node (node (lf 1597575) (lf 1116987274916986924) (lf 1597575) (lf 1597575)) (node (lf 15503581351) (lf 126455380754476) (lf 15503581351) (lf 15503581351)) (node (lf 5436465223) (lf 7969669054559328321544) (lf 5436465223) (lf 5436465223)) (lf 131957436235950)) (node (node (lf 385041) (lf 1080980467862077524) (lf 385041) (lf 385041)) (node (lf 16040583343) (lf 7527136373262611120182) (lf 16040583343) (lf 16040583343)) (node (lf 135804250415303) (lf 909804095509102604) (lf 135804250415303) (lf 135804250415303)) (lf 1007707)) (node (node (lf 7822230220957885309074) (lf 7527136356769936703512) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 4362526745) (lf 9150593972437638709312) (lf 4362526745) (lf 4362526745)) (node (lf 999919527894007962) (lf 7674755343157132083220) (lf 999919527894007962) (lf 999919527894007962)) (lf 3309881)) (node (node (lf 10478020867438799912972) (lf 9150449837458353291292) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 5839118407) (lf 1080983764853407834) (lf 5839118407) (lf 5839118407)) (node (lf 128108608643271) (lf 7969885243834116915238) (lf 128108608643271) (lf 128108608643271)) (lf 3252619))) (node (node (node (lf 11074084997) (lf 1035926879402246196) (lf 11074084997) (lf 11074084997)) (node (lf 127555161342116) (lf 7822284277342989189172) (lf 127555161342116) (lf 127555161342116)) (node (lf 123709085556881) (lf 8560172030501967134728) (lf 123709085556881) (lf 123709085556881)) (lf 1085498367919587536)) (node (node (lf 3288473613) (lf 15033171979) (lf 3288473613) (lf 3288473613)) (node (lf 132503030833297) (lf 9150539923744552026166) (lf 132503030833297) (lf 132503030833297)) (node (lf 53332287348821) (lf 8560199054298754662412) (lf 53332287348821) (lf 53332287348821)) (lf 3293449)) (node (node (lf 963853893275631750) (lf 9150539907251877609496) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 4362575925) (lf 8265123241897275113548) (lf 4362575925) (lf 4362575925)) (node (lf 12913153249393488019486) (lf 7305658333195195957270) (lf 12913153249393488019486) (lf 12913153249393488019486)) (lf 3342667)) (node (node (lf 4228112407) (lf 9150666010240467468316) (lf 4228112407) (lf 4228112407)) (node (lf 7047159879) (lf 131956831289446) (lf 7047159879) (lf 7047159879)) (node (lf 8781695141208057757862) (lf 7969903274725300846660) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 702645113813434392))) (node (node (node (lf 1630343) (lf 981884783653765174) (lf 1630343) (lf 1630343)) (node (lf 33538124898317) (lf 112162266251316) (lf 33538124898317) (lf 33538124898317)) (node (lf 14698602707) (lf 6051198665889813790732) (lf 14698602707) (lf 14698602707)) (lf 2023603)) (node (node (lf 1812111379) (lf 16644137080) (lf 1812111379) (lf 1812111379)) (node (lf 1482805) (lf 1080963973644107830) (lf 1482805) (lf 1482805)) (node (lf 8120967257) (lf 7010456383720266088468) (lf 8120967257) (lf 8120967257)) (lf 3293463)) (node (node (lf 5972893717) (lf 9150666008041444212760) (lf 5972893717) (lf 5972893717)) (node (lf 4362592289) (lf 136353133035596) (lf 4362592289) (lf 4362592289)) (node (lf 123710025212113) (lf 792718200034033690) (lf 123710025212113) (lf 123710025212113)) (lf 3440987)) (node (node (lf 2885984291) (lf 7527091331768779194412) (lf 2885984291) (lf 2885984291)) (node (lf 1663051) (lf 1044953869060997208) (lf 1663051) (lf 1663051)) (node (lf 2040041) (lf 8191291228506517274698) (lf 2040041) (lf 2040041)) (lf 1008889885857349643)))) (node (node (node (node (lf 286739) (lf 1116978478823964700) (lf 286739) (lf 286739)) (node (lf 1482917) (lf 9150503889449974857772) (lf 1482917) (lf 1482917)) (node (lf 121509793849541) (lf 7674512142180183867400) (lf 121509793849541) (lf 121509793849541)) (lf 15906480301)) (node (node (lf 112710479126669) (lf 954875280248963148) (lf 112710479126669) (lf 112710479126669)) (node (lf 4228243495) (lf 1008905279691817012) (lf 4228243495) (lf 4228243495)) (node (lf 990910679573102740) (lf 7010456379322219577356) (lf 990910679573102740) (lf 990910679573102740)) (lf 16577650871)) (node (node (lf 117108525670547) (lf 8264952076524132401176) (lf 117108525670547) (lf 117108525670547)) (node (lf 135802505322663) (lf 8486466149786613104704) (lf 135802505322663) (lf 135802505322663)) (node (lf 1794139) (lf 7305658332095684329492) (lf 1794139) (lf 1794139)) (lf 3309863)) (node (node (lf 10404368998033136959498) (lf 9150395794262824747036) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 1613893) (lf 119861129461846) (lf 1613893) (lf 1613893)) (node (lf 129757943185604) (lf 1044953867785797664) (lf 129757943185604) (lf 129757943185604)) (lf 3260783))) (node (node (node (lf 1335443) (lf 819754097288069172) (lf 1335443) (lf 1335443)) (node (lf 8486322024707295297670) (lf 9150666019036560490540) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 6375989323) (lf 882780298318970888) (lf 6375989323) (lf 6375989323)) (lf 62129856716849)) (node (node (lf 647199) (lf 14227767307) (lf 647199) (lf 647199)) (node (lf 11215908654132681342992) (lf 8855301946572114755638) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 118211661586583) (lf 7674584201973245181964) (lf 118211661586583) (lf 118211661586583)) (lf 1711434936395595836)) (node (node (lf 1237015) (lf 8486367048604578218008) (lf 1237015) (lf 1237015)) (node (lf 8120705077) (lf 1080969471202246720) (lf 8120705077) (lf 8120705077)) (node (lf 14832853149) (lf 8560226080294565445652) (lf 14832853149) (lf 14832853149)) (lf 3309887)) (node (node (lf 86321998758028) (lf 8486457122796149047324) (lf 86321998758028) (lf 86321998758028)) (node (lf 127008023044291) (lf 136354072559706) (lf 127008023044291) (lf 127008023044291)) (node (lf 131407277777063) (lf 8560226090190170095654) (lf 131407277777063) (lf 131407277777063)) (lf 3473785))) (node (node (node (lf 13221601413) (lf 1080962875944468532) (lf 13221601413) (lf 13221601413)) (node (lf 127555161325704) (lf 8486367063997741006900) (lf 127555161325704) (lf 127555161325704)) (node (lf 123159329734800) (lf 8560181037701221892104) (lf 123159329734800) (lf 123159329734800)) (lf 1085497268139327664)) (node (node (lf 3288604689) (lf 131948912394251) (lf 3288604689) (lf 3288604689)) (node (lf 132504104607889) (lf 8855401025763917086774) (lf 132504104607889) (lf 132504104607889)) (node (lf 6510288983) (lf 8560262104693537964044) (lf 6510288983) (lf 6510288983)) (lf 3162383)) (node (node (lf 1253401) (lf 9150548914451132366872) (lf 1253401) (lf 1253401)) (node (lf 4094074909) (lf 1008918473831350348) (lf 4094074909) (lf 4094074909)) (node (lf 15034212570) (lf 7305793441184017317910) (lf 15034212570) (lf 15034212570)) (lf 3490125)) (node (node (lf 35736342732825) (lf 7084360466799689891884) (lf 35736342732825) (lf 35736342732825)) (node (lf 7047094341) (lf 16643981418) (lf 7047094341) (lf 7047094341)) (node (lf 66528037642343) (lf 8191327254005001420868) (lf 66528037642343) (lf 66528037642343)) (lf 810731504870522904))) (node (node (node (lf 10268844169) (lf 1080963975456096310) (lf 10268844169) (lf 10268844169)) (node (lf 90673421238057828838834188) (lf 8855392017465150701620) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 14698569875) (lf 7010429357724455305228) (lf 14698569875) (lf 14698569875)) (lf 135255098540210)) (node (node (lf 12013707411) (lf 7526974227183351070744) (lf 12013707411) (lf 12013707411)) (node (lf 3557072917) (lf 136351656640566) (lf 3557072917) (lf 3557072917)) (node (lf 123709622509781) (lf 7674539170375017906196) (lf 123709622509781) (lf 123709622509781)) (lf 3244315)) (node (node (lf 5972893705) (lf 7084324429206577840156) (lf 5972893705) (lf 5972893705)) (node (lf 12953567408) (lf 117661971955796) (lf 12953567408) (lf 12953567408)) (node (lf 123709958095056) (lf 909811792090497050) (lf 123709958095056) (lf 123709958095056)) (lf 3162463)) (node (node (lf 12013838499) (lf 8855256905078282829868) (lf 12013838499) (lf 12013838499)) (node (lf 99740291233317385788735498) (lf 630578716770140168) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 109412288176133265261609034) (lf 8560289163674697580624) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 1116976279532273688)))) (node (node (node (node (lf 1106053) (lf 819749699509993516) (lf 1106053) (lf 1106053)) (node (lf 1368103) (lf 116559775957036) (lf 1368103) (lf 1368103)) (node (lf 121510062301325) (lf 5682272789415183171592) (lf 121510062301325) (lf 121510062301325)) (lf 62129856897071)) (node (node (lf 112711552835717) (lf 112159246598220) (lf 112711552835717) (lf 112711552835717)) (node (lf 11879702695) (lf 8855473082258443518004) (lf 11879702695) (lf 11879702695)) (node (lf 52232641372183) (lf 7674539165976971395084) (lf 52232641372183) (lf 52232641372183)) (lf 13872496543863466164312)) (node (node (lf 117108525703317) (lf 98966247473176) (lf 117108525703317) (lf 117108525703317)) (node (lf 1107989974220161190) (lf 117660629778496) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 12765696388194831515674) (lf 7453367392674450538516) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3457325)) (node (node (lf 14698111123) (lf 7896026204447548293148) (lf 14698111123) (lf 14698111123)) (node (lf 13758931139) (lf 126458199326806) (lf 13758931139) (lf 13758931139)) (node (lf 129757942939812) (lf 8560081973902582349860) (lf 129757942939812) (lf 129757942939812)) (lf 3375473))) (node (node (node (lf 1089541) (lf 954862086109429812) (lf 1089541) (lf 1089541)) (node (lf 11879637129) (lf 7527091336166825705524) (lf 11879637129) (lf 11879637129)) (node (lf 7449862223) (lf 1044909887320227848) (lf 7449862223) (lf 7449862223)) (lf 13577312605488510795824)) (node (node (lf 1187975) (lf 14362402902) (lf 1187975) (lf 1187975)) (node (lf 132503030849709) (lf 8265060179407863906358) (lf 132503030849709) (lf 132503030849709)) (node (lf 135804116066455) (lf 8560054939110678544396) (lf 135804116066455) (lf 135804116066455)) (lf 3195139)) (node (node (lf 84023517546404981246148614) (lf 105563317338136) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 12819259563) (lf 131954281152576) (lf 12819259563) (lf 12819259563)) (node (lf 14832804045) (lf 8781623037976501747732) (lf 14832804045) (lf 14832804045)) (lf 3211591)) (node (node (lf 120956816359564) (lf 9150548916650155622428) (lf 120956816359564) (lf 120956816359564)) (node (lf 1035945575395639430) (lf 1117015860944126048) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 131407143526567) (lf 7969849220534656024624) (lf 131407143526567) (lf 131407143526567)) (lf 3375485))) (node (node (node (lf 7231862348606289805445) (lf 12080734260) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 10994736874783047434250) (lf 105565196386356) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 5839167571) (lf 7969930263337716285448) (lf 5839167571) (lf 5839167571)) (lf 974931)) (node (node (lf 11879456909) (lf 868363) (lf 11879456909) (lf 11879456909)) (node (lf 1482931) (lf 119858981978166) (lf 1482931) (lf 1482931)) (node (lf 5973401625) (lf 7305586274501646270484) (lf 5973401625) (lf 5973401625)) (lf 3293455)) (node (node (lf 2214797335) (lf 119856968712216) (lf 2214797335) (lf 2214797335)) (node (lf 1432179870104207390) (lf 1035940071595622476) (lf 1432179870104207390) (lf 1432179870104207390)) (node (lf 53332690018385) (lf 7969885235038023893014) (lf 53332690018385) (lf 53332690018385)) (lf 3473749)) (node (node (lf 53330676293657) (lf 8043591158634331406380) (lf 53330676293657) (lf 53330676293657)) (node (lf 7046995977) (lf 891789700288266252) (lf 7046995977) (lf 7046995977)) (node (lf 16175145191) (lf 8191291226307494019142) (lf 16175145191) (lf 16175145191)) (lf 864774700667502616))) (node (node (node (lf 352267) (lf 12214255627) (lf 352267) (lf 352267)) (node (lf 792728653582860428) (lf 8265105214304626065460) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 12544308436063486623764) (lf 7674512144379207122956) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 2023543)) (node (node (lf 14161207443) (lf 8855139800492854706200) (lf 14161207443) (lf 14161207443)) (node (lf 12148162708) (lf 918839884214009920) (lf 12148162708) (lf 12148162708)) (node (lf 123709622509721) (lf 8781343814799604269076) (lf 123709622509721) (lf 123709622509721)) (lf 3440925)) (node (node (lf 119307280507017) (lf 8486276978811053899804) (lf 119307280507017) (lf 119307280507017)) (node (lf 1581232) (lf 9150593983432754987092) (lf 1581232) (lf 1581232)) (node (lf 7181492323) (lf 972874282441244704) (lf 7181492323) (lf 7181492323)) (lf 3375457)) (node (node (lf 15235080355) (lf 7822284272944942678060) (lf 15235080355) (lf 15235080355)) (node (lf 119860459298954) (lf 7969624018563054534664) (lf 119860459298954) (lf 119860459298954)) (lf 1941613) (lf 774704907143184412)))) (node (node (node (node (lf 1597573) (lf 963864887317676076) (lf 1597573) (lf 1597573)) (node (lf 88859811120685952352403462) (lf 1008900881645305900) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8707854109071898132620) (lf 7231799291609604079624) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 132507192058031)) (node (node (lf 7527046280383705464964) (lf 13690830859) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12819226795) (lf 12080463924) (lf 12819226795) (lf 12819226795)) (node (lf 119311441748119) (lf 792710503452639244) (lf 119311441748119) (lf 119311441748119)) (lf 16712122584)) (node (node (lf 117110136348821) (lf 819738702179123224) (lf 117110136348821) (lf 117110136348821)) (node (lf 9076653868811560468630) (lf 9150566950839874437184) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 999920078253867210) (lf 7674737328758622568468) (lf 999920078253867210) (lf 999920078253867210)) (lf 3260721)) (node (node (lf 18143888236557) (lf 9150404801462079504412) (lf 18143888236557) (lf 18143888236557)) (node (lf 13758931077) (lf 136353804124246) (lf 13758931077) (lf 13758931077)) (node (lf 57731273252903) (lf 7305766428382346068006) (lf 57731273252903) (lf 57731273252903)) (lf 3482023))) (node (node (node (lf 4630585349) (lf 963869282075574283) (lf 4630585349) (lf 4630585349)) (node (lf 15637815461) (lf 8855256909476329340980) (lf 15637815461) (lf 15637815461)) (node (lf 7583965261) (lf 7305793433487435923464) (lf 7583965261) (lf 7583965261)) (lf 132507191877809)) (node (node (lf 95667176423558) (lf 14630469643) (lf 95667176423558) (lf 95667176423558)) (node (lf 12953460909) (lf 9150503894947532996662) (lf 12953460909) (lf 12953460909)) (node (lf 9076770979996205891734) (lf 7453376395475658784780) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3514795)) (node (node (lf 118207768879251) (lf 9150503878454858579992) (lf 118207768879251) (lf 118207768879251)) (node (lf 12752142490) (lf 116561923440716) (lf 12752142490) (lf 12752142490)) (node (lf 1826911) (lf 891795194289324054) (lf 1826911) (lf 1826911)) (lf 3408201)) (node (node (lf 6375612447) (lf 123155772080156) (lf 6375612447) (lf 6375612447)) (node (lf 4765294601) (lf 136354475212896) (lf 4765294601) (lf 4765294601)) (node (lf 131407143297191) (lf 8781541996272953114686) (lf 131407143297191) (lf 131407143297191)) (lf 3473789))) (node (node (node (lf 581639) (lf 918834388602028086) (lf 581639) (lf 581639)) (node (lf 1417261) (lf 8486421107193269551156) (lf 1417261) (lf 1417261)) (node (lf 14430150867) (lf 8560289124092278980616) (lf 14430150867) (lf 14430150867)) (lf 679987)) (node (node (lf 14027202705) (lf 16107233392) (lf 14027202705) (lf 14027202705)) (node (lf 12282388643) (lf 9150593966940080570422) (lf 12282388643) (lf 12282388643)) (node (lf 53332287332377) (lf 8191029990041315360788) (lf 53332287332377) (lf 53332287332377)) (lf 3162391)) (node (node (lf 5972893719) (lf 9150620972045170425880) (lf 5972893719) (lf 5972893719)) (node (lf 12819292335) (lf 1117004865827848268) (lf 12819292335) (lf 12819292335)) (node (lf 1585320401457315920) (lf 8191291199919214952470) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3408215)) (node (node (lf 87046201075363972919787536) (lf 8855247897879028072492) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 7047159817) (lf 999913474338046032) (lf 7047159817) (lf 7047159817)) (node (lf 16175145191) (lf 8560262136579375169606) (lf 16175145191) (lf 16175145191)) (lf 963853892201398296))) (node (node (node (lf 1400971) (lf 981890281211904064) (lf 1400971) (lf 1400971)) (node (lf 1433647) (lf 117659824472116) (lf 1433647) (lf 1433647)) (node (lf 121510599237829) (lf 8781316788803793485836) (lf 121510599237829) (lf 121510599237829)) (lf 7986798679)) (node (node (lf 1220629) (lf 7895981166252251250712) (lf 1220629) (lf 1220629)) (node (lf 4228309031) (lf 7896161332227578953792) (lf 4228309031) (lf 4228309031)) (node (lf 136903762026649) (lf 855765297221861396) (lf 136903762026649) (lf 136903762026649)) (lf 3211553)) (node (node (lf 118757524684948) (lf 94568469331996) (lf 118757524684948) (lf 118757524684948)) (node (lf 13624713411) (lf 1080980466318524500) (lf 13624713411) (lf 13624713411)) (node (lf 15504007363) (lf 999906875724562464) (lf 15504007363) (lf 15504007363)) (lf 3514795)) (node (node (lf 1351717) (lf 864785693569187884) (lf 1351717) (lf 1351717)) (node (lf 44535388921869) (lf 666607513789169672) (lf 44535388921869) (lf 44535388921869)) (lf 7584194637) (lf 864776899690758172))))))
set_option maxRecDepth 524288 in
private def p27400 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1982682c0cb00b23412743c05d1d0d3a86074805b1d41398629c8e608a2b1a9c28a4e758d0e39d2727c07f1c9d3c7606e8452814701ec051409f80f6027a704c0651c110fd604083f4845f0194117425d80fe09721d9c0670765051603181448297018c0a5414d80c6053204ec07b0139026e03d809a814301ec050414980c605220a3c063028d381e03e8e06833301f40cc43b580ce0ed234dc6850d353c6e1c28e289c0301947004f19808603540384f17854e02fa389c71304a93b4630586b29a0b3b4403547178f3e1c5a653cca7033e067463a4ca7994e06846824f15850a033c1b482ae9d5b0bfc38547159d5a1c52789c02300620eca1dbc067076d3c46754872a9e1f153c2a88edf88ce1492397c7750e5d1c3e0668ede8e170a3c02e81c30e160d52379c6f30e1d3c361818e928e8f1cc43a34f0b854a02fa784c13d01f93c1e0248e1a9e0b0a8431446d58c56114a059c6d501653c0e06d80be9e03037c05f4eff857602fa385c70b0e553bf602c8e809df70b0405f4ef980ee3afa39bc6ed0e6d3b360328ecc9d9f3b3c0ef4ee586f63b9274cce9901653a1e1448e869def037c77a47b58e6e1d163da87449deb01fc14a80be87ef02041fb42c7858e02fa753c0b31d4e04d2779c065052e02fa778c4910aa53bbe1828e929ddb0c1475f4eeb818202fa774c5550a8d0fe6040802707f11b6636c80b29dcf01640aa81349dcb17b41f74ee386fe163a367c6cf01653b8605986cf0f661c641b682b29d133a2410d4edf82b63a4a76dc0591db53b76361871c9db700f40354ed982aa032c1418e929d5f0da41594e9380b23a943ba870f0432003c0028e929d4b016436386e71d5d3a66752821c8e5b1e443964e9581663a540ef46b79d521bba00ac01501663a6435b4ed7853618a276ac063094a051a39ec7310e791bce3ba86f28da31b440594ed38536191a768cec103b1145622e85410a29094e03b82529d9f3aa43804ecd8b660ed275ec07b01ae09cc75e4e318d5e1ea43dd87b88d7f1afc3ac47658f761d923d5c7ad0f551b5e36b80b28ea71eec3a947138e2638c4157470b8f4e1c2c74347b78f6e1aba765c63b0c493ad606a8eb49d931ecc3894ec78ad212fa762c1e90b42087a761c7a70e153b0638086c38f4e1b0a75fc05b01663a9c09d4e838e2a3ab415846cb8f6a1b2a70ace8305611e8e33086af1c2a1e8a3dec7bd0d5d3af6026809a9d771ed438a4ea59d4a1c2a758c05d1d613ae62f286489d6f083413c4eb580f6010c04d4eb380c602fa369c6d301651ce63d387389d6307a410d46e386f6125c1d646b982b63a0235ac05b019a056c05986cf0da61ad435c86c10dc63abe03580030265022e04582af0d963ab63da871a9d57020405f47218e4202ca754c7a70dc53a9e3718ea58f4e1b4a390c6d51c5a04ca35dc6bb0e413a8e0a989168dbf1ecc36f4e8f80b600f406581551d0301ac0598e810d811bc63c886f08e0f3a3c3834ea1838204ca038c06100e13a7e1b682ae9d3b1ecc38346ed8f6a1bb239ac7b30e693a6e05986ed1d331ed43684e9780ba0db410c81d90e0e1ecc37e4e959d021bf2372c6e50f221c32749c13300d63a4636f8e8f8f661b0236dc6ff0f6a1b6a746c08107f13a2e35d870e8f0f1eec3c34e898e1e02cc35d86d69d0f07a410c4e85855e3a0e05987191d031ecc3674e7f847e0dda73ec5e70d391e7631a86bd8d7a1e7273dc439083939e610782f49c97139c22185d51c9539de29b84869ceb13c434f41f583ea07dc33746bf8d7e1ec2739c2cb06ed39c603781829cdf050418d4e638cf2174c34b44998cfe0eac24c45638d5e158c73187b89cdb1a2434f4e6b83e200d2734c68709f21a7a733c1151ccb0b5c17b4e638f761de2730c1170361397e22f84f31cbb14e408b84889cb70b5c08d82f69cb314b43594e578dee1d563d687548dd71afc37545dd8bba3956342869c9ca71d443b1c7c50ec51a6e2ee869a9ca312643aec7510e471f143ae4683867e0d04171825c859f1eb439142bd859e0af405f408f811e06ca24dc68309a604c424d4e4f853a0972726c5370c160e6c20e4e4b8d2e157c724c7ab0f5a1dea723c58f0d62121a722c6730992115c23a4e43803600c41d141ef83de07b41a14e41867e0d0c03f81ed053e097271fc4b3095a03f271ec38507e538ee040838507f138e607581229c6f38dc62b83c3189538de7178c5b078e312271ac2b11c671c1c718c7b30e311ca63d987289c5f0f641e08c4e8763019c1d9868b076138b63c886e48b630ecc2d3c5a70b6219ba715c2d705e907c60f781f10cdd38a603383b09c4f0a6c05f4e258d0a1a823b7c7b30edd108e299842289830a6c31343f381020fca25dc4c10cca12ea711c20f0b2d388625e84bb0d16387a10ac08106fe085270fc06706fa0eca70ec0610765386e03080dd00e1085620683f28413085410480349c3314ec3594e178d4e0fa42fd85130d5e1d8c70ac7c50f6d384e35385fb07d217ca708c6af0e2e1e7c3df4e0f8c1e383629986b29c171a9c1f485169c1316fc7004e0781f606625bace0716ea132c5c84e0789a213745b54e0588c6119401a4e038c020ab431c4e0183e60a741174dff8d4e150422e85129bfb17fc2024dfb89aa139c5864df989aa139c56546978ce21a5a6fbc43f08862d4a6fac3ab07c1) (q (ReplayFast.packedGroup 6 0x12c04f4fa78b22163c02a8fa6a043180c0448e898f4a1d34205477f9d121dfa80fc6130aee17ba80ec4fd1f3d406e02780a2a0330aa431a501789fe1a7a80ac7490cb211da7fdc1031ff5404e29b8ed0a0231a042bb87a2a01f14bc0d94c87887e18ca641d00f190e0ff4641500f87fe10046a94e8f88823a3a806cfdd0ac1402e27a8fa0993b14cc64e500987d237fa803c66b05e932763038c9ca00b083413b50038a6213bc7c350018d5e1bec0d24c9d810201ec222841e991b01fc6468c9d033e068467d4c9d991a01ec03f8c6b033a32727ffc3e90a25137e26f8ffd88b211da7f7c08100fa14ac7f74ffb88ae133423b47258e4a1d6a7f7c4610a493dbe2f186a08b4b16943374d658f4a1af4319479d8f3a1e92672c2cb06e1323603d807f00fa32346b281a319c935a67b785f099431e9435e86369193204c2fe884a904723242fe8822991f323c7f78cff03423282647cc8f1ad13fe611e83769fef083c1254ff588a6107a76fc08100fa3b7a7f9c6b103653fc603d807d0a6a06ca42ecff110ba0cbc4184ff186520c9441946bf8d7e11da64bc1a3033a325a7bacf750f79339e7d18474991f339c0d18c8e9fdf06740cf8c6e9957068465547b58282117c2438e1f097d07e60fc81fb0cdd0fbe03b82810dad0dee216837b075a1ed41f74fed88620dec2d083ac9fd703a4753412d87ea3a34296812c9b9f0a3c0e586d29aff155c2a34d7d9afa155c2ae8d7e9afb373c2ad8d7c9fd319142284fe79fb602fc03e83429fcb0ffc1fe8c709fc71af43d7415d98f205746304fe180a204a27efc5bf045d06260e080e903113f763be87be9fb701fc14f80be9fb303940748c629d4f016c7534fd780aa00d27eac57f1fa71a34337471585020abc38a82529fa303cc0a64fcf89420ed27e6c2751f97035c04f4fc986b20b7419e4fc78a021a8a7e2c5311f5d3f0e22b84c708ed3f0673f86a29f7f0afc1bb4fbd8a621aca7ddc531090d3da63448f68825b119c2904127825a006c0934fb98cd2163a7dbc29f06c13ed623084869f670e141d94fb18c1a1aca7d7c57306ee3cd41b94fad8c0a193a7d5c7a50d7a18e27d4c0d9013d3e9e1bf83a29f4b178c3514fa38eb21efa7d0c6870d3d3e7e295846109113e7616b83429f371d4c23a4f9988c212327cbc39b091917ce2fe87b70f0a17ca7cac247054a18a27c9c68f09853e4634783189f1f0b2c3244f8d88be122a7c5c7a50f1617d27c4c6690b22163c02a838107453e1e22f84889f0b0e6c2ca4f838d1e050418c4f818a521aca7bfc57b0b1d3df63bc855e9ef706542904f798afa00d27bbc07500f23d8422c87671eeb1d5423b4f73842638aa7b8c52d1da13d2e2be8f4a9edf1e143db42c788c2147a15bc2b7058d3db630286b29ed7041c0d242c5858a0dda7b4c5e30d3938c671886969ecf07b412e47898f561e227b2c2bf06e13d8e22580be9ec3116428b4f5f80ba1cec39c8e8b0da63d76005821a9eb701e421886ce8cc31e0c3304f59809e0272211c3f71d1a0dfc21146c98dbe1b227abc28506d20d527aac28506d21b5c39783549ea714d40db4e078086027228dc51b1c0d3d4605c86249e9f0c040994f4d85a218f41254f4b8af600d27a4c4670a52152428f4e83828a053425281848b7709840f38e828b6b16d42dd866e87130e241c3866e9e8f0e0c1d14f4588be121a7a1c6630d393d0619788869e7f0bfc7434f3d86c63412321c6430d653cee287818e9e7314dc3594f3786c20b741a14f3585323c02799c0db00e13cc6075814c9e5f01541d14f2d80c63c5a795c59907653ca60a380311c513c9e1be8e289e4b0a0c2ce862d0c353c8e372821c9e4312cc1da41db9d82076a320c4b31c51105e32086b2835b03640d6841701393c7e1be84a11c513b9e1be83a29c6b0a0c2ce862d1c6a086a772c49702753b6615386269d8b0df41db4eaf81d60512741c2811d06095201dc03b1a093a6606c8415013d1c4e03b826103ce1c4a1c1c383070219ba74bc06b1d223a82747c7bf0efa157a744c74f0f7d38de22c839308e938be0238070863b3b0c7434315862a199c18e4dfd819e3a5a389c2810e25022e039808a8f8b017474447c380ba3a622d8c0670b611f0602280708f7706ec74747b9850a3aba3d9c0791dc91eb602f8ec48dc710bc37147a78b9a38da3cfc0671e011e560dd8ee68f2706ec76c479187b638ba035c05900d517ce35285f28beb1a942fa45f18d4a17c22f7c6a50bdd144e3538512831301d40c4421980ba086212ac07704a9062e03a818a831f01d40c743ad80be0eb20c6c0750319087e02e821e8437017410d421d80ba087209dc05b027504d602d8134826f016c09b413980b604e2099c05b02650fb603c83ec811b01cc046477f888237f2178c67505e111e6339847888ef19cc23b425780ee095a1f7c07907dd145e353851688eb19cc23a47618f5a1d823a4c7bb0f711cce3dd87488dbb1e9c36e46cf8f661b3a392c7330e491bee39986fa8efb1dfc3be476b8efe1daa3acc77f0eb11d3e3bf874e8e871dfc3a146f98efe1be23c5c79f0f151e0e3cf87828e9b1e7c3a647418f3e1d023c2c7c50f091e063e287808e631cc43ca47758eea1e4a393c7750e4d1dce3c887728e071e4438146af8f861aba3dfc7c10d5d1ee63dc86ae8f4b1efc35746618f4a) (ReplayFast.packedGroup 6 0x43961978b0091870cbc4614f8b8d4a3e2a871c4c50d4143860ea8fdca1bf110c31c50a188863eaa84cc1d711d533fe150864899fb33f41b28cfe9afb041c0ea8d089a1703b40954a3f83aa2cd2455ca53147e0ca4550486191560c9443049059a1234ac2ad8d328aaf24544838329120911ce150862483b713140ed85570aba35f42398d0a83b7076c6e585591af5425e33e8a42a0ef0ca452150738d4a2a7a81ec4572021076e2398d2d0ab2341a063c0cb03b5022e063808a9b9f01746e74d7f885235fa3dac4f30f693a7e0678e9e8e1f0a0c387501f887241da7f4c0e7212d3f7e1e590729ef7071481e4f4f81be3fa2708c1c71e9d1ee606787b88f6710b43d947ad851a1eb2371c05f0dc517ce29585f29be3400c85048d780824262467c5f9203d227e1528fde905713c46f841ad809606b2137c26f1056027a2efc5df07650e2e1fb83f507163dea415c01f07e9197632e8516904b0654290866d068509be05c825d00660fd2136c26d04de1814467426f90aa09b43028675113e20ac30686a50bee20943d2807900e601dc38b874d0f1609bc20485f503fe0e3c2ba85770b26176c466482b869a1834302882484db215446b889f0bee09b4306882a8be70654864426d8d4a19d403c8077069a17cc03c807300ee3844136862f0f4a1d34203489f8c16227a86ec2dd062d436e2f08e54a1b30c0c8694707843a1c1c03550d78cda0c6a798c14b1e62061286ac2a10c45434e0f28218a06f07a481b4d7380a204aa5bfca130c022dfa655c34f06a2278264ccc99195635ca868c5310911420e33f867b1791059e0b38bfaa0ef0f1484e47a7a0ee1e9a3c8d07718b61e4462e5077a10641da867c6e5027143360f2828f0431381e06a8e06a19714a4864c4610a41431e2c08034a18b249448b832512d5430e2d683b2a18307cc72750bf851e0bfc3e150bd82d2032c03550bb8a3a153a83dc53520f542e60f5822e8d6f1adc0c750b7809e026a85acc1102b63372266c4cd09a613645bb50b3809201c2823c5a1208d42c629d81b6a11f018c84783bf078a354a857c537091942b622c8474a15711542614f9b8f5211647cd50a983ca413a7eecfdd0ac9429e2b490a58a1e152a851c51d033115ae2b586b29933068c0ce8c98a143018c03384bb1f3e153a84fc1c9092e04d284ed09d07a20f5c6ec509d9b820f746e245cb838e172a84dc027002e14b423f83a2a133068c062808c863f1a3c18f509780820684084507d804e005c298907ca12b163c849c669091942460338061212230fc62483cf189d42468398c470772316a847c06300c2307c1dc8c24a0e70f0c839508d8046005c09584fd02451e4e182879283b705540ed806aa117182c22850898af2163a843c06700c619a433184c28e871d0c1f050858cda199c261508387920f141e58deca10307a43e24eb185123ac283fc4130c0a11423dac68f0f6941f629983a2a0f718243594c539d86086a5facc5308022fd283cc027002e182c1d15077a0ee0f6c1ee8ddea0ef37541ef8dd8a0e70ef462150718af216427f5c6690cc612fa3a1c7430f613e5e3a287088b970a3c77745c78b96198c2e34d6d8a6e3e1a649cc6503763182615cc2b1ada06846524c2b834606746494bff8dbe04ca44cc6b30c16181444c4bef88be14dc7cb4bed83823faa435c86b17fe2fa40cf8bfc90d721ac5f781a1185521ae0d1819d17d921a683988688eef1ddc2f3869d10d641c283ac6050b1d345622b84989813019c60483c507a23452604c06700c2302c1dc8c08a0d3018c0309068a0e7110c436507180ce018462f8de107ba313262fc3c50786317a837cc4d02b63562836c6870d39414608284789f43115c23a4df18d0e36b6033806308be12fa435c6870aa11dde3bb869f0eee37c405b86850d121a8c2f484531b5a41444354df19f42154260cc15f18311dde6f88776a0d3334c834816320d7055c5fd506980c6334c03090679832054c5ff4cd382d205940ad8cd2a0cb087c372813aa0c302dc22790631cb137c62a884a31cf91dde8308777016e37c42278f3920c702dc2298607089d37c603180611be141863bb814f0a0a1a1c34e80b720c2415a6f8cd5f02b631626d6c599017a02dc033806508a6189c6d68dd70b4237c23bbc5e70eed41862f18452a0a3019403190508eef1fcc27c84ff098a417c72a90610eee21aa830c4f90aa2418434e868511960eac45b506180ce01940318d59060636a282fc6890d391fe6297819503611f3e3fc87cea0bb14bc359505b8fd20eac3ef505980ca018c16a831aa0af018c0309057184a055c619505782d2056c6a0477790d2218c3bb8860a0ab019c03290538af217223bbc4570932157c3918776a0a336b41818d5e9eaf06f47ab504f85061f12786c15b1e194136334866d03f9412e2548177028d41260f290478522086a822c01f004e00b40198e05091523b647c88ed065e23aa821c0b90c5141061bf83f2a07f026c70c809ea07b14440c7503b838203a409d503988d20e3433750378512087a81ac1f304b940ce0e3813aa0630e341fa4803865e29ea3b4c78b0ed11f3e3e387db020e1f3a3fcd0310ff2041440150318206040441b502f8cf21a5a816c603080940ae22f90298d1e19ba813c5350add4096233851f1f66130a810c3512041408e35881b30362))) (q (q (ReplayFast.packedGroup 6 0x1e943a6839b071e441c8ed911923bd441e1cd838f0a72441c35991d70b0a2bf45a2918d06522b028ebc6a50cea1e943a6911987d210f4202510788ba476228bca0d23ae470c8d78517069a28c450e8a1108820fa47be8a1b1cbe0cc44814f7d8a823df46ff4517a3ae1a9433a87bd0f56145c5d69113174a441c5ae91ba8a2f1a9488c91db23be0fa428b91bd8cea1e943a6869305ce14e48de8441080e020c0db811723c30cc486251df968a397c8eec3311281476e35286750f6e1d8c2a0851508ba385c0c38325227a2b0288cc5392232123422a845f23b20cbc58b51d98cea15041978e1715f9475e29c84c509a213ac243848f08be045c4a851d5868e0d345025119822e4462506cbab236e19d4516834d0f7e1df43de87ab235e2d848e18bcd0882139c889855f0baa2f0c2a086970af22e648c691ac9417282c2fd85fd0bf22832047c4e9011d474e21e84e70abd46c68d885fd0bf228ba515ca2b0bf617f45074a2b9456180c5af51d18bfa17e44f751cf887a379a8e6c68d0452472e2bc85db0b89105e4ff860315ed06a630285391c9a108420b858f0b2e19a433581a91c8144ee5dc8a250bfa0d343528ba30cea14e489d8bbf1eda2ef48d78b550f4a0fa43c588cf21b62ed289dcbb9144a17f41a686a5174619d48e18bbd235e2d543d283e90f16233c5da832f16520c9489d8ae0a1bb0d6486e51238a7219a42be857b224612322fac3a1073214e422f85f509e23e1c08791cb0d0e00d4171866ea39715e41d951618b1e45842cb4517a27a3f240c382510a2d28862fc85fd1441472622f84f1090d471e89b8325065e2aaa8e2ce290b91470e29c8f6ca37f153c8df5147a28e28ca8e0c32513dd46fe2f991af07ed46f65768bd1173a0cac72f8968a3770c9456b51b9864a2b828d4c4ff235146de3538baa8bc3178471251b58d4e440231bc4410112101a1c5c2ad0c6d00962978025071546c65e586011455455e8d88bcc96bb1a348ab4a29887a4082505ca0b16ba180c51451b386b20dca8d8c6011459282e2ff8601141517d622f85f4a35f182c70c51ad8cfa2ba28d5c2051c0924c61988930a353045c24751a7869a27ea8d2cae106422ca22fac4f10be9468e58f832d12a9468629c86b2a33f0d344be519d822e142a8cdc347069a280a2c0c68d0b0219ba8ccc3610d0544de89b8b26a32f0ccc488519593b20d2452641a9835212328c9c343067e464614f825ca0ef41dc52b518f865e0c941988918a31b0b748154e318ce238c28c5c3d907a60f1c6e0518986462afa7e2c4fd1f89461e1928ab6a30b15f41028590a30718142bc85d70b1d460633c8b5aa2ff1a2c3374a35865628d28bec4c5091145ee16e86890cdd43be877825ca2f3181c70c517785ba0d128bac2c304f9273e22b8b8c92db273c4b68349130525be1a3834f069a25ba87acac121ea2d6a877c57d21dd45ce2ba858ea2e3295c1998916a2031164673474ba2021d2c20249eb864a27aa4f4c32513d144ee1ac8229227545be17487a2a2db0cbc594516b8206245a8b4d0a918d144fe3aa913f08f1459e16e8fc906b21a248608316a2cb1ebc3c185a2a2c719e451e4f798b2e16441cf8f7899cb0d646724ed39da6193a76bc5e50c9d209676b864e811f075c7ee40258a5a065441285210cda0cfc14f825d011e00947ed51618cd639028afc2dd0d1a0c6a8aec1ff0b21456e27c86870d4141b62f1906c9edf1a1c7b74ce78ce6339a8abcfc906b2455a884d10905e10af615e8376a2b311143234eff859a3bfa8abd0c121b945560ea81cf121d454e16782f0a2a30c94564464b8c22192a8a7c04d014545361978af0a297199c34e48258a5e20928a4c32513cd451e1978a04a28b179432351438bfa17ec4e85141811210224e7c3510696273a4fbc347069a27da89fc4c50d4544f616e8359067d44ee34690dca27302243df874f081144a62f2858e95530e8c2ca465d8cba29c48948b088cbb2aa432e513786422b7a89ac2c31d6d44ce33d8b169a1b0c8455f4cf799ee34340cf8c7ea26315e42eb859093270c944c94fa39f4611e2897c43d1fb944b616e8fd4a2570e141fa512986422b1a461c321133d22064618880a24f041c7bb5125866224b2891c10f0069448646787892225447e34b911d8cf619f45684f09922e0cac5214e49821a3c222b0c5611c921a5a4b1c96316613df63b28f7ca23740bc54d4929865e0cc44944aa9865e0c94554511986620cbc49b511786620cbc4995107865e2c827c5cb39065a25aa771c2bf04f9258e19689628cbb291c1948a388ca7441c52646518d1612e22fac6870971145e32e86510ca617d43b485168cbb1edc7c587630cb90e361c68ee283db07ec0f68590a22b0cbc59951138b9e40ba888c6690cc612e2887c5d50d2d443618c910b81e60662884c65f08ed441e1948a3aa20b0d3c1a389a6a207263c1a58a54a2031d541768476a113179c10685968bb3176484450ff88863f7287ec7870f3218ca87dc34f068e26a287cc107020a23ea87bc03505ca1e9e235866e8f231e9c3c84e5388b23d847298474960b199c19f4905865e2c120edc1db12093cc67988182a1eb0b4c80850f38c262df2878c3ab0b4543be0f68594a1db1a5c33d8a7ea14317e485050eb88862f32588c32f162143a64c8834b14ad439e338867314e1) (ReplayFast.packedGroup 6 0x2da426a8b7687f301f4015919285ef13245c9411f816e047a0dac4cf16d9052633e867915c9047e1fc84530839021e17b811f073614e42c28f6d089a0e642fa83f30742021c0a4845f1cbe13c44158687035228c43bd884f109620d43e88841088613a41f48de48293047c1cd85390b0a3db422685f507420e64043854d152a2a8c52884430eee210c5d48deb08f6120c0da8d2d146200bc2be917b02923a8c6af48438a72045c27f84890cca405a2c2c2f7023e17d42c2477b908a210c51845f58a7211840ca85f50a491616043811f0736470c552839907e61dec72f85390d6616148c68f088ef72a94226854d152a29445258a9d0886157c3bd87ab0baa43b2525c4e7099e29f2520c9d1069229124ebc9d70692292a2f8c5770c2617c2506c6a70d4a2a122f9c91514820c9c52a44d18cfa38c2251c487233a123208fc0870a72134423085f3032a121c246853f023e15448e484a30352464c33582dd105a283454a4b5d8b92170c1138624941b2a8c55288d991b2290a268c4d105ef0b5c08f82f689a3134450685392392021c54a8b5d175313a4267890c96bb2ea426880870a7247247b691af152a29443bb9073141628342a7844d16ba123408e8aa30886372c2af8bdf077a0f5c3bc8dd718b21d2471e8f1900e2036c6f38ccb1b72100413589d096bb1734334866d0b26390403e8b5c953b298c5438a9d07d2473a5d4c0870a7213448e48f6d235e2a54528854f089a179c55184431bdd2946545854114fd1346043853909a2117c72f848d023e2a94784845f05ba1a3c8c681a914a201f48c94a518a72117c246811d2246211e2a7908689d7295c1a489e289a314e452881171cb6294408b85391752021c5288117023e46bc55284d109d617344234e5b8cda2ea270bc0bd04b913ae33484eb0b26061c72044d189a2243c26c8a76908f2a9454a90ed0f521d9454f8a8b14ce402453f44eb94a219b4334866508aa021c8e1811f022e46bc54a8aa509a213ac87685cd0b26390403e8e172226211c5ae44eb9cb62a52268c4eb09a22432423d055108d294629c848f14a2142a5aec2052059294629c81b5235e1acc5288b5d036d396e3d48765153e2a2c28a8e0b14b12d761b9837706b63f3406b8017017d294629c91c3235e1234334866d1cc21acc0c38455091e13140da808716ba164c72d8aa520e61154505867114a21ea47be90eca05b08447024f7d8baa385e108884d235534162ea8a9096bb162417c8aa50b9a176c5ae4ba98a16121a5aed0730ce2446c3d4876514a22d748a18a618c062982528c7650e922d741a48a51148a382c5254b5d93ba274470589d696370cfc1a0807f12452aae03e807f068128c649180350322464a4a5c4ed09aa252a491c2e305ca00d20dac07d00f606d248fc91f06c6463c190832d1245247e8c7891f1561286e35386a51751259635386a51635247e191893492373a34210489d913a246c1968aaa91ab0a5412e489d86420c8c49644d3868e469a043c539010e11842f981950a7e14942a884911cbe17d48e48487091a128c087811d0352464c33582dd105a134c44e91d912d5227623e83e71fde228401a83f1113a1a9446a834d146227cc46cc67d1c9523568de91dc91430c9443a489d864a0cc448f482d8c0a44a22fac39b0a2f0dfc1fa40878a9e021a269c95d06622efa0d4c2e30afa19ba043d1bf010e11f424d839b0351126e24d85fb0bfa284224dca2d0c062d8223ed1570bfa17e45184087a27619d429c808709a60e3c1cd83990742126c4608bab143a2d2c5d788bd0bea1a941a68f6d087a2e3c2268e89099e020c0db810f022e11f4241803512ae051c2be8d5d22f604c456b449b8cea126c28b889d069a20a4519882d0bea133c50d489d8d4e0e6c1c787a50e9a2594267889c8a2f236446a8bcf0bea133c5cc449b873619d424d834d105228b45198a11105a0fa42fa843d16b9126e353839b071e1e943df874d0efa145c24d8965113b44641cd88a1113a17d45a2496596ce28cc1f4843d2059126e24d8d048a2f0e6c46c88d5179e2d842fa843d0a2d134e0438539235e25945a58baf23923db45c78bad088228344ab84d317561a9433a8a1d069a3f740eb8b2122ce0c8c56b4a0d8a7246a24b2c6750a7228342628487091e117c08b89651c2e0d3450d84d31205385e262848708be115470b84e912a1385e2a084d31c2e25024b2cb9909a62592506c539238628341a68a2d146628c450891c908820fa45aecf7d143528368e186a70cea14e43d287bf0f161df450691d70936441c1f48b5d23922e7446790db172d2d765e88b9f119e397c5e4896b16ba47661918aee89371a9c3db87630f7a1d8429c85411bfe117428a83e9030e44f40d88ac1022e126c4a051d78d4e19d43d2878b0a72341488383e923ae472458b8a1b173a0ab422088cf1f562e5c2e68e54a3af2f4459c8b9f0882397c7ee81d712d5441e5b391c91689341635387b70ec614e42a08dff0a2a40341f4818715fa06c40eb8117128128365e78bcd16c247242208517973215042af4087a37e283428b839b09ce470c2268087069a28c450e8a1108820fa46f2848305da349a043c4e707360e3c352867503361e943df87410e9a1af43be9107143a2d2c5d6843d0baa3f74205855f1c060f940df808706623412883c6750d4a)) (q (ReplayFast.packedGroup 6 0x11565be8b0b142e279c5c343f98c96105c341826f08fa0b741fc811f071e02543058ba90cea021c29d8b73117a2f7c22a453b8f2e27ac8da411f812a14ec305811f17be163a4f5c68921c51e5e5be8b870ba227aa22ac6890b1e45ec1c7845521c6339a325c68304de39541378f6d0a76105c0438f690936192c0c3879716420c8456b47978cea2ea43df876b0f2e116470590f48f2f2b241908b0a882f1a0c263826f082e07be72a826e8043182c8b081ef072e008220bc4170cea11f45d487490f322f345e185d10f2d279e2e88a3a882f021c7b6853b1ed22a3c20b832113cd2a3e5d48b8316c22eac1c984db22012a1659f8b7316fa2e1c541c3e9119d29ae57e8e0b164129865b28e0b175927ae4f58a1694b70d0c7db833e9477110c70149eb8d4a1d243cc8b7d16162e1c30982ad0c691e5e51690eb1666380c5e644c78cea09bc04384c722ce46bc5048b791772289457086a5069a0b4c2f3869d0d0e1a145ca903d17691e063c08796898f131c33a826f010e134c8d78a0916522d545dc8a250d4a1d243258799177a27ac19088d915c127ae2e68905887e380a46cc5f505ba210e72091931abe164a341c5e704dd192e30285e3229636e2010c0bd06c200820f7c53b0c1645841cf884303dd131e0438195174246bc5048bb916f2131c1a68a24898f061c33a87bf0ed62d547058ba284df0c7c55284c7011e06548d7864b063e14bc012853f04de44f446c8aa284df1acc0d9902300f602e43418f3704de3c3a263ca95063f023c18f91af032a14bc0d881b30096027c06b8376863f19d418f919b120a46bc047864b004a14bc3598195098e408c05a80b9233127a63528bce898f021c5c481950a7e28ac29782dd232606c407f8bd116ce11044eb84c7173e119c34781a893af157c3bc87532029241618f8bbe8c9714bc7b645238726391218fc087011e009429f91af063e45b426e864b141647541978b3315fa2cdc1c986a51bce392a012c1950a5e0094291464b832a17d4297864a8e971a943a4431f8cea06542fa852f010e0c7c4fb874b0c96241435287a50d7a453450b8b0b170e10f42ea8e028c9718142f2864a8e97021c872464b9f4e3e2429244df820a137a204c5790b25099e3029130835718142cb408f8e9646bc043808f04ce292c0d58a8b12aa299c12dc45904b6275a0d5c74b0355099e4aa8a4b14ba28ec5498a6b1502276454783930cfa0fa48da90ad232a1d5c3ac874d0f161ec420284090d2e10e41338d051c260b2c302864a8e97023c8d7874a93bb11641f484db13af0e4c21e8475080a1d343ab474b810e275c4ee89eb069a28cc1a689e909ba0d34356845914b628b41c9843d07d21d2a52dc34d229127ae4f58a2b175e2d9c509c4db072646d24f5c9eb064a279e4f386030bf627b24f3cabb0bfa279a4f5c32515ae137419291b507262b024eec08713ae28244ee834d13d6288a4eecbbf17522a1433a87bf0eb20c9455b8e3715a5275e8a88b88863f0c7c30185fb14250c7e59d85fd140d023e043808f149646bc0d590e713ba0c7c8d989d6863f439c4ee8a5b0ece0c7c0c3913d09d5296e87389dd0eaa42b48d98393148127764aa8a0d05ba1efc3a487590ed61ea452d89dd1511296e4aa8459063e46d423b8187071e03fc2fa8e410b2a1ac40d849dd94b60e4c7318ce7169e2a0a4aad14314c2277218fcf6114ce096e1f48a9e8357021c539408fa35e06ac8d980871712286c515867505ba466c3df8759177e38f4860808f23260074019825b074643bc3588baf08b206c407f84db08ed023e50d87bf0ed61d6416e81870676385c5a48b1f087a0e4c0478e4512aa2e340a0831e9c7b28ac33a8a1b0f7e1dac16e8343030e2ebc70bcf6116ce0fa45e741aba36606aa705c4591c15357e00e803307452e8635386a517412c660248248835719d416e91af010e2ea40d585f71abe47541978b2909ba2c641c98afc9633339c58c8b4f88aa076a440c393230106ae8d781ab071e22048ea832f169d2c663a491b50f52398c58c4b4f89362d3c59084dd2369379e32b8ce69b7317d4720859083b715e47e941aba35e06ac4408db90b9a076a6dcc8471bce15e4108859497531a948db4b4f974636e427091b494132d3c2fd85fd14112d3e5a78603143d22060438d5e908f17940edc2110b2d06ae16e83f9235e021c5d4844d0d66357c70b857d0af617d44238a3103561534281806100c622040ed817d020a0cbc3ea4e178b1e17342ed8de79416475419789650cea1d243d48b2909ba40bc5964db987262d526afc32f16152f7e2be857b14612ea616e83f9105a198c2be857b1462018c032831a83df17d4305858f0b220e5c0f78a3096ff17547184b69a33629541a489e089c7138c4224b1b96fe17e42fe8a14960318047184adf8afa08142ca40958a76182c00f8095073e246a561c4e716f12a7626d8ade950b0c9426e884a908f065403e857d0af6211c51845f58cd615f48c942e389ce2c02010c33f0682008417185f49497292c54984db14e1292e27384e114d5212e2708ac2908b256c26d89468aaf247c2ab484380f6020405a8ff485ef115c673402180fa008458d41b585ee136c27381b483db07b42fa458592460cf2266c2f709b6139c4a384cd16d90bde2c284e105ed1dee0d88fd102fd17d670b8a308b0b) (ReplayFast.packedGroup 6 0x1e8e15c836e8c8f209432342e98f7a1d5423b8ce705d20e3c8b987a296bf44a45e585ff16bd44a62fc85fb16c5448e1078e5aa23701ec0408420a233050c1d984bea20f1a341148143063539be7098e6ea2030cbc42b50f5827a0c6a878c85d11cd43be332866701f94156302839f108d222e8bc888aa013248c01a810b032211ac82a488b8c0a17946db820d058644c480447f18fe2222c19688508fa30ccc19787d0a1d71a3411491c481ab035404f502d8af60e642c74db78c0a2ada6bccb9f09922e226a9d02d1611247e6a98db706da35e2329d1c70ca517ce2cb85910af60e8a2abc5f3123e155a873c049049e092c14b82cd002e006405f50e58c0a0e8442350e396e20dd2863c66b0cc60c6285ac57d040a08840fe48858ba62212804ca8f2011064e29781928b7b16f43374027802e009c1d14fe1844a18a2773c5e50c0a44c42bc8229153a08447734a9d8d1a1722425c84b15393b7e0db81b301da3f820c9cedf032600d2843c44f0c992aa62be8aa8a0ef02dc2275055827e03f281ec2dd0f390cf6347833c9717420c5c5502d89922c525a4c4e116911b6e36d8108a03b045c80e50298ba62a6a7d3c3ab173d36ce1cc84630919365630185fd15ed1e9e34587a69b2301f403f83429553181455440578226015a65cc603225d32d60408fa6996332c46d98cb904ca3652658ccb104c209a465a4cb19962098c6c850179c2640562339028a0133cdc8218648a00f410c79b4ff580aa163a7e9d0b502ca054c6134fb781e605127d3c37f00693e2e5c48f8b177d2aa600e803315513e6e07281349f172f3c5b389dd175d3df633485949097139c4254df58cea439a5b8c2a70c512c866fa8b20832714bc237819314270fd429249cf9426273c5b84f37889e193a751c68d1c2619ba16dc37d05b5252e273894a9d330c6c73dc0f70cdd37866f08c5f1bdd39be34787a69cb7401c2c842db85b20b6c01a4e1385be384a722c04f1d3138f6255849f0cdd385e09f817a9c270b8401a4b7783ae211621e856489c7138c42284e916ed27762fd89dc9c07231445e8541116d292e347846b05c219ba171ca4b065e0b8a6e3cdc7158713845614df595fa0e4c5854ac782820c52542cdf5158e2a126fac93716720cc452b4ac7865e45c254eca9d158d0b8e1718b0909b62c9a171c4e105c5371e5c484db177d36e60a4869696432ce45968b0b16423e6c7314d77887e37d26a9c36506ce35da6a7c9571a1b15044a84cbd80a60e8c09482d507053286559833312492f7e21e8b64974f03bc078866e93af19cc4eb4ba18a5e147a5b9c43d16e52e362708a72971719e45cb4b738726136c6e4484390862c2a5adc8a110a50d6e1ad80be969f135453d4b4b89aa2c5a46cc8d913a92d2626a8afe9677354c60f83c51a9d2cce34b832f22652c7e33d8b9c946b19f457645578d26155c1998a34957706542924ab780422a3e29a86b2951302e41b04a859f162a92541c24d1c5e091a535c45908ae2e2a530c29906c1296e1978aa294771a945c14a318c2643c2516cb0b14e60c845644a1d865a29c234fc5010d3d284e22c845d16d9111e22380be94230cb44ad49f98d1619bc2bf90c693d7065419f49e789aa29da4a9c333121d236619789f88be7247c2f9487da3462a22432d077064a0cbc55944eba3aa13aa421c32f14e51e865528b3906422bba3b4c76915f51e763478e6e8f2f44dc54947699a1a2992341c4f10d41134e26991948c970c8c4a945f5830e06c229dc11709fe1222263c6a70d4a2e9a24dc7690bdd115603380be84df0fa4202425b87120eda0f7c54f0979021e1c98dc91b8e0ffc65e4025887e1012010d1af04b60084043802504de06542fa852f0aa21a1c73484670cde149417281ee84b700840ca825a882f0f9c73d43f98cf2232a1c5cfe30c71023e156834919410086010808f05af0b5c73c433d88d219ba010c5e700410c7e156879c84b70b5c7208e2a8043008404391af063e2a545338955151629cc26d825a863f399c0f6c69d0d461a1c2824021810e0b9c18f8683235e00840ca81ec83df0fd400f812903610086010834d145a00840f7808705ce131c1a68a170d5a27741a68a1c804307bc04382e7098e00848d78b831756126c5094021810e0b9c18f91af0d0607b417380211ce6061c33a8ba9010e0b9c18f91af03de17ec3db87850d060cf472a8a84867b19d42fd87b70ec61ef47058755072644fc7228105171e39a44ab41ef810e0b9c18f8683235e2d8472a91af03dd07b68a581ec83df2ea482f849b03de0d3450841ef967e2d2c33a845921e9047e3be87a0804309bc3418021032a047c8a58a5a823f417c1374021a3aa1a0c0f78020812b0c8459040218c96105c5d48683098e19d4043802114161d243db87990f0a0254542811f1416116419e8b2d06422b9219ec6750f6e1e141c582d306790e2e3db878520220cf65768a83158107b62fa8842812b021c46c81870129047e5a58bad174a287459084410c260e2a04acba914161d243cc8095175a2e9450e89e7164102565d48a0b0f7e1dac3a487990f2e29845358e0b16b6279c50840218c961a0c26383f9010e2ea404a802108fa01f408f838f08aa0e5c0c881ed12462194190887c83db182c04a81ed067a0d8405e8a31040a3de222ac6750e921e6422a84db2369)))) (q (q (ReplayFast.packedGroup 6 0x3a48f790030a62078438086ff0dba1b2c0848fe9011a038c1fd816108f606340a38c170332145c28f418d8ad23b546128c1707fe428c61141618a6215cc2b6851b180a305a074c55506c60314063804123d2058476081e0818f1b6c8f7900323d214c406380e90ade15cc78f8039031a05a479e418d837206ec8f291d723d6336a0c4cd2f078a3492074c6db200647bc0c480e917f506268eb913d029503a636d91e923de031c0418f5301d206241cd88ee8313020c7a987cb0f8e303c21f82bd11ed03a6097906a818f1b6c8f780831ea6400c8f4855501d2061c8eb851b0ad2031c8fe818917f6304c24b91e711e1062601c80c506c6077438086c32179031e8eb8f271816335c01c81bb018d03a68018f27018a1b6c8f780831ea647a41b1855517fa06e40ee86ff0dda03a460581892196348c10a88f31a390626602818919ad03a61b180c523d2155436d900323de2ff40dc81dd0dfe1bb40418f5301d206342b48c05182106368658c13042a3034288818c81d303a41b180c523d2155436d900323de2ff40dc81dd0dfe1bb40418f531376432c10a8189180247fc603814701c6062a600ccdf11e633624ddd0030ad23e7c2a940e986c603148f485550db6400c8f78bfd0372077437f86ed01063d4c4dd80e9180215a460883c903123372608cc1117f6056424a88f081d33344074818b0a1e0854603856919c230441e38c1499c30f241e58d3499a32fec1e58ce0937747a436d900323de2ff40418f53180a432c60082151376301e60383cb182614446064c079a7214446944c05a00614c42b4848908ca051a600c363018a47a42aa81b903ba1c0436186db180233446094c0180be0d8c06281b903ba1bf403984330d9e33cc6038285051e301411c8c0099e70d8c06281b903ba1c043618cd1807242f2479c51102d223ca5fecf2701063d4c5fe8ceb07920f2c6788cf50ad233cc66891ff06e533468ef8cd1092e23c28ffc14b028e0c3418483110b063a628fec1bf0376337a8fdc40d0a2d47e628781988a3714c428d4edd9dba0aba8f4c53123d247de8fa83768a3715b428d84889d833b0403551f58d66104c32151f38e06077a321c64323e3037c22851ef89fa06128f6c0f7029947ae1e28cd6a3d314c42b984fd090613ec27786db1cca0dcc0cf81a323ce0d6486251e782d241ac8eb8bfca3cb33ac67783c517f9478e0b1906aa3bf33440aa8bfca0d7334c83551dd861a0dba8eccec320911c560f382610e2942ce6368c670e2631aa0a8c0e502a11b6e85980db06ed05460dd81510346010436d81de9d9f06ec76781329d0b01dc14082611d0942ce29890b309fa15cc1cd91d8a3b70a0415951d99ce61142848c3032121475e07981469c73011471c51d585de058c0d188eaa39f011409451c9870a0eda8e3c00d1347004c3e241d79346075c0ea88f0934724ac0e889a2a387470c594893703a226a28e1d1c3137e073c4ae51c383ae075447d51a7a34e149428b85929d73181475c51998af246628dfcf1904892a9e8df8aa7065e28da8dfc329064a29128dec141030546de8d48e130f39452e107914b05e946ae11380bea35315fc1d785c8a34f19a48188524a34719b433384bca33b199c17a466187fa18ca2d1c6610b450ba622b82e8a3371a1c73e47438e861a5a75cc2cb1d7146662ed85909f2b0b2c13385e51f2a192287ed0db0bce417c70082468bdf43f42f7519580aa32d28c7c5b31c3d45ce06e8061017d458603f829d017d455e07990a29dcb072477250dd81ba15a422750c98a564322701c7530e7d21663038f388fab1f54191832d10b11f563e983210fa921d67018da710a60194031832f064a21d48b9885890eb0c9403290dd10e9380e70188b51b4e39f2830c32310c5380e8ab88c522c2380c4718853064621d482f85e920c2237c8bcc44320ad45868b09157029e1ddc2855157a2ae1fcc8b0917901fe369c4628023002e380c471885309fe22b40958fc30a5e1d5c35e918f10ea0c84446869d0d6617a42e683770bee237c15490dea31f01940319172a2f345c43f9517385ba0c6a8b8c06300c205ea3bfc5ff0efd4586429909b0fe60cc419188e31cda21d26d3cda722c222341978852a2db1484293852d07e945864298da700ca018c192887506b20c528a1c0ff02f5426e03180610305369e6d38852a1230c046cf4da79b4e238c8a1877722c21a64701806700c2426c359906320f2424484e901f1fbe459e1df8dcca137198c358909b0b1d4586344887500c20c8c79887f29b4f450c6d351578eee238a6d3c8e3118a019c03280630d121a1443a832311961fcc45b83ab099e13fc6d383031aad453629586b2a2871a1c8a188e2a293041c23c514390a61a3c45050598d1e416289fc06500c644ee3358663063544de295851ea2630b5473c51058bce417a35fc6bf0d2d43ee30690930b2943a687d90e8a2074414881470f86061c3a7cdc1511f352aee343913092df14bc55d453b8a7214ea423c605108d25b64b7896ca11318348444f858c163e127dac52b1f691a7e344869ea0231a94808472180b61c827aac1bd1ea93d3614d8f4c9bfb0a0c6fe50cd85fe43327cdc1bb1f3544ce38686c500d6001410d4bed80ea2fb2735c0471cd544c627a86a0a25f014c1d151298c0a17942c850d189fa43425e5c4fd0ad9) (q (ReplayFast.packedGroup 6 0x3192063c0c702960514252801b18f20f041e48c771c362fa2063c07500c61e345f4817718f231941e083c7037231dc63e80dd0482090c7ed8c67047631b4635826118d20a0c0678e9f1d62031c38c478d87920f1463c8c770ee3129430dc5690aa1177e213843518ee31fc78b903108923d4212ac1e904aa411c639425583d20a441208c6704c2086c2cc8fb318ea17b412a8ebb0e363a7c63241cb852610ac71483b3092212cc254859918f631e40e5861d1afe1dcc3c7454598fe38a470e8491096612a42cc8c7b18f210dc2a28c6f0526072c30e878f0ee6151c2ac8c648a8b31fc71484b318f610dc2548c791c3a166424880dd00c63f6c635828d0bbe143c30d85b318d207a463281bf0ab2151462987708c3731fc06e80631fb631ac1468e29096631ec21b84a918f238742cc8c7d003202fc1518c6903d2086c38887310c3617b463a912b081a0f4c63845df98fe03740318fdb18d60a3471484b318f610dc70e85990bbe31f400c80bf05460a646348c6d03d23a3410d8c750e2217b43988f248bbf31fc06e80631fb631ac1468e29096631ec21b8e1d0b3216cc1208c6918ce38ec63a85ed0c3647643c643798b420de421a83ac8b57124425985df18f6114c21b81cb1dd116962d585a4908b211462283c51b9121161dc83bf18ad138e27184e109da139c4a144b1908a12c4198832d15f512c6522833314c912b625684b103e9219e4338c3502b6350a433c16f1831217685c824e90af1f5c4a4484f8b7e0ed2424c16902b634f2422c93f12120cbc49348419fca346241dc83b1a4e100463b483b88060ff463a483582aa04e2411c1bb092a04e240dc1410a052036029812a86970d2c870480b91ea26bc082898a8faf43e48b589908e2f334c8f190668bd70f141dc8c468a330f3c6ea440f881e1464820427198b20f2c6eb4019901a34d44228c2b0032174c4118267041e232440d85fd1e81006640686050b9a448c4068c2b1116211469a85eb12da00644398c9d04e2460c1c7883b09c2139c452427184e230ac2e9832f1091006600c8c2b108a217223dc45f22fd006601685cd003211ec2bc918d21d511ee6158845220209c64428c2a8033203444580bb016a00b401480190b9a0e8c09591830c5209c43eb908684e3203430285cd003200b41d19183076617cc0ff85eb0d4e30ac422888b1a6a25b433887a50e2e0aa4118884104e21a5405d86290bd630ac040883b106a1004044847b101520d641a832f10f120ee8da88a910752116739880c90670e3c8da480d90661cdc61585d5109e222403e913d101920ce61587370baa0cbc42745eb8e6e17aa3fdc1d5108917ae03d8029003201f42f588330256403c3fd48419856204c40dc32f103520ce7f787fb908230ac192886700fe0cbc7e4887e8fef1fec1a787f68ff71fec1a88812901b0c9443747ff888215920d3c34d0112041c0d345eb9182203442b8e7300f601f40d78fef185620cc3ff888710f63234601834f020e17ac2f68cf70d2a221c3528fef10f630ac33888d119da460a468c0bb0c5122a6197887a8997115c2658476901b3fbc03d807d035e02ec64c884f11a220344548c8d194e300a676c38f1f45329e2f681070c4a33da64cc5d5185521ce3058872992b18147de41e199320782601c08100f601f46538c031ade068c64a4c03810201ec03e8ca719d91fde1a687f690e714dc1cd911a90670cbc61547d78c0a327405d802d00321924314857923060e8c80190ea8fa31f443eb83311065144e191887289370fa42fd849b0a251f2e03d807d035e01fc3e58c029ba70b0c3244dab8c1e38626d1c6670cd6170a603c2bf180d34d61618d349ad708a41264d678112102a6a7c37719f70afc0104cd58b9a0f2c84e47cb80fe323467d8cd502aa1f2a64fcc9f0342359a69cc6051f2931462cf8c509937068464d4c2b80fe01f42e683430cce1a74473418d9856063269ac07b00fe4012694c5510a52149268ec2dd1b2133e622f84ef097d1cde03f807d1f391b8e37187371ef533d60ab8c3099e7182c7bc4cf18c16163a675c5370736424c7c24ce38d4a17ec3a44cdf84f6027606b809c840f15f41038f8499bb14742a54cd9832a44f2668c24306ed328e360806a992310547ac4b0d94ee0cbc58649b1936204144c74c8b857608941264c279a9e2572330c6130cc2233a611c2c104f9305e21f8faa9827128478d4ba7974e00d2608c2590685303602580a2925b0cbc4964c07841a183413e4c05841a18342c84c018a6e0e6c2434bfd9cde00d25fdc605228928c62e88a3095633b7476d49bb88c20b740cb8e4891ef117c06ac68f028212fa021c04301a923ce0268fa891e3400c29884ef11df014c24347c79f42115c72847a38282060231ec63d21a91c7e305859681e303b407885208dff14e424646dd8346067464546db85fe2ac2365c28f0439146e11482468a2f19cc3a4447b88f6368c2cd8daa88f7167c2ce8dd287530ea40d0819d19450ea664881a31ad506360c68c7282c3058463442bd81ba38a401680bf06ba1e8a0f0cc7919e2067c684418d9a06067c675416199c6067c67c4151854e1892084c7030e3d03a60ab816902da309a063c05f07521b3a062c02f024501060208531090647dc2b94041818e058c06286db23d2020c7a980c7008211c42aa836302a2) (ReplayFast.packedGroup 6 0x31ec6098c7484bf0c0463741cb97d231bc1b482850196072c6338ab104be098481a8c6a8a8b18b415941cb825e31bc1188c6d06de05ec1b48301123103360338019017e3f6c13f82a3053231ac6348c6d03d2072c10d80cd0e221cc41eb83dd1e4a31c463b85ed18ea151410a428b851a31fc1408c6d1dee0a2a78ac5af1e2940ee11c8c6c9e2b0a9431141f78476393a0ecc1f718ee017c63281bb02ae109c06889e518d20c041b381d91e2a1b9c39783569e2b31940dd805f026600247ec80b300fa0a1463680db1de5076663280d102ae06ec7168703027204cc0ec849701c63f640cd8c7b214631d44378e4f878631f24f2c30103ca0a3c10c870d1d8638b4369861b801204ca0fbc30118ca055c0dd81f718d2079414782190e1a38b409c8491092e186a0fbc0dd060231941b38353025e40ec6388237047631b41b78f15208207dc86389e504c2393c6354f15850a0c041b381bb04be3c5438c872906a941060ff907f0b2140ee11d83bd18f940c61808c60a01f31f400c80bea00b006415180be9e473c8c09c4e339f6631d230ec3d707660df463843ef80c201fc15080be839700642ce8f1718fd034e63f862f0856034c2cc827f0922072c630805b038e087c634829d18d618741f7421f838e016c182800b0da63afc761800f043d002e004800b20c90ac631780d304fe0a8c14f8c6918d625246338eb11c660ac20e5c3af03953fa603b81e9209d3f9613f8297053231a463781e9060a35b610f86e520751a6e63f80b9085610d421b843118ee31cc63d8c75094231e4250912b1c7635b42a484530d36371a7ebc3db17d13e76315862f08a631da7cac1bb037a31841868c6e9def01dc2df8c7300be16bc63e80c1017202d477b8be901ba3b0463b8c6518da109c318828104c238540df8c7b1a860f0463c4ef78b7e3bda7bcc30d029a39ee07a8e7a8f77079c144821a8517036c5f4803d18ca037c63b80c1017206ec0aa8f7918d20a2c21284271f2a31d4639822f23920bf4248806b1d2220d2145c0c101b62fa46328f7918d205540dd803d00ee02e47e48c731f3a08bc17e806b0f761b0414586df18de04e4183830f0922096a7e4c0db17d2037c7dec3c518ed3e7601983b29f2b1094213842918ea31cc63d84ad23913de60dd82891e193d660a78155028a3182129c28104c2094a653c491092e329a7a0d0431e2d3cf636f8f0305fa0c34630815b02713c0e7048e011def31cc2d78eef879631f2694cd290aa53ba67868c689dab12441488edd1daa167463e824121b2319a76ec70d1c5a0c0c09c4ed585220c0c10e4ecb801e086a760c0611e0530d617e830d186a3182737cf5322ad39ae1e283c918ee15a463c4d6f9ade31f2728c0df0e1631da724c1bd050a1b3a70ec14f01823b6c6b74dfd80ee0a2c36947078b5e188a188c311030a0c445f481410e0e31dc2138c731baf3c9c385c3d118e11c1e1888be9015202c40a0814f071231cc219861b8c3631ea1c4c2fd1e4e0ed47148c710b321a341c4803f06161c1c634431182ee0c422f0c283051231b477b8c6a862305043858c770bc231bc18483111aa631cc21a893f927e0a9c63f4d53871238a2385c141084e10946398f1b18e917862f080dd030917860c28c65028204f4031814f05fa02bc63c8367057a31cc2168433086a31d463d8c7f010202fc15282a1053631a46358c6d03d237f4385819b2146318a15ec2bd1c523c9c1da9045169217846a94d7f87063f5a69ac0651db601ac633803703d600fc01a838318e121be02f842500f203441e08d3518f231ec1218c6d1a7a350c36986cf1d8621ba6b7c58b18cd350e0dd81b918c2318c0bb84a523ad33de63c81771da921be21280790482319c67b8c7310de319267bcfcf0b3216cc8b4486f8482319c21280790e3234f411d886f18d231fc1b690cd19ee42a269ac079078631f41218c6d1a7a3194068842700be06fc36b86cf1d1634d269ec283191934d663281bf00f20f0c63e824318da03442138719048208ec4378c6718d231fc0f2836d219a0a0c8278cf7856631bc2cc862b1db133b61b681de99a731840bb8c78994f05346304823904631a465183c917d1328e11d8c9d878e31f2411c15f05060c0c869870d1c5a208c632473b86f2168439d8e8b209132661218c6c991b08ec634486f90de1dd2158c2610561314e1de8c70986b055c7504c2b80ee42023b8c1bf037631ec3b88c60983305a44d782ff18de234436787c50d82001485e4c0380ee2bee7ed8c6a935f08743e18e9d0002328a023c2910b4210d43088217074a011c12080dd18fa171c46683c700e231e40bb8c6518c2033c0dd83030f8525261e18c7d078a09045f4494380c203741538f1700323b2c63e493f885a109c63a8c77010245ca493c40d18e123d60678c64914b18b42ce88a511a301dc03a88c998d622a619d8c62914b0a0c02e87c51c2a078c0f4825f232231aa2a2c38500ce18b42ce861100323f6c63581e91d6238d438682611c5a319c895840d18e20f5c5f48e291c5e15141d8849108ce053c6308e6b0606038c09b488998c6221e0dc8c64910b31ec43fc1bf18c91c3e3878c6090f731840ae8eee90f306ec0dc8c6118c642c48ab4775878a2fa230ec7750c3921be143862f01a608ec1208c6918ce16848248ec30e3a1e3e159878d86da))) (q (q (ReplayFast.packedGroup 6 0xc40668c7b086e004c5f4825518e63cac47a8c2b18d60a7c85f8c6e84ab23d42d090a918ce25240238c768027169402e80f318c601d415b86d30e721b5c745825518e6168482387c30026001417e83ad1d0212440a7814a84ab03dc07a803104aa16c47948c7d0952169e1ef8c7884ab00c409f8e28819b00c406684350c8231ca066c05d11ea169406380f318c601d407b80f5056e00c436b8e8b019a31bc2d280f318c601d401886412139033647a80b9053e22946358c7d03d209548238be9019a31ca2d2c0f31111033606684b318fa169c1db40c798ca169463f8ed501e6318c0dc85a918d201740798c6300ea0adc0148023017e030405986f1018e31d407180311e75031e2d28c7f086200a401180bf018216a4634805d01e6318c03a80f5056e038c0638c73110e38fc8668c7a910f169463f843107ce00a401180bf018216a463480f318c603dc15b80e3219e34a463d40c78b4a31fc2d48c690b42031a2d2c029004602fc8498c6f01ee03d40188b710c4a16642da85a518e631f40638c7507ea11241e18c76818f00a401180bf0182424c63785a918d203cc63182b701c610b48678c7b110e017403a87c30dae0bf474580c6a19f017403a90cd838a02cc3788f7a8387070c15b80e3006230ac865c18f085a42c62878e8d18e904b609683b6a13f12cc1db4eeb804600a4775509d98e6168485f509381e60d4c07a833e9dab03d40798031086e10d463d8c731c7e38a22d4c5a90452008c0148eeb1daa31cc02f80f318c616a41868c6f03860bf403a82b7212631dc21386d70e5e42741b38c64a13b070c15b8354a12716a41868c6f1daa31cc09e8143004600a463280bf06ce037c06e91dd17d205a449783ab1255421e0fb87749dab16a407a80f7062619bc0a180310b720eda2d4c0f701ea00bc11785a918e616f62dc85c10cdd033e63f843500be0e9403a8ed5047631946368c7d03720db406786d70d7615122d4c023005202fc2d48be903ee037463b45a98052008c05f80c101ee03d4017822f0b7a31fc21a805f01e6318c03a82b70b52221c74083cb007a420663e907f846a319a2d4c14f02961a2c33785a91ddd41ae77b81329fab31dc06e8f9d87962fa277dcc67046a3bba371c0230052037405f42b7856e09fc01180290dc631fc146828718d631b477d90c09e4331ec7bd8c749e3b0b84079830d067d1b8e014827f00460adc018801b12461b8c31485bd8b6e16f2371c031056e09fc07180f708de03ec2358c611d1a318c63a86290b3216fc63986e30aa631ea15bc27f004600a40178c6905220a0c1448c7f18da31ac12e82b70c4935b614884970b4235b276ec3dd18f9334e63281bb1c2204cc63782fd15110d5e0e386c300b641946fe8c6b0d820024367828f050a31a4636823717d2334c70082fd18ca1b0439481c706ce0d5a669c5bf193b0f14639461b807a124e1188c66802331a40f28c73208e1c343888ec31d1638b439e80110c3631ec249849719a5186e6348c7303ca411c3868e2d1d8610d4148814f00ba31944648c7720ca327463c81771a86318436983030c3532761e08c72802310d414885a1029e017463283ad001a004464e8c7b119231dc83283c10dae350c63c4c9d829e31940df909f0da63184067817718da31e41218c9c9dab090c11b85c69287250c70dc23918d1250e2cc85a1098231fa464c62f18e6319406e894318f2350c2b484531c3631943228c6d019e18ec63f8287086a0904633862b01ba017c03088c918d24584635807704c23852464c64518da18ec63f82870482319c06e88c89c3703744a18c790ad2114c0308c7d003202fc70d82bb18d9386e63e8e1b01ba250c63c856908a6437430382a90c91386e03080dd003202fc4a18c790ad231946a1862f18e60a941508c6918d615442cf8eb10922129476e8c60928718bc6398c9d1932090463380dd0c5e31cc63280cf1a7a08ec634836d119231fc4a1863b18de114c0de90cd0aaa47cc38648c998ca0db40f280cf00c2411c3868ec30e061c7474f82b318d63e747ed855518de06f40ef462f98ca01844648031003e0df41c28f1d18fa090c636862f1c363b540bf8c7906da12cc15e814c8c5f090c636838518ea01e41be8c7118ee109431783cd18f118be69e8c65019e3f3c6a185ad0b6631fc634862f00ba3b8278ec8c906fa31c478e83cf18ed3c764648385070e0df40188c6500c23b5463c8f1d18c23c84259814d057a3f541b3830918dd3c76464837d070a3b5406e801f00e204bc0bf4ed5894215a486e854b1e3a181c2968420919301841d98e29094231e44648c690b6631f400c83d918ee03748d548c98766319476a8c7720d641fc63e85ad18fe0a44464507fa0d63b5463b8c650032232413f82831d8231b2464c3b30b3238a424884b318c206ec3658c6f20ca30ac5f688c8a0d7319471484b318c206ec24883b30b3202c41818f228d970c1486786ca9dab319471484b318c206ec24883b30b32018406e8ed518fe430c4a18c7d18de006418280bf02720a843738c6b20cf3a2c81b4ed598ca31840dd8ed4a0cb034463250458b32189a820c43318e610dc2178c7f18ea0e148614f3b9e763a3274fc28104c23a7a2a2c2870a8940d66388e1f18e53c961b2828506a93bde0ab8c64956305a46324919886a10dc2188c730e63) (ReplayFast.packedGroup 6 0x3ec63985a718fe16840e1801318c2072424b82b701c63bac0058ebe838703ec639801318c2038c14a829918d631bc18281c31dc9169e06785a718c9033e0598c63006201e40678c748b4f063c636829b1dd6004c63081c901f631cc24b82b701c611ca0c7c01318c2072407d8c73092e0adc07188f518ca063c239c1571d4d063e03b818f18d507062d080cc831f02cc63180fb18e6004c63080e3067631bc1828ee5026b3c447ab40cf832e3a32066cf5f238e0eb2059c0fb18e6004c630805b056e01d40e080b318d21b8c63685a711ea16640668c7b092e10cc36c873d13460eb2066c0cd18de00a437180230b4e033c63f80b30026061c87780fb18e600c400d8135085a109c63a8c770bbe172431d84730c8104d601486e318da008c47a801318c2070403a818700b60adc071803100361b443768923031e03f42878134819b1b8c63680b318d2004c630830501991b8e0678c7f016631a40098c6103820adc014829b1dd63b047868be88b4f004c63080b318d20c0c2d3464192460d0a2d3cc6d019a31bc0678c7f004600a47a040cd819a23d40598c690dc603ec639801318c2008c0148427017e31dc06e8be90f263192066c8f5019e31fc0598c690026061c8778c61038203ec63982b701c60a9c1508c6f18d60c1406686e3031e10cc213850f18f631dc2a9854f08d63b1a067c0b318d2004c63081c101f631cc15b85a1086a19043728c6d11ea033c18285a718dd1b9632080fb18e602cc63485a1002631840e080e3052a0a646358c6f03d23f941828d6d092212543d680cf18f631e438490650dda31dc853818e8c833bac0098c61016631a418180cf81f631cc21a801318c2070415b8075016631a42d087c2816700a405980c111ea3bcc63640b3830e033c320801318c202cc151829718de31b418086e2816701d40098c6103820adc02d8187019e19040598e2d01f631cc071802f045e0bf417090871d7e3b9407e8c770922125463d846f18f215a42a5464181f631cc009802f086a10cc63f8c7b054a08bc17080fd08de04d62358552825b3bdc39040cf830e04d41518eeb002631840e0807501f631cc02d82b70c8231fc09680cf086a08d45f486cf18ce1b040ad8eda8c831b9409a82a301f631cc01180290b5e190463e46e581f6421c6394135826a31f437288f520751b9609a8c7d207631bc09a8c7d0b5e31fc07b80fb18e610d4371c01318c201d402d8f5518c904d6637818701f631cc00980230052173409682a5026a109c320cfd5017d04d600980fb030e173409682a51dd631840e0807500b60adc07180b31c5a03dc835412da1de368c2e1866901f903ee0098c6100b604d4789812d18d203ec63181c1056e01d432086d10dda17042dc80e30062006c0118029005e248c87b85bd08de38ec2a98f208c833c4c0968c69044e3baa07dc0f901f616f22dac013060631822d3c299053e31b463588f5185504b60098c61060604b209ac12d002631842d3825f026a2fa47898031004600a42da80bf054e1a6c71445b581ba18bc63b842918f5169e632801302ae318209ac01318c2056c05480af1e2616640098c61056e038c0188e29092204d4716913318d216fc2d9825598fe31f448c85a682bb2bec63741378026318401180291e6a037c6378ef3060a31a2096c01318c20adc018801b1c520ecc248859904aa31dc0968be90dc6037463280710376089c0a78f2318d104b60968c6d006238a423584910766004c63080e3026e128463d81c9027638b40ad88f50b32004c63082b7226631a42de85bf01f231fc631843717d904de0968c6d11ea00c41d985991c5211ac1d88013056e31e425e815d026e38b48998c690b6616c61ef8c7c825b095463b8031076638a40118029025a037c3cf8e270d3509560188e290026318412a8c7b094231e47eb862f02b231922d4cc7b094216961ed8c7884ab419401883b30b3238a423584910026318415b80e3039210a475f80750016318c63480f90b7904de0098c6101c61244250815d026d04b60098c6101c600c4096829705320a546348c6f18d638a41d984910b3240cc0e1c6e5206d04b60098c61056e038c0188023005202fc3cf8ec1018231dc5f48c6502aa06ec390807518c603e407d83dd0b6231f207bc013206103363778ec303d2031e182821880270adc071803101e6318c03a80c70b4a004c63f829b054a31b463488f500ba033407b8c73213e31ec0968c751ef610bc74d40f7818e004c63f82a518d20a9c63782a118d63cfc063801318fe0a94634805d01e6318c14d8c6d11ea169403a82b701c600c43848ec30dda432c36940cd818e004c63f82a518d20a8463581e9053631b447a82a718de03cc63180f701ea0adc2cc85b518e6070c379821a8027031c0098c6d05320a5414b8c6f18d631a4066870904aa166417f903684ab033438480c7002631b414b8c69053231bc14a8c6b1e2631cc17f87ac819b03cc63180c7002631b414a8c6b052e31a40f485a5056e038c0188ebb0dda095c0c785ed2161004e0668c73002631a40638031044e0eca066c01318d203345f4805901e6318c06382a318de0a7463588f50b4a01d415b84350dae1aec1b288f50e2a151484040cd818e004c63482a3053a31ac6378c6506d223d438a823318cd004e47a85a5018e03cc6318075056e)) (q (ReplayFast.packedGroup 6 0x31ec21b824118ce06ec02d806111ea34f411d8c690606434c4f28ec318de300c36940118b9a004424881f918ee09040968c6718fe05b463c817709523c1c639823b18e21cec634416d8b9a07e463b812d18fe004415e8c7b086e0de42488c6502da15641218c6d06f61bf43b7854686f723d467642bd98ca232425282bc86f331940df8c7b1a860cd646482bd82da31e20fcc01118ca07e40df81bd037231ec6378c63096612d4639886f18ea21e428e83f3067240e2008c00b028e004463b82bd18e631944378c7503f231940df81b918f6318c7378cdc80230af4639817718f21734120812d18ce31fc6518010857b002c0a6817718f2053c63280610c5e31ec0df81f918ee0af41b68c9883f332641588d3d18ca419421c81f918e60db415b814f02ee18bc63d8571085231941b6814f03be1bf469e82a9066a1b3c02e8c8c866b01dc03a888318d6318c18ec33b06dd0ade63290650872002c0a384a9096631e463d857102da10a43f387e51d2907e6632886f18ea002c1dc8c7100c2012465a842700be41941b683c118f205dc120814718ce12ac24f8e8503f231aa158cc650016156c2ae8cf718f50abe7e785a483ef072c77941e398d631b40f18c6f03ee01f48bb41e3850201dc0b48f9505fa23d4034800b061a0c3c18381e318c205ec35a836d055e34d411487ea855f0bf436086c50dbe1c0c09c81df092215542a1855118f508561148c6d06da05a40348215055e31bc186817b06b224ba157cc6d00fe07da10ac07f03c631bc0fbc1691f2a0bf447a800b05ba3d5c395872f0d863a9469a831318c1078e1b681691f2a0bf447a806900160c34187830718c205ec75286bb0e4e0cd40f18c6b0f9634d436086df1d4222a20f1c36d11ea476c74f85cf2101072e07c80df07ba31da0e1c1e304a631aa0becc61038e21ea09dc3c907aa40d2096c12d18fa04ec31d8f50827731b431d813b18f2070c0e580bf00fe31ac0be870718d1072e63c806100ce2fa41e48c7282fb31e40e1863b03961e340be41cba08a3ac20bec28311ea05f20e1c8f504fe0a9c15082a518de31ac63482ff06ca3a1c0becec30e3a0abc1308c6704822fa41ea83c918e231cc1be90c2827718ec2298c6d11ea15a463d8c65208206fc78a8c6900ba04ec2cc8623054e0a846378c6b05fe0c746fe41598e1e2fa209dc8f500ba0a0c7f48c1918d60fbc5f4412d98fa18ec06f812d048616b45f48c73026e0efc8fa8c70826f11442998452825b31f431d84c0819f2fa4059c0cb18c902a65f480a9015e02c406780f7016603ee14d8f0081ef00b4040801918ea31f421690c318e5033e0328ee8816731945f48c6d0026033c63480b3025a03ec2b48f6301ee189a07dc2fd18ca2fa4009812f015e15442a780fb0922143c7ec8c630d6e20d2096cbe9002605540e540fb8aa2153c85d8c75085a31cc2df84a1095a08bc0968626816731945f480cf18d2004c09780fb0aa2153c05990bb18ea10b463985bf094212b41178ed9025b31e40be8f9f1ed2138a059cfd90166318a07dcbe90ad23d8c76c80f78b7e16bc6708c72819f02a405780b11e1902ce05785510a9e124428786b70f29004e15282a718d21e4c637400b8052008c018801318c203ec63980b318c6002c21a8433085a109c63f8c7b18ea31dc28e83f3217631942b4844718f20a9414d82a702b231a46368c6f11921e4c5f4400b8016033c775812d0026318415b80e318ca06ec239400b825a03dc63480fb18e6004c63082b7001604dc0e18c7f0b42087c6378299053e31b463582b11d6231dc388873d1fda0de463a821518e104de09680f718d203ec639801318c2038c052906511ea31dc636813705360a5409d8c7f18d61b9c2d09066838704b407b8c690026318415b80e3054e0a846378c6b038e0c1477c400b825a03dc634800b18f602cc631801318c20adc071851d18ea01e40e181f718fe0a9c63781c71dd907de0e180b318c6002c63d851d18ea143c09680f718d203ec639801318c20adc2d0821f06f631bc2f6829f18d5070e096800b18f6004c63080e3014a419447a8c7718da04dc14d8295027631fc63586e10e8a070a096c0f718d2002c63d80fb18e6004c6308491092a31e4096906511ea3bac63b8c6d0ad204dc14d82950a9631fc63585a1206e3e5c0e1412d802631840c7801318c203dc63483030026318415b80e3019e04b207bc00b18f603dc14e8c6b054a31fc03b82b7052e31b447a801318c2016c1518c6f038e1b643a381c301c631947788472838702cc63180fb18e6143c28e87b318e903de07b81c317d203ec0fb8c72838703ec63983c501ed063e0dd8c6481ef002c63d8eeb0166318c07d8c730026318415b8023005231dc63280bf037603745f4815501ee124424a8c790ad2152c28e8c7500f23bf401f803d1faa35bc63840f7801631ec0598c6301f631cc0098c61056e038c7538079077e31d4638851d0429002e07d8c73001631a407b88f518da08e411b8f9d18f903de0598c6301ee0cec6358077002631840e480fb18e6125c15b80e31dee3a9a07bc00b18d203dc47a8c6d052e3baa07cc23918f903de63780fb18e6038c0098c6101ee3b94374873d1d52002c63481c9092e02cc63180f900b60adc0178ebf1bfa003463583ad053a16641178f911171002e2da818f18da) (ReplayFast.packedGroup 6 0x2ce2d080b2814f03ec216843318ea029c63d40fb819e31dc02e805f18d20a0c47a80cd038202ce2cf812d18fd029e0678c7700222fa41df8e6b124e113a052c05d00be31a4008815880bf00445f4805f18ee327402f8c7700222fa4052918f0e15029602f8c7700223b745f4405f80be0a7463582a518fe017447a801117d2029c63e862d014a319c2dd85ed18ea47ec1eb8c70814b029c63e81eb00222fa402f80bb00ca002c1eb8c7100aa00d41be80a4814f017c14e8c6b054631bc1528c7f00ba029c63985b31f6631d42f6823518d623d463383650e25029e05380b323f631d2059c05f053a31ac1528c7f0bda029c1518c6f00ba23d4154858b21660da463240a7802206e45f4405f80ca3aac63a80a700be31ca053c065017e00b400c8c7d0b660eca02fc05f18ee019402e80a718f6458405f8c6b003204b463f85ed016600445f48e6b08a502ce00c8c7d18d623d431585bb20fd029e02f8c7700ba00445f483cb18fa04b463f887f050e23d40088be900b23d6c360823518ce2ac476d405f80ca403c07d85b3014d01760b68c7718da02cc033805f00ba31f411f823918ce31a408486c11d3a1eec77a8c6a821300445f4906500163b6c1ed814f02b6042463c416d98da02cc033805f00ba31f40088be9025a31fc77a8c6b051a08e463481e9047e086c6338e9d007a1b0485e8c648167017463e8e1b00ba31f40b6864518e600445f480b318ea066c0dcc3bf18e1066e2068450816700445f480b300f201740b6812d18fe0a44639843518fa191402f801117d2002c2298e6b18f631940df87c3019a0bf4653416d98ee03ee63980cf80221dd202fc05d00222fa402f8c69019e31cc2d08c7f025a3ef2067c0fb00ba31f42cc816d18ee3d3c70f8fb3019d05b60088be9026f166409b40fb8b3203ec15c816d014e31ca0b6c05d0596250c63e41098566318207dc0fb18ee00445f48599021231cc09bce1f0e150426358801100ba31f411f805f18d216642d08c7f1e9a18f413d40fb80ba31f4322813681f33d6463240cf8c161082053c067017e00b41d9405f81f201760088be90032029c02e80190b3a167c63f8c730536115202ec05d00222fa403380a480bb017463f80190b9a004402f80fb18d2171c77a80bf18d6033c14c80771d6231bc761801117d20f5c1ef8c7118f23c7c48c8dcf18f503ee00c8ef28157053c0a240a783ee31a202fc01117d2017c052c3cb18e5017e008861d17d1017600c8e26808f3de46374011808e31b411e8c67046e31a40088c7d0032018402e906518ee03ec63f859d20921c3439680a5014e3194760829918de0bfc1b3835480bb011c636801118fa0064760804718da08dc634801118fa319413f829b05320a5463f8c6f18d616740de8c2b085610dc48c8c77066a31ea023c01118fa0064632806111ea02ac63b80dd008e02fc13f805f18fe04241198e2f18d2053c02e859d06da0de4317854518f61c7435d84371d863d7436b4109802231f402f8c7f0c5a006403080ab18ee037405f827f11ea0aa46328c67021231a48b082a3044e0dbc635827706da0de403b82610b76206470a861913f904260088c7d0c5a09fc47a8c650b3a079410d8e351d86098438e8c6b0f720a7c637405f98ca004463e801900c202ac63b80dd017e0a9c63782a518d20a8463581e904fe0bfc10c870d0e5a3d5a023c0ab18ee037447a801118fa00646328061001631cc02f8047021231fc05f82a505420a9c6348c6b18de01dc0f48eb106d206f4827870d085a10cc3818c7518f607740cd90a31d5a318a084c04718e602ac63b801118fa3194316828718a63c1c0a788c918f606fc0fc810906f5011e0558c7718e6017c0088c7d0aaa011c0a78f0718a5017e06e801118fa0064030859f0b3631a47858c7e808f31cc0238c61015631dc06e801118fa0064030816d00be01dc4668c6b017e458415085c682db10cc4648c7a80bf31940b68c6f050a017c06e88f51c921c6436a81f882db017c06e88f5002231f400c8c6500c2300c7968c7f0c5a0a1c21a81f90e361c643a286cf037e06e463d8c630a9e42ec2878fdb18ea1ecc635404791ea0aa4632836d008e31bc1b7816d0466319c0ec882318f105b6637830118ca06ec097801118fa31a418a859f10b642fc1d386ca808f31940dd80ab18ee037447a82a9002231f40308c0302da31a412385e10b3e0c0c023893f0f8505b603080dd0022401463e40ab98ca02ac634836d02da31840dd815703be0ac463941df802231f431888f518ca0adc0ef87010e0a3aa435d91db0f7215146358c6f18fe382419d8c3518c50ade632855b0c5e31ea158c0111c9d05b663280ab18d20db40088c7d00160ac415e81451f2a0c346378285056e05b215ec01118fa05dc15e40ab802231f400580ab18c20f0c639904b057b0f6463c42b38952051a0fcc8f50f1d02ae0088c7d015605b61e18c72815731940dd828300ba004463e863111ea02ac0b68c791dc21094214873082db00441ec8c7c815701e463a807518c601dc63580ab050623d478d8fb30922166410f805b867631ba008cc650022318402d81bb02da31dc8328243047609046368c6918ce055c69e836d0606434c3868ec31d1638b4381871d02660dec159800908761b5a0b6cc990b9a04b463f801118c2319406e81571192))))) (q (q (q (ReplayFast.packedGroup 6 0x3c635405b8d8e1aec02c8c6d008e000401b8c73000a03047008e090b6631fc63e862d0a8a1ee41b18a8918dd016600080af001a318400280c100222fa406f8c7700b23ba2023c001015e00346308005018200445f482fd008e31a463281551d25011e17e803718e602bc0068c61000a03040088be9008e319c02c8c7701be31940aa8edb014e3a940f186c11fb21aec36f813909223b3463e805b109e31fa02dc00500b231dc06f8c6d18ca18b43dc805a80b300dc639801117d210a42158c7b18fe16fc1574047846231940088be9042a078a01bc00d18c200442138435086631dc009cc7f015231ea000c00d18c200445f4815b001a31840c78000801f079c12940018002003c63488d1000a03040088be900b23a0401b803f007a01dc638400f801a318400280c100222fa463281bb1e19000600280c100222fa402c800d18c231bc0e380010da63b0c75486cf0d82004c0048c71008e31a418287c3018e017c2cc800f078a40cc63984911d89011e009800d18c231bc0e3801117d2016400280c100021b3c360800918e2011c01b803d00ef319c0f58005016e02d40088be9001600d41be82351dde31ca023c00d18c231bc0e3801117d2016400280c100021ae2004c01117d200fc0234001802631bc0068c6100222fa40008009008e1b0436f815b1c21011e00280c100222fa400580f900d5004e0068c6118de071c00280c1016e00445f4800b05fa011c634801300ee01e40048c6b18ea07cc0528c71232a319c6328155014f04cc7488eda814b00140088be9014a31b406f83d118ed0296009800905fa003463081c700222fa46328155026a04ca02fc005018200445f4805918ee037c6328f5518d9004e0068c61038e00445f482fd00261ad4636405d83d635fa009c0130009011e00682170629004e00881cb17d10036002800d01be31dc009801117d20f6c63c84a919390036009804718e612a463c8c6d001a31a4141801117d20014060805d18ca04ec381816b0b3244ca02ec013008e31cc2598c7b095231e4636801117d231940b581bf0ab20dea023c01117d231b40068c69002612440238c7b094a0f2463c4047850610cc43f8005018200445f480cd01663ef2006c013000a030405a801117d2002c00681450d1e0c2c02386c1156234d2023cc6d001a1ca40058145061a0174637400d802600440068c7309520612006c14f000a03040088be9001a1b0476d8efa801b004c0a08c6d092200445f4804718f60034143828118fe3c0c635400d802231b47648005017200342cc885d046a380411781c318cd00362198735000a03040088be900b20eb4006887f0d9d011e008800b1d05004e00280c1016a00445f4800b029a051c0a7804718da004c634830d06260c2c6378d350d821ca402ec2fd1e4a3e546324013808e004c63980050022017405980e080bb011c636828300222fa40098c73001605340a382fd000a0efc10e83cb18e23a7463e86c11c39011e0098c731f920012009c00500222fa479380131ca20382009c00b028e053c0a68005018202dc0088be901be0e246368e29076a1784142857f0d1a011c63440058026001463b80a518e600446eb8be88027004c0028c77014a31cc0088be900ba31840e485a880bb001463b80a518e600445f484a90b49004e0028c7700222fa438580a518e60df40098c6b00fe001463b80a518e6019c02e83b31fb602fc7148c6f0542034a009c00518ee004c0528c7300ba017c634828300222fa447a81371855001600980a518e6019c02e805f18d20a0c0088be911ea00140968019017e0a8463580a71856166430e40a7800a02946398067025a006405f82a7019d00160528c73014e16641da8005110a12cc64940a7814e31d463f80a518e6019c00280cf1fb631ac2f6805f18d207a402e82831d621c2475d8256800b029c63a8079014a31cc009806700ba017c634828311ea02ac615800502b902ae02e805f18d20a0c47a80a718ea01e40088be900b2004c0528c730b32387c1da813b18e231e401f84a91d0231840aa8c64800b004c02e805f18d20a0c0088be911ea016400587c50f86001417e83051d0202ac63040cf98de06f463240a7814a31cc7d9859900be0294639805d18fe029c637801318d20a0c0088be911ea3c6c248821f18c212a463c85b1014e31bc0528c731e36004c02e88f500be31a41418491043e31842548c79070a00445f480cf22661dcc2d540cf802205bc5f440a7814a31cc1c2801300ce00445f4805d00be31a447a8fdb18d638a47d9859923f63fa463883d518f212a46098c61039231ea009c0a518e6004c0538c7f086238ca053c0a518e6019c0098c7f086231d4755869b1e35004e02e805f18d20a0c47a801117d2029c009817d18de0294639806701ee3c5a009c0a718c20294639806700ba00445f4891918fe033c63d842f18ea3aac0098c64819f246463f80a718c2029463980111e3e31c406780a918ed033e00883d117d1029e0528c7300222fa400580cf014e051a067c0a518e600445f4800b06220534053c4a9096631e463d8429086e31dc63f83df0259029600580cf015e02940538491028e0c440a640cf819e31dc0088be901f60f2463c877118c903ee02f8c69019e31dc059805d050600445f488f5001602940538491029a051c17e814f135d) (q (ReplayFast.packedGroup 6 0x120c23f837d1c520ddc161451186fa08a41d943bd877a1462260cdd11bbe0ee46f644bba292041c182435386a6323a259c5530ae10cf634784bf1fd619b419e448b9c0a123219ec33d17f911be158848a88db19bc237846d006904de6418137190a100c6ad44ad9ae620342ca44a386ce127e16d89330662294a16dc32f05b50d9e4b38b35065a2a82122ce0104890d961978a8c86a70d9c1a98365193e33f224ac19708de03f2249cad907562b2a01bd1130f1200da239c3031a990c360308045174d062e186818a88ab27c44f083231201111e06f845288771ac42b944338196030c652441f8a661114327841f01ae10ca21bc6670cd61712219c41f216e1072218cc010cd23e12217c5f9138510b622086388857117c01f84f3052a0ac41be84868587155c01f865c8513083416181ab054e0a2413e44298bf217ec53144278bf22a7a212c7d710ae26cc0808a72881b00c400f812a87df050c07e43ed87663faa1d6ce4310190e9e22f8fba873b0e744d88103020229c21cec94711f2041c48a43899186263a1c2ca111525029e053896686f7145c3bc8673072610f426d813b0aca068c74443798ce619d452341e183c20da64768369131e0ccc4c1436991da0cc419689a686af111432743558bce301219ac67d15810c5e55387688627369c6d64311977628fc4e3430f8cce12fa183c32f16490c1639282f085fb294c16dc33312250b1e25d84bd070a0ec215ec0f502990ade2ea87428567110c21f8b468563043408c8034819b0b8406642af8bd2374a153c6051dad0a861e185ea843f14c410f40b38d1602ca14fc1790f81000e06f8002853b05cc71c429589e623da149c68b23510a463498b8a851f14ac163428d88be23c2145c5e722950a2606c8c90850b390c65e428385c23a62047c601011d0a061a78f6a84ff1f443f8426985be16020ccc45f1cbe44dc0cc42658246049c0298fb484c7199486b406b80d621141e483c10776310a035c06b04c60f541e68c4884c737041ed8c3e80d701ac6e1425b8cc619ac12d4261804218348d0425f8d0e1a0a12bcdab00410956164837681c317fc07042538af22d72113c6731ee9087e27d8488843b14d47d7421b822e061210cc4fd1cb9085e07f85f4815719cc05542158a6a15b2105c50103cd07e62708e3683ef0d4430087bc83e713d47b741eb8eba12720f4cee72305079e2f386a281e7081407941e58a622f2a035c06b1ba9078e30682bf1d6d077e45581df155e0cbc57541df86420c9459a41dd90ca1e820eccbc917a2184c5e741cb8d1612fa0e3cb0b020e26a20e1c609041a099c7829134838315e48bf41bd80a6120c72181288377178c0cd41b9832a464a0cdc6050b21063e122818b854608ba0bec4fb0d4505b61ac816b85ba3e0a0b3c00d0b89057629c81b682b312940a541558d4a42820a2c06705b504ee3398fa28273310c1ff8c40826f320c6a84033805e00cc6798d5e826b202c09a8103020e244209ac945020229b2099c1b3009606c2096c4d507564594731410981da066207dcb2901f30cbc54a40f78ca61e5a079cf4b0b250386220863281a7181c70640cf8c12082c8ba40cd86b244f407983188193117c23190ea818f164c33582f881830e7485740b38afe0ebc2e140b181622a2c33c8ba50cfa2b5c11488c10cf62e3c45e86770af2176c8d480b31c26084412580490b2502ce33d8b8f0cfa2b5c3ce833112ad02c633e913115ad02be307827c815b14c42b940ab82063dd2054c031003e048a002c005197632cc1308cb6814f271c0808aa0814b029466d8165184902960a9815b181d02362a08b9c80ef1994336831880d721141e88c4a80bf1824307845080bb019402e405b851230aa02cc0e910cd011e22f8c00807f13cc7c3403d86a2180c89c40378bf217c2009c60d0b29004629c84a2801f036404d400d8cd6198c18b400b8c1a08348cc40099fa6057c0b78166800f10a406483ff0a22062c37a86f10e8e1b341f68007011900160028db504ca365a002c26904c6364a001c29b0c7e0b42000c00d18c2002c12f800918d20034630801117d231940aa8001000a0304001823118ce00f4145806b18d61b0436f833b05923f64669400380222fa400080030009002e0088be900020014005800398da0384143800318fe31cc1e5812c801700246348001001a3184002800b18d60a2c249400b801631bc0048c69001a31840088be918ca055400280c10676318c30d8e968017001406f8c77001231a40068c6100222fa46328155000202c405680c10526186c63f806b0d820d5c5ff400980020a3c1448c6f18d622a40068c610606000400280b70bc231dc0088be918ca05540608e97007e00f46388c670b163b72001c001050a31bc1408c6b050e31fc1418c69015a00346308005018202d40088be9001616fc7048307061e096c0ad84911a6a3cf436040018002004402c800501c2002463a8c65006e31cc0068c6117d2003c63480030d821b7c74e8f1b1f6612442cc8ecb0f2900260068c61002210c42178012800731940078c69001a31840088be902aa00140238001006e31cc060806b0012000c6388e1f1e4e166424891331c5a1e52007c01117d2011c000803718e6003c63381eb046a227c12a400f801a31840088be902aa0164636800501823b6c3608ec900b6) (ReplayFast.packedGroup 6 0x5e09c8bf0801301ac7158125004e402c09280bd004e02dc01180170ab2002403084fb00ca15a4094869d04c616643e78a8f06ee3d4c13a860b013d01860f380268013049401384470cca005c011855900ca0854091821f00c6018400487db0f9e1a14344806709b2416c2648d2080cb009c035806500c21a641254263824a41f42c386b2824b009c3bb853f00d6049417a85710afd04966d3844680d7098c145806b024a1364013900b105614762f381ec89b31f7c830883c824b009c344844680d7018c26c806100b21364092802709f616b403544d985161fca092c26309220a2c0138023002e21d409484d90f9e111c2ab80270d0a0a2c033812520d21a643f4905b0fda174469244d9851602f400b8a8f0a6a0ddc76f860b1f99111e73e80268517009c2ac8e6910ea098e145802682e315dc5184125817a3f040134115985205a46a24027822a009c03584d8822b049405e80270a721acc2d282cb016e422a035c06300c20164834848302e1009e08a82630a1a169405e82cb088e0494033806100d641e470c802684c7136409280bd0a6a169416586b320f202dc13181718aaa019c03090570aba0ee41e88cf4824b169405e82cb022a018c0308023002e05c428e87ef11b641a4092805909de231422391788a3b14741078115017a14740b890590a8e1f4c33e85a505961fb403380630046005c17d82f5024a199c2b88cf90a7e392c4624547817a14740b890590b4a0b2c08a806300c2008c00b9069024a01642778447065616a228ec4d9002e008c08a812320d105c600b8023022a05c4091906909b304543f941719cca44c40b842ff82b6055c61b4171822a1fcc17f851d022a008c00b8125017a169415f82cb05520cac3fe881510c621b426c85470c020d44031806102e205a45e98b7e8a8f02f4030832b10c613642d282cb10da0afc40a860106a219c4033815b02ae30c45ea8497201a2314195886309b2169405e82cb10da0afc40a86010a3a0aa42ea910f0f5e1af431c843f0b56217a0b8c60101fe443c2a387b10dd605c22a3c06700c6175488787af0d7a18e421c83c50aba120c6ab42ff822a008c00b8125116a21c42a380bd022a1fbc09885a5059602dc031806100b2120c2ae82638b56114208ac54b05fe098c2d2823f022a16042d3811b10e9169e01180171c5604aa08ac54b05fe045443a458185f621d22a5c2630b4a08fc71582630b9a238c17f909b098a169c3d786bd0b4a02f415f82cb22e203fc2a582a9211a14d42c088a7103a180431c843f0d66182c44745818f5e1af43d48753017a0afc16584cb08f222cc40f83930c0216022d3c6970cf622da2c0c5350b9a0aa435985db0c16226444a86350c26225a17fc58105fe22b413185a70b4a08fc71545a785fe369c46288e300c601840bd80ff0b62195c2d345b184c6173447184dd0b4a0aa405e84770eae1af416582bf11be20a430090de8b5f195432c86be87f3115c113426391c6098c84d42138426183472d426384c601940308ff684c7019c03285b104c645c42a5908d0a6a2d6c89f8a9d0d6641e403380611196174c28c42638b5e369c462806700ca018c0308023002e140c2d9913f04c62a740bd80ff025614bc7b683f90b69169e2d280bd115a0b2c2d345b5915a169e2d388de8b6716cc2da88a11b4e23142d280bd105e0b2c33e85a7109916d60318061228516ce43088368b63169405e80b70b620b2c228860b0ad516c605e85a50596111a2d7c2ff10e916b68318f3920ed16ae3058e0c8abb019c0318061211e2cec2ae8d548a8f018c03088750236151c3f745a98fa621a482b430f8cda0c3a2d3c4e700ce018c2ea8e4b0d7e14fc85545a586ee02f22ccc06700c2302468f8d19077e303a2c0c4f721350bfe27982ff1be1098e2a782628aff38ac43a457180ce018c842411580c6018408a455d87a230822acc5012135155e05e80b700ca3e9416585e90a022a0a2a5c4fd213511ce2958f988627152481240af813202ba180c5fd20210bfe08d8312822b04540bd426380ce019403182631f2502f616b80bd111a214c19788e2817b019403180bd04c644fc8bd40bd8bce02f41b0806700ca018c2ab82ff08e60c041e590911a950c06032806300c230e41818c1c85ff019c032806300c2152c18082ff18360f2c6a34557851620bc3ea86a322b6140443a455580c601844248c1f02ae30ba2a5c06500c60c0417f8d4888e7019403184731b41151e28580588a8b17e430986328a8725ec1a789de8a3b19ec33e88628a330a8462d91671bb10a8680f82a1189d145e305839b0a6e425225dc34f097514463318592891f14e424744718bfe321a186c1a921ed0b0e13e90c0833b06740d0819f1a0d0676000819d195107d603e80be81eb294454a40059c3e08a40fa8e1f000a053407a91ed0b79001611b81f51c3e0df4024823b0466018425480051d5e145a0fac37d07660b0c2888237009208ec1198061000b0df423885c11c52117c2798e250a2e046c08681f5006a01fc03d801904ee00144098827064a205a161c511046e01241be823b0466018403880b507620ecc71485b9044600d423585bd061a145c0a28f1f0585145e2388f870d6241c2161c37d076611c4714803508d60ec425e84f1058511c61d1860b20e10b0e1be8e29006a11ac1d884bd08e2))) (q (q (ReplayFast.packedGroup 6 0x7c1be80b719e2298c04f8451010d008e2ea802284931754124435d95f2180c50042498662008a123c2dd0371008e02e82490586017400c868d0af208a48e68f51017e054414d835d00461734346822920a615e400c85b1048e0c546b5827702ee0df4678858f0877114421d435da39a0a6c2e682c300ba2dd44b48229062a35ac0bb835d123e2cda25fc5d3152d12be8988a6e88931834547442393b60d44010898a883f17e42ff8b56882b0d341a7802112ed10463528bc287fb1a945e6439594c62a7c1f48a8685ab0df419e42c380ba07a42ea82498ba62f1a0f4c0190b9a15e411491cd0526292c0f482770492189213bc211040a00d2124c29b081216f41fe41e9845247340a88ac6816702f4059412586ee0dcc0928572818f00642e68593018e15ec2be811081fb24a416a40b38562434202ec05d192a222c30285cd05121734302805d01663b4c5fd888b01fa18a2059c69500ba222c07e82c30b9a18147398249042207a4324827716e218a411283951c860c540a3824d02ee247c0594395801a163a13bc44b0032173413b814100e2322c05f424980ba222c07e82c30c0a17342cb85f3009207a43248fe104910d7e3498a8485f30f2c1e18c0e83d30aec1668019017d03f62e6868d230615e411481e9072e03f48e242c38b9a0c2a13bc68f0c0a11147c482c30ad23e4c1d98e1f1efd03f613385cd0c0a03f43278ebd230601542bc801904ee0e54211841e81fb17342bc80fd0032112c05f42d592160ccc523422d8cae19e46738b7c81fb1a3430f822d0b89017630280fd00ba17348c2801905aa083c711859105f215ec088912e858718147c4831b097e41d41be827684571a3c88c405d80ba03f411580b3065e40a213bc60520ea3cbc2c8422b8c0a17340f0c2cb04aa3cda09ac0190b9a165c2c883a10a95048683a847f0d6503f602e82c30b9a18148c29055026a00c41db8693111604841158415129603f48eb80eb04ee083c1af8f1903c10d7e00c85cd1916076c3c842778b9a18148c29055026a165c78e857e81fb1734302888b024201741158411082a03f4107812704ee1c5c717823d0892410c32642778ba62444197892e826b00642e6835e81fb17343028e5b0c0a17342c881210cd619a402e82c304ee222c11584111296049c07e81970a9a16fc2e98134882b41542e682cb1d723eb42248071191618a2208c39b1f723002161c22b00ba181400c85cd230a4154161814306bf00d42a5839720e90b0e82a85cd0c0a461400c831b067a387c83a4277803217342cb8397043d08ae090869310b21432090c411073e0e5c00c85cd0c0a461401a813d04ee08ac119831500de0482115c69308220e7c302835f0b9a00641cb822b0a06461401a813d030509de208839f072e00642e68605230a00d409e869304560d7c281805d0b22198c2d88183046e18142e6835f1f5a1a4c0da8503082a0b0c13b8cb10ba6289a208c6050032173438f858f0cc6211c2a585b1044a08c40ed864e86bf00642e6902d0736145c2c7857d0561011e2798046863715ec1f6422b80ba00641158397073e0a2c3ce82251f06076c5b88bfa84570504347805d0c0a00642e6871f0b1e19ac3ce8319044a08c40ed8b710c99076e22480be8167174c596405d8c0a00642e6868d2306099c2bc805500ba076c05981e883b740b48e2822b06bd02ce0ed805d8d26460c13380550af218142e6805d0b764634059405da306099c02a8019072e0a2c2bc868d0032173402e41dba30615e42e6839721d5072e2088f6c81671a341d18f890a1a0a4c05983af039612e202ec1db14960174257831a8bdb24bc1988a4e86170c2c3038445104917ae1a78107044d178619791968bbf0cbc53c45cf865e2a6a2dfc0f51a6502b627e80ac81eb309c19880f48b6f013c0db455588c219ba1afc0bd0aa904861af80be82230484088430b8c0e45620e5c5bf0b6e072c18590150a9d170e47784888b831ac432444af8cd212bc54e45bd80aa2c622ddc2290282457a2dcc2dd06b2443489e4307860e2a422dac803162516ce52d8b368223044401a435d86ba08b41b781678d1a0a6414d81668b630b8487a430588ae041c18284768b5b11a42ae45a9888240821abc60706ad169629885a48b4f0e3c1d3c4ef074d1696277856c8b330f9c7a4421d9fe20872201c2c9057202fa132c6b104f903c607882648047008c18a42c1856a0b0405f43fd81720a940388248802f04dc0ad801717ea0ff42018bf28b0312342c0848e8b0f15042b14585822e14e427e81b70ae63914247458188be142a2bfc24b048e012479940c98cd20322245c0d701410026004848a83eb00240fa433d80120cf2236c00908d911be004846e861b0024186442b801210aa158c00905610876004821c8ae3002477f4033801200ca2aec00913f1156600491b68aaf00248ca455580123a8a2a5c0091e95151e0048584832700240c944d980124022223c00919690e56004901686b700241ad428b8012384a131c0091245087e0048cf2842b00247ed420980123f9a09cc0091f8904a60048f16824b002479a40f38012082205fc009017d00d60048034817b002470240b785aa354a055c4e5015501ae307809904f5019e1978a9e80cb047c0704063801203ca030c3951ced009e88785d51fc611c2011ce7b028d) (ReplayFast.packedGroup 6 0x1ad627d8e6c863f180418f464d9cae3fea20ec6030c022d8a11ac231046a192220bc545082e4482007c00f083906260c48c1483f71ad40fd81098212464a0e7c935039e269a1a4c5710c990c7e1a4831e8dd717942f946e989fe3e9236bce2f047a112c32741599f6e056486444c18b3a166c6cf429b85360b421e0cb8721e62e0a1dec6d7176909c613883dd18be31321ddc3bd23160eec6e683c11b890ef626083bd1b920f0c6e143bb879a0eec6ec46e799be09e2122ce07048918ee127863b0495073e0e881cf164d1b96298856e8dc72354860824c8dbf08fc1b746dd88823eaa36bcba50a822e5a321cbbf175e15045cf43db808a1b7205fc37706e60a647f88255017d0f662218abc81cf190c2b94007982a316c5fc8c2d10d63154073800687a7362c1e28d8487530f6c36b83df07a60f64621419f831a21ac1df83a900021b7c0cf8ce88b5b1e9c2d680348dc320ec4208d168dbf34041df8d0287b71b5c1ed83d5079a316a1edcc4707b6373236ec25500e11b5e36b86dd079e0f4462e46dd98ae0f5c6f646d98db2256421f893a85ff121c358859482d304540b482fe8db310f4221893c89af252c26b44218a6e108217fc2ff1876166c61e4169822a05a40ad8d3f0b3e34ea36bcdd11b920f7462242ff8b3a314208ac2ff0229105620a8e308a3346b471843719f422862129c2530a31063e0c7837089af135c27484cf129d135e4ad84d717251b561cd844c811b02345de46d3887a2d8a046c08d175912ce2a5828b2055026e04d8cea840f3ea4259409b90e60e6c29b860b1b66246c0268009040e026c06c8e8d1c990dfe230869906fe1492368c6790cf62c3a096c67b025919462a48f4908ce194201ec38f00791b3e8e88e308d37397c34d46cd90e633ac7c2810d0232152a365c5db19e11b1e2738e3089bb13742b246c585ae2192194c8651cce0ca2361c4430f5e1af42a241f9960e2be40fc8b1c8ca344ac32846c195e242b457a46bf8c1a417235dc4e109aa29a235cc5fd13bd033e30285e5019e17ca096c57702590d5e2f2857106ad1ade1cd84728d6b04241a1469b8a6a045c27e877a8d3311845094695887a298a08ec11d021e152a2f7c00b041a18342f74683a03209e2339c0890c81194e2fe85f9140119162fd89f48c8310fc205463f8886151231ec5fb15f118ee14b822e8c6f17940d5462fa2aa18ba304c0bd04b24132238c61308e117be13c827d1c0246fa214c02112d90a262f28288863715e418d4167852e059a10dc4fd043500ce0158032843f0c2410f42af8c120aba184c57b08510af618482bc8ba71a946b445598d1e1562096c5d3025907162fc85ee800f071400346318c0618da2a3caab0a8d05c633f81708223176c088462fa132262223dc57908f510262ed84088c5b13b431640918c1e0244611462d89aa24aa194c3291941189e26a84e116dd02ae71886570cfa249456480ab1341188e88e8e308c3f083415f824e8c3b27dc4e98349148d09ce1398fca8997041c265461b933a0c944c6461994d611d2303c18501d6060a067c093019d17d642e824c82c3058436e8c9b1ac517c633e9162882b19e420a45d588b23ffa2e2c325153512560cb919285cb0b9424a45a58bbe2c3a284c2cb049e093485c82a306e10ca6194832b126d12be3528ae888471a944e240b785ae02da20ac67b0cfa2b3217dc5490b490b6609f831a8513182414440c7882a108a05bc5d3016e008c16c8a3d018e0ca47398a4e85b3174c2ea80b700460c945718e73065e2ab20a2c14506920d1c4ef414594020d3452941118af2064a05bc145016e12bc2ea802305f62bb205bc019016e399473c839905b2044217dc3251545094e66a8fdf187e0f3c624420f856200fa0a2c00b05ae051425785d500462b141928a6e828b142410785090b9a1024257801905ea0bec8ce8053028a094a284c509095e008c34985d503bd16fe09380008b631a941bd45098d2a142425780230baa16c22b4c4f70439142625785d507fa008c28485790b9a15a42df8aa3064a2b9c4f785fd236a2b5409d80ff0ff115a625785d507fa07fc2bc80230b9a16fc5518569064a197c57389ef133a17f42f545bf871e0e4c6788599957a0c9453145098b9a1024838860b0bee12bc01185d507fa14242cc85b18b622a8a2ded0ad150d16c61a691c08b33173401190710c1610241c78aa30bee46d41928ad50a8709540ca90228a1317541c78509013f150c04f8351131914262ea80230ce246d4673865f08ae14242b48a63131a29ec1bd8599152115a619284bb133914262ea85090ce246d4673856908ae29ec2ccc9df14c626345438599007915a6177813a8a131754338813b05de277c531898d14523412272c65908e912be133820f1ce612ba25fc32f12a912be0118864860b0d3c1824465808606da214c39719e1107e2148a9e858715e4829837d2389092620f8bc10bf62d620f4c46b0455064e1cd8cf0818f175425f40b7841e031a011c5d50045027e173834d0a85021e80a857d0325017623282768047174c02e8023178d004610c80108047008c02e80190b9a15e48e681e901923d4487580bf205a0e6414d86b1091a391c14f8d6a80471754124805d095e44c4349805d05860924011814f09ca12fc2e6868d0af208a48e6800b20a63d448758f1b0a12)) (q (ReplayFast.packedGroup 6 0xb5c01280b7071e01dc0b5837080ef01dc16b83ad004a1a4c30286eb00920c7203bc2d7071e0c4c01280b7079a0dc40a084f700ee03520c0c14109ee06021e6d1290cd6198c2c190e71e8d0e5681e84f704761e8a1b8c6bb05221a5c3d786bd0f521d4c4b687010cb20dc4718411d8cd2047437f438b825606121bfc5f90bfe2d8214ac45f052a05041d9831b07320bfa19ac4390ae502ae27380aa86530ddc8e682b90c4900362ca85970472003218ec185103605ea189d1b300490bee2ed851a851b16b401a866d075e130a0f7c45f09e61a3c0a081ee8247400c146845f09de02a41158122845b08b471840d59c3e0352135c14109ee0c6a10ec529062502ae26a8b94804b00941948fbf015504e60f182bf0bde0c7473040ab8156008401240ab804a0b5c055869b0df902ae05b82d7004a04e41948a8f04d612bc10e84c50a6a0ca450586710a862b5c4f98a4315820d3428c87b70f7e2b243b18759015509ae194821d098a0ddc1548a0b0cfa0cac192826b0d36244c4848697087e0e2a135c3250cfa0ca410e84c50a6a150c34b87a90ea61d9413542b7871e1022135ca9f14e62a2c0558a66842f2a1c5318a6f01562a7a09cc88b004904b629c8013023a43ea070c5bd14dd02ae70582171ff9011602289df0c06298a022c5ff0c022742012c6c5004a183477181e300160afc122404194de3ff454340258d8a34e4012403980820d3c1a68970804b00e4012804509c24542022c039004a0b5c5c6404193a60d444c340399416009416b80b70072010404f80ab141601141928ae7158a2b742d8899c81572a7c537898d14c616c45484041808203840968e31064a195c56485eb134100e650582d7016e0adc505802505ae02dc020803901c204b40558e310292447427b8650825b0c9425740e1a0e6425c7184041808202c61a7834d12fd010684b869705f6264201ccba9004a02dc71881490cfa02c42048833159100963628d3900720094020812d05ae0c94070412d89ce2b72070c4e71521010616b80250072131436281390b32027c50580e1098e19c43d283250e9a2b9c4ce89ef15aa010404483e9079a101a070c4c70ce22d3c4c689df072a00f41d340258072282c36282d708160cd416b8039098a02dc3628a0b081609ac33880251fde14ac2308f9f1f6a170c07f839906fe061c0cb8263025a0c942578df915d21d242ae8799082a184c2a280e10e0504b63389073153e1adc3a486af0f4a15743cc86fb0f16104409688cf0a8a0ffc0d2440b898a169c09c840b14ce0c9456041398a623fbc2308f9f1f6a170c1bf81970272048a2d3c7f7027213b42d3834f069a23a22d3c8fd06a223aa205cba90b4e135421f8671064a1e943a68ad11342102c4f945a7975219c43d2874d09aa10fc53f89e31322102e1d3838f1acd0cd619a84e7230d0cd62738a5c84d7139c1358975069a2622135c35104d5009616b83350d4a0b5c33887a50e9a1e2c20583e9119e1054204838f00491056208832509ce2b62208c4e71519102e205832509ce2b4a205c4e715010cd654f832509ce2b6a01cca0b05ae02dc01c82b7813e0ff451a8e30807300e450582d7016e0adc20583350d2d102e38487a914161c1c0c742b785ae02dc33882b71b721a5c20486550cfa1c141c789a10b5227ca15bc6710f520adc20584230e91102e4bf834d13210ade3d482b705f71eac33886a8856f19c43a48287895e0c94839426b869e2762096ca9f131218fc4c54039816e0b5c01c8a3507fa027c045ca0b1c6101161928abc808345046b383e908722b54056864a807314c450586c506c60b5c05b80450bb610241c7901b0082447c88e87a90f5e1eac39987410d7a022c23091a7007204b40c7c6710e921a945b0412d9fde10241d08399071e176c013843f0c220adc1d285c70446065c01a408ba23e1ebc35e87410f521ccc3d5911d06c604b401cc0390e0e26b201cc671004e10fc205863907ca09ac01c82870d52022a020c4ef199e01046c7412d9752188a022c6c514160d8c16b80b7029236e43d487af0f0e1e0c35e85a705f6011438586610ce5011634986c5016e0b5c1b18a0b0b4e0bec34884610a6204b4208838f1f6a11cc27e80a90d3206a40cb8123008a02dc6dc87af0d7a1b1421f818f0c7104b617d8b61025a2ae41928a5e825b184c0968a59064a2ad2208cdb90f5e1d0420a86a5082235dc5cc45a79b721ebc35e87830f521e1c0a48ba91c621c2c33985a70cc31c34330834d12e625dc0b889788cc32a7c330898a8e1b0d441a78a9f0cc2276a385c7070e13264c4c2470786a20d3c4e846738d2e1ebc35e87410f521ccc013843f07ca18e42058039050e09ac045834f153e15144ed418f8552063a23ac7530e6619c43a4865908ea285c4d98673167d1c168dc8a948e0710fc5aa46fd8d26478478446a98d5207dc1a789e28d6f139c4f343718d6e1bf47d083708d772d2419786ba86e30dc45a0470188ea1bca37ec60108f23e844b9810713a91bd65bd83ab16d51396272874886e31adc30183708de72c2c5c38a17120a2cfa043d0150af6021a378c9fb0bfa2c8a236c54b08d909ce2798f8c809b013413946b78d6e2cf43018a148d6f18042ff8a0680cb184c0e8806481371adc04d46ef81be113a376c0bd21a1107620e8a0f0bfe28ba032c0650ffd) (ReplayFast.packedGroup 6 0xbf61c28b2685f7258c54f42ed920227841968a0285bf251c50e8b0885b70db40e742d988ae17aa16acaa5068e2ce20b8c1710c7d0b0622b916f07f10ace22b85eb13950a6e1a3836b152610b4532427f8a8a05c63c0817084c303c42b9424b9bee1b4c5dd400f8a6e003c21042499f4e2f22116ca9314aa29943fd898e8457100c1bb418f85be063a10dc32f14cd045e298811708ca086a110c46b07dd086610e8748842f2ccc8764207a22a2a7a0aec32f134a2c4c2658b068127024c0ae41f183e200d20f4c34f133506e66de85a11b4106461698304831f08843ce415da24a2932096c08907d2331a058c0b113220d444f14113881a0eda085cf3101e303742284031806207a2008ce5f0021018e00e806280c3118c03040e18bfe3a3a04fc021013d033e2bc82d8802314ec00840638056018a03bc52b01e23e7a027c4f70ad90036006800b004d00b627083930799009e0128313001a004e13385db05f608a48e6824b01b60a6a006c313004a0b5c3498077001a004c445802d096209fc1b8849f025a19e40438613009e009a043ca9f065e033a016c077001a00940ae8260802701dc18982d7016e1a4c00984b106e219e4445849f005a12bc34b80270f5e184c3c186bd010e033a016c077001a0c4c34982d7002609fc016811d231a0092067c931153d024e1978952805b1a4c0128077001a004c18982d704fe222c05b802d009f130c0c884ae805b0e3c1b886790d2612c434b87af0e821e0c35e804f010e12fc0168248810f0cbc19982db031e015e0b88a9e809f0dc433c83a10d2609fc1cc828b082206440438429043a38c2016cd77222d004e00680770b0a0082006c00d06260b5c0dc8207001a00b4189802505ae1aec027818a801b00b418982d7016e1a4c338800d01fa12c41b886370cf20dfc34b87a90ea60e4c1ca847905da2a7c17e8613004d00360168077004a1a4c067800d002615ec2be866b0c1a165c68e80570a060b0413e80930216152a02bcd1d00ae1e72006cff10a6a003400940cf80ee0084103802d004a013c16b831305c602dc18982d7080e020e275841e809f050413584f71ce210ec2ca402d86260b5c02781b9009e0c4c01282d70d7600b40c5404f809e0e3c03b831305ae02dc349808301fa12c41b880cf0cf21a5c3d487af0ea61af423c837f079a0bb454f847105f9020e189811300ee013c44582d706fe18341c780b70d7e087411682190f52085c399875305520dac070827d0d82020c32042198d2e40bc8c08ba517862ed44ee8b7c842f1ea43d787530d7a038431a8639078242b415941139abe390c03b838f0626009416b80b70a6a222c01681130746111c1c082e30d2e1ebc35e87410f521d943a9837f12de085c20f8053078218d41b584c70d81014e7d08479215a0bb453a404f85ae0c4c03b8025016e013c010402d9abe13dc0a091bd02fe0124897802d05a9013e16e80530d761a3c1c18f47225e013a0dcc4e101f9014e6af82dd03720874203821900a6013e0278f5284330b743388f470cee1a5c3d484eb0e91081e44580768217042c0fcc13d02fd015e26c823b0126015a070c0e1065e07e20c8c3990742117c277822b073212ca0aece5f203a045c10c84fd091e0e840ae807b040e1bb41108608801b15f42bd8191001a042c01a4113822616da006c60d012604cc13d827d067600320c8c1b1036e0644049854a842f07e4197821689ab18042ff89f48493092452444c795fe35dc58143718bc217b203bc31300ee0dc2261c2d709da139c496890e895f1354276862d065e2432208c693096201142ff911680ef01dc189802505ae1044257837f05ae02dc14a82e308de10e225fc37b16262c3c2388af2895f0c4c16b802500ee048c2578b4b065e135453f44af8626104401282d706fe01dc091847585c602dc21cd0e9083f38c4352911520e5104616b831300ee009414a843908de02dc208821d21d2107a237cdfb065e1ada208c693004a01dc14a84391fde104433191288873325403b441f85c638c41448407897e101a208c2dd082110567be8fba882311844dd8555035211b42bd83a108173ed423982b10a15101e6ca864513fd0a56279829487ff117c279846e824714c43da81228493294c5228d77149d063e4a688ff120a24e203bc2d7062601dc1bf824905c602dc35d818e86f72c4454f418fa1d238c40c78a3a80ef0a2403b424980ee0c4c01282d7016e0a2412483ff01fa0dec0c543ff85ae0c4c03b8289016e1384124437f883e0cbc1bf863d165d0dfe2ff85f915ed092687482491086063e1e68881031d0926338841f04920cbc81787a906fe2cbc6718af8879b19c41ca87a90d2e19546f343958ea613921bdc60d04d6004c2c883ad0729071e0e38a5680ef01dc189837185ae0d7a171c67b0cf2177c368421d941a0cbc4b2416b8b9e2cb203bc31305ae25b405b816b031601dc505821d0caa19e48c089c116fa0dec5da421d94161a5c0c78e310f5211d41fe418b8d260b8a0b5c31305ae25b401280b700ee282c1b8868f028208745d4816b141619c43d286bd09c21bca0b5cba90d2638c433c85cf164101de31b82d7075a01dc3028aa90dd61794024824b031605ea03bc31305ae009405b807702d60dc635d83710522282c4b6818f8d2e1ea4718818f072628ea03bc6370626)))) (q (q (q (ReplayFast.packedGroup 6 0x23c036813d8a6a09848de408fa20a13dc4f486b103b22f4419a808e80db03ec0a084f7095a06040368035067a0df42ca82410b1d045e0c784f7237a182c036803506120e5c120859480c3045c0ed811700c20044882822b06ae2a945cf85e50c0a2da45c48a2b13d2420c6fa84c905d1045e008822b022e1a3411485db239a004c2bc905304220814141803506120df42c786b1045205443128f51062a059c22881471ad605dc2b9411780c208ac8828bd1220a2f2408b91051bea2ce42e889e903b20c7a08bd105146503e625882ed06d2049c1ce80f8819308ac2384061802214c47b680110d6a2a94030868d0452176c2bc80c9225a4712030c22b00221ad45b4813d09fa017408b8061083a19d459c8bd113962f24519824916ce17441568089182e0ed45eb413d80221ad41158a8481f714c421540f981120004046ceb50916453c127408b873a07643108d3680c33ad42014057804202c2020c6970f5e1af420b4011802203ec04580930046010421d806103162ed42698679083e03e437840418116441402b80fb00220c1c30285e509a6008c23781db085a2c3402085031bbe11ac1d583650de1010604580fb08de008c10b87a90022015c18386050bca461426980930ce243948168041006a0ac4504813d05ca0862045c08d0286076c045408d8022015c5de406180c207ba008c01101f6139c011808d02da222c112816b086219e421c85fd040d07e630285e5230a4154184803482db023407d80570b6505162108067065e1ae2046c011011a050e69c85e50286027e10881f8811b004407d805715460cc40b689688023004407d84e7004644140ed85e50c0a222c148842d011625b4046850317ce377c718809f075605aa04fc37b0bfa2362046d1050022076c04580fb0046139c14886970f621df42f28605230a222c872902d006a023404f89bb096210f41f7409f81f6441400885e5011a222c0ed808b12da008c27382910d2e1ea4338840704310236020850b00b9022e16590e31d710106247857d0325004607d802309ce015c58f80110d1a08a42ed857906520b0c0a28cf10081004607d8057002216ca020c37f083d004602b80fb09ce44140208011178e027c55184e70ce22e745c3847d085100460118b1f00220ff404f808a8083015c07d802309ce2c7c34b87b10efa1ea43a991050a9a02348e9804116ca09a4281855f05260ed46ee42938dea0ee430c42698c160e6c3668adf091e0d6436f404189ce2c7c34b87b10efa02348e987a90ea6142c134805d0ac225a41988163008109a65318331127908968c185d704ce01540fcc22905260a2c8838276828717943028d391d72050c18483828287084434782770516050c5b8831881f703ec23141db8d1a460c2eb8268834f15dc2e940618a56018207dd105154a03ec882840b034e07e44458ce5039e16ec44586050bca461434782dd207a3e0c11281db2326065c236806d108e0eb418e41db83b62dc41a441cf89c614340e7426984520b0a0d3d10500ae2f444458e73146606d41fc867513d209a451587bf05661be45b689b7162a2d0c0ea81a685670acc5c4426985ba18142f2918520aa0c24134440b81f607e42f2860521ca40b48c2828b04d3125401a41f980ae05c68828bd080231184305805d0736142c56f84730022102c08c817081f7441407d8aa4839f0b7c1b4839d024e35f40e78d0881f7015c882826916d211c407d84c509b6133c23285e503f206d40a0843b063600c4894907504ee11a406a41f98c0a17948c290e5205a00d415881f881f7286c33a8bd1111617943029185167228cc5d789cb03aa32e45b3848f1712116407d85ea84e309c46f0448f86120ac428b4471a20a2a12232cb8503de2e6a134d10500ae39cc5e840fb8bfa2f3a055c6cd0019018613487b480af018423280fb152a015c198816d12b9015e3158329015629dc54686b71cc61ebc3c18056815718ac0558a210c02287a055ca25069a02aa235c29108d638c2055c62b0652008c055846b8d4a2ee2055c291015638c2232c06108c744145df443b8bb6004c11482110ab10ebe2ed8579061243aa0b8c3f1001d05562e8817080c301841d7815480cf019c21043af875e1804218ca05065e278a1d7c4e70046110c218868d0bb615e48e6801304522a74308820504220a0c31980350f360ebc3d582168863008c27384eb02d619e420f438797c235921b5c44306d63eaa0aac06102aa1a342ed8579002608a42e4828304ee0e1c8964155a20a2da40aa8675154905565e485d1167228cc1568155179d01863158329220a0184218860113c510c65528431153501863158061087611f4198843102da2582218c4e70046110c73187af0d7a10c221dc62b220a46c488289e90cea28cc5e4834d0ba2110c31581d91ac90186221862b00c2008c27382910d2e1ebc35e847d004610c631c82a906b20dba030d105179217445cf8171179d0176030843100ba3002216c25b1d8a163a214c67f07fa2f342bb82c08843194c4ff8601165d10461cb839f0515100e606818487f332ac8cf426988be09a421543efa38615921e6c97d020224021cac24b089a34aa1c2c5051cd90e0e16590071f1d0e062a68643089a092c26b850b1bd50db62a9856e86d70db487f433394fa253c1968b14860b257c595832d1531) (ReplayFast.packedGroup 6 0x9e22e8026816700740624093812602cc1e583c3186502ce6c083dd186102be1fc8cab131d026600581e3180e0afc10681390489025e29a8ede81270f4c61b40918c0a0e341fa408f836e06cc07691ce81171b840a98136810f0b5c542408380221b1203bc2bf0bdd01ae3138d7880c30ecc1d891ca80a702e4227404590d6008c1e2818c806325841d589508023347416b8010805b14fc0704023833a35c40ce8c9719dd004e11e817a802301dc0088023002600b430684f702820c6c0478c04805b004c011900b00223efc5424023802200b4106800d1b560044009802d041a003401885b3005a0044009820d001a00c40058023008a0a540c5816b0cf2022a022c093093e0dc404384e70d86398a018cc07012e1a3c066854b05ba40542dc402d8022004c106800b00a600b4734829500620114306905d1f150116005820d1cd2092c226910316be0a546fa81410c1a27a431081d91672272c3a48d9d0ef23ec429e8467008a16542cb857b07da17342628d6506962eea022c3ad1a62035417784c5045900c66d58e690016083414a8df500a61834881803117762ecc5db86130ba21a942fc85770e92174c3cc82510d0500c6734800b041a014c881818f0282183401885950b2e15ec89d90c7047209f413c809704a20cec01a80610c4207647d88bd1035a020c2fc8443085e2cc40ea8d8c806339a40299103031e002c10682951bea10441cb839f1f0600d45258575006213141c7860d13d20764359841b04f6094419d806101fe01140598bd0808b04ec2e98b80805b00440098053005a1834005820d0d1e1134882836705fa0114258824b0ba217fc0358df505be138c2868b731b322f741428d2b05de295448a836b16ee047c14d406b86ce0bec2bb8613038a0fa48a6887c805b004400980530016083404891052026138c286802d006202bc035821f056a08e410a8eb30629023e8de8243048208ec13c879d066e2b1a009c01300ef0044036c88b0511004e0098011041a01dc00686cd1f7e1aec00582e3004601b41bd85b50b4a17e401b825100d610e2036c011041a002c009806d1f7e01dc00686cd0d760b8c2d9820d001a14cc36680231f7e183400586970f521d4c421816b1f420e3c020820680ef004c036869f17a2004c036869f173e004c036869f011e35e4009806d011e02640088fbf0d3e1834005820d0b2a15d45e785f900ed0266009806d0d3e0264059c5f9179d0266009806d0d3e00447df808f071e2e244f482d505ed023e009801100da183410684fd082a0e841cc80b30516096485a408397922a945e781d90cea069a03bcdf517122a9484189e905aa0b02036d105002201b403b8b9b00a616d203bc083004601b48828077036a00440058b9505222e5c5cc86c30d2d020e0369105173d01b688280770a0606d4008800b041a020c006844d049601b45b18b8517762f145b983ab1d8a3752036c20d001a01b2041c08f0106004402985b2811f05c4041c01100ee44140da8083004619ec0298dab011710e42fc820681074414008806d801601b45e44077a20a004410680130d9a00345cf80110026441410686cd001a2f44008820d00261b34006910500162f24882801300220834366800d00db2efc0aa8bce80cf1a9c2c3401380220834009800d220a002c02980450666128c25885d1087e09fc17d405386b23d92009c0131c1e0042022c3710609009e2a0849a802700441068027001a44140058013008a0ccc1b382fd060a055417d4045841a003466c8380804f441400880130132301c5424013804e0044106800d0016004c22691050a1612c426b836722060c1412585ff0ba22f6c6c38bdd05b6305a013c0130022002c013850b09ae0da402e802d01260b8c24f910f01fa110c3d487b10ea61df426e81d703aa07442658906805b049c17e839d039e34243178a54804f1a242f390890d420e6c28240138022004c01383850a0e049c266820d06260e741ca40278026004415f820d03c60c4c87e850b0702154403b401380260e1426680110a0e183c00580271cb2049c07a854d084a34ca013c4cd024e141c045401380220afc10681e300ba43f42854011811e009c00884f70b76004c018888b031e09ac302806c80270044013808f09ee00b409e802d0022023c013814109ee004c006818f01f616ec0188d7302fd00b60088027011e16ec27b803104d6045a013c011005a46cc04780130bca18140ed888b230a0d5c01382110166101c35d8474805b46cc0098067005a011419784d506b900b60098067004e08148d98011011e00b42c28023048e1aec10b87a90ea619c410e87490c3a014c1c98a41065e2bf2033d1b30026019c8d980130022023c01685850d760ebc01182e3010500b68d9808f0026008c00880c9001a084410280b30d76085c3d487af0ea61af40168045065e13540ae402d92da19c43a486f30b5e00b410d81c6816714c427e80b3017a0e6424340c9a366023c009802300220ebc171809f0d76085c3d4875308620324300815d154503264b6841e80cf05142fc8066813f13f402e408f802608ac1af406185c20882009c22b00c2023c2ed809f0025023e04785e50c0a46140308011220a08ac4458123061603e427b826b006201b2047c011220a08ac03080c9031e13dc13580fb006237d408b8b391466)) (q (ReplayFast.packedGroup 6 0x3d61068dab0019035e0e182ae81a7004407b40cb8cea0d3430087be81870b5c0a040a1820226f200fc6051f02179400f4083a0be048a02ac4330196030c6568497190101261c99050803f006c008801f09ee13f406986050092198c2c8858f1ce61b14280820d14560b5c5b489cf14360e3c26280a08093007c27b80d30c0a13f47c480550092163c72182d70b22222c6b9817b221608346af86e30cde0af41a04055803e034c33584fd00aa3d1c2bc84f704b6007c02486050ad6094a02ac8470af201542be804901e9007e06b8083003e15b4298804901a603ec0d5912f030903ee06b804900a2061207ccff50b21035e041856d0a6a034c29886050be60124303818505ae35ca024c08301a6181407c85e501ae16440d5866b0cc601240f28f4681af18142f2823d0c9e112c10680d3008603e47e382d70c920fdc119888b06ee03ec081817f2216004436280d71e5a04241c489a6821300440b08c8f06a61b6a081c6050bca0b5c04180fb0ada14c4445820d230a35cc077810881f718142f2823d0ad6193a07cc5e50106034c30286d70b2206ac2bd80491e0e1b941d140838aa6181404182a70ace1aca041c5e501a607cc445828907ee0b2c2b8848b010503a601788d48107020c06bc019104e203c469889b025a22ea050cce7171102362bd85948117004418b407b8c061ef202fc25d11aa33fa025c2d71549009600b801b004a0c8c4ae402580360b5c54a4017802e004400d8ae08047004437e8aee802f0b5c050805f004a006c00880170d3a1a8c0f6825f0cc61314011807b01ae022c0a5804b1ff2164a045c0110142005c012807b01ae1a8c00d81ed04be1a7433180231caa00440a580a5037a0ed4129407b8d3a198c00d81ed0d4618140904023803600442269075029606f47838716802f028402f801b002e18140f04017804a028407c805f0036004422684e901ae005c03d802301163abc695408b82c6361a011c0111f6e006c28681bd08fe026404581b100223edc011408b8362406a03dc01b002201ec0458f190752094c254850a8117022c6e48cc908023792045c01b00223abc0088fb701f6008e011813080f744ac1dd850d02b20fda00bc01b089a009407c80171e32012c1ed808b22560eec285850d08be11cc246808b0d620e341f9404b809606f403d8d4102a6341a03dc15702c6336a025cd5d02ae361a00bc01b089a009407c861f014a005c0de80e91b0d005e00d844d004a00441d482530a16143425084a72256005c03d8c0d0096043c08e811500c60a3404640f9802228dc1988abe81af10f41ec40a1804a006c00891af1da214dc093813d0a1a212c09881d102063422046c0b717921744575405f804a0044099832d05ae290a012c0111249006e00d805f11f6006c01285ab12810096012808d010e01de0088076811b04dc012c01b12060234012801b12d5023602f83fb011a0b5c044817d024e1094000402585ae1a4c00890c500370b5c06b8abb0022009400d851310a1006e06b8abb010e09540508071003603e406b8abb05ae009404382550f82400c02f8f19028604c400881510112301c22a40a1804a035c55d808705ae095402f861f0b56004422a8131014205440448143028e400c0af816f1d5e2faa0a8c011231229920a3c0110286400c2778eaf17ee056c6444143873a16fa012c0d71576021c16b825500be04c40088331065620c427680250c3e27342d580a1146e022405b82d701ae017c5fc8ccf02ca13bc2df402580e238bc00d80f90049035e16b80d70286051c1918aa4828f050c06b801115dd05160ff82b682870b5c19880111e1104c6098832306560b5c4c741318022267c19882d71301035e06b805f002205f472a869d05ae198c0938131028626644cb899513020eac08283b51a4a17444ce82cb0a1220b478382a6828704c40088ad1002239540988ae50022035c72a82d700be05f40938131020639cc1d583b51a4a174457641038206040451c413186460b5c53f817d05ae0c8c539832305ae395409883ab153504c622b813100be0b5c35184c50d3a19dc191849d0ebe1d4c7fd899081af017c04386a302fa1a7434284c50cee0b5c06b801102660cb4521413380222aca06bc323064e260c5238a49149e115c7fd8131075607aa02fc0bf00be0b5c047c08f0022290c1938a56811f0044191832d1565017e05f808715761a7434280d700be00440a580b9011e38bc099817d0a6a036417381430ba20314222907b11e63b7a0a1c011028504ce0088115126e249419080d985ae245a047c0bf010e1a7433382f502fa14d406c808f049d036605f80870d3a017c33182970afe164a02fc011017e021c06b869d0d0a017c06f80dd0be9017e29a80bf010e035c35981f5036604cc06c805e811f3c6404740d7828a14d434e866715761acc6c8814706ee409c1ad855301ae06547f9414780222a241b0829905462a0a0a2c5350d3a199c55d89eb06d9050e48e8321125d03160628920828300440ef413d8d3a1a8c33186870326141209bc69d0cc60d52091d0b9054a08d208fcdaf1be616846ec41179b62167c6ed405f8832017c7d440f381e604aa07ec2f31ae503ee28685390b0103e61848277043d03d6008863a81c3132468a40d580220772066c01105ae0772064c0110cb9031648983211265) (ReplayFast.packedGroup 6 0x5c05b800700260a1c3628111001a052401d8037153d00ee003811102921b14006853707360b5c01d80170c1602dc0228325154601040634045800e04440a486c5001a0b5c00b80b700260a1c367403b8b56001a01bc32513da2c045734017800e131402e8104802716ac00984c500ba2b0a009c6c500ae002c07a81e304a2005c0098aa3069e186a00bca9f064a07a2009c0370b8a2b92006c0ab00ed001e16b8693001a08340038017004202c416b8693001a001c00b820d089a282c14380b70076004a00bc5310d6616342c483a7015a005a01dc4e70e09004e2688e31024e052451a81151582176c279843f1bd9001e00686c51ff20b5c0068211041a08143628013004200ec505844d016e04540518ac306c6008c34980550a0605ec70b84a9008a0dcc00383390bb6162c0cf8149084602c471840459b22152c71e403b9a1603bc8c94007827e12ac25284a902ea094c049808304e23d1c2ab81bf0672001c022803a8027003436282d70d26004c358858d0b12095400b837306ee0ae4073823d046213dc8f882530c4a0ed421b82088027003410686c5151e0b5c08a81170cd61acc720852906ee04248858012822f1b1416b800d151e045410881170b1e390c1d6811d09ee3fe402a411d8d8a00341bb823d0241045e3628e7f0019041616b84e122a22e32081c123122d03e6025896a81af3e6c36488d68143113433a8be5020a2a52048c5e50425020e0c482f902b501ce220810280e3028454a405f822e047a02ac607071500a6121836e802f008c00b40038006007c83685508007178c00f86a3000613e40ab400380063dc42f180830d3a198c41686650c0a1a8c01480031ed20b5c00f81550122054c2828ba11fa20eb40bd40298bc608f408e400381060b2c7b48a610c0a178c8c2808305ae035c00186e90d3a199c33180f9037620b411e802902f6056470c8d0b0dc60d12014cf691fa218142f1869d0cce461406b805f0689000e3028f690bba178c1da8029230a020c15d822f0d460b3416580d7003e1414872807100e6000c098814b02ba309c4ae8c4d1ab2360c6d4903f2342075c02a85ca82bb41bc0b483bc80e7020c2ee82cd003e178c351850521ca01c41da82d700e609c20adcd1f18160f7469241319b7e36ec09883bc805300a404182cb1ed229820acc0d71b6e0eb2014c5e30d3a199c014815903f201f403f834482b3020c2f1869d0cc6035c00f82d71ed21a8c41681bb047a05642828db7075a05ec7e88b0482b3178c35185dd05ae13fc0118030805300a42b880838bc6007c302864f0106037479b869d0cc6072c41640838c0a178c86d824d0106093a0abc4f103d90556048828e82a745b41c68526822f045c2ce859b1b49042e0e4810a82a30d842a340c7952a276c54b8601016e41cc06380110be21b1a098c4c1037100961cc808c802b009400a410b804a3a9a056c4fd021602b2090c14d02f50416221869481b339a406c40e189fe079a04ac4fb03cd023e04780e1175e179c73480951f8e2e3c5d68ba321b62e940aa8baa812b0b5c5458f6915ae39cc04a40ab841a02aa070c2d7151600448dd408f85ae008c4ab4017802e04844b5407994ca263c04489e080eb17e43a5402580ea004443b8325004901d616b885480e7008c61340498046245a012c02505ae023c01288e505ae038442a807903ce0b5c27a8501098a01cc707804902a101ce03a80730fea1f340988820809309b47c080490f92449c3f1404980ea01cc0828f770092201c3ad86fb0501054603a807310021f6444881318c9a0a02070c02511ca079c28084fb05ae038203cc1e705ae13ec280807901c3008c3ee407983ce131428084f505ae01e402587c9011f09b4547407986a201e437b8755011e041c23b845700461f82047c9171ff620fa03cc07500e60a048b581a4804b009446388e505ae079c2628075011e038403c80230fba13c43f0845d0a8214543b387610932054a03cc85500f201d47b087670eaa079c2628e531eee137c08387c904ae04c2070c08f00461f8a047c8bf03ce13fc1368e69029e131403a807900e605443b686fb01c2055c4518e530502023c70c880482af079c27f88af0a82117473481e709fe05443b38761098a01d403c8e53071e176424c88cc81c305443b38761107e20e42a080e102a7436c466415180ea01e47b08dff1145009603a807311ca079c16b804b004a2a543f38e6909fe22c45bc826d0d664174296880911260a0472b8522804b012c16b8151004a4174408415184da1acc8a6852d10aa22bc0f384c500ea01cc08382810dee1d5423c8fc3011f023c734813187261f62047c3931121012e16b8022804b0b5c1364023804639cc0474023804a008c191832b0096436c73e86870262054454f413180460c8c09841519536055453f4025829e009401183230656179c025402382a2053c0114151829e179c00b41399cbe39d404380110271051e01a82631821050e2138aa2827b2d7c6d591b0826f0f344f0413388c2154a05cc0b908a504c616b8aa2825b104c22641279c62004488e41238642005a03dc34d00f5048619280d8823b3d0c0dd409f90e6027a08ac0110df903f6008889c81df03bc07e405d90e60172031c02f00c5043e05b8518821319ac0fd41038c06359a07dc5fb04dd03de15485ff0db9))) (q (q (ReplayFast.packedGroup 6 0x34ac1ef8d2e800f39d40068007007e015a003ce75001a001c2c58028800f05c429c86b10b9a39d4006900317de006c0b2844d004a0b5c0158007004e00f401b8273180e028c0c583e90dc2330c0448136807b00345f78e7501f100de01385cd0056001c73a800d05ae1ac400d8bef200600dc551803d1dc6045201ec165089a022400082ef195d00de1c78e75001a0b5c0b886a720062fbc00d81650bfe00dc54a8675069e043c7d582a904c900de73a800d05ae05c4353853920062fbc00d8165089a00dc03a82650cea0d3c07b40378d4e02bc03c8036804f39d429c80c6800f14e473a80c7001a2fbc29c8e7505ae1ac401281710036400c01e8f8d04e613140b591990146062c0b48027014e001c0328100804f00340b88e7520062fbc00d8165089a009c693403d9cea003416b85390d62006c5f7845f0742406c04e86e700ea0dd41288675069e0cdc0e0808a806f04c43bf402b85ae39d406a401b8bca003473a801b005309cc02b401b9cea006c279805680370e8400690031cea3e1c0b8805700521a2c0c6800d200618148168f8702e2006c22f8bef002212f425c801300fe02d405d8f3705960542014c00d200618147c38bef0c8e014c37786290b81006e133819b07660634888400d9cea015c22f8e7500b200a40288e5f008e043400d8399001a08141068277088e453c084807d016a05540a6814908a206240518089087e0fa4661400d80b2006c1cc8e75021a046c0238029002209dc00690f0805300ac014808d09e60c6c894402980521b340464029805239d40438e750052046c06a402980b239d4025816b00360e64279802b006e00a48d1830f007a00140408e7100c204a41b9403d805639d4025816b09e6060a014ce750056012c0b584f3030639d4015804b02d60164086811909e639d401b8165089a006c1cc845f1c42020401a84f3063639c423d8e7502d20ecc014862106ee08dc02f4029805208ec10a81fc806f15cc0788182805700440158e5f1d5d00ae0088eaf0232034c07580591cea028c015857d0a9601f401e402b80b20044757801b0732046406980eb08be00ac03e830d096a0fd40cc402b9cea028c02c80111d5e006c1cc811902e613cc06980eb08be00f401581a9028e12d425b901b006e062c0a980f9018e0fa40448cc517e60f2465f41539cea024a01ec6a500360e6473a845f041e111c03f8155029a06241f4803d02121834373403d82a619d401e40d380221b34757408d9cea015a045c15d02e9016622f86b1090a120402c808b05fe0234335857d00223abc6c883fe8117016407584850d620144045858f0cd636442a5408b80b214e40b886a7090a14dc2988e750b9a083460682d7015e0a742f285db047e0594226816302d20ddc03c80d302c2022c30980a280b339d4240831b0d6212142ca858f00b209040c1405982d6090402c408180fa020478740d382b6113403c8d7b18660f547ee80d282eb05a40ba80a2821f043c08f401f803e2ada0bac15f034d054e39b81528283007c0494139803e0082045c6a702ca35940a0401f827a3dcc03680a300ea3efc0ba8449003d009e1f480f8803f36ac35280d30282022c00583e902d2233c2bb861313ba1e1401380c9003e04e458b417582ea3ec209ec5f7027a01b455b413187d2028a073c0e7011204c20cecd231a360ee46964123817e048c0ce820b05ae10920cec0bf05ae06740cfc075020e031a0cec12301d1063e2f3863a8267005c02b4123812a04cc0c741018202048a099c0ff012a04cc02b410182020472099d003026643420cbc197078a0f0c61b419798620f746c2410fa042043a0cac05502e212220c9c0f50a82020a0c7c1e500ad0636287854e8317143c1f9408f8a42023a0c4c525011d06161f8808e83031524047417f832e023a0bec195011d05d6297808e82e314ac047416f8a52023a0b6c467011d01ee33a807a8207008c08140c5802203120abcbe3070d03ce02880f2818b008c06240b78022469203cc67500f22f62055c0ab02ad01c68a380b6800f001c0384079800e01e209bc007026d05ae003896a827b001c09e4169800e2f220b3c007049102be00380ae82cb001c1254163800e10720b0c0070621029e00380a682bf001c0ec415d800e2d7a0adc00716d1056600389e882af001c5154155800e226a0a9c00710a10536003880e8293001c46e4145800e239a0a1c00711c104c60038abe824f001c5074123800e2992090c00716c5047e0038b52823b001c4d54117800e26f208ac007145d043e0038a228213001c4134105800e2f4207cc00716cd03d60038bbe81df001c57740e9800e2e22073c00713e1031e00389ca816f001c4f040b1800e267a055c007058a2d7a051c007179d024e0038a328107001c5cf40778cea1ef43aa82cf027605148844075800e2a9202ecfd1057a0534074834280af001c07c405588c2023a022cb8300ea2e1a003c011000d0106239808e8077147c0474037a192023a00bc01703cd007e33a83470f6d006e2798f44802f14042f3801a802704fc25b81f0801b181400f85e503c1001e0038e730d89001e05b82d7050e001c0098017001a00dc02081431c6219f401d4041864a00ec2fc8aec807738c432b81491592339c2bc838f0d9500de14386c5153e043c1928ae70c023efc4f6400d85ae) (ReplayFast.packedGroup 6 0x1400a800116f200ac0f384c508f20e3c0174025800a0054015800f03ce13143ab8741176a174469783e5004a1132016c005002a334434e8663005a110c21f80311ff21642018c60b16a900b60028e6903ce05e40bb8cd11ce600545de8005005e0e3c34e86630022005c00681e7098a000421e802d159e26d45b58b4105a6182c8ae84ba805f3fe4013402d800a10f4016869d0cee198c0088001001e079c262838f1d8a00bc37a8b3d158a335c30583030b2208cc687402f805e0eac5e3402f8f8e156c681402d86ee00ac22182cb002e00340008b87020e2722015c123002e00340008b79020e26fa00ec2d700020074017812a80531a0430985770756168a00bc377002e46bc0268cfb000a0b5c000820b012d005e1bb82bf000a46bc1b983770532079c00b804301b60a7c0fa81ae804f0014288869c802f001400090db0bce4414009c63b0066018a006ce73002e001486d82d70026082c54a8001001a29ca00bc2d70002005c1c98a72802f0b5c533800f05ae00045398017004b0e3c005c0051cfa179c005401785ae000c00a800d1529005600b8004801b001400681e7098a0b5c53f8aa31536110c010401385ae0122006c00505ae008c06c40018002005400680130736406a009c0050002079c006847f0d6609d41bb4001800a079c00684ff012a0004783801100261b52000c2d7004600341cd80008027001486d85e90a11000600281e709fe0054000800d21b63b1424180951ce61b6447d80311a3e33040d18d80801b00142f38377000a1a7433290db002a079c16b84ff012a000416482cb00263c6479983b5047a1f0406080410046429422686d9001a06746c48ccb23aa366a009c00505961a74332905f03ce13fc04a80010296009402090af0e2e429422686d90025009600282b90d3a199c82f8fbf1b22436c00a81e705ae13fc05480b30c7609dc7b380ed0685004e052800d0025007e15083dd079e0f0c61f40199bb20efc62d4015800a02546a740139b9637bc1eb8c58801f436c002400d9a1a2572005c66319e100260f380048007000c00240078bce00160668005002a001c005800e800f04e473982d7000a000405780070cca00240b18019014605643df874f010603d408280f90126031c318808907ce0fa40b881890026061c006401985ae0062004c0050222003a003c00f000a15e42ed800704220814004902d028a02f4131866e8013003c00281110272001c102821103fe0b5c05780110d6216340ac800500ea051407c809301de002403d82d301fe454a003c00f0bb600140888e73003e0b5c09c80af0002466420486b1089a05941c783a107320b0c80d80a302b201e411187bf01f21d3c07d8055028a001a00fc0050222058a00cc67500e9003e00c800f0596007c3028eb90bca401a00cc00510b2003e02b800f0156007c0af8621000a05a409c80a30d4a0b5c0508011013202bc00c8104801f007c0af8621000a000409c839b10e61b34305809b15be083410883b5021a00d40078185032642940b38de2803f001400ac001026639cc00a8005013e04ca00ac011015900361a89000800f00d40bf8014800b001c0668fbf003e0b9c074800502b2003200fc0c7019a02fc09c400d801a020c03a806b05b1003605185fd001a007c012806d00e100960488092803f028c2fe800d058a024a006c0a30bfa007c08a80250d561ab4005800c804b007c06140219f42380c00d401f8bf2028a00dc3ab0ba20f8200cc1650ba23592009c7bf0efa03fc00987bf0e9e03fc02a8171032a1234262838f02ca3a2420281a307ce045c016803a802711043ff8067002500561fa8188802701540b8917c801b0b1408280a30bf205d412881e2800b001400680210ad2015a006c00700020b9c0648005003e05041a6867500421ac400680a30d4a182c09e87bf00961dac0b584f70ada14fc2ea80f8801b05b40c0817d011d00160028e73019900160828011000e0b9c06a8001000e004c0ac8093000a19d417380af0c021ef416780e901de116416982f103fe00340b48301014500160ac80070cea0b9c05780930c021ef416780130002001407480c7028603bc07a82d305e207fc1018201001a05a42e88dc708863f7409d82271aca275c0df81d30722116c30b86150029004e003800105ce067c074400d81961d3c17380af028a031c03b919908121314358860b071e049407c807301e9001e16b8074800b05bc0c0804f00ad000673a800d20062fbc00d844d02ca001c04684f3007e09cc358817107420e640008591004e028c0c580cf1bd2152c1f4815480030004006808d04e60e6401f817109e6397c0038e7520062fbc00d8165089a117c002820d203633340098019081e0b1a00cce75001a2fbc801801b089a0594003808d04e600fc0b88399000a397c000820d203633340098d6105ae02bc5f0814f092237a405180e502c61a9c1f583e9023a048408f812701ae3eac15580850216158a009c13f23f209dc6ba81a102990016006808d04e600641cc8277027e0034046803f02e209cc279900308be06347104001801a02341398399074239d472f84f3000e400c5f7801b02ca1134008845f1a5e00946958019078e347c0028d11004e004c66d820d1c0e000418180e70161009e006808d007e1ac427980070b22033c09a4025981e)) (q (ReplayFast.packedGroup 5 0x299a00ec00521b600142f3801f0992124400e801115ca0eac01085d11bb20e3c1c9825b19e22b0200fc01115a2466c002401d8022000c5764009800a000c00d85e70011006e0008b36801300140008019001e002427c8b1709fe2c2c22b82d706f213140088b2d1566295c1d580210ba20b4c6ec838f0726096c6788b6117c600a200cc00500020b5c02585e7020624da00bc44317bd004e34e8004801b0b5c00080b71529002e00082d7002228b2000c0050002005428e80050032004c1c9838f1cd200140088017001a079c26285e70016009c4d68b45158207fc0c84013800a00641c780131f7e39cc0008015001e005c16b80390036110c58d8b7d0ba2179c005844d0782055a00dc0010039006600d8001003200767398b868037001400080191cd22dbc0028013088600640008fbf05ae005c01c8e73001e003433a81e7098a2df400d80450e7d006600280131ce639a400b80191392005c22189b9000a003c00b81e7098a00844e04019800a00647df8e730022003433a81e7098a452425d87550cb60b4c57681f713e5006600285e7000a00640ff8017001a079c262869d0cc60bac17785910bee108c09d40198032001400681e7098a45243ab8741020e07fc0098fbf1ce600540078001025e007c003869d0cc60074034817907c60e942c8802706ee04b4019862111aa08dc683805f1a62344c68881cd03a610d402d401d8022003c00b817b003a18ea00fc00503fe004400780170049006600281ff0022003c00b8019003e0096016817b003a063a00fc005001a041c0ff8e73002a005c16b8001000e1a743318591004e182c09683ad19b5006600285e7005d004e0028e690022000400a800f002e00340f384c500562de44df85e71cfa19dc00c802d003e11e43a88723004a05ec0978031097607fc0094031800a004400a800f001a079c262865f05a62b2c249849c804b00140f384c50056000400a8b791cd2179c00c802d003e11e43a88723002239f43338d910cee005c1b189bf029e003c00682d7081a00741db863b032e07fc07980d10976038c32f82d31596124c767849c803f003c00b82d700020e3c1e783d1003e044c60a4019800a179c00a800116f239cc7348011001e005c16b80250062103400e83b70c7607fc01a838f0726002c2268b4d16a2174400c4035800a005c00a89bf00022de40158e731cd20044007800d03ce131423c84bb0eae0b4c3a08acb15b2006c56e403182f600be00280111f7e1a743338e691fa20cfc02e8376804b00147398e6903ce05e400285e7000a01a400a800f03ce13140188757004a1d045c88bb1005e0eac1c783e28063) (ReplayFast.packedGroup 3 0x8800f0002001c0378003002a002422980048013005400182d70015001e001801505ae001c0058004800f00341068007000600540044001801a08340038003002a000400c800981720022000c015001a000c16b8e2f01ba0002006c007001a16443318012801b0054001860b0019002600485f4801b003422680170009006616b800180020012004c0df0011002e006844315462bb4190801a8003008c00089170886002a000c0010189002e00080fc801300041684005800a002400c80e10015002600290db000a0b5c0018009003a0c8455180191536174473485e714fe13241d580211bb20e3c1c9825b19e2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27400 : (runProg 6 (evenMask 217) (s27400,get4 s27400 0) p27400).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1.H3 := by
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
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
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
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
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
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
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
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
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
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
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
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
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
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
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4538 := (m.poolC true [37, 52] [2] 1 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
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
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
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
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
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
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 10] [60] 0 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [60] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 34] [60] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6673 := (m.poolC false [39, 43] [57] 0 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6681 := (m.poolC false [39, 51] [57] 0 0 (by decide))
  have Z6683 := (m.poolC false [39, 51] [60] 0 0 (by decide))
  have Z6685 := (m.poolC false [39, 54] [57] 0 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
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
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h28 h36 h46 h63 h64 h79 h80 h84 h93 h94 h100 h103 h114 h117 h127 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u92 := (R u28 Z1394 28)
  have u29 := (R u93 Z1447 93)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s27400 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4079,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z869,Z5244,Z869,Z869⟩,⟨Z1931,Z6735,Z1931,Z1931⟩,(R u62 Z2787 62)⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4442,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1132 7),Z5390,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2175,(R Z6902 u80 80),Z2175,Z2175⟩,(R u57 Z3033 57)⟩,⟨⟨Z452,Z4782,Z452,Z452⟩,⟨(R u28 Z1347 28),Z5610,(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2287,(R Z7074 u80 80),Z2287,Z2287⟩,Z3471⟩,⟨⟨(R Z596 u92 92),Z4937,(R Z596 u92 92),(R Z596 u92 92)⟩,⟨(R u65 Z1694 65),(R Z5784 u117 117),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2548 121),(R Z7469 u80 80),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3784⟩⟩,⟨⟨⟨(R u65 Z24 65),Z4219,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u84 Z945 84),Z5295,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1975,Z6757,Z1975,Z1975⟩,(R (R (R Z2872 u103 103) u117 117) u127 127)⟩,⟨⟨Z297,(R (R Z4552 u63 63) u127 127),Z297,Z297⟩,⟨(R u71 Z1171 71),Z5415,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2220,(R Z6937 u80 80),Z2220,Z2220⟩,(R (R Z3121 u92 92) u122 122)⟩,⟨⟨Z486,Z4810,Z486,Z486⟩,⟨(R u28 Z1395 28),(R (R Z5631 u63 63) u127 127),(R u28 Z1395 28),(R u28 Z1395 28)⟩,⟨(R Z2344 u125 125),Z7154,(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3550⟩,⟨⟨Z657,(R (R Z4965 u63 63) u127 127),Z657,Z657⟩,⟨(R u114 Z1758 114),(R Z5819 u117 117),(R u114 Z1758 114),(R u114 Z1758 114)⟩,⟨Z2632,Z7603,Z2632,Z2632⟩,Z3831⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4284,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z1012 84),Z5325,(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨Z2044,Z6857,Z2044,Z2044⟩,Z2916⟩,⟨⟨Z334,(R (R Z4648 u63 63) u127 127),Z334,Z334⟩,⟨(R u84 Z1220 84),(R (R Z5463 u63 63) u127 127),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2240,Z7017,Z2240,Z2240⟩,Z3351⟩,⟨⟨Z529,(R (R Z4858 u63 63) u127 127),Z529,Z529⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),Z5722,(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨Z2402,(R Z7197 u80 80),Z2402,Z2402⟩,Z3656⟩,⟨⟨(R u7 Z716 7),(R (R Z5050 u63 63) u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u36 Z1823 36),(R Z5863 u117 117),(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨Z2659,Z7798,Z2659,Z2659⟩,Z3878⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4330,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1077,(R Z5369 u117 117),Z1077,Z1077⟩,⟨(R u121 Z2115 121),Z6884,(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u57 Z2948 57)⟩,⟨⟨(R Z386 u80 80),(R (R Z4729 u63 63) u127 127),(R Z386 u80 80),(R Z386 u80 80)⟩,⟨(R u121 Z1277 121),(R (R Z5493 u63 63) u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u36 Z2256 36),Z7051,(R u36 Z2256 36),(R u36 Z2256 36)⟩,Z3424⟩,⟨⟨Z557,(R (R Z4897 u63 63) u127 127),Z557,Z557⟩,⟨(R (R Z1604 u79 79) u127 127),(R (R (R Z5749 u63 63) u117 117) u127 127),(R (R Z1604 u79 79) u127 127),(R (R Z1604 u79 79) u127 127)⟩,⟨(R (R Z2477 u46 46) u64 64),Z7285,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3719⟩,⟨⟨Z784,Z5206,Z784,Z784⟩,⟨(R u36 Z1839 36),Z6681,(R u36 Z1839 36),(R u36 Z1839 36)⟩,⟨(R u84 Z2701 84),Z7830,(R u84 Z2701 84),(R u84 Z2701 84)⟩,Z4015⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4095,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u114 Z899 114),Z5261,(R u114 Z899 114),(R u114 Z899 114)⟩,⟨(R Z1949 u46 46),Z6740,(R Z1949 u46 46),(R Z1949 u46 46)⟩,(R u126 Z2813 126)⟩,⟨⟨Z267,Z4460,Z267,Z267⟩,⟨(R u7 Z1141 7),Z5395,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2185 u122 122),Z6913,(R Z2185 u122 122),(R Z2185 u122 122)⟩,(R u121 Z3048 121)⟩,⟨⟨Z462,Z4788,Z462,Z462⟩,⟨Z1379,Z5615,Z1379,Z1379⟩,⟨(R Z2292 u100 100),(R Z7078 u80 80),(R Z2292 u100 100),(R Z2292 u100 100)⟩,Z3500⟩,⟨⟨(R Z620 u29 29),Z4945,(R Z620 u29 29),(R Z620 u29 29)⟩,⟨(R u65 Z1701 65),(R (R Z5788 u63 63) u127 127),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u114 Z2599 114),(R Z7480 u80 80),(R u114 Z2599 114),(R u114 Z2599 114)⟩,Z3805⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4250 u63 63) u127 127),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z952 84),(R Z5307 u117 117),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u7 Z1986 7),Z6762,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R (R (R Z2877 u103 103) u117 117) u127 127)⟩,⟨⟨(R u7 Z306 7),Z4580,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1182,Z5433,Z1182,Z1182⟩,⟨Z2224,(R Z6941 u80 80),Z2224,Z2224⟩,(R u62 Z3183 62)⟩,⟨⟨Z490,Z4828,Z490,Z490⟩,⟨(R u28 Z1401 28),(R (R Z5637 u63 63) u127 127),(R u28 Z1401 28),(R u28 Z1401 28)⟩,⟨(R u126 Z2377 126),Z7161,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3606⟩,⟨⟨Z683,(R (R Z4990 u63 63) u127 127),Z683,Z683⟩,⟨(R u36 Z1771 36),(R Z5833 u117 117),(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨Z2643,Z7615,Z2643,Z2643⟩,Z3859⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4296,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z1019 84),Z5343,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z2072,Z6864,Z2072,Z2072⟩,(R Z2926 u128 128)⟩,⟨⟨(R u7 Z338 7),(R Z4696 u117 117),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u84 Z1225 84),(R (R Z5472 u63 63) u127 127),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u36 Z2244 36),Z7027,(R u36 Z2244 36),(R u36 Z2244 36)⟩,Z3372⟩,⟨⟨Z543,(R (R Z4867 u63 63) u127 127),Z543,Z543⟩,⟨(R u62 Z1515 62),Z5730,(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨Z2428,Z7225,Z2428,Z2428⟩,Z3672⟩,⟨⟨(R u7 Z723 7),(R (R Z5055 u63 63) u127 127),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u36 Z1827 36),(R (R Z5868 u63 63) u127 127),(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨Z2663,Z7808,Z2663,Z2663⟩,Z3975⟩⟩,⟨⟨⟨Z141,Z4342,Z141,Z141⟩,⟨Z1088,Z5373,Z1088,Z1088⟩,⟨(R u121 Z2123 121),Z6888,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u121 Z2961 121)⟩,⟨⟨(R u1 Z398 1),Z4734,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u28 Z1291 28),(R (R (R Z5505 u63 63) u117 117) u127 127),(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨(R u36 Z2260 36),Z7060,(R u36 Z2260 36),(R u36 Z2260 36)⟩,Z3430⟩,⟨⟨(R u28 Z563 28),(R (R Z4902 u63 63) u127 127),(R u28 Z563 28),(R u28 Z563 28)⟩,⟨Z1614,Z5754,Z1614,Z1614⟩,⟨Z2485,(R Z7298 u80 80),Z2485,Z2485⟩,Z3738⟩,⟨⟨(R u1 Z823 1),Z5214,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1879,Z6713,Z1879,Z1879⟩,⟨(R u84 Z2710 84),Z7835,(R u84 Z2710 84),(R u84 Z2710 84)⟩,Z4030⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4119 u63 63) u127 127),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u114 (R u84 Z906 84) 114),(R (R Z5267 u63 63) u127 127),(R u114 (R u84 Z906 84) 114),(R u114 (R u84 Z906 84) 114)⟩,⟨Z1961,Z6744,Z1961,Z1961⟩,Z2825⟩,⟨⟨Z289,Z4519,Z289,Z289⟩,⟨(R u7 Z1148 7),Z5400,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2189,Z6924,Z2189,Z2189⟩,(R Z3069 u127 127)⟩,⟨⟨Z476,Z4794,Z476,Z476⟩,⟨Z1386,(R Z5621 u117 117),Z1386,Z1386⟩,⟨Z2310,Z7102,Z2310,Z2310⟩,Z3506⟩,⟨⟨(R u93 Z631 93),(R (R Z4951 u63 63) u127 127),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨(R u36 Z1714 36),Z5799,(R u36 Z1714 36),(R u36 Z1714 36)⟩,⟨(R (R u114 Z2608 114) u122 122),Z7508,(R (R u114 Z2608 114) u122 122),(R (R u114 Z2608 114) u122 122)⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4256,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z997 84),(R (R Z5311 u63 63) u127 127),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u7 Z1993 7),(R Z6786 u80 80),(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z2897⟩,⟨⟨(R u7 Z316 7),Z4595,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1205 u20 20),Z5441,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2232,Z6955,Z2232,Z2232⟩,(R u126 Z3207 126)⟩,⟨⟨Z503,(R Z4834 u117 117),Z503,Z503⟩,⟨(R u28 Z1410 28),(R Z5648 u117 117),(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨(R u126 Z2386 126),Z7166,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3613⟩,⟨⟨(R (R Z701 u80 80) u94 94),Z5019,(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,⟨(R (R Z1813 u100 100) u103 103),Z5844,(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨Z2647,Z7626,Z2647,Z2647⟩,Z3863⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4308,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1023,(R Z5348 u117 117),Z1023,Z1023⟩,⟨(R (R Z2079 u100 100) u103 103),Z6868,(R (R Z2079 u100 100) u103 103),(R (R Z2079 u100 100) u103 103)⟩,(R u57 Z2935 57)⟩,⟨⟨(R u7 Z343 7),(R Z4712 u117 117),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1232,(R (R Z5480 u63 63) u127 127),Z1232,Z1232⟩,⟨Z2248,Z7037,Z2248,Z2248⟩,Z3384⟩,⟨⟨Z547,(R (R Z4875 u63 63) u127 127),Z547,Z547⟩,⟨(R u62 Z1520 62),Z5735,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R (R (R Z2452 u79 79) u103 103) u127 127),Z7266,(R (R (R Z2452 u79 79) u103 103) u127 127),(R (R (R Z2452 u79 79) u103 103) u127 127)⟩,Z3707⟩,⟨⟨Z771,Z5197,Z771,Z771⟩,⟨(R u36 Z1831 36),(R (R Z5872 u63 63) u127 127),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u36 Z2672 36),Z7813,(R u36 Z2672 36),(R u36 Z2672 36)⟩,Z3988⟩⟩,⟨⟨⟨(R Z189 u100 100),Z4362,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z1102,Z5380,Z1102,Z1102⟩,⟨Z2136,Z6893,Z2136,Z2136⟩,(R u62 (R u57 Z2966 57) 62)⟩,⟨⟨(R u65 Z422 65),Z4742,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1313,Z5598,Z1313,Z1313⟩,⟨Z2271,Z7064,Z2271,Z2271⟩,Z3446⟩,⟨⟨Z568,Z4927,Z568,Z568⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),Z5766,(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,⟨(R (R Z2505 u80 80) u128 128),(R Z7302 u80 80),(R (R Z2505 u80 80) u128 128),(R (R Z2505 u80 80) u128 128)⟩,Z3753⟩,⟨⟨(R u65 Z847 65),Z5220,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1902,Z6723,Z1902,Z1902⟩,⟨Z2741,Z7847,Z2741,Z2741⟩,Z4044⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4201,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z938 u20 20),Z5282,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1966,(R Z6749 u80 80),Z1966,Z1966⟩,Z2837⟩,⟨⟨Z293,Z4542,Z293,Z293⟩,⟨(R u71 Z1163 71),Z5410,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2210,Z6928,Z2210,Z2210⟩,Z3105⟩,⟨⟨Z481,Z4800,Z481,Z481⟩,⟨(R Z1390 u92 92),Z5627,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2323,Z7147,Z2323,Z2323⟩,Z3545⟩,⟨⟨(R Z647 u79 79),Z4961,(R Z647 u79 79),(R Z647 u79 79)⟩,⟨(R u114 Z1746 114),(R (R (R Z5813 u63 63) u117 117) u127 127),(R u114 Z1746 114),(R u114 Z1746 114)⟩,⟨Z2613,Z7557,Z2613,Z2613⟩,Z3827⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4275,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z1003 84),Z5317,(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨Z2030,Z6809,Z2030,Z2030⟩,(R Z2904 u64 64)⟩,⟨⟨(R u71 Z321 71),(R (R Z4619 u63 63) u127 127),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u84 Z1213 84),Z5459,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2236,Z6988,Z2236,Z2236⟩,Z3322⟩,⟨⟨Z518,Z4850,Z518,Z518⟩,⟨(R u93 Z1485 93),(R (R Z5652 u63 63) u127 127),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u126 Z2393 126),Z7170,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3645⟩,⟨⟨(R u7 Z707 7),(R (R Z5028 u63 63) u127 127),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u36 Z1819 36),(R (R (R Z5849 u63 63) u117 117) u127 127),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨Z2655,Z7724,Z2655,Z2655⟩,Z3874⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4318,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u93 Z1054 93),Z5364,(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R u57 Z2089 57),Z6875,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u57 Z2943 57)⟩,⟨⟨(R u71 Z364 71),(R (R (R Z4720 u63 63) u117 117) u127 127),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u121 Z1270 121),Z5489,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2252,Z7047,Z2252,Z2252⟩,Z3390⟩,⟨⟨Z553,Z4886,Z553,Z553⟩,⟨(R u93 Z1580 93),Z5744,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2461,Z7275,Z2461,Z2461⟩,Z3713⟩,⟨⟨Z779,Z5201,Z779,Z779⟩,⟨(R u36 Z1835 36),Z6081,(R u36 Z1835 36),(R u36 Z1835 36)⟩,⟨(R u114 Z2694 114),Z7825,(R u114 Z2694 114),(R u114 Z2694 114)⟩,Z4007⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4428,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1124 u94 94),Z5385,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R Z2162 u46 46),Z6897,(R Z2162 u46 46),(R Z2162 u46 46)⟩,(R u57 Z3020 57)⟩,⟨⟨(R u65 Z430 65),Z4749,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1339 u94 94) u122 122),Z5605,(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨Z2278,(R Z7069 u80 80),Z2278,Z2278⟩,Z3456⟩,⟨⟨Z587,(R Z4933 u117 117),Z587,Z587⟩,⟨(R u1 Z1663 1),(R (R Z5773 u63 63) u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 (R u114 Z2535 114) 121),(R Z7457 u80 80),(R u121 (R u114 Z2535 114) 121),(R u121 (R u114 Z2535 114) 121)⟩,Z3759⟩,⟨⟨(R u65 Z854 65),Z5238,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R Z1923 u103 103) u117 117),Z6729,(R (R Z1923 u103 103) u117 117),(R (R Z1923 u103 103) u117 117)⟩,(R u62 Z2774 62),Z4058⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4082,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z881,Z5245,Z881,Z881⟩,⟨Z1937,Z6736,Z1937,Z1937⟩,(R u62 Z2792 62)⟩,⟨⟨Z247,Z4443,Z247,Z247⟩,⟨(R u7 Z1135 7),Z5392,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2177,Z6909,Z2177,Z2177⟩,(R u57 Z3034 57)⟩,⟨⟨Z453,(R (R Z4783 u63 63) u127 127),Z453,Z453⟩,⟨(R u28 Z1349 28),Z5612,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨(R Z2289 u100 100),(R Z7075 u80 80),(R Z2289 u100 100),(R Z2289 u100 100)⟩,Z3472⟩,⟨⟨(R (R Z597 u80 80) u92 92),Z4939,(R (R Z597 u80 80) u92 92),(R (R Z597 u80 80) u92 92)⟩,⟨(R u65 Z1695 65),(R (R (R Z5785 u63 63) u117 117) u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u114 Z2589 114),(R Z7471 u80 80),(R u114 Z2589 114),(R u114 Z2589 114)⟩,Z3789⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4236,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z947 84),Z5296,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1976,Z6758,Z1976,Z1976⟩,(R (R Z2874 u103 103) u117 117)⟩,⟨⟨Z298,Z4555,Z298,Z298⟩,⟨(R u71 Z1172 71),(R (R Z5416 u63 63) u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2221,(R Z6938 u80 80),Z2221,Z2221⟩,(R (R (R Z3123 u92 92) u122 122) u128 128)⟩,⟨⟨Z487,Z4811,Z487,Z487⟩,⟨(R u28 Z1397 28),(R Z5634 u117 117),(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨(R Z2345 u125 125),Z7155,(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3566⟩,⟨⟨Z663,Z4982,Z663,Z663⟩,⟨(R Z1760 u100 100),(R (R Z5822 u63 63) u127 127),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2634,Z7612,Z2634,Z2634⟩,Z3833⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4286,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z1015 84),(R (R Z5326 u63 63) u127 127),(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨(R u36 Z2047 36),Z6858,(R u36 Z2047 36),(R u36 Z2047 36)⟩,Z2920⟩,⟨⟨(R u7 Z335 7),Z4666,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u84 Z1221 84),Z5466,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2241,Z7022,Z2241,Z2241⟩,Z3353⟩,⟨⟨Z535,Z4861,Z535,Z535⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),Z5723,(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,⟨Z2406,(R Z7198 u80 80),Z2406,Z2406⟩,Z3658⟩,⟨⟨(R u7 Z719 7),(R Z5052 u117 117),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u36 Z1824 36),(R (R (R Z5865 u63 63) u117 117) u127 127),(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨Z2660,Z7799,Z2660,Z2660⟩,Z3879⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4334,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1079,Z5370,Z1079,Z1079⟩,⟨(R u121 Z2117 121),Z6885,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u121 Z2955 121)⟩,⟨⟨Z387,(R (R Z4730 u63 63) u127 127),Z387,Z387⟩,⟨(R u121 (R u93 Z1279 93) 121),Z5500,(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨(R u36 Z2257 36),Z7055,(R u36 Z2257 36),(R u36 Z2257 36)⟩,Z3425⟩,⟨⟨(R u28 Z558 28),(R Z4899 u117 117),(R u28 Z558 28),(R u28 Z558 28)⟩,⟨Z1606,Z5750,Z1606,Z1606⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z7294 u80 80),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3733⟩,⟨⟨Z811,(R (R Z5207 u63 63) u127 127),Z811,Z811⟩,⟨(R u36 Z1840 36),Z6683,(R u36 Z1840 36),(R u36 Z1840 36)⟩,⟨(R u114 Z2703 114),Z7831,(R u114 Z2703 114),(R u114 Z2703 114)⟩,Z4019⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4104,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u84 Z902 84),(R Z5264 u117 117),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R Z1950 u46 46),Z6741,(R Z1950 u46 46),(R Z1950 u46 46)⟩,(R u126 (R u114 Z2815 114) 126)⟩,⟨⟨Z268,Z4464,Z268,Z268⟩,⟨(R u7 Z1143 7),(R (R Z5396 u63 63) u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2186 u122 122),Z6919,(R Z2186 u122 122),(R Z2186 u122 122)⟩,(R u121 Z3058 121)⟩,⟨⟨Z467,Z4789,Z467,Z467⟩,⟨Z1381,(R (R Z5616 u63 63) u127 127),Z1381,Z1381⟩,⟨(R Z2293 u100 100),(R Z7079 u80 80),(R Z2293 u100 100),(R Z2293 u100 100)⟩,Z3501⟩,⟨⟨Z621,Z4947,Z621,Z621⟩,⟨(R u65 Z1703 65),Z5793,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u114 Z2602 114),(R Z7481 u80 80),(R u114 Z2602 114),(R u114 Z2602 114)⟩,Z3806⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4251 u63 63) u127 127),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z958,(R Z5308 u117 117),Z958,Z958⟩,⟨(R u7 Z1987 7),(R Z6764 u80 80),(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z2878⟩,⟨⟨(R u7 Z310 7),Z4582,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1186,Z5436,Z1186,Z1186⟩,⟨Z2225,(R Z6942 u80 80),Z2225,Z2225⟩,(R u62 Z3188 62)⟩,⟨⟨Z491,Z4829,Z491,Z491⟩,⟨(R u28 Z1404 28),Z5645,(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨(R u126 Z2380 126),Z7163,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3609⟩,⟨⟨Z685,Z5010,Z685,Z685⟩,⟨(R u36 Z1773 36),(R (R (R Z5834 u63 63) u117 117) u127 127),(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨Z2644,Z7622,Z2644,Z2644⟩,Z3860⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4300 u117 117),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R u84 Z1020 84) u92 92),Z5344,(R (R u84 Z1020 84) u92 92),(R (R u84 Z1020 84) u92 92)⟩,⟨Z2076,Z6865,Z2076,Z2076⟩,(R Z2928 u128 128)⟩,⟨⟨(R u7 Z339 7),(R (R Z4706 u63 63) u127 127),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u84 Z1226 84),Z5474,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2245,Z7028,Z2245,Z2245⟩,Z3373⟩,⟨⟨(R Z544 u79 79),Z4869,(R Z544 u79 79),(R Z544 u79 79)⟩,⟨(R u62 Z1516 62),(R (R Z5731 u63 63) u127 127),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R (R Z2449 u79 79) u103 103),Z7258,(R (R Z2449 u79 79) u103 103),(R (R Z2449 u79 79) u103 103)⟩,Z3674⟩,⟨⟨(R u7 Z725 7),(R (R Z5056 u63 63) u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u36 Z1828 36),(R Z5869 u117 117),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨Z2664,Z7809,Z2664,Z2664⟩,Z3976⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4350,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1090,Z5375,Z1090,Z1090⟩,⟨(R u121 Z2125 121),Z6889,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u121 Z2962 121)⟩,⟨⟨(R u65 Z415 65),Z4735,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u28 Z1299 28),Z5506,(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨Z2261,Z7061,Z2261,Z2261⟩,Z3437⟩,⟨⟨Z564,(R (R Z4903 u63 63) u127 127),Z564,Z564⟩,⟨(R u28 Z1617 28),Z5758,(R u28 Z1617 28),(R u28 Z1617 28)⟩,⟨Z2491,(R Z7299 u80 80),Z2491,Z2491⟩,Z3739⟩,⟨⟨(R u65 Z840 65),Z5215,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1885,Z6714,Z1885,Z1885⟩,⟨Z2729,Z7843,Z2729,Z2729⟩,Z4032⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4192,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u114 Z908 114),(R Z5273 u117 117),(R u114 Z908 114),(R u114 Z908 114)⟩,⟨Z1962,Z6745,Z1962,Z1962⟩,Z2826⟩,⟨⟨Z290,Z4527,Z290,Z290⟩,⟨(R u7 Z1149 7),Z5401,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2194,Z6925,Z2194,Z2194⟩,Z3071⟩,⟨⟨Z477,Z4796,Z477,Z477⟩,⟨Z1387,Z5622,Z1387,Z1387⟩,⟨(R Z2316 u46 46),Z7113,(R Z2316 u46 46),(R Z2316 u46 46)⟩,Z3517⟩,⟨⟨Z632,Z4955,Z632,Z632⟩,⟨(R u36 Z1723 36),Z5800,(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R (R u114 Z2610 114) u122 122),Z7510,(R (R u114 Z2610 114) u122 122),(R (R u114 Z2610 114) u122 122)⟩,Z3824⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4264,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z999 84),(R (R Z5312 u63 63) u127 127),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u7 Z1995 7),(R Z6788 u80 80),(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R Z2899 u64 64)⟩,⟨⟨(R u7 Z317 7),Z4610,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1207 u20 20),(R (R Z5442 u63 63) u127 127),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2233,Z6957,Z2233,Z2233⟩,(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128)⟩,⟨⟨Z514,Z4835,Z514,Z514⟩,⟨(R u28 Z1413 28),(R (R (R Z5649 u63 63) u117 117) u127 127),(R u28 Z1413 28),(R u28 Z1413 28)⟩,⟨(R u126 Z2388 126),Z7167,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3620⟩,⟨⟨(R (R Z702 u80 80) u94 94),(R (R Z5020 u63 63) u127 127),(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨(R (R Z1814 u100 100) u103 103),Z5845,(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨Z2649,Z7639,Z2649,Z2649⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4310 u63 63) u127 127),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1044 u29 29),Z5349,(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R (R Z2081 u100 100) u103 103),Z6869,(R (R Z2081 u100 100) u103 103),(R (R Z2081 u100 100) u103 103)⟩,(R u57 Z2936 57)⟩,⟨⟨(R u7 Z344 7),(R Z4716 u117 117),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u57 Z1239 57),Z5481,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2249,(R Z7038 u80 80),Z2249,Z2249⟩,Z3385⟩,⟨⟨(R u28 Z549 28),Z4880,(R u28 Z549 28),(R u28 Z549 28)⟩,⟨Z1553,Z5736,Z1553,Z1553⟩,⟨(R (R (R Z2453 u79 79) u103 103) u127 127),Z7267,(R (R (R Z2453 u79 79) u103 103) u127 127),(R (R (R Z2453 u79 79) u103 103) u127 127)⟩,Z3708⟩,⟨⟨Z773,Z5198,Z773,Z773⟩,⟨(R u36 Z1832 36),Z5963,(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨(R u36 Z2674 36),Z7822,(R u36 Z2674 36),(R u36 Z2674 36)⟩,Z3990⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4364,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1114,(R (R Z5381 u63 63) u127 127),Z1114,Z1114⟩,⟨Z2151,Z6894,Z2151,Z2151⟩,(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨(R u65 Z424 65),Z4743,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1322,Z5599,Z1322,Z1322⟩,⟨Z2272,Z7065,Z2272,Z2272⟩,Z3447⟩,⟨⟨Z574,Z4928,Z574,Z574⟩,⟨(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128),(R (R Z5767 u63 63) u127 127),(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128),(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128)⟩,⟨(R (R Z2506 u80 80) u128 128),(R Z7303 u80 80),(R (R Z2506 u80 80) u128 128),(R (R Z2506 u80 80) u128 128)⟩,Z3754⟩,⟨⟨(R u65 Z849 65),(R (R Z5221 u63 63) u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1919 u103 103),Z6725,(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨Z2743,Z7848,Z2743,Z2743⟩,(R (R Z4046 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4204,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z940 u20 20),(R (R Z5284 u63 63) u127 127),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1968,Z6751,Z1968,Z1968⟩,Z2848⟩,⟨⟨Z294,Z4548,Z294,Z294⟩,⟨(R u71 Z1165 71),(R (R Z5411 u63 63) u127 127),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2212,(R Z6933 u80 80),Z2212,Z2212⟩,(R (R Z3118 u122 122) u128 128)⟩,⟨⟨Z482,Z4806,Z482,Z482⟩,⟨(R Z1391 u92 92),(R Z5628 u117 117),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2334,Z7149,Z2334,Z2334⟩,Z3546⟩,⟨⟨Z652,(R Z4962 u117 117),Z652,Z652⟩,⟨(R u114 Z1755 114),Z5814,(R u114 Z1755 114),(R u114 Z1755 114)⟩,⟨Z2619,Z7558,Z2619,Z2619⟩,Z3828⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4276,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z1006 84),Z5320,(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z2038,Z6811,Z2038,Z2038⟩,Z2910⟩,⟨⟨(R u71 Z325 71),Z4644,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u84 Z1215 84),(R Z5460 u117 117),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2237,Z6990,Z2237,Z2237⟩,Z3326⟩,⟨⟨Z519,Z4852,Z519,Z519⟩,⟨(R u93 Z1487 93),(R Z5713 u117 117),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u126 Z2394 126),(R Z7189 u80 80),(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3649⟩,⟨⟨(R u7 Z710 7),(R (R Z5035 u63 63) u127 127),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u36 Z1820 36),Z5850,(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨Z2656,Z7779,Z2656,Z2656⟩,Z3875⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4319,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u93 Z1060 93),Z5365,(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨(R u57 Z2093 57),Z6876,(R u57 Z2093 57),(R u57 Z2093 57)⟩,(R u57 Z2944 57)⟩,⟨⟨(R u71 Z366 71),Z4722,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u121 Z1271 121),(R Z5490 u117 117),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u36 Z2253 36),Z7048,(R u36 Z2253 36),(R u36 Z2253 36)⟩,Z3413⟩,⟨⟨(R u28 Z554 28),Z4887,(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R u93 Z1581 93),(R (R Z5746 u63 63) u127 127),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2463,Z7278,Z2463,Z2463⟩,Z3715⟩,⟨⟨Z780,Z5203,Z780,Z780⟩,⟨(R u36 Z1836 36),Z6673,(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨(R u114 (R u84 Z2696 84) 114),Z7826,(R u114 (R u84 Z2696 84) 114),(R u114 (R u84 Z2696 84) 114)⟩,Z4010⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4432,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1127 u94 94),Z5387,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2164,Z6898,Z2164,Z2164⟩,(R u57 Z3021 57)⟩,⟨⟨(R u65 Z431 65),(R (R Z4750 u63 63) u127 127),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R (R Z1340 u92 92) u94 94) u122 122),Z5606,(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R (R Z1340 u92 92) u94 94) u122 122)⟩,⟨Z2280,(R Z7070 u80 80),Z2280,Z2280⟩,Z3458⟩,⟨⟨(R (R Z593 u80 80) u92 92),Z4934,(R (R Z593 u80 80) u92 92),(R (R Z593 u80 80) u92 92)⟩,⟨(R u1 Z1672 1),Z5780,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 (R u114 Z2541 114) 121),(R Z7463 u80 80),(R u121 (R u114 Z2541 114) 121),(R u121 (R u114 Z2541 114) 121)⟩,Z3760⟩,⟨⟨(R u65 Z856 65),Z5240,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1924,Z6731,Z1924,Z1924⟩,(R u62 Z2780 62),Z4060⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4087,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u114 (R u84 Z894 84) 114),(R (R Z5246 u63 63) u127 127),(R u114 (R u84 Z894 84) 114),(R u114 (R u84 Z894 84) 114)⟩,⟨(R Z1945 u46 46),Z6737,(R Z1945 u46 46),(R Z1945 u46 46)⟩,(R u126 (R u114 Z2809 114) 126)⟩,⟨⟨Z261,Z4452,Z261,Z261⟩,⟨(R u7 Z1137 7),(R Z5393 u117 117),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2180,Z6911,Z2180,Z2180⟩,(R u121 Z3046 121)⟩,⟨⟨Z456,Z4784,Z456,Z456⟩,⟨Z1358,(R Z5613 u117 117),Z1358,Z1358⟩,⟨(R Z2290 u100 100),(R Z7076 u80 80),(R Z2290 u100 100),(R Z2290 u100 100)⟩,Z3473⟩,⟨⟨(R (R Z598 u80 80) u92 92),Z4941,(R (R Z598 u80 80) u92 92),(R (R Z598 u80 80) u92 92)⟩,⟨(R u65 Z1698 65),Z5786,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u114 Z2592 114),(R Z7472 u80 80),(R u114 Z2592 114),(R u114 Z2592 114)⟩,Z3801⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4243,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z948 84),(R (R Z5297 u63 63) u127 127),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u7 Z1981 7),Z6759,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R (R (R Z2875 u103 103) u117 117) u127 127)⟩,⟨⟨(R u7 Z304 7),Z4564,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u71 Z1174 71),(R (R Z5417 u63 63) u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2222,(R Z6939 u80 80),Z2222,Z2222⟩,(R u62 (R u57 Z3129 57) 62)⟩,⟨⟨Z488,(R (R Z4812 u63 63) u127 127),Z488,Z488⟩,⟨(R u28 Z1398 28),Z5635,(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨(R Z2346 u125 125),Z7156,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3570⟩,⟨⟨(R Z677 u46 46),Z4988,(R Z677 u46 46),(R Z677 u46 46)⟩,⟨Z1765,(R (R Z5831 u63 63) u127 127),Z1765,Z1765⟩,⟨Z2640,Z7613,Z2640,Z2640⟩,Z3839⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4288,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R u84 Z1017 84) u92 92),Z5341,(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,⟨Z2070,Z6859,Z2070,Z2070⟩,Z2923⟩,⟨⟨(R u7 Z336 7),(R (R Z4670 u63 63) u127 127),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1223,Z5470,Z1223,Z1223⟩,⟨Z2242,Z7023,Z2242,Z2242⟩,Z3355⟩,⟨⟨(R Z540 u79 79),Z4863,(R Z540 u79 79),(R Z540 u79 79)⟩,⟨(R (R u93 Z1499 93) u125 125),(R (R Z5724 u63 63) u127 127),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨Z2423,(R Z7200 u80 80),Z2423,Z2423⟩,Z3663⟩,⟨⟨(R u7 Z720 7),(R (R (R Z5053 u63 63) u117 117) u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u36 Z1825 36),Z5866,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨Z2661,Z7801,Z2661,Z2661⟩,Z3881⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4338,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1082,Z5371,Z1082,Z1082⟩,⟨(R u121 Z2119 121),(R Z6886 u80 80),(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u121 Z2956 121)⟩,⟨⟨(R u1 Z389 1),(R (R Z4731 u63 63) u127 127),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 (R u93 Z1280 93) 121),(R (R Z5502 u63 63) u127 127),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨Z2258,Z7056,Z2258,Z2258⟩,Z3427⟩,⟨⟨(R u28 Z560 28),(R (R (R Z4900 u63 63) u117 117) u127 127),(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R u28 Z1611 28),(R (R Z5751 u63 63) u127 127),(R u28 Z1611 28),(R u28 Z1611 28)⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z7295 u80 80),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3735⟩,⟨⟨(R u1 Z814 1),Z5209,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u36 Z1844 36),Z6685,(R u36 Z1844 36),(R u36 Z1844 36)⟩,⟨(R u114 (R u84 Z2705 84) 114),Z7833,(R u114 (R u84 Z2705 84) 114),(R u114 (R u84 Z2705 84) 114)⟩,Z4021⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4112,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u114 (R u84 Z903 84) 114),Z5265,(R u114 (R u84 Z903 84) 114),(R u114 (R u84 Z903 84) 114)⟩,⟨Z1951,Z6742,Z1951,Z1951⟩,(R u126 (R u114 Z2816 114) 126)⟩,⟨⟨Z269,(R (R Z4466 u63 63) u127 127),Z269,Z269⟩,⟨(R u7 Z1145 7),Z5398,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2187 u122 122),Z6920,(R Z2187 u122 122),(R Z2187 u122 122)⟩,(R u121 Z3059 121)⟩,⟨⟨Z470,Z4790,Z470,Z470⟩,⟨Z1384,Z5618,Z1384,Z1384⟩,⟨(R Z2294 u100 100),(R Z7081 u80 80),(R Z2294 u100 100),(R Z2294 u100 100)⟩,Z3503⟩,⟨⟨(R Z623 u29 29),Z4949,(R Z623 u29 29),(R Z623 u29 29)⟩,⟨(R u65 Z1704 65),Z5794,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u114 Z2605 114),(R Z7482 u80 80),(R u114 Z2605 114),(R u114 Z2605 114)⟩,Z3821⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4252 u63 63) u127 127),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z961,(R (R (R Z5309 u63 63) u117 117) u127 127),Z961,Z961⟩,⟨(R u7 Z1990 7),Z6777,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z2885⟩,⟨⟨(R u7 Z314 7),(R (R Z4586 u63 63) u127 127),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1197,Z5438,Z1197,Z1197⟩,⟨Z2226,(R Z6943 u80 80),Z2226,Z2226⟩,(R u62 Z3192 62)⟩,⟨⟨Z492,Z4831,Z492,Z492⟩,⟨(R u28 Z1406 28),(R (R Z5646 u63 63) u127 127),(R u28 Z1406 28),(R u28 Z1406 28)⟩,⟨(R u126 Z2382 126),Z7164,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3610⟩,⟨⟨Z696,(R (R Z5011 u63 63) u127 127),Z696,Z696⟩,⟨Z1791,(R (R Z5836 u63 63) u127 127),Z1791,Z1791⟩,⟨Z2645,Z7624,Z2645,Z2645⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4302,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R u84 Z1021 84) u92 92),Z5345,(R (R u84 Z1021 84) u92 92),(R (R u84 Z1021 84) u92 92)⟩,⟨(R (R Z2077 u100 100) u103 103),Z6866,(R (R Z2077 u100 100) u103 103),(R (R Z2077 u100 100) u103 103)⟩,(R Z2929 u128 128)⟩,⟨⟨(R u7 Z340 7),(R (R Z4707 u63 63) u127 127),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u84 Z1227 84),Z5476,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2246,Z7029,Z2246,Z2246⟩,Z3376⟩,⟨⟨(R Z545 u79 79),Z4873,(R Z545 u79 79),(R Z545 u79 79)⟩,⟨(R u62 Z1518 62),Z5733,(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨(R (R Z2450 u79 79) u127 127),Z7263,(R (R Z2450 u79 79) u127 127),(R (R Z2450 u79 79) u127 127)⟩,Z3675⟩,⟨⟨Z762,Z5193,Z762,Z762⟩,⟨(R u36 Z1829 36),(R (R (R Z5870 u63 63) u117 117) u127 127),(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨Z2666,Z7810,Z2666,Z2666⟩,Z3983⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4358,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1100,Z5377,Z1100,Z1100⟩,⟨(R u121 Z2126 121),Z6890,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u121 Z2963 121)⟩,⟨⟨(R u65 Z418 65),Z4738,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u28 Z1300 28),(R (R Z5507 u63 63) u127 127),(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨(R u36 Z2262 36),Z7062,(R u36 Z2262 36),(R u36 Z2262 36)⟩,Z3443⟩,⟨⟨(R u28 Z565 28),Z4921,(R u28 Z565 28),(R u28 Z565 28)⟩,⟨(R u28 Z1623 28),Z5759,(R u28 Z1623 28),(R u28 Z1623 28)⟩,⟨(R (R Z2503 u80 80) u128 128),(R Z7300 u80 80),(R (R Z2503 u80 80) u128 128),(R (R Z2503 u80 80) u128 128)⟩,Z3741⟩,⟨⟨(R u65 Z843 65),(R Z5218 u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1893,Z6715,Z1893,Z1893⟩,⟨Z2735,Z7844,Z2735,Z2735⟩,Z4038⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4194,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u114 Z910 114),Z5274,(R u114 Z910 114),(R u114 Z910 114)⟩,⟨Z1963,Z6746,Z1963,Z1963⟩,Z2831⟩,⟨⟨Z291,Z4534,Z291,Z291⟩,⟨(R u71 Z1158 71),(R (R Z5402 u63 63) u127 127),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2198,Z6926,Z2198,Z2198⟩,(R u28 Z3091 28)⟩,⟨⟨Z478,Z4797,Z478,Z478⟩,⟨(R Z1388 u92 92),Z5623,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R Z2318 u46 46),Z7145,(R Z2318 u46 46),(R Z2318 u46 46)⟩,Z3519⟩,⟨⟨(R u93 Z635 93),Z4956,(R u93 Z635 93),(R u93 Z635 93)⟩,⟨Z1743,(R (R Z5801 u63 63) u127 127),Z1743,Z1743⟩,⟨(R (R u114 Z2611 114) u122 122),Z7518,(R (R u114 Z2611 114) u122 122),(R (R u114 Z2611 114) u122 122)⟩,Z3825⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4272,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z1000 84),Z5314,(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R u7 Z1996 7),(R Z6789 u80 80),(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R Z2900 u64 64)⟩,⟨⟨(R u71 Z318 71),Z4614,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u84 Z1209 84),Z5455,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2234,Z6978,Z2234,Z2234⟩,Z3318⟩,⟨⟨Z515,Z4836,Z515,Z515⟩,⟨(R u28 (R Z1419 u20 20) 28),Z5650,(R u28 (R Z1419 u20 20) 28),(R u28 (R Z1419 u20 20) 28)⟩,⟨(R u126 Z2390 126),Z7168,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3642⟩,⟨⟨(R Z703 u94 94),Z5026,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R (R Z1816 u100 100) u103 103),(R (R Z5846 u63 63) u127 127),(R (R Z1816 u100 100) u103 103),(R (R Z1816 u100 100) u103 103)⟩,⟨Z2651,Z7641,Z2651,Z2651⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4311 u63 63) u127 127),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1046,Z5350,Z1046,Z1046⟩,⟨Z2083,Z6872,Z2083,Z2083⟩,(R u57 Z2938 57)⟩,⟨⟨(R u71 Z361 71),(R (R (R Z4718 u63 63) u117 117) u127 127),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u121 Z1265 121),Z5485,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u36 Z2250 36),Z7041,(R u36 Z2250 36),(R u36 Z2250 36)⟩,Z3386⟩,⟨⟨Z551,Z4881,Z551,Z551⟩,⟨(R Z1574 u29 29),(R (R Z5737 u63 63) u127 127),(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨Z2454,Z7273,Z2454,Z2454⟩,Z3710⟩,⟨⟨Z774,Z5199,Z774,Z774⟩,⟨(R u36 Z1833 36),(R Z5971 u80 80),(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R u36 Z2683 36),Z7823,(R u36 Z2683 36),(R u36 Z2683 36)⟩,Z3998⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4366 u63 63) u127 127),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1118,Z5382,Z1118,Z1118⟩,⟨(R Z2157 u46 46),Z6895,(R Z2157 u46 46),(R Z2157 u46 46)⟩,(R u62 (R u57 Z2972 57) 62)⟩,⟨⟨(R u65 Z427 65),Z4746,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R (R Z1336 u92 92) u94 94) u122 122),Z5600,(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R (R Z1336 u92 92) u94 94) u122 122)⟩,⟨Z2274,Z7066,Z2274,Z2274⟩,Z3449⟩,⟨⟨Z576,Z4930,Z576,Z576⟩,⟨(R (R (R Z1656 u80 80) u94 94) u128 128),Z5771,(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R (R Z1656 u80 80) u94 94) u128 128)⟩,⟨Z2507,Z7390,Z2507,Z2507⟩,Z3756⟩,⟨⟨(R u65 Z851 65),Z5236,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R Z1920 u103 103) u117 117),Z6726,(R (R Z1920 u103 103) u117 117),(R (R Z1920 u103 103) u117 117)⟩,Z2744,Z4055⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4214,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z942 u20 20),(R (R Z5291 u63 63) u127 127),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1971,Z6755,Z1971,Z1971⟩,(R Z2850 u63 63)⟩,⟨⟨Z295,(R (R Z4550 u63 63) u127 127),Z295,Z295⟩,⟨(R u71 Z1167 71),(R Z5412 u117 117),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2213,(R Z6934 u80 80),Z2213,Z2213⟩,(R (R (R Z3119 u92 92) u122 122) u128 128)⟩,⟨⟨Z484,Z4808,Z484,Z484⟩,⟨(R Z1392 u92 92),Z5629,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2336,Z7152,Z2336,Z2336⟩,Z3547⟩,⟨⟨Z653,Z4963,Z653,Z653⟩,⟨Z1756,(R (R Z5815 u63 63) u127 127),Z1756,Z1756⟩,⟨Z2620,Z7560,Z2620,Z2620⟩,Z3829⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4278,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z1008 84),Z5322,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u36 Z2041 36),Z6817,(R u36 Z2041 36),(R u36 Z2041 36)⟩,Z2911⟩,⟨⟨(R u71 Z328 71),(R (R Z4646 u63 63) u127 127),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1217,Z5461,Z1217,Z1217⟩,⟨Z2238,Z7012,Z2238,Z2238⟩,Z3335⟩,⟨⟨Z522,Z4856,Z522,Z522⟩,⟨(R (R (R u93 Z1495 93) u94 94) u125 125),Z5714,(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R (R u93 Z1495 93) u94 94) u125 125)⟩,⟨Z2396,(R Z7194 u80 80),Z2396,Z2396⟩,Z3651⟩,⟨⟨(R u7 Z713 7),Z5040,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u36 Z1821 36),(R (R Z5851 u63 63) u127 127),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨Z2657,Z7780,Z2657,Z2657⟩,Z3876⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4320,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1072 u117 117),Z5366,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u57 Z2095 57),Z6879,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u57 Z2945 57)⟩,⟨⟨(R u71 Z367 71),Z4724,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u121 (R u93 Z1274 93) 121),Z5491,(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨Z2254,Z7049,Z2254,Z2254⟩,Z3415⟩,⟨⟨Z555,(R (R Z4888 u63 63) u127 127),Z555,Z555⟩,⟨Z1584,(R Z5747 u117 117),Z1584,Z1584⟩,⟨Z2472,Z7283,Z2472,Z2472⟩,Z3716⟩,⟨⟨Z782,(R Z5204 u117 117),Z782,Z782⟩,⟨(R u36 Z1837 36),Z6675,(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨Z2697,Z7827,Z2697,Z2697⟩,Z4011⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4438,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1128 u94 94),Z5388,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2171,Z6899,Z2171,Z2171⟩,(R u57 Z3022 57)⟩,⟨⟨Z436,Z4768,Z436,Z436⟩,⟨Z1341,(R (R Z5607 u63 63) u127 127),Z1341,Z1341⟩,⟨Z2281,(R Z7071 u80 80),Z2281,Z2281⟩,Z3469⟩,⟨⟨(R Z594 u80 80),Z4935,(R Z594 u80 80),(R Z594 u80 80)⟩,⟨(R u65 Z1689 65),(R (R Z5782 u63 63) u127 127),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 (R u114 Z2542 114) 121),(R Z7464 u80 80),(R u121 (R u114 Z2542 114) 121),(R u121 (R u114 Z2542 114) 121)⟩,Z3762⟩,⟨⟨Z859,Z5242,Z859,Z859⟩,⟨Z1925,Z6732,Z1925,Z1925⟩,(R u62 Z2781 62),Z4062⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4091,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u114 Z897 114),Z5258,(R u114 Z897 114),(R u114 Z897 114)⟩,⟨(R Z1948 u46 46),Z6739,(R Z1948 u46 46),(R Z1948 u46 46)⟩,(R u126 Z2812 126)⟩,⟨⟨Z266,(R Z4456 u117 117),Z266,Z266⟩,⟨(R u7 Z1139 7),Z5394,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2183 u122 122),Z6912,(R Z2183 u122 122),(R Z2183 u122 122)⟩,(R u121 Z3047 121)⟩,⟨⟨Z459,Z4786,Z459,Z459⟩,⟨Z1378,Z5614,Z1378,Z1378⟩,⟨Z2291,(R Z7077 u80 80),Z2291,Z2291⟩,Z3498⟩,⟨⟨Z599,Z4942,Z599,Z599⟩,⟨(R u65 Z1700 65),(R (R Z5787 u63 63) u127 127),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u114 Z2598 114),(R Z7479 u80 80),(R u114 Z2598 114),(R u114 Z2598 114)⟩,Z3803⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4248,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z950 84),(R (R Z5306 u63 63) u127 127),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u7 Z1984 7),Z6760,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R (R Z2876 u103 103) u127 127)⟩,⟨⟨(R u7 Z305 7),Z4578,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u71 Z1175 71),Z5432,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2223,(R Z6940 u80 80),Z2223,Z2223⟩,(R u62 (R u57 Z3130 57) 62)⟩,⟨⟨Z489,Z4827,Z489,Z489⟩,⟨(R u28 Z1400 28),Z5636,(R u28 Z1400 28),(R u28 Z1400 28)⟩,⟨(R Z2347 u125 125),Z7158,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3586⟩,⟨⟨(R Z678 u46 46),Z4989,(R Z678 u46 46),(R Z678 u46 46)⟩,⟨(R u36 Z1770 36),(R Z5832 u117 117),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨Z2642,Z7614,Z2642,Z2642⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4294,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R u84 Z1018 84) u92 92),Z5342,(R (R u84 Z1018 84) u92 92),(R (R u84 Z1018 84) u92 92)⟩,⟨Z2071,Z6861,Z2071,Z2071⟩,(R Z2925 u128 128)⟩,⟨⟨(R u7 Z337 7),(R (R Z4671 u63 63) u127 127),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1224,Z5471,Z1224,Z1224⟩,⟨Z2243,Z7025,Z2243,Z2243⟩,Z3357⟩,⟨⟨(R Z541 u79 79),Z4866,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R u62 Z1513 62),Z5725,(R u62 Z1513 62),(R u62 Z1513 62)⟩,⟨(R Z2426 u63 63),Z7220,(R Z2426 u63 63),(R Z2426 u63 63)⟩,Z3670⟩,⟨⟨(R u7 Z722 7),Z5054,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u36 Z1826 36),(R (R Z5867 u63 63) u127 127),(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨Z2662,Z7804,Z2662,Z2662⟩,Z3974⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4340,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1084,(R (R Z5372 u63 63) u127 127),Z1084,Z1084⟩,⟨(R u121 Z2121 121),Z6887,(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u121 Z2957 121)⟩,⟨⟨(R u1 Z392 1),(R (R Z4732 u63 63) u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1288,(R Z5503 u117 117),Z1288,Z1288⟩,⟨(R u36 Z2259 36),Z7059,(R u36 Z2259 36),(R u36 Z2259 36)⟩,Z3428⟩,⟨⟨(R u28 Z562 28),Z4901,(R u28 Z562 28),(R u28 Z562 28)⟩,⟨(R u28 Z1612 28),(R (R Z5752 u63 63) u127 127),(R u28 Z1612 28),(R u28 Z1612 28)⟩,⟨Z2482,(R Z7296 u80 80),Z2482,Z2482⟩,Z3737⟩,⟨⟨(R u1 Z817 1),Z5211,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1871,Z6695,Z1871,Z1871⟩,⟨(R u114 (R u84 Z2707 84) 114),Z7834,(R u114 (R u84 Z2707 84) 114),(R u114 (R u84 Z2707 84) 114)⟩,Z4023⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4116,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u114 (R u84 Z905 84) 114),Z5266,(R u114 (R u84 Z905 84) 114),(R u114 (R u84 Z905 84) 114)⟩,⟨Z1955,Z6743,Z1955,Z1955⟩,(R u126 Z2818 126)⟩,⟨⟨Z288,Z4514,Z288,Z288⟩,⟨(R u7 Z1146 7),(R Z5399 u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2188 u122 122),Z6923,(R Z2188 u122 122),(R Z2188 u122 122)⟩,(R u121 Z3060 121)⟩,⟨⟨Z473,Z4792,Z473,Z473⟩,⟨Z1385,Z5620,Z1385,Z1385⟩,⟨Z2295,Z7100,Z2295,Z2295⟩,Z3505⟩,⟨⟨(R Z625 u29 29),Z4950,(R Z625 u29 29),(R Z625 u29 29)⟩,⟨Z1712,(R (R Z5795 u63 63) u127 127),Z1712,Z1712⟩,⟨(R (R u114 Z2607 114) u122 122),(R Z7484 u80 80),(R (R u114 Z2607 114) u122 122),(R (R u114 Z2607 114) u122 122)⟩,Z3822⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4254,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z969,Z5310,Z969,Z969⟩,⟨(R u7 Z1992 7),(R Z6785 u80 80),(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z2888⟩,⟨⟨(R u7 Z315 7),(R (R Z4587 u63 63) u127 127),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1203 u20 20),Z5440,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2230,Z6954,Z2230,Z2230⟩,(R (R u62 (R Z3194 u46 46) 62) u64 64)⟩,⟨⟨Z493,Z4833,Z493,Z493⟩,⟨(R u28 Z1407 28),(R Z5647 u117 117),(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨(R u126 Z2384 126),Z7165,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3611⟩,⟨⟨(R (R Z699 u80 80) u94 94),Z5016,(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨Z1805,(R (R Z5837 u63 63) u127 127),Z1805,Z1805⟩,⟨Z2646,Z7625,Z2646,Z2646⟩,Z3862⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4304,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R u84 Z1022 84) u92 92),Z5347,(R (R u84 Z1022 84) u92 92),(R (R u84 Z1022 84) u92 92)⟩,⟨(R (R Z2078 u100 100) u103 103),Z6867,(R (R Z2078 u100 100) u103 103),(R (R Z2078 u100 100) u103 103)⟩,(R Z2930 u128 128)⟩,⟨⟨(R u7 Z342 7),(R Z4711 u117 117),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1228,Z5478,Z1228,Z1228⟩,⟨(R u36 Z2247 36),Z7032,(R u36 Z2247 36),(R u36 Z2247 36)⟩,Z3382⟩,⟨⟨Z546,Z4874,Z546,Z546⟩,⟨(R u62 Z1519 62),(R Z5734 u117 117),(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨(R (R (R Z2451 u79 79) u103 103) u127 127),Z7265,(R (R (R Z2451 u79 79) u103 103) u127 127),(R (R (R Z2451 u79 79) u103 103) u127 127)⟩,Z3677⟩,⟨⟨Z770,Z5195,Z770,Z770⟩,⟨(R u36 Z1830 36),(R (R (R Z5871 u63 63) u117 117) u127 127),(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨Z2671,Z7812,Z2671,Z2671⟩,Z3986⟩⟩,⟨⟨⟨(R u84 Z184 84),Z4360,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z1101,Z5379,Z1101,Z1101⟩,⟨(R u121 Z2128 121),Z6892,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,⟨⟨(R u65 Z421 65),Z4740,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u28 Z1302 28),(R (R Z5508 u63 63) u127 127),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2269,Z7063,Z2269,Z2269⟩,Z3445⟩,⟨⟨(R u28 Z566 28),Z4924,(R u28 Z566 28),(R u28 Z566 28)⟩,⟨(R (R (R Z1653 u80 80) u92 92) u94 94),(R (R Z5760 u63 63) u127 127),(R (R (R Z1653 u80 80) u92 92) u94 94),(R (R (R Z1653 u80 80) u92 92) u94 94)⟩,⟨(R (R Z2504 u80 80) u128 128),(R Z7301 u80 80),(R (R Z2504 u80 80) u128 128),(R (R Z2504 u80 80) u128 128)⟩,Z3750⟩,⟨⟨(R u65 Z845 65),Z5219,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1897,(R Z6716 u80 80),Z1897,Z1897⟩,⟨Z2740,Z7846,Z2740,Z2740⟩,Z4042⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4196,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z917,(R (R Z5276 u63 63) u127 127),Z917,Z917⟩,⟨Z1965,Z6748,Z1965,Z1965⟩,Z2832⟩,⟨⟨Z292,(R Z4538 u117 117),Z292,Z292⟩,⟨(R u71 Z1161 71),Z5409,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2207,Z6927,Z2207,Z2207⟩,(R Z3092 u64 64)⟩,⟨⟨Z479,(R (R Z4798 u63 63) u127 127),Z479,Z479⟩,⟨(R Z1389 u92 92),(R (R Z5624 u63 63) u127 127),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R Z2320 u46 46),Z7146,(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3531⟩,⟨⟨(R u93 Z644 93),Z4957,(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R u114 Z1744 114),(R (R Z5810 u63 63) u127 127),(R u114 Z1744 114),(R u114 Z1744 114)⟩,⟨(R (R u114 Z2612 114) u122 122),Z7520,(R (R u114 Z2612 114) u122 122),(R (R u114 Z2612 114) u122 122)⟩,Z3826⟩⟩,⟨⟨⟨Z35,Z4274,Z35,Z35⟩,⟨(R u84 Z1002 84),Z5316,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u7 Z1997 7),(R Z6791 u80 80),(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R Z2902 u64 64)⟩,⟨⟨(R u71 Z319 71),(R (R Z4618 u63 63) u127 127),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1212,Z5457,Z1212,Z1212⟩,⟨Z2235,Z6980,Z2235,Z2235⟩,Z3319⟩,⟨⟨Z517,(R (R Z4837 u63 63) u127 127),Z517,Z517⟩,⟨(R u93 Z1484 93),(R (R Z5651 u63 63) u127 127),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u126 Z2391 126),Z7169,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3644⟩,⟨⟨(R (R Z704 u80 80) u94 94),Z5027,(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,⟨(R Z1817 u103 103),(R Z5848 u117 117),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2652,Z7701,Z2652,Z2652⟩,Z3873⟩⟩,⟨⟨⟨Z87,(R (R Z4312 u63 63) u127 127),Z87,Z87⟩,⟨(R Z1049 u29 29),(R (R Z5351 u63 63) u127 127),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R u57 Z2086 57),Z6874,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u57 Z2940 57)⟩,⟨⟨(R u71 Z363 71),(R (R (R Z4719 u63 63) u117 117) u127 127),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u121 (R u93 Z1268 93) 121),(R (R Z5487 u63 63) u127 127),(R u121 (R u93 Z1268 93) 121),(R u121 (R u93 Z1268 93) 121)⟩,⟨(R u36 Z2251 36),Z7046,(R u36 Z2251 36),(R u36 Z2251 36)⟩,Z3388⟩,⟨⟨(R u28 Z552 28),(R (R Z4882 u63 63) u127 127),(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R (R Z1576 u29 29) u63 63),(R Z5743 u117 117),(R (R Z1576 u29 29) u63 63),(R (R Z1576 u29 29) u63 63)⟩,⟨Z2459,Z7274,Z2459,Z2459⟩,Z3712⟩,⟨⟨Z777,Z5200,Z777,Z777⟩,⟨(R u36 Z1834 36),Z6075,(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R u114 Z2693 114),Z7824,(R u114 Z2693 114),(R u114 Z2693 114)⟩,Z4000⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4367 u63 63) u127 127),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1123 u94 94),Z5383,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R Z2159 u46 46),Z6896,(R Z2159 u46 46),(R Z2159 u46 46)⟩,Z3018⟩,⟨⟨(R u65 Z428 65),Z4748,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R (R Z1337 u92 92) u94 94) u122 122),(R Z5604 u117 117),(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R (R Z1337 u92 92) u94 94) u122 122)⟩,⟨Z2275,Z7067,Z2275,Z2275⟩,Z3454⟩,⟨⟨Z581,Z4932,Z581,Z581⟩,⟨(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128),Z5772,(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128),(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128)⟩,⟨(R u57 Z2518 57),(R Z7440 u80 80),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3758⟩,⟨⟨(R u65 Z853 65),Z5237,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R Z1921 u103 103) u117 117),Z6727,(R (R Z1921 u103 103) u117 117),(R (R Z1921 u103 103) u117 117)⟩,Z2772,Z4056⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4218,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z943,(R Z5294 u117 117),Z943,Z943⟩,⟨Z1974,Z6756,Z1974,Z1974⟩,Z2858⟩,⟨⟨Z296,(R (R Z4551 u63 63) u127 127),Z296,Z296⟩,⟨(R u71 Z1169 71),(R (R (R Z5414 u63 63) u117 117) u127 127),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2219,(R Z6935 u80 80),Z2219,Z2219⟩,(R (R (R Z3120 u92 92) u122 122) u128 128)⟩,⟨⟨Z485,(R Z4809 u117 117),Z485,Z485⟩,⟨Z1393,Z5630,Z1393,Z1393⟩,⟨(R Z2342 u125 125),Z7153,(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3548⟩,⟨⟨Z654,Z4964,Z654,Z654⟩,⟨(R u114 Z1757 114),(R (R Z5816 u63 63) u127 127),(R u114 Z1757 114),(R u114 Z1757 114)⟩,⟨Z2623,Z7598,Z2623,Z2623⟩,Z3830⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4279,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z1009 84),Z5324,(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨(R u36 Z2042 36),Z6856,(R u36 Z2042 36),(R u36 Z2042 36)⟩,Z2914⟩,⟨⟨(R (R (R u71 Z333 71) u79 79) u103 103),(R (R Z4647 u63 63) u127 127),(R (R (R u71 Z333 71) u79 79) u103 103),(R (R (R u71 Z333 71) u79 79) u103 103)⟩,⟨(R u84 Z1219 84),Z5462,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2239,Z7016,Z2239,Z2239⟩,Z3337⟩,⟨⟨Z523,Z4857,Z523,Z523⟩,⟨(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R Z5716 u63 63) u127 127),(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R (R u93 Z1496 93) u94 94) u125 125)⟩,⟨Z2401,(R Z7195 u80 80),Z2401,Z2401⟩,Z3653⟩,⟨⟨(R u7 Z714 7),(R (R Z5041 u63 63) u127 127),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u36 Z1822 36),(R (R Z5852 u63 63) u127 127),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨Z2658,Z7781,Z2658,Z2658⟩,Z3877⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4326,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1076,Z5368,Z1076,Z1076⟩,⟨(R u121 Z2112 121),Z6881,(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u57 Z2947 57)⟩,⟨⟨(R u71 Z370 71),(R (R Z4726 u63 63) u127 127),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u121 Z1276 121),Z5492,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2255,Z7050,Z2255,Z2255⟩,Z3422⟩,⟨⟨(R u28 Z556 28),Z4896,(R u28 Z556 28),(R u28 Z556 28)⟩,⟨(R u93 Z1590 93),(R Z5748 u117 117),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R (R Z2475 u46 46) u64 64),Z7284,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3718⟩,⟨⟨Z783,Z5205,Z783,Z783⟩,⟨(R u36 Z1838 36),Z6677,(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨(R u84 Z2699 84),Z7828,(R u84 Z2699 84),(R u84 Z2699 84)⟩,Z4014⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4440,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1129,(R (R Z5389 u63 63) u127 127),Z1129,Z1129⟩,⟨Z2173,Z6900,Z2173,Z2173⟩,(R u57 Z3032 57)⟩,⟨⟨Z440,Z4775,Z440,Z440⟩,⟨(R u28 Z1346 28),Z5608,(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2284,(R Z7073 u80 80),Z2284,Z2284⟩,Z3470⟩,⟨⟨(R (R Z595 u80 80) u92 92),(R (R Z4936 u63 63) u127 127),(R (R Z595 u80 80) u92 92),(R (R Z595 u80 80) u92 92)⟩,⟨(R u65 Z1692 65),(R Z5783 u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2547 121),(R Z7465 u80 80),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3763⟩,⟨⟨Z864,(R Z5243 u117 117),Z864,Z864⟩,⟨Z1928,(R Z6733 u80 80),Z1928,Z1928⟩,(R u62 Z2786 62),Z4072⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27400 ok27400)
