import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1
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
private def s19592 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 1026943867054456918) (lf 155659) (lf 155659)) (lf 12101532535098593321030) (lf 1941725) (lf 1144000075715526684)) (node (node (lf 18143888236565) (lf 108863999754252) (lf 18143888236565) (lf 18143888236565)) (lf 104576584816600607743361050) (lf 3440955) (lf 1144008871808237612)) (node (node (lf 102266125508770) (lf 972878685588357156) (lf 102266125508770) (lf 102266125508770)) (lf 15369789605) (lf 3441021) (lf 123151745499188)) (node (lf 105015911211163) (lf 17047609574) (lf 1026943867054456839) (lf 116554004594760))) (node (node (node (lf 614411) (lf 1144039658134208602) (lf 614411) (lf 614411)) (lf 7449731147) (lf 17249067233) (lf 1144008871808172072)) (node (node (lf 2214846487) (lf 7969687075554907602964) (lf 2214846487) (lf 2214846487)) (lf 14832804045) (lf 3391829) (lf 112161729380396)) (node (node (lf 129753983303844) (lf 127555697705008) (lf 129753983303844) (lf 129753983303844)) (lf 131407277777063) (lf 10469212171) (lf 954865381221662778)) (node (lf 35738356244511) (lf 1859795) (lf 7527046286976412385308) (lf 139646433181768))) (node (node (node (lf 12013756563) (lf 136354877866086) (lf 12013756563) (lf 12013756563)) (lf 12544308438262509879316) (lf 3244303) (lf 589864)) (node (node (lf 12013854883) (lf 972858889278717972) (lf 12013854883) (lf 12013854883)) (lf 1843297) (lf 3408225) (lf 126455380754476)) (node (lf 3557187603) (lf 66527500509225) (lf 6040223755) (lf 1144016568389943354)) (node (lf 1153027620231151800) (lf 7986798679) (lf 7527136358968959959068) (lf 112156226535500))) (node (node (node (lf 14563860629) (lf 999883785980035084) (lf 14563860629) (lf 14563860629)) (lf 66526963769431) (lf 3162407) (lf 125351037190184)) (node (node (lf 125355869642914) (lf 101166075904032) (lf 125355869642914) (lf 125355869642914)) (lf 15504023779) (lf 3359091) (lf 123151745351732)) (node (lf 1107989974287270054) (lf 130857051963562) (lf 112156226453515) (lf 1026926274868330560)) (node (lf 15369674947) (lf 9445854497302812229816) (lf 8412634117704157593628) (lf 14227783764)))) (node (node (node (node (lf 1597587) (lf 15301640278) (lf 1597587) (lf 1597587)) (lf 13758980291) (lf 2089087) (lf 125354795368476)) (node (node (lf 10478164982626875818004) (lf 127555697704972) (lf 10478164982626875818004) (lf 10478164982626875818004)) (lf 6241869909) (lf 3375425) (lf 8412580083304722071596)) (node (node (lf 59926403964965) (lf 8560181053094384680996) (lf 59926403964965) (lf 59926403964965)) (lf 1892455) (lf 3359103) (lf 1026943867054456884)) (node (lf 855787295844155546) (lf 974899) (lf 15435874315) (lf 14227767368))) (node (node (node (lf 9887797121270128132100) (lf 8486529217773582450784) (lf 9887797121270128132100) (lf 9887797121270128132100)) (lf 1728595) (lf 17248821441) (lf 6040223784)) (node (node (lf 6375596059) (lf 972858889278324756) (lf 6375596059) (lf 6375596059)) (lf 1826911) (lf 3539285) (lf 8412670155297269645356)) (node (node (lf 3288719403) (lf 1044943977549987910) (lf 3288719403) (lf 3288719403)) (lf 9076870068535266394278) (lf 94561490010123) (lf 7822338323837052616762)) (node (lf 69823216705567) (lf 991349) (lf 94568469331996) (lf 1144037459110920264))) (node (node (node (lf 29139004465157) (lf 8254783500) (lf 29139004465157) (lf 29139004465157)) (lf 14295916693) (lf 3162391) (lf 1008918473160097832)) (node (node (lf 8338730055520019054755) (lf 828752501456273430) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 12986944728738600517712) (lf 3539297) (lf 102260621656116)) (node (lf 12550824099) (lf 15638249700) (lf 102260353220619) (lf 126456320278586)) (node (lf 5033746499) (lf 17114783975) (lf 105563585773596) (lf 13690945612))) (node (node (node (lf 1777813) (lf 118753161641996) (lf 1777813) (lf 1777813)) (lf 66526426865737) (lf 3391789) (lf 15301640232)) (node (node (lf 10847144907794593103878) (lf 12348686368) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 15504007363) (lf 3375481) (lf 112155958018100)) (node (lf 1107989973884518550) (lf 7315497005) (lf 116554273030155) (lf 8486529200181396406336)) (node (lf 15302557890) (lf 1007707) (lf 954848888949997596) (lf 14227816532)))) (node (node (node (node (lf 2483134469) (lf 16643981398) (lf 2483134469) (lf 2483134469)) (lf 59928551710733) (lf 14093884496544902398014) (lf 139648446742556)) (node (node (lf 121506572230805) (lf 1071965570347876364) (lf 121506572230805) (lf 121506572230805)) (lf 6510321741) (lf 3522881) (lf 94564040376364)) (node (node (lf 59926403915789) (lf 909828290939273254) (lf 59926403915789) (lf 59926403915789)) (lf 61029808136231) (lf 3506559) (lf 1117018059967332404)) (node (lf 12685107373) (lf 811091) (lf 85765396955164) (lf 123151745466440))) (node (node (node (lf 1543675923) (lf 126458870415456) (lf 1543675923) (lf 1543675923)) (lf 5839151171) (lf 3285391) (lf 139646432870440)) (node (node (lf 1335331) (lf 855785094202769428) (lf 1335331) (lf 1335331)) (lf 69825498701911) (lf 3490135) (lf 1008900880974168108)) (node (node (lf 7449468971) (lf 130854232637520) (lf 7449468971) (lf 7449468971)) (lf 66527500755045) (lf 94563771711499) (lf 954865381355978810)) (node (lf 17114325179) (lf 2040053) (lf 1008892084880834588) (lf 1117019159478976584))) (node (node (node (lf 14295408787) (lf 855765297221763084) (lf 14295408787) (lf 14295408787)) (lf 103367511432038939215151174) (lf 3195163) (lf 116554273030184)) (node (node (lf 29140078370853) (lf 101165136740374) (lf 29140078370853) (lf 29140078370853)) (lf 1153045214564942040) (lf 3506533) (lf 954868679756480564)) (node (lf 11363716796102272647188) (lf 16040960171) (lf 105559156588555) (lf 7822338327135587500096)) (node (lf 1859779) (lf 13872496543863466164312) (lf 1008892084880998428) (lf 9150593979034708475980))) (node (node (node (lf 50029859676187) (lf 909818389160312844) (lf 50029859676187) (lf 50029859676187)) (lf 16711885013) (lf 3375413) (lf 16643981352)) (node (node (lf 10920940892388331929636) (lf 1044943972181000224) (lf 10920940892388331929636) (lf 10920940892388331929636)) (lf 1876069) (lf 3473785) (lf 1117004865827602484)) (node (lf 16711688377) (lf 1941677) (lf 123151745466379) (lf 136352327729216)) (node (lf 47834058006599) (lf 893021) (lf 85767947468828) (lf 125358553464916)))) (node (node (node (node (lf 581639) (lf 15033172058) (lf 581639) (lf 581639)) (lf 5436465223) (lf 1153061708850118846) (lf 1008900880973791272)) (node (node (lf 120958896808090) (lf 1044953867785797644) (lf 120958896808090) (lf 120958896808090)) (lf 6241755165) (lf 3162443) (lf 7822338316140471222316)) (node (node (lf 11068532859376786243596) (lf 1044936280029069354) (lf 11068532859376786243596) (lf 11068532859376786243596)) (lf 131407277777123) (lf 85767678558219) (lf 17046683700)) (node (lf 12684992669) (lf 2007267) (lf 1008892084880736284) (lf 139646433149000))) (node (node (node (lf 12013707411) (lf 126459138850916) (lf 12013707411) (lf 12013707411)) (lf 1744981) (lf 3195149) (lf 1026926274868150312)) (node (node (lf 11476967587) (lf 1044936278552674324) (lf 11476967587) (lf 11476967587)) (lf 1835231) (lf 3490139) (lf 123156845821996)) (node (node (lf 1369121227842879528) (lf 1044957171689521246) (lf 1369121227842879528) (lf 1369121227842879528)) (lf 57731273269289) (lf 105557411659787) (lf 12482953274)) (node (lf 175926223028272) (lf 8523817079) (lf 837755298638151708) (lf 954875277229064268))) (node (node (node (lf 1237015) (lf 101165404733452) (lf 1237015) (lf 1237015)) (lf 53332287348821) (lf 3490077) (lf 123151745466408)) (node (node (lf 125905692565667) (lf 855768595756744730) (lf 125905692565667) (lf 125905692565667)) (lf 140752589668568) (lf 3342701) (lf 12885426228)) (node (lf 16577405095) (lf 130857723248842) (lf 6040387595) (lf 954868680159297600)) (node (lf 14161633475) (lf 141303956185305) (lf 7822338307344378200092) (lf 139651667968076))) (node (node (node (lf 10470252690) (lf 891806189405683724) (lf 10470252690) (lf 10470252690)) (lf 52232909840411) (lf 3506485) (lf 94564040212524)) (node (node (lf 102815948431523) (lf 101166076002340) (lf 102815948431523) (lf 102815948431523)) (lf 13134604255219359170596) (lf 3219847) (lf 6040502324)) (node (lf 11585104751532957843482) (lf 1957999) (lf 125351037190155) (lf 1008918473160097864)) (node (lf 15436669122) (lf 2105533) (lf 1144000075715493916) (lf 136353669906516))))) (node (node (node (node (node (lf 286731) (lf 15033172054) (lf 286731) (lf 286731)) (lf 1477237858288402505) (lf 1941693) (lf 8412724189696705167388)) (node (node (lf 18143888236557) (lf 111063023042572) (lf 18143888236557) (lf 18143888236557)) (lf 104576584825607806998102042) (lf 3506491) (lf 837764094731173932)) (node (node (lf 1417261) (lf 999900283352629284) (lf 1417261) (lf 1417261)) (lf 15638241445) (lf 3473789) (lf 125351037190196)) (node (lf 102816351084699) (lf 1007735) (lf 15033171979) (lf 116554273030216))) (node (node (node (lf 42334217805837) (lf 15435874394) (lf 42334217805837) (lf 42334217805837)) (lf 7449862223) (lf 17249067201) (lf 105557411659816)) (node (node (lf 4228128799) (lf 8559982885914686996500) (lf 4228128799) (lf 4228128799)) (lf 14832803997) (lf 3424597) (lf 9371864818334892130348)) (node (node (lf 129754989961386) (lf 108863999836230) (lf 129754989961386) (lf 129754989961386)) (lf 131407143526567) (lf 116553870016523) (lf 102260353335354)) (node (lf 69823350956091) (lf 1859763) (lf 7822194192156302082076) (lf 1026943867054456904))) (node (node (node (lf 14161240211) (lf 139653412798566) (lf 14161240211) (lf 14161240211)) (lf 12544308438262711230484) (lf 3260687) (lf 136347495497768)) (node (node (lf 15235080355) (lf 8191327227616722354196) (lf 15235080355) (lf 15235080355)) (lf 53332690051105) (lf 3440993) (lf 136350985551916)) (node (lf 1532083) (lf 136904835916005) (lf 425995) (lf 123157785346106)) (node (lf 140750441922748) (lf 17114800375) (lf 7822284264148849655836) (lf 1008918473160179788))) (node (node (node (lf 1515671) (lf 1071941381091704844) (lf 1515671) (lf 1515671)) (lf 66526426882121) (lf 3260711) (lf 737320)) (node (node (lf 15302230181) (lf 101166210138144) (lf 15302230181) (lf 15302230181)) (lf 1876195) (lf 3391859) (lf 589876)) (node (lf 1107989974287270038) (lf 1941613) (lf 1026932871938015243) (lf 12885606464)) (node (lf 15369674957) (lf 9187586568371679461560) (lf 112160655638556) (lf 1117009263874195540)))) (node (node (node (node (lf 1597603) (lf 1144039658134208598) (lf 1597603) (lf 1597603)) (lf 13691871426) (lf 69826438225983) (lf 9371972895929856196636)) (node (node (lf 10478164982626875817996) (lf 909831583300042764) (lf 10478164982626875817996) (lf 10478164982626875817996)) (lf 6241869901) (lf 3408193) (lf 105564659515436)) (node (node (lf 26941055082509) (lf 8560262117887677497380) (lf 26941055082509) (lf 26941055082509)) (lf 61029942616135) (lf 3383707) (lf 15033172020)) (node (lf 846779546229620890) (lf 1007715) (lf 16643981323) (lf 1117009263874179144))) (node (node (node (lf 253963) (lf 125359358771296) (lf 253963) (lf 253963)) (lf 5839167571) (lf 1157564758855778496) (lf 123151745187880)) (node (node (lf 53328528793629) (lf 828752501322055700) (lf 53328528793629) (lf 53328528793629)) (lf 53332690034775) (lf 3359063) (lf 116559775957036)) (node (node (lf 3288719399) (lf 118759604551760) (lf 3288719399) (lf 3288719399)) (lf 9076843046387410583718) (lf 94562832187403) (lf 918836584605384762)) (node (lf 12953575611) (lf 958565) (lf 918820090991247388) (lf 15301640264))) (node (node (node (lf 46732801187861) (lf 1044925281758674980) (lf 46732801187861) (lf 46732801187861)) (lf 14564368533) (lf 3211543) (lf 1026932871938015272)) (node (node (lf 1351717) (lf 828753600967917590) (lf 1351717) (lf 1351717)) (lf 12986944728738600517664) (lf 3391845) (lf 12482723892)) (node (lf 12550824083) (lf 136355080093924) (lf 102260621656075) (lf 136351925076026)) (node (lf 1630403) (lf 2089207) (lf 9371810766343270563868) (lf 1117004865827717196))) (node (node (node (lf 1777849) (lf 765703198936973324) (lf 1777849) (lf 1777849)) (lf 66526963769417) (lf 3457325) (lf 1117018059967332392)) (node (node (lf 15503515811) (lf 118759604551712) (lf 15503515811) (lf 15503515811)) (lf 15504007331) (lf 3408249) (lf 112156226453556)) (node (lf 1581241) (lf 1639370194458083372) (lf 1026937269984591883) (lf 125357211287616)) (node (lf 15302557900) (lf 1007675) (lf 8265096193911231774748) (lf 8412724220483030745172)))) (node (node (node (node (lf 2483200005) (lf 17046683734) (lf 2483200005) (lf 2483200005)) (lf 59928820162573) (lf 140204310388927) (lf 864785690750451752)) (node (node (lf 103364630364308) (lf 999910174259494924) (lf 103364630364308) (lf 103364630364308)) (lf 6510321693) (lf 3547567) (lf 1008900880974020652)) (node (node (lf 11068262641749675245580) (lf 101166210482214) (lf 11068262641749675245580) (lf 11068262641749675245580)) (lf 108203214782563847118798918) (lf 3539327) (lf 1144039658134208564)) (node (lf 12685107357) (lf 811059) (lf 918820090991149084) (lf 125351037157448))) (node (node (node (lf 1812111379) (lf 136354475212896) (lf 1812111379) (lf 1812111379)) (lf 14295916739) (lf 3449251) (lf 1026922976333217832)) (node (node (lf 2617548835) (lf 891813891221798932) (lf 2617548835) (lf 2617548835)) (lf 53332690001951) (lf 3359067) (lf 1026915279752085548)) (node (node (lf 7449468967) (lf 999917876880851032) (lf 7449468967) (lf 7449468967)) (lf 57731273498665) (lf 94564040146955) (lf 8412670162993851039802)) (node (lf 139650863194298) (lf 2007269) (lf 1026906483658752028) (lf 16643981384))) (node (node (node (lf 117108525670547) (lf 972858889278226444) (lf 117108525670547) (lf 117108525670547)) (lf 103367511432038939215151126) (lf 3375389) (lf 1008922871206674472)) (node (node (lf 55528357437477) (lf 1044936278686892054) (lf 55528357437477) (lf 55528357437477)) (lf 123709958095064) (lf 3539301) (lf 105559156588596)) (node (lf 1387172460461588500) (lf 16040878251) (lf 1026926274868150279) (lf 918839883140268096)) (node (lf 13624729795) (lf 1693419988264583272) (lf 10469572636) (lf 125358016593996))) (node (node (node (lf 50031738724379) (lf 1044926379994693644) (lf 50031738724379) (lf 50031738724379)) (lf 16711950553) (lf 3391797) (lf 17046683688)) (node (node (lf 1333122667527872548) (lf 122052099571744) (lf 1333122667527872548) (lf 1333122667527872548)) (lf 59930162520101) (lf 3506553) (lf 116554273030196)) (node (lf 1531963) (lf 15906676941) (lf 704523) (lf 954875276826345544)) (node (lf 56630687899719) (lf 1711434936395595868) (lf 1008892084881113116) (lf 9150611997831264501844)))) (node (node (node (node (lf 106507) (lf 1117015860944044122) (lf 106507) (lf 106507)) (lf 6376005711) (lf 1153061708849987774) (lf 1026915279751708712)) (node (node (lf 990895282651873428) (lf 1071984262045827084) (lf 990895282651873428) (lf 990895282651873428)) (lf 15101305045) (lf 3293515) (lf 918828887755554860)) (node (node (lf 103915460059301) (lf 108863999754288) (lf 103915460059301) (lf 103915460059301)) (lf 128108608643239) (lf 85767946993675) (lf 7527136375461634375738)) (node (lf 864795044787617948) (lf 2023651) (lf 1026906483658653724) (lf 123151745499208))) (node (node (node (lf 14161191059) (lf 9371981942711529554020) (lf 14161191059) (lf 14161191059)) (lf 48933972369429) (lf 3244301) (lf 12885426216)) (node (node (lf 12013838499) (lf 1071957876316946452) (lf 12013838499) (lf 12013838499)) (lf 17047486687) (lf 3539291) (lf 125355869110316)) (node (node (lf 1466419) (lf 1044943972181082182) (lf 1466419) (lf 1466419)) (lf 66527500738633) (lf 4832264203) (lf 1008908577555562554)) (node (lf 175926223028256) (lf 8121147495) (lf 8264979100320919928860) (lf 8265096220299510841420))) (node (node (node (lf 1252017190627065862) (lf 855768595756695564) (lf 1252017190627065862) (lf 1252017190627065862)) (lf 48934106603593) (lf 3522845) (lf 125351037157416)) (node (node (lf 11544076450) (lf 972862187813208090) (lf 11544076450) (lf 11544076450)) (lf 140752589652184) (lf 3285391) (lf 1144019866924613684)) (node (lf 12819259559) (lf 130857723248810) (lf 589831) (lf 8412670166292385923136)) (node (lf 15235375299) (lf 136904835801273) (lf 918820091662532636) (lf 116554273046612))) (node (node (node (lf 12483526811) (lf 909820588183601164) (lf 12483526811) (lf 12483526811)) (lf 104576584825608357357961290) (lf 3522869) (lf 1008900880973856812)) (node (node (lf 11611234467) (lf 1044925280483147812) (lf 11611234467) (lf 11611234467)) (lf 13134604257418382426148) (lf 3375485) (lf 123151745466420)) (node (lf 11585104749883086422042) (lf 69826438291535) (lf 737287) (lf 1026932871938015304)) (node (lf 48933703852103) (lf 2007277) (lf 1008892084881145884) (lf 139652204838996))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 1117015860944044118) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 1663051) (lf 1810621) (lf 123155772080156)) (node (node (lf 15944730714125) (lf 12348686348) (lf 15944730714125) (lf 15944730714125)) (lf 1810525) (lf 3522875) (lf 102266124582956)) (node (node (lf 26941055131685) (lf 1044936279626416164) (lf 26941055131685) (lf 26941055131685)) (lf 15906676901) (lf 3506557) (lf 737332)) (node (lf 855787295844221098) (lf 974947) (lf 1144037459110920203) (lf 1008922871206674504))) (node (node (node (lf 9887652997285959254020) (lf 16643981402) (lf 9887652997285959254020) (lf 9887652997285959254020)) (lf 53331750412361) (lf 17249018081) (lf 112155286732840)) (node (node (lf 6375612447) (lf 101165002129428) (lf 6375612447) (lf 6375612447)) (lf 14832738461) (lf 3473749) (lf 954857684774584364)) (node (node (lf 1062952877763674276) (lf 972886383511928902) (lf 1062952877763674276) (lf 1062952877763674276)) (lf 131407143297191) (lf 327687) (lf 12482838586)) (node (lf 69823350956079) (lf 1728691) (lf 774704903854850076) (lf 15033172040))) (node (node (node (lf 1220629) (lf 9372063008604333998182) (lf 1220629) (lf 1220629)) (lf 14564368595) (lf 3326223) (lf 954875276826345512)) (node (node (lf 12013887651) (lf 8560262109091584475156) (lf 12013887651) (lf 12013887651)) (lf 53332689952801) (lf 3490145) (lf 139649520484396)) (node (lf 1466531) (lf 136355080093924) (lf 102259413696523) (lf 125356808634426)) (node (lf 140750441922744) (lf 16712130791) (lf 864776896402423836) (lf 13690912844))) (node (node (node (lf 1777815) (lf 12348293132) (lf 1777815) (lf 1777815)) (lf 53332287332425) (lf 3457321) (lf 1026943867054456872)) (node (node (lf 1368103) (lf 12348424224) (lf 1368103) (lf 1368103)) (lf 15369789603) (lf 3424627) (lf 136347495497780)) (node (lf 1107986675349635222) (lf 7315693645) (lf 13690830859) (lf 12885639232)) (node (lf 14228750530) (lf 9445854496202495295672) (lf 9150503880653881835548) (lf 1144030862041071700)))) (node (node (node (node (lf 13020446866) (lf 15435874390) (lf 13020446866) (lf 13020446866)) (lf 1679437) (lf 14093884496544902529118) (lf 126454307012636)) (node (node (lf 10478164980977407000588) (lf 909835981346619404) (lf 10478164980977407000588) (lf 10478164980977407000588)) (lf 6241869853) (lf 3440961) (lf 954857684640268332)) (node (node (lf 59926672416805) (lf 101166210220070) (lf 59926672416805) (lf 59926672416805)) (lf 61029942616103) (lf 3408255) (lf 1035953265466703924)) (node (lf 855786745484361882) (lf 1007699) (lf 17046683659) (lf 1144030862041055304))) (node (node (node (lf 385035) (lf 9150612004428334268512) (lf 385035) (lf 385035)) (lf 6107603027) (lf 3195139) (lf 426024)) (node (node (lf 53330676293661) (lf 828753600833699860) (lf 53330676293661) (lf 53330676293661)) (lf 69825498701915) (lf 3408215) (lf 1008900880974135340)) (node (node (lf 4228259887) (lf 122058139484240) (lf 4228259887) (lf 4228259887)) (lf 9076870067985174806694) (lf 918828887084204043) (lf 8265060181606887161914)) (node (lf 140200686117051) (lf 958549) (lf 954848888547082268) (lf 1117018059967332424))) (node (node (node (lf 10182981046450943836164) (lf 134705745166440) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 9003002018649834406036) (lf 3227927) (lf 13690830888)) (node (node (lf 29139809902627) (lf 101165136478230) (lf 29139809902627) (lf 29139809902627)) (lf 12986944728738600452128) (lf 3424613) (lf 105557948629044)) (node (lf 1387172460461703204) (lf 16644907238) (lf 12482723851) (lf 139650460008506)) (node (lf 1663171) (lf 2023655) (lf 918820090991411228) (lf 8412724216084984234060))) (node (node (node (lf 118759605059732) (lf 101166210138124) (lf 118759605059732) (lf 118759605059732)) (lf 136904298930389) (lf 3178801) (lf 1144039658134208552)) (node (node (lf 15436406946) (lf 122058139484192) (lf 15436406946) (lf 15436406946)) (lf 1859779) (lf 3424633) (lf 1008918473160097844)) (node (lf 16711688377) (lf 1941733) (lf 1144030862041055243) (lf 9371972915721065496640)) (node (lf 43435608825923) (lf 1007725) (lf 8412670146501176623132) (lf 123159530176596)))) (node (node (node (node (lf 188423) (lf 1144050653250650198) (lf 188423) (lf 188423)) (lf 12249124504285601153036) (lf 140203773386943) (lf 94563771711528)) (node (node (lf 120956816408724) (lf 1044946171204288524) (lf 120956816408724) (lf 120956816408724)) (lf 6241820749) (lf 3408201) (lf 11543314476)) (node (node (lf 11068532859376786292772) (lf 972878685722574886) (lf 11068532859376786292772) (lf 11068532859376786292772)) (lf 108203214782563847118798886) (lf 85765396856843) (lf 15435874356)) (node (lf 12953559213) (lf 679987) (lf 954848888546983964) (lf 704584))) (node (node (node (lf 5570224147) (lf 139653010145376) (lf 5570224147) (lf 5570224147)) (lf 14295916691) (lf 3383707) (lf 12482723880)) (node (node (lf 2885984291) (lf 101165002522644) (lf 2885984291) (lf 2885984291)) (lf 69825498701903) (lf 3391835) (lf 11543461932)) (node (node (lf 7449600047) (lf 1044953873154637912) (lf 7449600047) (lf 7449600047)) (lf 66527500755017) (lf 1026915279751708683) (lf 116560715481146)) (node (lf 1581121) (lf 2007253) (lf 10469408796) (lf 17046683720))) (node (node (node (lf 14295474325) (lf 909809593067159564) (lf 14295474325) (lf 14295474325)) (lf 103367511432038939215052822) (lf 3391773) (lf 1026937269984591912)) (node (node (lf 55528894308389) (lf 8560262110191096102934) (lf 55528894308389) (lf 55528894308389)) (lf 1153045214564942040) (lf 3424615) (lf 1008911876090232884)) (node (lf 12416606375) (lf 16040681643) (lf 12885426187) (lf 8412634137495366893632)) (node (lf 14161600707) (lf 1693419988264583256) (lf 1116978477548503068) (lf 9371972922318135263308))) (node (node (node (lf 85231410240267290920763402) (lf 1071947978161569804) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (lf 136354476007636) (lf 3424565) (lf 864785690750517292)) (node (node (lf 1400875) (lf 1044953867785797664) (lf 1400875) (lf 1400875)) (lf 13134604257418583777378) (lf 3539321) (lf 1026937269984591924)) (node (lf 11585104751532957909034) (lf 15906676909) (lf 139646433148939) (lf 112155958018120)) (node (lf 1630402) (lf 2105581) (lf 1026906483659030556) (lf 9371972926716181774420)))) (node (node (node (node (lf 221195) (lf 1144037459110920282) (lf 221195) (lf 221195)) (lf 7449747535) (lf 1148553160883421374) (lf 11543085096)) (node (node (lf 120958896808084) (lf 828747003763834900) (lf 120958896808084) (lf 120958896808084)) (lf 15101305037) (lf 3391821) (lf 918828888023990316)) (node (node (lf 103365704237220) (lf 12348686384) (lf 103365704237220) (lf 103365704237220)) (lf 135805726957799) (lf 1008892084880637963) (lf 8412580091001303466042)) (node (lf 1564735) (lf 2023635) (lf 10469310492) (lf 125351037190216))) (node (node (node (lf 10403111059) (lf 136354743648356) (lf 10403111059) (lf 10403111059)) (lf 12544308438262711230546) (lf 3162383) (lf 116553870278696)) (node (node (lf 15235063971) (lf 8560181044298291658772) (lf 15235063971) (lf 15235063971)) (lf 17047486687) (lf 3318163) (lf 9150611975841031946284)) (node (node (lf 3959857203) (lf 8560262136579375169606) (lf 3959857203) (lf 3959857203)) (lf 66527500738601) (lf 116553870114827) (lf 1026922976333479994)) (node (lf 175926222913568) (lf 8121147479) (lf 8412553052910864777244) (lf 8412670172889455689804))) (node (node (node (lf 10256777031044682629126) (lf 909811792090447884) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 66526426882133) (lf 3178785) (lf 704552)) (node (node (lf 125355869642914) (lf 8560027925209495666714) (lf 125355869642914) (lf 125355869642914)) (lf 1859683) (lf 3309935) (lf 5771952180)) (node (lf 12013854871) (lf 130857723052202) (lf 589835) (lf 116561118134336)) (node (lf 14295867587) (lf 9445854497302812360920) (lf 918820091930968092) (lf 1008922871206690900))) (node (node (node (lf 12483518610) (lf 1044928579017981964) (lf 12483518610) (lf 12483518610)) (lf 104576584825608357357961242) (lf 3359035) (lf 11543150636)) (node (node (lf 12550774955) (lf 891813892295540772) (lf 12550774955) (lf 12550774955)) (lf 13134604257418583777316) (lf 3391869) (lf 125351037157428)) (node (lf 105016045559979) (lf 1648378493358686254) (lf 737291) (lf 13690830920)) (node (lf 57729796874311) (lf 2007261) (lf 1026906483659063324) (lf 125351037190230))))) (node (node (node (node (node (lf 1335443) (lf 1035953265466703958) (lf 1335443) (lf 1335443)) (lf 12175202411205714526218) (lf 1153055660864929980) (lf 9371954881531346681884)) (node (node (lf 18143888187405) (lf 122058139484172) (lf 18143888187405) (lf 18143888187405)) (lf 6510321755) (lf 3350935) (lf 9150422824656682041388)) (node (node (lf 26941055131661) (lf 1071957877390688292) (lf 26941055131661) (lf 26941055131661)) (lf 9003074085041039229092) (lf 3539325) (lf 136347495645236)) (node (lf 855787295844221082) (lf 974931) (lf 15301640203) (lf 1026937269984591944))) (node (node (node (lf 9887797112474035109892) (lf 17046683738) (lf 9887797112474035109892) (lf 9887797112474035109892)) (lf 53331750395977) (lf 17249018049) (lf 5771788328)) (node (node (lf 2080595991) (lf 855765297221861396) (lf 2080595991) (lf 2080595991)) (lf 1008927826794610844) (lf 3490133) (lf 954857685043019820)) (node (node (lf 129754989961380) (lf 999907981276201030) (lf 129754989961380) (lf 129754989961380)) (lf 9076870068535266394310) (lf 327691) (lf 1116994970222919738)) (node (lf 69823350956063) (lf 1108019663920054450) (lf 8412490002516081475612) (lf 1117015860944044104))) (node (node (node (lf 29139004465171) (lf 139654620758136) (lf 29139004465171) (lf 29139004465171)) (lf 14832804051) (lf 3227925) (lf 112156226453544)) (node (node (lf 15235113123) (lf 8560289130689348747284) (lf 15235113123) (lf 15235113123)) (lf 53332287299617) (lf 3514795) (lf 918836583665713204)) (node (lf 1466515) (lf 136355080093924) (lf 954865381221548043) (lf 9371972912422530613306)) (node (lf 140750441906360) (lf 2040055) (lf 8412580074508629049372) (lf 1026932871938129996))) (node (node (node (lf 1515669) (lf 104457765650444) (lf 1515669) (lf 1515669)) (lf 66526963769429) (lf 3195179) (lf 15033172008)) (node (node (lf 88859811084653856798556166) (lf 108863999754272) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 1892579) (lf 3252619) (lf 954875276826345524)) (node (lf 1107989974287171734) (lf 7315693613) (lf 116554004594699) (lf 8412724209487914467392)) (node (lf 15302492354) (lf 1040507) (lf 954848888681562140) (lf 1026937269984641108)))) (node (node (node (node (lf 1409392645) (lf 1144040757645852758) (lf 1409392645) (lf 1409392645)) (lf 44535388921869) (lf 14093884496544902529086) (lf 136349911810076)) (node (node (lf 10478164982626875768844) (lf 1044943972181000204) (lf 10478164982626875768844) (lf 10478164982626875768844)) (lf 6510321749) (lf 3506497) (lf 94563771940908)) (node (node (lf 59926672416781) (lf 891813892429758502) (lf 59926672416781) (lf 59926672416781)) (lf 57731273252903) (lf 3441023) (lf 15301640244)) (node (lf 12953559227) (lf 1007667) (lf 774704900767809564) (lf 6040502344))) (node (node (node (lf 9961593105864873558022) (lf 9371972933313251541088) (lf 9961593105864873558022) (lf 9961593105864873558022)) (lf 6107619411) (lf 3260675) (lf 136347495333928)) (node (node (lf 1297089471455674396) (lf 101165002260500) (lf 1297089471455674396) (lf 1297089471455674396)) (lf 53332690001999) (lf 3424599) (lf 11543429164)) (node (node (lf 7449485359) (lf 127555697705040) (lf 7449485359) (lf 7449485359)) (lf 1908841) (lf 954857684640038923) (lf 112162668904506)) (node (lf 17114341567) (lf 958517) (lf 85767947190300) (lf 15435874376))) (node (node (node (lf 10537312403) (lf 101165002031116) (lf 10537312403) (lf 10537312403)) (lf 52232641372183) (lf 3277079) (lf 116554004594728)) (node (node (lf 55528894275619) (lf 891813891356016662) (lf 55528894275619) (lf 55528894275619)) (lf 12986944727638820388896) (lf 3457381) (lf 918839882200645684)) (node (lf 1387172460461703188) (lf 16644907236) (lf 105558888153099) (lf 12885491776)) (node (lf 1728707) (lf 2039929) (lf 85767947354140) (lf 123158993305676))) (node (node (node (lf 1269787) (lf 891803990382395404) (lf 1269787) (lf 1269787)) (lf 15101272277) (lf 3211569) (lf 15435874344)) (node (node (lf 26940786663461) (lf 127555697704992) (lf 26940786663461) (lf 26940786663461)) (lf 1859747) (lf 3449251) (lf 13690830900)) (node (lf 2039993) (lf 1941709) (lf 6040502283) (lf 126456722931776)) (node (lf 47833655337027) (lf 1007709) (lf 116558702215196) (lf 9150593983432754987092)))) (node (node (node (node (lf 319495) (lf 1026943867054456922) (lf 319495) (lf 319495)) (lf 129757137707210) (lf 1153061708850118878) (lf 94564040146984)) (node (node (lf 990895282651873428) (lf 1071967769371164684) (lf 990895282651873428) (lf 990895282651873428)) (lf 6241820701) (lf 3457353) (lf 1116987273641525292)) (node (node (lf 11068532857727317475340) (lf 1044936279760633894) (lf 11068532857727317475340) (lf 11068532857727317475340)) (lf 108203214755541699262988326) (lf 837755296490422283) (lf 16643981364)) (node (lf 12953559197) (lf 111830139851395718072385586) (lf 85767947091996) (lf 136347495612488))) (node (node (node (lf 10403094675) (lf 9372063005305799114848) (lf 10403094675) (lf 10403094675)) (lf 116562394103954) (lf 3178765) (lf 1116994970222805032)) (node (node (lf 11208532131) (lf 999900282278887444) (lf 11208532131) (lf 11208532131)) (lf 69825364451415) (lf 3440987) (lf 8412724198492798189612)) (node (node (lf 35737416605737) (lf 1071975470918910040) (lf 35737416605737) (lf 35737416605737)) (lf 66527500754985) (lf 11543085067) (lf 1026922976333447226)) (node (lf 35738356162593) (lf 2023543) (lf 7527109337371195686940) (lf 1144050653250650184))) (node (node (node (lf 116558702747794) (lf 765696601867108364) (lf 116558702747794) (lf 116558702747794)) (lf 1777753) (lf 3440925) (lf 14227767336)) (node (node (lf 55528894341157) (lf 101165404782618) (lf 55528894341157) (lf 55528894341157)) (lf 140752589668572) (lf 3457383) (lf 1026926274868150324)) (node (lf 12819308711) (lf 15235375275) (lf 1144019866924613643) (lf 112163071557696)) (node (lf 15235342531) (lf 1693419988130267224) (lf 1144000075715379228) (lf 136353133035596))) (node (node (node (lf 102814874558611) (lf 101166478606348) (lf 102814874558611) (lf 102814874558611)) (lf 52232909905947) (lf 3473717) (lf 918828887084269612)) (node (node (lf 10994466657705893576714) (lf 828753601907441700) (lf 10994466657705893576714) (lf 10994466657705893576714)) (lf 107598678076773038304280612) (lf 3187075) (lf 14227767348)) (node (lf 11585104751532957909018) (lf 15906480301) (lf 123151745499147) (lf 112156226453576)) (node (lf 15436669122) (lf 2105565) (lf 10469687324) (lf 126458065109076)))) (node (node (node (node (lf 352267) (lf 15301640282) (lf 352267) (lf 352267)) (lf 5302214727) (lf 17249067257) (lf 1116987273641295912)) (node (node (lf 2214846491) (lf 7010456383720266088468) (lf 2214846491) (lf 2214846491)) (lf 15101304989) (lf 3375445) (lf 8265060173910305767468)) (node (node (lf 1062952877763674276) (lf 118759604551728) (lf 1062952877763674276) (lf 1062952877763674276)) (lf 131407277777095) (lf 1026906483658555399) (lf 105565599039546)) (node (lf 35738356244527) (lf 2023603) (lf 774704901304713244) (lf 737352))) (node (node (node (lf 14161207443) (lf 139653278580836) (lf 14161207443) (lf 14161207443)) (lf 102762974726248130400632852) (lf 3211535) (lf 5771952168)) (node (node (lf 11476983971) (lf 8560199058696801173524) (lf 11476983971) (lf 11476983971)) (lf 2080991) (lf 3375457) (lf 9371972904725949218860)) (node (node (lf 3557187619) (lf 999917870841004112) (lf 3557187619) (lf 3557187619)) (lf 57731139051561) (lf 5771788299) (lf 12482986042)) (node (lf 106115624304824) (lf 8523800663) (lf 102265050841116) (lf 116561923440716))) (node (node (node (lf 10256777031044682629126) (lf 972862187813158924) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 53332287348809) (lf 3211553) (lf 123151745499176)) (node (node (lf 15302172834) (lf 999900282681540634) (lf 15302172834) (lf 15302172834)) (lf 6913040483) (lf 3482023) (lf 6040387636)) (node (lf 855785096216887446) (lf 129757540335786) (lf 954875276826345483) (lf 9371900858127027437632)) (node (lf 15369609411) (lf 9445854497302812360888) (lf 8265060165114212745244) (lf 1026937269984608340))) (node (node (node (lf 1286173) (lf 12348424204) (lf 1286173) (lf 1286173)) (lf 104576584825608357357895706) (lf 3391803) (lf 1116987273641361452)) (node (node (lf 12550758563) (lf 101166076264484) (lf 12550758563) (lf 12550758563)) (lf 15638241507) (lf 3416479) (lf 704564)) (node (lf 105015911276699) (lf 17114718439) (lf 139646433181707) (lf 1144026463994478664)) (node (lf 57730333745223) (lf 2007229) (lf 10469720092) (lf 737366))))))
set_option maxRecDepth 524288 in
private def p19592 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x702509c2df05ed28461158259047d282e1158a0a941f0ac420882cb141b13142884a0b84b2104411f84a30a1d28262138406940f11542604a0582e20f82501c1cd03c9280625384e093ff0a1c16549fd8942132c17a83910479085614a821493f70ac413082ca93f312044c9850893ef03f44bd49ed84ba27b411f49f585c60d624f9c19d030d27c625082b109820b224f7c2ad04fd27b625384f307a927ae251823e93d30ee41ea4951852625424f3c267047927960c884068a0b0a2428249e3939a06ea4f0c05504990236025808c93bf09744aa49dd81fa0d6a4edc9c907a125d607e818492d304f40bd495593920f524a8c01d003602b4045450b93aa12dc283c4ed07a9141611682808a07003c00a850300b6112622484368a07021c012450185ce0d6216cc29f01390b4e16c83f705a5111e1b68446812b0bbc04a41d78546101a0eac1d703aa0e9a231c463088513fe0e881e489fb08b413d445f86de0d7a21cc2a1080d02be05780270872117a27bc1d103d1111e171835e8877111c21d44ef827a05d2273c2a104991396446830f1129017600580de800b01744ba800488bb072c0fa443d887a1172090c415057d047609084030239137e1b7840682530dc409140f7825203da26ec3f3092206ea0e8c1d1039e0e9a09cc41f12d103de05a813901ed059e27084c50591057e0af839f02cd10d61f3843489b30f9c4a8405b8142016a141c3e9050509fe1f4827e84f70fa413d42f987560be217dc3ab05f500a600d802881ef007c07b402580360092103c021040d03a600b80e881cf005c073405d802a0172013c01b004d05461d78150829f0ebc0a74153875e054a121c3ad048509061d68240847f0eb411f414d875e05321e9c3a907a510361f3840c82eb0fac0ba428187d20a0213ec3e904f9135e1f4895482f70fac0bd417987d605e20bbc3eb02ed0f5e1d483d6847b0eb411e440f87ce103a17ec3ab05f90bd61d582f485ef0eac17b44d589de1392266c4ef09a912be27784ae898f13bc266449d89fe136224cc4ff093911a627f846888ab13fc22a444789ce111a21ec4f70879124e27b84988923124c24844858926121223dc49308f5116e249845a898b131c26244b9898e12e2258c4c70961129e26384a688b3131c22c44cf89be135a24bc4df092d121e26f84ce86d7142c1b5409f890e027a25ec4bd09b90fce28383f289c314141f944d989fa0fca217c50307e50e5e28083f286d713841cb409f89b20daa002c42f000900ce04f803289f30ebc27c49d587d22752208c3e7082126261d8898892d70ec44b5430787660c1a1eec3b107b909361da824c87bf0ec41ef43e387620f8a1f0c3b107c1074e0e981f4838b1084203407586e6101a019c01d0066020403a409585da0032049c095080a024a0dfc1c507f206fa02dc03100b5138e05b80de888b05ac0e0406380c605a2017c445005d10f621e802e887f13fc2718396885b0014017843f0859276605c812293af02e406d49d5850e08bc155827c938b0ea44e249d3826e06f24e8c1a30371273e286847f89fe11fa4e6c4ed0919272e1e989c987e613ac27f84fc88cb137c23249c793160b2a4e2c3b907a5270e28684b589fe12d2276c4ef09d9270625884c70a21128627f84a08a130ebc09e814e88230efc158841089f304f40a644db8a1614244da446781ee00bc21f84668887005402d405f802a00bc221805e88fb142c23e446f875e05344d983d28273119c2378138887313e421c446d88da04e221ac43508211106220802e88df13e42374431886200ba226c4e70899110e22684e7088110c62188442889313dc224444f81aa19f2218c431089e016a228c4f908a110fe27c843e88bb11740574463889e136c23149bf807a01f2236c02f08da13dc21e49bd8016036a4ddc40f086b142421a84fb89f60fca4a8c3b912a1269e4d3847c8183030406183a693730ed420349b780e602224dac3b908e926664cc847c936713ac239c4ff08e526c61e081f304a126be1e383b1084e05b41f040bb817600324d6c2c9094213fc26049ab815a06ea23ac3e7082110ce23a81bb086612324d4c509134f142c23849a5829e02f61f980bd08e90f561d483d489cb13941cb49a388ae128e27784a2896712cc285845293430f0c20c499f8972131c241499d893e266e28584b29333142c2744997893e12ae28584aa932b115c4c9c4ef08e926461528098931f065c203498d8592262e27684ef0985262620f83de930f0eb412d822b0479261600481e4930702e408d8100930306b40c3497f83a6082a4bec749066e18d2230c13908c213dc236497b8322062a4bcc42312ef0654203497589b6113a4b9c3ab05fa25c61f984cd017b13bc28040bb817602f41d3496f8d8606443a5496d853a085a4b5c3c507c50f961d883e492d30ec41e183e083ef072c0fb496787e606e427e84ff091525961528199080d258e152840692c309ec1f984b30a1613ea4afc0bf020125761d483d305ee13ac265c4ff0995256e1f4828b06d2256608a846b87e611ac26f850292af0a742034955850e09f24a9c03b0086025a4a8c3d3081e253e274894d8a1614224a5c04300f1251e4a387ed12930974401494784c2099c3f0494587520d0413583d6928708cc11a800c92830a1c1f482ab045e09ea1e8c3a907a1) (ReplayFast.packedGroup 6 0x1e40c5465581a2195251bca3704852c8e06a862096430ac42064b1f878e05b40b04ae184562b8258eca4302a52c6e2538a769633050c1e6816493db0ac44f64b1795560e9a518c3ad1461105e1e18416961b0eec58641db83b2076a54fca9f07e52c560c781430356061a3ddc2670bd7012c57145df8bbe1eec2ec82910bd51eee14982990f75177e14a828f052e177a26ec0ad09b92c4e1338ae394722b8a588c19102452c060258a3916012c3e065814c93030e7c4c04b0d86620f4a585c47908f6129c1f9838d04812c260d883cb08352b060258ac104812c1e1d78954960b0ac45134b0380f225ea4b8c97105ed2c0656e83d495ff0adc13d4afd8596262c1e84afb8772141a57cc19514112bde20f8ac695eb01bc4b44af384ce279c1eb4af187621094203441d836210724f3c4eb0942279a577c04b136510761e5841c934f269c2774aed87d628d61d78a349333068c4e2899909dd26ce28489b313892b4e569850e95d70974134879495d3099c4a44ae782c62b9601e807895c70f54561c4eb08e612845614ae191b208fa543ca8707ad2b3e1f38ace952312741cb84eb13262a441e94adf8096054a500ca0104811e06130826b0f012b7654684ea95b708b452f499d845a14144ce823c95b30ab454b48b7845622da56bc99b097d28261d88a0895ab25a44d384f8954f136c1ea4a7f83461ce2506c2b1059527b62088a0d14fd22ee12c804b015a2a9c50848b780960ef44f648b1916222ec20588b695a713b44e24ad18c1e012c3fc4acf893a13ac4e24acd84ca099c3d64acb89d60f42162c8b5114a0b1445b4ac9815a0222563c3c308352b1605687708f2f099413382590f2d2b0e11f8ac1872a053a557c3e7077225524d1c9c907ad0df614b89a2844308841be4099853e0262014c371155d0046008802893df0a1c4f744d987521362013c00f004d295e0b88a5694230a3c508405b802a016a4c0c18f13012ad62118ab493eb0db44fa4a95883e2a524d0c41f13412afe00e801f12d12af606b81169577050c0b04ab9877e103255bc1ad08312ad60d7849a9567001c06f48db85c60db418348698842106a2eec289052e0a542ee485f90be21a446d4ab185360932422c3c1077a0efc42249b7879a0b8419345b38096282a2d3c28d136d167e021807c8b230dbc176820906b1163e2c785910b3e03542d3459181a2034c2d9458f8b1e166c06b8590955f03f408f4aad832e124e21181c0887f0d9417a443785be0cc41e984eb099610fc1f682f4840f10dc2498206804b021c0124aab845208f2554c289045a08f2553c4a109820b3a552c289045a2a924a7c40d129e0f52057c00f015d017e050805e954b128411e4aa3846e0e9a42fc0870102217a012c10b0049009e0438026815f021c057404d801e0132014c10b00512a860c98078953f11ec0a94a9d877a0f5254dc3d31366053a54cca4305f92a5e26d89c4952b0f0c1ee4a93851228ea548c389029d2a3e1708306951b11cc0a9404d810e0132545c3b908192a260d189b4950f13ac542c47302992a0e06a84f8949329241eb4a81899610ee06b836705f90136013843b009929fe14782ca93130f0c4c44a5186ce294253ec22b136129ee1ba897894b30f1c0b68a5894f30dd42034a77845608f253aca43029929ce0dc8a718922144a537c1991431265e1298997047929b6170832a94d70d541ab832694d3050c4f1c191030d12f60e6820a89370f2c20c437d840e0df425e849a92c7064c4b141db83b60e9a4dcc9e307ad02660cc809905b2267e01b807c86c30ef43ff83bb077a20342108389076e0e1c1c183a914d206740d8873914d629b4154841505ce26e44cf836307e613ec242899b02ea09ec07a820506c1267e1738389070e14041ad820501ea09ec4cf817493730a1414582890f8a1f841b789b894db10841db8a6c94d710845358a6d86fe105a535c4050806067421082a9082a0b9c280835b040a03d40ba848309720a0c13d806f00e60a242fb87e10126092c16d4a69877a0edc1dd880d0842286e1bf84188967063c50d408b8966022a533c18f080d29961e4841692ef10a44bb4a638726054251cc387071228e2453c3cb035e229a530c3b907a1282e1478a0a9307260c2234a5f850e0ab413d4a5d83320ddc09149a3811e268c1204a41875e290252dc3c514b3109c1ef4a57884e09c41f04919875209ac1498954820f24644448107124129561e18a5384e60f82528c0d305f9293e0e4842c944f289c1654a4d894e08f2525c2a5042d22761bc840e909f229444e8083109d292627584730a11291e0a7847b09ea0f52522c2f71487121c23b4a41817a13e251fc4eb147b11cc27c4a3b845a08fa51cc23f146f053c46cc47b0951229e211841a86330c641d3489f885e121c17a486787d61272428c89f10a2229c0428866913f227c46c4a35827a2692519c2ad04f927ae4f583969463280411e489f913e021c42d48518102020c4284869810a21a2517c0bf01d928b61c2839104a104461d78473093a04440a940c7818a031c1d34a2b816e03b2514c0b90201136e26d84e89387270c13e4a27898a1382512c36f06b5288e020807c94430c0c06f42e985d2287e1e683a6943b067407a8184891b264c2464a1b8356050c0c24a19854a027250bc7170c5a0cf43874a15833a)) (q (ReplayFast.packedGroup 6 0x2dd61548b810375112612e8b7513d1016e224805a97f30b8c1ad448b97f2122a606c27102711256250849498171424604c8d91421106e0ce841a980f0a3c53b4c0585ce2772589c28f162529c65388bd0980708ac1288b7309593006148849c97ff0d6c07a896897fb064c0c34bfb840a0d624f0c2a313c12fe623f817697ef01cc4ea4177827a05da5fac2a3131d2fce14b824286d70fac09e836a97e30a5453b4b7589d62dce2508a7692eb06444ba4b3f93ba03f459f49dd86e22772012c00f00492d6e2118b7287cb109c1f24029832200a25aac37516e91d061f38740886f0f1c212816f14a510c61d5843682230054218410f96aa0fb4087811116b52d5624e83970916264c5aa81bc96670eac5994bef85160e5a5f6c04b0a112fae14a898694ab108452a4be98b4e26564ca8508956309bc5584be784de0b525b9c18f16e5298605682930595136e26d8a6096ef0d6c4af832c93e30a3c4f846ed96ee1bb2594c28916512f960cb82d88ee71dcc14782950ef10cae1e6832a97c70f344a18bca80a70a8c029800c96eb0b9406c8306908b003403b8b74901f21144074be18562059a5c2c05504de024c2cf824c95b72e1456d4bdf827a2f5a5eec26f12792f3e0688bce8e830fa41f587408e772f7439d828b0e592f7614382910e552f6e1c48474820b04142774bd983461e5a5ebc1a302ed2f5600380da97a7073400641d983b2082a219c19d086605325e8c1a3037526a64d484f8979f1e5c24684f880a7014c0c98077012d2f361e68bcb977e0e9a5e4c0d1178f04dc08940f181a203c25e2c0d109f12f0e0b2803f074d2f06171835f13ae0c1a5dfc145028e00324a7c3b9129d2ef61c3823c939f0a4411382ce82f3068c23a89cf02f12eee1518943001a014c1264bb980d2024a5dbc3a502c11c8e1348722976b068c0ba4bb38f6a089c3ec4af1853e2bc201dc03900760e9a5d8c043074d1b5627c81a3134d1b4e51f89c48da30dc4171835f039a297410546cd8daa1b3436986cf0da20ab44d64b4387a627145a1480f8776203a5d7c7390e9a0adc5694bad8dde089c37142e987660b8c1b880fd06b60d7c5d6820b03b20ba25d6c0fd14b92b4e5698a8a85d303f40cc814316ba0ba41c04bab81fa12ca5d4c371053e25da5d3c6ff04c61b8a522c81304c61ed2352c0d714891a36346826904ba1a3a346c6a504c61a325d2c22d0512270a54cca9902992e8e1dc8ba1877a204a5a8c0d716a12e7e1458b9486770cec19e8640973b1fa414587be970f1b0c06b871693872e1c27d440d877e0adc11789c3081928162128273140929d653a82f697370adc4f949c19382094a17dc36705f52bee11689f389d613a425a894d13e609f2553c98d13a9143e1dc8aa6898f104457d850e85f70eac06b8397098e264c17d814c8a170984285411581ea04525ccc8d904812e5e5c38470972b0efc11782b7138611d25c9c81905121fb232fc6490516197a563c41f05722b1a591c0d716452e3e1518b8e97230aac4094b8f94ae0e745c74b2396461a025c7c05504e209325c6c16f07c128ce1478a3297170994554450b877a142a5c4c3c908312abe1d48aae970f266c13e49f184ca27c44c349ad844e09944d68aa8970b12dc2518aa897070aa45c0c19d15ed2c3e09d8b0e96ff05bc1ef4b7d82de0f8a519c2870fd1287e003800b046d277e24e850d08192636037809693030ef44ef441b8552106a4a4c27b13020a02402c98d07a9135e11684d68fdf002c0f247e3870e28c23c2c3b305c2287a3b9c77305221e123d3c22d14651e5e09b81b88f031e9c3cb87810fc51f760a581848f4f1f744a487a68fbb1f743f782630f091e9e3d3825b10091f8e3f1825f0f152dee15882ad0ffd2de61d4849c8dbb098436e498180de26024d1c3a913452dde14882870dd52dd60a5818693030aa44c0414b8292052c00649a5875e26924c0c98116d92dce0d681c096e306145b7c353074d2db621181ad08350f96138817107c92dae113879e96d3078c3e44a7386860f8a207ca73081d2d9e068814c95730adc55c4b65856e2a2a5b1c1f506552d861d9837312c52bfe1178afe96bf050c0d8818696bb050c0d8818496530fa45944b5b891606f25acc0ad08ae023a5abc2b1059125ce06b897296ab042c0a94417883e105a5a9c06f16292d464e28b4f92ba13ac1c98a8494eb0e2453a445b95ba0f5a17dc39305f5115e1d7845708b6264c1f9838f029d2d365218a1295930a4c564481b845e09ea3e8c291050e1f1a30cc0d701aa18623e5c7cb05160a1c3e847cb90360a443e54a639326298a5a5c3cd05d60e9a5a4c0d701aa187a380c2b7055a2012376c6ed05161c025a0c3a1073a2d02592c14303172c9401b818a92ab0ea44aa4b47844e0b225a2c7cd0516205a5a1c3bb077a203a5a0c0eb0659276e1d489da967f0e8c0c24b3d87aa032c56e46ad8d26098c356480184c62002332c0d10cc92916522815296772cec14882930bc1166614c859896771f3414c86028b632cec37682990b612cee14882930b5527ce4da806f13e52ce61d88143078e0e9a59bc3af09392cd64c68a6096670d9c24e499d85122672526ca4d09a1184e06b80d50c252cc614482950f8d2cbe12b8a30964f11ec5934b2d86ca28c2595c26504792ca61168a30964f0e240a64b258286) (q (ReplayFast.packedGroup 6 0x196263ec0b7136e037a63dc20b06bd0b5621082d48b330a442cc4b4d969a1d3a63ccbed0fe12d363d987b50dc626643924b2390562024158883e95431d3c2e980ad0f4921e60c880fd02510636550818c8f33281c2f182930f9d1a0615682ab0f3110e61da84388c632c8c31880d301aa1a02027c04f01251ec600f801b10f1190e1b383650d41125637287270f62190c06a8a8306662d32100c25b130e12541004c778332183a63ac1d5065931ce1a688da98e302d423346c987d20fac3644c6f84d20f5a548c3a9152130561bf850095af11fc24d44d789ae2b5c530431387260c4a557c3bb066e0f4a24dc3f906fe126c5578c1497af12ec25c84850a222f5a4e6c1bb139a2712636c72f06ca1d123afc07300961d7a5cbc073172e14225edc0d515312f5e5ed8bd698ab1cb414985b6940f0a4414c860487470e8c5034a35852e012c51a475b8eb61fd24cacc5513d11d7e4ca875e97a31cd42df804b0d952b161ab83a691b320cc562860e8bd702045e8415191b20542245c6090e1e1fc42f5883c873f02b4245415b87460e7c194815b083131ae11782b704a131a61de879480a301440064c6784b6319a01ec14700792cae1478b2a96430efc5904041832201025dbc33d176d315e0cb8126811b0a5c0464bc38852315a3ddc3cf0f751e6e14e879a90af006c42b4981875a2602422c19310892e160a38bc296170eb45854b01852e2c0245dc297117510c61dd8430957b0a7c5c249ad86ce2af2407c28f13591eee1dc880e8f4f0a243d347a1852e1eea3cdc42905ad1e3e3c787a105621e6a383c3a9075e1c1a4e0c29104ce27025c6c2711719271e4e38a9c98cf0a3c58d4c65832e1112631ca2f0309032607580c898c310a40e3c197038d278613789e098bf0a740e24c5d851a01cc4e14c5b86ee2b2a62cc29f05b528ee1168a3b04fa2636022898c959f0ea45674a79876629e262bc29b17cd31564e68bd098a70d0c52c4bf380962fca3afc04b052e0222230c0ef08c1172e3af804b0b9511ae011829908d60462623c0d101a61c3a3c3c3ab075a1e1a233c01f08cd2c7607f80c894272c745094a07969605922d3c5a7140e27fa52bc3c314ad27ae1d689ea92c70dbc4b149cb8752272a566c0d511392abe0ce8c4693db09644f6489d875e10bc1f9848708f62b3417b450f85ba0e1444e835a8587068c55789e90a1e13d4161849117a128fe51f89e898a3098454e4bf184b22fc25a3c1a308212cd61488b46953304f454c4a2d84d6089415a8b34862f0f04516831683ab07540fa4bbd977a0f5236dc42914cd1b3636686da843f008410f4b0d872e0e2c17a4b0381fa2c341748b0295f30dc457c4b6b96d61f22627c00b0201290e06a8a4302a5276e13389da989b06042cf40dd800e0372625c0fd03220492624c0d5027a11ba01ecb15096606ac01e8a2f02d125761c5895c988f03d40ba4c458332025a521ca4305f12a86550818498870a5c2e74c418f920d9440f4c3f90322dec4134c3d831e070261dc39d074a058a110c1c904412e6e1178b9a9873013c5374c3786e203f41af4c3583ba00320ebc193076a075a5d2c3e9075a2e92619c377149530c61b78500985f060403e4b6f816e22925a5c0c101d92d061b881268827104c5b749f9828a2d045a54441843a04d4220415d82ba0e9c0e8803f128608da452c1d100190c764fc817686330c7418c485183320272427c797091a2d9a351c36706ca1a8a042c085109d1d6e3ad81a30e6506de42881b7010a22920dbc1b7010a22ba271c3b309c518e6018811087bb09cc1ee46238c46184c31c4c2d86d2045a5bfc3c716fd30ae0b7815e985307a4070c00b01c1309e00581e890bf08ac12e823e8107217c0414a4f853e07124ddc3b9137525961bb896489bb0a4c26e421f843e293a612c22f04f9308e197816f1311092e12581e8864f0f24173832698430cf406a8add1389307e1f888a9867a22a260ec293051e17b260dc05514dd16ee14882990b752c3600480fd150b082c223448b8346122c5e8470989961ade542839305f119ee1b28a748c5718ac38480d30cf5199602e81e88c33186433286b6959b0e4c0a649fd87660ec41a749c993922c32416c36713f9039e09580e68bab012c2ea47f38fe62b344164c1984d230623d1c7a3159a1e1a60cc26b0fd5305e1e68168982b0dc4173835a976f03543694b5185422822565c3b50332075a53fc03b001927f606b8a74938327f4565497b874e056c19648d781f225ea193c37f064d22a606a8a7491430dd4183486586fe105a42cc3b906ce2d42429c2ad151518be11583bf08220ac412c89c0810f12ac128404181fa06240c2804100f1021604380850c5d11860858460810f021c3174839873a2eda017c0a3005d204e3b18a7f1025020e42988a1010622a2317c86501022162042c08511ad0cc61988c150ce1187e335862f01ae187a388c0d101a61c42198c8390cd20cc43374839866e0cf441c4c15907a0ccc4204c13867e20f2063c0c7020130461e7834e981f0a6c13782da90af007c00e885697f30b841a183068593088c10e82c8969f0db45fc482f8fea09bc4174a75969e0e1453a4b4f969e0f4a571c04b052e2b8a4ffc2ab13fd2e0607580da944f0a4c51344c784c2131a1aec20506f203d41ae4a0986de28220dfc16b037d) (ReplayFast.packedGroup 6 0x1eaa196c32d0a0110c61da8bf484db09842ea408b81160a0210dc49504da295c10d843104da1ecc3d586e5075624dc55a837f13921eba249c16b09251b961368a05032a09b4211849506c610e4372426d843609b4218c5d3051a1e7a136c26d0e4e2a541978495083e10c449b87ab0dc619043c38acc8e4f1b8c3d987ab0862048c41689790d2910c624a868f0f6609b410d84310ba62a843d28795052609843c945d1827a2a6a218c21b092a0ed449b829b0e4a1eac3d983610ba61e543cf822f0ba20d8c51d81c50dc61c9c09e8a0507a610c42758ad70f5d1c9e1978327066117461d48c5d05520b522c8c28d05321dda136c74f092a16443d5877b083e1e1c136821b0756095c49b8727154217443d2478786c6281451d819108711dee12b821b092a1c9c13787b315421e543d282930f25173614585cc8e4f086c2e94591892a09c412b81230f561c943d983d709d611cc3718a830c810c9e1bf859103ea0c9a372c96114761dea36ec19701391ab60d88ac68437125410d819300aa1a4e151809c8d230114537421b892a086c347c41f05c9141e5df81648437048c28341a18342067c10d846c8a0f1e1c24a82a30f561a4402a8851140a141c349882d0d5a098434746938dba1b82348c7ab0f0e1254151805510a22814283893707ae268c27586e515021a4c14386908dcb1b8414386de8a0f1c9c3728a990a0e1b92092c19902491e1e55e84948d2f0e841d28c748a0f035c34b403d87962c5401e8078892b125428381ad031e124c0b585068ee70ef44e545d1944e2e0c26e45078f1212543c387730a0e17443d585d30f4a1b8c3ce8a0512f30644526479d809624dc27084a714221e52283c4370a0d1dce283841f076212543c389370f3a258c3b987ab147625e43be47ad959a19023cec4950326141c57885a783622d741a889a08a0f169c1428a210a0e1e043d987950f4a2a843c9c79f0bab0aac4e345078f2a169c14e82851442141c51d8787126e08ac2ea45078f0e1eb43c9877b0f3a2584283862a9443169c152829f1441169e2d38a650f66174c3d287a10dc529963ca84950b4e1eac0c98a6b14ca29345024a6b851e1e92532c5a70f021ecc1de8937160e1b8a526c0fd16b928863d58781147628843ca4a3b86ca1df2510c7731475169e52685a68a0f0ef412e8506940b0d9c34a45a78b4e1e543d986e3116e174a2eaca0509c21b9425385d504812816115825d140a2882526c421092a064c0f5896307f6293421082da949b0b6410b8209049528ee1158a21926e28c2504c04b18150cb60e9832c940b0a5c14a85cc8ba30a5c14785d092f31e941cb84a317e21e52271c37712f110fe07a8a5c870f0a542718385070e293421f4a0185ce2dda2d3c289188512562d3889d092927ae0cb82a5141125ae0ca8171035e124a44ec3c3140a06bc56345a78f121254611849503d61c942d3879f05121eac34a86e306ce035c49b889c8b4f1e7c20f83b112ca1b8c2e9804b086e05bc3d28aa102721e5412b85a6892b12543c4412586ee049224ac79f0f561c9424a81230f660d9c34a86e3027a25ac57483d713832a94275496b86c22a6c02580990ba510c609e8430892b1e1c0f587ab092a25ac2c881e892d70dfc3d74495861212541448937139125861b287aa8f1702541d345d58baa1e2a49bc3e90f3d24961bf8a6491eb06bc55648d586e2101a467c3e912c1231611589ea9167249448a8311126d220614782ad14751dfe1f489ca8dab0ed414d81c48d9b0dd4565462b87d22fba30cc261138d181e0cc8377024d17ee2108b8889c70d944e04183874e060c063433b818e0d7a191c725044e1cba182cb0b029e0e3c1ca8a0085cb0f1c5c642d385ca02dc18341b78c3218aa0aec5fb0be60adc30341238246054619d87ab068219a2091c7b3182619c2090c1e903ca0dcc547408388ba0b4c5108a2b06460c8405b83cd09c6032c06d80df060a05744598083086e05bc5bf898914b225ac1fb83f900d2214409180fd14d601ec07a81b3042e058c2ef813b02421b342e4875d17e6012c0a84121836e1b52041c0b709c628ac510832301be0c8445983cd05a6032c440808309fe1e2437187b30276053423c847b094e13d419389e9177a0a543bf4083910202dc2718a2b14420c8c06f88b3079a057418280db05a6077c5df800d14fe2f345378043024201ac04185d28243058c036812104ea25b414e835505ae0fe40944881910202dc2718a2b14420c8c06f832111660f340ae80db02060b4c033815500d622941d384ff008629bc04188c50b3a0d0430748c591aa23d444c8503118922ce0f08be2910302dc5158a2101b60c8427183cd064605744598881020623a446885031109220644088ef03fa239a440c0db020622040fe88d30a062222440c8cf0a062202459ca2b14420c841698c85190601a445988b8990728ac510832105a6320c49a4c85916a01a449548b383fa22ca641c1fd12490b4e05b84e304ae28ac1e68a2106460c840ae80df01b6320c0e883a714fe250c036816f0f020b4c19382be9907095c0aa8143177e051c4b5806d03c2015c04c878098fb036c0818502944302dc5158a2118f9217600d802110b932060398b9498ff04dc361498185321efa2f2c5d90bca176c2ee89808dab17242df86110daa16d232cc25d04ce)))) (q (q (ReplayFast.packedGroup 6 0x186c1b4864a8b7716ec62a4c9999321a1232fc65f0ce1326e1f5873497cf10141fc8be698ff0dfc5a7432d85ce0cb232fcc7f0ee1191e323865e99330da43974c93992619a264bc17b0a0a111e07a8205088d249621182b912493256518834e84db02b41364c9386ca1932328c61d06d21932323c2870522191a2cac595051a0a5c3284c9194c218ea647c3e907d61a0a5facc8b0d851cc65fa87309907320c415418b81fa062a646ca85039a111a645c3690fad1f3e41583650f9d32160e88aa28d471a8c6424209812a08240064c4995d63122403c3bd0776201a644c38512e11bce3798297051217fa2d1c5a3052e0a343534c8780e60a025c9c74506ce1a122d2c72f052a1cd22d1c5a305121692519ca33172532163ea83690d7d2cb60ef800c944b0a54596432985ce28944af8328987f30fc3614c8386ce1ae2627c289052e17c260cc2e714520d7a3f9c3670b511ef63de883c85db0bb4104cc4f04111e8e3d18c190fe5277e1f389de8b87170c1b283670d311ef61b287d68b871aa41b487bc829305242e1445f8202117a640c42507c125c61d5897098eb1f3c13387be8413082422f4c6b857610bc4994c6387d61d1a62ec6430d760da43e94c59885e24e261fc367107930a61b7835a984708242234b9d801207a25c8c667044e19325bdc29b12ed279e15d89e6951f2f4c223435b87020d6a518c1d3063e27d24f3c5d512651e3e1818c288d0329dc35745d58baa1e3c34087a8885f10bc3a947c18686296a3acc2270fad1d4e4018835056e30fa217cb7b172230fa1c8c3ad085e121c17a839114611bce3f4828d0bdd1a5e5478b9c8bb71f0414685da81f303e414c86968b8b171414c828b0b4917162d0828d0d3916be2e28753051a17022d6c6f30b5e0a242d646f3852e0a3437945958b2e0a242ca45c38b860a343ac494f80aa308a3f3c94f0fce0a342f649cf8c1201cc40f45eb97be17ac284498b86ca2b3a4a2c26b139e262c4a2421f87a613ac27684cb043d205e1c882408f8708ac4f34149852e05222e2c299051617123bcc29113950fbe1f883ee8e63205c14686028e431c8413187308eeb1dd413582630f851dd63ba82610ef131263f082630f11310e1e7834c81f316ac14585ae80a301540c880f900a1052614485c481f3052407c818a9877064c55e4c23853e214260ec1370d5d304e5e98c328ceb0a4c4d146138c26188c0698674974709bc5d1436b875e0daa1c3c267070d169e20185a698030efc635495d87062572586c429181d217600e885c95e70a3c579410f875e043a4f3c28f13cd11860958460843f0eac58640198032087a5e0c33d1891276e14789da87bb10941ee495d87da2572520c3eb14812d161b68bc08d2f0a34375430786e60c1a1cec39d0d2d1f463e88b4484930e9c0e881e5849207923edc5e7051a1f6a5fac287052617f25f9c05505463112547c289151d2e8e2148c588c9f193c30e47c797460a643e34bf1901a0cdc32e49818552300a373ca770bed0fbe2ee898107dd17a614686468bcb17942d682950b55179614b82990dcd0fbe1f785dd0bd2179242fc04b10bd166e2cd82990c952fbe2ce83370c192f8e14c8608977b199c130865c9663098437f4a958fe2097440447eb8e16099c37b47cd96621ef414587e68bc3178454a47918f221fac3e64a95952a17b23d7c7d5052a1fd22ccc5990c920a4c2c945e1852e0a542f046598f5e0a5c32c4a37852e012c51b4bbb9776178c14585fe97770a6414687c8974717f414585e08f8f0a343e34b9987660dcc62f4b9781a219025c6caa90e092e261c6823c955b07845dd430187660c045564a79833229e220ac41505ad2e0e5e8815296ef195c19b87f682c30f2c0b041c3832a070a59fc03f02c505860b581609617065424941cb85c229b40e58b62960f1d5c1b4868a931f0a7c214898e95e307f46014ae786ea25da552c94315cd2a3e14a87c891432b8c2ce47af8c8a0a642ca4659852a164a31ec63d04d2195a06dc0db0669018e0ce80628c9f0cdc3604335866a190419b87ae866b0d0419a866e85a71964327415183c20b4a06dc0db02a20cbc17088a1151e077c5524a8f82a20cbc17080db11420f340418b6281b705441b680da85a70b8453540db82a20cbc54782e1079a036c4de82d295cf014455842d385a62d8a56bc3f918c52b1e05689ce955b09141d34aa585c20f341978aa503c22d8c0758a6a954b0f3419781e50396020c536410593d213d424884eb08fe068c51f810513a12a861b28c00952b0a643de4661978a198253fcc3b16951fae14a87ea8bd30a2c2f44a6b876a2f8a532c59f074d29365b9850c80c7018c0b0464f8c9e0984329424d8542250c12681dd00a118f631f825d0c7928ee1448662944f0adc5444a2186c22e8a136c28704d91e1e0a18786940b0fac599412d825a11b24f9c22f139111ae1b4846a93930a345cb49c7835630f24b0c28d190122de14b88b6929f0a5c14485fc891b13e424689d08f3b0adc117825d051227cc54e432b81d60caa3c9c06f0a16207a249c1af09251e46148828f0f791e1e0d58ae716291dee1588261129d1dde3f8877b0eee20aa3bdcc1d052e180a3bbc3cf04ce122a2e6c191167d16462c885cd0b9d1c9e144822d0dcb2e6428445d58f1e0ab415b87908a1f03d42874495940a) (ReplayFast.packedGroup 6 0x3dc06d89c509ea1244275847f08e600f436e89c509d611cc27483b90d9e1c6c4d9833d89f20114179836b04522ac207bc0f70bbe036c10f80f701b6018c2f2862881ef165c07b833d051a0a5c3dc433d8bba176207bc59701b6018c07b85b7005231742d0833d105a18540258698867b0cf431245a18b4216aa2dbc0db043e036c2f186290f7e1cbc3ec83610096174207bc59701b6018c567836701ee00a430d85c30ced03de06d89c509ea1244275847f08e62b3c1b38597007a03dc36e87510d9e2bbc38d40f7938a13d424884eb08e617042db85ab13a226645db80f709f1189e1de86fe8b2f0d9431988a90c4e0a6414585968c8b0b9c5e6450f9332068c287463381f2189e1b2859b81b6087a19ec33d0cee189c2cd438581ea2ed210fc3a9043e0e141c1889e8b8b20b42e2877f0d39168641685a08c531124387462786ce0d9433b461595220e0c1c78a9a8bf7271456784eb0b8a2a0407c40c985d603222f0c28915f5091e0cc869281170a340454161835e058201ec247084606bc06d8c65048e2c2c01e444986ca1bba1aec269158500f6031835d007a317422488a90b6320b430e44498b6218b462e85e0807b091c1ae806318ba00f422485fb105a171430a8c8f0ee517ee1ae844900c63174454444980c6317407c87750bf6189c1de84488bf7034c33e45e18cfa166e0698774889303e43bf862886bb091c031835d088a19a40318c5d16761c3c3a28a4101a21aea222c18f09250d760318c5d06ba1114319859b07d6272c1de865a888b0d7403182470e1e0f3c0d782fd00f60d1c3a286bb139e034446e435d848e00f60d6803d05fb0dfc2fd424781b60d7412382fd088a22a4339444586ca1f621aec24700c620fa123c72105fa018c12387cd06ba3284394864c86bb0bf439082470c921d0c5db8666848f11241ae8445048e018c5f9879310111126324806310551116390864907720f9c17e806308921f34222864513b61782222c0630f9a0ee41f3877907ce271427584451316307c32944498c92018c3c887f108922022324c2470e820d722f0c72d176e1922222c2950bc10d7617e8063088a1c841ae86590f9b0d943948c9286bb2714274894d09d612d423f8b3b159e1f3c1b18c6d1882273c429896906ba27ba390c029048d196656787210b3117962ef836518ea178c56187be8bc30d9459b444588520bf4123819500c617942f08bc305522a5c0ce84448bc317843e686590e532edc39745e1938a13ac23985e1159e31b463c86088cb3324c32c45e588521792322c729176e19123e6c3650cb322a432c8ace85fb0bf438c45e582d6271a17ec063079e285c12382fd0bca0dc462b474180c60f3c3a08ba88bcb179437785b1131517962f28621876a18822f2c5e513161bba3a0c16b0d470d3c426462186e22dea17ec0630e1d091e031824705fa1d0435180db105a22a4310477592ba32244e547418e320bf612380630e82317406d88590c3a271427584cb01aa0bf23a0c2470c5a19f406d89c50e7713ac2658a508b870d942e18c2100961682123c063107e036c1dc83e700c61cec62e82470fa2272a39dc06301b60ee41f38c5d0f8e272a391c7cd159d1c8656788a90b611bee1358b34848f31840338be480c7190c031824703c21bec0a842478c86018c12383750fde2614358cbd31829091e62482468d3f1c8412e8722848f018c1ba82470bb706640934247879e036c123869f07ae13ac250847f07de176c358469f8c8626140a183cd05c204061d98c8480c7190c08080630766236c1bf8151146227e2031c1010c860b8412380db0766236c0a88a31028a032407589f9163a03d41bc8063079e29145a684d904c6204a031c64305c204040a8814501d62c741e68741019203d406d83d709d613b4239847f00c6268c34f8abd1775018e6218c9900c613ba325c29504d2192a376c19316b91a7e1d489a30e761bb434f8bc50c8d1be61bc8bfa8dc30da43e446dd8e5e1bbc2f585e28c970ea432584eb07a20e0c3f1464b8942192a358c7fb0eba1ac42f786f7132a2f7c04089b28bb72aa453b86f9158617c2259c1d906b10e8e1d083a2849312cc58a8a2f04910b4601d805684932b940af40c9828a0322123cca305a20b8c0f08bbf18d605ac37088db07660f3c1d48ca7103a190c1e68a6b179a325412489f901921bec0758b1d048e20e41bc80f50eea1b740ce85db09f611f4277874d075226ea2edca070bb531ae32183b311b60f3c65182e303c2325453589f906fe2f3412282d102d631aa653c2b9114d328e1b68ca50203236c1e7834d079a261417183b30202050c6424a8586d21b12168cca311b60f3c17181e107660db414d8429069a2a145e68245057e0b42651cca306da32960ca8126838710a40d781c2994705ac21489c702030b8c1b687ef097a04041af4431884610c2650c291159d1a7e34f8291050e1a7264fc369159d2e3627584a11719327662187050c561bba358c7350b4a29dc39c469f8d6218ac34f4c55904e2aa43fd4b8d971a1bda621c67d06d21bba561c04b14722b0c1e84a85897a30522edc5db04c6164240ec3e707d2207449b46e196621b823bac77506d2310a37dc0fb15091b8637d82630dc12076135881c98871ae4135869497131fdc3f081f30f11192e5c4849c8c87310c46d461b8c86)) (q (ReplayFast.packedGroup 6 0x1ab40ce84d11025016637184370f4a016431787ab0bb61ed432080d5017e217c3ca87251352104205fc62f0f5602fc2e986e30c8203542ed87b5086e1e9402c89370e9e1e54208850d0a2611cc32d849102a61df43cb804510e502fe03f85db086e1e9402c8633086e1e9402c862f0f560eac2ed87b5126e09c44d782e50e9e0fd405684dd104212542db872480b3067442987250bb6050c1e3862f0f5624dc0b784371576058c3d2879500b20f841f183f9065e061405f88810f120934371877d06ca0a443d648818f4a1e5412c89e680b3176c3da82b1077e016431787ab126e095c13880610f120a3c11586e304a62894256877d0ee62ccc2e9887394de1a5242fc42702da271a429c19d0bb61ed40d1874f0dc6109c21b87a518ca184c42987948c5f05bc21b87a50c5e06743ca885f0e9e109c63286130dc6174c4e387890096302c392485f886e1e942ed87b50f2a0ac41df862f033a0f1c0b781a30e4a050c55d816300b2217c12b82710f1208ac147899690bf0f845398ad68eaf1d3c0d187248c5f176c3da84370f4a1e54208850d094218bc3a789af0c26095c60387888c5f176c3da84370f4a1e54208851309220ac40b7875705ca19043c4879713da18bc50585030576221a3abc5db0f6a10dc3d2879508221444262850d096a128415883f707f21d5c3c4825914c2174c440879e8eaf176c3da84370f4a1e54208851309220f1c0b7827107c619040dd8797015a1a543ab85d28c6718cc3c44779878a1de242cc37518951ab620887948bb710dc2ed86ad0e49214e3c48a090ba5176e371821b02de04e412b8795181a1e2421b87a50c82302c02585d310a62f1427c869501960dd42ed4853851e2c6c23c484d82da23d241cc41f0d9920863ca881d94e22d1a3f1c21b01b61ed43d586e30d521a543f180cb0da621e439248138e4a2edc32047e384361ed41dc87ab0dc600a43928bc10c811dce2508473052e2b02020c2e900811b5e0658a3c8d53036c42c4689943a2562090c3cd05c2077c0f18b6317020482183c30700c5188e3b9876a88c31ad409b866281cf036400640b38166118407780e68bcb179431186d701a21a2232ac6a90caa1bd23bac0db0ee91f7e214879187661e423eec3af153d1f3602a8c3b05b11ee6517835a82ff05fc51147a78d5604dc3ae44e78012139a3b1c65d183a1d8a3c9c37f0659082e0ed820a8f230dcc4ab478b878e32023c3c36d0df11dfe06d84d88ef30d0c1ef47738cd204dc35d4759852e300a3abc37503320c0c093475183be30e43a843a1855a0e823a8cb55001918be3ca87a50c5e1ed2122c3cb07660bfc122472d87621cb23a0cb3f074d1cb620f89648e5307845524721852e217a38dc42116c20f2c1d982e305da2efc64283a70086013a37ec36d131d1be6171835a8dbb097c1b482270c491b3e0f180628a0f01942834075854a01d2363c42703811a7634e80ec8d27182c34987128d3b287c5a5469b83be2efa122c2450d3307845e5469380961fd233bc123069e23ea32dc3ab154116de07e8b1089ab144c208440d83460ab42db807317ad0b7609e83bf05260f9c039822f081a2fdc1bc84b70976135424282dd17fd092612483cd0f0d17161b385c48cb330cc1028ada8c7f0dfc500444f84b2099431f40d381a6113c30e40d381a6035c316465386ce1872324c3c7076229fc0af44e789ce079a319c7950dc61ed42d985d28c4b0f9c5f045df949a2c82268c14312e90bd617a838d0bbe134230dc22713e1184e13889ae8bf720cc3ac87b28b8b0f9c2e245f5810227522e2c0d7075617122f4c36712e5179617886128bbf129c59545dd83b20d7a2ecc19303ba16aa2e8c47308fe05da2e2c39714c625c22e1c9430f1502ee02e80ba82ef14244c681768b5716ac42245c181c600f22dbc0730f4d16be4398311111d16ae07f87dc8b430d9c33e459b86f230c22ccc8530df2297a2c9c593050e0a34302459390320a4c2ff43a1856217c207bc06301ee1f4c19ec06301ee164c19e8b3b01b6166c1d0459380c603dc5f1806301ee036c19e85930b32166e1de89cb07d2207a2ccc0db159e202c37e84210c2a012c60787de8b27036c2fa83bd13960fa42fe433d80c616ac03180f7067a036c30483a1077a0f4c27584b50e8a1f3c5fb8c40874303dc0318808867b018c2d5806301ee0cf43a280db07e20d8c07b80630b2618241d086d5144220241e989cf103e13ac11784b504fa0aa45f343a18e26202c09e83bd15360f4c02284eb156211fc25a882104520e84039828102f6081407a835e867b0ee406d83d3067a03dc03185990b36165c314459b80c603dc3a2459989d225342fa85bd144e17f22cbc4eb09ea11cc23f84910bd5164e03180f707e2122e1e78a9509150cf601e806301ee1daa136c3e718c503de07b826d067a22a42cc859a867b165c377426d8b2e03dc2f18597007a018c3ab87cf188209b43e240f78b4203dc2cb80db067a164c01485ae8b27165c07b85a1067a036c2db88a90b2617a410f45b781b61b1c1f586e901f21dca2d7c6ef105a1a6c1de85c4867b018c2d580630c52036c2d783d309d613a42398c6d067a14222d7c3610fb116862d085af0052036c2fd45af81b616845678597007a16bc4e284f5092213ac23f84730db9168603185a10b5700a462e45a18b2e) (q (ReplayFast.packedGroup 6 0xa5e14b8ac2873b0ffc1d340a3877e0ac4115825907ce0eb458288c50c4a13844ef8435014612c410e81350c72094a161c4b70902325a103c3b306fe0f24103424b81b60f4a10fc3b315cd086637f82190dee09745c68a9c84330164382821f0e16086437780db04d60f5c27984c5073a1bea10fcba70e0a086437783e90516087c38c83b9049618a44aa424b843e1c644f484ed0432018c1d480bf1939087e10c86ef05160fa414d83b508420d8437f822f043e16d407b83d512aa13ac1b18c430c5212d40e289e50495087e14d842106c208641d483d509da087c3878a791939087e10c86ef075211243154219879e078c1e8836f043e08642188c5b037d087e1e881e30e1e1c6410f870b0586065c0d580db0d9627142758705050e281433e8991133e29ba161c719043e1c2c59883d103c61c3c1da83cf0db210ac62d89630b420b0c365421f87a20f3c1b783b5131e087c38289c509d2253436c86ff144e0adc3658a97033a17621e8cba703c6036c1fb870b14420f44274894d0e0a1bfc1b781dd0c4e0b9c53583cd01d61e4c196871906f22d92313c6e301b61bfc1e7871503f20d14211c1f317b90fde38280db16620f5c27584f3096a131437f85b513fe2fdc05686cb03561b62125c9830d96081464342198842108c38586d91662036c1eb84f3098a08642da8a610dfe0aac382421988421c2c10c824a873b0aac37f424b88421fac37b870b01b60f5c3e186fe8433086437f421f81b61c5a10cc3f907ee015404b806f0a161c120c6c1b102860632103cc7f12be0e740634125853a1a8c4bb409b854a066404d812483f7068c3bf41c9852a087a0dfc0e3037e188c35d86690e1e034433b41bf839206fc06981fb040d083e13186ae840f19f4103870909d5081e1e983bd0d5d07ee0df81c903f6081c39d862707a5081e0df81c9105907f614e829f01ed07ee2d8862c8393036c0dfc65f01c606fc33b405b88462ada013c22700b100960fd8058802301644898011122a07ec22e890e80231174489890f03fa245c43688e3121a004448881cd00d2019445688cb00b6009c012830311ed00464898219039221b4489820f121a092c47b82070021092e181834f03cf09c4332402783ce092c1068027115919fe1d8841f12c5103e4de8bd5046d04661c4840e809b04dc06883f109d613d42348473009a0462335c1030606048203ac3b300e9026e04d80f515e919063488a488c67036c54b404d96ce054c0a084910f2e274c051804d051e02ba317c25b14f9187e5688716806f1d440cc8a6f132200dc181812501f62cb21d5c2e90755111e5f68471133611f4282844712d1176e1fb8850887f29bc022850908e211f421f84ee860b0eb418245d3894e205a2e7c3b30df9164614384b989c212e45534513875e219a21ec7830dbe012c2e74425950a1f620dfc4250c3d06ae0d581be884b10943888b490cfd09260d5816b0491109633587110d79086e0ef8062814b1094529407f878a29ca02cc51300b21ecc371843d0e4a01fc06584f908f613d463483d280ff10f43928059014a1ed4371821b00fe174c3d980630bb616440cc81e317321e243d286911625176e031813d09f22a1c23d84f503c60f4c1b089468b231a545cb86e289bb064c0d8855d16b910f603f85d3032602943da821b076610f41b68a4e887b02943da807f0ba601643d9879f03262d7c03787a50a161e52052c0590f661f8c052874f00b21ecc4e284ed00fe174c1d483b309ba1df421e898f06c618ac3cf443d89ba1df437180590f6627142758473087a032c27c872500fe174c3d2829105d2327c34a44dd814a1d3c37180590f6627142758473087a032c27c8725076601fc2e982a506e61b6c3d281e30f122bcc116879e887b1b8c03f85d300b21ecc4e284eb08e6018c21e8725136601145378695178a190221ec0590f6602943a789c509d612841d9807f0ba601643d98063054a0dcc36d81e30f12251c554879e814b01643d989c509d2253427584b509ba10f4052455d81fe156e0ef8844887b067403f85d303461c940a18bfd00de1e7c02c87b30f2a08bc5b2828386f2102c4fa82050505029603f8591058201643d989c509ea12442ae855b09b22a5c4e681b9025e088c052843c8b2301643d989c509ea12443d284eb09ba1b8c32083b300b206d4204842b09d22534239807f0ba61ecc2c8869506ea06643cf82ad15121c940a181d70bc21e222c8c059036a102421587b300fe174c1d480d1026e1e5c5ec8b67033a1c9409d819312c606143be879f01ea256a26ec0590fc61eca03fc07f0dc502fe06c872880ff144c02c87b300fe02fc07b80cb0b220ea449b84dd0b6f0fcc59389ca89bb01643d9807f017e03dc065851309ba0ed43be836506d21eac34a80d905c6250c2db83cb0d3116de3be83690d2a0d943d580590f661ed4369872507c7050c58140bf80b21ecc05f83e28a27016406d87b2817f02fc0f187aa89bb01643d983e381b601643d98789052e0f8a24ac9a70a110f8e6248ac287570b8c1d980fd13ba308c0a5838113ee252c32240bf80b21ecc178821b01b61ed44e284e9129a02fc3d283ab136a1e7c15b879487570164178821b0f661ed406d89c509d61dcc3c4882d0d2a067431084d10ead02fe02c82f104361ecc3da80db138a13a44a6882d0d2a) (ReplayFast.packedGroup 6 0x18ec08286670b3a02b400980450c6a2fa43314071820a199c31680470b3a0a4c009804500e22bb431a40718c5a011c2ce8013008a0414333863b015a0a4c22b808f159201bc038861d032203f44fb8029031204ec065843280e3004c023862d0c760414333859d015a0a4c02285d7021d011e0238071083e0ec40d086350326004c5af80910b4e101a038c1670ce1011e0238673039e324c1f381050c8e193400980450c5a0ebc4d284e1072a129c1958070839f19cc1f38105034218d40238647002618b41d782030ca20b8c24e84eb06ba19c459c81cf03c9080e0d082e90c69068608280470c8e004c022862d07d604f40d0863b0a1226942388c930ca211f41018673070a1b42101c1670ce2011c082864700260114316813d07d6199c4d28651192620e411341a18c5a04140238013008a199c0cb80550cae2c4c33885b702e2067432e82591416284433984a51312125c19780591722080a023c1050cce18b40098045008e015432b81a10c69089e32b81a198161972023c013008a0414023865702ce19c433f8673028606841e3866702de19741588a0b033a0aec0b1806112650686082844f0ccd059e3168013008a04143338b1300e3015432b404780aa004e0388013008e059c0c982a3076a176c46a41678cba04143338013008e059c3288647032601c431683af0cc60a8c1f484b882cf004c023819300e20a8c31683af020a199c33183e90cba1644537812d8ca6033e0f18668808f004c023867101b604142ce86670cc60a1c02c83d70cba13cc28582ab098a2d4c11d40478b3a004c03881050cce217c31d80ad04e205bc09c82bb085e23b2009c663020a199c03880470ce218d4096859d0cba0aac06780130c8e19341f5862d075e09c402c8227127e059c15d8c9310721942096c62d020a199c0398271135e0b9431d841f073e19ca067c059020a199c12f865c808f004c31a8287020a191c31680db07d6268c1eb8c9309d61b5c03140138c6a0fac03883b50c5a041433385270a4a0a84096867101b60a1c1eb8a4909d613a4279847308fe13140d084f90196004c0f18669019e034c271809b0ce616741dc82930cea011c179836b0cba0164118877b141a131c5168135015610b20d0c071025a19c414380db0c760684167c1e3037d068608283d709ea124427984c50c6a18b433385270a4a040c320859d052602b453089ab037a06841674287820a2ef2096c0710c2601c40f186690cba18d408286670c7604b4537859d015a20743478672825b0414333862d0c6a194c0698a41050e198a038c0710ce2041432b82d301b60f5c27584a11552198a086ca110cb901c632b862d020a199c32e80710c7604342ce804b142212a423d885f17da18d2086c0710c76195c32e8059020a199c08686730c3627ac326410d80e2213431d40718cc618b408286670cba195c02c82650a4e1494155839908f2123c1cd859d015a012c45d84d7037a06ec0a9822500e20434096439b820a199c519862d075e0fa402c865d0732138432b82ab101e19341158265130e127c4cd84ab128226c4102866f14de194c334834316890e6608286670cae09945198b1a86570a5412041258736049202bc28909f900e601c805685d70bac195431d84321c5a11dc26b192104961cc83a2820b041432b81250ce6075e2108c0e820b18b4082859d0cba22dc2d841c9809608b403989c908360c72092c1050b3a198c14681250c76072431a807303462e5432e41c9820a1674331828d024a050c21b867106ba1974274894d09d612d415b822f17362d9413d819106f208144fa81be820b10dc338866300b21f3432b81050ce60ee40e441058cc60164082867106c2075c32b828904d20f542758b730cb9075e09281050ce20d841d480590cc6108432e826307aa13ac276847303ae0d8c315864d06ee0dcc0df41d78ce218b40eb8acb0c6a12c40df41c984d227041ea410594aa1764316845b024a07243e683cf037e041438d8672820b0dcc06d861d0cae049431d835d09d2041431a81930286198c3ce865c820b25341dc89b3020a143c11d836a88b71f3432b864d0392194422d85d982de19c222dc0db0c9601620e4c29f033205bc33880db03920ecc01b8375038a18b4031867301961b4c1f18634839305bc33880db0f9a195c334845b0c9a324c0e4445b82de19c406d87cd0c5a19c40cc829f013a011430380cb0c7a116a218c03700c610c44f041258c5a04945868656824b04942d8c4370ce1049611c863d11420a7c09285d7085210dc33885b10cd20ecc1b685cf14ce167451a86348b6304942ec80db0b61176606d81c30ce628ec567412586c617942ec86691926194c57c867101b605ac09245d98bca087c1b183b3131e19442ce842914ce18d42ec86628bcb0a7c14d829d0b3a195c64986630ca20ffc5d586348bb30ffc0f186568baf0fa4331410d8526042c0868b588b6f05c436345af86da075a2d0c3a90b6d12c627c80cb0d9d0f263db87a90bae1e843c6435d81b62712103cab300f106b6519835d0fd901060d68040835f06bc58f405b86fe0f2402d820688930ecc53d43db916a0f6c4604447908e068c3b844358b5e226a19ec20d067910c606c894283eb26f40fa439785320da41cb43ff80e6111a1fbc6310cda1afc068871287a3163c0db80ad0bc9))))) (q (q (q (ReplayFast.packedGroup 6 0x24029808d01fa297428d427f81b60be2127c021003a12d42828560842b00a4029421388d201f400d801f0a5e044c09b8522805712d400e8021005611a403e801b003e05e429e8bc90a4505e6010801d096a05e2063c001041a031c1098215049e018c2c3424f8042007425a850508d2032c0ed8532842b085425a8008842b084c010801d096a1414106847f157e15e41f1854c8427083423f8469000215ac03180cb03b614bc29e8abf07c6151a0edc01b003e30b2063c499018e00041b284ed075218ac2b4417f85160a020bcc5050af901f60bc807d00020d7412583610b1905e62be8001003a160c28585728253008400d801f112a0d5443e407d80fa1552074cabf0a79031e010801b06ca0852029c4b508fe00740108009018e2afc02940c7896a11fc2a38abf001101f60d5807c81170344044407d8a9a13ac23f8abf04320002029c5050a95002600e8021001100b607e86f8805714bc2828532801314f428285408007034404740018b1600040108003083e00ac004851b0a3a145428c89410976121455f82130a2d0026001858b0056107c1798009005a15dc2a8895108a611f455f82130a9500b61798555000600ac2c58583051a00740108951015a114c22c899b091e2dd413f4009803a008400d85410a721c2c29f80ad045e022a001c003001100ae21b858a800700ac179801d0042006c001857f0aae02b4045822f0ae9000e00e802100062544229899b13de15f2015c0010a4100262c584370b05000e17985548003162c179843700020ec41e381430626000c004802d03b600aa016c021003605bc441402b86ae08dc59c40098002064c00e807716be0aec0b7842f11bd000e000831301fe050c1e383b100a600242e140018002007400f80030b1a15542a68179077e15ca001c0010b0616341588572800300ac00082b9082e0d5442b400180560f0c00083b106260d5400189a0805700041e183b10042006c00f887b10ba00ac4d0859f06a20d4c19d402b8786006c010801f10f621741d88003989a031a000c3b10042006c00f831f057204a443d885d00022bdc20b807d02fe010c20940018252006c010831f000206cc4454001804204a400d8001112e0c7c15c832b1125000600d802102520c7c42e81b3111626fc42a82b911260c44127888d0702006c0108003000200ac0168309064a21c423180e882530ccc0cc812886670f1c15c831f06aa105c1d881b30666288c2cf8ac486670ae420b831f003a006c430886310b60cae20583110b0a0aac2bf431f81fa0c4e00d801f02de21da188c54f0aea068c2a4430f890a1352186c0d10a450bce179858b061709cc4d742f38b06162c4d7817104e20bcc2a0856f0ab215a4115830b16b6152c55f848109462caa185c9af04e215a42ac856f02e2109c2bf8c670906144455f84110a96067461e42f3935e09c412b801d00420c34179899d0acd0bce0b88427135e09c417984bb090a2afc1858b5b031e28cc00e830f0ada28545ca430f935e095c00e802113390c3617984b7094614fc29d853d045e2caa185c2f3096e128c2a38b8b0a890bce00e80210a0a25042b342cd8b12006c00f82cd05e621ac4378355061621d2166c589059a006c00f887d06aa10d2179c01b061a0c3c44883550f610b36010801b09ca21c211ac23504660b3400642ef879e06fa108c0db042102ce18880b2839f073c38542d393b2049a166c00b06e20bbc07dc0fb18f5052e006814b11ad0ab60a6831c8523034c35d41a183421c2a143c3f3134a11ec09e81530c6e034434341c187760f4c27584f108e6133c189814c82bb057415881c084ef034406a86ba84b703541998a1284770b9c18f897f06b108c612d8058844f08d411980e70d9d079602c826b03c9084e15c8b08842320b410c4203989e1f6a0f2c80100b1073e284874283830aac30041a189f21d0a0c5c94b09ce01e20c4c5f513fd059e0cc88d4825b0e24125410f8096043606a81531486174c23c410592f20eaa067c0d5011d02ae1b282911599024626580d50d6d01c604480390cba01c430e862d008e167408286670526004c02283af14ae0f94339832f0b8a19a40f180590dba1932047c0390112217c31a8013008a18b408286670c26089a044c0710c3a18b4023859d020a199c1498013008a19c4589865701b6185441680cf0ca101c632e8039032a01c4249867280e3041433380470b3a01c4055862d0526004c02285270a4a0ac41df80890ce23144263877b04c220142748441148e12ac22683950282110c129408981120ddc0828667008e167401c81950c5a109c0b881c1033a16cc21c8656811304143338047007206543168013008a0224338842702e207040ce8a0b0c26195a044c3bf01ee098459e4071807218b4009804500e214240d5863480e3004c02281050cce11e42538071021a195a038c013008a011c2ce81050cce0a4c23c84590112023c23d84f5098a11c44cd803900e21934048821104260b343318073055a09dc31a89490ce5024632689930c5a0ebc315866280e30ed401c81950542138c3398b5106ba19c201cc071007202440968650812302440238013032203f459240398122011c009810f032200e40c5410f8cae198c116807107da041433380470b3a18ec056862d0526004c022861d021e0df2048c0470c5a) (ReplayFast.packedGroup 6 0xb8404583b303220dd4038821902fe00cc62f803702860ecc1d3822903b613ac25080db0202010c534819d014e315426d82b70fd20a5c2ff40a7840608f40d685e680670f3c13a80370292050c0c881db01b6074c1058033014e05740d685e70be20e842f041ad852e1f820aec1ad0be5029e2fc8ae30fc900ce15d8a33006e05241d98143074e08a40b981db09d212ac27584b501b60ef4107882702ba094c49988c304fa00c4053806f02d629a422185cb033a112c4dc845100650576155815c841f00dc06d820f056205760d6815c841f0ef41d98143074e076c274894d08ea06744f180430201082e15d83cf04ea28cc3ca85d50792230c5cd843c83a706441d98143074e2d7c0218c8482ff0f340458143076613fa038c08b02860b841d983cd00e205fc3468c37020a082a0bfc07101160ecc17083cd02860e9c113820f00b101c604581ab079a08640ed84f108ca036c0818c490d9e01c402c82630ec603c407283030395022e10c81db09d611cc0e9824f01161a7c27c80cb00c6181c31e80d10d19022e10c81db09d611cc1e7817f09f2022c127826503a60b3c01b82d105121aaa168c24f04ca00dc35a42cf84ca08640ed84eb08e605fc27c824f006e074c25082cd0d021aaa0bfc265049e00dc342817f04320b361e7808a82ff0864127826503a60b3439a81db09d611cc519817f032e1f7a166c1d30e6a076c27584730432128415ac14d072a08f213fc2e107662a8a132c21903b613ac239826500c6032c27c872e84cb08640ed84eb08e6018c06584f903a6128439a873917d60162127c1d30432076c2758473049e018c0658206849f074c62481db09d608640e9824f09ea124423f847304ca09fc15a8735027a195c06886ab043e1d742f587fb09362e6210fc29d043d0ad60e982650e6a09940e987ed04fe08640ed84eb08e613cc26284b50a121f840c487e884ff074c2f7826581b6086414b81db09d6128455485fe849f074c10c824b83b60856275821388e6081e27c8b8283a7074c36780d902a1074e10c81db09d611cc36780cb09f20f341b68c1903a618fc50083790e7e076c2758473019613e406d8bae84030dfc1b682e1028612cc3c241f583b613ac06d83a9093a2b3c1f4882683b7092c06d83d703b60ef41b0880304d61e520edc0db138a2e84125412984ca04a41c8417f89f2054c022829502fe29bc2d2417f89f218d40a68389049613e438f84f9009a1a120bcc5a107060e3c237414987660b42002c26b0fd90006000800481470004051402f800200ba088c0010859017e000805e81d7000408840c9800211b205bc30311fd01f6191874280db0b841e6806d060e07d4536406d879a0b841d98b850606032201dc179069e02dc18d86cf0436050c1e689fd074e08a40d580eb065e003401f80430e8200ec0ce806d0126021412b83d709d613d4248807d0b2a168c3cb814880fb128403e417993fa0f340a18bd516dd02de02c86c3028606ac05b831c8193050c1e681d1001a03fc06440b78cbe06fc1d9808901a205e447c884117aa02dc1e688a482f30c2419c834d1241056618784ee825b1de41fa8bf881af102406b4107820e035c40f88270e0a107c02c82e5086e05bc5bf87e910321ffc3bc832f104607dc0f9889d025a25e439f8c0b009617fc01b8b6b040104b63b284611235041e413841f020e08e4085c4371465035e413841f07860ec40858705025a0fc434b86f314661cb44b186b50e7e035c54c832f07b904b60968437103104b602c812d067e023a096c8270e0a042c3f4805904ca0bc409485e907221ad4620872d0bfe043c047412987160fb417a411788c21d92085c68f104d041e17287e881d31e843f440c781b6026e38286b5105a207a046c39515e501f611e85ee80a71174494892f00a6009449a405391de2224032806911a622e428189211112040c085810713ae2412015c2d301bd008657081ce803f30240a9401d878e2df200dc0450135002615a837b15a50006000800909d6092c1de835d0aea000400484eb049631a4000800909d6092c1b08001001213ac06d83d704d6092c1de85708013006c0048001003a25e41ae802104950076004847f0002092c1de853f157e152200dc0090002006c00f821301b6007200fc01b02f214bc186853c803b31bc02c401b803a006c29b854301ae161a00dc01d08d2006c00f802b022e0d9c2c3401d88d2000436780cb003900ae0048473000214a4096814c80430ef42ba401d80fa006c00f8537178e01c2004c54308fe2afc2a6802b003a000400484ed08d20ea400d801f0042018c2c389ad0a5a0d9431585328043000423984690196053409d808d00a6031c295853104c6000406d83030042006c0948895113222240e989b7059a056418040c788d2076c2b2408d800211cc0a68393099609fa029c53503b6158a015c01d00fa000400481b5079e0b3a00ec00908e60074014802b0196054c0a68045027627dc5378206803b00740658028803b11cc004802b096a05341ca801d0aca000406d867a803b0074010856302fe15e2015c8590196053409d81e31605002623f80c7005600242af80e90a8e014c082856a80a7000400480db005615a429e84b508e6000400e8021042a032c0a68a75072a0fc41404009818e00ac25a8455003a008400d8505049e)) (q (ReplayFast.packedGroup 6 0x206438285ff0e7e18845f687e881030b040c18825014e10bc0c1882501b6029c4138ad30c6604d412480af02060b040ed84f3098a13ac23f83b90e0a1cfc2ff857b0ffe164c09e89b30da606a41308afd05920204638817a815f0b040c1882503b613ac23980a70356042407480f70f32032c05781f48213060c41280a7104e0624084818d8d661a0c5db861682130b040c1882503b613cc26284eb08fe029c41380db0d521cc439e85fd0ffa07d409e89b30da609845068081021205ea0c4c67904221c0a074c70503c6060c41280e90bfd060e382885f086e20640c187ff0e7e302c02585fe8307184c3f441798dc21ad20bbc4eb09ea11cc24881530102274a0b4c3fd07660ed41fd81eb02bb07a40e6821682370c7413b808e808f2edc02340e780d20212070c271003903765d6870a8133068c0bb40338766004c1e586cf01b2250c34c4013802600ca03cc1db09d611cc10c84f91725004e00981db09d611cc17183b300f20f2c32180cb043213e40a9814d02760e9c5e88979081d02364eb864280f300ec019c1db09d611cc01980a700261ddc108821901ba00e44bc80d515062f445464013814e0f3c0098979037e1bb44bc819316be0f2c1d982e3030613740ae4013802601e401b808d05da0b8c0198a3307960ecc0ed84eb09422efc5748b16811b076c275847304321aac026873480f3004c03c808d03b613ac23982190e6a1a44284408d8d5608443f84079879e0c7400981db09d611fc239803314660234065809900f2320c3a1801b039d01e60098b13008a29bc03c409983b613ac1d485130e8612741c680db15e502360ed84eb08e6013e0d081db09d611cc06d808d0299004e04c81db09d611cc01980130196068413384a114660ad410c4013813200cc519806301c2004c07383eb009d039e0ed84eb09421f3c1b282671552207a009c0e107d6018c0ed84eb08e60ea424e87cf0c5213e43e98063075212743148b13008a035400940e180c61d0c39780db070e1d1204cc0330fda326c0ed84eb08e60f3c18e873509f2032c03187bf0cb61fc2002c2690009013e0ed84eb14662de2026cbc5011d00ce019804d12f20262026c0330842076c27584b5009a2c240c98b5f055201bc02780e104fa309411687e081c30134019842103b613ac25080db00b2026c3f487ff17d62d843e4404f843200cc026819301b6108434b80e700ea031c41682890fe101360ed80a7009e0864070820d01ce046c02687648237076c144875d009b013404740e78d560a2435a40e18d2e013e03c81db09d600cc1d480e10d92127462183b307960b8c34d804f1909038603c806b01ce038439f406b83b613ac23980db00c6032c03540e783b613ac25080e10e721cd412e8aa881c301e40ed84eb08e600cc1e58509008a0ecc17182ed177e29940494079814e0bba029c5a30b5a20b43f340338842029c019805300f21e440cd8b09055200ec0ed84e9095603843f487f70fc208bc02c8c491361038621080a70066014c03c879103362c24154803b03b613a425580e10c1a17dc317805881c3086406d8aeb052d037635586af116e16a203cc1db09d600cc03c83f10432122c3f983670ee61aaa03cc03303b613ac1d486f3093a0fa4063405780ae206c3f04053843203dc01984210796014c0d8841901ce050c1e580dd01c2063403c823706a60e745af40e7806603dc1e5805302860ecc171840f074d014e1e783ef00a501ae057817880a700cc02984eb03b5014e07b80cb075211cc0a680af071e1272019c1db09d625e401983cf063a03dc0658212807f01ac029403386e210841e783cb053a25b40e68189076600cc171879118e61a6c34e811b01ce0e9c5a7803f082a05a20c4c37112da07340f4417f853e059a0b0ca5906422ad20abc3e9138505461a48a58814f329c0e180a6809f013c5118bb0814f03241e7805b03b613ac6398473019628ac0538160824303dc065847307521274314811389f21d12080c1b7034103c63048219052e1fc2064c0db182205ac02940af988613e464c40a782760ab2045c19f019101c6035850680db0dd40934043832616aa01dc3cd07660b840458143074e01b408180af02ba02bc1e6808b00da040c1d982e102860e9c01d80a7043608dc021810107f22d7a01dc2e10226086403681030436022c090803b079a06ac1e780af00e20ecc0a183a70452076c278846509d6128406d823700860544072815717fa022437980f1047a1e9a0a8c08b015e0f341d982e102860e9c089821b046e00fc1b9807103b613ac25080db182e0cb40ce837909b23152089c66b00d902be0f180ae82030f340d88a1a815f022c1d982e1079a050c1d382330d9e032c03681ab043201c40ed80db079e080405787cd085616ba057c4eb08e6054c27a849109e6131425a8469015e2eec0bc40af82060d8c1b48b07084a194463d85e30f8a1f2409b879713a603d40c481a7015e044a036c101079a022c170806d0d9e0ecc0a183a704660db463d80b902a104060f1806d80da05fc14e83cd01160ecc1708143074e06440c989530201064610c803300e2036c0c880330d55064614b85a882bb103c031406d879a022c01980710286076c03684ea814f26f45ea827e80db0ecc17083a70452029a01dc3cf007601b2053ca33094208f43554033879a) (q (ReplayFast.packedGroup 6 0x3841a780f105762c8c49c815503ba2d8a078c0db01220f3c3d180f1028e051460940e180760f3c0cb403d807603a406f814303b613ac239803b0122038401e80cb02260862070c0df028600ec04881db09d60384080826d024206641b8813b08fe11cc1e783a90e8a10ac24e8acb0c52001427c80cb023e03d40ba875b045a0682080c0df06e2051c0a286b081c300ec04887d081bf00ec06f80e101d30f3c2e081be81c30b9c1e6807500760f3c070816d01d20f3c13a803b05ce037c08080130122079407183cd06de01d411481db09d2253427584b501b60d3c485817907ed03a606f803b01220f3c0df834f014e03a441f40df85ce0f3403a803b079e066c0cf818b079a036c01d8091079e0d3c07082eb01e2037c30341ad812203c20cfc03b01222a5412b818b079a00ec1e7834f01c20bac126418b831606b401d8091033e2a520c5c0db007602441f8819f0026062c3d741ad85ce0f340da819f035906d603a81d9186d06b601d837105ce0f3403a822903b613ac0d685dd01ea036c048801304da268c31487450da62664065803d0ed506b6009803b0122128411e87f4834313a44a684eb096a02440028b2304f608142808379151620fa0cfc2e7079a08d403a419b81c205b60b68942832f0d3c193416d869e0baa080c1db09d611cc04881010e1606dc0b6819302a60a9404e41918dce17ba0c6c5970e65062e0488722831302443a24183855600120bfc1e30025047e1b8811e82f7037c01e4099944e0264374409d808a0272048c091043104660cb82a5023105e62cc800482e70a24002405381b6014c0fa416d8e161fb430181b715bd05a652080cb0c0d059e1d784fa8123076c27580db0122023a0b1c377053a026a0acc67d00961aaa00dc4f90a12032c00d415182d205fa0a5c1690b8504c60b48166817705a405d412982d2235208cc16909bd045e0b48a4e822b05a44c7410982d2317a083c16909c503e60b4833a81c305a40ea40d782d21b6a067c1690631031e0b481c4818305a44bd40bf82d213da05cc169170902a60b48b70813705a44bb408b82d20302040c16903a101d60b483a680a3002c394404398f602e4394401d82d22ea2002c00500a200745c78051000a00740cb8427008601d40b68c610f92206402c80810fd2186c3ff404380860c2400281510039010e0288005003a27ac002801d14b2010c197885f103e1c1439f808f18822f6a021c0050686208a00ec7650e0a001421b816f0086016400e8169000a035c0458819104e0f9c178805105761ffc217825f126609c41ec8a330fd217a409486b512ca3102045c2bb18b1007600284371032035c413832f01c2007451987e90ffe10bc12b89f1077e2bc2044cbcf011d010e0028437103e001402880430d6a041c40c86d105d203d439f81a302b21ffa021c103036a001440f8043022e023c068816f060623e2021c81f0112209c08181b500a2045c04780d1091a1cfc5a288db039a275c0218b4f033a0de408c884e81131024040c1070009011e0688137075e1a244b34039938a13a44a684eb08fe2f7c4cc8a8903f602a4098822308cd0016023881f00a2001441281db09d611cc01b82e900c6032c38284f90e7d001635a8005037e0b8c1b68117104a076c27584690072018c06589bd18f605e408a4039904a076c0028089037e13ac23980510102209c26e803902f61c12044c0050ec902064128051000a06fc08b81db09ea12444e881b9033a1cfc0c981430aba0612023c047000a00e406a8704808f1c1400282f1037e20940ed84eb08e613e443c873e800b001441280a7104e014438281ab008e1cfa002c00503561cfa002c705104a036c0b4817300a2207c2e78081104a029c41389c50da613ac06584a1007a1b3c46d82ed00b228cc1a68005059a1a9c555864481032094028803700c6036406580a7104e1c1417485cf0e7e206451f825704ce2ab43f4405180a2209421b808080a31c140ed80510bfe022427540518116076c06d84eb00a203dc065870901f21bac1b2877480a3026c04582f1010209bc02880c681371cfc04581db09d61c1423980cf09f1022e38285ff103e078c0458081017e03da045c1e301ee032c0ed84eb09da11cc0a6838f07521ad41cb87c880a3093400381dd00a2062c0a540898ee61fa2040c081011220643b287050b2617fc2bd873f015a026c41287a10fd202bc06586cf018e207c08180d503b613d43ff84910c3226ac0de82b3055e022a057c4f908f613d40ed409b8e7e02043b285ff015a041c40e87fe811302240408765103217fc0568593013610bc3ff805904be0b2c264849108c206f2044c819011220941e3809b104e050c057819d13c62b940b78162815f02043b285ff015a06ec244894d08221ffa04dc0890812041c4124089811225e404480590026076c27984c50102036c3b288190bfe026c1358ac716d1022641380810bfe20640ed84f3098a0a4c3b280ad13f61ffa040c08110321c140578183104a029c41383e703b613b406d8707011203dc06586d303561cac2dc83970d05022638280af030620940ed84eb08e6029c4138089035606340ed84eb08e61aa4084408982d20a741b986b501121b6c0bdcbc50e7d0426330873c81d306ac1e680db06520de456982a90f3502be0408183104a076c27584730356) (ReplayFast.packedGroup 6 0x51c10f801d027e053400283cb02b601045b6807b097a0552020c14d028e0c74002801d027e0104154814082b7051c1ba81950daa0f2c00e82e3029105360a383810299055645f88c704f2228a0a6c621043e280c4fa4147829a058c19880c1001204fc04c8146829b002404e808f018204fc12d831c828f0b7c01686a50639051609f8363007a0506027803313e601c209fcb0d027e0c2c064413f808a2f9209bcba5005d0486024894100e103f600480d5063900ee07e808e807301f401c82ab0075047e15880f114c101660f78058822b07c402c411383da0162084c22500b104060ff805881fb0ce402c40f7867e0162079c1f300b103c612f805881d30964074401587d21642000c0150001028e14780a281d30a3c2ef40e1875e036206fc005051a013a06dc37702110026004883c81b3002414340d78012111a066c0090f950326004861e8183002442040bb80122e1a05ac00915a102be0048c8a814f00242fd409f80122fd204ec0090f7902660048c3e812b002432f409180122362046c00918ed01f6004870080f300244b7407180122042035c0090ee1018e00486f080ab00243eb404f8012183a024c0091065010e00488468077002440a4039801220da019c0090e9500be00487f8805b00243614019830206ca009c08300e1002610c802f005a002401b8063019600ec01c8013066a1b4a009c033003200ec4be8043005a0dc40048acb00260f3c017842b006e00ec00c834d00fa05ac4974043805a0024218802e806700e406d803300320024016802f006e018c06586d30e6900e6017802d001200dc03180cb00260064057874c8067076c2758473005e0024016803700c6032c0cc8033053e086404e815280670f3c18e802d005e076c27584730032002401b80630196013a017c0c9000a00cc0178039003200ec04883cf06621d143b581a315b100be004829f005d00e60168103003200ec0478091105216043a187670e160cdc4cc86d3016a00e2019c091002620fa017c091003200240168199002600ec1e78331107e1d1418e876b1686068c2e884ea805b00b401d8643002601e417189d7185100b6021821880270f3c0538013005a06fc1b682e30d9e05fc4de89d718f500b6004801300530154123401980120064053803b079e25e40df808d0dd9006601d8019005a0dc407e8029156602541ad402d803206ac1774019801200ec1b682e9011a1be2004c03b003200240168979009100b600482e3003200cc10c802f01ee032c01681db09d611cc27c84f3098a006402c800901b21ca43a185bb04d601f439c8b570e9900b600c837100760024009802d005e03dc065821901322fbc0354099802600ec3dd801906e20024016802f01ee032c10c8207013211ec58084f504ba2fc41e9409980320dc401d8009002600b401780f7019608645bb8013168613ac51e8734805f00ec1e7834d005d01ae10a8b42805f00240f1801311b6032c04780590682086400c837100762d0c2758473005a081a004c0911012006400481db09d6024401789790e8a12d4415860917ee0012017c00903ae004a004c0c9001201ac0ed84eb094208640488101005e16f43908736805f076c08084eb08e60864048850917da1a4c05d85c68013076c27984c509d611cc06d80910076201c10c8019020601ac1368099019a1da42e385530e3a1d8427c80cb067a030402c876712320024149877b098e027c4fd8135005d03360ed8091043202ec2cb8744818300ec1e78059069607dc13184228177076c275847301b6086400c8103011e024428f85bd09f2033401c40998472086401d8091079e20ec30587470eda202c27c80cb01ee077402c834b03f2098c0f9893d105e02b4478406b90f20062024c3710059006610c80190087076c2758473011e02441e781bf0d7606ac5e287448033023c02180d1003201240f181db09d611cc27c872f0b7e0a6403540498032023c02180d104950066021808f01a2076c278846501b606ac04c807903c6001437980190b9204dc0794019811e03442758473029a04fc0a0839502a613d424884b50076012c02487f70eba1fec3cb8177034a069c14082830032070203cc03b0c860db417189bd00f102661b682e30076190c4de801303c601e60468c7a808700ec02180a700f203dc065864f0d8a1b4c0d5868480f300ec03c808e808700ec047804300f3190c36085a903c6032c557815915b9010e021808f0d1616a435c86a1015a251402c404381ee26f406582e306da00ec04786c10b522abc275847302a6010c0ac40538d8204dc3b7403d853a035a01dc03b05ce0f3c1e680df074a00f402980a705fa0dfc21080c102b606fc1b880e10475014e01d805301d2024401d803d01be050c029826d028a04ec0ed84eb08e6062403c8629029a053c065804501ee07f44284079800a076c274894d09d611fc23984ed01220ea424e862b050a1f1c0bd87d50eaa066404c405381be014c02c8147074a0f3401d80790176181a03cc03b03b6037c0a180f1007a014c0b18079020302443fa875d0dea06342f6407981b609a40d640538076024406f8143007a03c41b7813b03b613ac23983cf037e0454029821900f2053c32a804b0b1d03c606f8145028e30d201ec0df028e05140a1803d041200f417380df079a036c01d8091079e)))) (q (q (ReplayFast.packedGroup 6 0x241a688db018200ec1a68009137a07e4006802f003604fc45e8067125100be060803b069a008e053893b003703cc038400d83c6000a004c0030662003400a82a1020e046c18e80c100120b7c00a80030542041c04c82f709a611ec27c844500650036021801b01be0f9c0608331068e00340ca800905be01c404780fd12e20d8c0fb80f30056242200dc3e7028e03041988347001a0c7400480030092023c0558c1b00a9003600482df0236038c04c831d10960bdc4b884d301be11ec07f84f90065000e001801b031e00342498042801b008c00d800d007a0124519802f075a01141f384e1094e01c40648a1080370c74019802f0036013c1f580451469006e01983eb007a28cc011802f075a01141f9847b090a00dc00d831c806f00f401b8009006628cc022831d0176290201bc045005e0eb40118033007a28cc01b83eb063a0fcc23d804c807b008c001802f008e00cc1b7803c808f011c06f8071063a08ac09f86e4808f10a408c4023811e008c001802f00aa0a541d68045002a010c1f383f308f6011c00e8049014601c2023c31d005e000c0278bed175600ca011c31d005e015414a83ad008a005402183e707e611ec001802d178a06ac0194003863a000c05a802f01be01141824003808a00bc0118043002a05cc18e800d006605a4001400d86de0032001c31d005e05cc0228a41063a000c0164023863a01ac20483e7005e0eb402280470066035c0378055052a138457684a700f6008a037c033087e0224016404787ce02a4006819302860dbc02a8295008d0116022809f000a0c74022806f00ee00cc04e83630126173c03c84f90196329203cc02f08f2129c3c08aa880ef01141f1809c80df21e4019804500de010c017804500ee012418e804500de035c04e80930da203d404a849480ef0b04035840d011a01bc215804f010204a203ac20515b60012039c879006501160398077013201d4039807700120d9c1e5831d005e026403c804900e2302c0228a6f019101e606d8421000a02340e4807880e701dc1b180710132010c43c803300e60a7404d800502aa035c04b407380ee0264038802f00921e040398659000902be019804900d60554048881c812f25840274073809200bc039831c80ef00bc0388097000a0a741f8823114ee127c4cd8077040a015c57f82a90086108416b407787e201c4017823114ee127c4a68097000a0a74171836313ea0d7c1bc8077001a2ae402183cb018e305418e80c902fa030451c886901e6260203bc9f506c60b8c1af83f100e200bc1188a77093e12ac0ef8077000a28a422f88db000e031411b80cf01f203041e580f31802010a04bc0050f0200bc1f88363009201c41558a77093e04840b14077806e00bc082804f00660c741ff800480e702d4605404d809a00b2011c02f00e21e0453b4015800a01cc160831d0046033403783eb027a269402283af09f6266c0388bf7009e01dc09b808d002901ce0388055000a0a2c18e83af00460fac03780bd00e600b418e804d004501ce024842102a20124002822f00aa0a2c011831d075e01bc027807315da0324137829b05aa0aa40ab402380ea00cc02a844501fe00b418e808f009e0ebc068802280eb25e4019406f800a02bc23c84a700ea00bc18e8363029a027c0cc8117013a21e4019813d13260b0c037816d008a025a0b6c02f0f022a4a0a6c0af08f2129c03a802f045a0fc40648240815f01d401783cb013e027418e814d0842054402780af07fe00ca0a6c09f02da06640a6416d80ea00bc1e5809f013a0c7402782a708920244057875f0065053618e80ff006604f403a802f045a02741f8814f008a025c03782c309461e0411e40978102025a03ac09f046a0274171807480f7001403d87cd005d01ee145820d053e01ec1168095029a0fe459782da82c703041e0815b81e6300a0a6c04505b1025602280ff027e00cc14f8363013e0664622811700de035c0ad4023804602540a64137813e01541d7802d019a04dc0df808f012a0db40688a41006600340278023029b21242354137819a027c016808f01a206ac0a6407583c201d207fc0ff06da0032057c2e3036a2c3c42c4093809e0ffc017407587962efc03a4081854a01dc04e8c8d00ee0a9404f80f508020034019831d05460014017808101962b540378093008a1c9a040c401080a049a03bc29f000a0a8c0178781165100360c98077015200344c880ae801b003401783ad000a0a241f48143032601dc0c3819d10f22c54035809512cd01de0d5806b010201bc002800d005e0a240548043063a04dc0ce8b9500e1003618e800d000602a2006c0a9001a01dc057400d800a01dc006814b8516015203bc1e301fd003600283e9001a01143ee831c801b03fc151819303c2025c03b82e3001903fe43c81ab037d003600680ff18f504de002828907d204dc17d8008826f050c0c98185000a0a241f48137008f011c047413786d203fc2ad8054815321e4016408183261bb404080ff16be01dc1e581430295020609b841d03260f2c0d8814301522d7c03b8081046d04de0c9887916be001403782a902c6137404c813682c7027c09b415b808601c45cf805482ab102401980d7087e0c72090c99b129a0b9c0248071024208141ac8c1506f22c84021414d948200ca03dc3e900090106060834d0076) (q (ReplayFast.packedGroup 6 0x79c00a40298106007e00180050056023c00f812d03ee248c079891d0052014a015c08f11fe1bfc06886af123a00a6001808f003e04b447f80ef002228bc08e401f91fe007c0018005002a09cc138806911d20f44011c1eb14322e74613840317a6292a00fc01502062214032806911a222d428188e8802b000c00f83c500fe0f841fa83f90042049c0018005003e01fc1e283e107ea0fe401088ff014a24ac0db80151239008601580e2803f07dc49180031256040409c8885125e24741c08349126202dc0598011145e1e1a00ec271000500360478003001a10dc3f6400d800605bc3f0800d003a1fec4c48183000a000c197841f0dee1f84078875d015a0f1c53084c10986132423984af099a12444e981bb037a1aac0ce841909a20dfc1038b890fee03bc18b401d800a03c43ae80ad023e207450784bf09921cd40ce894d09222c844e983790b9a1aaa006c10b000500160018171011e000c002800d007200a44d78257003a217c52c832f004200bc00f8109005a00d4284814f0e6a1d243a68389004500d6001800d007226bc12b801d08ee11c423c84cf129a12ac2538a110fee2e243fd873507820ac4590841104a20c5c12a8133035200d4075402d80060014010801d061628cc4d78257007611e425387e1006e08fa00fc00314b20f1c002801f001a00b44d78257003a0f6c0308125029100ee00180050052217c2848738806f000c01489af04ae0e5451b402f8006217c00e830b146626bc12b87ed006e073a010c00310be00741858a33005a26bc12b802f0fda00842f9402f8006217c01685f7003a00b401485bf181617ba002c00d005a00143068005000600741858a33005a26bc12b803b007a18142f783bf0562056a002c0290096000c185801d0fda007c0028195005a00a401d803d10be00bc10380cb00d900be0018471129a10440ce85b6800b00bc001801d061600340168029135e095c42f8005009600ec01e86050c1a081c1df822b01e60ac40438470800b007401685ef0006007418587ed146600b4014803b17a229041b1803d00520ebc16e8004805f00a400e80d102b200b42d4401f801a0d24017400d800600b4014801d0f82296c197808f001a0c2c51987ed0c0a043c415400d8006010452d832f0f82010c00e82c11466023c014800d021a2022006c0030052302c00f885f0019010e001801d058228cc020808f14b60cbc3e08309007200a44d782570fc21fec3f882b107ce03540558153151a11c4256850d000a266c2088b2100ae300409a82208083000c52d832f0f82007409f8039005a00a4047803b007a0ac402087f101aa0aec33289028083000c1f3803b003a023c09f8a33005226bc12b804b0c1203542f485a901d206441bc84a908f63014103403d807200b4014801d0ff6012c308403b803a00a42fb804b0fc100e60018b0b003a262401480390d5600ec0fb8b89007a023a01dc003003a00e40148b5b0e6a0fac58586ab13120cbc21b8a330f8217a43f84039800600a401c8989065e007421b8a3316b626bc12b804b147200ec1c98395027604f411f8ab5035e12941bc80e502c2133c18a87488077000c0148039135e095c51b403980062624197801d005a00a401c803b0c121f040fb860d011e03cc58585a9007b03443c788fc8077000c00e85ef086e28cc01489af04ae29dc2528487087625ac2d44039805a17da01bc479094e08fc115880280670ac4418402f94b2000a016c003084e071a014c6ff000605c401687c1061600a43858bad03ee248c0798714805b00a400e81ea8053000c4f58029005a1c3c6298002805b007437b802d000626bc12b86ff0b6a1c541e080f3114e0aa43ac402d800600b4185870a805b00a438c86ff00060a3c4d78257077e03a41588c03005a03cc386402d800626bc12b837900ea27d2014c00306161c2c00e8a33135e095c37f86f70b6a08ac11e849f129a00a449280050e322ae403a859a8053000c0b8830b0e1600a417883488053000c00e86f70dfe26bc12b84271312296c1ef87190e2a0edc011c2b101e61d6200ec6130005006e00183c50686072a00ac0f10ec5003604780d50e89002621b8003801a000c00d801505c600241ba805101f61ca2004c01d014e00140048023081210ac00a801b000601f415d86cd012223ca00ec009002a008c43c801c802b001400d8003002a078c04f4015801a052c18e800d00e2005401482b7008500a611783e9075e059c4a68015119e00a455c80428053081400d837913e9008e0218015001b003400d401d815e01c200dc0290036000c0118009003a0a8c21581308053000c011894f0039008e00e80730052008c027800512c201c2014c0730036002406b40238086006e01180c10036000c00e802900460d1419881f7005a002404888f0805b075c0014023832e005200ec1bf0013007400a80030542041c004832700b60d3a00ec005004604fc038802d063a00740178043056e0502017cbab005b00b4019802f07d2008c09f80df035600dc04f80e100c500de01181ab01be0fa409f831d075e0364038802300860adc0a2403380062e8c011402f85160da41f48023035604fc070831c8047008c053800502d600e415d892c8047000c0f18123069e05ac0028039057624e2004c009005e0104060834d007607dc0068022805f) (ReplayFast.packedGroup 4 0x6c0418002800b001400f801500ba004a002c08f000200540348065003a00c4006802b002e101408e802f057e0012018c8f9115e239443f88cd188e140a015c08f002a01a4032800d1682005a006c8ab1192241c47080310142087409780ea800b03740158019001a02140258005116100be1bb815c804f005400e801f00ca04940138143005e059450f80ec804f00540328026805720d45d98000804b0d2401640218056005200bcc47052100560218015006e0004012845d057a00f449382c70ea500560198017002a0fe41fa8045123e0084480812701a6011a019c03700660aec4994033806e012440680331085012602480370701012601b81f7116603b4061801f002a0fd43dc403d91d600944734027806a00f200cc605004e178a001c12d000500160028018808f0014311404580fe000a021c78b000501063bc8002807b1924001403b9856000a01cc865000500de09c8002806b00140d9402f9672000a016c989000500ae13980028053107c001401f878e000a00bc3c5000500561f08002802305bc001400f801a17ba000c015005200ac00d81f71246004400b806500d2234445a888511d22474018800f014204ac00f80010226016402f401f802a019446888e900d222d4442801f016231f2000c111022a0002015c003003e))) (q (ReplayFast.packedGroup 2 0xe400482b8800700840014005800e007c07680b88007009c00a8005000600740348022800b009c0018015003a003c00680050c12012c3874005800a00540328027011e03dc01f832100762c6401a400d804e005400e800f146601a4001801f04ae090c05f84a9028611ec0e782bd0589001601380050007) (q (ReplayFast.packedGroup 1 0x8da000c003001200340008015005a001c12287ef0052010417f800500ca057c5478c2f1772039c00c400d802a001c00f869b00ca0592003c003004a) (ReplayFast.packedGroup 0 0x88003005a001c0148015048a010400080ed003e022c00582ff000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19592 : (runProg 6 (evenMask 217) (s19592,get4 s19592 0) p19592).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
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
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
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
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4097 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4501 := (m.poolC true [35, 55] [2] 0 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4637 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  intro h28 h30 h56 h64 h68 h76 h84 h90 h91 h98 h100 h107 h109 h117 h120
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u98 (R u68 (R u65 Z65 65) 68) 98)
  have u4 := (R u68 Z141 68)
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u27 := (R u91 Z1341 91)
  have u34 := (R u98 Z1712 98)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u67 := (R u71 (R u68 (R u65 Z115 65) 68) 71)
  have u72 := (R (R (R u68 (R (R Z190 u66 66) u67 67) 68) u84 84) u100 100)
  have u69 := (R u72 (R u71 Z318 71) 72)
  have u79 := (R u72 (R u71 Z320 71) 72)
  have u87 := (R u72 (R u71 Z321 71) 72)
  have u103 := (R u72 (R u71 Z322 71) 72)
  have u8 := (R u72 Z334 72)
  have u70 := (R u72 (R u71 (R u68 Z361 68) 71) 72)
  have u80 := (R u72 (R u71 (R u68 Z365 68) 71) 72)
  have u88 := (R u72 (R u71 (R u68 Z366 68) 71) 72)
  have u104 := (R u72 (R u71 (R u68 Z367 68) 71) 72)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s19592 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z5796 u107 107),(R u1 Z12 1),(R u1 Z12 1)⟩,(R Z1839 u34 34),(R u126 Z3207 126),(R Z5035 u109 109)⟩,⟨⟨Z653,(R (R Z6994 u28 28) u70 70),Z653,Z653⟩,Z2320,Z3593,(R Z5207 u90 90)⟩,⟨⟨(R (R Z1070 u69 69) u87 87),(R Z7527 u28 28),(R (R Z1070 u69 69) u87 87),(R (R Z1070 u69 69) u87 87)⟩,(R u98 Z2596 98),Z3876,(R (R Z5390 u90 90) u109 109)⟩,⟨Z1487,(R (R (R Z2876 u87 87) u103 103) u120 120),Z4649,(R (R Z5663 u100 100) u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5827 u109 109),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,(R u7 Z1993 7),(R u126 Z3293 126),(R Z5072 u84 84)⟩,⟨⟨(R u7 Z710 7),Z7064,(R u7 Z710 7),(R u7 Z710 7)⟩,(R u126 Z2391 126),Z3708,(R (R Z5265 u56 56) u120 120)⟩,⟨⟨(R (R Z1125 u70 70) u88 88),(R (R Z7695 u28 28) u88 88),(R (R Z1125 u70 70) u88 88),(R (R Z1125 u70 70) u88 88)⟩,Z2646,(R (R Z4111 u56 56) u120 120),(R Z5522 u100 100)⟩,⟨Z1556,(R u121 Z2961 121),Z4926,(R (R Z5686 u100 100) u109 109)⟩⟩,⟨⟨⟨(R u65 Z430 65),(R (R Z5866 u56 56) u120 120),(R u65 Z430 65),(R u65 Z430 65)⟩,(R Z2161 u34 34),Z3385,(R (R (R (R Z5135 u56 56) u84 84) u100 100) u120 120)⟩,⟨⟨(R u65 Z851 65),(R Z7163 u104 104),(R u65 Z851 65),(R u65 Z851 65)⟩,Z2454,Z3759,(R (R Z5304 u56 56) u120 120)⟩,⟨(R u57 Z1245 57),Z2686,(R (R Z4283 u90 90) u109 109),(R Z5565 u109 109)⟩,⟨(R Z1655 u80 80),(R u57 Z3032 57),Z4980,(R (R Z5717 u107 107) u109 109)⟩⟩,⟨⟨⟨(R u76 Z576 76),(R Z6929 u70 70),(R u76 Z576 76),(R u76 Z576 76)⟩,Z2248,Z3498,(R (R Z5166 u84 84) u109 109)⟩,⟨⟨(R (R Z915 u66 66) u90 90),(R (R Z7401 u28 28) u80 80),(R (R Z915 u66 66) u90 90),(R (R Z915 u66 66) u90 90)⟩,(R u121 Z2535 121),Z3833,(R (R Z5356 u90 90) u100 100)⟩,⟨(R u91 Z1389 91),(R (R u117 Z2771 117) u125 125),(R Z4523 u109 109),(R Z5619 u107 107)⟩,⟨(R u98 Z1746 98),Z3120,Z5006,(R (R (R Z5758 u56 56) u107 107) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R (R Z5804 u56 56) u107 107) u120 120),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u117 Z1903 117),Z3211,(R (R Z5044 u56 56) u120 120)⟩,⟨⟨(R Z675 u30 30),(R (R Z6999 u28 28) u70 70),(R Z675 u30 30),(R Z675 u30 30)⟩,(R u62 Z2354 62),Z3614,Z5241⟩,⟨⟨Z1083,Z7550,Z1083,Z1083⟩,Z2613,Z3880,(R Z5397 u90 90)⟩,⟨(R Z1497 u125 125),(R u57 Z2941 57),(R (R Z4699 u56 56) u120 120),(R (R (R Z5669 u56 56) u100 100) u120 120)⟩⟩,⟨⟨⟨(R Z270 u8 8),Z5838,(R Z270 u8 8),(R Z270 u8 8)⟩,Z2083,(R u126 Z3306 126),(R (R (R Z5080 u84 84) u90 90) u109 109)⟩,⟨⟨(R u7 Z720 7),(R Z7078 u80 80),(R u7 Z720 7),(R u7 Z720 7)⟩,Z2401,Z3715,Z5271⟩,⟨⟨(R u7 Z1132 7),(R Z7752 u28 28),(R u7 Z1132 7),(R u7 Z1132 7)⟩,Z2661,(R Z4191 u90 90),Z5532⟩,⟨Z1569,(R u62 (R u57 Z2966 57) 62),(R (R Z4934 u56 56) u120 120),(R Z5692 u100 100)⟩⟩,⟨⟨⟨Z457,(R (R Z6059 u70 70) u88 88),Z457,Z457⟩,(R u98 Z2171 98),Z3422,(R Z5141 u84 84)⟩,⟨⟨Z859,(R Z7205 u28 28),Z859,Z859⟩,(R Z2475 u64 64),Z3764,(R (R Z5332 u90 90) u109 109)⟩,⟨(R u121 Z1279 121),(R (R (R Z2715 u84 84) u100 100) u120 120),(R Z4387 u107 107),(R (R Z5578 u56 56) u120 120)⟩,⟨(R u1 Z1672 1),(R u121 Z3055 121),(R (R Z4988 u56 56) u120 120),(R (R (R Z5729 u56 56) u109 109) u120 120)⟩⟩,⟨⟨⟨(R u76 (R u68 Z587 68) 76),(R (R Z6942 u70 70) u80 80),(R u76 (R u68 Z587 68) 76),(R u76 (R u68 Z587 68) 76)⟩,Z2256,Z3528,(R (R (R Z5180 u56 56) u84 84) u120 120)⟩,⟨⟨(R Z943 u27 27),(R (R (R Z7448 u28 28) u80 80) u104 104),(R Z943 u27 27),(R Z943 u27 27)⟩,(R u121 Z2547 121),Z3858,(R (R Z5364 u90 90) u107 107)⟩,⟨(R u91 Z1393 91),(R u62 Z2792 62),(R Z4559 u109 109),Z5638⟩,⟨(R (R u98 (R Z1762 u66 66) 98) u100 100),(R u62 (R u57 Z3130 57) 62),(R Z5013 u109 109),(R (R (R Z5765 u56 56) u109 109) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R (R (R Z5814 u56 56) u107 107) u120 120),(R u1 Z41 1),(R u1 Z41 1)⟩,Z1934,(R Z3234 u64 64),(R (R Z5055 u56 56) u120 120)⟩,⟨⟨Z685,(R Z7021 u70 70),Z685,Z685⟩,(R u62 Z2362 62),Z3619,(R (R Z5250 u100 100) u109 109)⟩,⟨⟨Z1095,(R Z7591 u28 28),Z1095,Z1095⟩,Z2632,Z3885,(R Z5406 u90 90)⟩,⟨(R u126 Z1535 126),(R u57 Z2945 57),(R (R Z4905 u84 84) u90 90),(R (R Z5673 u100 100) u107 107)⟩⟩,⟨⟨⟨(R u1 Z389 1),(R (R Z5844 u56 56) u120 120),(R u1 Z389 1),(R u1 Z389 1)⟩,(R u57 Z2097 57),Z3324,(R (R Z5087 u84 84) u90 90)⟩,⟨⟨Z811,(R Z7128 u28 28),Z811,Z811⟩,Z2407,Z3722,(R Z5285 u109 109)⟩,⟨⟨(R u7 Z1145 7),(R (R Z7762 u28 28) u104 104),(R u7 Z1145 7),(R u7 Z1145 7)⟩,Z2668,(R Z4219 u107 107),(R Z5542 u107 107)⟩,⟨(R u91 Z1592 91),(R u126 (R u121 Z2992 121) 126),(R Z4945 u90 90),(R Z5700 u100 100)⟩⟩,⟨⟨⟨(R u76 Z470 76),(R Z6892 u70 70),(R u76 Z470 76),(R u76 Z470 76)⟩,Z2210,Z3443,(R (R Z5149 u84 84) u109 109)⟩,⟨⟨Z875,(R (R Z7252 u28 28) u104 104),Z875,Z875⟩,(R Z2501 u104 104),Z3782,(R Z5342 u90 90)⟩,⟨(R Z1312 u28 28),(R u117 Z2749 117),(R Z4439 u109 109),Z5598⟩,⟨(R u98 (R u65 Z1695 65) 98),(R Z3092 u64 64),(R Z4995 u100 100),Z5736⟩⟩,⟨⟨⟨Z603,(R Z6965 u70 70),Z603,Z603⟩,(R u76 Z2284 76),Z3563,(R (R (R Z5190 u56 56) u84 84) u120 120)⟩,⟨⟨(R Z992 u28 28),(R Z7472 u80 80),(R Z992 u28 28),(R Z992 u28 28)⟩,Z2560,Z3862,(R Z5371 u90 90)⟩,⟨(R u76 Z1439 76),(R u126 (R u117 Z2807 117) 126),(R Z4595 u107 107),(R (R Z5650 u56 56) u120 120)⟩,⟨Z1770,(R u62 Z3191 62),(R (R Z5021 u107 107) u109 109),(R (R Z5776 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z5820 u56 56) u109 109) u120 120),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u7 Z1984 7),(R Z3259 u125 125),(R Z5066 u84 84)⟩,⟨⟨(R (R Z702 u70 70) u80 80),(R Z7032 u70 70),(R (R Z702 u70 70) u80 80),(R (R Z702 u70 70) u80 80)⟩,(R u62 Z2368 62),Z3661,Z5258⟩,⟨⟨(R Z1102 u30 30),(R Z7650 u28 28),(R Z1102 u30 30),(R Z1102 u30 30)⟩,Z2640,(R Z4087 u107 107),(R (R (R Z5416 u56 56) u90 90) u120 120)⟩,⟨(R u126 Z1546 126),(R u121 Z2951 121),(R Z4914 u84 84),(R (R Z5679 u100 100) u107 107)⟩⟩,⟨⟨⟨(R u65 Z421 65),(R (R Z5854 u56 56) u120 120),(R u65 Z421 65),(R u65 Z421 65)⟩,Z2136,Z3373,(R Z5121 u84 84)⟩,⟨⟨(R u65 Z843 65),(R Z7135 u28 28),(R u65 Z843 65),(R u65 Z843 65)⟩,(R (R (R (R Z2449 u79 79) u103 103) u107 107) u109 109),Z3739,(R (R Z5295 u56 56) u120 120)⟩,⟨⟨(R (R Z1205 u8 8) u56 56),(R Z7766 u28 28),(R (R Z1205 u8 8) u56 56),(R (R Z1205 u8 8) u56 56)⟩,Z2676,(R Z4263 u90 90),(R (R (R Z5556 u56 56) u107 107) u120 120)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R u57 Z3019 57),(R Z4971 u109 109),(R Z5709 u109 109)⟩⟩,⟨⟨⟨Z493,(R (R Z6922 u28 28) u70 70),Z493,Z493⟩,Z2243,Z3456,(R (R Z5158 u84 84) u107 107)⟩,⟨⟨Z897,(R Z7298 u80 80),Z897,Z897⟩,(R (R Z2505 u80 80) u104 104),Z3817,(R (R (R Z5349 u56 56) u90 90) u120 120)⟩,⟨(R u91 Z1376 91),(R (R u117 Z2766 117) u125 125),(R (R Z4483 u100 100) u109 109),(R Z5609 u109 109)⟩,⟨(R u65 Z1703 65),Z3114,Z5002,(R (R Z5751 u56 56) u120 120)⟩⟩,⟨⟨⟨(R (R (R Z647 u69 69) u79 79) u109 109),(R Z6975 u70 70),(R (R (R Z647 u69 69) u79 79) u109 109),(R (R (R Z647 u69 69) u79 79) u109 109)⟩,Z2310,Z3569,(R (R Z5200 u90 90) u109 109)⟩,⟨⟨Z1054,(R (R Z7512 u28 28) u88 88),Z1054,Z1054⟩,(R Z2584 u34 34),Z3868,(R (R (R Z5382 u90 90) u107 107) u109 109)⟩,⟨(R Z1471 u30 30),Z2825,(R Z4627 u109 109),(R Z5656 u100 100)⟩,⟨(R (R (R Z1815 u67 67) u100 100) u107 107),(R u126 Z3203 126),(R Z5028 u107 107),(R (R Z5786 u56 56) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R (R (R Z5799 u56 56) u107 107) u120 120),(R u1 Z13 1),(R u1 Z13 1)⟩,(R (R Z1844 u4 4) u34 34),(R u126 Z3208 126),Z5036⟩,⟨⟨Z654,(R (R Z6995 u28 28) u70 70),Z654,Z654⟩,Z2321,Z3595,(R Z5227 u109 109)⟩,⟨⟨Z1076,(R Z7528 u28 28),Z1076,Z1076⟩,(R u98 Z2602 98),Z3877,(R (R Z5391 u90 90) u109 109)⟩,⟨Z1490,(R u57 Z2938 57),(R (R Z4663 u56 56) u120 120),(R (R Z5664 u100 100) u109 109)⟩⟩,⟨⟨⟨Z267,(R (R (R Z5829 u56 56) u109 109) u120 120),Z267,Z267⟩,(R u7 Z1997 7),(R u126 Z3294 126),(R (R Z5075 u84 84) u90 90)⟩,⟨⟨(R u7 Z713 7),Z7066,(R u7 Z713 7),(R u7 Z713 7)⟩,(R u126 Z2393 126),Z3710,Z5267⟩,⟨⟨(R (R Z1126 u70 70) u88 88),(R (R Z7749 u28 28) u104 104),(R (R Z1126 u70 70) u88 88),(R (R Z1126 u70 70) u88 88)⟩,Z2652,(R Z4151 u84 84),(R (R Z5523 u100 100) u107 107)⟩,⟨Z1557,(R u121 Z2962 121),Z4927,(R Z5687 u100 100)⟩⟩,⟨⟨⟨(R u65 Z431 65),(R (R Z5867 u56 56) u120 120),(R u65 Z431 65),(R u65 Z431 65)⟩,(R Z2162 u34 34),Z3386,(R (R Z5136 u84 84) u100 100)⟩,⟨⟨(R u65 Z853 65),Z7167,(R u65 Z853 65),(R u65 Z853 65)⟩,Z2458,Z3760,(R (R Z5310 u56 56) u120 120)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z2694,(R (R (R Z4303 u56 56) u90 90) u120 120),(R (R Z5569 u56 56) u120 120)⟩,⟨(R (R Z1656 u80 80) u88 88),(R u121 Z3045 121),Z4981,(R Z5718 u107 107)⟩⟩,⟨⟨⟨(R u76 (R u68 Z580 68) 76),(R Z6931 u70 70),(R u76 (R u68 Z580 68) 76),(R u76 (R u68 Z580 68) 76)⟩,Z2250,Z3503,(R (R (R (R Z5169 u56 56) u84 84) u109 109) u120 120)⟩,⟨⟨(R (R (R Z916 u66 66) u84 84) u90 90),(R (R Z7413 u28 28) u80 80),(R (R (R Z916 u66 66) u84 84) u90 90),(R (R (R Z916 u66 66) u84 84) u90 90)⟩,(R u121 (R u117 Z2538 117) 121),Z3835,(R (R (R (R Z5360 u56 56) u90 90) u100 100) u120 120)⟩,⟨(R u91 Z1390 91),Z2772,Z4531,(R (R (R Z5622 u56 56) u107 107) u120 120)⟩,⟨(R u98 Z1755 98),Z3121,(R (R Z5009 u56 56) u120 120),(R Z5759 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z5806 u107 107),(R u65 Z33 65),(R u65 Z33 65)⟩,(R (R (R Z1919 u69 69) u103 103) u109 109),Z3231,Z5046⟩,⟨⟨(R Z676 u30 30),(R Z7003 u70 70),(R Z676 u30 30),(R Z676 u30 30)⟩,(R u62 Z2356 62),Z3615,(R (R Z5244 u56 56) u120 120)⟩,⟨⟨Z1088,Z7562,Z1088,Z1088⟩,Z2619,Z3881,(R (R (R Z5400 u56 56) u90 90) u120 120)⟩,⟨(R Z1498 u125 125),(R u57 Z2942 57),(R (R Z4723 u56 56) u120 120),(R Z5670 u100 100)⟩⟩,⟨⟨⟨(R u7 Z308 7),(R (R Z5840 u56 56) u120 120),(R u7 Z308 7),(R u7 Z308 7)⟩,(R u57 Z2086 57),(R Z3315 u120 120),(R (R Z5081 u84 84) u90 90)⟩,⟨⟨Z762,(R Z7085 u28 28),Z762,Z762⟩,Z2402,Z3716,(R (R Z5274 u56 56) u120 120)⟩,⟨⟨(R u7 Z1135 7),(R (R Z7759 u28 28) u104 104),(R u7 Z1135 7),(R u7 Z1135 7)⟩,Z2663,(R Z4207 u100 100),(R Z5534 u109 109)⟩,⟨(R u91 Z1580 91),(R u62 (R u57 Z2970 57) 62),(R Z4941 u90 90),(R (R (R Z5695 u56 56) u100 100) u120 120)⟩⟩,⟨⟨⟨Z459,Z6395,Z459,Z459⟩,(R u98 Z2177 98),Z3424,(R Z5142 u84 84)⟩,⟨⟨Z864,(R Z7217 u28 28),Z864,Z864⟩,(R Z2477 u64 64),Z3776,(R (R (R Z5337 u56 56) u90 90) u120 120)⟩,⟨(R u121 Z1280 121),(R (R Z2716 u84 84) u100 100),(R Z4391 u109 109),(R (R Z5584 u56 56) u120 120)⟩,⟨(R u98 (R u65 Z1689 65) 98),(R u121 (R u91 Z3057 91) 121),Z4990,(R Z5730 u109 109)⟩⟩,⟨⟨⟨(R u76 (R u68 Z592 68) 76),(R Z6959 u70 70),(R u76 (R u68 Z592 68) 76),(R u76 (R u68 Z592 68) 76)⟩,Z2259,Z3531,(R Z5181 u84 84)⟩,⟨⟨(R u91 Z958 91),(R (R Z7449 u28 28) u80 80),(R u91 Z958 91),(R u91 Z958 91)⟩,(R u121 Z2548 121),Z3859,(R (R Z5365 u90 90) u109 109)⟩,⟨(R u91 (R u76 Z1426 76) 91),(R (R Z2795 u53 53) u56 56),Z4567,(R (R Z5640 u56 56) u120 120)⟩,⟨(R (R u98 (R Z1764 u66 66) 98) u100 100),(R u62 (R u57 Z3131 57) 62),Z5014,Z5768⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R (R (R Z5815 u56 56) u107 107) u120 120),(R u1 Z43 1),(R u1 Z43 1)⟩,Z1940,Z3255,(R Z5060 u84 84)⟩,⟨⟨(R (R Z699 u70 70) u80 80),(R Z7024 u70 70),(R (R Z699 u70 70) u80 80),(R (R Z699 u70 70) u80 80)⟩,(R u62 Z2364 62),Z3620,(R Z5251 u100 100)⟩,⟨⟨(R Z1097 u30 30),(R (R Z7592 u28 28) u104 104),(R Z1097 u30 30),(R Z1097 u30 30)⟩,Z2634,Z3886,(R Z5407 u90 90)⟩,⟨(R u126 Z1536 126),(R u57 Z2946 57),(R Z4910 u84 84),(R (R Z5674 u100 100) u107 107)⟩⟩,⟨⟨⟨(R u1 Z392 1),(R (R Z5850 u56 56) u120 120),(R u1 Z392 1),(R u1 Z392 1)⟩,(R u121 Z2117 121),Z3333,(R Z5109 u84 84)⟩,⟨⟨(R u1 Z814 1),(R Z7130 u28 28),(R u1 Z814 1),(R u1 Z814 1)⟩,Z2408,Z3733,(R Z5286 u109 109)⟩,⟨⟨(R u7 Z1148 7),(R Z7763 u28 28),(R u7 Z1148 7),(R u7 Z1148 7)⟩,Z2670,(R Z4223 u109 109),Z5545⟩,⟨(R (R Z1603 u79 79) u87 87),(R u126 (R u121 Z2996 121) 126),(R Z4946 u90 90),(R (R (R Z5705 u56 56) u100 100) u120 120)⟩⟩,⟨⟨⟨Z473,(R Z6897 u70 70),Z473,Z473⟩,Z2212,Z3451,(R Z5150 u84 84)⟩,⟨⟨Z877,(R Z7255 u28 28),Z877,Z877⟩,(R (R Z2502 u80 80) u104 104),Z3783,(R (R Z5344 u90 90) u109 109)⟩,⟨(R (R Z1314 u28 28) u30 30),(R u117 Z2758 117),Z4445,(R Z5600 u109 109)⟩,⟨(R u65 Z1698 65),(R (R Z3093 u28 28) u64 64),(R (R (R Z4999 u56 56) u100 100) u120 120),(R (R Z5740 u56 56) u120 120)⟩⟩,⟨⟨⟨Z609,(R Z6969 u70 70),Z609,Z609⟩,(R u76 Z2287 76),Z3564,(R (R (R Z5191 u56 56) u84 84) u120 120)⟩,⟨⟨(R (R Z996 u4 4) u28 28),(R (R Z7480 u80 80) u104 104),(R (R Z996 u4 4) u28 28),(R (R Z996 u4 4) u28 28)⟩,Z2567,Z3863,(R (R Z5374 u90 90) u109 109)⟩,⟨Z1447,(R u126 Z2815 126),(R (R (R Z4611 u56 56) u107 107) u120 120),(R Z5653 u100 100)⟩,⟨Z1773,(R (R u62 (R Z3194 u30 30) 62) u64 64),(R Z5022 u107 107),Z5777⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5821 u109 109),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,(R u7 Z1986 7),(R Z3260 u125 125),(R Z5067 u84 84)⟩,⟨⟨(R Z703 u70 70),(R Z7036 u70 70),(R Z703 u70 70),(R Z703 u70 70)⟩,(R u126 Z2386 126),Z3668,(R Z5259 u107 107)⟩,⟨⟨Z1107,(R (R Z7690 u28 28) u88 88),Z1107,Z1107⟩,Z2643,(R Z4091 u109 109),Z5510⟩,⟨(R Z1547 u90 90),(R u121 Z2955 121),(R Z4915 u84 84),(R (R Z5680 u100 100) u109 109)⟩⟩,⟨⟨⟨(R u65 Z422 65),Z5856,(R u65 Z422 65),(R u65 Z422 65)⟩,Z2140,Z3375,(R (R (R Z5124 u56 56) u84 84) u120 120)⟩,⟨⟨(R u65 Z845 65),(R Z7136 u28 28),(R u65 Z845 65),(R u65 Z845 65)⟩,(R (R (R Z2450 u79 79) u107 107) u109 109),Z3741,(R (R Z5300 u56 56) u120 120)⟩,⟨⟨Z1235,(R Z7825 u104 104),Z1235,Z1235⟩,Z2680,(R (R Z4267 u90 90) u100 100),(R Z5559 u109 109)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R u57 Z3020 57),Z4972,Z5710⟩⟩,⟨⟨⟨(R (R Z514 u12 12) u27 27),(R Z6923 u70 70),(R (R Z514 u12 12) u27 27),(R (R Z514 u12 12) u27 27)⟩,Z2244,Z3458,(R (R Z5159 u84 84) u107 107)⟩,⟨⟨(R (R (R Z911 u66 66) u84 84) u90 90),(R Z7303 u80 80),(R (R (R Z911 u66 66) u84 84) u90 90),(R (R (R Z911 u66 66) u84 84) u90 90)⟩,(R (R Z2506 u80 80) u104 104),Z3823,(R Z5351 u90 90)⟩,⟨(R u91 Z1378 91),(R (R u117 Z2767 117) u125 125),(R (R (R Z4501 u56 56) u100 100) u120 120),Z5611⟩,⟨(R u65 Z1704 65),Z3117,(R Z5003 u107 107),(R (R Z5753 u107 107) u109 109)⟩⟩,⟨⟨⟨(R (R (R Z649 u69 69) u79 79) u109 109),(R Z6976 u70 70),(R (R (R Z649 u69 69) u79 79) u109 109),(R (R (R Z649 u69 69) u79 79) u109 109)⟩,Z2316,Z3570,(R Z5201 u90 90)⟩,⟨⟨(R u117 Z1056 117),(R Z7520 u88 88),(R u117 Z1056 117),(R u117 Z1056 117)⟩,(R Z2585 u34 34),Z3873,(R (R Z5383 u90 90) u107 107)⟩,⟨(R Z1472 u30 30),Z2842,(R (R (R Z4637 u56 56) u109 109) u120 120),(R Z5657 u100 100)⟩,⟨Z1823,(R u126 Z3204 126),(R Z5029 u109 109),(R (R Z5787 u56 56) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z5800 u107 107),(R u1 Z18 1),(R u1 Z18 1)⟩,Z1871,(R u126 Z3209 126),(R (R Z5039 u56 56) u120 120)⟩,⟨⟨Z657,(R (R (R Z6996 u28 28) u70 70) u104 104),Z657,Z657⟩,Z2348,Z3596,(R (R Z5232 u56 56) u120 120)⟩,⟨⟨Z1077,(R Z7529 u28 28),Z1077,Z1077⟩,(R u98 Z2605 98),Z3878,(R (R (R (R Z5394 u56 56) u90 90) u109 109) u120 120)⟩,⟨(R Z1495 u125 125),(R u57 Z2939 57),Z4671,(R Z5665 u100 100)⟩⟩,⟨⟨⟨(R Z268 u8 8),(R (R (R Z5835 u56 56) u109 109) u120 120),(R Z268 u8 8),(R Z268 u8 8)⟩,Z2035,(R u126 Z3302 126),(R (R Z5077 u84 84) u90 90)⟩,⟨⟨(R u7 Z714 7),(R (R Z7072 u28 28) u80 80),(R u7 Z714 7),(R u7 Z714 7)⟩,(R u126 Z2394 126),Z3712,(R Z5268 u107 107)⟩,⟨⟨(R Z1127 u70 70),(R Z7750 u28 28),(R Z1127 u70 70),(R Z1127 u70 70)⟩,Z2658,(R (R (R Z4177 u56 56) u84 84) u120 120),(R (R (R Z5529 u56 56) u100 100) u120 120)⟩,⟨Z1562,(R u121 Z2963 121),(R Z4929 u109 109),(R (R (R Z5690 u56 56) u100 100) u120 120)⟩⟩,⟨⟨⟨Z440,Z5868,Z440,Z440⟩,(R u98 Z2164 98),Z3390,(R Z5138 u84 84)⟩,⟨⟨(R u65 Z854 65),Z7168,(R u65 Z854 65),(R u65 Z854 65)⟩,Z2463,Z3762,(R (R Z5311 u56 56) u120 120)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R (R Z2713 u100 100) u120 120),(R Z4375 u100 100),(R (R Z5574 u56 56) u120 120)⟩,⟨(R (R Z1657 u80 80) u88 88),(R u121 Z3046 121),(R Z4983 u109 109),(R (R (R Z5722 u56 56) u107 107) u120 120)⟩⟩,⟨⟨⟨(R u76 (R u68 Z581 68) 76),(R (R (R Z6936 u28 28) u70 70) u80 80),(R u76 (R u68 Z581 68) 76),(R u76 (R u68 Z581 68) 76)⟩,Z2253,Z3512,(R Z5172 u84 84)⟩,⟨⟨Z917,(R (R (R Z7434 u28 28) u80 80) u88 88),Z917,Z917⟩,(R u121 Z2542 121),Z3837,(R (R Z5361 u90 90) u100 100)⟩,⟨(R u91 Z1391 91),(R u62 Z2789 62),(R (R Z4543 u56 56) u120 120),(R (R (R Z5629 u56 56) u109 109) u120 120)⟩,⟨(R (R u98 (R Z1760 u66 66) 98) u100 100),Z3123,Z5010,(R Z5760 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R Z5808 u56 56) u107 107) u120 120),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,Z1924,(R Z3232 u64 64),(R (R Z5048 u56 56) u120 120)⟩,⟨⟨(R Z677 u30 30),(R Z7016 u70 70),(R Z677 u30 30),(R Z677 u30 30)⟩,(R u62 Z2358 62),Z3616,(R Z5248 u100 100)⟩,⟨⟨Z1089,(R (R Z7578 u28 28) u88 88),Z1089,Z1089⟩,Z2620,Z3882,(R Z5403 u90 90)⟩,⟨(R Z1499 u125 125),(R u57 Z2943 57),(R (R Z4727 u56 56) u120 120),(R Z5671 u100 100)⟩⟩,⟨⟨⟨(R u7 Z309 7),Z5841,(R u7 Z309 7),(R u7 Z309 7)⟩,(R u57 Z2089 57),Z3319,(R (R (R (R Z5085 u56 56) u84 84) u90 90) u120 120)⟩,⟨⟨Z774,(R Z7097 u28 28),Z774,Z774⟩,Z2404,Z3718,(R Z5278 u107 107)⟩,⟨⟨(R u7 Z1137 7),(R (R Z7760 u28 28) u104 104),(R u7 Z1137 7),(R u7 Z1137 7)⟩,Z2665,Z4211,Z5535⟩,⟨Z1583,(R u62 (R u57 Z2971 57) 62),(R Z4942 u90 90),(R Z5696 u100 100)⟩⟩,⟨⟨⟨(R Z462 u12 12),(R Z6562 u28 28),(R Z462 u12 12),(R Z462 u12 12)⟩,Z2185,Z3425,(R (R (R Z5145 u56 56) u84 84) u120 120)⟩,⟨⟨Z866,(R (R Z7238 u28 28) u88 88),Z866,Z866⟩,(R Z2478 u64 64),Z3778,(R (R Z5340 u90 90) u100 100)⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R (R Z2717 u84 84) u100 100) u120 120),(R (R Z4411 u56 56) u120 120),(R (R Z5585 u56 56) u120 120)⟩,⟨(R u98 (R u65 Z1692 65) 98),(R u121 (R u91 Z3059 91) 121),(R Z4991 u100 100),Z5732⟩⟩,⟨⟨⟨(R (R u76 Z595 76) u80 80),(R (R Z6961 u28 28) u70 70),(R (R u76 Z595 76) u80 80),(R (R u76 Z595 76) u80 80)⟩,Z2280,Z3545,(R Z5182 u84 84)⟩,⟨⟨(R (R (R Z966 u67 67) u84 84) u87 87),(R (R Z7450 u28 28) u80 80),(R (R (R Z966 u67 67) u84 84) u87 87),(R (R (R Z966 u67 67) u84 84) u87 87)⟩,(R u121 (R u117 Z2550 117) 121),Z3860,(R Z5366 u90 90)⟩,⟨(R u91 Z1427 91),(R u126 (R u117 Z2803 117) 126),Z4587,Z5642⟩,⟨Z1766,(R u62 Z3181 62),Z5015,(R (R Z5771 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5816 u107 107),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R Z1949 u34 34),Z3257,(R (R Z5064 u84 84) u107 107)⟩,⟨⟨(R (R Z700 u70 70) u80 80),(R Z7025 u70 70),(R (R Z700 u70 70) u80 80),(R (R Z700 u70 70) u80 80)⟩,(R u62 Z2365 62),Z3653,(R (R (R Z5255 u56 56) u100 100) u120 120)⟩,⟨⟨(R Z1098 u30 30),(R Z7593 u28 28),(R Z1098 u30 30),(R Z1098 u30 30)⟩,Z2635,(R Z4059 u90 90),(R (R (R Z5409 u56 56) u90 90) u120 120)⟩,⟨(R u126 Z1541 126),(R u57 Z2947 57),(R Z4911 u84 84),(R (R (R (R Z5677 u56 56) u100 100) u107 107) u120 120)⟩⟩,⟨⟨⟨(R u1 Z402 1),(R (R Z5851 u56 56) u120 120),(R u1 Z402 1),(R u1 Z402 1)⟩,(R u121 Z2119 121),Z3341,(R (R (R Z5112 u56 56) u84 84) u120 120)⟩,⟨⟨(R u1 Z817 1),(R (R Z7132 u28 28) u104 104),(R u1 Z817 1),(R u1 Z817 1)⟩,Z2409,Z3735,(R (R (R Z5289 u56 56) u109 109) u120 120)⟩,⟨⟨(R u7 Z1149 7),(R Z7764 u28 28),(R u7 Z1149 7),(R u7 Z1149 7)⟩,Z2674,Z4231,(R (R Z5548 u56 56) u120 120)⟩,⟨Z1606,(R u126 (R u121 Z2997 121) 126),(R (R (R Z4949 u56 56) u90 90) u120 120),(R (R (R Z5706 u56 56) u100 100) u120 120)⟩⟩,⟨⟨⟨(R u76 Z479 76),(R Z6911 u70 70),(R u76 Z479 76),(R u76 Z479 76)⟩,Z2214,Z3452,(R Z5151 u84 84)⟩,⟨⟨Z879,Z7288,Z879,Z879⟩,(R Z2503 u80 80),Z3787,(R Z5345 u90 90)⟩,⟨(R u91 Z1369 91),(R u117 Z2761 117),(R (R Z4459 u56 56) u120 120),Z5602⟩,⟨(R u65 Z1700 65),(R (R Z3094 u28 28) u64 64),(R Z5000 u100 100),Z5742⟩⟩,⟨⟨⟨Z620,(R Z6970 u70 70),Z620,Z620⟩,(R (R Z2289 u100 100) u107 107),Z3566,(R Z5195 u90 90)⟩,⟨⟨Z1023,(R Z7484 u80 80),Z1023,Z1023⟩,(R Z2581 u34 34),Z3864,(R Z5376 u90 90)⟩,⟨(R Z1469 u30 30),(R u126 Z2816 126),(R Z4619 u107 107),(R (R Z5654 u100 100) u107 107)⟩,⟨(R (R (R (R Z1813 u67 67) u100 100) u103 103) u107 107),(R u126 Z3201 126),(R Z5023 u107 107),Z5778⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5822 u109 109),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,(R u7 Z1987 7),(R Z3263 u125 125),(R (R (R Z5070 u56 56) u84 84) u120 120)⟩,⟨⟨(R (R Z704 u70 70) u80 80),(R Z7058 u28 28),(R (R Z704 u70 70) u80 80),(R (R Z704 u70 70) u80 80)⟩,(R u126 Z2388 126),Z3672,(R Z5260 u109 109)⟩,⟨⟨(R (R Z1123 u70 70) u88 88),(R (R (R Z7692 u28 28) u88 88) u104 104),(R (R Z1123 u70 70) u88 88),(R (R Z1123 u70 70) u88 88)⟩,Z2644,Z4095,Z5515⟩,⟨Z1553,(R u121 Z2956 121),(R (R (R Z4918 u56 56) u84 84) u120 120),(R (R Z5681 u100 100) u109 109)⟩⟩,⟨⟨⟨(R u65 Z424 65),(R (R Z5860 u56 56) u120 120),(R u65 Z424 65),(R u65 Z424 65)⟩,(R Z2157 u34 34),Z3382,(R (R Z5128 u84 84) u100 100)⟩,⟨⟨(R u65 Z847 65),Z7156,(R u65 Z847 65),(R u65 Z847 65)⟩,(R (R (R Z2452 u79 79) u103 103) u107 107),Z3756,Z5301⟩,⟨⟨(R u57 Z1242 57),Z7828,(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2681,(R Z4275 u90 90),(R Z5560 u109 109)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R u57 Z3021 57),Z4973,Z5711⟩⟩,⟨⟨⟨(R Z515 u12 12),(R Z6926 u70 70),(R Z515 u12 12),(R Z515 u12 12)⟩,Z2245,Z3469,(R (R (R (R Z5162 u56 56) u84 84) u107 107) u120 120)⟩,⟨⟨(R (R Z913 u66 66) u84 84),Z7318,(R (R Z913 u66 66) u84 84),(R (R Z913 u66 66) u84 84)⟩,Z2507,Z3824,(R (R (R Z5354 u90 90) u100 100) u107 107)⟩,⟨(R u91 Z1381 91),(R (R u117 Z2769 117) u125 125),(R (R (R Z4503 u56 56) u100 100) u120 120),(R (R Z5614 u56 56) u120 120)⟩,⟨(R u98 Z1743 98),Z3118,(R Z5004 u109 109),(R Z5754 u107 107)⟩⟩,⟨⟨⟨(R (R (R Z651 u69 69) u79 79) u109 109),(R Z6980 u70 70),(R (R (R Z651 u69 69) u79 79) u109 109),(R (R (R Z651 u69 69) u79 79) u109 109)⟩,Z2318,Z3589,(R (R (R Z5205 u56 56) u90 90) u120 120)⟩,⟨⟨(R u117 Z1058 117),(R Z7524 u28 28),(R u117 Z1058 117),(R u117 Z1058 117)⟩,(R Z2586 u34 34),Z3874,(R (R Z5384 u90 90) u107 107)⟩,⟨Z1475,(R (R Z2848 u53 53) u56 56),(R (R (R Z4639 u56 56) u109 109) u120 120),(R (R (R Z5660 u56 56) u100 100) u120 120)⟩,⟨Z1824,(R u126 Z3205 126),(R Z5030 u109 109),(R (R Z5790 u107 107) u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),(R Z5802 u107 107),(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z1894 u53 53),(R u126 (R Z3210 u125 125) 126),Z5041⟩,⟨⟨Z663,(R (R Z6998 u28 28) u70 70),Z663,Z663⟩,(R u62 Z2351 62),Z3613,Z5233⟩,⟨⟨Z1079,(R Z7530 u28 28),Z1079,Z1079⟩,Z2608,Z3879,(R (R Z5395 u90 90) u109 109)⟩,⟨(R Z1496 u125 125),(R u57 Z2940 57),(R (R Z4683 u56 56) u120 120),(R Z5666 u100 100)⟩⟩,⟨⟨⟨(R Z269 u8 8),(R (R (R Z5836 u56 56) u109 109) u120 120),(R Z269 u8 8),(R Z269 u8 8)⟩,Z2041,(R u126 Z3303 126),(R (R (R Z5079 u84 84) u90 90) u107 107)⟩,⟨⟨(R u7 Z716 7),(R Z7073 u80 80),(R u7 Z716 7),(R u7 Z716 7)⟩,(R Z2396 u109 109),Z3713,(R Z5269 u109 109)⟩,⟨⟨(R (R Z1128 u70 70) u88 88),(R Z7751 u28 28),(R (R Z1128 u70 70) u88 88),(R (R Z1128 u70 70) u88 88)⟩,Z2660,(R (R (R Z4179 u56 56) u84 84) u120 120),(R Z5530 u100 100)⟩,⟨Z1563,(R (R u121 Z2964 121) u125 125),Z4931,(R Z5691 u100 100)⟩⟩,⟨⟨⟨Z446,(R (R Z5872 u56 56) u120 120),Z446,Z446⟩,(R u98 Z2167 98),Z3415,(R (R Z5140 u84 84) u109 109)⟩,⟨⟨(R u65 Z856 65),Z7170,(R u65 Z856 65),(R u65 Z856 65)⟩,Z2472,Z3763,(R Z5329 u90 90)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R (R Z2714 u84 84) u120 120),Z4383,Z5576⟩,⟨(R (R Z1658 u80 80) u88 88),(R u121 (R u91 Z3048 91) 121),Z4985,(R Z5726 u109 109)⟩⟩,⟨⟨⟨(R u76 (R u68 Z586 68) 76),(R (R Z6937 u70 70) u80 80),(R u76 (R u68 Z586 68) 76),(R u76 (R u68 Z586 68) 76)⟩,Z2254,Z3519,(R (R (R Z5175 u56 56) u84 84) u120 120)⟩,⟨⟨Z940,(R (R Z7446 u28 28) u80 80),Z940,Z940⟩,(R u121 (R u117 Z2544 117) 121),Z3854,(R Z5363 u90 90)⟩,⟨(R u91 Z1392 91),(R u62 Z2790 62),(R Z4555 u107 107),Z5632⟩,⟨(R (R u98 (R Z1761 u66 66) 98) u100 100),(R u62 (R u57 Z3125 57) 62),(R Z5012 u107 107),(R Z5762 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R Z5810 u107 107),(R u1 Z40 1),(R u1 Z40 1)⟩,Z1928,(R Z3233 u64 64),(R (R Z5054 u56 56) u120 120)⟩,⟨⟨(R Z678 u30 30),(R Z7020 u70 70),(R Z678 u30 30),(R Z678 u30 30)⟩,(R u62 Z2360 62),Z3618,(R (R Z5249 u100 100) u107 107)⟩,⟨⟨Z1092,(R Z7590 u28 28),Z1092,Z1092⟩,Z2623,Z3883,(R (R (R Z5405 u56 56) u90 90) u120 120)⟩,⟨(R u126 Z1530 126),(R u57 Z2944 57),(R Z4904 u84 84),(R (R (R Z5672 u100 100) u107 107) u109 109)⟩⟩,⟨⟨⟨(R (R u7 Z317 7) u8 8),Z5842,(R (R u7 Z317 7) u8 8),(R (R u7 Z317 7) u8 8)⟩,(R u57 Z2095 57),Z3323,(R (R Z5086 u84 84) u90 90)⟩,⟨⟨(R (R Z780 u8 8) u12 12),(R (R Z7118 u28 28) u88 88),(R (R Z780 u8 8) u12 12),(R (R Z780 u8 8) u12 12)⟩,Z2406,Z3719,(R (R (R Z5282 u56 56) u107 107) u120 120)⟩,⟨⟨(R u7 Z1139 7),(R (R Z7761 u28 28) u104 104),(R u7 Z1139 7),(R u7 Z1139 7)⟩,Z2666,Z4215,(R (R Z5539 u56 56) u120 120)⟩,⟨(R u91 Z1586 91),(R u62 (R u57 Z2972 57) 62),(R (R Z4944 u90 90) u109 109),(R (R (R Z5699 u56 56) u100 100) u120 120)⟩⟩,⟨⟨⟨(R u76 Z467 76),(R (R Z6891 u28 28) u70 70),(R u76 Z467 76),(R u76 Z467 76)⟩,Z2207,Z3427,(R (R Z5148 u84 84) u107 107)⟩,⟨⟨Z873,(R Z7250 u28 28),Z873,Z873⟩,(R Z2480 u64 64),Z3780,(R Z5341 u90 90)⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R (R Z2718 u84 84) u100 100) u120 120),(R Z4435 u107 107),(R (R (R Z5595 u56 56) u100 100) u120 120)⟩,⟨(R u98 (R u65 Z1694 65) 98),Z3071,(R (R Z4994 u100 100) u109 109),(R (R Z5735 u56 56) u120 120)⟩⟩,⟨⟨⟨Z599,(R Z6964 u70 70),Z599,Z599⟩,(R u76 Z2281 76),Z3546,(R (R (R Z5184 u56 56) u84 84) u120 120)⟩,⟨⟨Z971,(R (R Z7451 u28 28) u80 80),Z971,Z971⟩,(R u121 (R u117 Z2551 117) 121),Z3861,(R (R (R Z5370 u56 56) u90 90) u120 120)⟩,⟨(R u91 (R u76 Z1430 76) 91),(R u126 (R u117 Z2806 117) 126),(R (R Z4591 u107 107) u109 109),(R (R Z5644 u56 56) u120 120)⟩,⟨Z1767,(R u62 Z3182 62),(R (R Z5018 u56 56) u120 120),Z5772⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5817 u109 109),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R (R Z1974 u70 70) u104 104),(R Z3258 u125 125),(R (R Z5065 u84 84) u109 109)⟩,⟨⟨(R Z701 u80 80),(R Z7026 u70 70),(R Z701 u80 80),(R Z701 u80 80)⟩,(R u62 Z2367 62),Z3656,(R Z5256 u100 100)⟩,⟨⟨(R Z1101 u30 30),(R Z7595 u28 28),(R Z1101 u30 30),(R Z1101 u30 30)⟩,Z2637,Z4067,(R (R (R Z5415 u56 56) u90 90) u120 120)⟩,⟨(R u126 Z1542 126),(R u57 Z2948 57),(R (R Z4913 u84 84) u109 109),(R (R Z5678 u100 100) u107 107)⟩⟩,⟨⟨⟨(R u65 Z418 65),Z5852,(R u65 Z418 65),(R u65 Z418 65)⟩,(R (R Z2131 u107 107) u109 109),Z3372,(R Z5113 u84 84)⟩,⟨⟨(R u65 Z840 65),(R Z7134 u28 28),(R u65 Z840 65),(R u65 Z840 65)⟩,Z2413,Z3737,Z5292⟩,⟨⟨Z1193,(R Z7765 u28 28),Z1193,Z1193⟩,Z2675,(R (R Z4243 u56 56) u120 120),(R Z5553 u107 107)⟩,⟨Z1614,Z3018,Z4968,(R Z5707 u100 100)⟩⟩,⟨⟨⟨(R (R Z491 u66 66) u90 90),(R Z6920 u70 70),(R (R Z491 u66 66) u90 90),(R (R Z491 u66 66) u90 90)⟩,Z2242,Z3454,(R (R (R Z5154 u56 56) u84 84) u120 120)⟩,⟨⟨Z882,(R (R Z7297 u28 28) u80 80),Z882,Z882⟩,(R (R Z2504 u80 80) u104 104),Z3789,(R Z5346 u90 90)⟩,⟨(R u91 Z1372 91),(R u117 Z2764 117),Z4467,(R (R Z5605 u56 56) u120 120)⟩,⟨(R u65 Z1701 65),(R (R Z3097 u28 28) u64 64),(R Z5001 u100 100),(R (R Z5750 u56 56) u120 120)⟩⟩,⟨⟨⟨Z631,(R (R Z6972 u28 28) u70 70),Z631,Z631⟩,Z2308,Z3568,(R Z5197 u90 90)⟩,⟨⟨(R Z1046 u53 53),(R Z7491 u28 28),(R Z1046 u53 53),(R Z1046 u53 53)⟩,Z2582,Z3866,(R (R (R Z5379 u56 56) u90 90) u120 120)⟩,⟨(R Z1470 u30 30),(R u126 Z2818 126),(R Z4623 u109 109),(R (R Z5655 u100 100) u109 109)⟩,⟨(R (R (R Z1814 u67 67) u100 100) u103 103),(R u126 Z3202 126),(R (R (R Z5026 u56 56) u107 107) u120 120),(R (R Z5780 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R Z5825 u56 56) u109 109) u120 120),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,(R u7 Z1990 7),(R u126 Z3291 126),(R Z5071 u84 84)⟩,⟨⟨(R u7 Z707 7),Z7059,(R u7 Z707 7),(R u7 Z707 7)⟩,(R u126 Z2390 126),Z3707,Z5261⟩,⟨⟨(R Z1124 u88 88),(R (R Z7693 u28 28) u88 88),(R Z1124 u88 88),(R Z1124 u88 88)⟩,Z2645,Z4097,(R (R Z5518 u56 56) u120 120)⟩,⟨Z1555,(R u121 Z2957 121),(R Z4921 u90 90),(R (R (R (R Z5684 u56 56) u100 100) u109 109) u120 120)⟩⟩,⟨⟨⟨(R u65 Z428 65),(R (R Z5861 u56 56) u120 120),(R u65 Z428 65),(R u65 Z428 65)⟩,Z2159,Z3384,(R (R (R Z5129 u84 84) u100 100) u107 107)⟩,⟨⟨(R u65 Z849 65),Z7161,(R u65 Z849 65),(R u65 Z849 65)⟩,(R (R (R (R Z2453 u79 79) u103 103) u107 107) u109 109),Z3758,Z5302⟩,⟨⟨(R u57 Z1244 57),(R Z7843 u104 104),(R u57 Z1244 57),(R u57 Z1244 57)⟩,Z2682,(R (R Z4279 u90 90) u107 107),(R (R (R Z5563 u56 56) u109 109) u120 120)⟩,⟨(R (R Z1653 u80 80) u88 88),(R u57 Z3030 57),(R (R Z4976 u56 56) u120 120),(R (R Z5714 u56 56) u120 120)⟩⟩,⟨⟨⟨(R Z519 u27 27),(R Z6928 u70 70),(R Z519 u27 27),(R Z519 u27 27)⟩,Z2247,Z3470,(R (R Z5165 u84 84) u109 109)⟩,⟨⟨(R (R (R Z914 u66 66) u84 84) u90 90),(R Z7359 u28 28),(R (R (R Z914 u66 66) u84 84) u90 90),(R (R (R Z914 u66 66) u84 84) u90 90)⟩,(R u57 Z2509 57),Z3830,(R (R (R Z5355 u90 90) u100 100) u109 109)⟩,⟨(R u91 Z1388 91),(R (R u117 Z2770 117) u125 125),Z4515,Z5616⟩,⟨(R u98 Z1744 98),Z3119,Z5005,(R Z5755 u107 107)⟩⟩,⟨⟨⟨Z652,(R (R (R Z6982 u28 28) u70 70) u88 88),Z652,Z652⟩,Z2319,Z3591,(R Z5206 u90 90)⟩,⟨⟨(R u117 Z1067 117),(R (R Z7526 u28 28) u104 104),(R u117 Z1067 117),(R u117 Z1067 117)⟩,(R u98 Z2589 98),Z3875,(R (R (R (R Z5387 u56 56) u90 90) u107 107) u120 120)⟩,⟨Z1485,(R u117 Z2862 117),(R Z4647 u109 109),(R Z5662 u100 100)⟩,⟨Z1826,(R u126 Z3206 126),(R (R (R Z5033 u56 56) u109 109) u120 120),(R (R (R (R Z5793 u56 56) u107 107) u109 109) u120 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19592 ok19592)
