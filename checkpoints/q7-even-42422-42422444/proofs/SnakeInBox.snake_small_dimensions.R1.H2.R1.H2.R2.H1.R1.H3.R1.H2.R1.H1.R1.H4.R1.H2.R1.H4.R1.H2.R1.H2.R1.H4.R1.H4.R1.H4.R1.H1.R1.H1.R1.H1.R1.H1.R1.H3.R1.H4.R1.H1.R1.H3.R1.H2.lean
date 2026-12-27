import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1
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
private def s28728 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 102263641866298) (lf 7305766428382346068006) (lf 90117)) (node (lf 55528357437477) (lf 1035922479141011500) (lf 55528357437477) (lf 55528357437477)) (node (lf 1477229061188665412) (lf 1103469879702585366) (lf 1477229061188665412) (lf 1477229061188665412)) (node (lf 3318163) (lf 1044943974596919308) (lf 3318163) (lf 3318163))) (node (node (lf 79791760605864921497911300) (lf 8412490002516081475612) (lf 972886383511928902) (lf 79791760605864921497911300)) (node (lf 103365905588364) (lf 837769591081353270) (lf 103365905588364) (lf 103365905588364)) (node (lf 53332287348821) (lf 6124949611188743929864) (lf 53332287348821) (lf 53332287348821)) (node (lf 3244331) (lf 7969903248337021779988) (lf 3244331) (lf 3244331))) (node (node (lf 14295408773) (lf 125354795368476) (lf 14295408773) (lf 14295408773)) (node (lf 135802102669479) (lf 126456320278586) (lf 135802102669479) (lf 135802102669479)) (node (lf 128108474179749) (lf 7969732104954111623176) (lf 128108474179749) (lf 128108474179749)) (node (lf 3473749) (lf 8191327228716233981974) (lf 3473749) (lf 3473749))) (node (node (lf 10478164980977407000588) (lf 704552) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 175926222913568) (lf 125358553464916) (lf 175926222913568) (lf 175926222913568)) (node (lf 1007715) (lf 7453151215494289850380) (lf 1007715) (lf 1007715)) (node (lf 85770967089180) (lf 7969849211738563002400) (lf 85770967089180) (lf 85770967089180)))) (node (node (node (lf 1335429) (lf 589835) (lf 1044953871946547238) (lf 1335429)) (node (lf 30239321546787) (lf 954863182198259764) (lf 30239321546787) (lf 30239321546787)) (node (lf 1613965) (lf 134705744920602) (lf 1613965) (lf 1613965)) (node (lf 3293453) (lf 720657307058569236) (lf 3293453) (lf 3293453))) (node (node (lf 10537246853) (lf 6863008536317934354460) (lf 1044943977952362558) (lf 10537246853)) (node (lf 16040468655) (lf 1053942375476953142) (lf 16040468655) (lf 16040468655)) (node (lf 14967005339) (lf 6493920521460625080328) (lf 14967005339) (lf 14967005339)) (node (lf 3506485) (lf 7969714098252183502870) (lf 3506485) (lf 3506485))) (node (node (lf 10134659209) (lf 11543085096) (lf 10134659209) (lf 10134659209)) (node (lf 136902151184567) (lf 1035933474257289280) (lf 136902151184567) (lf 136902151184567)) (node (lf 131407277777095) (lf 909801896485928968) (lf 131407277777095) (lf 131407277777095)) (node (lf 3375461) (lf 828753601236353050) (lf 3375461) (lf 3375461))) (node (node (lf 2214846491) (lf 837764092583641132) (lf 2214846491) (lf 2214846491)) (node (lf 5033730115) (lf 1035953265466703968) (lf 5033730115) (lf 5033730115)) (node (lf 1728691) (lf 7305604284502109274124) (lf 1728691) (lf 1728691)) (node (lf 100064618266664) (lf 1044926384021225508) (lf 100064618266664) (lf 100064618266664)))) (node (node (node (lf 4630585349) (lf 136348502524000) (lf 882806693846089776) (lf 4630585349)) (node (lf 8486322024707295297670) (lf 1026926274868150324) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14295916739) (lf 134705745002532) (lf 14295916739) (lf 14295916739)) (node (lf 3293463) (lf 8781397857995132813332) (lf 3293463) (lf 3293463))) (node (node (lf 1140957193) (lf 864776895194464284) (lf 8781623065464292442182) (lf 1140957193)) (node (lf 12953460909) (lf 1116992771199860790) (lf 12953460909) (lf 12953460909)) (node (lf 53332690018337) (lf 7305586267904576503816) (lf 53332690018337) (lf 53332690018337)) (node (lf 3375425) (lf 1044926383081701398) (lf 3375425) (lf 3375425))) (node (node (lf 14563942537) (lf 1035927976698888232) (lf 14563942537) (lf 14563942537)) (node (lf 12953559227) (lf 1053958868151468104) (lf 12953559227) (lf 12953559227)) (node (lf 136355080093924) (lf 127555697967112) (lf 136355080093924) (lf 136355080093924)) (node (lf 3309935) (lf 6493992592248802672672) (lf 3309935) (lf 3309935))) (node (node (lf 14966579355) (lf 8412535047308448284716) (lf 14966579355) (lf 14966579355)) (node (lf 55531042021443) (lf 1103463281693196296) (lf 55531042021443) (lf 55531042021443)) (node (lf 16712130743) (lf 1044925282898968588) (lf 16712130743) (lf 16712130743)) (node (lf 864785690750451719) (lf 999900283352629284) (lf 864785690750451719) (lf 864785690750451719)))) (node (node (node (lf 13221798021) (lf 864776894657396764) (lf 7969903263730184568880) (lf 13221798021)) (node (lf 26941055082509) (lf 6443155508) (lf 26941055082509) (lf 26941055082509)) (node (lf 119311307415701) (lf 16443572408) (lf 119311307415701) (lf 119311307415701)) (node (lf 3277089) (lf 909828289731313684) (lf 3277089) (lf 3277089))) (node (node (lf 10403111059) (lf 8486457122796149047324) (lf 10403111059) (lf 10403111059)) (node (lf 11363716796102272647188) (lf 8412670162993851039802) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 15369789603) (lf 828750301493461000) (lf 15369789603) (lf 15369789603)) (node (lf 3293511) (lf 127555698081814) (lf 3293511) (lf 3293511))) (node (node (lf 10537361555) (lf 1116998268757737512) (lf 10537361555) (lf 10537361555)) (node (lf 106115691405471) (lf 15704342600) (lf 106115691405471) (lf 106115691405471)) (node (lf 1648378493627121710) (lf 8781559980984648679432) (lf 1648378493627121710) (lf 1648378493627121710)) (node (lf 3375485) (lf 972865486348173344) (lf 3375485) (lf 3375485))) (node (node (lf 2617548835) (lf 8633941012189639344172) (lf 2617548835) (lf 2617548835)) (node (lf 47834058006599) (lf 134702523580428) (lf 47834058006599) (lf 47834058006599)) (node (lf 1007723) (lf 7305703363693911605260) (lf 1007723) (lf 1007723)) (node (lf 125353386082356) (lf 1044957170347261988) (lf 125353386082356) (lf 125353386082356))))) (node (node (node (node (lf 155655) (lf 105562176667712) (lf 7969876236634862157862) (lf 155655)) (node (lf 55528894275589) (lf 1053936877919010860) (lf 55528894275589) (lf 55528894275589)) (node (lf 1477229061188648968) (lf 134702523662358) (lf 1477229061188648968) (lf 1477229061188648968)) (node (lf 3547567) (lf 6124994653782087483412) (lf 3547567) (lf 3547567))) (node (node (lf 106507) (lf 94568469331996) (lf 972888582535184458) (lf 106507)) (node (lf 3288719403) (lf 102266795671606) (lf 3288719403) (lf 3288719403)) (node (lf 66526963769431) (lf 7231754255613330292744) (lf 66526963769431) (lf 66526963769431)) (node (lf 3391789) (lf 8781623037976501747732) (lf 3391789) (lf 3391789))) (node (node (lf 47832446984211) (lf 136349911810076) (lf 47832446984211) (lf 47832446984211)) (node (lf 100617327796375) (lf 105558888218688) (lf 100617327796375) (lf 100617327796375)) (node (lf 1099005867796758692) (lf 828753600028393480) (lf 1099005867796758692) (lf 1099005867796758692)) (node (lf 3424599) (lf 1071984264730230806) (lf 3424599) (lf 3424599))) (node (node (lf 86322065875085) (lf 136347495694376) (lf 86322065875085) (lf 86322065875085)) (node (lf 106115691389089) (lf 136353669906516) (lf 106115691389089) (lf 106115691389089)) (node (lf 811059) (lf 8781316788803793485836) (lf 811059) (lf 811059)) (node (lf 954848888546885643) (lf 1044942876427452448) (lf 954848888546885643) (lf 954848888546885643)))) (node (node (node (lf 1597575) (lf 1035944471588290644) (lf 891809487940616234) (lf 1597575)) (node (lf 88858040197222780681601030) (lf 1116992771199516724) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 7449731147) (lf 134702523744288) (lf 7449731147) (lf 7449731147)) (node (lf 3260687) (lf 7453205263087864905748) (lf 3260687) (lf 3260687))) (node (node (lf 253969) (lf 819740899860201500) (lf 1044957172092092478) (lf 253969)) (node (lf 1071961176731410598) (lf 954863183003811894) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 14899888282) (lf 7969660047360073564168) (lf 14899888282) (lf 14899888282)) (node (lf 3424567) (lf 6493992586751244533782) (lf 3424567) (lf 3424567))) (node (node (lf 12416458903) (lf 116553870114856) (lf 12416458903) (lf 12416458903)) (node (lf 1531963) (lf 1035933474257371200) (lf 1531963) (lf 1531963)) (node (lf 128108608413863) (lf 7231916385199915925512) (lf 128108608413863) (lf 128108608413863)) (node (lf 3506533) (lf 7231916395095520575514) (lf 3506533) (lf 3506533))) (node (node (lf 2080595991) (lf 94563771777068) (lf 2080595991) (lf 2080595991)) (node (lf 6644359235) (lf 1117019159478976608) (lf 6644359235) (lf 6644359235)) (node (lf 958549) (lf 6493974566855176880140) (lf 958549) (lf 958549)) (node (lf 9060401192) (lf 891802890870800420) (lf 9060401192) (lf 9060401192)))) (node (node (node (lf 2483200005) (lf 1117018060974129252) (lf 1071957878195994672) (lf 2483200005)) (node (lf 26940786647049) (lf 116553870278708) (lf 26940786647049) (lf 26940786647049)) (node (lf 1744981) (lf 101166210834470) (lf 1744981) (lf 1744981)) (node (lf 3244315) (lf 882786895388819476) (lf 3244315) (lf 3244315))) (node (node (lf 3288473609) (lf 8412580074508629049372) (lf 1044957173836922968) (lf 3288473609)) (node (lf 3959857203) (lf 126456051843126) (lf 3959857203) (lf 3959857203)) (node (lf 1585320401457348640) (lf 1044917586049024008) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3506497) (lf 891795194289405974) (lf 3506497) (lf 3506497))) (node (node (lf 972865490509791368) (lf 864793387331960872) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 12953559197) (lf 125351037157448) (lf 12953559197) (lf 12953559197)) (node (lf 109412288176133265261609034) (lf 7453340364479616499720) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3391859) (lf 7969732118148251156512) (lf 3391859) (lf 3391859))) (node (node (lf 1318945) (lf 100067101294636) (lf 1318945) (lf 1318945)) (node (lf 11953940565910645915652) (lf 134702523547656) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1693419988264583256) (lf 7231871351402665394188) (lf 1693419988264583256) (lf 1693419988264583256)) (node (lf 94563771711499) (lf 7305766427282834440228) (lf 94563771711499) (lf 94563771711499)))) (node (node (node (lf 188423) (lf 1026906483658653724) (lf 1044957171152568368) (lf 188423)) (node (lf 11068262641749675245580) (lf 125351037239348) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 1098995421161226388) (lf 1103500669115629636) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3227941) (lf 7305766418486741418004) (lf 3227941) (lf 3227941))) (node (node (lf 14161240211) (lf 1026906483659030556) (lf 14161240211) (lf 14161240211)) (node (lf 30239992635415) (lf 116560715481146) (lf 30239992635415) (lf 30239992635415)) (node (lf 15772442819) (lf 7453205256490795139080) (lf 15772442819) (lf 15772442819)) (node (lf 3457353) (lf 8191210135125922136086) (lf 3457353) (lf 3457353))) (node (node (lf 12550627475) (lf 136347495497768) (lf 12550627475) (lf 12550627475)) (node (lf 105015911309471) (lf 1035944469373567060) (lf 105015911309471) (lf 105015911309471)) (node (lf 16040943791) (lf 1044957168468213768) (lf 16040943791) (lf 16040943791)) (node (lf 3473789) (lf 7305703374689027883040) (lf 3473789) (lf 3473789))) (node (node (lf 87650737709102135901454371) (lf 1053936877918814252) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 98531217785703672605851654) (lf 1103464382010146836) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 893021) (lf 891813890684928012) (lf 893021) (lf 893021)) (node (lf 1105972) (lf 828759099599880230) (lf 1105972) (lf 1105972))))) (node (node (node (node (lf 548875) (lf 116557292929096) (lf 7969885243834116915238) (lf 548875)) (node (lf 125905692565667) (lf 8634103141776224976940) (lf 125905692565667) (lf 125905692565667)) (node (lf 1486246156383641610) (lf 1103500666028621846) (lf 1486246156383641610) (lf 1486246156383641610)) (node (lf 3227913) (lf 7453160227091591118868) (lf 3227913) (lf 3227913))) (node (node (lf 1155211) (lf 85766739230748) (lf 1071975470918910040) (lf 1155211)) (node (lf 3154468903) (lf 864791190456238134) (lf 3154468903) (lf 3154468903)) (node (lf 66526426865737) (lf 8190984947447971807240) (lf 66526426865737) (lf 66526426865737)) (node (lf 3178801) (lf 7010456384819777716246) (lf 3178801) (lf 3178801))) (node (node (lf 10256777044239291965446) (lf 94562832187432) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 135801968320663) (lf 12885491776) (lf 135801968320663) (lf 135801968320663)) (node (lf 61029808136231) (lf 7969741112153366380552) (lf 61029808136231) (lf 61029808136231)) (node (lf 3178845) (lf 7231844337501482516506) (lf 3178845) (lf 3178845))) (node (node (lf 103914654638221) (lf 1117018059967332392) (lf 103914654638221) (lf 103914654638221)) (node (lf 106115288670369) (lf 786518) (lf 106115288670369) (lf 106115288670369)) (node (lf 2007267) (lf 7305586270103599759372) (lf 2007267) (lf 2007267)) (node (lf 1035913685262712860) (lf 1044953871543894048) (lf 1035913685262712860) (lf 1035913685262712860)))) (node (node (node (lf 1335443) (lf 9060483158) (lf 15570763818) (lf 1335443)) (node (lf 100617059360931) (lf 102260353220660) (lf 100617059360931) (lf 100617059360931)) (node (lf 1728595) (lf 134705744969760) (lf 1728595) (lf 1728595)) (node (lf 3195157) (lf 1044925283435839508) (lf 3195157) (lf 3195157))) (node (node (lf 647215) (lf 8633895967397272535068) (lf 1044946177378304068) (lf 647215)) (node (lf 35737416605737) (lf 9150539923744552026166) (lf 35737416605737) (lf 35737416605737)) (node (lf 6510321693) (lf 5682272789415183171592) (lf 6510321693) (lf 6510321693)) (node (lf 3440955) (lf 7969732112650693017622) (lf 3440955) (lf 3440955))) (node (node (lf 14564139159) (lf 136347495333928) (lf 14564139159) (lf 14564139159)) (node (lf 11585104749883086422042) (lf 8486529200181396406336) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 8781695141208057757862) (lf 1044931879700398088) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3457383) (lf 7969849208440028119066) (lf 3457383) (lf 3457383))) (node (node (lf 6375596055) (lf 1116987273641361452) (lf 6375596055) (lf 6375596055)) (node (lf 15235326147) (lf 16643981408) (lf 15235326147) (lf 15235326147)) (node (lf 2007253) (lf 7453205258689818394636) (lf 2007253) (lf 2007253)) (node (lf 126452897726504) (lf 7231916400593078714404) (lf 126452897726504) (lf 126452897726504)))) (node (node (node (lf 10000343173) (lf 15435874315) (lf 7453367408067613327408) (lf 10000343173)) (node (lf 58827831877675) (lf 136347495497780) (lf 58827831877675) (lf 58827831877675)) (node (lf 51132995510293) (lf 972868787232243750) (lf 51132995510293) (lf 51132995510293)) (node (lf 3375389) (lf 7231916391796985692180) (lf 3375389) (lf 3375389))) (node (node (lf 1812111379) (lf 105563585773596) (lf 1812111379) (lf 1812111379)) (node (lf 12550856883) (lf 864793387868880954) (lf 12550856883) (lf 12550856883)) (node (lf 6913040483) (lf 828747002958528520) (lf 6913040483) (lf 6913040483)) (node (lf 3195205) (lf 7305703369191469744150) (lf 3195205) (lf 3195205))) (node (node (lf 972878685320413320) (lf 1026922976333217832) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 35738356244535) (lf 126450683084872) (lf 35738356244535) (lf 35738356244535)) (node (lf 15973834978) (lf 7305793433487435923464) (lf 15973834978) (lf 15973834978)) (node (lf 3408249) (lf 6494001599448057430048) (lf 3408249) (lf 3408249))) (node (node (lf 53330676293649) (lf 8633913990591875072044) (lf 53330676293649) (lf 53330676293649)) (node (lf 15369674949) (lf 972852294155173896) (lf 15369674949) (lf 15369674949)) (node (lf 136905775456473) (lf 8781397853597086302220) (lf 136905775456473) (lf 136905775456473)) (node (lf 1053936879865249836) (lf 7453376408669798318116) (lf 1053936879865249836) (lf 1053936879865249836)))) (node (node (node (lf 1237127) (lf 774704901304713244) (lf 972881985465417790) (lf 1237127)) (node (lf 11068532857727317475340) (lf 1035953265466703924) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 48934106488855) (lf 134705745313866) (lf 48934106488855) (lf 48934106488855)) (node (lf 3260711) (lf 7453367392674450538516) (lf 3260711) (lf 3260711))) (node (node (lf 46732801187861) (lf 10469687324) (lf 46732801187861) (lf 46732801187861)) (node (lf 11437512784544503578646) (lf 1026922976333529146) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 55531981545509) (lf 8781370829800298774536) (lf 55531981545509) (lf 55531981545509)) (node (lf 3244363) (lf 1044942875756363798) (lf 3244363) (lf 3244363))) (node (node (lf 18143888236557) (lf 1026937269984591912) (lf 18143888236557) (lf 18143888236557)) (node (lf 864796144299262110) (lf 1026937269984690260) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 16040927409) (lf 6051198665889813790732) (lf 16040927409) (lf 16040927409)) (node (lf 85771235328007) (lf 882806692772347936) (lf 85771235328007) (lf 85771235328007))) (node (node (lf 12013854883) (lf 954857685445673004) (lf 12013854883) (lf 12013854883)) (node (lf 13356253318) (lf 1103473178103300116) (lf 13356253318) (lf 13356253318)) (node (lf 3162371) (lf 1071957875780075532) (lf 3162371) (lf 3162371)) (node (lf 954863185621057590) (lf 855785095410728998) (lf 954863185621057590) (lf 954863185621057590))))) (node (node (node (node (lf 77978150488493595035746308) (lf 125353386082376) (lf 7969903258232626429990) (lf 77978150488493595035746308)) (node (lf 1026915284114751620) (lf 128654404042796) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1925323) (lf 1103469879971020826) (lf 1925323) (lf 1925323)) (node (lf 3178765) (lf 7231817312605183361044) (lf 3178765) (lf 3178765))) (node (node (lf 80999653353768227677749252) (lf 1026906483658752028) (lf 7305793463174249873470) (lf 80999653353768227677749252)) (node (lf 7449468967) (lf 105565330604086) (lf 7449468967) (lf 7449468967)) (node (lf 12691900407449987498056) (lf 5682263782215928414216) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 3375413) (lf 6125039690877872898070) (lf 3375413) (lf 3375413))) (node (node (lf 12282224791) (lf 1026915279751708712) (lf 12282224791) (lf 12282224791)) (node (lf 9076626847213796245654) (lf 8486457142587358347328) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 131407277777123) (lf 792708304429465608) (lf 131407277777123) (lf 131407277777123)) (node (lf 3440993) (lf 6493992588950267789338) (lf 3440993) (lf 3440993))) (node (node (lf 846764701413228684) (lf 1117021358502264872) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 869299194036617376) (lf 1053968763756265558) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 2023635) (lf 6051225687487578062860) (lf 2023635) (lf 2023635)) (node (lf 94567060045864) (lf 6494001601647080685604) (lf 94567060045864) (lf 94567060045864)))) (node (node (node (lf 1089541) (lf 704523) (lf 972886377069330474) (lf 1089541)) (node (lf 819750800901554310) (lf 105557948629044) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 5839151171) (lf 101166076616740) (lf 5839151171) (lf 5839151171)) (node (lf 3162391) (lf 7231871355800711905300) (lf 3162391) (lf 3162391))) (node (node (lf 1302663) (lf 8412553052910864777244) (lf 1071984267817238596) (lf 1302663)) (node (lf 11215908654132681342992) (lf 1116992771199778870) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 53332690001999) (lf 675614713715015688) (lf 53332690001999) (lf 53332690001999)) (node (lf 3244351) (lf 7231871356900223533078) (lf 3244351) (lf 3244351))) (node (node (lf 12416360585) (lf 954863182198259752) (lf 12416360585) (lf 12416360585)) (node (lf 855787295844221082) (lf 128655746220096) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 15638257893) (lf 891813890416492552) (lf 15638257893) (lf 15638257893)) (node (lf 3457387) (lf 7969885237237047148570) (lf 3457387) (lf 3457387))) (node (node (lf 12819112095) (lf 819749695013699628) (lf 12819112095) (lf 12819112095)) (node (lf 8338874188302428700867) (lf 128658296356966) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 7986798679) (lf 6493992581253686394892) (lf 7986798679) (lf 7986798679)) (node (lf 327691) (lf 882806693040783396) (lf 327691) (lf 327691)))) (node (node (node (lf 11074117765) (lf 774704900767809564) (lf 7453376415266868084784) (lf 11074117765)) (node (lf 26941055131685) (lf 1026937269984591924) (lf 26941055131685) (lf 26941055131685)) (node (lf 102762974726248130400518164) (lf 1103489672657010736) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 3522845) (lf 1044931880505704468) (lf 3522845) (lf 3522845))) (node (node (lf 10134659219) (lf 1116978477548503068) (lf 10134659219) (lf 10134659219)) (node (lf 12550824083) (lf 954865381221662778) (lf 12550824083) (lf 12550824083)) (node (lf 7181492323) (lf 6051252706886319079432) (lf 7181492323) (lf 7181492323)) (node (lf 3162439) (lf 891813891356016662) (lf 3162439) (lf 3162439))) (node (node (lf 10404224882845061103626) (lf 954868679756480552) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 11732417495893935505438) (lf 1117018059967332424) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 7315742765) (lf 8191246156226359771144) (lf 7315742765) (lf 7315742765)) (node (lf 3506553) (lf 7969741125347505913888) (lf 3506553) (lf 3506553))) (node (node (lf 12953329823) (lf 864785692227010604) (lf 12953329823) (lf 12953329823)) (node (lf 1026937276495052932) (lf 1103512759717183496) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1121531563521933528) (lf 127552744407052) (lf 1121531563521933528) (lf 1121531563521933528)) (node (lf 9060286516) (lf 7969903257133114802212) (lf 9060286516) (lf 9060286516)))) (node (node (node (lf 40134925950981) (lf 774704902646890524) (lf 999906881764573252) (lf 40134925950981)) (node (lf 103915728511117) (lf 1117021358502264884) (lf 103915728511117) (lf 103915728511117)) (node (lf 103367511432038939215151174) (lf 5534653800828964536328) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3457321) (lf 7969885233938512265236) (lf 3457321) (lf 3457321))) (node (node (lf 10537312403) (lf 10469769244) (lf 10537312403) (lf 10537312403)) (node (lf 105015777091751) (lf 12483035194) (lf 105015777091751) (lf 105015777091751)) (node (lf 13134604253569890156580) (lf 828752500516749320) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3277139) (lf 8191246163922941165590) (lf 3277139) (lf 3277139))) (node (node (lf 51129505521685) (lf 14227767336) (lf 51129505521685) (lf 51129505521685)) (node (lf 35738356162593) (lf 14227865684) (lf 35738356162593) (lf 35738356162593)) (node (lf 1007735) (lf 828743704692031500) (lf 1007735) (lf 1007735)) (node (lf 136348502523915) (lf 999900283084193824) (lf 136348502523915) (lf 136348502523915))) (node (node (lf 29139809902627) (lf 9150539918246993887276) (lf 29139809902627) (lf 29139809902627)) (node (lf 48933166964805) (lf 1103489670777962516) (lf 48933166964805) (lf 48933166964805)) (node (lf 3227907) (lf 7305793435686459179020) (lf 3227907) (lf 3227907)) (node (lf 1035927978913873974) (lf 972878685722574886) (lf 1035927978913873974) (lf 1035927978913873974)))))) (node (node (node (node (node (lf 155653) (lf 12482723851) (lf 1044939578295173158) (lf 155653)) (node (lf 55528894308389) (lf 11543429164) (lf 55528894308389) (lf 55528894308389)) (node (lf 1477220814650114056) (lf 1103472078725873686) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 3326211) (lf 1044953870201716748) (lf 3326211) (lf 3326211))) (node (node (lf 9740205152082650513412) (lf 8486276978811053899804) (lf 999907981276201030) (lf 9740205152082650513412)) (node (lf 103365704188044) (lf 837769592691966006) (lf 103365704188044) (lf 103365704188044)) (node (lf 48934106603593) (lf 630578717441228808) (lf 48934106603593) (lf 48934106603593)) (node (lf 3309867) (lf 1044946174157078548) (lf 3309867) (lf 3309867))) (node (node (lf 117108525670533) (lf 8634112140179386712092) (lf 117108525670533) (lf 117108525670533)) (node (lf 135802102669463) (lf 128655343566906) (lf 135802102669463) (lf 135802102669463)) (node (lf 1099005867797004484) (lf 1044925282630533128) (lf 1099005867797004484) (lf 1099005867797004484)) (node (lf 3490133) (lf 1044953870872805398) (lf 3490133) (lf 3490133))) (node (node (lf 10478164982626875768844) (lf 125351037239336) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 106115691421881) (lf 126458065109076) (lf 106115691421881) (lf 106115691421881)) (node (lf 1007699) (lf 7969660049559096819724) (lf 1007699) (lf 1007699)) (node (lf 85765396856843) (lf 1044939577892519968) (lf 85765396856843) (lf 85765396856843)))) (node (node (node (lf 1597573) (lf 1138760) (lf 8781623047872106397734) (lf 1597573)) (node (lf 30239724216359) (lf 100061329932340) (lf 30239724216359) (lf 30239724216359)) (node (lf 13557596300) (lf 1103472079396962336) (lf 13557596300) (lf 13557596300)) (node (lf 3162383) (lf 828750302298767380) (lf 3162383) (lf 3162383))) (node (node (lf 11610988677) (lf 7084369465202851627036) (lf 1044946176975650878) (lf 11610988677)) (node (lf 12819226791) (lf 1116992771199664182) (lf 12819226791) (lf 12819226791)) (node (lf 14966939803) (lf 828743704423596040) (lf 14966939803) (lf 14966939803)) (node (lf 3522869) (lf 1044923084546768918) (lf 3522869) (lf 3522869))) (node (node (lf 12416376981) (lf 100059182432296) (lf 12416376981) (lf 12416376981)) (node (lf 16711622839) (lf 1053947873035206720) (lf 16711622839) (lf 16711622839)) (node (lf 131407277777063) (lf 972852292208640008) (lf 131407277777063) (lf 131407277777063)) (node (lf 3391845) (lf 7231871359099246788634) (lf 3391845) (lf 3391845))) (node (node (lf 2214846487) (lf 864785690750517292) (lf 2214846487) (lf 2214846487)) (node (lf 5570601027) (lf 1053967664244621408) (lf 5570601027) (lf 5570601027)) (node (lf 1108019663920054450) (lf 7969687071156861091852) (lf 1108019663920054450) (lf 1108019663920054450)) (node (lf 102263909990440) (lf 792723697592254500) (lf 102263909990440) (lf 102263909990440)))) (node (node (node (lf 1409392645) (lf 1106016) (lf 891813893100847152) (lf 1409392645)) (node (lf 26940786663461) (lf 1035933474257109044) (lf 26940786663461) (lf 26940786663461)) (node (lf 14295916691) (lf 127554355683364) (lf 14295916691) (lf 14295916691)) (node (lf 3326231) (lf 792714901499232276) (lf 3326231) (lf 3326231))) (node (node (lf 2214731789) (lf 7822284264148849655836) (lf 1044957172628963398) (lf 2214731789)) (node (lf 105564995961004) (lf 12214599734) (lf 105564995961004) (lf 105564995961004)) (node (lf 53332555800609) (lf 7453160220494521352200) (lf 53332555800609) (lf 53332555800609)) (node (lf 3408193) (lf 8781397859094644441110) (lf 3408193) (lf 3408193))) (node (node (lf 14564139169) (lf 1053942375476805672) (lf 14564139169) (lf 14564139169)) (node (lf 12685107373) (lf 1117009263874179144) (lf 12685107373) (lf 12685107373)) (node (lf 1925227) (lf 1071957875511640072) (lf 1925227) (lf 1925227)) (node (lf 3342703) (lf 828752502127362080) (lf 3342703) (lf 3342703))) (node (node (lf 12819095703) (lf 8486322023603420708908) (lf 12819095703) (lf 12819095703)) (node (lf 55531042054213) (lf 1103464381204840456) (lf 55531042054213) (lf 55531042054213)) (node (lf 16577781943) (lf 8781388846397831544844) (lf 16577781943) (lf 16577781943)) (node (lf 864785695515344940) (lf 127555698196516) (lf 864785695515344940) (lf 864785695515344940)))) (node (node (node (lf 7231862348606289805445) (lf 954848888546983964) (lf 8191327243009885143088) (lf 7231862348606289805445)) (node (lf 59926672416805) (lf 125351037157428) (lf 59926672416805) (lf 59926672416805)) (node (lf 1098997070630109380) (lf 1103500668712976446) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 3359011) (lf 972878684514615316) (lf 3359011) (lf 3359011))) (node (node (lf 12013723795) (lf 8634031075386093895708) (lf 12013723795) (lf 12013723795)) (node (lf 1387172460461588500) (lf 8486457139288823463994) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 15772475619) (lf 7010483398720960593928) (lf 15772475619) (lf 15772475619)) (node (lf 3342663) (lf 1071957876451164182) (lf 3342663) (lf 3342663))) (node (node (lf 12550643867) (lf 12885426216) (lf 12550643867) (lf 12550643867)) (node (lf 106115691372719) (lf 16643981384) (lf 106115691372719) (lf 106115691372719)) (node (lf 1648378493358686254) (lf 8191327221019652587528) (lf 1648378493358686254) (lf 1648378493358686254)) (node (lf 3391869) (lf 127554086584352) (lf 3391869) (lf 3391869))) (node (node (lf 2885984291) (lf 105564659515436) (lf 2885984291) (lf 2885984291)) (node (lf 56630151028807) (lf 1103490769752735756) (lf 56630151028807) (lf 56630151028807)) (node (lf 1007675) (lf 7969786150348663422988) (lf 1007675) (lf 1007675)) (node (lf 125351036878859) (lf 101166210170918) (lf 125351036878859) (lf 125351036878859))))) (node (node (node (node (lf 548871) (lf 1035933476472012864) (lf 1044942876830105638) (lf 548871)) (node (lf 88255274378863047984037892) (lf 1116987273641721900) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1663051) (lf 1103486372377247766) (lf 1663051) (lf 1663051)) (node (lf 3383707) (lf 675621310784782356) (lf 3383707) (lf 3383707))) (node (node (lf 221195) (lf 819740897712701468) (lf 127556906319946) (lf 221195)) (node (lf 3288719399) (lf 864791188845625398) (lf 3288719399) (lf 3288719399)) (node (lf 66526426882121) (lf 7305541231908302716936) (lf 66526426882121) (lf 66526426882121)) (node (lf 3457325) (lf 1044957169273520148) (lf 3457325) (lf 3457325))) (node (node (lf 10256632915856606773254) (lf 819749693805658152) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 105015642742935) (lf 105559559307328) (lf 105015642742935) (lf 105015642742935)) (node (lf 1892455) (lf 7231871349203642138632) (lf 1892455) (lf 1892455)) (node (lf 3178841) (lf 6051252716781923729434) (lf 3178841) (lf 3178841))) (node (node (lf 103914386186389) (lf 786472) (lf 103914386186389) (lf 103914386186389)) (node (lf 106115691323553) (lf 125351037239382) (lf 106115691323553) (lf 106115691323553)) (node (lf 679987) (lf 5903633720499123699724) (lf 679987) (lf 679987)) (node (lf 85770967367708) (lf 8781532972581023940640) (lf 85770967367708) (lf 85770967367708)))) (node (node (node (lf 1204363) (lf 1117009264881107028) (lf 972874282441244714) (lf 1204363)) (node (lf 88859811084653856798556166) (lf 12214255668) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 6375989319) (lf 1103486373048336416) (lf 6375989319) (lf 6375989319)) (node (lf 3293455) (lf 7969714097152671875092) (lf 3293455) (lf 3293455))) (node (node (lf 647185) (lf 819740900531290140) (lf 1071984267414585406) (lf 647185)) (node (lf 1450033) (lf 8412670160794827784246) (lf 1450033) (lf 1450033)) (node (lf 14899822746) (lf 8191020976244990836744) (lf 14899822746) (lf 14899822746)) (node (lf 3522871) (lf 828752501456273430) (lf 3522871) (lf 3522871))) (node (node (lf 14563942551) (lf 5771788328) (lf 14563942551) (lf 14563942551)) (node (lf 34638576050203) (lf 1053947873035288640) (lf 34638576050203) (lf 34638576050203)) (node (lf 131407143297191) (lf 7305703361494888349704) (lf 131407143297191) (lf 131407143297191)) (node (lf 3539301) (lf 909828290133966874) (lf 3539301) (lf 3539301))) (node (node (lf 4228112411) (lf 94564442865708) (lf 4228112411) (lf 4228112411)) (node (lf 13356277955) (lf 15435874400) (lf 13356277955) (lf 13356277955)) (node (lf 958517) (lf 828750301761896460) (lf 958517) (lf 958517)) (node (lf 9060483112) (lf 972867685371428900) (lf 9060483112) (lf 9060483112)))) (node (node (node (lf 4630683653) (lf 15301927012) (lf 7305766433879904206896) (lf 4630683653)) (node (lf 1333091880732508196) (lf 5771952180) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 51132995625029) (lf 1103489671985922086) (lf 51132995625029) (lf 51132995625029)) (node (lf 3277083) (lf 972858889278406676) (lf 3277083) (lf 3277083))) (node (node (lf 3288604689) (lf 8486367050803601473564) (lf 1071984269159415896) (lf 3288604689)) (node (lf 3557187619) (lf 9150639002936354357302) (lf 3557187619) (lf 3557187619)) (node (lf 1585320401457315872) (lf 8781325793804024987656) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3522881) (lf 127553415495702) (lf 3522881) (lf 3522881))) (node (node (lf 972878685320429716) (lf 954865381221548072) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 12684992669) (lf 128649974693960) (lf 12684992669) (lf 12684992669)) (node (lf 109412288176133265261609002) (lf 8191210127429340741640) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3506547) (lf 8191093047033168429088) (lf 3506547) (lf 3506547))) (node (node (lf 53328528793629) (lf 837764093523214380) (lf 53328528793629) (lf 53328528793629)) (node (lf 14295802051) (lf 1103489669972656136) (lf 14295802051) (lf 14295802051)) (node (lf 206716307161204) (lf 7305658327697637818380) (lf 206716307161204) (lf 206716307161204)) (node (lf 94564442800135) (lf 1044939578160955428) (lf 94564442800135) (lf 94564442800135)))) (node (node (node (lf 319495) (lf 1053928081825529884) (lf 882809992917844030) (lf 319495)) (node (lf 11068532859376786292772) (lf 126450683084852) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 1098997070629994644) (lf 134705745264708) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 3162407) (lf 7453340371076686266388) (lf 3162407) (lf 3162407))) (node (node (lf 7748434236364146507923) (lf 1035913683047989276) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 34638307581975) (lf 1026922976333447226) (lf 34638307581975) (lf 34638307581975)) (node (lf 15772442787) (lf 7969714090555602108424) (lf 15772442787) (lf 15772442787)) (node (lf 3490121) (lf 1044939577221431318) (lf 3490121) (lf 3490121))) (node (node (lf 6862900449933387776138) (lf 589864) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 7084410014100092207262) (lf 1053958868151484500) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 16040911023) (lf 5534689831825006821388) (lf 16040911023) (lf 16040911023)) (node (lf 3506557) (lf 7969786161343779700768) (lf 3506557) (lf 3506557))) (node (node (lf 11208532131) (lf 1116987273641525292) (lf 11208532131) (lf 11208532131)) (node (lf 98531217821732469624815622) (lf 1103466581033435156) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1711434936395595868) (lf 909828289194442764) (lf 1711434936395595868) (lf 1711434936395595868)) (node (lf 425995) (lf 7231916401692590342182) (lf 425995) (lf 425995))))) (node (node (node (node (lf 286739) (lf 116553870278667) (lf 8191246172719034187814) (lf 286739)) (node (lf 125905692565637) (lf 9150611975841031946284) (lf 125905692565637) (lf 125905692565637)) (node (lf 12175328513094792527882) (lf 1103503964563554326) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 3260681) (lf 1044917586854330388) (lf 3260681) (lf 3260681))) (node (node (lf 1269899) (lf 954848888547082268) (lf 127558248497246) (lf 1269899)) (node (lf 4228243499) (lf 8412580088802280210486) (lf 4228243499) (lf 4228243499)) (node (lf 66526963769417) (lf 1044912088490803208) (lf 66526963769417) (lf 66526963769417)) (node (lf 3211569) (lf 7305604289999667413014) (lf 3211569) (lf 3211569))) (node (node (lf 84023517546408279781031942) (lf 954857684640038952) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 7010591510958326464662) (lf 954868679890862144) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 13208400242012121219142) (lf 8191102041038283653128) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3318163) (lf 7305631313796454940698) (lf 3318163) (lf 3318163))) (node (node (lf 103914386137229) (lf 15301640232) (lf 103914386137229) (lf 103914386137229)) (node (lf 869299194305118384) (lf 1035953265466703958) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 2007251) (lf 7969669056758351577100) (lf 2007251) (lf 2007251)) (node (lf 1053928081825431563) (lf 1044957170078826528) (lf 1053928081825431563) (lf 1053928081825431563)))) (node (node (node (lf 1597587) (lf 126452897726550) (lf 891817184522125354) (lf 1597587)) (node (lf 127005338427555) (lf 102261024309300) (lf 127005338427555) (lf 127005338427555)) (node (lf 5839167571) (lf 134701180600356) (lf 5839167571) (lf 5839167571)) (node (lf 3227925) (lf 747678904822841364) (lf 3227925) (lf 3227925))) (node (node (lf 81605370723245044590002182) (lf 9150404801462079504412) (lf 1044953873959813188) (lf 81605370723245044590002182)) (node (lf 26941055115281) (lf 116560447045686) (lf 26941055115281) (lf 26941055115281)) (node (lf 6241820701) (lf 5903633718300100444168) (lf 6241820701) (lf 6241820701)) (node (lf 3473723) (lf 1044925283570057238) (lf 3473723) (lf 3473723))) (node (node (lf 10805747849) (lf 426024) (lf 10805747849) (lf 10805747849)) (node (lf 105016045559963) (lf 8634103152771341254720) (lf 105016045559963) (lf 105016045559963)) (node (lf 9076843046387410583718) (lf 8781442887394336833544) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3539303) (lf 8191210137324945391642) (lf 3539303) (lf 3539303))) (node (node (lf 6375858207) (lf 11543150636) (lf 6375858207) (lf 6375858207)) (node (lf 13624729795) (lf 126459138850916) (lf 13624729795) (lf 13624729795)) (node (lf 8121147495) (lf 7969714092754625363980) (lf 8121147495) (lf 8121147495)) (node (lf 128652189450280) (lf 7305703376888051138596) (lf 128652189450280) (lf 128652189450280)))) (node (node (node (lf 11074084997) (lf 15704580202) (lf 7969876242132420296752) (lf 11074084997)) (node (lf 90067113590792198824411146) (lf 589876) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 102762974726248130400632900) (lf 134705745018918) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 3391773) (lf 7305703368091958116372) (lf 3391773) (lf 3391773))) (node (node (lf 5570207763) (lf 954848888547246108) (lf 5570207763) (lf 5570207763)) (node (lf 12282388643) (lf 7822284280641524072506) (lf 12282388643) (lf 12282388643)) (node (lf 7181475939) (lf 7231817306008113594376) (lf 7181475939) (lf 7181475939)) (node (lf 3260741) (lf 7969786155846221561878) (lf 3260741) (lf 3260741))) (node (node (lf 1269787) (lf 1053944574500093992) (lf 1269787) (lf 1269787)) (node (lf 35738356244511) (lf 128649974775880) (lf 35738356244511) (lf 35738356244511)) (node (lf 15973834954) (lf 7453367386077380771848) (lf 15973834954) (lf 15973834954)) (node (lf 3424633) (lf 828753601639006240) (lf 3424633) (lf 3424633))) (node (node (lf 10625612834976808796176) (lf 102266124582956) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 14295801989) (lf 1103500665089097736) (lf 14295801989) (lf 14295801989)) (node (lf 136905775456441) (lf 101164465340428) (lf 136905775456441) (lf 136905775456441)) (node (lf 1116987274648551468) (lf 7969885242734605287460) (lf 1116987274648551468) (lf 1116987274648551468)))) (node (node (node (lf 1368199) (lf 6715389547731715719196) (lf 127556101013566) (lf 1368199)) (node (lf 11068532859376786243596) (lf 1117018059967332404) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 47834326425623) (lf 134705745428568) (lf 47834326425623) (lf 47834326425623)) (node (lf 3309863) (lf 1044942875622146068) (lf 3309863) (lf 3309863))) (node (node (lf 10182836931262867980292) (lf 1035913683048071196) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 11437512780695877238806) (lf 1035930175722487866) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 59930162274341) (lf 6125057697579801018376) (lf 59930162274341) (lf 59930162274341)) (node (lf 3260747) (lf 8781532967083465801750) (lf 3260747) (lf 3260747))) (node (node (lf 51129505521691) (lf 1035944469373550632) (lf 51129505521691) (lf 51129505521691)) (node (lf 864796144030826654) (lf 1035944469373648980) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1958065) (lf 6124985642184786214924) (lf 1958065) (lf 1958065)) (node (lf 9060024331) (lf 891813892027105312) (lf 9060024331) (lf 9060024331))) (node (node (lf 15235080355) (lf 8412670155297269645356) (lf 15235080355) (lf 15235080355)) (node (lf 126457193447558) (lf 134700106858516) (lf 126457193447558) (lf 126457193447558)) (node (lf 3187075) (lf 7305766414088694906892) (lf 3187075) (lf 3187075)) (node (lf 100064618528822) (lf 882806693175001126) (lf 100064618528822) (lf 100064618528822))))) (node (node (node (node (lf 1106053) (lf 126452897726536) (lf 1044946175365038118) (lf 1106053)) (node (lf 125355399856260) (lf 136350985551916) (lf 125355399856260) (lf 125355399856260)) (node (lf 1663173) (lf 1103473178505953306) (lf 1663173) (lf 1663173)) (node (lf 3195149) (lf 7305604288900155785236) (lf 3195149) (lf 3195149))) (node (node (lf 9887580933094851559428) (lf 1035913683047710748) (lf 1044942878440718398) (lf 9887580933094851559428)) (node (lf 7449600047) (lf 954863182198407222) (lf 7449600047) (lf 7449600047)) (node (lf 16711885013) (lf 5903624711100845686792) (lf 16711885013) (lf 16711885013)) (node (lf 3391797) (lf 6493974572352735019030) (lf 3391797) (lf 3391797))) (node (node (lf 100615985488019) (lf 1035922479140667432) (lf 100615985488019) (lf 100615985488019)) (node (lf 9076653869361651826838) (lf 8634031095177303195712) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 128108608643271) (lf 101164196904968) (lf 128108608643271) (lf 128108608643271)) (node (lf 3490145) (lf 828752501724708890) (lf 3490145) (lf 3490145))) (node (node (lf 846763051944411276) (lf 15704342568) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 869298094524989600) (lf 15435874390) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 2023603) (lf 693631311247785996) (lf 2023603) (lf 2023603)) (node (lf 94560953106443) (lf 828753601907441700) (lf 94560953106443) (lf 94560953106443)))) (node (node (node (lf 872488965) (lf 125351037239307) (lf 127556636950570) (lf 872488965)) (node (lf 1035923583015338118) (lf 954868679756480564) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 5839151123) (lf 1103489671851704356) (lf 5839151123) (lf 5839151123)) (node (lf 3211543) (lf 7305658332095684329492) (lf 3211543) (lf 3211543))) (node (node (lf 1433735) (lf 8633913981795782049820) (lf 7969903275824812474438) (lf 1433735)) (node (lf 11215908654132681310224) (lf 12214517814) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 12913153249393488019486) (lf 6493929528659879837704) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3309887) (lf 7305658333195195957270) (lf 3309887) (lf 3309887))) (node (node (lf 14563844233) (lf 100061329932328) (lf 14563844233) (lf 14563844233)) (node (lf 104466222637210) (lf 136352327729216) (lf 104466222637210) (lf 104466222637210)) (node (lf 136904835916005) (lf 909828288926007304) (lf 136904835916005) (lf 136904835916005)) (node (lf 3539307) (lf 1044943975536443418) (lf 3539307) (lf 3539307))) (node (node (lf 14966595743) (lf 7822239236948668891180) (lf 14966595743) (lf 14966595743)) (node (lf 1613893) (lf 136354877866086) (lf 1613893) (lf 1613893)) (node (lf 7986798647) (lf 828752500785184780) (lf 7986798647) (lf 7986798647)) (node (lf 1138728) (lf 891813892295540772) (lf 1138728) (lf 1138728)))) (node (node (node (lf 13221601413) (lf 85765396955164) (lf 7969885249331675054128) (lf 13221601413)) (node (lf 26941055131661) (lf 1035944469373550644) (lf 26941055131661) (lf 26941055131661)) (node (lf 119311307530437) (lf 134702926594110) (lf 119311307530437) (lf 119311307530437)) (node (lf 3178785) (lf 8781442893991406600212) (lf 3178785) (lf 3178785))) (node (node (lf 10403094675) (lf 10469572636) (lf 10403094675) (lf 10403094675)) (node (lf 29140480991253) (lf 1035930175722291258) (lf 29140480991253) (lf 29140480991253)) (node (lf 15504023779) (lf 6125039683181291503624) (lf 15504023779) (lf 15504023779)) (node (lf 3211591) (lf 909828289865531414) (lf 3211591) (lf 3211591))) (node (node (lf 102815008792731) (lf 105558888153128) (lf 102815008792731) (lf 102815008792731)) (node (lf 11732412989545260630046) (lf 15301640264) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 7315693613) (lf 1044943974328483848) (lf 7315693613) (lf 7315693613)) (node (lf 3539321) (lf 1044926383752790048) (lf 3539321) (lf 3539321))) (node (node (lf 12953329821) (lf 864785692898099244) (lf 12953329821) (lf 12953329821)) (node (lf 1630279) (lf 666609718516678668) (lf 1630279) (lf 1630279)) (node (lf 1121531563521933496) (lf 828759097855049740) (lf 1121531563521933496) (lf 1121531563521933496)) (node (lf 116557292929076) (lf 1044946175230820388) (lf 116557292929076) (lf 116557292929076)))) (node (node (node (lf 40134926016521) (lf 7822194192156302082076) (lf 127556503666756) (lf 40134926016521)) (node (lf 103915460010125) (lf 15704342580) (lf 103915460010125) (lf 103915460010125)) (node (lf 103367511432038939215151126) (lf 5682227753418909384712) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3522857) (lf 8191246162823429537812) (lf 3522857) (lf 3522857))) (node (node (lf 14295408787) (lf 8486529180390187106332) (lf 14295408787) (lf 14295408787)) (node (lf 105015777091735) (lf 8486529196882861523002) (lf 105015777091735) (lf 105015777091735)) (node (lf 107598678076771388835266596) (lf 7010501413119470108680) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3375445) (lf 1044943975268007958) (lf 3375445) (lf 3375445))) (node (node (lf 51129505521677) (lf 6443155496) (lf 51129505521677) (lf 51129505521677)) (node (lf 175926223028272) (lf 8486529211176512684116) (lf 175926223028272) (lf 175926223028272)) (node (lf 974947) (lf 7010429357724455305228) (lf 974947) (lf 974947)) (node (lf 85770966990876) (lf 127555698163744) (lf 85770966990876) (lf 85770966990876))) (node (node (lf 55528088969251) (lf 116559775957036) (lf 55528088969251) (lf 55528088969251)) (node (lf 40136939708425) (lf 1103500665894404116) (lf 40136939708425) (lf 40136939708425)) (node (lf 3260675) (lf 7969876222341210996748) (lf 3260675) (lf 3260675)) (node (lf 1116992772206690358) (lf 999900283486847014) (lf 1116992772206690358) (lf 1116992772206690358)))))) (node (node (node (node (node (lf 286725) (lf 105562176553024) (lf 7305793449980110340134) (lf 286725)) (node (lf 29140078338053) (lf 1026915279752134700) (lf 29140078338053) (lf 29140078338053)) (node (lf 12101460469257547055112) (lf 1103473178237517846) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 3449251) (lf 1044957168736649228) (lf 3449251) (lf 3449251))) (node (node (lf 9740205152083120300038) (lf 8633850931400998748188) (lf 127556637884486) (lf 9740205152083120300038)) (node (lf 846773498580074636) (lf 8412553067204515938358) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 66526426882133) (lf 6493884492663606050824) (lf 66526426882133) (lf 66526426882133)) (node (lf 3326251) (lf 8781559987581718446100) (lf 3326251) (lf 3326251))) (node (node (lf 954848892909928580) (lf 126454307012636) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 105015642841255) (lf 136351925076026) (lf 105015642841255) (lf 105015642841255)) (node (lf 1099005867797004452) (lf 747672307753074696) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 3539285) (lf 8781623039076013375510) (lf 3539285) (lf 3539285))) (node (node (lf 88521223397517) (lf 126450683084840) (lf 88521223397517) (lf 88521223397517)) (node (lf 106115691421857) (lf 9150639019429028773972) (lf 106115691421857) (lf 106115691421857)) (node (lf 1007667) (lf 8191020978444014092300) (lf 1007667) (lf 1007667)) (node (lf 837755296490422283) (lf 7305793446681575456800) (lf 837755296490422283) (lf 837755296490422283)))) (node (node (node (lf 1204359) (lf 116557292945492) (lf 1044957170481479718) (lf 1204359)) (node (lf 56628540153895) (lf 100062001020980) (lf 56628540153895) (lf 56628540153895)) (node (lf 5302214727) (lf 1103473178908606496) (lf 5302214727) (lf 5302214727)) (node (lf 3211535) (lf 7231844334202947633172) (lf 3211535) (lf 3211535))) (node (node (lf 11611119757) (lf 819740898920677404) (lf 8191327250706466537534) (lf 11611119757)) (node (lf 16040452263) (lf 12214403126) (lf 16040452263) (lf 16040452263)) (node (lf 14161633435) (lf 7305577260705321746440) (lf 14161633435) (lf 14161633435)) (node (lf 3359031) (lf 6125057705276382412822) (lf 3359031) (lf 3359031))) (node (node (lf 14563860629) (lf 102258474123304) (lf 14563860629) (lf 14563860629)) (node (lf 16711688377) (lf 12885606464) (lf 16711688377) (lf 16711688377)) (node (lf 135805324288199) (lf 828759097586614280) (lf 135805324288199) (lf 135805324288199)) (node (lf 3424613) (lf 7305658335394219212826) (lf 3424613) (lf 3424613))) (node (node (lf 4228128799) (lf 94562832252972) (lf 4228128799) (lf 4228128799)) (node (lf 5033746499) (lf 1117018059967332448) (lf 5033746499) (lf 5033746499)) (node (lf 991349) (lf 6051252709085342334988) (lf 991349) (lf 991349)) (node (lf 9060286504) (lf 101166075953188) (lf 9060286504) (lf 9060286504)))) (node (node (node (lf 2483134469) (lf 786443) (lf 972878686393663536) (lf 2483134469)) (node (lf 22542605918217) (lf 1116998268757737524) (lf 22542605918217) (lf 22542605918217)) (node (lf 1728707) (lf 1103512761596231716) (lf 1728707) (lf 1728707)) (node (lf 3162395) (lf 101165002211348) (lf 3162395) (lf 3162395))) (node (node (lf 3288473613) (lf 864776896133988380) (lf 1071984267951456326) (lf 3288473613)) (node (lf 1466419) (lf 8634103147273783115830) (lf 1466419) (lf 1466419)) (node (lf 1585320401457348696) (lf 7969669054559328321544) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3440961) (lf 101165136429078) (lf 3440961) (lf 3440961))) (node (node (lf 14564139145) (lf 1116992771199516712) (lf 14564139145) (lf 14564139145)) (node (lf 12685107357) (lf 14227767368) (lf 12685107357) (lf 12685107357)) (node (lf 61030211084331) (lf 7231979435594699227144) (lf 61030211084331) (lf 61030211084331)) (node (lf 3482023) (lf 7010501426313609642016) (lf 3482023) (lf 3482023))) (node (node (lf 14966579351) (lf 8633895976193365557292) (lf 14966579351) (lf 14966579351)) (node (lf 55531042021381) (lf 1103469878763061256) (lf 55531042021381) (lf 55531042021381)) (node (lf 136356019617974) (lf 6494001588452941152268) (lf 136356019617974) (lf 136356019617974)) (node (lf 954857688062918700) (lf 1071957877390688292) (lf 954857688062918700) (lf 954857688062918700)))) (node (node (node (lf 1105927) (lf 85767678656540) (lf 1044953872617635888) (lf 1105927)) (node (lf 59926672416781) (lf 126450683002932) (lf 59926672416781) (lf 59926672416781)) (node (lf 1098997070630109332) (lf 134705745215550) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 3178789) (lf 127555698065428) (lf 3178789) (lf 3178789))) (node (node (lf 14161207443) (lf 116558702215196) (lf 14161207443) (lf 14161207443)) (node (lf 1499191) (lf 8634031091878768312378) (lf 1499191) (lf 1499191)) (node (lf 15504007363) (lf 7231844327605877866504) (lf 15504007363) (lf 15504007363)) (node (lf 3375433) (lf 7305766419586253045782) (lf 3375433) (lf 3375433))) (node (node (lf 10671579283) (lf 6443040808) (lf 10671579283) (lf 10671579283)) (node (lf 106115691372703) (lf 116554675699796) (lf 106115691372703) (lf 106115691372703)) (node (lf 13503516619794991923246) (lf 1044953869933281288) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 3416479) (lf 828759099197227040) (lf 3416479) (lf 3416479))) (node (node (lf 2886000675) (lf 94564443029548) (lf 2886000675) (lf 2886000675)) (node (lf 56630687899719) (lf 1103500665357533196) (lf 56630687899719) (lf 56630687899719)) (node (lf 1007725) (lf 1044931879968833548) (lf 1007725) (lf 1007725)) (node (lf 126452897726516) (lf 891803990382428198) (lf 126452897726516) (lf 126452897726516))))) (node (node (node (node (lf 155659) (lf 1116998269764829248) (lf 8781532975879558823974) (lf 155659)) (node (lf 88255274414891845003001860) (lf 11543511084) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1486230763019452426) (lf 1103489670912180246) (lf 1486230763019452426) (lf 1486230763019452426)) (node (lf 3178761) (lf 828744804740546580) (lf 3178761) (lf 3178761))) (node (node (lf 352267) (lf 837755296490618908) (lf 999917876880851032) (lf 352267)) (node (lf 4228259887) (lf 7822284278442500816950) (lf 4228259887) (lf 4228259887)) (node (lf 53332287332425) (lf 7453115184498247565320) (lf 53332287332425) (lf 53332287332425)) (node (lf 3506477) (lf 1071984264596013076) (lf 3506477) (lf 3506477))) (node (node (lf 10256777031044682629126) (lf 837764092583575592) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 135802505322663) (lf 1035933474257174592) (lf 135802505322663) (lf 135802505322663)) (node (lf 61029808365639) (lf 7305658325498614562824) (lf 61029808365639) (lf 61029808365639)) (node (lf 3277145) (lf 6125039693076896153626) (lf 3277145) (lf 3277145))) (node (node (lf 103914386186381) (lf 1035953265466703912) (lf 103914386186381) (lf 103914386186381)) (node (lf 106115557171377) (lf 128649974775894) (lf 106115557171377) (lf 106115557171377)) (node (lf 111830139851395718072385586) (lf 6051207673089068548108) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (node (lf 1026906486007955484) (lf 7969885240535582031904) (lf 1026906486007955484) (lf 1026906486007955484)))) (node (node (node (lf 1335435) (lf 14228185172) (lf 107764488110122) (lf 1335435)) (node (lf 88859811120685952419553286) (lf 102259413696564) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 7449731143) (lf 1103489671583268896) (lf 7449731143) (lf 7449731143)) (node (lf 3326223) (lf 8781370836397368541204) (lf 3326223) (lf 3326223))) (node (node (lf 385055) (lf 8412535038512355262492) (lf 7969885260326791331908) (lf 385055)) (node (lf 35737416622125) (lf 8486457137089800208438) (lf 35737416622125) (lf 35737416622125)) (node (lf 14094516378) (lf 1044916486537379848) (lf 14094516378) (lf 14094516378)) (node (lf 3359035) (lf 7010501420816051503126) (lf 3359035) (lf 3359035))) (node (node (lf 12416376969) (lf 6442876968) (lf 12416376969) (lf 12416376969)) (node (lf 11585104751532957909034) (lf 1116998268757999680) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 9076870068535266394310) (lf 7453277314084833198088) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3359079) (lf 972878684917268506) (lf 3359079) (lf 3359079))) (node (node (lf 6375596059) (lf 1026915279751774252) (lf 6375596059) (lf 6375596059)) (node (lf 13624713411) (lf 1117021358502264928) (lf 13624713411) (lf 13624713411)) (node (lf 2040053) (lf 7231844329804901122060) (lf 2040053) (lf 2040053)) (node (lf 125353386082344) (lf 828759099465662500) (lf 125353386082344) (lf 125353386082344)))) (node (node (node (lf 4630814725) (lf 1117019160485757030) (lf 1044939578966261808) (lf 4630814725)) (node (lf 1333088032240467976) (lf 6443040820) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 46734814781461) (lf 972868786829590566) (lf 46734814781461) (lf 46734814781461)) (node (lf 3293467) (lf 127553281277972) (lf 3293467) (lf 3293467))) (node (node (lf 1204243) (lf 8633941003393546321948) (lf 1204243) (lf 1204243)) (node (lf 3557187603) (lf 128655075131446) (lf 3557187603) (lf 3557187603)) (node (lf 1585320401323098144) (lf 5903651732698609958920) (lf 1585320401323098144) (lf 1585320401323098144)) (node (lf 3547567) (lf 828759098526138390) (lf 3547567) (lf 3547567))) (node (node (lf 972878684649324680) (lf 102260353220648) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 864795044787617948) (lf 136347495612488) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 109412288167125515646877738) (lf 1044939576281907208) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3252619) (lf 1044925284241145888) (lf 3252619) (lf 3252619))) (node (node (lf 53330676293663) (lf 7822257251347178405932) (lf 53330676293663) (lf 53330676293663)) (node (lf 15369543875) (lf 1103490769484300296) (lf 15369543875) (lf 15369543875)) (node (lf 1693419988264583256) (lf 7453232280287582666764) (lf 1693419988264583256) (lf 1693419988264583256)) (node (lf 94564442800139) (lf 7969876235535350530084) (lf 94564442800139) (lf 94564442800139)))) (node (node (node (lf 581639) (lf 1116978477548240924) (lf 891817192172601406) (lf 581639)) (node (lf 90673421184014633310388236) (lf 136347495694388) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 52232775721031) (lf 1103500669249847366) (lf 52232775721031) (lf 52232775721031)) (node (lf 3211559) (lf 1044939577087213588) (lf 3211559) (lf 3211559))) (node (node (lf 1220629) (lf 1053928081825906716) (lf 1220629) (lf 1220629)) (node (lf 65424633159703) (lf 1116994970223034426) (lf 65424633159703) (lf 65424633159703)) (node (lf 8634112179769926238370) (lf 8191075019440519381000) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3162443) (lf 7305793441184017317910) (lf 3162443) (lf 3162443))) (node (node (lf 1286173) (lf 116554004594728) (lf 1286173) (lf 1286173)) (node (lf 864796144299327662) (lf 1117009263874195540) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 131407344877742) (lf 5682263784414951669772) (lf 131407344877742) (lf 131407344877742)) (node (lf 3539325) (lf 1044931881311010848) (lf 3539325) (lf 3539325))) (node (node (lf 12013838499) (lf 11543314476) (lf 12013838499) (lf 12013838499)) (node (lf 98531217821735768226848774) (lf 1103469879568367636) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 2007229) (lf 972878683977744396) (lf 2007229) (lf 2007229)) (node (lf 1138740) (lf 7305703377987562766374) (lf 1138740) (lf 1138740))))) (node (node (node (node (lf 548883) (lf 9060401224) (lf 1044943976341749798) (lf 548883)) (node (lf 94569074278532) (lf 125355869110316) (lf 94569074278532) (lf 94569074278532)) (node (lf 1663171) (lf 134705744887830) (lf 1663171) (lf 1663171)) (node (lf 3293449) (lf 8781325800401094754324) (lf 3293449) (lf 3293449))) (node (node (lf 1663115) (lf 85767678754844) (lf 1071978769453793374) (lf 1663115)) (node (lf 7449468971) (lf 8486367065097252634678) (lf 7449468971) (lf 7449468971)) (node (lf 12691792317210438565960) (lf 8781280757807751200776) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 3244337) (lf 8191048005539336503318) (lf 3244337) (lf 3244337))) (node (node (lf 10671546515) (lf 94563771711528) (lf 10671546515) (lf 10671546515)) (node (lf 9076653869361651925158) (lf 954868680561950784) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 13208400242012121219110) (lf 1044926382142177288) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3342687) (lf 7969714100451206758426) (lf 3342687) (lf 3342687))) (node (node (lf 720662262378037388) (lf 1053968763756265512) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 869299194305118368) (lf 1053967664244621398) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 2007219) (lf 1044917586317459468) (lf 2007219) (lf 2007219)) (node (lf 1116978478555529244) (lf 1071984265401319456) (lf 1116978478555529244) (lf 1116978478555529244)))) (node (node (node (lf 1597603) (lf 136348502523990) (lf 127556100014122) (lf 1597603)) (node (lf 127005875298467) (lf 1026922976333217844) (lf 127005875298467) (lf 127005875298467)) (node (lf 5704933443) (lf 1103478676735262756) (lf 5704933443) (lf 5704933443)) (node (lf 3277077) (lf 6494001592850987663380) (lf 3277077) (lf 3277077))) (node (node (lf 1302667) (lf 100066027552796) (lf 8781623064364780814404) (lf 1302667)) (node (lf 91880723694654925561987088) (lf 100062001283126) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 1567305453124878364) (lf 6051207670890045292552) (lf 1567305453124878364) (lf 1567305453124878364)) (node (lf 3506491) (lf 6494001593950499291158) (lf 3506491) (lf 3506491))) (node (node (lf 12416458901) (lf 837769590141796392) (lf 12416458901) (lf 12416458901)) (node (lf 103916399648923) (lf 125357211287616) (lf 103916399648923) (lf 103916399648923)) (node (lf 9076870068535266164902) (lf 855785093397463048) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3359083) (lf 7305793443383040573466) (lf 3359083) (lf 3359083))) (node (node (lf 10805829787) (lf 6863008545114027376684) (lf 10805829787) (lf 10805829787)) (node (lf 14161600707) (lf 128658162139236) (lf 14161600707) (lf 14161600707)) (node (lf 8121147479) (lf 1044923083875680268) (lf 8121147479) (lf 8121147479)) (node (lf 136348502523944) (lf 7969786163542802956324) (lf 136348502523944) (lf 136348502523944)))) (node (node (node (lf 13221568645) (lf 15704342539) (lf 1044942877501194288) (lf 13221568645)) (node (lf 90068884478223274941366282) (lf 116554004594740) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 102762974726248130400632852) (lf 134704670638122) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 3440925) (lf 7453277320681902964756) (lf 3440925) (lf 3440925))) (node (node (lf 1812127763) (lf 85768350007324) (lf 1812127763) (lf 1812127763)) (node (lf 12282388627) (lf 864793389479493690) (lf 12282388627) (lf 12282388627)) (node (lf 6778806339) (lf 7453178234893030866952) (lf 6778806339) (lf 6778806339)) (node (lf 3293509) (lf 1044931880639922198) (lf 3293509) (lf 3293509))) (node (node (lf 85231410240267290920763402) (lf 1116994970222805032) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 35738356211759) (lf 136347495694408) (lf 35738356211759) (lf 35738356211759)) (node (lf 15772434634) (lf 7453376393276635529224) (lf 15772434634) (lf 15772434634)) (node (lf 3449251) (lf 7231871362397781671968) (lf 3449251) (lf 3449251))) (node (node (lf 10625756950164884652048) (lf 864785691287486508) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 15369543813) (lf 972852294557827080) (lf 15369543813) (lf 15369543813)) (node (lf 136905775325369) (lf 909804095509184524) (lf 136905775325369) (lf 136905775325369)) (node (lf 11543085067) (lf 1044943976207532068) (lf 11543085067) (lf 11543085067)))) (node (node (node (lf 1630343) (lf 6862963500321660567580) (lf 891820490707484740) (lf 1630343)) (node (lf 103915728511141) (lf 15301640244) (lf 103915728511141) (lf 103915728511141)) (node (lf 52232641372183) (lf 134706148212846) (lf 52232641372183) (lf 52232641372183)) (node (lf 3326247) (lf 8781532965983954173972) (lf 3326247) (lf 3326247))) (node (node (lf 10182981046450943836164) (lf 1053928081825988636) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 101717107957927) (lf 1053944574500405306) (lf 101717107957927) (lf 101717107957927)) (node (lf 13134604257418382426180) (lf 738665108498317320) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3293515) (lf 7453376400973216923670) (lf 3293515) (lf 3293515))) (node (node (lf 15944730714125) (lf 1053958868151468072) (lf 15944730714125) (lf 15944730714125)) (node (lf 860289795624386718) (lf 1053958868151566420) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 1908913) (lf 666609713483513868) (lf 1908913) (lf 1908913)) (node (lf 9060401163) (lf 909828290536620064) (lf 9060401163) (lf 9060401163))) (node (node (lf 1017911383462019235) (lf 8486457131592242069548) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 15436669062) (lf 134702523645972) (lf 15436669062) (lf 15436669062)) (node (lf 3195139) (lf 7969849200743446724620) (lf 3195139) (lf 3195139)) (node (lf 100064618610742) (lf 891813892429758502) (lf 100064618610742) (lf 100064618610742))))) (node (node (node (node (lf 1138821) (lf 136348502523976) (lf 8781559997477323096102) (lf 1138821)) (node (lf 125355869642884) (lf 864791188308672564) (lf 125355869642884) (lf 125355869642884)) (node (lf 1663117) (lf 134702523695130) (lf 1663117) (lf 1663117)) (node (lf 3244301) (lf 7969687075554907602964) (lf 3244301) (lf 3244301))) (node (node (lf 9887652990688889487364) (lf 1116978477548339228) (lf 7969885257028256448574) (lf 9887652990688889487364)) (node (lf 11879702695) (lf 100061330079798) (lf 11879702695) (lf 11879702695)) (node (lf 16644776148) (lf 6051198663690790535176) (lf 16644776148) (lf 16644776148)) (node (lf 3424565) (lf 828750302432985110) (lf 3424565) (lf 3424565))) (node (node (lf 819742003734659206) (lf 1053936877918584872) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 9076653868811560468630) (lf 116561118134336) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 128108608643239) (lf 855758700152176648) (lf 128108608643239) (lf 128108608643239)) (node (lf 3514795) (lf 7010501423015074758682) (lf 3514795) (lf 3514795))) (node (node (lf 846764701413179532) (lf 16643981352) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 1597507) (lf 15704342614) (lf 1597507) (lf 1597507)) (node (lf 1859795) (lf 828747003226963980) (lf 1859795) (lf 1859795)) (node (lf 9060122664) (lf 7305658340891777351716) (lf 9060122664) (lf 9060122664)))) (node (node (node (lf 1409359877) (lf 126452897726560) (lf 127557845057578) (lf 1409359877)) (node (lf 1035927981061849222) (lf 105558888153140) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 12470386349580669698066) (lf 1103492970386636836) (lf 12470386349580669698066) (lf 12470386349580669698066)) (node (lf 3227927) (lf 7453232284685629177876) (lf 3227927) (lf 3227927))) (node (node (lf 1433759) (lf 9150422815860589019164) (lf 1044946177512521798) (lf 1433759)) (node (lf 11879702701) (lf 1026920777310273590) (lf 11879702701) (lf 11879702701)) (node (lf 1576312102153994270) (lf 828744803935240200) (lf 1576312102153994270) (lf 1576312102153994270)) (node (lf 3326271) (lf 7969741119849947774998) (lf 3326271) (lf 3326271))) (node (node (lf 14564139157) (lf 100062001020968) (lf 14564139157) (lf 14564139157)) (node (lf 103366643826842) (lf 116554004594760) (lf 103366643826842) (lf 103366643826842)) (node (lf 16712016103) (lf 972878683709308936) (lf 16712016103) (lf 16712016103)) (node (lf 3162479) (lf 6125057710773940551712) (lf 3162479) (lf 3162479))) (node (node (lf 10671579287) (lf 819749695953223724) (lf 10671579287) (lf 10671579287)) (node (lf 46734143692867) (lf 136355146301546) (lf 46734143692867) (lf 46734143692867)) (node (lf 7986667575) (lf 7305649320498383061004) (lf 7986667575) (lf 7986667575)) (node (lf 94561490010123) (lf 909828290805055524) (lf 94561490010123) (lf 94561490010123)))) (node (node (node (lf 11074183301) (lf 819740897712603164) (lf 8191246178216592326704) (lf 11074183301)) (node (lf 24741897609229) (lf 1117009263874179124) (lf 24741897609229) (lf 24741897609229)) (node (lf 119311307530389) (lf 134703463465030) (lf 119311307530389) (lf 119311307530389)) (node (lf 3211553) (lf 882806691967041556) (lf 3211553) (lf 3211553))) (node (node (lf 12013707411) (lf 954848888681562140) (lf 12013707411) (lf 12013707411)) (node (lf 1387172460461703204) (lf 1053944574500208698) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 15772459235) (lf 720650709988802568) (lf 15772459235) (lf 15772459235)) (node (lf 3227975) (lf 972878684648833046) (lf 3227975) (lf 3227975))) (node (node (lf 10671595675) (lf 1026926274868150312) (lf 10671595675) (lf 10671595675)) (node (lf 106115691405495) (lf 1053968763756265544) (lf 106115691405495) (lf 106115691405495)) (node (lf 1957999) (lf 8781541966586139164680) (lf 1957999) (lf 1957999)) (node (lf 3187075) (lf 101165807517728) (lf 3187075) (lf 3187075))) (node (node (lf 105563922088092) (lf 8412580083304722071596) (lf 105563922088092) (lf 105563922088092)) (node (lf 47833655337027) (lf 1103463281961631756) (lf 47833655337027) (lf 47833655337027)) (node (lf 1121531563521802424) (lf 7010555458514021908492) (lf 1121531563521802424) (lf 1121531563521802424)) (node (lf 9060401204) (lf 1044953871812329508) (lf 9060401204) (lf 9060401204)))) (node (node (node (lf 9740061023700435124228) (lf 774704903586414620) (lf 1071964475802632260) (lf 9740061023700435124228)) (node (lf 103365905588388) (lf 16643981364) (lf 103365905588388) (lf 103365905588388)) (node (lf 103367511405016791359471638) (lf 5903588682303826657288) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3162411) (lf 1044943975133790228) (lf 3162411) (lf 3162411))) (node (node (lf 117108525670547) (lf 8634103132980131954716) (lf 117108525670547) (lf 117108525670547)) (node (lf 135802505339063) (lf 8634103149472806371386) (lf 135802505339063) (lf 135802505339063)) (node (lf 13134604257418382180388) (lf 7305649318299359805448) (lf 13134604257418382180388) (lf 13134604257418382180388)) (node (lf 3391829) (lf 7969903249436533407766) (lf 3391829) (lf 3391829))) (node (node (lf 10478164982626875818004) (lf 125351037157416) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 175926223028256) (lf 8634103163766457532500) (lf 175926223028256) (lf 175926223028256)) (node (lf 974931) (lf 7231790286609372577804) (lf 974931) (lf 974931)) (node (lf 774704900767711239) (lf 1071957877122252832) (lf 774704900767711239) (lf 774704900767711239))) (node (node (lf 55528894275619) (lf 94564443144236) (lf 55528894275619) (lf 55528894275619)) (node (lf 48933166964745) (lf 134705744871444) (lf 48933166964745) (lf 48933166964745)) (node (lf 3285391) (lf 1044942875085275148) (lf 3285391) (lf 3285391)) (node (lf 12214919222) (lf 127555698212902) (lf 12214919222) (lf 12214919222)))))) (node (node (node (node (node (lf 548869) (lf 954868679756480523) (lf 7453367402570055188518) (lf 548869)) (node (lf 55528894341157) (lf 1035922479141093420) (lf 55528894341157) (lf 55528894341157)) (node (lf 1477229061188665352) (lf 1103478675795738646) (lf 1477229061188665352) (lf 1477229061188665352)) (node (lf 3514795) (lf 1071984264059142156) (lf 3514795) (lf 3514795))) (node (node (lf 9195012228) (lf 9150359765465805717532) (lf 1071965575314260038) (lf 9195012228)) (node (lf 1433647) (lf 9150422830154240180278) (lf 1433647) (lf 1433647)) (node (lf 53332287348809) (lf 828739306377019400) (lf 53332287348809) (lf 53332287348809)) (node (lf 3375405) (lf 1044953870738587668) (lf 3375405) (lf 3375405))) (node (node (lf 1237015) (lf 128653330300956) (lf 1237015) (lf 1237015)) (node (lf 105015642841239) (lf 954868679756546112) (lf 105015642841239) (lf 105015642841239)) (node (lf 1099004218327990436) (lf 6494001586253917896712) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3359063) (lf 1044957169407737878) (lf 3359063) (lf 3359063))) (node (node (lf 103914654638235) (lf 128649974775848) (lf 103914654638235) (lf 103914654638235)) (node (lf 106115691389105) (lf 128657088397396) (lf 106115691389105) (lf 106115691389105)) (node (lf 811091) (lf 1044916486805815308) (lf 811091) (lf 811091)) (node (lf 85770967253020) (lf 7453367399271520305184) (lf 85770967253020) (lf 85770967253020)))) (node (node (node (lf 1335431) (lf 116557293027412) (lf 101166881308714) (lf 1335431)) (node (lf 30239724199971) (lf 1026920777309929524) (lf 30239724199971) (lf 30239724199971)) (node (lf 6375989323) (lf 134700912164896) (lf 6375989323) (lf 6375989323)) (node (lf 3244303) (lf 7305631310497920057364) (lf 3244303) (lf 3244303))) (node (node (lf 774704907278172292) (lf 7822239228152575868956) (lf 1044953873557159998) (lf 774704907278172292)) (node (lf 16040583343) (lf 954863182332723254) (lf 16040583343) (lf 16040583343)) (node (lf 14899888330) (lf 7453151213295266594824) (lf 14899888330) (lf 14899888330)) (node (lf 3408183) (lf 738672805079711766) (lf 3408183) (lf 3408183))) (node (node (lf 10805764233) (lf 105557411659816) (lf 10805764233) (lf 10805764233)) (node (lf 136352328261814) (lf 1026926274868412480) (lf 136352328261814) (lf 136352328261814)) (node (lf 135805324288167) (lf 7010555456314998652936) (lf 135805324288167) (lf 135805324288167)) (node (lf 3457381) (lf 891797393312661530) (lf 3457381) (lf 3457381))) (node (node (lf 6375612447) (lf 954857684640104492) (lf 6375612447) (lf 6375612447)) (node (lf 5570617411) (lf 15301640288) (lf 5570617411) (lf 5570617411)) (node (lf 958565) (lf 6125039685380314759180) (lf 958565) (lf 958565)) (node (lf 116557292929064) (lf 855774093314965540) (lf 116557292929064) (lf 116557292929064)))) (node (node (node (lf 4630618117) (lf 1035953267681312868) (lf 127555698294832) (lf 4630618117)) (node (lf 26940786663433) (lf 12885426228) (lf 26940786663433) (lf 26940786663433)) (node (lf 1728659) (lf 134702523793446) (lf 1728659) (lf 1728659)) (node (lf 3195163) (lf 855765297221943316) (lf 3195163) (lf 3195163))) (node (node (lf 2214731785) (lf 864776896805077020) (lf 1044953874362466378) (lf 2214731785)) (node (lf 3691421747) (lf 125356540198966) (lf 3691421747) (lf 3691421747)) (node (lf 12986944728738600517664) (lf 8191029983444245594120) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3473729) (lf 882787994900447254) (lf 3473729) (lf 3473729))) (node (node (lf 828750302433935496) (lf 12214255656) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 12953559213) (lf 6443155528) (lf 12953559213) (lf 12953559213)) (node (lf 61030076604459) (lf 7305766411889671651336) (lf 61030076604459) (lf 61030076604459)) (node (lf 3359091) (lf 7305649331493499338784) (lf 3359091) (lf 3359091))) (node (node (lf 14966841503) (lf 9150404810258172526636) (lf 14966841503) (lf 14966841503)) (node (lf 11953868501719538221060) (lf 1103473177297993736) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 2039929) (lf 828753600296828940) (lf 2039929) (lf 2039929)) (node (lf 954857684640038923) (lf 7231979450987862016036) (lf 954857684640038923) (lf 954857684640038923)))) (node (node (node (lf 73735) (lf 85768349745180) (lf 8781623053369664536624) (lf 73735)) (node (lf 59926403915789) (lf 704564) (lf 59926403915789) (lf 59926403915789)) (node (lf 9002984002601856041108) (lf 1103490773510832196) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3195173) (lf 1071957876316946452) (lf 3195173) (lf 3195173))) (node (node (lf 12013756563) (lf 85768350122012) (lf 12013756563) (lf 12013756563)) (node (lf 34638307680295) (lf 9150539925943575281722) (lf 34638307680295) (lf 34638307680295)) (node (lf 15504007331) (lf 7305631303900850290696) (lf 15504007331) (lf 15504007331)) (node (lf 3408201) (lf 7969849206241004863510) (lf 3408201) (lf 3408201))) (node (node (lf 12550660251) (lf 128649974579240) (lf 12550660251) (lf 12550660251)) (node (lf 105015911309487) (lf 1026937269984608340) (lf 105015911309487) (lf 105015911309487)) (node (lf 16040943847) (lf 8781623031379431981064) (lf 16040943847) (lf 16040943847)) (node (lf 3441021) (lf 7231916398394055458848) (lf 3441021) (lf 3441021))) (node (node (lf 3422871587) (lf 1035922479140896812) (lf 3422871587) (lf 3422871587)) (node (lf 98530627489893313900199942) (lf 134705744805900) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1007709) (lf 855785093665898508) (lf 1007709) (lf 1007709)) (node (lf 136348502523956) (lf 1071947978161602598) (lf 136348502523956) (lf 136348502523956))))) (node (node (node (node (lf 286731) (lf 12885426187) (lf 7453376409769309945894) (lf 286731)) (node (lf 88255274414894044026257412) (lf 8486529189186280128556) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12175328513094792527882) (lf 1103490770423824406) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 3211529) (lf 7231799298206673846292) (lf 3211529) (lf 3211529))) (node (node (lf 614411) (lf 864776894657495068) (lf 127557845844056) (lf 614411)) (node (lf 7449485359) (lf 864791189785149494) (lf 7449485359) (lf 7449485359)) (node (lf 66526963769429) (lf 7969624018563054534664) (lf 66526963769429) (lf 66526963769429)) (node (lf 3522861) (lf 6051225692985136201750) (lf 3522861) (lf 3522861))) (node (node (lf 10256777044238822162438) (lf 864785690750451752) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 135802505322647) (lf 1053947873035092032) (lf 135802505322647) (lf 135802505322647)) (node (lf 65428391780423) (lf 7453232278088559411208) (lf 65428391780423) (lf 65428391780423)) (node (lf 3342681) (lf 828750302701420570) (lf 3342681) (lf 3342681))) (node (node (lf 103914654638229) (lf 1053967664244621352) (lf 103914654638229) (lf 103914654638229)) (node (lf 106115557171361) (lf 136347495694422) (lf 106115557171361) (lf 106115557171361)) (node (lf 2023669) (lf 6124994649384040972300) (lf 2023669) (lf 2023669)) (node (lf 1026906483658555403) (lf 1044943975939096608) (lf 1026906483658555403) (lf 1026906483658555403)))) (node (node (node (lf 1597579) (lf 14227767307) (lf 118759604551722) (lf 1597579)) (node (lf 88859811120685952352403462) (lf 954865381221548084) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 7449862223) (lf 1103500666699710496) (lf 7449862223) (lf 7449862223)) (node (lf 3178773) (lf 828752501322055700) (lf 3178773) (lf 3178773))) (node (node (lf 647199) (lf 8486322014807327686684) (lf 1044943978355015748) (lf 647199)) (node (lf 35737416622121) (lf 8634031089679745056822) (lf 35737416622121) (lf 35737416622121)) (node (lf 6510321749) (lf 8781316786604770230280) (lf 6510321749) (lf 6510321749)) (node (lf 3391803) (lf 7305649325995941199894) (lf 3391803) (lf 3391803))) (node (node (lf 14563860617) (lf 126450682724392) (lf 14563860617) (lf 14563860617)) (node (lf 11585104751532957909018) (lf 12885688384) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 9076870068535266394278) (lf 7969786148149640167432) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3408231) (lf 127555698114586) (lf 3408231) (lf 3408231))) (node (node (lf 4228112407) (lf 1035922479140732972) (lf 4228112407) (lf 4228112407)) (node (lf 14161584323) (lf 15704342624) (lf 14161584323) (lf 14161584323)) (node (lf 2007269) (lf 7305631306099873546252) (lf 2007269) (lf 2007269)) (node (lf 125351036780555) (lf 7010555471708161441828) (lf 125351036780555) (lf 125351036780555)))) (node (node (node (lf 9463472261) (lf 15436144742) (lf 7305793455477668479024) (lf 9463472261)) (node (lf 1333091880732491784) (lf 126450682888244) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 48933972254741) (lf 1103500667102363686) (lf 48933972254741) (lf 48933972254741)) (node (lf 3326235) (lf 828759098391920660) (lf 3326235) (lf 3326235))) (node (node (lf 1543675923) (lf 9150449837458353291292) (lf 1543675923) (lf 1543675923)) (node (lf 3959873587) (lf 136351656640566) (lf 3959873587) (lf 3959873587)) (node (lf 1859683) (lf 6051225685288554807304) (lf 1859683) (lf 1859683)) (node (lf 3178821) (lf 7231916392896497319958) (lf 3178821) (lf 3178821))) (node (node (lf 972878685320429704) (lf 102261024309288) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 1564735) (lf 704584) (lf 1564735) (lf 1564735)) (node (lf 130857656139978) (lf 8781505937789120135176) (lf 130857656139978) (lf 130857656139978)) (node (lf 3375481) (lf 8781388857392947822624) (lf 3375481) (lf 3375481))) (node (node (lf 53330676293661) (lf 8412553061706957799468) (lf 53330676293661) (lf 53330676293661)) (node (lf 125908377182403) (lf 1103492968507588616) (lf 125908377182403) (lf 125908377182403)) (node (lf 206716307144792) (lf 1044926382410612748) (lf 206716307144792) (lf 206716307144792)) (node (lf 1026915279751708683) (lf 1044942876695887908) (lf 1026915279751708683) (lf 1026915279751708683)))) (node (node (node (lf 1122439) (lf 10469310492) (lf 909831590682116158) (lf 1122439)) (node (lf 11068532859376786292748) (lf 786484) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 52232775720983) (lf 134705745281094) (lf 52232775720983) (lf 52232775720983)) (node (lf 3227943) (lf 7305793440084505690132) (lf 3227943) (lf 3227943))) (node (node (lf 29139004465171) (lf 1116978477548617756) (lf 29139004465171) (lf 29139004465171)) (node (lf 11437512784544503578662) (lf 12482953274) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1876069) (lf 1044923083607244808) (lf 1876069) (lf 1876069)) (node (lf 3195211) (lf 7969876227838769135638) (lf 3195211) (lf 3195211))) (node (node (lf 18143888236565) (lf 116554675683368) (lf 18143888236565) (lf 18143888236565)) (node (lf 864796144299327646) (lf 14227783764) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 1958121) (lf 5903624713299868942348) (lf 1958121) (lf 1958121)) (node (lf 3383707) (lf 855785095008075808) (lf 3383707) (lf 3383707))) (node (node (lf 15235063971) (lf 954857684774584364) (lf 15235063971) (lf 15235063971)) (node (lf 98531217821735768159698950) (lf 1103472078591655956) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1999036) (lf 127555697999884) (lf 1999036) (lf 1999036)) (node (lf 100064618414134) (lf 7969786164642314584102) (lf 100064618414134) (lf 100064618414134))))) (node (node (node (node (lf 548899) (lf 9060483144) (lf 8781541983078813581350) (lf 548899)) (node (lf 125355869642914) (lf 126455380754476) (lf 125355869642914) (lf 125355869642914)) (node (lf 15772246211) (lf 1103512760656707606) (lf 15772246211) (lf 15772246211)) (node (lf 3326217) (lf 828747003763834900) (lf 3326217) (lf 3326217))) (node (node (lf 1155085) (lf 85768349843484) (lf 130857454469230) (lf 1155085)) (node (lf 4228243495) (lf 9150449851752004452406) (lf 4228243495) (lf 4228243495)) (node (lf 12691900403601495457864) (lf 5534689829625983565832) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 3309873) (lf 6051252714582900473878) (lf 3309873) (lf 3309873))) (node (node (lf 12282159251) (lf 94564442800168) (lf 12282159251) (lf 12282159251)) (node (lf 9076653869361651925142) (lf 8412670166292385923136) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 13208400238163494748198) (lf 8781397851398063046664) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3408225) (lf 6125057707475405668378) (lf 3408225) (lf 3408225))) (node (node (lf 846764701413228692) (lf 15435874344) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 869299194305052832) (lf 15301640278) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 2023651) (lf 8781325796003048243212) (lf 2023651) (lf 2023651)) (node (lf 10469212171) (lf 747687700915863588) (lf 10469212171) (lf 10469212171)))) (node (node (node (lf 7158066364012550996100) (lf 1106006) (lf 127556502716458) (lf 7158066364012550996100)) (node (lf 127005875364007) (lf 12482723892) (lf 127005875364007) (lf 127005875364007)) (node (lf 5704933395) (lf 134702523777060) (lf 5704933395) (lf 5704933395)) (node (lf 3293461) (lf 828753600833699860) (lf 3293461) (lf 3293461))) (node (node (lf 1433739) (lf 837755297430192156) (lf 1044957172494745668) (lf 1433739)) (node (lf 11215841098488869093392) (lf 1026920777310191670) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1826911) (lf 6124994647185017716744) (lf 1826911) (lf 1826911)) (node (lf 3162431) (lf 828753600967917590) (lf 3162431) (lf 3162431))) (node (node (lf 14563942549) (lf 864791188308672552) (lf 14563942549) (lf 14563942549)) (node (lf 104466222637234) (lf 126456722931776) (lf 104466222637234) (lf 104466222637234)) (node (lf 9076870067985174806694) (lf 882806691161735176) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3391851) (lf 7453376403172240179226) (lf 3391851) (lf 3391851))) (node (node (lf 10805829783) (lf 7084369473998944649260) (lf 10805829783) (lf 10805829783)) (node (lf 15235342531) (lf 136354743648356) (lf 15235342531) (lf 15235342531)) (node (lf 8121147447) (lf 6125057699778824273932) (lf 8121147447) (lf 8121147447)) (node (lf 1105960) (lf 855785095276511268) (lf 1105960) (lf 1105960)))) (node (node (node (lf 10000375941) (lf 16643981323) (lf 8781532981377116962864) (lf 10000375941)) (node (lf 1417261) (lf 116554675683380) (lf 1417261) (lf 1417261)) (node (lf 102762974726246480931749908) (lf 16443572266) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 3490077) (lf 7969786154746709934100) (lf 3490077) (lf 3490077))) (node (node (lf 5570224147) (lf 1053928081825792028) (lf 5570224147) (lf 5570224147)) (node (lf 12550824099) (lf 8412580091001303466042) (lf 12550824099) (lf 12550824099)) (node (lf 6778806307) (lf 7969687068957837836296) (lf 6778806307) (lf 6778806307)) (node (lf 3342661) (lf 882806692101259286) (lf 3342661) (lf 3342661))) (node (node (lf 10404098780955983101962) (lf 12482723880) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 96111964126363120197550110) (lf 786504) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 7315742821) (lf 7969885227341442498568) (lf 7315742821) (lf 7315742821)) (node (lf 3473785) (lf 7305658338692754096160) (lf 3473785) (lf 3473785))) (node (node (lf 10805829789) (lf 7822284272944942678060) (lf 10805829789) (lf 10805829789)) (node (lf 125908377182341) (lf 134705744773128) (lf 125908377182341) (lf 125908377182341)) (node (lf 136904835801273) (lf 972854491231895564) (lf 136904835801273) (lf 136904835801273)) (node (lf 105557411659787) (lf 8781541981979301953572) (lf 105557411659787) (lf 105557411659787)))) (node (node (node (lf 1122313) (lf 7084324429206577840156) (lf 972885284000301124) (lf 1122313)) (node (lf 97318390243469) (lf 15435874356) (lf 97318390243469) (lf 97318390243469)) (node (lf 65426780905495) (lf 5460866824533992112136) (lf 65426780905495) (lf 65426780905495)) (node (lf 3408169) (lf 7453376399873705295892) (lf 3408169) (lf 3408169))) (node (node (lf 10182981059645083369476) (lf 1116978477548699676) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 101717107957911) (lf 1116994970223116346) (lf 101717107957911) (lf 101717107957911)) (node (lf 13134604257418382426148) (lf 6493992579054663139336) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3342667) (lf 7969885235038023893014) (lf 3342667) (lf 3342667))) (node (node (lf 18143888187405) (lf 1117009263874179112) (lf 18143888187405) (lf 18143888187405)) (node (lf 1581121) (lf 1117009263874277460) (lf 1581121) (lf 1581121)) (node (lf 15973810352) (lf 6493920523659648335884) (lf 15973810352) (lf 15973810352)) (node (lf 9060483083) (lf 972878685319921696) (lf 9060483083) (lf 9060483083))) (node (node (lf 1351717) (lf 8634031084182186917932) (lf 1351717) (lf 1351717)) (node (lf 126457193447558) (lf 1103486372243030036) (lf 126457193447558) (lf 126457193447558)) (node (lf 3219847) (lf 1044939576550342668) (lf 3219847) (lf 3219847)) (node (lf 100062001020939) (lf 909828290939273254) (lf 100062001020939) (lf 100062001020939))))) (node (node (node (node (lf 1204357) (lf 1105992) (lf 8191327237512327004198) (lf 1204357)) (node (lf 1368103) (lf 100060390408244) (lf 1368103) (lf 1368103)) (node (lf 13624713357) (lf 1103500666297057306) (lf 13624713357) (lf 13624713357)) (node (lf 3260685) (lf 6125039689778361270292) (lf 3260685) (lf 3260685))) (node (node (lf 95118293049477) (lf 10469408796) (lf 8191246185913173721150) (lf 95118293049477)) (node (lf 12819243183) (lf 100062001168438) (lf 12819243183) (lf 12819243183)) (node (lf 14967005387) (lf 6124985639985762959368) (lf 14967005387) (lf 14967005387)) (node (lf 3473717) (lf 7305631311597431685142) (lf 3473717) (lf 3473717))) (node (node (lf 10805764245) (lf 1116987273641295912) (lf 10805764245) (lf 10805764245)) (node (lf 12953526455) (lf 105559559422016) (lf 12953526455) (lf 12953526455)) (node (lf 135805726957799) (lf 891787497708011528) (lf 135805726957799) (lf 135805726957799)) (node (lf 3539297) (lf 7305649328194964455450) (lf 3539297) (lf 3539297))) (node (node (lf 1302559) (lf 819749693805723692) (lf 1302559) (lf 1302559)) (node (lf 4765294659) (lf 16643981398) (lf 4765294659) (lf 4765294659)) (node (lf 1859763) (lf 7231817308207136849932) (lf 1859763) (lf 1859763)) (node (lf 3489988619) (lf 7969741127546529169444) (lf 3489988619) (lf 3489988619)))) (node (node (node (lf 2483101701) (lf 128649974775819) (lf 855785096081817648) (lf 2483101701)) (node (lf 1035927981531652230) (lf 105559559241780) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1745107) (lf 1103500666968145956) (lf 1745107) (lf 1745107)) (node (lf 3277079) (lf 1044926382947483668) (lf 3277079) (lf 3277079))) (node (node (lf 95668115947654) (lf 102265050841116) (lf 1044953874094030918) (lf 95668115947654)) (node (lf 12953460911) (lf 1035927976699232310) (lf 12953460911) (lf 12953460911)) (node (lf 1826974) (lf 7231799291609604079624) (lf 1826974) (lf 1826974)) (node (lf 3350935) (lf 8191102048734865047574) (lf 3350935) (lf 3350935))) (node (node (lf 12416458889) (lf 1026920777309929512) (lf 12416458889) (lf 12416458889)) (node (lf 104466155454618) (lf 116554675683400) (lf 104466155454618) (lf 104466155454618)) (node (lf 16712016101) (lf 999900281473581064) (lf 16712016101) (lf 16712016101)) (node (lf 3285391) (lf 738678302637850656) (lf 3285391) (lf 3285391))) (node (node (lf 12819095707) (lf 819749696624312364) (lf 12819095707) (lf 12819095707)) (node (lf 55530236715075) (lf 1103458883646619656) (lf 55530236715075) (lf 55530236715075)) (node (lf 16712130791) (lf 7969732107153134878732) (lf 16712130791) (lf 16712130791)) (node (lf 819749693805658123) (lf 972878685588357156) (lf 819749693805658123) (lf 819749693805658123)))) (node (node (node (lf 13221666949) (lf 837755296490520604) (lf 1044943977012838448) (lf 13221666949)) (node (lf 59926403964965) (lf 14227767348) (lf 59926403964965) (lf 59926403964965)) (node (lf 117112149942421) (lf 134704671424600) (lf 117112149942421) (lf 117112149942421)) (node (lf 3244321) (lf 891813891221798932) (lf 3244321) (lf 3244321))) (node (node (lf 14161191059) (lf 8412670146501176623132) (lf 14161191059) (lf 14161191059)) (node (lf 1387172460461703188) (lf 12482838586) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 15369789635) (lf 6493974564656153624584) (lf 15369789635) (lf 15369789635)) (node (lf 3260743) (lf 999900282413105174) (lf 3260743) (lf 3260743))) (node (node (lf 102814874558611) (lf 1053947873035026472) (lf 102814874558611) (lf 102814874558611)) (node (lf 106115691405487) (lf 15435874376) (lf 106115691405487) (lf 106115691405487)) (node (lf 13503516619794991923246) (lf 1044946173351772168) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 3219847) (lf 891800691847544864) (lf 3219847) (lf 3219847))) (node (node (lf 1335331) (lf 8486367059599694495788) (lf 1335331) (lf 1335331)) (node (lf 56629748359235) (lf 666609718919331852) (lf 56629748359235) (lf 56629748359235)) (node (lf 1121530463204868280) (lf 7231916387398939181068) (lf 1121530463204868280) (lf 1121530463204868280)) (node (lf 9060483124) (lf 8781623046772594769956) (lf 9060483124) (lf 9060483124)))) (node (node (node (lf 9740205138888510980100) (lf 774704904257503260) (lf 909835988728627270) (lf 9740205138888510980100)) (node (lf 96768634421388) (lf 7084387493895012302902) (lf 96768634421388) (lf 96768634421388)) (node (lf 1777753) (lf 6051162634893771505672) (lf 1777753) (lf 1777753)) (node (lf 3195179) (lf 8781541973183208931348) (lf 3195179) (lf 3195179))) (node (node (lf 14295474325) (lf 9150611967044938924060) (lf 14295474325) (lf 14295474325)) (node (lf 101717107859607) (lf 125356808634426) (lf 101717107859607) (lf 101717107859607)) (node (lf 128108474425541) (lf 7453223270889304653832) (lf 128108474425541) (lf 128108474425541)) (node (lf 3424597) (lf 8191264178321450680342) (lf 3424597) (lf 3424597))) (node (node (lf 10478164982626875817996) (lf 136347495612456) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 1441187619047604256) (lf 9150611997831264501844) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 974899) (lf 7305577262904345001996) (lf 974899) (lf 974899)) (node (lf 774704900767711243) (lf 7305766425083811184672) (lf 774704900767711243) (lf 774704900767711243))) (node (node (lf 29140078370853) (lf 1026915279752052780) (lf 29140078370853) (lf 29140078370853)) (node (lf 48933166948361) (lf 1103466581167652886) (lf 48933166948361) (lf 48933166948361)) (node (lf 3293443) (lf 7969885229540465754124) (lf 3293443) (lf 3293443)) (node (lf 102260353220615) (lf 1071957877524906022) (lf 102260353220615) (lf 102260353220615)))))))
set_option maxRecDepth 524288 in
private def p28728 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1762232c5b108c90476038811c814f024405345098b5e1422283c5af0a0d11ae2d8846a88cf16c423344638b62118a234c5b108d1176e2d685da8bbb16b42ee416b812605aa1fac07507e944362df910ca2df0ecc87846458196068404580d102de45bc306875d0c8a055a1dcc4df077145ee8bd807ca3e7095c10a51f1811603440b78154a3df13a401b46958d3e1a2e3a2868a8c2318443a68695236547b6064916ea3d70d1c13e42b5851a032c1bc82b48c7b1a043a6863d234b06ac03582eb23490ae61bc82b887ef01d41fb51e9837612fa35dc7130d75479e7fb82eb1db5451e0d791468def1afc37b51e58eba19128f1c0cf0215478604981c1017d477e10190da8c5307ac10d40b38c5202ca8b3c0c322cd46c603591b0810f009c01080868cd719ac04e46358e7e18d28eec1db0735476e12b82b6a3b30de40e951d7812602fa8eac2a5017d474e17585fca3a3009405f51cf8db218328e6c0730a520fd28e5c41d0501104e1d28412a2a7454c059513b852244ea8e4c6db0ddf1d7c37751558166455408651c786160dd28cec073233947161759146a38700ec04e462b816618ac38987410ac547068bc86808c4f189c05951bf812a46f615380be8c4f189c8bc80808c5b18b405951bb80ce0432209c54708251d261a881d28c47188c059421d843a08aa339c7650e921632310c6210ce546e60338245007e01f28dbd1790d2946d606382470516451a8d9c3790575451e033915f0e2619cc1148013000a451a8afc0670c2a19048af5153a2a608b28d8c0d50352023419582eb02aa46948d7d1570c9117de00c80b30bee17d2341c7130d0546b614082168dc71afc371466b8cd602ca312c625016546ae8c98380a2f745ec0e951a985820a028a6c1eb229945fe02e917ea34f45e430e51a581aa042a129c32b04a5468e0528282a3430234129519f85620e028cec29d017d1abe3b286aea33701bc028808687e301d41d583f0a3331a0c310c7130c41465e13b82c2a32b14a48755169812209dc8b451938ea61b128c8c29d0471463e2e5918d8bd61d443b28762a3171a7c33cc7450cf1462687f84c6a30f16dc2e551858aba15da3a9c7550ea5460e31580b28dfb1d9437e46ad8b560b2416f460b86f6182c356518185920b72318c6310ebe183a8bfc1eb042945ce2d582c922e519f63ae867ca2fb0794288822e8cdf1d34337517b8cbe45e63a68610a2ef05bc0e9516f80d6091c8b7517580d202cc8aa8112a2e70b7488a832ea2e31dbc35646938b560b7489785ca8c37186c34982b6a2df00f403e516d8ebe186a89cd139056d43762c685eb21ba1d1a8b5c4f7227f163489f8720a2d30164053467f8ebe19fa8a9d1530cdd45860359160a2cf06840b880b3013619ae311875d0c3118060628261056d17ce048804f014d001e33586730be6180430686e1000d459631380b2800f001c04046dd8e9a1b728b1c6730e261b828b0c1e50455457e03e80030215014e02990e8a2bb186c349c75f0d25456e04a80bea2b3455405945fd8bfa02ca8abc74d0c79455631e91538e9a189a2fec5fd0c511a5e3008696800f001c1f446398eba18e28a4c06922914546034803f018e453e03e9137816644dc306514d854601cc17c82388c971cfc325463f80de013c04345fd8bfa18fc0855143a28619aa8a5c1a902151bce3ae866a8c8f1d7c32346d98eba1b622fbc75f0c49002e0ab86470c9617dc2fe86250de602cc005840ca293035405986250bee191c0ab46718c7e1cfc3385147821601f48a2c63922871d7430651418ebe18c289fc76f0e8d44f630086728e6f1d9439b421d8ce602cc300862a842f085c010821ca2770794114513981661a4489bc75d0c4544d603982a303d608ea3b0c023006a085202ac05521d10dbe3b085ea86db0dbc05e836c8d570a9c2b646098c121aaa88ad1150d5944ce0f881f30b4544c62d985c8a21f443c356512f8ea21a6e3b2869a8c0b1d4c30286c506f544b62dc83e508f144ae2d683230bb944a60e384bea23717ac264911b0ec5449e2e085ad06421772303c71b0c0e1b241be510d8b5a4432360c1ef006d182e30586c0a24b0df417891238d821a963b786a4a2430d142f7511f868a44762d685eea2371d9438b5119839e0df288bc48913fd1a7634e837d0c0a1b1288ac76f0d31444e16f90f38bd643cc34e5111858e089417746ff8eaa1bfa887c76f0e9d443629e85d8a21711e437d87078ede1c1a882d1050b4544263aa869ca20f0afc05f5105806200cc27651038b22437a880c5c9098a43fe3a987550e31140e2d78502a1fb16a4241843308a537ee6fd826120a543ee1a1833c8d6f1d7435b50f9868e17ba87bc6df0a4b1cfc31f43f387e6146e28d85250b4543d62f5872521e71d543b341ef83da07bc2d150f180ea0fc2877c0b903b9177e2d685dea1db02f40ee50eb80ea0eac1f950e980de021a873c5eb06f61d8c3b286c2a1cb164c871c34b0bdd43862c990df869217ba86ec76f0ec1436e2d285cb09ee43663a887238eca1c8a86bc5a10b3206f40df8316a1ab169424985ce8b9b16942db85cc888711042218036a1a716942e6857f05b943462f182cf06a20cb2584cb090912122c5854b099612124c58f4a9da1a22a742498ab4a1a312242458a9ea19f089412545c98b4a1722866c3e50801) (q (ReplayFast.packedGroup 6 0x45560349154a35f06a40aa91af02194b4e12d81e523414b46030850104354b3e0308036a59b170c2d1505987420e7c82c52cb8512078c12c8254a59306f4070811ca2b3068c8ac8110a58f12bc26287170e321bf43a984550afa1722362d1090d894b161ae82d1066d4b0e052819ca583134427b52bf8866120422a52bd8e5a1c828b5c4d122d54aee2e0853f0bb54ae606d816aa56f194c38b52b5887e118a959c3b307ed4ac62d690e2a55f17642cb8504a55b14fc93452ab8e0a0b1c35182dca5531c0c3a352a7887e1192952c55724c94a8e37e872309ea161c22952a1887e11a294fc0a502c6066a94ec43f25370f4423447358df21ce42a646878e6a1a1a94cc3d10a0d4a5e25b84a8a51f12149478454a52b1064253529382c612a2948c4e1006d4a3e38187590b914a3637f8454a51715642a652898ea21722943c10308d14a1627084df006d497e258925ea507123c22a80ed033a4a060e484cca4ff10fc253527d857a02fa93dc3430bdd49e68c9837ca4ef11fc2e4527581fe1192939c0f1030149c63478270a4df0ccc2f7526d827a065a935c5eb0af21722934c4dd0a090dbe1b782c922e20cc2933c2c906614996047808d24b5498e8c685c8a4c307241cb525f8116022492ec1cf02fd496e269854c8dc301ac37086dd227a003e8b2800f0455496604784290c453cce00f82149d2b017410d4e919d2206a492c4e919d2a3a440d88f329d2b06bc0d581b31d2949660d681ab1dd102061f491cf0101495e0dd80bea4ab010c03480c324a21d2c929c6390c3149460bb809886af0a341bc8356a49f16bc10d524d89c6153a925c0470cd5492602083fb07d2473c03f5247a48a416c1ff904ea48b0fec1fe9052a487490c67480c11b61490e06380c3191949060de80e102d548fe0d782eb021545460648247052207948a8523d82d603a42534bcf979e17ba8f7c4eb23dd13b627685a2a477091489d43b7876e0ed42d1523985d646943388228a3cf0bac067913b0ce2042a837d1e720dd48de325861f013548d60f091b9228608a2919c38d0bdd448e891837aa4631374281522f85420b0a916c29522c948ae30c809aa45309e42f7436186c202fa913c29f244b071c05f5223838e46f2334c1e304aa19a4105522189c6155290fc39f07cd487606c811ca437070c03891bca433075404d916d0cb9485e1d883d8861f0c3c18385a2a42b13742aa52138c661872908d1e502ad483e164832ca41b0b941b5520b806a086a904c62f0cb603cc0e9920785ba1a6c361837aa40b0434901c5250bf5480613d85eea3ff0b9429f8326a3fb0b94193411388ea044a8fdc44f01e947e608691af02ad478e07a91c38c6a17ea8e0c0270429454612d803b22a146ee30186988ed31da434051b580b209ec8d9c191014d45f61538372a2e714041ec51638c3a45e403e515387560f628a8c255238201f28a4c5eb0d960df21d8c3b1075e168a3b7c07d0edb45148a546698cd21a023b5c60f22da026a3b4c66f22750c6e0c885ee86270c4c2cd831a8ecf458c1f44765885e158a3b1c1ad2291002e047800a8cd70224335421d80d608723afc06b22a50fce03a83f2800f01b4003475d83464542129c08d04a51d5614691b28827023c209474d80da45f23a5c1a323c51d1603a80be8e87068c8dd4741834646d239fc08923851cf62f191728e4b017410a408180ce020203ec06700f9020e033808280ff019c03f408580ce02122a6c5e10a99152e2f0854a8a9317842a444f98b4e13e227dc5a709f505560458154845301ac114409d8112027212ac08d04a9055e045815682b3022c0ac43eb80da0faa1f4c06d07d102660448098881f023c20743e780da0f9a1f7c06d07dd0fb603683ec845f01ac117422b80d608aa116c06b0459044e0348112821b01a4086410f80d2043a088c0690221042e034810a881b023c2064411811e104204dc08901350b862d582e085bf16ac16f42e38b560b8a22cc5a908b1115e2d4845688ab16a422a42dd8b560b722e5c5a50b950cb62f1832c8663178c198432f8bc60cba2e7c5a50b9d114e2d4845289fb169c27e44f58b4e13d227bc5a709ed1c263aa87088d531d54354471d8eaa1c92388c7650e211a263b286888ca71d9432945f98e9a17e2334c74d0cd118ce3a686328c471d7431145f18eba17c2376c75d0e791b363ae86ec8d971b3436546a38d9a1a8a347c6cd0d1d19ee366867a8cb31b3432c471b8e3a1c6a381c71d0e051bae38e86ea8caf1c7432b47398e8a1ce2398c7450e611ba63a286e88e4f1d1439346038ede180a0f4c76f03d11cd63b787348e5b1dbc39646bf8d7e1d0a38ac6bf0e291c3e35f870e8daf1afc36b47138e261d0221ec73f08791c3639f870c8cc31cfc33045f58ebe17d2368c75f0da1199e3af86668bd71db42f547478ed617aa388c7630bd51be63b485ea8cc71d9c2f5458d8e961632301c7470b1912d638884b4887b1be421e41e98cc607a200cc603003117fe2ff80188bf717ec00c45f98bf200622fac5f5003117c62f88018a2f7031c033917aa3ef0cac0d5829306ad47d603381a10192091c01e816f22f544ee035913aa2970354034914aa3e306848f8519180e646428c0c5ab230114162d78504847301cc11c424180e6090211ec073047908ee039823a847f01cc11f45d98b5a) (ReplayFast.packedGroup 6 0x3c4e97c8f1302ea36ba97cc17702de3682961c5ef02da064404d8dfe88f3162c2bf8478a49310642a7521384f20b0a903c2eb052e456284ac493090e20d2846c1cd0939418e22d849ca0bb0e94206501f83524be2780c7511dbf1a6c16e4ebf840646026acd3390b9d32666a58c9b18ee05c464c4d4b9a9631f40ba8ccc9a9705dc0b78c7a90a7081c2ad84fc909f026c90980f4909701bc0388cbd0352068c6688ce1030e43ba423c2990516350c2b88d24800b005c002808090330d1440c482d8ab64d0a1cdc34705820e6a3d6c53d0f59206e2e083210bb520562198452902314fc1ec47fd88e23a923f9c39f24911fc603a807300de34343f7cf9d04923fb23d8c7b1102e120c41847b18902123440a41cd8baa07323d2c243048a34ba3d0d33305b9074603a806f1ace14446ab41cd8f620c940e681d100e6407c0388f01106e1fc43d880bb01720c8c3d287a105d60dcc85247a5848e43242ba906283a3073441b87f10f6201d403980710fe63afc77c83fd06461e943f7910d03a11fd636883c68fe71ec4192807300ea20dc2389013039a1fc43d880bb01720c8c3f987a105d60dcc84f47f380e601d48098247218615d482e47f180ea01c40378d63198e11c46ac47e986461ea43f987dd048e091417587d985d2481a3d8c06f0baa34fc0e685d500e201d484690831dbe0ff423888148f5b20cc3f982250f51175605c84be88f701c40378cc705d6352a0e6c1cd0bae02e403984bf1ff6073423d80b9097e175c03a856f2106144484a447b839a175c05c849b097e00a400d853d0a7e206c414884707b20f0c83c41cd88fe126c42783250baa0c8c09e81430f5a1f643fe81cd0f6220da0e6c47b03991ec62de807500e61ec429984cf09c6210c41687e91096214c2d484af08660b1c40847d98a16073411287f50fe21f643f9484f817212fc96185db0b7e20dc40f83e5109d4b0e03a9082a25b0d2c0528284a1bb0d2c961481982c6065a408c5570bc24372405d3230d591fe6039806f1a123fa41248f9a8d53091c1228fac83a3089440d41cd80e601bc0e6881b107a20a441987f9095e10cc2de84c50e2e1c6437e870908a611e41fd8d14839b01d40398071101620544188775104a1fcc40487dd095e16ec1638f5b1d82405471f84c503a2073406783e30e324554354835505dd202e405881710221f6625787d90989202e03a807307ca40523ecc4330e2e1c6434d86fd0e12114c89683bb0fde1f6416382dd03ee080c284881888f720f441487f910161f9425782c7098a1c5c38c871f0d361c2436582dd04860dec41984330b7a0bac23d47b180ea01cc9bd47ad80ea01cc3d587a90f4a1e9c2578433098a1c5c38c86fd0e1243f489683c30f621eb49bdc4db0a654de603a806f1a724dde1239042a6eb006c013821aa49f17b49274357834a0d5a9b9c28b0dc14dc6145821c800f001c1155125835206ac89241f58b3a16840fa536f873e0fe41f3536d83c24dae14c822aa6d314a498153679eda091c7ad51c78546471a9b2c0d102ea055a9b1c28f018a4592997d13304711bd6207855f0e261bd2009c32b04b64cbc0aa800300264662997c64d0c961a0c30f8253000a02628fcd121014d0d6e0d9829b06b546661449198845f0a441174675835203540b791f884ab01b4288808f0a8e079412a822b05674cbc33a425585660954342932f8d7e157a159c2b3265e157a9b0d2790b9d4d7e0c592b8a58b0d04962479d8f3a1eb40ff87e08f3b081c100879ca6bb1d4439184f4a6b70d042f7535987864d5e26984f4a64f15f42bf9326a5470f0c95153558832108a9a9c4dd0aa14d461a580a505014d3e2ad8201056209ca83ed07d1a860fec843532b8b564caa9a6cd091fe60fec7fa534b8e5619ec12553499fc63fdc2a38ffea68f198c88482dca68b169424984b124c5374e1308dd2a687080427e53418522188a99fc5bf0bb54cf697184c6a6771634711c70308a5385e7118e1702e235e299cc7510d361ab298ec09126394cde10d8282a66b13dc999c7270d3d46a61a391a8a6630b1c16f532f8e26460a996c1ff265743cc8c053298b5e17ba7cbc4d309ed3a9e7d38ea705d63e5a990c09501264c82993c455264b0b7c991c6a30e094c8621f84ac9e2f007401682149d1f3c5c1758e8e8a3314642d1524fa49e0a0a359c7390d654c7e37c872709e94c76141931b803a00b410d51a9812246a298cc5e30e214c562db9314a62f1abc353530b8d464c2a98ac2f1262717247c0c6090eb53cc616491129beb3cc47c081711be94c460ed8394a51b4a34331530fa552114a986c5a50b921d4439187110b0213da985c75b0b954c260ba8db2a28b45140855307853a4c0a133c5ab0d361c4413382e2a60b45c4196530383d608ea980c06b03c217c297fc39105854bf621483a50a220fba97dc51107d94be606a9154a5ef023c2138622a5eb03140658c7ca5e706e405f52f1a196408428890bea5df43642e544fb89a613ea744ce4b0a8e3a22976c6f700314bae145828f1c81466612d809923324682974c547081d4b9e14f836aa5cb0a7c16152e38e361d1a970c0c1007607740b6809aa5bf3fbc81180c9085245528fdc04b23f54b762a38560a5b7106c6c052d9854608e2318c3ff089e18c403f52d7819e03546b646318c6203d296ac5f50c1d))) (q (q (ReplayFast.packedGroup 6 0x6c6b184610a720f626b1c3fb00e61eac09e8ff30aea4e1a415c82701ae0e3441583fd1c2a38a470f482b817201bc41584bf1ac538ce1f288309c4301cc7104e1587f601cc85990090aea0ea4922482781ae0734420807500e601bc70a8827092242346ab9011217e15d41d4905a9c2b38d41c68e3308fe385406b81cd108201d40398071027a04dc9c48ff51db23dcc41887df0aea16d482185c919561d0271ac38d1c6601d4037813d1a7138ce70a92b49c5301cc0138e2d1c4314343d54e1581ae073442083bb1056100437386e90d361d5c2e487df1c1315fc16f482b81ae0734415884099571d4434d93309057122c41845358ea21bf422c438d8a6a38541c683fd07f6035c5fc80730fa215d471b8e4f0753091c3d543a78112023c63b841f194d0bb6288829922ca1b741f7801507520e9c8ba82ed05d217562e486030e9d0e3603785d481af01bc06b838d0bab175465547db80e201bc64b81a300e6327c03a8ca500ca15d42b78ca1195e4bac065842d0a221e441f78011002a45523c8c6df0dba14948b2800d02190e369c680d700ea01bc1c68d39027a355a1c6c1cd212a0e3233cc69f0cf209321c6c1cd01ae0e34039806f0fb6342467c8d410ade350c28887910a724dd23edc0d700de04f42ea8d6288bf134c2ab84f6871b035c0e6838d212a01bc22f8d3d026e338222fc13d026a33aa1c6c0d7039a01cc037845f071a15cc6a08d151a62090c3da8493027a35923cac4db0a090e3603785771a82073409e806f071a2f5c2f7438d871a02ec161879506961e023cac06f0926359222fc0d70ade15d422f813d0dd701cc038806f1a1232f46a18d2503c2068c21685110486032c3b9937088bf035c2ba81cd08be1bac249848d10551bae039806f1a2234bc121938488bf073407f845f256a0eec3c084930b9e102437587588f031e540e7880c88bf16c42f780b926b64d7c95a841b08be12b2106c08b22cd035e70480d7027a391206bce211c12009c71483fb07fa035c96385cf0ea21d64391869b0e36132c26285e9096208340fb8e2d05c64ad43ed420d80e614342b78575189a083417187db01fe1e02106c0c700e601c4032803f041a40248118ebd08360a3c0d1807d20324964306420d841a3bbc782841b085a144477e936d074a1034333c6ef0cd908360f0828b007e031c3a0807d05d2183430782df0de6199c106822b09a213d2626c07300e23fbc82990671da63ed420d842d05324184426c08f0eb9143e14b91c481af38a41fe83fb1c42382472281cd00e6009c626884d01ae31442878e2d8a023a52628c56f2169313603980270a723a54287c7b50a1b143412282490aea3fba286cf9f048e15d47da40d7885a15740e6877907fa0fec03983e50a22143428790090aea106c7f79019051e1f9c0398fef019201c475e8c4d18a2019409a8f590346456496f82c701ae46ec16f4e29839a425471081cd00ea01cc808856f0aea430482d8299048e1ed403a8073202215d482d8247019201c477b8c6d017602e42e787510eae1d6434d86e90e36100426584c50082068c3a084b1238a0b9417485ef22f6427416f837706d60d143c04e1f87fa387a710ce091c8a38840e6909500ea04f485f4e2187fa3914704813d1c3f17548644791909a4b1c2e788290eb203fc38d879109621312704ce091c2b17547454e0b8d360b8a29ac0b900ea12fc73d45318a6a165c2984e09839a382484a80750aea394c0398e3b048e382a708c41d1afd382e3da85cf0eae1d64374871b080213141dd84af25421e9a704ce4507f60ff43e88bf98052006c2d885af07b22fe23e8c56f0fa201cc71c8e750a220a642168e091ce20e9437a85471c9138260398e390aea394412380c91cea0a6420e8d7d1c92096c8b086210e7d1f462ba841b084217bc70887d11c123a040a18e0a9c13382c0a18e571b063a248a88e4a8fa302e4039807100ca009471a8e091c7a35cc06492eb084a00ec3e8825706960d1c335816b03ba06a40d18f0c8fa301cc7208e3d0aa638cc12d85470fa1384605c807300e201941a2834103ba382c70f8e351c1238f46b980c703464bac212803b0cd6096c7194e0b80e201947058e151cb638b47428d890192091c14581a3011e109401d914e9c1701c40378065085a382c9218e291c2239546c081a3048e022401d8e609c17144414c842d00e2019404783a50dea151c7058d751c86388401d80c1048e068c730c07d22f24d8a722c07500e640bc72f8e3707f63974732841b0ade39847338425074a0a6428886f50a8e3912817d079026e01d4039938b271a3fe484083fb0ade41dc848841b085a0a642889089074a1bd42a3902ea71b073484a538ba11e0ff4842507980e201bc0a781cd00ea12742309079271341ec1fd9084a0f301cc2ba907927020fec9c4507980de01d42b7907d0aea02e483f84bf20f141fe03a807300e201941fd80411fea3b647b990430532031c0d1807d0c1a183c30a925922da1a5c83f82bb083a073c04d8de8a7133fcc9c3c247208145ce014801b22e51fe635487f8a70b1ed496387a6a6e74dcc00883eea707064c053538180ea01cc7fa93790aea42120c5c0250036062c082537f88c212729bec0f52687112424e53398a024dd297cc0890076026c30e861922f2455c311807d0446042a427c177109d) (ReplayFast.packedGroup 6 0x1ddc2eb856f0aea101c6ae8d2b0dce1b94374829901961a6c38387570bde173c3bc878105ca17f43da87e7085e090c23c82dc8f0301cc03a806f1a1a01c466080bb01721fec1758d4707061eac3c0477780de01d46ad46eb8a060ea62ce846884ab0f443ba418f88de062e243848b039a210206bc07500de035c0c783a903161bac12a806f027a32b212ac07100de050c09e8c97193611d43ed418b8752062c06b807500e601c403780651a72342465e8d37085635040d88475073e15bc2ba884720fa349428883ef0dc61ddc643841d1a76095468d477781120a2c062862c8dd704f465243a9831e01d403986eb07523fd409e8e3a87531bac0c783a90eee01d40a1813d1c4d1dde375818f00ea397c09b8f7287531eb402086eb0316063c06b807500ca072406381a707524e249c0856f0aea01f4843907f0c1a10bc14c87770c450ea60d380c700ea019409e8e7d075215bc2ba8e7f1ca610bc123807d0c1a4bdc3118e77011238423a0c2eb0e811f46130809c8f5b01d40c586eb20ea063c09e8e6e8f570d141b5477589b6140a3b1c7570b9d1bae1fd80d70856062c0c7807500e601bc03286eb036211d43b193891fe615bc2ba907d20821444064824726e620c23b1c18f03160fec23f813d17f21f4473944bb89761c5432146eb80e23b5c09e8e0e85db15d4820418b8316063c09e82ec874f01c403781a7036232ca176c06f05da062c1c683bb031e11fc06b8071074e11d464b87d11c250e9e06b82ed03160e341dd818f08fe0e9c3e886ea8e4b02ec91992290585086628082188dd70e9c215807300e2019471f8e13083610840d88e831b0e023c37592fd1d1a15cc4188e588dd7030404780731c7e019436e9165052239321d3c06f085601c464b83a7083610840d88ca718ee32b40378073193e01942b78575195e328497e86dd26c50ea603980751c760a2c14c8e530ae239fa176c18f01ae12dc0c5841b05da116c25342ed827a127403a85d71cf9062e1c680d700ea0bb420d83a91cbe062c25b84aa8a6b1a8c17143a985da01bc0c783a9194601bc6a09173026e15bc2ba8cf90dd633820c5c18b0bdd0ea606b842b0842106c039807100ca0ea48458ee11ffa37bc04781b108ea030429a8831208d14d60398ffd00e23b8420d908b00ca15cc84b82990f224bf21d4c02900360bb41ec83bb031e11fc8b9853f0aea1fe43d387b50f56173c257853485db01bc0c780d700ea01cc03884611946397c7068e371cca15d41768e4e83a316d42e4418f8e4a035c0c783a903a10f8e2e5912f05bd0ea605d80b900ea01cc03883a90f5a15bc1f18e7920b631b477b901121820324123828b0bde06c421781351f1a1d048e282e5213a0e0c1b583430666358c81c8f391bfe02340b8876287c71eb42b783a907f639043e8813510660f8c215807300e2009c75e900920463d6423a8e2d051e1dd4286875d1f3d0f8e06483fb00e20194013824705da3a8477781a71c5a10847588d93007e0f8a419c3fb00ea01cc01392471ed638b42868c4c90630324123828b0c464554306800300f91eb61d4807300e21eb4832902105da3c0a3d6c3a900ea01cc038806520b63bdc8088e61019206c4123828b0836108485d8dff25ee00ec3d4c60d00f90ea603a83fd075220c43d484c11cfa04d47c743a987fa01d4039807108de121c76883a91d751ea603a8073106221342608e3b026a3d5a0e8c18f00ea1c9406b807300e207448408edd1ff24114176c475048e1ea20e8c07501ae01cc03883fd1db23fd49bc846f0f51063e06b807500e601bc5e581d11a72342469e8bc908da3504038806f106217bc0a78493031e20d487791270f5907465e5872501ae01cc03781d1026a0bb42368e71106221342608cda85db01d4038806f1cf5074603a807100de34bc6ab8cc5085606c423a8d650eea01bc5e880731a222f540388cc500ea355c032856f026a359c0e88ceb1066032c88682ed10692f2e06b807500e601c40378ca51946325c64f8ca908ea32b4426c831092620d419187ac8e4b01bc392884d0aea32b2426c725109a0ff42ba8e86909b01d42ba8e7c8e4b035c5e580751cce394403a807300e2009c39281350aea15cc298884d07fa408478190cb08ea1444419484d80ea398420d807500e601c48628fd5202a3bec7c790bd085e0a64122884c9ccf01d4038806f1cce04d42ba85731cea355c73dccc119ce11bc26088309ceb01cc03a853100e201bc7388cc51a22074423a88329ce301bc2368831098233ba733c06f0aea3502730d0af07fe42fa5e5c0750bde0e345e585751cae396e63683ff18cd395e1fd83fd2165395623a88309ca315d49c54e4b8a224db2724c1e5043939162ad820705c6390e99984fc9c830e346344e3d85224582392c2750e4938e612292349c6b38cc064807500e63e746e5803f0e7f09848b1873e9c670aac12387f09c5306bc8e24e15868605aa1f1c28b03c209841f14d6380364e0a1f1c66b013a0f8c30e866f04552f2e03a806f17a62f341fc8bca907b090c9b8482ba6164cc2413c6e908110e36014801b0b6216bc1ec40d781ae209c1c68e3310790e3606b838d104e20ac70a8d6300e601bc7148d090aea14e469287ab04864dd467c4e29905604f41c64e159ac601bc09e8d409ac7073403a8d63027a4dfc9c44d638052)) (q (ReplayFast.packedGroup 6 0x30410c9389084237ba10cc10f019203040c783fb0aea41042108dda821f035c087818f07f601d4039821927123fcc8f682ec8433035c01e810f00fa08642ba93390ff108661c682190836422a10cc18f021e035c0398ffd23da411c0388ee1019e00f403e8065011e10941d282190c7648fc83983891ef61d2c0d1878d044645921c4c0bb01720e2c0ee90e3058508660398ffd00ca0862087c18f01ae00f403a807300e20194307810f27123ff477080cf0836422c1d282198ff640c2087c2190f321834376818f00e601c40878eb70ade106c2ba8ee31db63b342168511051e157c2a38ec4821f0e3430791410c1a18e406b818f00e601c40678389083617bc1de810d021e02bc0d487ab1e561eb483747ab8c1a1b3482e43bd81ae033c0c7803d0172009423a81cd093a112422d80f502da43bc1a0816b09590e2603780d701da01c40a6427b836211d40864219831e0fec0398ff30c1a1bcc03a806f0ade15d483e90410a220a3c12391612059063e06b80b900ea01cc0c7803d04f6086462e8ff507124e242b793810aea421c821828f019247b4307861522da1a5c15d837703ba05b42f7809b032237a21c4c0750432421406b8219031e09ec01e8075017210842b78de9270215d484380c100fa410c147860f0c2a45b434b82bb06ee4b8210cc27b031e035c03a83bd1796086482f80750842378406080731fda0e2430791b926723eca1c4c0c100ea00f48b6809d26723ecc12e902884332f2c13d80d7031e108410c80cf017201d403987ab1c0240548f6860d0c1e18e48b6923f21420e2497047ab84320ef43d593390fe11eae06780c9071a00f403a80bb017201f4306860f0c7245b499c8e35051648fc6078df31b7a0e2491a81dd05ca1eac2f74c0f80ea02743e8825b1f510866064803d00ea01cc038801b004e3aec123807d1df6183c8b684211b22027412b826104323aba5fcc26101312f2e13d818f1796035a5f1c3c3090642b25e5c3bd17960e2403a807300e2050c92380c917f20ffc776900517c642625fcc0c900ea01cc0388ef7202242745f1c247051638a25e5c3bd007a01d40398143248e032472d8bcb202247b4307916d00ea4b0c8774bcb819200f403a807307fe40148f6860f22da43bc0b685ef013606446fc43bd979615d41de4bd584ea210a5e5c391017217bc0ee834b01764bfa33ec1af0a1d0ef603a8c6e84f701d413d83bd1ed201d42ba8f8e877b035c03a827b00e63d5c0c780b9004a47b4145860d0cfa0ef40b68bcb1b5e3c4c0b58f5f06524b4a5e5c0d7031e09ec03a83bd02da01cc7ab91ed0c2a1a5c14582470192006c8ed80a6877b01d40388e9f019e01cc7ab91ed0c1e45048b680c9007a019407a8bcb1f0a0ef43fd8f5e979701d4210809b1b5d1ec60d180cf018e00f4032860d0c1e184c31c8623228219843a180f503aa112425c908c8f3b02ec05c833306d51e6606b80ed00e201bc0a342ad8172009400d818d1c2a029a13dc0bb017201d4038827b034606840d28ed91d263b9415683830c8b0ccc1b842ad84f6068c0388075181e17ba13dc18f01ae031c01e827b055a19142f7478da2ae033c3a582210bf11dee3ed91a723d91916076807500e216bc1c68c0f18ce2f8c0ce80cf02ee213c1e1878c855b01d421085ef0b6216b463383ff093a31b213dc18f01ae031c01e80bb017201d4039807100ca006c013827b0f620ab42ba86451d76372c7f681770fb638d40e9861d06ee0de48ab821520021d2c1a1920c8c8b15d403a80710ef64e0412382450fe23784768864526ea095c1a3853f23fa49523bdc0c7007a02ec05c807500e2019403e860d0c1e185431c91e522da1a5c3ed8d911bc21d2c3aa828b05760b946f9837706d60ccc194877a855b01d403982ad20291dce99190fc855b09ec0c780d70ee60ab23bdd1f11b411dce03a9381048e0914322905f04ea3f52322c5ed00ea210c4198fb2855b031c01e807500fa183c8b687db1c0109ee0c780d7018e00f4210841d04f62f2c309866103a60ddc01e80c717961834210841d04f603b403a807300e201bc00d802717aa2fe43b9877b21ba06340a38799042a313415686451fca09647ce4645818e01d43ce86451e3d1e763ce923523fe1422626c07500e601c47f68ed1209e3ecc067905926012fe62f687790fe12f5605d92128fe338cc03a87f117a309147d94bcb8bda02ec03e93810ef22f2c9199212979738cc03a8bca8f63063c06b80c7007a197c8bc807d0cba45b403a85ed0f62494412b93811066210c7198bcb8fe246e47d9484380364702419c0bb24660b0a3d8c07500e6372c8f68de10aea380213dc16d0036029c0b780c7007a02e403a807300e20194012827b068605ac79b8f1f1e4e3cd47928e93074246e406787fb0c1d063e037807500e2330406b8d39031e1ec467381a3019e043431d806f00ea339c41980430096322c2108d50906745b4037807500e2330406780731a1a01943ed8c8b0842354420e88331aa91f6e0bb87da90670e8468f87fb811a07942fa47e780861f6e061809a8f6301d403787b10286355a3d8c7b101da11fc95388248f5b02e40128187066605aa3c0c17724311de600d8027240208523bbc0430dcb030c427418f81ae01bc03a80711982033c0398d0d1a722f34032818f1aae050c67381a31086) (ReplayFast.packedGroup 6 0x1cc03780650bea1eac0f281e319e51eae039806f1a0a078467a47a78bda006c1a191f88f171094067807300de342c6728d2919a6068c065828b02de002a3a1c1a30196455239fc2150a0d143628682268abf01bc6a5807300ca336c66f8cef199a4bd414585d703520e22286c5ef07bf16c42d6849c877b0f7c1de808f00de10745e743df877a02240378bbf0bdd0ef6044808d00de320c045808f00de0ab420e8cd484f318ec13c86248713033c311862f26f90ade32f865b22ae188c13cc3e1021908860078227021e063c11080d6845743dc1f7422180de15d45eb857300e601d4298814301e603b42f78221093607342868475077a20cc86e80f10f1508860378bd7246620cc037825704f20c9c1729255192503ce037857519dd003e113810f0286063c06b83fb001e03cc2108f89044215d47b3422180e610847aa8c2d00ca03248f6828b0c1a15bc20e85ef1f163e1c156925903523c42079c00f031e0fec06b803d044e043c0a1807301e63d6c7aa8da72672030479e85751ea2092439f40f3801e063c1fd80d7007a089c0878143019e03cc11085751f1108860a18065071a15d46da80c104563d342f78275106503ce0078227021e050c0c780d701e6088406080c91b51088620d8143044200f406780651b523db411593391e81088601e80cf23da091c145860d0c2a1a5c15b82211b6a36c499c808f074a4c046d24221819e00f4032822b04b63cfc99c8f6281e7003c0c783fb044e043c0a18f67048e1eda007c0c7031e0fec06b803d044e043c0328221001e03cc210841d071215d42b990b1217210941d2851105321bd42a390368713107421081a301ae033c0c7806520aa3164828856f0bde023c21283a520ae0ab414c8f290bfa1894311816f05d60ba42fa81e1241103ce032800f018e0fec01e80cf07120f7c6ef80f304563ec21efc1a3018e033c2ba85731bfa42e40bb842d25f10e26032800f018e00f41c683890c7614948b686130fb646e41ef85750bde20cc13a8dc087bf379499c8db88713106c1c68065001e033c13d874b0e8648fc0e682e507ba0f8424e821908b612b42f783df071237721efc57524661e746fb4221831e0fec06b8227021e068c063803d00e608841ef841b0abe373c80d87998fb610941d2878d8c321c96366840c8abf106c0d180c7007a033c03985d70ade15d43cc855f1b8a4d0c427455f80e61e34392855e8f3310b4212901c8f1b02240478dcc8e4b01cc14782891fcd157e063803d00e60194312916522da45e43ed933900fa09246db43df80e601948058dc90ade15d404487db201a3fac30c842d051e188a110c1a3018e00f4067807300ca108420e900b1896401c2eb856f0e4a17bc0478425201a3fac156828f1e4618940b783de801f068c06380cf23da091c145860d22f218e4379874307ca0f8400740f382ee02240fb80c7007a019400d802701e601f4110863b22da47cc04c42218346031c01e80cf0e961d0c111822107ba0f842fb43dfa2824df2079c1770112068c063803d019e0194306860f0c261ec431c91410cc20a2c14b874b01e61f640e9422b8112078411591b907ba4b52115c1e1048a022406091b90c1a18e43799301021a0f7c056822a8a1b20941f28828877b1f741f287e4871f05dc0b78da2844f035c113818f07f600f41fe80cf021e03b405c807300e201bc014801b077a0e3c23a827b0c7620d40a49141064a0774404816d01ea1fa42249021102240221c7c18f077a143411383fd01ae043c076807100de07340a481c909961c7c365838f07fa0fec72085ee871f072405c838f101a07741a587d3233e1ed2286c8411caa07321dec18f044e0ff41fd8e4101ae043c07680b900e201bc1de81490a1a17bc1c781dd068a173c3ef88010ea20b2434d82dd03ee3882286c18f077a395470f8226877b063c11383fd01ae033c03980650b9e1d6438d83bd1cae408420d8421218e380c21283a50182086426584cd036212c497c43bd81ae089c0c783fb07fa01cc2ba83bd248a402462891ed051610b4288860d0dda158a1dec18f044e0ff42e787590e36035c07692a700e601c403791730a1a1e9c25792810291089e113818f08e220da1c5c41d1911089e06b80ed00e201bc113814887130e0c3ce422780de2f4c0878227071e17ba113c06f031e02e406b81dd044e323c044804317a601cc68880cf00ca17bc0c38cd703524d9469186490c9607948ab85fb07ba0432176c381099a1c6c364422780de2f4c18d41918b32168418e410f821e089c0c886430dc6063c0378d37073e35040388cbd00e6342405c80750ade41f4216851107de11d425f8d3e8323063c0378075044e043c6a087990ade41f421685751a4a01cc684884700e232f406b80cf247e34d469b804b179202e40328191190e022406285ef070a212c0ee862302da48aa0c8c5ef03220e14877422781ae01bc038810f197a033c0398d091792063c0328421190e010c20d8d3b084a0e9410c8ce1071218ec91f82ed1a6a06a41138cd0871301cc0378d0900ca1fec68d42ed821e01bc03280d700e634240388cbd17921084643818f083634ec21283a504323384067923f021a34d423884751a7a073424e843f095a089e3d685ee8433010c04480cf03461f6c061861d0c32455c2fc8623044e042a087c075021e)))) (q (q (q (ReplayFast.packedGroup 6 0x1cd2404d18d0b9d20062db8a2a8ff729cc2ab8a788ff30c9c62f47f1891a123c52847ef8bc229ea3f4c48924c51f9e0e783bc8deb10a437a4013851a004a3f2c1c502390ade06582b6839b030c0e647df818a46623eec1af23cd1f6e14b92388fa3167c19f447b8b6a11ea1c6c0910719011602287d08fb3155c9ac47d3885a4bea3dbc29f25e51ed606a91ae8f63010c92847ad868a4a7a129c29304a51d56065875488271094209474d852a1d3230dc1f10c351eae02187da89f7155c27d47a78386471a3c9c1c722f91e3e25792be8eff06ec0ee474b80d21d2a138c7a7011202343e6883b04e220fa39dc089011a1e4c3bf873b0f1d1e9e3e6820710751e7628880048f33058c3c5c4a90b420cf23c0c08b011a499a1c1c16307051dee0f582388e77499410392710e7509c6138868724c91de62cc85d88dcb08042ad92c08c8b0a7411f46218062007c10d461b85ea08f22fac39103b9157e0f5823c8a1b168418c43eb873e0faa15ad21d02a1001e12c82b4800b0014003422f83ca08ba273c05d020911ee242843308f90e9e869889e871f0e3c9848f14871b01bc8de438b8ce204421c4c1e1052e08a21c1c43f09510ab60e092b884f3168c1d8822789ce00da110c52107ed063e3f7824717a1062e0c5818f10e2080c440418f83fe080444c418b90b221a4103885a821f00f4064807c81af2a3c54884811519019614e823a805316cc268935d0b95003e288936a801701cc03880d7031e043c007800b00520ff401e83fb1d7a3bbc78184210aea364c76980c1048e15bc782851126723ac43e8862126d900a6038806f00e6331465b8cc9109a11b40c5400b8016003c0c7802907f609e42f74029801e002c0378071178617ba005c00f021e063c06b807300e201bc0a1802907760fec0258cb7196633242ba856f1976332c065828b085a0194156841d1962330c068816f0342002a032c06f00e201cc65b857519760a2c65980cb0442019463c842302ee459c1138cb1074e128c6634029821e050c038806f001e063c06b8029196632fc210841b18f2330c0218798856f05dc5fc4029807a01c40398143056e10841c18e991d46362c2ba933901823a6c74b824904c20a2c014438380e2108401e8073018e0e0c6ca8ec10fb618748bc91b923da3acc5ea8ed4870701c421080730aea4ce42b78383071209141248eb48713031c01e807300e201f4306860f0de645b43ed8d8f1c96365a1c1c03d00e601c46c68ea50ef63aa215bc07100e63ae477885750ade3b3c7798247051647b4288860d0de64584763427980e20e34606422780de01c40398cb700ca15d465d828b0c4a45b45fc8099196a095c421422180e201bc0468cb884331bf438b84cc839b010c3c040f383c220f2014c61b0fa1003e11380d7021e063c00781cd0442050c1c182b7003600a41ec8449019e01cc037804301e61b9466d40f3812e02e40378065043233a41d2838901e6337c97a8279036212fc676438985160a6466f857319e10e0e1c1814300de01941e883890aea0e2c10c8cee877b4b8c266438b80e601bc68a4389808601cc037838919b61e646874389812e01bc032821919be33a497a828b074a09e40d8908c84f3019410c80430112033c03785f504f108660218089019e068c06182190fb50e0e0a182b7819e01cc03780650842323463e8c81011e10941d281a3056e3214065828b04f20dae377840c856f01bc21085751925088620d81cc843318748b6915704f2043405883dd043107360078227021e050c06b80cf031e01cc037806504420ef41b582b70716068c20e81cd1a1634a4644828b019605dc3f3916d04f1073620e81a3019e01bc032839f009611ec25b81cd070602c4055842d04f245b43ed8c930ade32521c1c41d0346033c039806f00ca14346408c85177e0a2c06585ef0bfa0e241c182e50f3a352a286c1a300e601bc0328177018608641c48d151a0e0a3c3c5447b80960e7c039806f00ca11ec23a83e119220864689447b8346033c039806f021a18ec8b687db19023214648828b08561d0a1c5c2b700de3394025806f178a33bc2f78383017602e42b7841d19e210b4322855e856f033c037806507160e7c23d80b1015e02ac21683e1056e043432086bb0ef21e9c2868cef0ade33c23d3c06f1a6215bc699450d80e601bc2868d150f1715bc68b477980de35342b78d4e8a1b02e4037802506f20bac1ab81d3065205b40bb816f02d6107463d438b819e01cc03780651a1633946948d450516068c0658379056e074c0bb838a86d7063c113800f077a0884087814301ae033c039806f00ca0dac2868425074a11ec6858ce51a52351414581a30196474a23dc0cf00e601bc032804b08f6336c671923f0c7617d63fd8cdc88f7012c067807300de019423d8d271a0e48fc31d87fb1a3111ee076807300de11ec68a85d72542127223dc0cb0346033c05c8065051617f43a18475097e11ea286c07300de01946748d0f1a5a35240d180cb05160bac6af85fd085a15bc6b0436b831e089c00783bd0442043c0a180d7019e01cc037806506d633a46878d531a5a068c1cf804b01960a2c13c87fb1a410dae087818f044e003c1de82210286035c06780bb017201bc03283a50a1a17b41c18423055a1e2c02587a706d60b943bc85f50c761d2c8a58ccc8beb) (ReplayFast.packedGroup 6 0x8662ab85591359006e10c801b0f32239200dc219074e16bc9ad801b1a3e153458e8da108fe297c2d587c5170e2de42f08559194f12c43f347c5812a105429f87c50e7207dc4f881cf0962368423f841b099a140c38b85970d36176c6ae8323137515361d385af26b6086458e82190036102c2a68ca68e73142428283d5252115362d58b8713f62de45c48b450bc2156425881cf092617ac37c8663268a1b2c35187390ea615ec1c0854d04b2434a653c21914bd0e9e10c801b074d212665e8b70877b122452a43a794be2e1c4fd8b8116f216ac10384b11a0d08661de801b10921e6410c8ca7074d368629f85d90b2e348e20d8502994f16a444488f9120e156425785e10bd61d1c351870311f212bc46d853f11e2359c87e88b50776348c6ae43a7803621243cc82190b52222447c88db1212241c257848d0bc215642f58663194e1a8c3a98d2103ee0e9a1dec799113e086600d88490b5e4d6c1de80f1043236825e8cbd10f1d368625985a91672278c59785e10ab21d1c3818d8f8f1e2c9210cc3bd003621242058218994b10cc5cecca52661086607884b30b5e4d6c2d48219175e28342f085590bd61a8c9988ac305a2368a10cc219173a35462468481169d2e760e780f11aa212cc0b68b9c9aa312cc2d485e10ab217ac3a386590e0605f46a884548433280c2598218877b21242d7935b148e006c1de4d6786464aea1dec7ef096616a44d98a6f14f6294c0e7855907792d1e2428491168d35262d4930e942317046b34849909228443cc89069a7f081c67accf50b992846508884900361e646a48d3f0aae17842d486f90e4e1f6443c8d55840e341a6a4c799120134fe25788f8942321243cc889e9093006c6c78849176a2864103855b01e20b8c07884b30b52344c1e18b60931f28445d181cf131e07fc8cf86c505c521262f0801b1b1e03c425985a91b42212469f85570cc644246a480f12662272269fc8490bc203c425985a9142a1564331910926622b1a424c5e101e212cc2d4840b1092155c33191090e3a4b1469f8d490fb2275269fc5e10b5212cc2ab86630dfe442416880f11b460b8c16f82030b1624441e184569093178407884b30b5202546d38d550ab2198c2f591090cb236a41a08d3f06ba44740a98167109205f488392609b5325740ff82e29b4f0b442058a151b4717842d484b30ab217ac32c8663221203c417182df0b121cd412e825924e6439c0a9834f067d36866c785e101e212cc2d48da10aae325a6d0cd8f197303c42598d33197220a26c7cd8f14f5365e0e483809b1f1fbc6c78a749b2b168419f4d8f8b5212cc2ab86630e3a363a6c9c1cf14dd363e3ec8a52877b12341de4d8b8a7a359e19185da9ac716cc2e54ca78b52241447c85b3194d35862478a789abf081c6aec2c705b914d629a85ea9aaf34cc5064d5593ba284c6a9c3412239354621881530951352e242848f1715352610382e28f330d143cc4d458b2617ba69fc34105a20d7419c4d33891e34c607888289a5b34bc6968b789a5f12bc25988f89a5b12c44724d29839e4522693d33305c120a699388289a4707dc284437f8cb21b2c0e7834321f60cdc0a9834f24ba0dfc04b82ab0501348626d85390a09347e22381690951346610192c09913080c6444d138d421a8c38185eb0b06115a412c82508ad322e29e8c8a94f316ac931480d94e6203453c4d0f8aae1c42685c33d0b2a49ea00dc01b19e716bc93d48178016205a3c5d27d19e6084413e401b86861e2c20e801b004e4cda683c5e109a6155c682d0f509ed33d61638f008f170d0c04a878b02ce49f48e54cf3a4fa00dc051828099e320343f14ced88364ad2675c6ad05be0b1c5424ce999061722673d12f0b9d33962db8aba99c70f4c9434cdd868e447266bc49b08c533562d285a714e5334e249848b171933361a88bca999716c493d481f8016207a40ec00b1039201600588048fd316d43f44cc781da0b7a662c2c705c1330e1558380997f46ac2e44cbd89122d9a65cc485171532ce2ab925a9963123c65785ce83af075c05f4caf8ea21d6437e871b2505327e2f084d90b6619cc64f4cab8bc616ac7984ca9a27e13e2653c48f24c520a62e487510d361bf44144ca5a6461152650cf010b9d327e3a885ca99371d442e74c978e22198c3a891091c12172a64ac53b09b6322a648c1cf03051dd629d8774991f4aa422b4b9d973a2ce2646c369062d2e764838b8704322e72645c5bf0a59322688482e2990b1a6416e4b3d8912124c59e4c839c161d42640c0f1039e4cc4362838098fb155c26991de98f70e048c985ca981f10cc6074c798046086a606c43318190ad615a814e98bb133487f85ce98b3499c88a918098a314fc2824c4d81e21e3a625c3c321f9086624080f1039e08643c740bb817600da616c47f0bb9303e0788c0d8b6a4a3a5fcc48d09022d2a5eaccab0b992f4638286a326612f3e0e78bcba4f217325b5c3d516b3084c2834b4da2120b7a42cc5a50b522972427c41b0a11213603491588e6b178439a484b891a123c5ac484781e2116499182e2901b169c4064843839e05f2420c48716d520fe8748146907b12342408a4a907712740a44837839e133495b817c906b12342478481169920ce0da81dc901b17842ab880c90531154412c58b05bd0dbe2f1836e90231d4c32a480d89a6)) (q (ReplayFast.packedGroup 6 0xbac064914696ab2d542418b8e96872db42438b429c6716dc2d98ac88e7f00d401184df0e7d38a62d287109497122452548098b4a2022676c09306750b6616b82d9006d335e2db85b5151d33562d59112998f1d6c9354c9b8b6a16dc55a4c898912124c5a74b4988fe11aa218c4310b162d22641c1ff05b931ee878853298bb071c19d4b4d8b5e44825a4ccc708d12ce60f78214948b126c00d49db83fe35724ecc711131f1b0c1c048ff839e221c0c148d784c20b8a44ed0db0ea2162476f48178afe1e823f3c057014d1f06076847f0707320c2e7401b81fe11aa005c00b14f6205c00d8383001616c493d87e70f8223d447e8885040e126c46b910d2566240c4768217090e0f947e947c18f8210fc25485b124f6054c5d7889d131e156c47f89e110861954644891c931f23fc4c7489d896216ac59c8a19176a081c47f889d108523fe076849b254d227632a8659221217ac2c282e0910f16ac32a8659221217ac2c282de90ef4ccc96048438962210a40bc00b00361f041c18817175d20de2ad8028903b23f42ad8884902f2ce45de890716c2073c258849318b9203625888368017006c005841b101920462e0849b2255203621f8cd6900b14f42b585310ff70a742bb47e7887e0f4466b47cb840e080c48f47c38406246a3e0c5b126b51e2e2498b488f0f16cc2da8b9a8e6b03fc23442718b4a498a0e5c1cf18f505f62cf83368017006c2d8935b001505ee86c85c88017002c53e801b087e12a420a800b02f6347c04a817d103a072a0bec17d07062cec48483d1087e11a42d580ed0952054c2f08bb1108619642f58559143505f61c18bb109622422005c17b003610fc2548d1f070602540be84151c76002c1e8843f08d203b4231847f0efa0e0c13884b10f0e1d4439a85c88f0f1a6c171888903fe21ba138c77d0f0e1d4413885c88f0f1a6c17184fb941a07fc4c5400b8396205c258800a830312c444f417d82f6006c2f0817d030217842d286630ea60f443be843f09f6118a0e5c16706861e2a0c0c01b087e0f4423480ed08c611fc2d2818114f2198c2bf8b4c8303006c1e8877d087e11a4076846308fe0e0c25485a502a6198c3a387530cae06044219131113506068988a6a82fb05ec00d83d10efa10fc23480ed08c611fc1c184a902ce054c04a85590f0e1f2c43b89d50f821f0c4ef89db22621d443ab87590ca61ba438d818102fa030c0e589d9098a02fc25c90cd050e492a3e5c01b087e12a420a81671a3e02541a188050f151e1e2ac801b087e0e0c254817b07a21df423480ed08c611fc0a98e29111215645068a1710862044898477d89b614e428147358b66241227dcb370b6649da138c5b3175505ee00d827102f60e0c484417b803638a4138843f070612a427d87350efa12c45058b2d040e392c36184b102f6467c4c4417b840e12c40bc817b05c61a7c345934f13111df61c188ff09622e9239ac01b070638a421f84a904e213ec2d58735110e2cec21f84a902a61df450582070aae16ac21f85e10cc6442438e8e328efb155c2d585e10e8e195c42180ed08ca11fc3f3473584e22eda27dc153081626c43c3889d14e629143fd8cd50bc229b43318747101a073c38e865702fa05fc076825d08d20eec27d42719c521cd472085e900360e0c138873b0652102c3e5877d0ea2173c23f8cec8efb134c21f87230d361cdc7258cb30a9207f41038209052a1df443c91a10d024d5c1dd83bf08d217e407682cd05bd1f2e1c1890084e31cd4258801b1c5239042f4832908163934676847f04e21f2c1038c9b1c9710fc72547cb89a610fc3e589e50b9e1d44391869b0e6e13dc27a8cb30a9207f410483bb077e0a5423491a101da1a0416f82cd0bf1393672687349c9f07fc4c14e4d89622e9a725c7230d3638ce27d8e3305c5390600d8e3b8706227c6aac4b114dd1f862458a608e6b38a400d87e10e6a006c1c18881087e16942f0866322121d4c38e89011c7611fc23183bb031613ea440c5570ab2220239ac735166a16946aa89e29b6f155c6db47358b4a10fc2f0840b1c82198c3a9871d0e6a173c23f846307764d5a39ac5a5087e12a40a9873501da119423f8e4a8e6b17843a386570cc644240c0884305c60b7c502858904ba1cd2725c5e10b4a1c4436187470cae29e450a8ba70af6073c92e873504b60e02720c5570ab2285271dd0d3040e222271ac20714191f8600d8383113e38a410c801b148e29bc2d285e10e8e195c331871d0ea610fc25481531a3e16c404a884301da1194234847f07760f4c2e693570fc2289c89882d104f229c2719c3bb01da11a23c3ca6d09622272005c00b0f0d38b61688367066d38a6665801a84f3170c13c4e2381da11fc2324e21887e018402e84689c3f16b416885c10b4538562ac87108c0b18142e54e1185a20cfa707c55725de4d5a6cbc2ab1b2d38362ad87109bfb37f49ab4e0987861f646fece230e51243e1038203121d37e687a93569b8b1a8c6e24de1891a0f0c2294887910e355447f4ddf80c20f626eec5b314f1373616385d49b93080486d4dc58afe0b724c7c98f1665355e2598d569b6f15644ee4db58b1e16442964db18ab226ca6d7cd7f1b5311d46c24da78b564d1a6d1c1ff12e136869928458997b080c49047c5804246423ccc4af1155153616385bb0c050e9e11283e51fd9) (ReplayFast.packedGroup 6 0x4cc2806c2c9065d402616782eea00f07dc1c150058bc60b2430150018d36178c16484310c053fae68485111a713f9e95e85169f630b3c1a882ee9f3b0b042bb4f9786860cda1d4c3a90a0d0ade02182b68a93155c2a44f8d8aae4d5a1c6c1c707193e2e1a1827c808b031402247b181861ec23b2c29b0ec93e262d291869f0f01ac90345fd80d217f27c2c1a122491e4603487909eef14443b3800e9edb068c78f48d78116407a133c8d704cb17941328267131d235e38886630d86442446b83809c1b169c7064f6981e21ab27b3c2a124ad131e0e784b1098d3d7e048809508453ce6049809509593cde17e85a29e6b0e947794f2389be0f3c2814013818a004a05dc0b701752ac6323860e95372a6c5584f0386a21a7272bc4e104221412567cacf1675374e0dc819484d73fc41228d3480373aec00d40f984a209aa00dc0f908fe20d41e8801a968709641bd40f981f2374c5a14ddd8bc617845814dd387a203e2501c5e3146d27e61e8877c909f024c19e40f981f221646918c5d1cae2ef453e8a1b17122ec44ce8b050ab212bc99644fba04e374c7d242d5812a3c8a13cc1c7067103e678685af05aa03e43be8d2109b60f341ea8f2503da085401681eb103e09e207cc2d51a46213c07c84fb13f109e6781827889f712748328e0304b640f216acd2301f214e42e787510d361bf427d842313f237741dd8c5d05aa280a75ec4af12f113ee6918c5d0b9e1d4434d87370a72102c79b80f913f2213c27d81f723020b745818ae915f22bbc2c28f3489f712746eb902b1bc609747da42d587763af48c084fb03fe25e416a89809d7b2ba457c84af1d7927e662e89f89baf3ce412c82611bad3ce66df825b1f55348e26e8f391a4648527aad18115f13ce62b793529e5b12bc2664b8f816e0b0a427cb8f1e1a03e442782c3053a0a1c21190eb0aea48bc24e90c7217e40f48659021074a151c28886f4909f173c78685751e5a4acc2058c5d245e1d4434d8737109e07dc9838f3723022c0424e92f09e6f28dc53b8a7b13661364128928a9e6b12bc2ac87e89e670d445154b8f8efa348429c83cd07aa08540f58573171d09e613c8327093a423a75cc1611d713cc625f84aa9e5b3c3426e82c31e570a842a84f298ace15426f6cfbf1bda09848224f2780c2140a730c0bd058507b62cf81ed1cc13c960188f329e470eb401b46bd92de08945b945618ac21afc35e4f1f819e043278ac2c1050903e607c8f0d86924ca207cc0f908422d0e21f873495372d0c2498a9a8d3b1a7416e4f059a7a41141238ff890b316ac42c4aa3862a04c418e473f854608ea07cc835014a10842d780f900b208542708503083a17bc551818d225212aa07cc421103e1cfc048850709c2028401b859d02c212a42cf84bf038a03e40754ecd817a12fa551c5750ade07ac013863f012217bc154818d032646d405f849d1d9a2a8a567cb0506a22b3a39fc0a508421cfa551ce631e5a34f48228ff91eee3b148fa4a9b95362a7c2478aa29e07166463d4f018b860b4c2d14efd807a01fa779c5470de937765a28b6116be2d5c52984af0bc215646ee8b629a4b251c4ab835112c531660ff8c588d53349467c86a91f353bc60ff824a9d9f07fc8c04a0394be29bc5298a6705ab12bc87e42d385a60b524fcc9fb1d9e10cc50149eb93d6282c24689f89ddf045c0a44ecf93a6286c50c89b3142e0b2464fc5a5193d34967678d2485ab0b5401b4eeda09a353412390029dc70a9411d4edb897e3b6605e856c906301ac4184ed782c212b2767c24904863422763cd41208e091c7fe483d907a29542438a48967b3b1c59e4ecd864e390608c8148968f168418a436f8b560dba558ce4115612c2e5a38491091e2c2a763c491091e2d5a762d071208a0de47bb4d259fd21aa46924ebd95be2bbc87e8ae881bb037406f85a295070b241638a829d7716bc8714ba9931208945d44eb9888e12a21b0c35f06c1390e72182dc9d63058c2564ea59f563f642a38fde9d3f3e947e285471f79152626985489d3733e47558f9b1f5a3edc3a08f429d330a7c1b94e958bc22e1a6fdcdfb1f9939d673a827293b307244ec4e938dca39d49a748178e0620523f4c5a50fd1139640b84f6844f13941134dc98b6e3722744c3cb08d1331e2d38cc69b93134c2ab8dc88ec71d8c27b4c5d9d123172740c5571d013a262c99120998f081c6634e858d9a18623b1c7270ec539fe73f85ce9b9b16dc6e64e838ab6155c4fb4e818b9239fe86c8f969cf716fc29e85da8b1b16f4163858c997b081c65e89b29cf30c949884d8b8b7e362a73bc0ff09361192739c2031ce537e62f08df89ceb1a3c3954c5d82c60d149498c5d097d39ce6ae93331f2d39c610387a18f423e5a28ac2250a2939be1db83f69a0f169c6834e67854a4cba730c50300c2085272dc14324d9395e2f08bbc898b12dc2624e55854a08e2729c2c719a939460f185f90d024682726c3bb0ef9392e2d784db2599331e66386a305ba16142bf9262967b2cf45bc4e41958212345514e3b858e16dc1774b47968e2c52528c2b106f51fc63f88a5114da123452e47f19c761fc41de4e3b949a124452b4b4789262c1a5a1caa909222a7a41acb47106a2cf45a14b5585b20cda5a3ce3b168e2d5271dcb6516ee122c59f4b8fa1e214c25b6cedd1ff234f48229071052e))) (q (q (ReplayFast.packedGroup 6 0x1db62d785ed263a49f2376c4211bbd04562d782ab0c42045461a8c40822b00cc00f85af0b620f645b886ed022a04d4601876d0aea31aa601c0c70fb715d4618476d858216b4376832705ca045406d80d916e21f6c3b64bef8556301a3b6c2c10b5a1bb419382e5022a04f406d80d916e2307c8a08c110eda42d23edc3ff216a183431c8575182a452c61046ed804a00ac93e811501b2036c60e85af0c4230dc5b880310b260af437681c709511bb6604858f0b2a0c5c62d8239188e09140f087da822b2dc403b85af0c4203342ca85ad0b260b048ff819f022a03ac0da8147064e0b943768bef1806308c01e810b018e302e29285750c26016c03f46ed857a00c48ff85950b26045407581bf0b1e0b042d68b7100ee06d40a38327063a08ec28582e5038203342ba857300b61bb430690b5018e30c2376c19f0c721bb40858c1718161d9460951ff804a00ac93e51418aea016a056c2e5015a02a40d78e3918c60be462747f98b5a1fe25b8c01f21d2414213bc5ad0b62450413b84810912297213bd1410b5a09dc5b851418b5e16b48a08b71090a2e941018988a28316bc2d685b1090212248a0510b837e03aa828c57517ad2f9e2d68327179109de2428a6c80b709dc635805b00aa16b42d8849d17cd377e2d785ed0b620a0c8fc8dde98e34c1c1414be797ae31bc1fe8c7280b709dc2f68c6b2216016c030828284ef0b0412b91ff00ce0ffc63991fd05ca3184098813d028630545fe8c31019e1d2c92a852517ce09dc62b8c41083a02340f1905118e147fe2f68bd700a618fc14151fd8b5a0c9c63051f9806a008c92751f5828a318202dc05b221547ce14a92dc85db12c41764de5a2aa1e4400a83e69a833f0c7fe82451a81373e87d81bf066d324e6f28dcf192533be9b38cee83db07b410b51f1944a26fc1038abca3db12bc2588862a3cf46ec05f51db897e07048ebc41920de39662ce8554995b396465682471c7d039e073816aa3a72acc574835116392bbe5778abb06a22c924aec927121e2572795cf2b0ad215da8e7c4bf2397070483751c78bc62b7a3a4c3230625055606a861d0c32187c8ab91e50cc2452c3a48154a383008401a83d8a21f10cc242845499ab03c466a4e1d8b9a443c868438f871e38728dec3d11ebd46ee05a809501263cc28dcc2930bf946d604a924ca35f166c2cf852c9a5312c46944f1381260b4487d4e1b9e26386a8d5c01d21d1469e19285daa33302542aa5193816a12fa33cc67905c146461e883a89ce7155c7394e5b9d42396c74e518d806611148c5c4ad230f41fc253517d962a12c4461417b82f63e328bac343053e0cf40df80bea2e717a48625167812a48525acc3d716b1458e27082112531458616680ef05bd45662588710a25716bc8955153854e15428a8c12b062d3b7e76f858909f1301e2ba8c0683cf07840f382dc986b15d461a51498b5a16c441a51478fea183a8a0cb7f040625da89fc901040621ba898c5b726163572897c92d14d208044d54e4f80c2482c1ec4e359c6a393c502512b84ee085a399c58905b9182630487328e1705dc0c546d98db21c2a892c201134d2dc62d785b116e225bc1018a56a22b473c81750d38ab6434a889d13f09e937e68b687aa96ef06bc78f49eb8016129a47bc5571bf1212e47b80f116ed1fc62d685b10fe216bc4f5820716fe212c5d2510b8b5e16c48a950ff81e2219a814c04b20510cc61648251066114562dd8514a1eb227432285769de3462c7784cd589663352877c5b121c5439e06e803699cf03b4356847f19cd0ab625682ad094d434e10384e4860b168c29b913305460c1411c50cd85460be499750c584061392860c3d108c509e60e08278a01308948044cc180ce01a40368cc09a2b090c68a4f298b6217ba4d0c9cf1342080c4864f118fb212440bd4f0f902a10cc8854e2b89c63ca26cece2b1e1e367206fc0db01be12a2715c1771b392d1e2cc8b468f3b10b43ce4e278b7608947d8460ba1a20d443054dad8b5212cc3884d9f9b3e05d40b78dac9b3f367c0bb8f109c37386c6bf4e25a1e2008c8744e1d9b0638740b88e2a9c3338640b88e249c37389c0b88e1a9b3b36ac0b78d9ca17b0fe422788d29e1f05d478750bb932224c4103891e94e707fc1008a72a17342e451381ff138142e61018201133d373e1238dcea11b00fc84650b5807e01fa859cd0307fa3f52858c0d5021942b606a8156a133106c25350958a3a168a846c24900f9422601d807e865f0b3c197507f838205aa6cdc08d0116366a693cd2710a541f64558867044a23ca10ec011002e087283cc06900d60bca838c2f320b201a4901506f883212b244ec2a5047d139644e857b09c9227644e85ca9b9b03c4414c4b3105108d62d58dcc842b08d410a506789624cf2830c5a7261a15ec2bc8d04a0b30bbc17981af021908161029180a0af14448425055836a475a829c1b502d541461d0804d0bf5189e0338626a09f44cc11e461b8c360fdc7378035060208f2826c1b108de3c7a81cc42b26dd40de31d914101ed40c60379224a05f10941d283e6a05b03440d081568c6300f4318502b870a17ba089c1b1022540a61cf83f9089e0f1a811c7ab24a61d2a806d00d0d85407e356901ba6461e3a72dc5d71d45058e0b183451cb50ce61a283389eef10b40f08f76a01b1abc806501981e2) (ReplayFast.packedGroup 6 0x44400a8010822302f411c802121d2004200ac0151b0e148c2948d891afe10b41728bbf1ade08ac6bd8c1501961fca00ac0bd010e08ea008c0bd18ee361c0089303182d00466c38c7700ce067c28585230a5236246bf842d002235ac0e181bd036e35ec6b68d6f0536022c063862a8023361c2918d890a5235fc2168c77022200446c281c703760052088cd87017a08e40f58d711af2044429e8326822331dc6bc82491aee0e441c380158c3635ba008cd7f08ea3624285819f05ca044432186e307da0fbc03d8011002a2f365e685fc983302f411d85231b0d0fb623a83ec8ebb0b946ba8295011a02f411c81eb1ae2008411f90e918ee1d746c3842d0a5235fa30dcd8718ee02f430d82e50ef6305e6b882490fe715d46bb461b9b0e31dc0638d7b17ba1fcc6b882491aee35e42b88d89182a35fc294861a982b067c14d842d182a11d46c281c11ada4b5c04585fc982b304c42647f39b0e31dc06380bd03d64da49818d7f0a16148c6c4842d0fe64b446be4c13811a35d23e9c4290fa52f3614a8d748a570b9411c4027805a009c609852b1799304e01a802d004e0fdc5e6cbcd1afd30460e1811c84570a8c5df8d6f034646ac02a90e9206235f40108d85073e08ec23a850b045604425f8cbf11aed302e13f825904922442604c3790c46196c8c186bb05ca0bfc1ab91f71ad60ca46b685fd015a03345f74c07834606946b5830b1af530166c092b31afd30060298d7097ff014c6b8824317fb35dc5fbc5751b0d2fce29483f697e315c46c34bef82da05aa181c1a5051a188a17bc08d05264592038c2f700e204a46bc42f7826235e2038c11900e20b946c18bdd0a3e31dc0a882ff06060bdc6b98bef1afe0ede1db90f097df02ac05883fd084a10b46c08d89012a02fc1508d751aee07941238229228602125f6c3b1259d2fae0398bdd211a01f46b8803903d6010401b83b11af92fa60d78d7905fe35aa5f3c2891ae92f660958d82979b488c6d44bc3a6de2f0a5e4c2ff1af11afe2a392cb0d0a1afc8f947c58f8a43a25e3c2f91af12f168b78d7e978701546be4bc1811a39223d4c19f034e1d7e25f8d84845b08b43af86f300021ea25dfc13f1af11ed612182470f6a35c200bc511085a1b7433783e9002e003a59bcd83160305146bc47f98ade361a3edc42d085235fc3e9d16f1b011ed60298c768edb47146b5474b9af21bb6096813118ee0ff46c1451f825a35e228cc51f0a3119fe2329275257117d66ce8e168b1f2cdc5808351159114be5638b3506a22bfa296c9e313920d444e942fb8b9a2b1a13bca1b141a123c4fd40ad818e074a041c3431b9d016e02d8fa3051a3e9a02dc28905263eba02bc05700b602b45e282770286020a13bc057179202b602d80ad027e05148a48c2e815b016c61491490282317a02dc2c100b60b942ba91fc80b70f7c02d8057010745245e9405b80b616442c785ed0aea15cc712852d0c7e31c202dc05700b62f1c0419149189d020e0a28c4680b7016c04180710582015c5f381190ed9020e02d812f025a452462f405b84ae020c02d80ad04ee05146049255027605145fa4277828a2f82056c05b01060b0412b91490159048e0d18471022102b62c785950ff202b409c831880b7048c04180570b1e1654160825717ce2f0c5e68bbf0632068c92a8bc1027a2f4c23881110c861b8c2ba857300b61f4c5ec412380ae41442c785910aea15cc2978115a1d2008c1fb40ad97ca304492a8bfa810715d402b863f17ad015e2ba8083018e305c16085ad064e048c17d82f905ca304c376811500b642d430686390de6015c122913b18ad015e2d88c050e96452c5f88c1b0312015a041cc17058216b4193812305f202b417286ed007e309c612824522761bcc3068082824702b43ed8c17024604c41558277180e305c0918131182a09de60b8123027a09dc2ba8bfc84ef031c37682c10b5a305c19382e5007e302c3a54123824615d462b4123982601dc2d682c1182e02b437683270bea048c0a485b1022a015c0c482e504ae078c33f80c704ed19fe6158c010cfe306213bc5ad0582305c05686ed064e17d409182770aea319213bc6ed03c6304c03b85ad0582305c05681490b62045402b8189064e0b9412b82771822307c33fc67f229509de37681e3182601dc05681490b62045402b8189007e095c13b8bff04a61a048bc807f17de016a13bc1a50dda0b042d68c17064e0b9401f827718160442091c2e502460bfc5f68bf317ee2fc406382931c7117d605682c10b5a305c193807701da052472080710ed9061604691b8815b305c2d682c10252050c09a832705ca304c3768257015a2fec5f98be904ee078c2fa816d030a2fac8a587b50c820cac89e8bf705f248ec5f845f58bea20cc0cf81b917d604445fb867f8c7619fc12940ad982e16b4160812902860c9c1728c130dda095c8a48c551822078c06780ad021618ec33f80a50bea20cc0dc8c1f04a6318a60bc57518c1020e8a08082982717b437681f70505300e217862296e306e40ee405780ae04123b3c05f02091bb637685750ae616442c787670a1614b42d790f1006a008c10d8c3b188a17b41418c33052a107461e83a11de51d9e2ba8767260e31023b3c6ed0aea016c2b982bd058231048cb91f907ee31ac8fe8c7518a6315c63782e5073e10b43a685110ecd)) (q (ReplayFast.packedGroup 6 0x2340f285110f6a4dc2054c00d1ad602146b982eb004a36140088d6d0152023c079c4a31b0102a600681d71ad502160128d85036a35d41528d89011a048c14e8d77000e00346b58069054635ec0d7862d0dee01960088d6d004e35fc25184131b0100960128d7300ca001c6bb829d036900960428d77004e35fc0128d890a2206d40138d7f001a35ac066829f1aea35ec17581110225009604280251aed005e28887b5002d02160038065982600346b581230362009c6bf8475019a455200bc6e1043a0fba008c017002235da00bc0171b120096012802b00020432008c1b5002e36240328d73001a35ac0d48123019a0a9c6bd8d75065600440ac401780ca35cc0068d6b0352022c0138d7f0246144421681b5015235dc0038017010a31dc17581c31af502a60da80271afe01946b9800d1ad606a4066829f1aea35ec19582eb0e9a03cc3364085804e08ac6bf4065806202a4042800700ca35da042c0a904be00c404281f084bf009c6bf80250056000421691d51b1102a601880a905462f1c11c40a99b0e02a400387f2815335ec6c385230152009c6bf8d89045710b40f8c00d1ad6022c0d481d7819a048c2fe40a9804e35fc6c4842d001a35ac0d4808b00d2048c06680a91aee001c3128d750c8e0cac0ac41c3853e35dc6ba8007048e2f020d6c00d1ad600940158001244e35ec8ce82eb1ae50446338822e81530a74018852a810b0b9411e4027806643c2008c64d0d761a0c324866f03ca0bac1298229056247da006c033004e075c0da800d1b120a846bb82a51ae600441538d7b000e048c6bc812d18ee1bb409480850c2235ba008c2470021009e0068d8901ca038c5ee85191b0d00360da80e501c62f740068d77053a02a46c380270a3635fa054c1ad036a00346bb829d1ae601ac0708d6d0152022c09181c30c4a147c6bc8c77018e04420d6c0e11ada06d40068d77053e35ec6ba832b01520334079c64702b100360068d730062038c0728bdd1b0e35e417f823d0a4e4252006c7b50019005e003851101e63002006c033002e10b40064017800e02a403580e11ada022c0919165006643c46bf874b002d02a60da80e11ada039407181230066009401580a9035a06840d58d851ade35ec9118bbf0f6e0a8c6c48c771aee35cc12381f11afe1e741fe8bd883e32f741f98d8683af0fdc6bf41c3885a10a460241b98e2615920dac0250056000405f41838dee1042091c00100560a1c8e8411b885a10a46bf8d81012a1d12001c1a3019a000c96b8bef22f504460948d6e821b0a8405f40b980820e7c21683f90a160fa4371861717ee35dc064807e807f031c03f402787b615742ba8530802b2cdc7128d7f00de00040298d71002a35dc02a91ab1afa02fc8ce839f07f20a846b98d8917fe3dda00ac05500a638946bf806f000235f41cf83f9004e360404a80bf1af22f9c5df8d6f01960aac6b8812d1ad6068c238803f085a36241528d731aea09fc1218014807f1e441f340279c4a35fc6be83f917ce2efc6b780cb011e10946bc812d1ad6068c2388de4802b096448840018002361a008c51f18ed00368788d7e8003004463b8bbf1ade00046b985751aee0a2c06580011ae604346c28015004e022c0068d6d037a06fc6b58d7b007e0bac05c410d821a07146b5410d838235b40e38d7b000235cc17591a5017319c405c4015885600546bf40b99af600046b9801118ee014c6b8838904861fca013c01118ee00046b9806b033e02cc292851f1ad6009c6c281c7038235ec8d28d6c804f004463b8bbf1ade00046b9803f25ae06fc6bd80271f0d00fe0088c77033e0434013c46f166d00460008d7300d6067c6c380111af606e40df81c71ade35b46c280c70116009c6bf80150aea0fc46bb8d7d0516091c020914e802b10bc2138d89002a3602013c0111af606fc6b6808b038e36140e18d6b1b0e00046b9819f085611d441887f28023361c00887f2802b0ecc1104011802235ac0db8d6f018e06f46b6808b038a36146c380011ae6091c0008d73052e01ac0cf856f0eaa36246018690802300046b98d870022091c3f94011800235cc6c3819f0a1e03243f94007819603246b78bbf18ed0006000800718ee2f2400a4007804e00040db8d6f018e019c0e28d85038635ec008819f017a01f430a91790d2e00fc11c81eb1aea35c400382f71aee10bc2b98d88807f2f240004027800202f405c80b517ba00fc0208d711afa07ac11d82390b860c2408d8bec800304446b58001004d04465808110804f35bc0dc8d7b037636140da8d6d017a009c11d82391832142c1728d89229619043898764804f35bc0dc8d7b036a35b400880bd017202d45ed8bdf03e207ac6b88d75067e0cac0eb81d9129e217c4a484b10306196432b85eb0d92097c4868cc304fd000663b8011018e00046c48c1903d635c46ba803f00fa183430a86390d2e009c6bd800717e1009e0cf81bf004e4b5c086400198ee031c008819f0fb61d74091800100062f32091c0110eba031c0cf812300fa00348a2412380ce00440cf80c70eba1dbc8a78d6d053606fc6bd4111802a2efc5ee814b05ea0c041db8bbf0296360c6b5801505ca35bc6bf84710246190c37181111b0a10ac5e14111802a0bd417c8011038235b46bd8d75067e0cac4a64015817a021c11c4011802a35ac28f8010802b) (ReplayFast.packedGroup 6 0xb8699182e08ecb2e0465c89008ebf054c94b40e381c630423aec0fb020200da3a6c28b25a5001614b80048e9712bc6f04745882a463207cc55901f11cce1248d148ddb12cc93946e189624972009c1ab00251b66212905c8c63164431846c18182422235fc2c123d51aee23690388d7305bc81646b38112366a355cf0516d91a0e2d4933a8ce3155c3d0466f8b52344a336c5571bf9199e2ac8e708cc30d1c78a464d896634ca323c3ab076a11a225dc4bb1e3d190602e86c0835306a485841d983b20e6231ec069035e460a286c5990a1918ae0d9862a8c63165c2cf8e6e8c4f040c07e82268c370a8c11f42ed839e0bb230bd0e51ced18561e88a448c2716f41f284d1044a145a308c5bb2011182629f881a8acb14f4192933e83a346240e8452b858246b478a42a58b7e32549bd8795054a1dea294c4b10cc514961a48f288a2b134428a451f86a20cbc0b78bca8a37089480a40b9868e02e2120c241066d00a601483bb1ac61d44800874e8a3310541e684228a1f2c7407888d0892b3c942734459896221e2209c31706320a8c054424185460902208c5a925190fce2db83ef8b4a463a1f6c67704990fa6101839687cf178c1678672872f16ac37c85eb0e4e1a8c1cb43db8ab6081c391869b072f1ccc27b4391895e35821c4cb6316ae12245a74387a20e00421abc2c91c850cb621f8419055a11a2195c52311390c462d98692800f10a40034309812e096c27d4301806200d439c83d885f312cc42342f78856130423683e70db21252055c6db0c1e0f9c055807e85670d44588429f81a218c2141c4270819094e0f2863d04a5097e05a81dc8467198c2c084f4845f40243048514845b152c359832c84571aac19b4229868e3ca2110c555083e0a0a10ec20302260b8a0f8c48f04e1075e27580648387070c0eb8cdf048a3d420ebc2490486336a0e1cf4119b2091c79e4047808e030c0b8923702ad06d673a84f6835b0d0c141419782320b4464641858ad202fa0acc3d308d1048e2c090da82370d2c0cb4113a66613e2088c09524ad04361a0839481e716642d0831681730b041c940ad86920d040b5407381120a2412d9138800701cc0014085896603c44058458810309a434a82dc80eb43cc4ed407183ee4a62032c4190aa9005e15392f2802b45a486f919680230d241cb400d837e374a003c3a125d100161758228800707ac5f640018ff200146bf800d000e36046c48d750a8e000c6b9800117fa0a2c00a8c77048e0acc71e400d8a160fd2003c005178900060028d7f00021f4c6c44001800236145fe80031ae60a2c003801518ee091c00680851af600146bf80750022488a000cbfd000635cc1458007002a31dc123800d010a35ec0028d7f00ea000421784271b1246fc6c0400d801a00040324005801a000400280af002e0196038811c800b000c6b98065002a31dc5fe824705160204003800507fa360c3d48d6f025635ac0d891e91b0902060018d7300ca2ff4145801518ee091c003800d0002005c08e82e5045901962888064802f005c032c7f91b11005e5fe80031ae635ac1458007000210b400b84750ebd000e6c380ad00064b6c0798d75054a3624001842d17fa019435f8d7080cb07ac9684003802a31dc6be83fb010235d45fe82ab0006157c6058d708007005463b8d7d07f6010404080f3054a36242168d75011a0a8c6bd828717fa000c6b780b9049235c46bc814300c902e6003801518ee2fa4313408181e60a946c4842d1aea02341518d7b050e2ff4003801518ee142c28e8233021a360420d8d7d00820e7c1fd80b9010104366c48d75011a0aac00a8c770816151c1d2854f0172259c1fd8d7d25a235c413f8259123902e6285842d000e005463b8067049235c46bc92d11afa0fec05c83e91b061b740989165035e35aa079c07317fa001c00a8c7700ce00045ee915b1b02023c0868d7f01e610941d282491b0e1fe46b88d791b124c0c8a6877b05fe0bd4180828f0a1614746bd8d6b0b4606bc8b286dd07d20ff41fd8d831afa175c831410d80e6000405f802f17e6361a079c0730002102c05f8d750ff236242a387f90aa61eca054d1330475000e6bc80031aee0a74149808d180e031c172807300020bfc6b580a9109a061496b809323c21d146d740a9853a000408d919d00223622001c293011a301c06382e500e6019c00680010556000c1248d791b0e35c460481eb0152044403f80f31afa0184086411180e6003401c80411afa043616a91951b0210946bf40a986f2183405486b706520d5a079c3fb015b47346bf40a9801a000430686130d6e19848fb80ad17de35b2001cc0705ca35dc003800d00022f1c6bd837901e602a46bc82ff06020bd46b58beb00064512079cd7b1aea024c6b68e1106561e8a054cc0705ca001c006832905a20d5c35c86bb22f2457c5f583111ad502166b581af0ed901962168d83051e001c1fe8d75011a01946b987b50f3901966c183fd229a157c6bd82ff1ad611c40d78de4804f1374283402587560882008c02f012a36046c38425044235fa006c0271afe00446b6800d085610940798d84801b02146b980251b0a009c6bf800d000e06d46bb81ad054236246ba8511045e199c032400d801a35ac0128d850152068c8f48d6e815302146b980271afe02a46bd81b5053e0a9c6bb8d751b12))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1d6438d81cf08a712c4266427188a609c26bdca7b0ab2269a229c58308a5219e25984af10cd35e615591848f3312cc3cc4165888a05942564d77891612445b34d7584a238726b9c3d10a11295e530910f14ad35c61e685028f53136c9bd83ab18f50f5e3d488930962295a1e7c3cf07ad35be1e885029adb11142534cef8bc2266a1ebc4db07ae33ba6b5c49d0299358e62985028ff708ec77187fa86cb0c7c1b2811906251ce628483cd0e713586029814c802f3e7400b80b88cdf3c8c1e8866f0a0613843ae48d58bc62352079c0f3015134fe08f83129a67052c8cd814e9a2b43fc4b742ad887e0ab2295c3470a55344e0c584b117e134462d8843f0b4533be2d8844318a92d966e6890091cf239c5b28dcd14c133961b38369017d337e1e9846508c60f2c3ae43d38882110c3ae83d308d52f3625f81c1095909f613e8bcd0501336e10c8a7a9987073c44a47a989661ea2607c1c7017d04361ae810c82c312cc60740eb82c203aa65cc48912f92cfe2f08bb491ab178457e438986ca02fa170c43301e20b8422a432f896229320ccc8d50332234a08dc11b16c5066646a84b1167d046e55285b70332046c4118b5b11b60cbc5ab84b107de16c42ad90f913d90cbe46d85b7168a20d42e487510d364064529419982360acc552838911b62c445e78b568237046c1a48f29154a2d6c41a8a5319ea080c4b5411b85662a940cc8adf16b62c441c485cd199a1d440e486af065e03fc0a9811b13da34fc5294199954a0acc4118adf16b62d14588883516ae173466684af0ea207243578e0d065e27b40a9834b014a0662545c0f107c50ace64b8a8b192e0acc5684c9795be0d445524c9585a2070419f4c938b4e4c7a647c3b70a6108b61a8822c991b12c41f74c85869a17ba014c4d10b6616940144b49877603b45a44c779aba4cc40fb8c7581da318a638c3bb18cb10c411a4a4b94962932631d0dd1b2e44b2630ce7f14f52f7e1a591a28a6f16742d08536978b4ccc5e2467b84021b94158872b0cf6433a40fc81f17bd111640f84448c83207c320475d903e1d724b3c81f12cd189e40f86268223207c0884301903e0c02113c81f044d0e1e40f8386830b207c0c24c5b903e456a5f6c81f17d9005e40f801698af207c8ba4c55903e3c02629c81f2509313e40f91e696ab207c5aa4c45903e4152620c81f1ecd0b5640f82d486c3207c1b042d3903e0b4a16cc81f05b11ce640f8738987b207c93e4c3b903e488a610c81f244d02fe40f80be806f207c01b4443903e110a1c5c55b0715276633191091aba4cc40fb80ed225a437415589d88717081c1c548d5896612bc46a422d84a208b22bec81f014a308225ac37b05564d420b9c2cf0f6a0d4498a8f8506fa03540b9815723ca12d2138cd490afa09c261ac20309a20b1c2a68c8498633afc99986e4985b0d2488e468f88be1a3c3954c2b887e30aa411c5e116c2106472c85e116c2208c8e38c2b903e41bc0b38419030a154a613c81f252a1064911855282fb05f42aa4607839e181a612c4b717811da640f91ee856b077415a46078c0e13323a6c7690e99308e40f80a5225a0af4610d0dd20aa066a60fc39f078d30760fb8cf4983710cc3414c19848a3ad260bccef02ee324a5a1c3511686434260acbdd1dd1074624481d098270eec95a47f9858e1fe2603cc071f75302e2df85dc98133eec7cd8c078a223f122eac4330ba930161248d1098072f7477345338b3e166c2d085331cce46ba375cfad0bae3ed2337c3d10dd5162e33782df0b0a162c6474c01a156428c2a3903497ff14fc24d92ae97fb13840f5850497ef0d448048f811ac52fce164869b230219cc0fb84cf0a092fc671a912e97df05c40094beb9bde05dc7bd468f8d1e03e212cc2591b751e563ca83d897d316d46724be7811a02240478dd497bf110c2344bdd97ba11d4237909c97bb427c23890a4888f111c77a84271df1111e21584251dfd11162238445006d2f6e034806d1da12f66238915490c3139c3b38506880b17041918c2d080a362c46544058646231440888c3118216e41f292bb10c223245ec83c309a21c0439386e90e6213e420282450a2d2f66461876f1182312c4624bcd80b2086a5e4c5e316092ac635c8ab1129113ae27585508a6b0d0c140438b8b5612cc078853481d7111c0754005835e0bac1c58004978f2a7c55f83e515691ece3d988be978b134410184f8898b131494a4bc386820cda5e0c00b24fd2efe0d381b11d4501be037805121cd2db665e8b3792662c06100820313652916533848514bd259e1698f36929300f4063807c922324f44a2848f1271243636c91c9205d06d62ad82b1040206d247bc46d08de3b9243bc20310ee3afa468c4d90d05231e0fb91808a6f0edc29b4897a182167494c481b82a6206a43cc3512246389a42fc7b5262e389a426c5a711ed0a361468045808a457430048478b4a325a418cfbf208a090c7fc481ba01a0df2405c2cf0ff30b7c351875b1f110a7611d829d04fd1fce019802302091f6e07982a30a191f4e51b88bf01e22ba23d9c7b311a11ede7998a368f6b0d4419747b386a222d23d4c4af112d104e2cf84128f47039c882816a8f430b243cec2030ce11e460e790668ef716a42d589288edf45f425984af118d1db65348899039e290214bc0cf0eed0a4e14b82931fc5) (ReplayFast.packedGroup 6 0x1cdc35785e109a605ec952843b18fa385c0fe85cd162e08d4258916102f2399c21c817326c232fc2f885f906aa183436786810de2043c1e391a1080e1b646594219889606042788a6914c62964219843d1616086221eca69095e10f2278c0ef089616dc2e5875b0d961d4434d8c7718ba13c2225c16d030216dc07785e10aae10ec1f785b70b961d3c2f08e4318ba130c1678d750896269a261ca2f095e28ca21dc5b71d0205ec02685cb0ea21cdc95284d30e9e1a9434d85e1058e4cc40fe82350b9a41e473384390876478a0c0c0ef030215342db85cb0eb61b2c3a8869b0bc218145028cb90ab2467c4ed83f3098629a2302c47f0b6e201a2a6c1810b6e03bc2e587590e361d442f085a50a9a1814278878b2262336c534915911311e2e5f8818b184a131a302c5e10b6e155c7408d1307e5153662e854d09e313c44d68d75146913c62db85cb0e9e1a943a8869b226213c46ba83510c0a2462278c9a113b625420c0c78b01de223c0c084f10b621db4666927b146913c62d885b70b961d3c35287510d362d6c27889830c0a0d4493d8af089e335f42db85cb0e9e1a943a8869b10d2181493d835111710606077888f0b6e172c3a8869b0bc205ec278876f030216c422485b70b961d6c36587510d5e05cc93d8a32911f16dc2e5875b0d961d4434d8dd518ee29d2197c32f11211e2e2db847f0f16201e6098e0e8f17201c3c58b8a900f122c5ad476f8bc2155c1f9454d81fe16dc36b817a87a746f48b183d32181082e2f084d32225040e2f08d7081df275c584888f02061dbc2db85c90e9e1c1c3ab87310ea21bf40778a3d147228ec58f90fc81df13bc2db85c90e9e1c1c3ab87310ea21a6c2f085a52662357438881f70092156469088c1203203bc5838b13100e2c6426c83e504161532460c8c1118a230c17488ca8207223c2db8b090b921d5c3988103147a28e41e8877d148639c449341038b6e2c242e481030ea1082e28b8439044a4c040f386650415223e2db8b090b921d4444788c9147229047888a3a911f16dc2f08b27111e28fc52084b1195d2c9e5848c71166923263b788c9162f17842d28d0e91932c9c58b864d119132be2ab83ee963f0eec174877d1485275e4eb8b158b8e006a585c34b195d18be908862e93af3b8c4eb85b7161617243a885a5162a2c7c593843309a60f9c62e8ad493af16dc7718b0b0b921d4477389d6995f029465749d78b6e17243a8869b0bc2275c58b8a4103e235746db81f717ed275e2db85c90ea21a6c2f085571c8607c44eb4ee78dfa03b45ea8a3b0f1e28f2771cee31dcb03fc94e4ee381fe2cd42db8e0f0daf0eec950443d8b6e17841f740198b6e172c3a8869b266244c4024874f0d4a0b1c83c87370bc216942ab84d3254a383c0fe8ee31b5a19cc8b083a30bf6006421e86d709160f1a771c0490b961d4439b85e10b4a134c9528e0f03fa19cc06983a3238647ea75ac24312d927461088506923b357448e860513b6274248ec91d1686254a741cb7d12ea36a61018d5c8a53173c3a985e10b4a14a44048da91d0624f44d1885c9d13134c72087629d07134c2ab82030ec518162db8d5d0c0a090c71d4e7189b239c273fcd5d1ceb07dc8c84e71844a0f9428b41038d363574632933081fb040c07e8c52934712c4404490f921e257410089a29bab16dc72148818b4a22043888da91baa434c2944a79895e47c233ac67505e117362ab85cd0e9e17842db82c7089629e24ebcb1713ae357c51d4e67809a4a9426985e10b6e0b1c99881fd046a41e41d180d3087a17ea724ca211556434c4dd42e9886616dc1744e439d0239060fb8bde85d3136464f83e50a2e0ba423d4e3d8866327a294c88b0a5228926b8c55922b131960fb80ed232113c667a83bb09e2319264ac3691929308e2d5900497ef0d2c61143018b662fda091c579024500b6016830082fb0d0c0be430789be35c2071c30701c538e62208e88996316ac8004caf895e32c2133c5ab04cd315e2578cae8467169c119422f8b7608ba39dc067229d0dfe258837e80e7031403941f1895e07c20d5c09118ad05560d581548a77207439d42a58a760a92091c5e502450c26155830886030084180430381960c0a33fc43f0cfd15362d5854c99db178c9954b5599da2d5226ac7230b4a434c2698f8d137a26d41dd85b520010efe1df84d509e927461a889d09c2f0b1c3334c718b9e1d4434d87230bc2134c6388f8c8a6f166429b4dfda16e430c1fd8d689a9b42846a683fb2135112e2d284d31c1e112c3014de5891612445b74baf975e12bc5c34de1970212bc5d34dd39ba62e8a6efcaab095e2af26eac873096226fa6e9c4b111f9373e25789829b3b053c6ce8c109b5f03b49504a05a22e28121dec92d091e0ef25b9ca25091e2882479cb73095e12cc4794b7396e612c44704da9957a12c44564d9d82a203640a74d9ba3023574542427982ce30f425585a104f130f60b384ac8107020c61e4d97801612aa299c5950a65352e2f185e112a521266a588489b1301542844ac5965e12bc58e49c59586123c55947998f322aa425888a68c5710bc3154881910227042ab89c4910315642ad8ac4903b220440e4d879d0627cc2ac8b7c9b0b1784483486790ce47b44b74cb99972260a6c1c4b301e236826c0c82316ae456446d4d7fa62638ea6bec4930b9a)) (q (ReplayFast.packedGroup 6 0x3a246ef41618b6a03fc6318801156e07dc27241078bd22a4454984b109a61d8c72088a280e301c40c0800f0bc2171c4e285cf10121d443a786fd02e6041c5548a25156a058400d88aa82e715640078071138a06044dd899f137a058421988150b6a21cc1dd8c5d0efa26d44e184d91845041e4e285cf0eb21c6c0b98b15020e288444581cb839e0ba2083cb15020e2a9c32688a8820f2c544e285cf0e9e1c1c3a886fd0b8e2acc0b08c0d0866205407683bb0efa0c9c4578c9f05b612744528fbf07ca3584083847a82e728745468a8f0c9a10cc58588a280e3003c54e800f030246f41e885e1101215640b98a25137e458c0e880ed01f604041c18c5300e105ce00785cf0eb21c6c2f08181101215642e38173136e006c0f3887282e7003c2e787590e361d4434d86530e9e46f41e8916307a63b940e581d101da03ec080817318a6288c803929883a3083c1d441738b6a46f407680fb02021174629929903ee33a40b9888a839716c40078a1d19ae10c43be8a9509b2308c93d8a7e8303003c2f081cb03022af42ab8c9b07dd060624481810aae2ada0e5c00f0bc220242ab8ac6830316942f086630ea62fa42e5411b90d603c44ba400f8302003c08d8a7b0b6e172c3a8869b0eb61b2c3a786a50d5e24744f089db12bd0606007811b030229ec2db85cb058e0f8c07687510d3635740fb8c5d0396276c0e88233001e046c0c08a7b0b6e172c3a8869b1aba07dc16383e301da072c120c9db10d508ce80c897483a3003c53d82c70b6e0f8c07681810b961d4434d8e7e83972824442864d232227da0c0c00f0236060453d81cb0b6e172c3a8869b18ba08cc47e8dd31746073c80c8b7d172a30940e84233a1a628244428d7d13d1072e2db85cb0ea21a6c357874f0d4a1d6c365891c8303003c0c08b328333172c3a887530e4608ca0c0c00f023627848698a7a823716dc007843b0b961d6c36587510ca629ec89881f7058e0f8c08d8439030203c45ba911903960d3c1a882ab15ca0d0c14280970dc2054c19d41818b6e003c21d85cb0e9e1a943a886fd0d5e29ec89881f7058e06641f1811b0872238c47a84af091e090445d85e306a21ed466681810ce90906007819914f6046c21c88e311ea123c25785b70b961d4437e913103ee09042f2840684830d0c007819914f6046c21c88e311ea123c25785b70b961d4437e913103ee171c1c882710776141c2cf84e109b6240c120832710d60894624443b801e29ec0cc811b08720b1c2db843b119910e616385b707a611fc1f18c6519e9046e0078a7b058e06642db84390b960f8c3a8869b023610f40788e82887b23f42db85cb0ea21a6c21e8a7a823729ec2258a7b058e16dc2e587510d5e0f8c2e38ccb0236334c28f8d7d15e9112e2db85cb0ea21a6c47e843d9b5221aa21cca7b08722cca21dca8b163510e62db85cb0ea21a6c6d4895e880f060447643a38b0e115a0ccc00f0b6e06642e587510eb61a6c3658c7714f50ba62478f2c830310cc0c08814846b46441e89163041f084c40f4199801e2c8c1a5800f0b6e2cac24485c9014a066458d843318ad066624480ff17ee307453d4181846a0eec267850682f718fc684410f8b961d4439180ef9c82117a069c3cd07aa00da00cd2a50a9232cc14a8e50801f003c00c8a4b09261f8200cc00f003244c40fb847f112e2cf2026c9fb13b625e2007c10f003216dc07785cb0e9e1a943a8869b0ca617842e382e9001e127402682c722624cc483c81f700923484069404d8b6e172c3a886fd0bc20f5c1f985591af626a40bd8e4d1029003e174810f003216bc2db80ef0b961d6438d874f0d4a1d4437e85e10b8e095c0cc83d7093a0c9c8478539030241dc00782130abe3fe4026820f089a0e8c535889b039e3cb21d1cc9f044a0b9c4968bcf10b5083e494822514b501362e3849d07ae295c73187f3020a03641fb8edd21020bac0268bcb0f1e330a0c0c3bb21d64204026881514ca24ac7138180809b295452483e514b5003e7df85390b5e13bc28390770b3a165c318804d209e42047fc81e1041e1994379856f0aea42448228243001d06662db85cb0e9e1a943a8869b0ca6171c1639131266241e40fb80491a421274069c32701a60eec8759081080e0e8c0cc88f307ca08948f688e6880f16dc6bf8ff9069e191411f90ed1d890e8e2db85cb0ea21bf41d18dcd102a23ac1128864874716dc2e587590e361af40bc81e7839e13320bcc8dd11c20f9446940d3a66216bc277850702f241dc2ce84cf0b2e08d482780d307463fe41e481e70d7a1b3c2f8925f0f110ba658a80188433269c25789aa82f716dc2e5874f0e0e1d5c39885591af626bc17489a482f3141c83b84cf089a08d2087c10f003216dc07785cb0eb21c6c3ab87310ea2194c2e383d10efa006c0bd832f043212c40bc8a608433225444d8e7110b505ee2d785e10b6e227c1f7855902f629844d481cf199a060693d8a3082f716dc2e587590e361d5c39887510ca605e61e8877d087e4a840768173149a29ac738892c82e7131c3af8842821f00642db85cb0ea21a6c99880ed1cea44c200cc181021e291400c8848821f06042db85cb0eb21c6c10c810f07ae1dbc534876d1e5a2962087c219030203bc0878b651701043e89885b70b961d4434d933100921d3c35282c720f21d6c36587570dd2) (ReplayFast.packedGroup 6 0x153a1ebc0b122060f040f890e123960e1a1a9c56f06a50e1e8819199070d0f0605890e125290dd63ef8c6c83e3071c8a98374835b00d463c41ab8aaa28aa08dc7230d36117c5668d5d14f503d685085112005028e1a18f8b035a105c04880a305b206ac5aa40b18162003c20c80f5087e043e8e7927e81eb02c40078419244238cc2e587510dfa1abc07a8847021e003c51b8a470a3e28aa087c00f021e046c3fc851f0fa5046e3cc8840821f2cbc58e850f1b1d03d6058800f01ea172c3ac871b021e046c506888913c6073c258867f0999046e2e587510e46156c2e691bb1855043e07a85cb0ea2043c50689fb111219344d9410f8b8e20d42d3855b0f5a360469792a281eb16dc2aa88008163046c2f08557016203d408785b7158622d425883e2821f02c408d80f509a6155c2f08e0f0776172c3a8869b0b4e10c433992b5058e11fc56189a3116903d608d85570bc229bc44f8801191902c608d81f101ea0f5c05884d30aae178408785b723be219c1f9410f8aae17842e38aa9021e229a058c2570652134c2ab85e10b4e11442db82c70b96436c70787510e9e08240fe83c10e6e19cc35292a5086e41e42fc80190d021bc420680b1085246842a5445189a6155c2f087990de622ac247857b0ec50f5e07a811b07ae1dbc269855716e620943b140f58236155c2f080f5023617842ab845108f616dc1eb83ee88a3046c44588711b92216a087c10f134507c608d81f10cce19a47398979023607c433384510cd3155c2f08669218a24e2334c4b30de5199e0f8811b0cce39cc43744518b6e155c2f083f310561144707466791420b24338857b840621720f8c1f10cce16dc08d84d30bc215ec52f46678236155c2f0847b944212cc33441f18236134c2f0847a81eb03d486981f10b6e0b1c6468cd513e107c64df864d137503d62ab85e101ea16dc163866710fe07c443d447b900222344458893112a0b3c23d457b946e0b3c23d8a668237046c2d890f90af5046e2bd88070c0a2b342db91311056080c08d4847a37605f2420c8b5138a34c4559482583ee1afa40fc4190bde164c2c884a7095a49240e08184900f15ec53d8605868e17bc2c880648b9b106419683bb0b9a13d22bdc57b0aaa32f4898457b8af629bc44f880113661814258855b07dd15ee40390d30af62222403c3d714de297c24785cf0ea2201c4d985e51c19201e537848f100d15ee6ab89fa8aab434c4e4417d883215540be859d184d0f8e404819916920f8a279c0f105c613cc41241998b4a06642bd8579263d201e59b90608c0b16c42f1935b146d0f8e42385790b0a0f8a2bec4d10c090e461e8839082cb007c0b244e9869615f220bc4e9082d18ae14d862a84cb17a41324165816a0592170c4b305c11f862d58c34808f06840234015a25600523efc3fb18d117561289304892312446984485858e0b2449a447b8b4a12142ea4123824611ec1f747b5a666214a3d6d0d314bd1e9667c83fb1f751e2e490899321a624ca008c1db002107ce0f985508f1332f4529477d81260254255476d804208f216ac2d51ad91d763ae92a08ed310cc611450f8a1e291a3afc18f0ca633f2396c349063e477207ec59d01fa11a2209c59d082510f621f843c8cff322433f8b568df70374430467f89162e4221ec67f08791bce07888468dd33efc69e824920891b862f189568cd320041f740e781ce10f2110c34304410a4657782b307ca163a0a8c2910cd105360a8814d036e0472135c26b1f6d12ee0d884ba8d7b15dc33acf2b0585199648b84af1225194e0c78d0d048634aa276c1ef09d918be1d292ed0db118162dd82251fce1b9228dc3e50a3510e60a18145087100066cf8e19000100be01783d91ebd15362a6919888f715ec23d45cd899e15522a6c59d1e71147e28f87b48a9312bc578452995aa12bc569451f82a6475a278c33706e60cdc0df833c89ab1114254448995f22cbc1a88ac288f7169c68244578e8a46ec01b444b9a7e0e6220bc4170aa910f625f84a88467431c119903c887715dc153921b221602fa21ccc171959101e06790371e3d0ea601983d8802f005c1cd4395a26a4c1c1c9439188c646f422143539c564d4c2a0433b8aa2154c04a876886630cc43d28d01048e3ed2198cfef180a3e7a174c05f07b10796743903d1f223594701902120ca0794107c177041e1f7a03ec28b00f9005e8d4801685b73e6c6e3825d1fc50aee1ff83fd20e901f60648247057646dc03e42719b3a0e52119c5472195083e01e803b0001081639686fa83a307445a58b4109022d4a0e8c1d117f2120c5c641d190822dd20c0c5a7078610cc88941738cee093a038c5a90df21c9c1e184f50b0e3522007c071001e2b320b0c4911b9903d6869887280e3003c54e8071001e03d40b08b150f31058600783d11dca04040fb817302c228920b9c4b1111605866d78382820346f48c8929901f60404629410784020ac434740f5801e2a7408380710bd2003c2f085cf0ea21d3c3a9888118ba03d46ef8e4909a629e43b140f582da03fc0b084490d5e1a6c0b98a2713822a146758331040a0944068920f01ea0d4c31741738e461b5c7c641619526135450e410780e2003c54e8106821f431448841078bd214a40b981070b9e1d6c36587510d3617a407f816118c6043c0fb8a270f5a366a0b9c5e90f32))) (q (q (ReplayFast.packedGroup 6 0xb3e1fe82ce829f0d5c1398055029d0d5e1398ff9256a108420d8dc71fee04cc08f8d091d6e0ff423882cfa22a1b02139c4611fe604ec68480410892049409b8eb71ea6068c0638273269a3ff4878916f07ea14847fb85391ffe15d404781ad08523fa4354828f0e7509ce063804100fe183c3688c1f078e3fd41ce90f0845b15cc7f4422787e23fd210cc1a3036b04bc75b402587fe0ff47f98ffd004a3fd20aecbfd1ca9041e696810718ba086208bc2cf04a213643058d790459041e6968c5d020e106490a8de0820f041c0ae8227083248840da8ac5022e147c358871d0dca0f5a083c10710fd045e5d584af1705041e08b8107142108660ae8227175e2b141eb838704aa06d657c84af15d1045e696801b044e153c6f090d3070d041e69681170036089c62e815d07ae06d45d78107158a378425782b104020f8a0dac1171a5a006c20c92210a81041e0ae8227158a2be40838de0822f16b429e853f043206d408b8548836b34b41138c5d02ba0d5c29484c304e60f0426886e5103606d21abc5e91bc20e1c43b835717060f0c5af42739a5a317427e41cd856207fc2f487510eb61a2434d81cd04e505766968349044e095c0ae854b0bde085c10c831f186d0866113825704322fc425783ca82bb05740088d2d06924ca46f0454b9e1a34b20aec15d0cce152a338d34b0dc905766968f0d02ba223c333cc2d1a5915266e7897082bb089c1038d2d21c2440c0ae8d2d069244742f7822704ae3174446866704a2085c61944fd95c612bc57943c18a922b82113c8250a9e0f044408d2d014a0d2c33884fd044d19c6696834b09fa17a42728a44844f173c86c822689fb07dc8d142278bd213f43388226896b0b242e78d59194212d43ad488f96fe12bc5d2488d95ce12bc57b488b888a3b5c01b48819a5a3aec6f0487f956612bc5614873838a12fa412c5ad104a17ba050c0a107aa108a412cd2d06960f020c0c5e70bd2060240dc72b0d46073664182e3059a1b2c528919f034a1ddc25781cc8c5f023c31743518a7e006a177c2c705dd066e1a8819a896b07dc3658c748337066c07686ad0d361b0c25a419b814a0d2c86e819b0392206a2d4c43f0ec5162e2d4858a87471c0c1d1470d8b564c620c7c18f06611b7e4128c02893311b41fc86bb0dbe1c3424c486780760304141885d9d0a026a42dcefb0bae3bda340c5a70d011f2e22d83d88f2b023491647758dde1b622b0cfc5209209846f8435b853610bc2b0835a87df42ec1f78a730f9626c22f5c2c9059e248a1f7c99114e6284a003c6f7000d0c862f58dc507dd04362e08321021a449a110c4dd0442009a152c77507e20a9234ac9db05623bc2279c6fd0d3636b425984f284ab0ac407c422d8ab208b210ac5c309b60c1c12a850307aa31ec10a879481f307fc07c86951d9d214e67b8fb307fa3ed2423c49b22192106529918115bd201e1f286268ffb084c10880368de70b6419f41ed869a07b419f4627a0be356c123901489e30154283435386a6257452081ff13b90f2e4f98da314b1089e2728c6081d738ac2d8843f0a4a4c84671800f01d60f2c62a40eba64238ac292800f087e338c2cf82270c4e03aa1e5c3cb0e69105e5e28ebe854f0d0c26e935316d6105c5aa82d9054e13c22b8c5711a81145e268851681a7034c37945218a420fd2329c08d2681063e403818f0ffa090c3298471196d1ff667e84711969063e0c78249048e1ff2415d01104863f4a403c80708e23aa460c8cba904b23dc60a45839326160c4bc481f8c8a09fa1d4c01f07511de63bc8466900f194c7d9480180ce01b469c47f9885e10b484147a58f4a3ee23efcff508563fea3e1c41b1e610e3e000838f07f2386a3d6c73f066d1bce37985068f17395c01b82130e711dbe27089d0888716745ac84428ec710648c54729887e16c47108b388c6318c487585028de7018c629468f92021a3c53a40e78b42039a347c0f117011a062d485ab14b119ce25f84a68ce30eec9aa4669931212c44364667970a12bc5d64665840644922e6c2031a0d160e4c0835d133515ee6a48587192515a63e189ae8aab035402341178bce17a443391211d7a24b44b7897b130a045c4a7421989de2fc425782190402155210cc6650406086208bc2c9022d1556103892881e717042d680f30625153e5d884af1711152e53684af14b9143e24183f286bb10cc2418e08822f10cc08b410d85a20d748a8810c891f0b447cb4339867213d223dc059014d1146170890887e710cc2dc86828673160c19c8728822f16e41f940eb822e03aa0aed24920de15a40ae8c4e87e7169c8b543e395d21a3c5c343d79d7a262a1e0ca0d095e27ea1c3ca6f095e297a1a9c4ef121d0ce6381874a857f007401741f19a0e29ea0d5c0b103560d2c008800f0b8e13bc0f891fd0bdd07c61a5856f0a8246d440f405780ae438a0d5c0b1002207c40d591fd224106ae0588011001e06ac0f8c1f100220db42e384ef064e085c8398fc30a5a08043c541f18b8e00441a9800e83570d142b785ef0b2215420adc143027a4372088c3451a8a0442008c0b10a4a02c4008811b85824d42008c011167a056c0d58b010b6e046c944415b89de1e2a088c4191d610046058801103b6440c8cc8361069217bc2ca833902b60e1a008c0b1220646641e081f100220afc1eb81111882) (ReplayFast.packedGroup 6 0x15bc2b18ffe804b01540048f21002a011c7fb80551a12031c0338007084e069c047862d0e2a12f200ac1bd01260092004cd09018e017c71b803d00ce00240238ff7000e109c0d3808f15621ae432591e50c3e02cc32d828703a60ddc1578fe90aea0b0c00a82570132371a012c287017d002602f8e3702ee09ca003c0471fee001c2128ff5085200fc7ff400780123ffc03f8ff9000e0094684804100aa3fca020c0091ffe01fc7fc800707f23fd401fc5211ff9001e0038ff1034a011c7fb808f00be38dc0208d09007a031c149803e808300247ff80071fe2010c04882930081024603f8ff900be38dc0368ff507e23fcc22782188087032c11640419ff600247ff80071fe206940238ff7011e017c71b91830c461a5c32d80431b8e0244027804102da05bc0538f2104ae070405f82a105723fa2020c1a5008e3fdc04786230cb60102021c1a500be38dc0bb8041878208b2004c0071fe206940238ff7011e017c71b829b00123fcc0208dc70086030c04b8133007f019c01f409780123fcc03f8ff9012e05ec68440978082371c02f8e37018600247f980071fe20a6c0d280471fee023c1f88ff500da18948b68053012e1ec201fd137007d010600484211fe500260038ff10536069403f8ff9008e3fdc047805f1c6e113c0208d09041a00243bb814e8433011c7fb83a100be38dc02583c70e4a1b3a106c0471fee023c03f8ff9000e3fc40d2829b0082342402f8e370c7e371c0618df90c49010603383ff018e44dc020400780fe3fe40238ff700be38dc10c8ff30096113c1d080071a120ffc8a38040800f017c71b807f1ff208647f9844f1ff6001c7ff838d1876371c049877701a23c82003c05f1c6e08647f9804b1ff63f8c0e48295000e308404980911e4206542fa8dc70ee20832003c0471fee3f8c2a38ff31fd2014c7cd92cb000e1a1210cc13300fe3fe4085817b87fa089a085c05f1c6e10846e38177093102be3aa83030d2101fe03f80471fee02bc7fa842500da023c02f8e3702164d3410c8ffd0aea15bc7f48fff01960a3c312916d0f56053e31f8dc68217011c7fb80af1fea0e94212805f1c6e10846e387ab0c321b3420780471ffa15bc9a4407f9ff6017c71b810b029e342401e80c700fe183c8b684210891053e02a810b8216047e06180c702f6371a085c0471fee02bc7fa8425074a3fcc08f865d0c76183c02f8e37009601b4047807f1a1208643128287025e3adc067810b029e024405f8c0f03823fc4790835522ed053e0238422823f1bbc023840d1fed02be02f90f107ea191c73d849c808f45bc20e8dc7015e3d4c02f8e3702ee106c7f9804b008e34249a680d8815f047c20d80af0282053c8b7934c829f017c057841b1c6e053c7908175028234247f9804b01b1053e04480af00be38dc0958eb7019e128c7fd81b1188a0a1c8b78ff50fbe11d48aa80c1029d075613d84750c861b8c90f40af815e047a0abc343223902be0578f5303aa3fec0ab84a31e41055e0578f5300be38dc0bb81570c6612b2057cff900be38dc0578d0901820b6c7908175053e0f8a16dc0af08160b6c2518ffa815f45bc1f18ff51ff2049c75b83f9015d0b2e0938eb6815f3fd41cf805f1c6e113c03680430112033c23883d726de0fac0578f1f080e481432182cb1fc61c3c0f18311092d0f5e22780430fea1b6a1acd04d21ee1aea0eac05f1c6e3fe406181a702ee13040ea841b0cbe3fcc36e86bb07ad0b6e68480c11fee3fe4684805f1c6e00f4623841d0836371c7f983ff00fe0364306816d02ee05d435b86391ea63c848268c4510663adc1438377205649047f8832903660d6204bc09705b51266099805f1c6e010c06c41b59eda37e431d40478836107424c8ff31b8e18748b680890186455c0238f2122de06d2023c05f1c6e034402341b589463fd4036805f1c6e3fec3ef81a7036a189478f82871d6e06f462d44ad80be38dc0b780d11ff247ec1f1449980be38dc20e84498f56371a0abc05f1c6e03440d0864902ad0f8e20d8ff287af45bc7fa43c1819647621abc0cf04f506d62368475036a3fe20a7c1411a110106020803e8267015468441219ffe0a3c7f441058aea15bc7f48fff051e180206cc6c101821daa00ac0151a81017e06c805f026e3d4a02fc10501b204ec68480c700be3fcc02081210fe6049475b81a321e23fd49a6807f169e183423a91e50d9a3fec25f81c11e4242b436c81711fee047e20e8dc6820b041406c813b1a12031c08f81932239047e02f8ff301b204ec684804102da04146e3809b0c3a45e43608ffd269a14f49598422820b0364090849c81b33fe40908835020a3fec2e38ff900be3fcc06c8f530982126488683f51fe90366099811f1a123adc1ff846f169d017e02f83f11fea03647fc83571ff611b40a7435781b2041625f91e9038a34ca06cc0d902420d5c24e40d987e23fd420d8ff7074a10846e381210276342406c805f07823fec082816d10cd0f0609082e9075e0e7620d8bcc86af14fc7fe40d982420ea406c8eb707e23fd402f8c4706ae3fe424e839d01ba13fc2ed439d8ba23ff21c3c41b09590d5e238814f969e0ff40a742738842371a0a7d0e91a11048613981211fea0fc462384630b3216841db412184e64ad41ab8f5304e63fe4224841b1fee0e940a781211a120ff417b88731ff5)) (q (ReplayFast.packedGroup 6 0x4d6c6cb8099169a04043bf806e813314fc62885090b3a0e1a037cd97002616bc9ad8037001e2d346908327177601bc1fa8099002616bc9ad8037064e02ac278409999c233446438d3902e20262055cd210a320fdc2d7935b001e2eec04f859d0b2e02a48278007001215d441a849d1bda20c448f406f802634842d7935b001e2eec5a6809f0be601bc66840a98f261f42037c09f00262d342f98ce11a420fd469c809902de1f9c651403780de0b4400980371ebe141c672859d0b2e0c7408c84bf13d500de009841b079a0f5401b8c95097d00de3be8d1f094e07d401b406f80262d34690806f0152024c0b381690156129c93f859d10c2141c05f842100aa08c406940ab89422f32054c4ab1c22071c1b38c4e80df16bc00584a3093e38441b380a880c742e4491890b040e24fa02dcb6d132628540ff8a74807f339470840138026041405980c0805f1e4c610857680270414060800b082a128c05581c71c22127c05e833f0b364cbc16b859f058a027c62e802f0de64d6c73081bb038a067c25b8329083a106c8b7875d00260c9c031910d1db201bc0c286b300b600fc06580d702163c7475685551f8d00fe78c803f02e236e206bc6b301960de408580f71f563a9c06b410b9b32370c6de8d8d1b7e03542168bd881ef0de45f7825b1d1e26da037c06f1e163cf47a28e971e823cfc6d2825b04a501be0c58bf106a603dc6fa806f05d9018e0a2813d00c503de08384c90e2e1a6c34081d1107a178416f911b01e2361a037cea11eb236cc07b8f608027011c085806f03163c6c7db8fa51f5a004c6dd406f8bea05ec0378e9a82173dbc7a18f5d1d3a3d946d580f785d6090c3a640c1805e030405e816701ee303c25540c1820a027c62e80bf0242042c1a081dd068217b42b58c5d1e620cd419980c1046e170c1548575191d030606088050b7e0eda060c00f064e0fbc0608f428217041404f911d0bde38b4085835f064e003c1f78c3682433cc40908595066a17ba090c09f017e04847988c5d029604cc2b785750a8216b488e83330552053c11e904f004210fc05392170845053e798911d066615bc04f8c5d03ba0ca40a78323062d053e17f84bf029e06141728f791efa3dd47b78f5d0a8e0d6a0a7c2e51f8a3edc74f835b1f8104ce04f8c5d0296077405f8121026633940a78315097e49fc1918aa3106a3f747c88185831605ee5f881cf06a5053e11887fa82970d845e14133820a43d404f81211e6231740ee800f23fa49bc8fe81331f863d347e58fa1064e39bc25f92c90bb204f47ea8fe11d6638c4215847509760bac45481cf151d04ce0a9818b17e20d4c1f781cf0bb2176c7ad8f831ec611fc0a282ed101a4b2439987dd1d4504862cc8672823f0fbc7e1410b8bde165419b4105883215348eb855302ce0612017c01d264200ba07bc1671b2a30f2055c5ed015502ce25f800a813f02cc1a18279097e027a054c30d0151030659d8bb1039e2422059c09f0686128c68540ab8b2a0cf204fc77d02fa002c1a18d45094d026647783e511b1025e874801f00a230440a54091813e0a0203fcd43048e412203acfeb1a85017e87a8fa0809716ac03a4043925608044d4404193122cb45d68a0b15ee0954536403f9e323e647d18faf23623aa2019c86d058e16ac4c4866919aa394c3c88e2312ed00965679072802b0094004d057212d001e0038f53002a01040044015802a43c41da83f500663fcc0128d0900be0ffc7fe8ff908d200fa020c01521e2008c02f8e37004a34240038f53188e010477e86c10192371c7f4831b2452029a020c0471fee109c0198ff307421c94306403387e20052012c0071ea6050402a80071ea60b2c7fc8ff31ffa014c7cd814f00be38dc0678069089e011c7fb83a10096023c01283c9006617fc2fd86970c6a03dc10181048067011c7fb83a100be38dc227804b004a0f2406781fd03f603dc31b86970209009602f8e37019e01a422780471fee0e84025808f0daa1b3c36986970be218d407b81f90209005601280071ea600540238ff71fea0e9402f8e37024e3424095803d1ff20b3c1fe8dc70156108436890291fe500960038f53002a06dc7fa80251ff211b425f8ffa804b001c7a9812b002b3fd40038f531d6e0054012847102823fe2012cff5008e3fdc01287750c7500960238ff71fea3adc1d28425002a017c71b80cf00da023c13d81a916ee3fec7908ff100a63e6c0248025081e1bc42fc81e31fc500960498c3b008e4d2200ac033004a342475b80471fee3fd42128ffd00be38dc06780071ea6011c7fb808f188e10842f780151b8e03048aa88d7035e3c847f88187205620ca019ceb71fea001c7a984750011009602f8e371d6e033c0238ff71fea10940038f531fe64d340ea8009a3d23fea003c043008e3fdc0048ff30742017c71b8007084e01046e380331fea0dac0124033808e311c019404187421e343d54033a1e20ed401180330bde06340204025804a011c7fb8007084e069c047806d023e1892021c0471fee00247f983a1000e017c71b8f210d72193c37b82828083461c93d80a6807f14f424e4025804a3fa47f182950ae63ffa012c2891fc500562ba856f024100260e4805f001201540a34009821601546848ffd00123c840638067008e3fdc0038427034e023c1f88ff5004a0f9400a91830e26) (ReplayFast.packedGroup 6 0x176c2679231038214240fb82c70b7a43d46ae86990d42180c38d8433099a00bc4b940c792d60a9429f847f0776031c9568c510b3a133c2cb85db037a070408b8923125e24a42de83e50a1e3c3c2f584b72526249208bc1c1054a16b408b8941127206dc2874117838214fc23f85bd058e071460d897302c63aec4a58117122507164ca83f312e9070688f8d4a837b1dec4938959126e257c21988150bc206f2063c3bb08fe07dc06341bd8e0616320dbd1210909031e4a3897912660256955881480d7126c08381bb12f221bc4b181b7126500be1f28e7d012a216c80a8d5b0c1a068c06391e50cfa353435c8f3b012600bc81d8dfd097201aa0ddc53f0c1211fc4a38933058e0c9424d85db12f2165c28281f705c230b443741b7839e03c43c787050d961964351838106fa324414682e28307169c0c140d98b2614da06bc56701ad00ee01d80d881230d2c048415d865605720d8c3af0f9501ae035865282f7165c0bd41a9a37a08d20c8d1bd0cdd0636015843a830b04f421c41838aae082a0bdc591082505de2ea869882e712c4130826311fd05c62d2832082df2d8c0b3cb5711b619345a241658c9a2b620a5c2d704f9009e1528bab004e04cc537814b064e0fd40b2816702e6041c5bc816f0b7216ec55a416f95f205bc1fa8a831cae08f40bb836d02e203d40bd41718bc616ac267858718a2140c5f981f707761a9c8c081710c221a8423f881712f505ee0bd822f12f505ee2f184330a1e308c1dd8699118e14220bbcbc706da42820b9ca6f0266009c0a5832709360f4a0b8c2f10c222f744bd416f8bc616ac54f8965169e2d442dd86110d4e1a6c0b78bf282cb2be40b3813314de009c0a583270b56476c0b28a9f12ca2d3c5a88b530b76184426c86a70d360f9c0b7d181086607dc5ff8b7882cb04cc013816f02ce01cc72b8d4d083612fc05a830702ca1e2a0b7c793038e4b9c2bb4167826616bc93d84888297395c11e800702ce053c2ed859b029605a48398f97091105a61b683430456213c030414b82960db4244907282cf003c93481f702962be48c086a30eb638cc2e5414ba2ce0a9a013c13314de14fc29c832702961dbc11e8007029e003c8b3802703ee44c455f85b30b961d4434d82dd054e2a0a0a7cba91581052e29c853f077613fc280814b000e053c0b38ac1044a2eea0b3c00f253208845bc8ebb15f241f404280f110162a6a0a7c14f1d7641f20a7c98912ca4a64090414b8842207a099c34726510486083849116f1042e11280b98172186c003410599ca123a07bd2210ace138c8b78c8a81af138c29e86bc81a710fc9509355065a062483740cb86860af414040c18b56276205bd2b50f824a82057c3070f1502ae0fb81008153080c15883db02e5026634d8da8812b39f47c789491ab5021e962801080e7014c6c4406f81e2162a030c0830aed00fe7938504806f2ab44b98a5b13b627d2019c46f2185004e2c78aef1a4a201c159400b9a36409c1248fa4801341247e282491a85001605b856c8007027c194800918ba085c79285af2652348c9ad80330efa002c5e08d97094e004c24a8167066a0ccc2cc83bb00c2140416a80030f5243ac0ef8055084202fc0ee8be7050e00dc2b9803f0322330402380050c4e021c039806f20263d5c7f6900f084e02ba039c4471df23b247688d91036601ca043d04b1cd2351c6f99033041e3dfa037c2eb128d011e23f85d9106900166608be7008e1274037800520d23c1c8548f930e8235a2002c42b012a021c23a8cad000a39b204ace5b1dd63b546648247015d01be71f90251d8210ac04340478bb20c9c355403fa592359c551883503c900de2cc803705ca06445a38d67026220d486490cb04660d6c8534037823a20ec2ec847f006e3a2c7468e131cfa11d471f851100de2e6473585471c8d00de5f3803f006e011c21780951d82021e0678086812b3d5c8078fe51b96151c0bb8906810f06c423a827b22aa18ec3ba9242808f33046e88d17203a3b0c80b803b019e18ba01bc0471c0e42ac78480371f29011e0238ecb1ec640d401b8dd880df2b244828b8314ee0b9c6c1404799822efc0238e011df6428401b8f8e808f2f9c28880471e6a490a023c42f0c5618b46008183214500fe8128e051e0e42a47c9803785d6408a019c009013e317410b93290066004c28085af26b62f342508036806712dc004809f18ba085c99485af26b6348c04a84a3093e00dc29c853f007e003c2af8033064e2eec04c8225008d00de89481ec802711ec21140098026348c00985af26b62d3404f80370012024c0b381690e7214fc193806f00162f04253859d0a0e015424e82b480df348400780930e7214fc5dd8327096e12840198099044a001c11e808700dd02660078a97159628a44e388b3158216ac15881cf0206263a037c327047e08f487684e1253221843f281468067003c4a28999123e24c44b085e10ab200ca004c0130b5e4d6c01b800f169a348404f8d9701320c9c5dd806f015616742cb84df0152413c1fb8007001202cc27f899912d221b448f893112c20aec2f085590b56329c4c540ab9a4216bc9ad800f01322eec19385052532141c1e683d507ee15bc05580b3000e08fc30d80b70de502ce1228c0681570eec4a2899912d221b449889770bc2136416384b30a1e25fa037c0130b5e)))) (q (q (q (ReplayFast.packedGroup 6 0x128c21140ff88fe113c1fc846b12d62924101850916b50346732907b1bde2fac0ba8141024e3cbc8478ee10946422c878908507f211c4486401da1d2008c00e809ba1e2421200ed0e900a2399402a907b00720074010863f1bde0e7c07f8f7b0186026c79784a32116109442e840c8137020431f8def21d2008400e805520f6014473280ff1ef6030c1cf80531f8600e40688123211e04bc770902301360b9430c8155260241cc96c80068247113c3bb40ff8282423c66f90bc81af1b748ab86bb211e04bc1ab8ee0814f406c171408f9cb2462a046c1f30479022e11081f705c603b40d4405780ae4d42040c08b0102208486a88448117000c3a886af0246200a044c67f0b9d0206053880f043a02043de821d01021e6c113821d01021f3492f86550dfe215c04487bf10221f1c62687c88113087404082270f9a497c32a910910ae357480c8da903ee1f1c5ff87ce81031ee4113808b01120234158808101ae09bc2f4817f0cae1b248cf4081810207fc6c9822681030ac4047822701120234134868d0cae497c3f580810fed035e34586c7233d023e42b8d67011e035c10381ff0f5d023e0478089011a1e7c15882690d1a195c10640d78f3e022406b88511d261f8a06bc21d10ae029c06b8a7b0f3e1f8c15880fe811f0874116821710ae089c10e8199011e022440883231b1630e47de8dbb2566107c2f987a510260e2c5ad422d9ace215a040c2c70112023415881ff0101089e0cc8796843b1fac10e88030686029c4078227108a497c7948655105e1bfc078878f1071089e0cc8857043a055c3c2421d83321e5c422821d24be19448b88122843b029c407420d8332029c3eb820d14dd066642b911f25621f54401808b011a1fac62c87b882471e043f540ff8ab202240468201254a1a1c13640a790ae354c07f80a723b64a542cc91a6814f33742d690df08322f9c2b79249014e167400f876281ff30b4422880301fe048c0cc84b119ba14ec3c14199811e02340cc8cf114f50666045808d06dd048e29f808b01121fac3cb87810d6a195c0c886ed105d03fe42a855919ba1f52075c1230332434c07f80eb14ee1b5c41b41238246434c44f4199820e156c59e8cc7020e048c2ad8a6f14ce227c3f485e318ba28da091c55b21a6048c1008d5503320eec6aa8a6f043a0ef440485e30006249210ec43f256a11fc40485cf0bc21d6453d871b0989048e869855b1aaa048a10cc3630711083692f878283a3074453741fd8aea44b20fac96110da073c4c441ed82de294a0efcf5514dd076e821906d06f23dca059c0b300e907665fa85ee80cb0c94032414d83fe080c71a89a1203e27ca085c5b90b7a250205cc7b51abd010e04b804314c5025e10181de80cb019453380651266177c29f806503ea302c8938a53145629d41f282250afa02e44d940658bbe14fc0fa8c0b224e019456389930216177c29f821700ca2d6c0fa9127012e2fc403181ff03fa121c4ff40978bbe14fc0328b5b012e07d40f69127158e0b1c11281fd0cf20ffc7dc40658bba165c03285dd0b32025c10685df0a7e07b4893814d03b2118c2c141d9a24e302c2ee81ed03ea166404b820d029a07645668abb06ba118c55941d984060b1c11281db0cf20fd415d414d92d62d84101845f0e561a8c6628aa4812f449c2ef80550a7e00ac0a680970ece16b49ad911d043215d40ec843c84330e146ce41f58bbe14fc0fa420d88c6041a0facc0b03ea265a105d2b5020d07d660591271592302c5d581f5041a080c0f68cc50d421c0c1058c0b04321e3c95a8b828433302c5cd420d98162eca105c1f503da177c60591270776337429f820d042e082c5078a0113ce246c10184871f7d082e2ef853f077607d40f68c0b224e082c0fa8cdd0bbe14fc10b9127181607b41dd820d03fe39145ad8fbf090e2e4a105c94104162632107c3fd1f75083655f8ba1140e082e16382071a4d07e65cd8ac9170624145af84330966120c5ce41f5981629da0f6c1ed181607d41058a5b03f2177c29f892f149e29c41e18097113612cc87e87010e4e20b466e89ae8417302c0f681f5012e07ee48280f1170507e60f680ed181607ec0fc8b6883f7302c0f68a6501e2025c47541f58bba03b40fa41ed8bba03b42cc8465041a05b40fd81ed0bba166c60585df224e25e411280070656186c2af823d0c8a082c5e1802100620e641a387d323660cec4fd84fb04a22e1a106c09703f61774076859908ca2392105c61b0c8a0e4a0fdc1fb01e2082c04b88f0841707ec078820b0902025c47c420b83f603c40f681fd012e21ba0fecc0b224e0894003855f047a191401090e90dd107ee0f685df14ce29bc49984330a7e294c53a8613040a1d2a0edc2250406001c2af8fbe812f449c1a481db1cf2025c13841f98bba07d62cc846483db17740768599224e28ac2328ab301e230b445a41e5944e03c445641e387a24ad20efc1ff13fd07562458b9683a31ab457c40aba53a03b405582e2838f209c38041c588be29ea0e0c307035900ae018802b19be0ea20dec4d11b52080c99a41bb8562080433841b781e2058e10182e3043a0e8c350411788322f3494a40c78e46080c76f406b89ba35ba017cd670936041c0dd853f054a01ac4b58631018e24cc29f85030b2e176c0a2813d0262050c3bd82a508fe251c29f85030b2e) (ReplayFast.packedGroup 6 0x22c050805713d90286044875116b60f6c529408b8116294c12b8b6301121d4434d896b1d9e02bc792801b000616a405040af8036137494c816e81432be40b288b68117294c4f68b6301121d4434d84dd029e14140fb884116c602243a8869b0036022c0b3409b83fe25aa037c4b300dd0256160872c810717942f0817114f501ce46a87108097051400e40479f622d0c0a88e1c807f1f842f281bc807713ec04d82591bb500de10b811e805b22ec2ac8874804f0b240138c830ab221aa013c67f042a21f443d8e3d1105004e2d78003190900166b380130a7e00148ed8027054a12fc05e8ed904a10016009853f142214fc01382a521ea0fd401f8005005a011c0018aef0b1e14b428d8acd15322a2412a8a2a805b000c1594005808e0014013853f054a00fc917802d0936041c23f83f51cc23a6403990f5171e0aac2d78037000617bc1a6816d1d721ce402585031ac6167402c803b0951012e21087c3007737dc0a9803b04b6012c68e85451a9d00de0838d4d21560eec07a8b9b006e1a9c3618094808f0014013853f054a48bc1fa90f51cc23a64023825f2155011e016800509360aac6928c5d0422262a01fc005004e137429f8674805b14fc2ec85970a06106c016402f8dbe2e6c07a90aa800b000c002402d8bb2166425340058a7e2844152800500270c940bf40058a7e28442bb815d07ea004c20d92150009004e1b6850900a6004c7768d4d12d50016013853f0aee3b645089329069a18541fa800502ba0284874802d03ee3c946b1811d07761f0c253815326be061c2cc8149008e004c083853f14220db42bb815d1dda066411b873d02162532016c53f060e15dc0028509005a222a013c5af0bde3aec01f814f1cae136c3fd85970bb6176426e859f0b3a009c099834301061df4253841b028a107405a80af0a12037c13a818d020e176c2ec847f1ace036c01781df1a4a181c43240db830a1ecc776403f829e395c281803f01b6038404984452131038606d814f007e395c3be84d481b744748ed8082819716e43b4402799e6359c01340b5829e46f40d480df015d00960998061064e003c0a7836d0049020e0a780830a0a14242ce839c8107053c13a85770106136c76d4083829e140c20d8bcd029e464c1098e57088901860a7813300c2140c07280b50f52166c2df85c3064e003c1a1884f0106267402a8ec6816b01840a78505016a07041a1814f007e2d5205ac13301b6053c030803f0a0614140e080b506e6108406540b5816a0b640b440db829e018428185050b5e0b4424780db1e460ebc1d88e1f061e0bf400d849d0fe6358206dc36905a23c4c0a7803f0a0a04cc2d787fd21f6057c07480e101b6259c0fa40e5829e0d0c72b80e5047a0b443d640e5829e00fc28183431cae039496c833716aa0eac29940e5829e141402985031cae16bc78982d10b86392c1e78bed01ba03a4072833f229a39ec6b54211805e09740cc81df046e320443241f983f229da0efc02f12b5018626d83430b3e08ac427814f00c106661298a6e829f066429f826f03ee053c04487510d36000c0ef8ebb0eb21c6c2808211042614e433f8745046a115c0298107093a4a043c38eef01be12dc8804199800614fc53e853f160a14fc13781f705923aec280821104261d1411a819908fe0e4441a414f9d7614fc099826f03ee14e42af8327000e000c691800f1776053c1388273152e2a1c1648acf0d3909ce11282c712c23c0c4aa42719452089449841f580a607740a3414f829e07d2137c57504fe108420e85070b3a09b65e684a684d3040424e414f9776053c1128a97039e22ca002d1670009098e31f8660840f081c19188111872041c093426193b61b148cf41f983f607e212fc0f5132d049e103812681f3155c3864095812a2a5452889c2812b041c2de8095148603e4177409586f6294439989af012a27d201bc69b0dfa205401b410b9a9600bc085843314de2a0c4c388d11309097649d802f127903e611282c7161a2c844ef8b190ee6320a025c25b04ba012c52789e701f22b6a12ec9d5147203e4568404b904609745408a2d0096272a12ec85f1372095450f425b95ba2a845ae885f161d094e017892a84a30b0c2bb423796f200bc4b64235a6421d72119c441077108564428dcd13ed03fe4fc853901fe171c24e8835063e423a07fc5c7093a20d429c908f0b8e127426d85c30a0a00fc10a81c11d76084463d823305fe014c17a81491c96097c2224071891a03fc038417182e215e42c28692846716bc37d4081810218f2118c08120e108b604085f6844f02043a14221810217f210ec08122a90836040862483e7020431141d3810217e205dc0bb0475066653e8b9f08a22e220cac2ad254105fe2d6853f0bb6005c86f85990b2e31442818f25000605d620d918a82ab126c03241278ab60e5a091c243208503fe1e185810bca0ce206bc2e30bd21a7c3938d188133089404c820307d9034612d82611f51026e27d830904ba3eb200ec0810c7e37bc874805300aa01447e1907b1cca00748498e25210a10ac06b861d0cbe026c847812f02823b845df8f7b17d6033c23a80c3056e1ec40e99155208e095c1bb82870585026e1cf844f07f20d6417b8ee1024e3dea00ed0e90046026c029863f00aa43a4011805101a20074732907b1f8603fc8478141032a)) (q (ReplayFast.packedGroup 6 0x3304043821f06560a8c126824b00f201ec1fe8fd71d5e3f240d7841b08423f446de842901a219aa052c06500aa0eec043840108123efc036807900f604a419185d3014a03a405e90ed0836108488e8345030e15d47ec8dbf06da12fc74886eb084a375c33540e980aa15d419880d9847e03a411c83af0042211c1ec40a5850e15d43758331051e08fc2918fde810303641018f43010e015466c83f11e8e0ff47a481311d2e054427785751e8215bc7a7828f085a15040e1852700f6142c24e845b014a03f416280811e8903660a884ef0ade15d42a0850b07e2021c1dd80c70dce19dc101805501b21004204807b02ce050c095849d1f8a3eb43548eab08b610b414785270a3a029408582c51f6e02063ce81b90101059e2a0856f0aea142c1f88055010e214c7ef828f08363f641d28ea50de903661f88055010e03641fe8fbb026a11fc953883481b311fc1268cf9043e04d441a80d908c9059666c8f431e8e175c1fe8f4882a3080c7e181651fba05440a18f4c82a3080c04381651fba0154681807900ce3f0c1f88fd5010e106c2108fdb1b820e94621813d026238c475987ab019e06d4811861d0eee074c23b82c709ae05420b2c055010e080c1f890b2814b147429380a482bf083c67c415d936624cc5158a470cf629da0a8c3c3090610cc0c08682829339048c0409b813613b208fc09b0c81044604d87a28217026c18240fd8136433207bc09b0635037604d80dc81eb026c87c40ef813644ca074c09b265d039604d9200815f026c0f740a58136168a035ca7d05922c12026c09b0bdd012604d8c84808f0c7c10c844a804b00442e38087008e3794083801b009200940268a7b0fde20242ac806a809b37942e787510d36041c052804d1b0a202405788b104820852057c5591111029609088f8809b3734026406b8b8e00944d9404d8ea21694035804d14bd01ae55788a7020626ea026c7510d360132024cd230021011e0088047009214e42e381010b8a1ca2024c09b00223c8c0238d731e2e3c94024859d0b2e190494e40499ade0042023c0110b8e00940a7806a802306ac0088b350022003c04380a5158e02bc53a8a1503aa026c2db854305f633d45ea87510e9e1d6c02481ff0d5e1a94365804722422bfa052c011014a02d60578ac6814b43bc0088087014a02bc4568a2702c22aaa052cb3514ea003c0888d770a5e003c2a182fb0ea21d3c3ad869b0d5e1a943658d9b19d60124563837b0b6e38ec121804715fd004633f80b5087e004405280e10b4a2fa42e48751120228545d38103022e2ed205ac0111092039405a80e10022000c2db85c90ea21a6c3478cea816b004407080e5115a2aac05a8828814b0294072822900221d92052c0a50a5503960088a7481c3026c86f40dba2ce05f2069c3c3010d02de0a781908163225c6739190815f0b940588b3505ca02c4057800315fe0c044c940af85ca003c71582e501622eca04dc0e101b611fc06985ed016e026c31f80e1050a02bc06dc0b700a602dc04d85af0bda18fc874828500a203a40a2813f01b630fc5f280e5185d03a604d85ed050a02dc2d78c5f186e07645f08141185203960ce870a81b702dc0a280da81c3014c05b40df8516011206dc13917f502de8a480b707be2f4a05bc0db016e164c8b78bcc81b7036c04383df01bd036e05b8593073902de2c980b7010e0f7c06d909901bf0dd41ff83fd18cd036e2c990f10766129a069d149187d02de2d685b107be20d45e940b583ca2aaa057c0870b6237943f840a1836619aa04dc5730136021c2d785ad014215045eb805521d231ac01183f718de0fe48fa8c72814315d404d8db51c4a2f5a04dc5b10b5a021c05783f10aea026c05040af810e16b42d8857518de0ff4050c49d18e5026e1ff8c6a811704ec0a0863f0be9021e043809b0646022c5af8e7b010d026e043809b0aca2c445528b570136021c2d6882314a616ac163800501ee2d6c5b085570142236c2588d291b4e325c93d87888143021c04d80f716c2021c0028b5b154a294c16383770b5a44841598adf033627b40bb80ae81372d7c045c0870116294c2d580a116c2026c4118557016a1be2050c00312d6294c56f80a116b6134420b8ebf07761a645a780cb01a62d1205ac7271a3225aa050c005010d026e04d808716ae12c495888da813702844f68a5305ca026a050caa512d617a40438a53037a022a04dc087000a2d6c4b586e50e561a8c12b8ecf042e000c1038a80811700145ad408781422d6c043808b01363aec197409b96c602845ad8087020e022c94e91bd22c603b433f84430706036c860408b81422d6c043810716c602243a8869b016a02dc045929d01da026c17140b7820e46f41e880fd253207dc05b40b5810e041c0508b5b1dca0cba043cb63010e02d42d2882301121d443888b610ab227b206dc1f704d102d60508b5b029e3aec0c881ec8143021c5b185a5104602243a980a10cc6155c5b040a196c603ac4f68b63010e02243a78751169e16d405a80a114f502d6083872301de3e34269832f077632c405a800315f102d62588003116d02868b9896a811711644f240878142236c04384b116ad021e5b180a111b602240438b110eb21c6c5ab867f03cd021e0508087068e294c794816e810f2d8c0458b5b010e02243a8869b015f1e2442040a196c6) (ReplayFast.packedGroup 6 0x15041fb848b07ca421485f8143174e073c7c74047808e02243ad8019004a0b444808b3506fe2e9a023c0190169009e013800f004a053c72b84dd16d6459c06a4027803229d2012c019004a29d4013802500321d92016c8e901e22d9a013c025004e006450a4027804a085c04487510d36171c0088541003200a40ff8ecf05c6000c0768e39010e0fdc57d8fd507ca2baa012cd23001d004e1e580f103150046715800f80220094009800f01121d4434d81070052171c02380271d9e07fc041801b026602243a88107010e4b140164027808e003c009813301121d4434d81070b8e169458a808704ee08542f0806d005a1c448c081f71a4227ec7b4802680db4b14009402d8b4a00b438840478026003c09980890ea2041c2d28a7b0fde38544d94013801e004c023807300da02dc53780890eb21c6c52f889f0396291a039c00f0026011c001802900e6053c0c880470006020457c88bf0c9a2ba2040c0130bd202243ac871b0ea21a6c0438de501023da409081e71639020600780290026011c0018073029e02243a8869b230207dc28284cf1a421ab43a781fb11ca032c478407381121d4434d808700e600b476788890ea21a6c7b489fa805b00b40b089cd0ab22b92039c0890ea21a6c055406d9b6229ea023cb15001d004e04487510b4a004c38880031bb9004e0838011801e0044012843f21824a6c1e893210b8e1cd4134917f032215d40238012802300941e8916301fe0fd411a84150465003e00c800f120202243a88011003216945da8a1502062e9a008c00f0cfe00644808ba7002201b40e481cf166a0c7c1cd406d80322e9c2e787590e36114a034ca151d9e29d2030cbb5142a2bfc0348b34801f3174030800f012a19fc00c8aff14ea12d459a400f8236003a030cc5d003200a42d28061020e02243a8806d00e5018662e852501120064014806100db336c0368afd0ab2273a036c0890ea21a6c00c8ecf142901863a88019167e00a42d2871100c201b459a40618032273c0308a3480db00645da8a1500d3095453a40618ea21a6c00c81cd1d9e2b5a014c061131601b40148c5d0b4a266c490886f0206031a014c9331316021c249802909ba150c03683290b8e006c012886f00d20b9404492c525321d5c3ac875b12c607dc07f89810e621c6c3658ca12232265c3c384c70b120f941ad851280c3018403680db005101860368061005101b6014893300da02243a8869b12ae46040fb80b080db24cc58a8069931621bc32689788053264c00cc0cd013e021c06280890e9e1c1c3a887370d361c8c066825701d217a41df84e503ee08240148f8d07762f7c040808f25420654218867f01da102c16f857f059a0064034806d08fa1ffa047c10701d1020601480890ea203a406287231f1a0eec04387d922e61a6c35680ed254225e2014c0c501d217a427280890ea245cc2f3808f0d36033406880d9035602243a8869b018a03ac35680ed0e46023c07485e9005202042e18bb881d7033404487510d36031404780e90bd2139406888bb09622be2068c14901a103a6074808f1bb903a604780890ea203a47148557160503a60448751018a03e404487510d3603148c082031336023e0d580cd00ae023c7898104811f10640eb854d011d03664ba84f310d503461018952818b034406287ed0832000c0eb808f81aa007c04740d5888a045a068c0570199031653780890ea21c8c0e281f714f6155c0668f8d07762f7c2f084ef00060344062847f041503464d180ac810310fc99092a11c7205641dd82d3010213d2066c0eb0006274c06380eb0d3626cc75f8920818f1d4404440c58b4a280c38840ada27e227a052c09304ce23fa04ec0af0435024e2f482651922195432b91090d920b8c0b983808103133c688402b80560eec063867702a2015410180930102029404e40938346024c7554081840613bc04383bb00aa33e41f88fbb07fa3efc04084211b7601ec03c8801005605440568eab036a3914717866b08c20ba421283ad1f7902b6101805519f20fc47dd83fd1f7e01ec40081251c5e1eac30c81f3085a02762b78fc48103080c043805519f20fc47dd83fd1f7e01ec03c880100560f841ee80811d560494717809d0127069c0d281a11f823edc78d809325920c2c61086a8813b08348b687ab084236ea040c05507e220041018fbb18720eec0d1847508ee11cc1068fc10dde45b404080cd059a033c06a81831c8a38bc78d840f013a11843b38189094637aa040c5a7044208b416384d7195100ae1f880870776031c38b86e70cee0544101805509de02040b2802b08fe04dc2b785d70256126c2008409020e38bc7e28eab075201ec21680cf083601347de83a5014a02b41f2847508e6132c5bc866d0de902b610e88d7033e3c6c056818703b902961478299049500ae101808700aa05441f8808102ca0eec06386e709de02940af84ef0406021c0a883bb018e1b9c040805507e20594052802b0cee04d409483230ba603442ba8055010e0fc442980650776106c210804d01b21d7c0c783fd164a0abc06240d182a202041918203010e01541f88165025204d427783bb018e1b9c052802b0cee0a1c068841b0842013406283fd0aea1d7a062c24f0806327465a8cff18fe11c40678425018a087446b81af199e33ec0c3833320a50346143805507e2))) (q (q (ReplayFast.packedGroup 6 0x62118001094a1064088401f803e008c0b583f70003000470d8055193101a67dd8fb900aa33e202fc0d31b4101260088a748083003c020800514e901060078029020e010466e800f01a6019423f8a67102a1c0439389b301a620b449940418052297a01bce7b001d00a60aa800e804b08fc11e80bd0062047200dcd351f6e092481f4017a21a003a008c005001f005c00880b7001d005e00880170036000c0244011801e031c014809901121e8401b8010802f009400b8e2b0021005e0078229004a27e405880c71a0e003c2928016806f10fc20c810e804b03d4012800f03c6003c0208f17006e3c943b0917f027a1174092811f0b8a0d941898363017d01060128101001d00de007929d004b0094007822901050096012800f045202d406384d1016213dc39586a3042e150405a83f500be3f5406280331aba0252012c00f04520c7c2a080368033034c2bd400f804a03840148019008201a4083800f10b2178c3a3870300e62054240806c8033006462e808080330104007806900de0062020c069005200940208ebb00f5010601283bb001e01ac03d8c5d06a248c4020406b98ba02ac25783bb00e201ac6d3407183ee02c41a88508804b01a400180ab10b200a400b800f00f2198c37f8071004a1e3c0474071801e005c0148071195501e60018029001e2be403880788107031c2ad8082801f003c063855b0106000c04580808133000c040408b80e601a404580570031022e01480f1203e01b2007cd23002215640078ebb0105003e034806d000600a403985e9090201a4219800f003203c480f8080801f003c043c4552646074203bc0771cb901c60388068808f41ac02a906c804b0094078804680f7034c0634079802e32aa03bcca300aa397a038c02901e20062031c419095501561fd808680a30ff4043404f80f2021a025c07b010d010e1ff808680730fe4043402f890e021a013c5bb2221007620280268037001400d401780da12c400c401580aa003400b80a9022a00542b7857521d2014c0108051003a11ac02a800d002e02a408a80150ade15d402990e90042007411e80390c7e021c0028077005e010c025804f106204b409f80710dd62f6c7b5905b1fde378c76981e100c6030c1f083dd0446068c084822c80e30194038808b056237ec1e18b308117283c2b483c31f9901c658e82b113e9013e0278086809701941f280711056120c58e82b1009501c61f283a721723eca025c9bb13e602644d34043810e010c1f2804b009f121c2418b7880973f4c808905b01be37fa021c98d123625cc1e184831bf500be02a800d002e02a408a80150ade15d402990e900420074002806521d2008411e8087005e010c5cd8b25009612345c58ab50cf627f2025cb6713de19ec5534043810e041c48a896d12fa25ec2ad8070805f18fc043805300aa00bc48a896d12fa0f0c6fd402f80a604545cd80431fa63f7c2888f9e803b08f431f8087000a01dc23f85d709360074003802f173630241128243154e2adc1e19040805f001c0178c0907ca048a017c0051766041c5c18c4b0786071a00ec23d010e0014003801d132e021c60483e5208637a4843828f008900765cd891512da25f42b083c30a2241d200ac0a9003a012c054800d002a22742b98115002e015400285d90bbe166409c8467005e021c027805320be42fc8578e7d202a3f542278eb4809f177c09c8053009e022c112891512da25f4068892a811740841fc900a809f018c5538e311f9e113c7ee402f805e00ce1f28086805f0054027800d0bbe04b401780a9022a428485f8efb0f2600ca027c0a9001a227408a8017000a013c043805307ca146c0318fd4809f003401780031a49005600680a9003a00542ef813900aa17642cc8467005e045400b8005010e033c02780030115033e9728576802b04540a290e90eda0052054d10d028a39ea00ec01d132d013e85390a107f2426a00ecb9b010e00bc00b800500ee014c00e8145009e02a4243805b1fb902a65378a0701522ca2027c005176500be0258064802f013c0178017028a0192017c003009e003402a800521d2014c31f801f00460144878827f0ae6012c3bc87c50a620db42ef808b027e04b4853909b1cda113c8508531005e4374043907f071e05e2027c575009d022e0438aef0522474c5f1852e801b28442ba90e9001a013e029863f04fd00360288005042e170429e856f0aea045419185dd08fe04bc0a0800d017a0a1c25f805b0dd63eec7178eab1e863f0421580cf08ea089a006c3230b821774097817b1022041c0278021042e08ec3a4831905a2154401d800d06e21cb4073400d80a2013c0df800d0116062c43a881d19da21c2068c3c3017103361a1814a8197014c13140a5839e0292007c00f1095031e0078bb680d7003c03540c5801e09c201bc00f006d01060078040816b003c5dd40b1801e0fba055c00f179102560078ab8811f003c5764089801e2672041c00f143502060078b0480e7003c5cf406d801e2ec2034c00f1711011e0078ae68053003c53e4027801e233a012c00f11790066007890880232ef4007c00f00ae003c2e3801b01121d4434d8029003201a400c8aff18ba003e0078d230022003c30280248023009c00c876501121d4434d8047004e004400c85c71766240457f8b35172e1ab40768e39010e) (ReplayFast.packedGroup 6 0x3400380ab0ade15d40398009001e0fd400e800b000e00e4055802d00b607f413f80ad083a00542a98d3b01a6151c5da401d80aa0924821400f9a6e0924820400d801a001a000c0110002001c01c81ad00a600b472783f70156003c0928077003a15d4010868e803b00e40038083042e00b404e90e50d1d00060fb8039005a041c003808309de393c10b81ad07ee014c055856f0aea003c08c8125025600bc00e821b0c5213ac00f90e501ca0004012401f813e085a00ec4ef042e027c02c802f0b3a00e42778007035a014c0168e4f07ee003c0958125023202ac2ba856f042e07dc083801d168e00840409153003e0096683886b00a2240a00ec039025604940038119015613bc2ba802d01061e9c0488001004a0072017c00709de085c0d680390106014c055802d1c9e0fdc2ba809d00b214d4007812b10e6049408c80212482007c00e802501c6018c04d402583b6010c06981788043024410b400f800e06b4041931b00a602ac2ba8621042e00840a38025015e027401783130122003a017c23b01220262012c0070fb64c0c2864021800e05ec041811f00ba1432003c037004200e4012812f0256049401683f50022001c0028033005e206402b821700621aa2019c03908fe328c03b8e65048a091c0328575012d008601b8033009a015c62e8020806315c4038402180fa004410b80230072011410f823d21ea00840188035010a01ac1fb81b1008e01a40538093011e02540dd808a808b01f40088217004601142ba8d41014e41ca022c00700fa00cc35480a7207e3edc14580451bce03dc0c98146806700e4016803280e301f403840338022041c01b8089000a01d4019805f80522392019c03908fe00cc16380b317a2017c03f40b380de2e5a019ca6f14ee299c53a82250b7600cc3c782050a2d022601b80ed01120014017c007016600bc51580f1116902ce11281f8811308fc11e8099004220fa03fcabd194a2e2a03ac02f000a28ac563879900dd011e0238d3480e3001c13580b301250146003807f00ea14449bb40398046014400b83f5007201c42cc841b04d9014600b80510aea0222028c0710106008c0028f050abe1ba2021d06b20820de47b84039807234e40219074807300e40288d3681631edc03d40139aa20cc2007c01316e10036006800e8157284400740a980260572030c01300c1029e0098d24814b03cc0074099802643b204bc6eb001d0076009801c812b004c29740938026163a047c0130a59022e00983528113177c00740878646003a042c5d1001d020e2e0800e8103004c1b8407d80260db203dc013148d01e62eb800e80e31774007406d80262cd2035c0ef0175017600781eb00ba157c05d85c101b901962808e4e808300a446f403d8052218a017c029114d00ae01488928007003c0018157087e00ac01692a708c603ec0ba40038056003c0098003223900b624d800e805700b40074005801e0014437802b12f200b621f8e76800b003c01589790936001407692a6800b004c015897912c6262c49980051242073c2588093014a221c6778843087e054c8374005800a00ac4bc87bb001e126c0eb8cde800b003c0158979000a185c43740058026003c4cd80051326155c677802b12f224cc2d5898b12c634a404f88111a4900ae0078933005603c44c580051302407c0538957013e016a015c98110de262c2198481002200ac62e86e08057264c015898b095e24cc2d584110cc603b4884802d00b6460462e8956805b004c4b1898b126612bc2d58663221203040a4834b09d2251c71689568057003c2ad92b11241000e001834c8053003c0098b1d16f2073c00a8ab314be0b1c4bc826113f600145c08da904061a6c34e86c3069e474c1c08f970556033200ac97916f2004c0078b6f005e2c740e781070b820c8c0028d8b0bba005426387170e321c7c34d87090d96467c1be834f00520b440cb83170256003c002848f097e27cc33282171e9500a60178b8114be080c75f82dd15c600cc23c4015801e001425b8a5f170217345c380030832018c25390d72479004e007832500262604009802912f2003c00a80130052041c070802b000a00b2015c02b0026038402087050d4640644374015801e00ac0098029020e0104032847f00da0052015c00f002600a4083806508fe00ac01e806d16f224f4219810d010d00f60158013128e003c01e8013021a0384020806b10de3da44ab406b802600a44bc403d81c2004c01481070d421c0c0088979005b003c020806508fe01aa015c00f002600a4070804100ca11fc432896d127604344a6808501a600444be4015994a2de2009c00f000a003c015803701c20104032847f005200f435f8013002a0eec87583a91f761d9c717802d006623ec17c8b7a802b003c01e8037002a01ca009c00f008200a40ff8bf1012e0f2c0098bd1029a04344e04013808200a4009403d806e00a407082170c42393c0d680cb09ce0fdc3478076805700dc070804100520ddc10180710056085c3108e4f068e032c16084e71cba34dc1ca9041007a01f4003402b8082080c038802b1f7101c6007803700ca034c0388079028204ec31f812f1e8638bc6dd82971d5501e61dd807387ea01a2038c0f5042d01be0698162805b0104014802c80db038402080291a2901ae40a8c4d01a621a2011c015001d)) (q (ReplayFast.packedGroup 4 0x2c5638ba7000605b4014801101e22f445cb400d801600140048007002228540368ac7044a1a52004c009000e0054002805718ba000c4fd8c3115d100260058007001a03c400488b5000a00240038c5d151221dc2ad805713910036003800500de080c06b4009800e00142688203001a00fc2198435086e089410185bb058e13441e2844d198a19e4705869900ce19dc353872f0496009c82c82f30462145428b80c922ae06bc0f4842d0f29001e0028049001600640048a7700f628ac00387210d4a389c04f8a36800f000c5158019001229dc2688a5f01a601ec7c684f914f607dc05180b1146e21e400982ab0aba023400340198012002c05440098036005c23f8e2b0fde0024001810714f6155c00c89a68013000c00e81f7002e00240838e2b14f6155c3f785a700f61c4442686c301a6318c015401d8006041c71581f08037000c7158a7b0402041c68340158006017a009c4d1045d001e2bb8023000e004c537400f8052238a006c1131ab900060ad80008017021c0004009827a0002003c079000300dc008800d000e00e41fa880101560004016856f0aea002c8e082bf0842003c00286a9001208ec39f829d0ff200ec143801b002a012c027805b1b7602847e0401580b633e2005c00b0009003e0038ecd10e6303c052400b8002) (ReplayFast.packedGroup 3 0x8800d001238ac001800118ba018400240018012005c000800c8007003402b8009001a38ac00580070006001409385cd1431002e62e8ddc80130024007800d000e00240058bb31592034c05c8057142d000e0018106801f000c5c1400d801a24040058003001a010400380f1096600240078ac720321a84381845508662e5a007c47f002e2eca006c00d0006002400581f8801b000c7158007020e00340078e950aae0fa401e400d802e11fc715800701a600340018107109a001c4358d83058e002c4a1400d8006034c08381b70b9a241a004c0110026002448080570019004e00380090022))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28728 : (runProg 6 (evenMask 217) (s28728,get4 s28728 0) p28728).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1.H2 := by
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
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
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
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
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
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
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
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
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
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
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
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
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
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
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4053 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4225 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4385 := (m.poolC true [28, 42] [2] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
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
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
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
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6013 := (m.poolC false [3, 43] [57] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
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
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6433 := (m.poolC false [18, 43] [57] 0 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6435 := (m.poolC false [18, 43] [60] 0 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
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
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h52 h63 h64 h76 h84 h85 h90 h102 h104 h107 h109 h120 h127 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u103 := (R u120 (R u104 (R u102 Z2059 102) 104) 120)
  have u100 := (R u120 (R u104 (R u102 Z2068 102) 104) 120)
  have u112 := (R u120 (R u104 (R u102 Z2070 102) 104) 120)
  have u72 := (R u120 (R u104 (R u102 Z2072 102) 104) 120)
  have u45 := (R u109 Z2295 109)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u110 := (R u126 (R u109 (R u102 Z2382 102) 109) 126)
  have u118 := (R u126 (R u120 (R u102 Z2812 102) 120) 126)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s28728 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4394 u112 112),Z7598,(R u1 Z4 1)⟩,⟨Z877,(R Z5280 u107 107),Z877,Z877⟩,⟨(R (R Z1839 u40 40) u52 52),Z6174,(R (R Z1839 u40 40) u52 52),(R (R Z1839 u40 40) u52 52)⟩,⟨Z3326,(R Z7020 u52 52),Z3326,Z3326⟩⟩,⟨⟨Z164,Z4931,(R Z7750 u28 28),Z164⟩,⟨(R (R Z1126 u85 85) u118 118),(R Z5419 u100 100),(R (R Z1126 u85 85) u118 118),(R (R Z1126 u85 85) u118 118)⟩,⟨Z2243,Z6718,Z2243,Z2243⟩,⟨Z3521,Z7159,Z3521,Z3521⟩⟩,⟨⟨(R u76 Z481 76),(R (R Z5046 u63 63) u127 127),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1376,(R (R Z5580 u63 63) u127 127),Z1376,Z1376⟩,⟨Z2602,Z6802,Z2602,Z2602⟩,⟨Z3712,Z7287,Z3712,Z3712⟩⟩,⟨⟨(R Z677 u30 30),(R (R (R (R Z5164 u63 63) u84 84) u107 107) u127 127),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z5778 u63 63) u127 127),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2942 57),Z6895,(R u57 Z2942 57),(R u57 Z2942 57)⟩,⟨(R Z4058 u90 90),Z7457,(R Z4058 u90 90),(R Z4058 u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R (R (R Z4511 u63 63) u100 100) u127 127),(R Z7628 u52 52),(R u65 Z22 65)⟩,⟨Z919,(R Z5317 u90 90),Z919,Z919⟩,⟨(R u104 (R u102 Z1963 102) 104),(R Z6286 u52 52),(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨Z3378,(R Z7070 u85 85),Z3378,Z3378⟩⟩,⟨⟨(R u102 Z291 102),Z4952,(R Z7780 u52 52),(R u102 Z291 102)⟩,⟨(R u71 Z1165 71),(R Z5450 u100 100),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u109 Z2334 109),Z6737,(R u109 Z2334 109),(R u109 Z2334 109)⟩,⟨Z3569,Z7198,Z3569,Z3569⟩⟩,⟨⟨(R u76 Z574 76),(R (R (R Z5072 u63 63) u84 84) u127 127),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1427,(R Z5620 u107 107),Z1427,Z1427⟩,⟨Z2645,(R Z6823 u85 85),Z2645,Z2645⟩,⟨Z3775,(R Z7322 u28 28),Z3775,Z3775⟩⟩,⟨⟨(R u7 Z707 7),(R Z5194 u90 90),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u1 Z1666 1),(R Z5838 u112 112),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2963 121),Z6925,(R u121 Z2963 121),(R u121 Z2963 121)⟩,⟨(R Z4130 u84 84),(R Z7499 u52 52),(R Z4130 u84 84),(R Z4130 u84 84)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4666 u112 112),(R Z7689 u28 28),(R u1 Z39 1)⟩,⟨Z969,(R Z5346 u90 90),Z969,Z969⟩,⟨(R u121 Z2117 121),(R Z6394 u52 52),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3428,Z7106,Z3428,Z3428⟩⟩,⟨⟨(R u7 Z335 7),(R Z4979 u100 100),Z7829,(R u7 Z335 7)⟩,⟨(R u120 Z1223 120),(R Z5492 u112 112),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2461,Z6757,Z2461,Z2461⟩,⟨Z3614,(R Z7225 u52 52),Z3614,Z3614⟩⟩,⟨⟨(R u76 Z590 76),(R Z5097 u84 84),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R u126 Z1530 126),(R Z5668 u100 100),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R (R Z2716 u84 84) u100 100),(R (R Z6846 u28 28) u52 52),(R (R Z2716 u84 84) u100 100),(R (R Z2716 u84 84) u100 100)⟩,⟨Z3824,Z7400,Z3824,Z3824⟩⟩,⟨⟨(R u71 Z746 71),Z5216,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1720,Z5958,Z1720,Z1720⟩,⟨(R u121 Z3048 121),(R Z6957 u52 52),(R u121 Z3048 121),(R u121 Z3048 121)⟩,⟨Z4201,(R Z7528 u28 28),Z4201,Z4201⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4908 u84 84),Z7719,(R u65 Z71 65)⟩,⟨Z1088,(R (R (R Z5383 u90 90) u107 107) u112 112),Z1088,Z1088⟩,⟨Z2177,(R (R Z6562 u28 28) u52 52),Z2177,Z2177⟩,⟨Z3472,(R Z7131 u28 28),Z3472,Z3472⟩⟩,⟨⟨(R u65 Z424 65),Z5016,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1312 u28 28),Z5545,(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u121 Z2542 121),(R Z6783 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3649,(R (R Z7255 u28 28) u52 52),Z3649,Z3649⟩⟩,⟨⟨(R u109 Z632 109),(R Z5125 u84 84),(R u109 Z632 109),(R u109 Z632 109)⟩,⟨Z1582,(R (R (R Z5704 u63 63) u100 100) u127 127),Z1582,Z1582⟩,⟨(R (R Z2849 u56 56) u63 63),Z6873,(R (R Z2849 u56 56) u63 63),(R (R Z2849 u56 56) u63 63)⟩,⟨Z3873,(R Z7430 u85 85),Z3873,Z3873⟩⟩,⟨⟨(R u1 Z814 1),Z5243,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1770,(R Z6062 u28 28),Z1770,Z1770⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6985,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩,⟨(R Z4290 u90 90),(R Z7564 u52 52),(R Z4290 u90 90),(R Z4290 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4434 u107 107),Z7608,(R u1 Z9 1)⟩,⟨Z884,(R Z5294 u112 112),Z884,Z884⟩,⟨(R (R Z1844 u40 40) u52 52),(R Z6194 u28 28),(R (R Z1844 u40 40) u52 52),(R (R Z1844 u40 40) u52 52)⟩,⟨Z3339,Z7040,Z3339,Z3339⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4936 u63 63) u127 127),(R Z7755 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1132 7),(R (R Z5430 u63 63) u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2248,Z6723,Z2248,Z2248⟩,⟨Z3528,Z7169,Z3528,Z3528⟩⟩,⟨⟨Z509,(R (R Z5056 u63 63) u127 127),Z509,Z509⟩,⟨Z1381,(R (R Z5589 u100 100) u107 107),Z1381,Z1381⟩,⟨(R Z2612 u118 118),(R Z6808 u28 28),(R Z2612 u118 118),(R Z2612 u118 118)⟩,⟨Z3719,(R Z7292 u52 52),Z3719,Z3719⟩⟩,⟨⟨Z683,(R (R Z5176 u84 84) u112 112),Z683,Z683⟩,⟨Z1638,(R (R Z5788 u63 63) u127 127),Z1638,Z1638⟩,⟨(R u57 Z2946 57),Z6900,(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨Z4083,(R Z7466 u52 52),Z4083,Z4083⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4570,(R Z7636 u85 85),(R u65 Z27 65)⟩,⟨Z938,(R Z5325 u90 90),Z938,Z938⟩,⟨(R u7 Z1993 7),(R Z6310 u28 28),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3386,Z7076,Z3386,Z3386⟩⟩,⟨⟨(R u7 Z304 7),(R Z4957 u107 107),(R Z7794 u52 52),(R u7 Z304 7)⟩,⟨(R Z1177 u85 85),(R Z5466 u112 112),(R Z1177 u85 85),(R Z1177 u85 85)⟩,⟨(R (R (R u109 Z2344 109) u110 110) u125 125),Z6744,(R (R (R u109 Z2344 109) u110 110) u125 125),(R (R (R u109 Z2344 109) u110 110) u125 125)⟩,⟨Z3575,Z7204,Z3575,Z3575⟩⟩,⟨⟨(R u76 Z578 76),(R (R Z5078 u84 84) u90 90),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨Z1447,(R Z5633 u112 112),Z1447,Z1447⟩,⟨Z2649,Z6831,Z2649,Z2649⟩,⟨Z3782,Z7345,Z3782,Z3782⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z5199 u90 90) u107 107),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u1 Z1675 1),(R Z5845 u112 112),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6935,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,⟨(R (R Z4154 u84 84) u107 107),(R Z7505 u85 85),(R (R Z4154 u84 84) u107 107),(R (R Z4154 u84 84) u107 107)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4686,(R Z7696 u28 28),(R u1 Z43 1)⟩,⟨Z982,(R (R Z5353 u90 90) u100 100),Z982,Z982⟩,⟨Z2136,(R Z6411 u28 28),Z2136,Z2136⟩,⟨Z3445,(R Z7110 u85 85),Z3445,Z3445⟩⟩,⟨⟨(R u7 Z340 7),Z4985,(R Z7849 u52 52),(R u7 Z340 7)⟩,⟨(R u57 Z1242 57),(R (R Z5502 u63 63) u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2478 u40 40) u64 64),(R Z6762 u52 52),(R (R Z2478 u40 40) u64 64),(R (R Z2478 u40 40) u64 64)⟩,⟨Z3618,(R Z7231 u85 85),Z3618,Z3618⟩⟩,⟨⟨(R u76 Z594 76),(R Z5102 u84 84),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u126 Z1542 126),(R (R Z5674 u100 100) u107 107),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2740,Z6850,Z2740,Z2740⟩,⟨Z3835,Z7407,Z3835,Z3835⟩⟩,⟨⟨Z758,(R (R Z5221 u63 63) u127 127),Z758,Z758⟩,⟨(R Z1737 u38 38),(R Z5990 u28 28),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R (R Z3092 u52 52) u64 64),Z6963,(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩,⟨(R Z4219 u107 107),Z7532,(R Z4219 u107 107),(R Z4219 u107 107)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4915 u84 84),(R Z7730 u52 52),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1097 u30 30),(R (R Z5397 u90 90) u112 112),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R Z2187 u110 110),Z6614,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3491,Z7138,Z3491,Z3491⟩⟩,⟨⟨(R u65 Z431 65),(R Z5023 u107 107),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1355,(R (R Z5550 u63 63) u127 127),Z1355,Z1355⟩,⟨(R u121 Z2550 121),Z6787,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3656,Z7262,Z3656,Z3656⟩⟩,⟨⟨(R u109 Z644 109),(R (R Z5136 u84 84) u100 100),(R u109 Z644 109),(R u109 Z644 109)⟩,⟨Z1591,(R Z5756 u107 107),Z1591,Z1591⟩,⟨(R u120 Z2855 120),(R Z6881 u52 52),(R u120 Z2855 120),(R u120 Z2855 120)⟩,⟨Z3877,Z7437,Z3877,Z3877⟩⟩,⟨⟨Z833,(R Z5254 u100 100),Z833,Z833⟩,⟨Z1788,Z6102,Z1788,Z1788⟩,⟨(R u62 Z3191 62),(R Z6994 u28 28),(R u62 Z3191 62),(R u62 Z3191 62)⟩,⟨(R (R (R Z4310 u63 63) u90 90) u127 127),(R Z7578 u28 28),(R (R (R Z4310 u63 63) u90 90) u127 127),(R (R (R Z4310 u63 63) u90 90) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4474 u100 100),Z7614,(R u1 Z14 1)⟩,⟨Z897,Z5299,Z897,Z897⟩,⟨(R (R Z1895 u38 38) u45 45),Z6218,(R (R Z1895 u38 38) u45 45),(R (R Z1895 u38 38) u45 45)⟩,⟨Z3353,Z7047,Z3353,Z3353⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4940 u90 90) u100 100),(R Z7765 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1141 7),(R Z5436 u112 112),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2256,Z6728,Z2256,Z2256⟩,⟨Z3545,Z7179,Z3545,Z3545⟩⟩,⟨⟨(R Z518 u12 12),(R (R Z5061 u84 84) u100 100),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1387,(R (R (R Z5597 u63 63) u100 100) u127 127),Z1387,Z1387⟩,⟨Z2632,Z6814,Z2632,Z2632⟩,⟨Z3742,Z7299,Z3742,Z3742⟩⟩,⟨⟨Z692,(R Z5181 u84 84),Z692,Z692⟩,⟨Z1649,(R (R (R (R Z5801 u63 63) u107 107) u112 112) u127 127),Z1649,Z1649⟩,⟨(R u121 Z2951 121),Z6910,(R u121 Z2951 121),(R u121 Z2951 121)⟩,⟨Z4102,(R Z7484 u52 52),Z4102,Z4102⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4594 u107 107) u112 112),(R (R (R Z7650 u28 28) u52 52) u85 85),(R u65 Z31 65)⟩,⟨Z954,(R (R Z5331 u90 90) u107 107),Z954,Z954⟩,⟨Z2083,(R Z6342 u52 52),Z2083,Z2083⟩,⟨Z3413,(R Z7093 u52 52),Z3413,Z3413⟩⟩,⟨⟨(R u7 Z316 7),Z4962,(R Z7806 u52 52),(R u7 Z316 7)⟩,⟨Z1193,Z5471,Z1193,Z1193⟩,⟨(R u62 Z2364 62),Z6748,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3593,Z7211,Z3593,Z3593⟩⟩,⟨⟨(R u76 Z582 76),(R (R Z5086 u84 84) u90 90),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R Z1472 u30 30),Z5638,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2662,(R Z6837 u52 52),Z2662,Z2662⟩,⟨Z3789,Z7366,Z3789,Z3789⟩⟩,⟨⟨(R u7 Z723 7),(R Z5206 u90 90),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1695 65),(R (R (R Z5852 u63 63) u112 112) u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6940,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,⟨(R Z4170 u84 84),Z7514,(R Z4170 u84 84),(R Z4170 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4707 u63 63) u127 127),Z7706,(R u65 Z63 65)⟩,⟨Z1032,(R (R Z5361 u90 90) u100 100),Z1032,Z1032⟩,⟨Z2154,Z6435,Z2154,Z2154⟩,⟨Z3451,Z7120,Z3451,Z3451⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4990 u63 63) u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1274 121),(R Z5509 u100 100),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u57 Z2509 57),(R Z6769 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3633,Z7241,Z3633,Z3633⟩⟩,⟨⟨(R u76 Z598 76),(R Z5109 u84 84),(R u76 Z598 76),(R u76 Z598 76)⟩,⟨Z1554,(R (R Z5688 u100 100) u112 112),Z1554,Z1554⟩,⟨(R (R (R Z2767 u85 85) u118 118) u125 125),Z6856,(R (R (R Z2767 u85 85) u118 118) u125 125),(R (R (R Z2767 u85 85) u118 118) u125 125)⟩,⟨Z3859,Z7412,Z3859,Z3859⟩⟩,⟨⟨Z778,Z5231,Z778,Z778⟩,⟨(R u102 Z1755 102),Z6013,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨Z3105,Z6970,Z3105,Z3105⟩,⟨Z4238,Z7546,Z4238,Z4238⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4921 u90 90),(R Z7737 u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1101 u30 30),(R Z5403 u90 90),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2198,(R Z6666 u52 52),Z2198,Z2198⟩,⟨Z3503,Z7146,Z3503,Z3503⟩⟩,⟨⟨Z459,(R (R (R Z5028 u63 63) u107 107) u127 127),Z459,Z459⟩,⟨(R Z1364 u28 28),(R Z5566 u112 112),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2570,Z6792,Z2570,Z2570⟩,⟨Z3665,(R Z7270 u52 52),Z3665,Z3665⟩⟩,⟨⟨Z654,(R Z5151 u84 84),Z654,Z654⟩,⟨(R Z1603 u127 127),(R Z5768 u112 112),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R u120 Z2911 120),Z6887,(R u120 Z2911 120),(R u120 Z2911 120)⟩,⟨Z3898,(R Z7445 u28 28),Z3898,Z3898⟩⟩,⟨⟨(R u65 Z851 65),(R Z5270 u112 112),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R (R Z1813 u100 100) u103 103) u107 107),Z6118,(R (R (R Z1813 u100 100) u103 103) u107 107),(R (R (R Z1813 u100 100) u103 103) u107 107)⟩,⟨Z3317,(R Z7000 u28 28),Z3317,Z3317⟩,⟨Z4330,(R Z7588 u28 28),Z4330,Z4330⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4490 u100 100),Z7619,(R u1 Z18 1)⟩,⟨(R Z913 u84 84),(R (R Z5309 u63 63) u127 127),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u109 (R u102 Z1905 102) 109),Z6234,(R u109 (R u102 Z1905 102) 109),(R u109 (R u102 Z1905 102) 109)⟩,⟨Z3372,Z7060,Z3372,Z3372⟩⟩,⟨⟨Z268,(R Z4946 u90 90),Z7769,Z268⟩,⟨(R u7 Z1148 7),(R (R Z5442 u63 63) u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2267 u12 12),Z6732,(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨Z3563,Z7189,Z3563,Z3563⟩⟩,⟨⟨(R u76 Z525 76),(R Z5067 u84 84),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1391,Z5612,Z1391,Z1391⟩,⟨Z2640,(R Z6818 u85 85),Z2640,Z2640⟩,⟨Z3760,Z7309,Z3760,Z3760⟩⟩,⟨⟨(R Z702 u110 110),(R Z5188 u84 84),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨(R Z1657 u128 128),(R Z5807 u107 107),(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R u121 Z2956 121),Z6918,(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨(R Z4122 u84 84),Z7490,(R Z4122 u84 84),(R Z4122 u84 84)⟩⟩⟩,⟨⟨⟨Z35,(R (R (R Z4619 u63 63) u107 107) u127 127),(R Z7669 u85 85),Z35⟩,⟨(R Z964 u84 84),(R (R Z5340 u90 90) u100 100),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u57 Z2097 57),(R Z6363 u28 28),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3422,Z7099,Z3422,Z3422⟩⟩,⟨⟨(R u71 Z327 71),Z4973,(R Z7817 u52 52),(R u71 Z327 71)⟩,⟨(R Z1206 u56 56),(R Z5479 u107 107),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2406,(R Z6752 u85 85),Z2406,Z2406⟩,⟨Z3609,Z7219,Z3609,Z3609⟩⟩,⟨⟨(R u76 Z586 76),(R Z5092 u84 84),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R Z1496 u125 125),(R (R Z5649 u63 63) u127 127),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R u120 Z2693 120),(R Z6841 u28 28),(R u120 Z2693 120),(R u120 Z2693 120)⟩,⟨Z3806,Z7379,Z3806,Z3806⟩⟩,⟨⟨(R u71 Z739 71),(R Z5210 u100 100),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1706,(R (R Z5865 u63 63) u127 127),Z1706,Z1706⟩,⟨(R u57 Z3032 57),Z6948,(R u57 Z3032 57),(R u57 Z3032 57)⟩,⟨(R (R (R Z4187 u63 63) u84 84) u127 127),(R Z7523 u28 28),(R (R (R Z4187 u63 63) u84 84) u127 127),(R (R (R Z4187 u63 63) u84 84) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4904 u84 84),Z7712,(R u65 Z67 65)⟩,⟨Z1077,(R Z5376 u90 90),Z1077,Z1077⟩,⟨Z2162,Z6502,Z2162,Z2162⟩,⟨Z3458,(R Z7126 u52 52),Z3458,Z3458⟩⟩,⟨⟨(R u65 Z415 65),(R Z5000 u100 100),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1280 121),(R Z5522 u100 100),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u57 Z2518 57),Z6779,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3642,(R Z7250 u28 28),Z3642,Z3642⟩⟩,⟨⟨(R Z625 u45 45),(R Z5117 u84 84),(R Z625 u45 45),(R Z625 u45 45)⟩,⟨(R Z1577 u63 63),(R Z5696 u100 100),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R u62 Z2781 62),Z6866,(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3863,Z7419,Z3863,Z3863⟩⟩,⟨⟨(R u76 Z790 76),(R Z5238 u107 107),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R Z1762 u100 100),Z6026,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R Z3118 u128 128),(R (R Z6980 u52 52) u85 85),(R Z3118 u128 128),(R Z3118 u128 128)⟩,⟨(R (R Z4266 u90 90) u100 100),Z7553,(R (R Z4266 u90 90) u100 100),(R (R Z4266 u90 90) u100 100)⟩⟩⟩,⟨⟨⟨Z157,(R Z4925 u100 100),(R Z7745 u28 28),Z157⟩,⟨Z1116,(R Z5413 u90 90),Z1116,Z1116⟩,⟨Z2210,Z6714,Z2210,Z2210⟩,⟨Z3512,Z7154,Z3512,Z3512⟩⟩,⟨⟨(R u76 Z467 76),(R (R (R Z5041 u63 63) u112 112) u127 127),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1372,(R (R (R Z5571 u63 63) u112 112) u127 127),Z1372,Z1372⟩,⟨(R Z2584 u52 52),(R Z6796 u28 28),(R Z2584 u52 52),(R Z2584 u52 52)⟩,⟨Z3703,Z7275,Z3703,Z3703⟩⟩,⟨⟨Z665,(R (R (R Z5156 u63 63) u84 84) u127 127),Z665,Z665⟩,⟨Z1614,(R (R (R Z5773 u63 63) u112 112) u127 127),Z1614,Z1614⟩,⟨(R u57 Z2938 57),(R Z6891 u28 28),(R u57 Z2938 57),(R u57 Z2938 57)⟩,⟨Z3967,(R Z7450 u28 28),Z3967,Z3967⟩⟩,⟨⟨Z866,Z5275,Z866,Z866⟩,⟨Z1820,Z6138,Z1820,Z1820⟩,⟨Z3321,Z7009,Z3321,Z3321⟩,⟨Z4350,(R Z7593 u28 28),Z4350,Z4350⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4419 u63 63) u127 127),(R Z7603 u52 52),(R u1 Z5 1)⟩,⟨Z879,(R (R (R Z5284 u63 63) u107 107) u127 127),Z879,Z879⟩,⟨(R (R Z1841 u40 40) u52 52),Z6178,(R (R Z1841 u40 40) u52 52),(R (R Z1841 u40 40) u52 52)⟩,⟨Z3327,(R Z7032 u52 52),Z3327,Z3327⟩⟩,⟨⟨(R Z165 u12 12),Z4932,(R Z7751 u28 28),(R Z165 u12 12)⟩,⟨(R (R Z1127 u85 85) u118 118),(R Z5424 u112 112),(R (R Z1127 u85 85) u118 118),(R (R Z1127 u85 85) u118 118)⟩,⟨Z2244,(R Z6719 u85 85),Z2244,Z2244⟩,⟨Z3524,(R Z7161 u52 52),Z3524,Z3524⟩⟩,⟨⟨Z484,Z5047,Z484,Z484⟩,⟨Z1377,(R (R Z5583 u63 63) u127 127),Z1377,Z1377⟩,⟨(R Z2607 u118 118),(R Z6804 u52 52),(R Z2607 u118 118),(R Z2607 u118 118)⟩,⟨Z3713,(R Z7288 u52 52),Z3713,Z3713⟩⟩,⟨⟨(R Z678 u30 30),(R (R Z5172 u84 84) u112 112),(R Z678 u30 30),(R Z678 u30 30)⟩,⟨Z1633,(R (R Z5782 u63 63) u127 127),Z1633,Z1633⟩,⟨(R u57 Z2943 57),Z6897,(R u57 Z2943 57),(R u57 Z2943 57)⟩,⟨(R Z4059 u90 90),(R Z7459 u52 52),(R Z4059 u90 90),(R Z4059 u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R (R Z4512 u63 63) u100 100) u127 127),Z7629,(R u65 Z23 65)⟩,⟨Z922,(R (R Z5318 u90 90) u107 107),Z922,Z922⟩,⟨(R (R (R u102 Z1975 102) u110 110) u118 118),Z6294,(R (R (R u102 Z1975 102) u110 110) u118 118),(R (R (R u102 Z1975 102) u110 110) u118 118)⟩,⟨Z3382,(R Z7072 u28 28),Z3382,Z3382⟩⟩,⟨⟨(R u102 Z292 102),Z4953,(R Z7785 u52 52),(R u102 Z292 102)⟩,⟨(R u71 Z1172 71),(R Z5452 u100 100),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u109 Z2336 109),(R Z6738 u28 28),(R u109 Z2336 109),(R u109 Z2336 109)⟩,⟨Z3570,(R Z7200 u52 52),Z3570,Z3570⟩⟩,⟨⟨(R u76 Z575 76),(R (R Z5073 u84 84) u90 90),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R u76 Z1430 76),(R Z5621 u107 107),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2646,(R Z6825 u85 85),Z2646,Z2646⟩,⟨Z3776,Z7324,Z3776,Z3776⟩⟩,⟨⟨(R u7 Z710 7),(R Z5195 u90 90),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u1 Z1668 1),(R Z5839 u112 112),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R (R u121 Z2964 121) u125 125),Z6928,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩,⟨(R Z4136 u84 84),(R Z7501 u85 85),(R Z4136 u84 84),(R Z4136 u84 84)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z4670 u63 63) u112 112) u127 127),(R Z7690 u28 28),(R u1 Z40 1)⟩,⟨Z971,(R Z5347 u90 90),Z971,Z971⟩,⟨(R u121 Z2119 121),(R Z6395 u52 52),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3430,(R Z7107 u85 85),Z3430,Z3430⟩⟩,⟨⟨(R u7 Z336 7),Z4981,(R Z7830 u52 52),(R u7 Z336 7)⟩,⟨(R (R Z1229 u72 72) u84 84),(R (R (R Z5493 u63 63) u112 112) u127 127),(R (R Z1229 u72 72) u84 84),(R (R Z1229 u72 72) u84 84)⟩,⟨Z2467,Z6758,Z2467,Z2467⟩,⟨Z3615,Z7226,Z3615,Z3615⟩⟩,⟨⟨(R u76 Z591 76),(R Z5098 u84 84),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨(R u126 Z1535 126),(R Z5670 u100 100),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2719,(R Z6847 u28 28),Z2719,Z2719⟩,⟨Z3825,(R Z7401 u28 28),Z3825,Z3825⟩⟩,⟨⟨(R u71 Z748 71),Z5217,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1726,Z5962,Z1726,Z1726⟩,⟨(R u121 Z3059 121),Z6958,(R u121 Z3059 121),(R u121 Z3059 121)⟩,⟨Z4202,(R (R Z7529 u28 28) u52 52),Z4202,Z4202⟩⟩⟩,⟨⟨⟨Z87,(R Z4911 u84 84),Z7727,Z87⟩,⟨Z1089,(R (R Z5384 u90 90) u107 107),Z1089,Z1089⟩,⟨(R Z2183 u110 110),Z6586,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨Z3477,(R Z7133 u28 28),Z3477,Z3477⟩⟩,⟨⟨(R u65 Z427 65),Z5017,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1314 u28 28) u30 30),Z5546,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u121 Z2544 121),Z6784,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3651,(R Z7256 u28 28),Z3651,Z3651⟩⟩,⟨⟨(R u109 Z635 109),(R (R (R Z5126 u63 63) u84 84) u127 127),(R u109 Z635 109),(R u109 Z635 109)⟩,⟨Z1584,(R (R (R Z5707 u63 63) u100 100) u127 127),Z1584,Z1584⟩,⟨(R (R Z2850 u56 56) u63 63),Z6878,(R (R Z2850 u56 56) u63 63),(R (R Z2850 u56 56) u63 63)⟩,⟨Z3874,(R (R Z7432 u52 52) u85 85),Z3874,Z3874⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z5246 u63 63) u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1771,Z6074,Z1771,Z1771⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6988,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩,⟨(R Z4291 u90 90),(R (R Z7568 u28 28) u85 85),(R Z4291 u90 90),(R Z4291 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4450,(R Z7610 u52 52),(R u1 Z11 1)⟩,⟨Z887,(R Z5296 u112 112),Z887,Z887⟩,⟨Z1871,Z6198,Z1871,Z1871⟩,⟨Z3341,(R Z7041 u85 85),Z3341,Z3341⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4937 u90 90),(R (R Z7757 u28 28) u52 52),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1135 7),(R Z5431 u100 100),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2250,Z6724,Z2250,Z2250⟩,⟨Z3531,(R Z7170 u52 52),Z3531,Z3531⟩⟩,⟨⟨(R Z514 u12 12),(R Z5058 u84 84),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1384,(R (R Z5591 u100 100) u112 112),Z1384,Z1384⟩,⟨Z2613,Z6810,Z2613,Z2613⟩,⟨Z3725,Z7293,Z3725,Z3725⟩⟩,⟨⟨Z684,(R (R (R (R Z5177 u63 63) u84 84) u112 112) u127 127),Z684,Z684⟩,⟨Z1640,(R (R Z5796 u107 107) u112 112),Z1640,Z1640⟩,⟨(R u57 Z2947 57),Z6902,(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨(R Z4086 u107 107),Z7467,(R Z4086 u107 107),(R Z4086 u107 107)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4582,(R Z7639 u85 85),(R u65 Z28 65)⟩,⟨Z940,(R (R (R Z5326 u63 63) u90 90) u127 127),Z940,Z940⟩,⟨(R u7 Z1995 7),Z6314,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3388,Z7078,Z3388,Z3388⟩⟩,⟨⟨(R u7 Z306 7),(R Z4959 u112 112),(R Z7796 u52 52),(R u7 Z306 7)⟩,⟨Z1182,Z5467,Z1182,Z1182⟩,⟨(R (R (R u109 Z2345 109) u110 110) u125 125),Z6745,(R (R (R u109 Z2345 109) u110 110) u125 125),(R (R (R u109 Z2345 109) u110 110) u125 125)⟩,⟨Z3579,(R Z7205 u28 28),Z3579,Z3579⟩⟩,⟨⟨(R u76 Z579 76),(R (R (R Z5079 u84 84) u90 90) u107 107),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨Z1461,(R Z5634 u112 112),Z1461,Z1461⟩,⟨Z2658,Z6832,Z2658,Z2658⟩,⟨Z3783,(R Z7356 u28 28),Z3783,Z3783⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z5201 u90 90) u112 112),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1689 65),(R (R (R Z5846 u63 63) u112 112) u127 127),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z6936 u28 28),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩,⟨(R (R Z4162 u84 84) u112 112),(R Z7508 u85 85),(R (R Z4162 u84 84) u112 112),(R (R Z4162 u84 84) u112 112)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4690 u63 63) u127 127),Z7698,(R u1 Z44 1)⟩,⟨(R (R Z992 u28 28) u52 52),(R (R (R Z5354 u90 90) u100 100) u107 107),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨Z2141,Z6418,Z2141,Z2141⟩,⟨Z3446,(R Z7114 u85 85),Z3446,Z3446⟩⟩,⟨⟨(R u7 Z342 7),Z4986,(R Z7851 u52 52),(R u7 Z342 7)⟩,⟨(R u57 Z1244 57),Z5504,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R (R Z2479 u40 40) u64 64),Z6763,(R (R Z2479 u40 40) u64 64),(R (R Z2479 u40 40) u64 64)⟩,⟨Z3619,(R (R Z7236 u52 52) u85 85),Z3619,Z3619⟩⟩,⟨⟨(R u76 Z595 76),(R Z5105 u84 84),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R u126 Z1546 126),(R (R Z5676 u100 100) u107 107),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2741,Z6853,Z2741,Z2741⟩,⟨Z3840,Z7408,Z3840,Z3840⟩⟩,⟨⟨Z762,(R Z5223 u100 100),Z762,Z762⟩,⟨(R u102 Z1743 102),Z5998,(R u102 Z1743 102),(R u102 Z1743 102)⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),Z6964,(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩,⟨(R Z4225 u112 112),(R Z7537 u52 52),(R Z4225 u112 112),(R Z4225 u112 112)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4917 u84 84),(R Z7733 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1098 u30 30),(R (R Z5398 u90 90) u112 112),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R Z2188 u110 110),(R Z6622 u52 52),(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨Z3498,Z7139,Z3498,Z3498⟩⟩,⟨⟨Z436,(R Z5024 u107 107),Z436,Z436⟩,⟨Z1358,(R Z5553 u107 107),Z1358,Z1358⟩,⟨(R u121 Z2551 121),Z6789,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3658,(R Z7263 u52 52),Z3658,Z3658⟩⟩,⟨⟨Z646,(R (R (R (R Z5137 u63 63) u84 84) u100 100) u127 127),Z646,Z646⟩,⟨Z1600,(R Z5757 u107 107),Z1600,Z1600⟩,⟨(R u120 Z2858 120),Z6884,(R u120 Z2858 120),(R u120 Z2858 120)⟩,⟨Z3878,Z7440,Z3878,Z3878⟩⟩,⟨⟨(R u65 Z840 65),(R Z5256 u100 100),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1789,Z6106,Z1789,Z1789⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),(R Z6995 u28 28),(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩,⟨(R (R (R Z4311 u63 63) u90 90) u127 127),Z7580,(R (R (R Z4311 u63 63) u90 90) u127 127),(R (R (R Z4311 u63 63) u90 90) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4475 u100 100),Z7615,(R u1 Z15 1)⟩,⟨Z909,Z5301,Z909,Z909⟩,⟨(R Z1897 u45 45),Z6222,(R Z1897 u45 45),(R Z1897 u45 45)⟩,⟨Z3355,(R Z7051 u52 52),Z3355,Z3355⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4942 u90 90),(R (R Z7766 u28 28) u52 52),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1143 7),Z5437,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2259,(R Z6729 u52 52),Z2259,Z2259⟩,⟨Z3546,Z7181,Z3546,Z3546⟩⟩,⟨⟨Z519,(R Z5063 u84 84),Z519,Z519⟩,⟨Z1388,(R Z5608 u107 107),Z1388,Z1388⟩,⟨(R Z2634 u52 52),Z6815,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3756,Z7300,Z3756,Z3756⟩⟩,⟨⟨Z695,(R (R (R Z5182 u63 63) u84 84) u127 127),Z695,Z695⟩,⟨(R Z1654 u128 128),(R Z5802 u107 107),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u121 Z2952 121),Z6913,(R u121 Z2952 121),(R u121 Z2952 121)⟩,⟨Z4107,(R Z7486 u52 52),Z4107,Z4107⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4602 u107 107),(R Z7653 u85 85),(R u65 Z32 65)⟩,⟨Z956,(R (R Z5333 u90 90) u112 112),Z956,Z956⟩,⟨(R u57 Z2086 57),(R Z6354 u85 85),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3415,(R Z7095 u85 85),Z3415,Z3415⟩⟩,⟨⟨(R u7 Z317 7),Z4964,(R Z7813 u52 52),(R u7 Z317 7)⟩,⟨Z1194,(R (R Z5472 u63 63) u127 127),Z1194,Z1194⟩,⟨(R u62 Z2367 62),Z6749,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3594,(R Z7213 u52 52),Z3594,Z3594⟩⟩,⟨⟨(R u76 Z583 76),(R (R (R (R Z5087 u63 63) u84 84) u90 90) u127 127),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨Z1476,Z5639,Z1476,Z1476⟩,⟨Z2663,Z6838,Z2663,Z2663⟩,⟨Z3792,Z7367,Z3792,Z3792⟩⟩,⟨⟨(R u7 Z725 7),(R (R (R Z5207 u63 63) u90 90) u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1698 65),(R (R Z5856 u63 63) u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u57 Z3020 57),Z6942,(R u57 Z3020 57),(R u57 Z3020 57)⟩,⟨(R Z4176 u84 84),Z7515,(R Z4176 u84 84),(R Z4176 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4718 u63 63) u127 127),Z7708,(R u65 Z64 65)⟩,⟨Z1044,(R (R (R (R Z5362 u63 63) u90 90) u100 100) u127 127),Z1044,Z1044⟩,⟨Z2157,(R Z6442 u52 52),Z2157,Z2157⟩,⟨Z3452,Z7121,Z3452,Z3452⟩⟩,⟨⟨(R u1 Z396 1),(R Z4992 u100 100),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u121 Z1276 121),Z5511,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u57 Z2512 57),Z6771,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3637,Z7244,Z3637,Z3637⟩⟩,⟨⟨Z599,(R Z5111 u84 84),Z599,Z599⟩,⟨Z1556,(R (R Z5689 u100 100) u112 112),Z1556,Z1556⟩,⟨(R (R (R Z2769 u85 85) u118 118) u125 125),Z6857,(R (R (R Z2769 u85 85) u118 118) u125 125),(R (R (R Z2769 u85 85) u118 118) u125 125)⟩,⟨Z3860,(R Z7413 u28 28),Z3860,Z3860⟩⟩,⟨⟨(R Z779 u12 12),(R (R Z5234 u63 63) u127 127),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u102 Z1756 102),Z6014,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨Z3106,(R (R Z6972 u28 28) u85 85),Z3106,Z3106⟩,⟨Z4246,Z7548,Z4246,Z4246⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4922,(R (R Z7739 u28 28) u52 52),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1102 u30 30),(R Z5406 u90 90),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2204,(R Z6694 u52 52),Z2204,Z2204⟩,⟨Z3505,(R Z7150 u52 52),Z3505,Z3505⟩⟩,⟨⟨(R Z461 u12 12),(R Z5037 u112 112),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R Z1365 u28 28),(R Z5567 u112 112),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2579,Z6793,Z2579,Z2579⟩,⟨Z3666,Z7271,Z3666,Z3666⟩⟩,⟨⟨Z656,(R Z5152 u84 84),Z656,Z656⟩,⟨(R Z1604 u127 127),(R Z5769 u112 112),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u120 (R u104 Z2914 104) 120),Z6888,(R u120 (R u104 Z2914 104) 120),(R u120 (R u104 Z2914 104) 120)⟩,⟨(R Z3903 u84 84),(R Z7446 u28 28),(R Z3903 u84 84),(R Z3903 u84 84)⟩⟩,⟨⟨(R u65 Z853 65),Z5271,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R Z1814 u100 100) u103 103),(R Z6122 u85 85),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨Z3318,Z7002,Z3318,Z3318⟩,⟨(R Z4334 u107 107),(R Z7589 u28 28),(R Z4334 u107 107),(R Z4334 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4494 u100 100),(R Z7621 u52 52),(R u65 Z19 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R Z5312 u63 63) u127 127),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u104 (R u102 Z1951 102) 104),Z6242,(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨Z3373,Z7061,Z3373,Z3373⟩⟩,⟨⟨(R Z269 u38 38),(R Z4947 u90 90),(R Z7774 u52 52),(R Z269 u38 38)⟩,⟨(R u7 Z1149 7),(R Z5444 u100 100),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u76 Z2284 76),Z6733,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3564,Z7191,Z3564,Z3564⟩⟩,⟨⟨Z531,(R Z5068 u84 84),Z531,Z531⟩,⟨Z1392,Z5613,Z1392,Z1392⟩,⟨Z2642,(R (R Z6819 u28 28) u85 85),Z2642,Z2642⟩,⟨Z3762,(R Z7310 u28 28),Z3762,Z3762⟩⟩,⟨⟨(R Z703 u110 110),(R (R (R Z5189 u63 63) u84 84) u127 127),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R Z1658 u128 128),(R (R (R Z5810 u63 63) u107 107) u127 127),(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨(R u121 Z2957 121),(R Z6920 u85 85),(R u121 Z2957 121),(R u121 Z2957 121)⟩,⟨(R Z4123 u84 84),(R Z7491 u28 28),(R Z4123 u84 84),(R Z4123 u84 84)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4651 u112 112),(R (R Z7671 u52 52) u85 85),(R u1 Z36 1)⟩,⟨(R Z966 u84 84),(R Z5342 u90 90),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u57 Z2099 57),Z6370,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3424,Z7100,Z3424,Z3424⟩⟩,⟨⟨(R u71 Z328 71),Z4975,Z7819,(R u71 Z328 71)⟩,⟨(R Z1207 u56 56),(R (R (R Z5480 u63 63) u107 107) u127 127),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R Z2423 u45 45),Z6753,(R Z2423 u45 45),(R Z2423 u45 45)⟩,⟨Z3611,Z7220,Z3611,Z3611⟩⟩,⟨⟨(R u76 Z587 76),(R (R Z5093 u84 84) u107 107),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R (R Z1497 u85 85) u125 125),(R (R Z5652 u63 63) u127 127),(R (R Z1497 u85 85) u125 125),(R (R Z1497 u85 85) u125 125)⟩,⟨Z2694,(R Z6842 u28 28),Z2694,Z2694⟩,⟨Z3809,(R Z7381 u52 52),Z3809,Z3809⟩⟩,⟨⟨(R u71 Z740 71),Z5212,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1712,(R (R Z5868 u63 63) u127 127),Z1712,Z1712⟩,⟨(R u57 Z3033 57),(R Z6949 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩,⟨(R (R (R Z4188 u63 63) u84 84) u127 127),(R Z7524 u28 28),(R (R (R Z4188 u63 63) u84 84) u127 127),(R (R (R Z4188 u63 63) u84 84) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4905 u84 84) u90 90),Z7714,(R u65 Z68 65)⟩,⟨Z1079,(R Z5377 u90 90),Z1079,Z1079⟩,⟨Z2164,(R Z6534 u28 28),Z2164,Z2164⟩,⟨Z3469,Z7127,Z3469,Z3469⟩⟩,⟨⟨(R u65 Z418 65),(R (R (R Z5001 u63 63) u100 100) u127 127),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1296,(R Z5527 u100 100),Z1296,Z1296⟩,⟨(R u121 Z2535 121),Z6780,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3644,(R Z7251 u28 28),Z3644,Z3644⟩⟩,⟨⟨Z628,(R (R Z5118 u84 84) u107 107),Z628,Z628⟩,⟨(R Z1579 u63 63),(R (R (R Z5697 u63 63) u100 100) u127 127),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R u62 Z2790 62),(R Z6867 u52 52),(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3864,(R Z7421 u52 52),Z3864,Z3864⟩⟩,⟨⟨(R u76 Z796 76),(R Z5240 u112 112),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1765,Z6029,Z1765,Z1765⟩,⟨(R Z3119 u128 128),(R Z6982 u28 28),(R Z3119 u128 128),(R Z3119 u128 128)⟩,⟨(R Z4274 u90 90),(R Z7555 u52 52),(R Z4274 u90 90),(R Z4274 u90 90)⟩⟩⟩,⟨⟨⟨Z160,Z4927,(R (R Z7746 u28 28) u52 52),Z160⟩,⟨Z1119,(R (R (R Z5414 u63 63) u90 90) u127 127),Z1119,Z1119⟩,⟨Z2212,Z6715,Z2212,Z2212⟩,⟨Z3515,Z7155,Z3515,Z3515⟩⟩,⟨⟨(R u76 Z470 76),Z5042,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1373,Z5572,Z1373,Z1373⟩,⟨Z2585,Z6797,Z2585,Z2585⟩,⟨Z3707,(R Z7276 u52 52),Z3707,Z3707⟩⟩,⟨⟨Z667,(R (R (R Z5158 u84 84) u107 107) u112 112),Z667,Z667⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5774,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2939 57),Z6892,(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨(R Z4050 u84 84),(R (R Z7451 u28 28) u52 52),(R Z4050 u84 84),(R Z4050 u84 84)⟩⟩,⟨⟨Z868,(R (R Z5276 u63 63) u127 127),Z868,Z868⟩,⟨Z1822,Z6154,Z1822,Z1822⟩,⟨Z3323,Z7012,Z3323,Z3323⟩,⟨Z4362,(R Z7594 u28 28),Z4362,Z4362⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4422 u100 100),Z7605,(R u1 Z6 1)⟩,⟨Z881,(R Z5292 u112 112),Z881,Z881⟩,⟨(R Z1842 u52 52),Z6182,(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨Z3333,(R Z7034 u52 52),Z3333,Z3333⟩⟩,⟨⟨(R Z166 u12 12),Z4933,(R (R Z7752 u28 28) u52 52),(R Z166 u12 12)⟩,⟨(R Z1128 u118 118),Z5425,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z2245,Z6720,Z2245,Z2245⟩,⟨Z3525,Z7162,Z3525,Z3525⟩⟩,⟨⟨(R Z491 u90 90),(R (R Z5050 u63 63) u127 127),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1378,(R (R Z5586 u63 63) u127 127),Z1378,Z1378⟩,⟨(R Z2608 u118 118),(R Z6806 u85 85),(R Z2608 u118 118),(R Z2608 u118 118)⟩,⟨Z3715,Z7289,Z3715,Z3715⟩⟩,⟨⟨Z680,(R (R Z5173 u84 84) u112 112),Z680,Z680⟩,⟨Z1635,Z5784,Z1635,Z1635⟩,⟨(R u57 Z2944 57),Z6898,(R u57 Z2944 57),(R u57 Z2944 57)⟩,⟨Z4067,Z7461,Z4067,Z4067⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4554 u107 107),(R Z7630 u52 52),(R u65 Z25 65)⟩,⟨Z926,(R (R Z5320 u90 90) u112 112),Z926,Z926⟩,⟨(R u7 Z1990 7),Z6298,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3384,Z7074,Z3384,Z3384⟩⟩,⟨⟨(R u102 Z293 102),(R Z4954 u100 100),Z7791,(R u102 Z293 102)⟩,⟨(R u71 Z1174 71),(R (R (R Z5453 u63 63) u100 100) u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u109 Z2339 109),Z6741,(R u109 Z2339 109),(R u109 Z2339 109)⟩,⟨Z3572,Z7202,Z3572,Z3572⟩⟩,⟨⟨(R u76 Z576 76),(R (R Z5074 u84 84) u90 90),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R u76 Z1439 76),(R (R (R Z5624 u63 63) u107 107) u127 127),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2647,(R Z6829 u28 28),Z2647,Z2647⟩,⟨Z3778,Z7325,Z3778,Z3778⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z5196 u90 90) u100 100),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u1 Z1672 1),(R Z5841 u112 112),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6932,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,⟨(R (R Z4142 u84 84) u100 100),(R (R Z7502 u28 28) u85 85),(R (R Z4142 u84 84) u100 100),(R (R Z4142 u84 84) u100 100)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z4671 u63 63) u112 112) u127 127),(R Z7693 u28 28),(R u1 Z41 1)⟩,⟨Z973,(R Z5350 u90 90),Z973,Z973⟩,⟨(R u121 (R u109 Z2126 109) 121),Z6398,(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨Z3441,(R (R Z7108 u28 28) u85 85),Z3441,Z3441⟩⟩,⟨⟨(R u7 Z337 7),(R Z4982 u107 107),(R Z7832 u52 52),(R u7 Z337 7)⟩,⟨Z1235,Z5495,Z1235,Z1235⟩,⟨(R (R Z2475 u40 40) u64 64),Z6760,(R (R Z2475 u40 40) u64 64),(R (R Z2475 u40 40) u64 64)⟩,⟨Z3616,(R (R Z7228 u28 28) u85 85),Z3616,Z3616⟩⟩,⟨⟨(R u76 Z592 76),(R Z5100 u84 84),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R u126 Z1536 126),(R (R (R Z5671 u63 63) u100 100) u127 127),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2723,Z6848,Z2723,Z2723⟩,⟨Z3830,Z7402,Z3830,Z3830⟩⟩,⟨⟨(R u71 Z749 71),Z5218,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1732,Z5970,Z1732,Z1732⟩,⟨(R (R Z3069 u107 107) u127 127),Z6960,(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩,⟨Z4214,(R Z7530 u28 28),Z4214,Z4214⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4912 u84 84) u107 107),(R Z7728 u52 52),Z88⟩,⟨Z1092,(R (R Z5385 u90 90) u107 107),Z1092,Z1092⟩,⟨(R Z2185 u110 110),(R Z6594 u52 52),(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨Z3488,(R (R Z7135 u28 28) u52 52),Z3488,Z3488⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z5020 u63 63) u127 127),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1341,Z5547,Z1341,Z1341⟩,⟨(R u121 Z2547 121),Z6785,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3652,Z7258,Z3652,Z3652⟩⟩,⟨⟨(R u109 Z638 109),(R (R (R Z5131 u84 84) u100 100) u112 112),(R u109 Z638 109),(R u109 Z638 109)⟩,⟨Z1585,(R (R Z5754 u107 107) u112 112),Z1585,Z1585⟩,⟨(R Z2851 u63 63),(R Z6879 u52 52),(R Z2851 u63 63),(R Z2851 u63 63)⟩,⟨Z3875,(R Z7434 u28 28),Z3875,Z3875⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z5251 u100 100) u112 112),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1773,Z6086,Z1773,Z1773⟩,⟨(R u62 Z3181 62),(R Z6990 u52 52),(R u62 Z3181 62),(R u62 Z3181 62)⟩,⟨(R Z4294 u90 90),(R Z7571 u85 85),(R Z4294 u90 90),(R Z4294 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4462,Z7611,(R u1 Z12 1)⟩,⟨Z888,(R (R (R Z5297 u63 63) u112 112) u127 127),Z888,Z888⟩,⟨(R (R Z1893 u38 38) u45 45),Z6202,(R (R Z1893 u38 38) u45 45),(R (R Z1893 u38 38) u45 45)⟩,⟨Z3351,(R Z7043 u28 28),Z3351,Z3351⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4938 u90 90),(R Z7763 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1137 7),Z5433,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2253,Z6725,Z2253,Z2253⟩,⟨Z3533,(R Z7172 u52 52),Z3533,Z3533⟩⟩,⟨⟨(R Z515 u12 12),(R Z5059 u84 84),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1385,(R Z5593 u100 100),Z1385,Z1385⟩,⟨Z2625,Z6811,Z2625,Z2625⟩,⟨Z3729,Z7294,Z3729,Z3729⟩⟩,⟨⟨Z686,(R Z5178 u84 84),Z686,Z686⟩,⟨Z1643,(R (R Z5798 u107 107) u112 112),Z1643,Z1643⟩,⟨(R u57 Z2948 57),Z6903,(R u57 Z2948 57),(R u57 Z2948 57)⟩,⟨Z4098,Z7470,Z4098,Z4098⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4586 u63 63) u127 127),(R (R Z7644 u28 28) u85 85),(R u65 Z29 65)⟩,⟨Z942,(R (R Z5328 u90 90) u100 100),Z942,Z942⟩,⟨(R u7 Z1996 7),Z6318,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3390,Z7081,Z3390,Z3390⟩⟩,⟨⟨(R u7 Z314 7),Z4960,Z7799,(R u7 Z314 7)⟩,⟨Z1184,Z5468,Z1184,Z1184⟩,⟨(R (R (R u109 Z2346 109) u110 110) u125 125),(R Z6746 u52 52),(R (R (R u109 Z2346 109) u110 110) u125 125),(R (R (R u109 Z2346 109) u110 110) u125 125)⟩,⟨Z3589,Z7206,Z3589,Z3589⟩⟩,⟨⟨(R u76 Z580 76),(R (R (R Z5081 u84 84) u90 90) u112 112),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R Z1469 u30 30),(R Z5636 u112 112),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2660,Z6833,Z2660,Z2660⟩,⟨Z3784,(R Z7358 u28 28),Z3784,Z3784⟩⟩,⟨⟨(R u7 Z720 7),(R Z5202 u90 90),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1692 65),(R Z5848 u112 112),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6938,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,⟨(R Z4166 u84 84),(R Z7512 u28 28),(R Z4166 u84 84),(R Z4166 u84 84)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4702,(R Z7703 u52 52),(R u1 Z45 1)⟩,⟨(R (R Z994 u28 28) u52 52),(R (R (R Z5356 u90 90) u100 100) u112 112),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨Z2145,Z6433,Z2145,Z2145⟩,⟨Z3447,(R (R Z7116 u52 52) u85 85),Z3447,Z3447⟩⟩,⟨⟨Z387,Z4987,Z387,Z387⟩,⟨(R u57 Z1245 57),(R (R Z5505 u63 63) u127 127),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R (R Z2480 u40 40) u64 64),Z6764,(R (R Z2480 u40 40) u64 64),(R (R Z2480 u40 40) u64 64)⟩,⟨Z3620,(R Z7238 u28 28),Z3620,Z3620⟩⟩,⟨⟨(R u76 Z596 76),(R (R Z5106 u84 84) u107 107),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R Z1547 u90 90),(R (R Z5678 u100 100) u107 107),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨Z2744,(R Z6854 u52 52),Z2744,Z2744⟩,⟨Z3854,(R Z7409 u52 52),Z3854,Z3854⟩⟩,⟨⟨Z768,Z5225,Z768,Z768⟩,⟨(R u102 Z1744 102),Z6002,(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨(R (R Z3094 u28 28) u64 64),Z6965,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩,⟨(R Z4227 u112 112),Z7542,(R Z4227 u112 112),(R Z4227 u112 112)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4919 u84 84),(R Z7734 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1099,(R (R Z5401 u90 90) u112 112),Z1099,Z1099⟩,⟨Z2194,Z6638,Z2194,Z2194⟩,⟨Z3500,(R Z7143 u52 52),Z3500,Z3500⟩⟩,⟨⟨Z440,(R Z5025 u107 107),Z440,Z440⟩,⟨Z1361,(R Z5557 u107 107),Z1361,Z1361⟩,⟨Z2556,Z6790,Z2556,Z2556⟩,⟨Z3661,Z7265,Z3661,Z3661⟩⟩,⟨⟨Z652,(R (R Z5148 u84 84) u107 107),Z652,Z652⟩,⟨(R Z1601 u127 127),(R Z5759 u107 107),(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨(R (R Z2877 u103 103) u127 127),Z6885,(R (R Z2877 u103 103) u127 127),(R (R Z2877 u103 103) u127 127)⟩,⟨Z3879,(R Z7442 u52 52),Z3879,Z3879⟩⟩,⟨⟨(R u65 Z845 65),(R (R (R Z5257 u63 63) u100 100) u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1790,Z6110,Z1790,Z1790⟩,⟨(R u126 Z3206 126),(R Z6997 u28 28),(R u126 Z3206 126),(R u126 Z3206 126)⟩,⟨(R (R (R Z4312 u63 63) u90 90) u127 127),Z7581,(R (R (R Z4312 u63 63) u90 90) u127 127),(R (R (R Z4312 u63 63) u90 90) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4478 u100 100) u107 107),(R Z7616 u52 52),(R u1 Z16 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R Z5302 u63 63) u127 127),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u109 (R u102 Z1902 102) 109),(R Z6226 u52 52),(R u109 (R u102 Z1902 102) 109),(R u109 (R u102 Z1902 102) 109)⟩,⟨Z3357,Z7052,Z3357,Z3357⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4943 u90 90) u107 107),(R Z7767 u28 28),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1145 7),Z5438,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2264 u12 12),Z6730,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3547,Z7185,Z3547,Z3547⟩⟩,⟨⟨(R u76 Z520 76),(R (R Z5064 u84 84) u107 107),(R u76 Z520 76),(R u76 Z520 76)⟩,⟨Z1389,(R Z5610 u112 112),Z1389,Z1389⟩,⟨(R Z2635 u52 52),(R Z6816 u52 52),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3757,Z7303,Z3757,Z3757⟩⟩,⟨⟨(R Z700 u110 110),(R Z5183 u84 84),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R Z1655 u128 128),(R Z5803 u107 107),(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨(R u121 Z2953 121),(R Z6915 u52 52),(R u121 Z2953 121),(R u121 Z2953 121)⟩,⟨Z4114,(R Z7488 u52 52),Z4114,Z4114⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4614 u107 107),(R (R Z7658 u52 52) u85 85),(R u65 Z33 65)⟩,⟨Z958,(R Z5334 u90 90),Z958,Z958⟩,⟨(R u57 Z2091 57),Z6358,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3417,Z7096,Z3417,Z3417⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4965 u63 63) u127 127),Z7814,(R u71 Z324 71)⟩,⟨Z1203,(R (R Z5474 u107 107) u112 112),Z1203,Z1203⟩,⟨(R (R Z2370 u38 38) u45 45),Z6750,(R (R Z2370 u38 38) u45 45),(R (R Z2370 u38 38) u45 45)⟩,⟨Z3595,Z7216,Z3595,Z3595⟩⟩,⟨⟨(R u76 Z584 76),(R Z5088 u84 84),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1479,(R (R Z5642 u63 63) u127 127),Z1479,Z1479⟩,⟨Z2664,(R Z6839 u28 28),Z2664,Z2664⟩,⟨Z3801,Z7370,Z3801,Z3801⟩⟩,⟨⟨(R u71 Z733 71),Z5208,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u65 Z1700 65),(R (R Z5859 u63 63) u127 127),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u57 Z3021 57),(R Z6944 u52 52),(R u57 Z3021 57),(R u57 Z3021 57)⟩,⟨(R Z4182 u84 84),Z7518,(R Z4182 u84 84),(R Z4182 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4719 u63 63) u127 127),(R Z7710 u52 52),(R u65 Z65 65)⟩,⟨Z1046,(R (R Z5373 u90 90) u107 107),Z1046,Z1046⟩,⟨Z2159,(R Z6478 u85 85),Z2159,Z2159⟩,⟨Z3454,Z7122,Z3454,Z3454⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4995 u100 100) u112 112),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1277 121),(R Z5514 u112 112),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u57 Z2515 57),Z6773,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3639,(R Z7246 u52 52),Z3639,Z3639⟩⟩,⟨⟨Z620,(R Z5113 u84 84),Z620,Z620⟩,⟨Z1558,(R (R Z5691 u100 100) u112 112),Z1558,Z1558⟩,⟨(R (R (R Z2770 u85 85) u118 118) u125 125),Z6863,(R (R (R Z2770 u85 85) u118 118) u125 125),(R (R (R Z2770 u85 85) u118 118) u125 125)⟩,⟨Z3861,Z7415,Z3861,Z3861⟩⟩,⟨⟨(R Z780 u12 12),(R Z5235 u100 100),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u102 Z1757 102),Z6015,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨Z3107,(R Z6976 u85 85),Z3107,Z3107⟩,⟨(R (R Z4251 u63 63) u127 127),(R Z7550 u52 52),(R (R Z4251 u63 63) u127 127),(R (R Z4251 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4923,(R Z7741 u28 28),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1113,(R (R (R Z5407 u63 63) u90 90) u127 127),Z1113,Z1113⟩,⟨Z2207,(R Z6710 u52 52),Z2207,Z2207⟩,⟨Z3506,Z7151,Z3506,Z3506⟩⟩,⟨⟨(R Z462 u12 12),(R Z5038 u112 112),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1369,(R Z5568 u112 112),Z1369,Z1369⟩,⟨(R Z2581 u52 52),(R Z6794 u85 85),(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3668,Z7272,Z3668,Z3668⟩⟩,⟨⟨Z657,(R Z5153 u84 84),Z657,Z657⟩,⟨(R Z1605 u127 127),(R Z5770 u112 112),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R u120 (R u104 Z2923 104) 120),(R Z6889 u85 85),(R u120 (R u104 Z2923 104) 120),(R u120 (R u104 Z2923 104) 120)⟩,⟨(R Z3939 u107 107),(R Z7447 u28 28),(R Z3939 u107 107),(R Z3939 u107 107)⟩⟩,⟨⟨(R Z859 u85 85),Z5272,(R Z859 u85 85),(R Z859 u85 85)⟩,⟨(R (R (R Z1816 u100 100) u103 103) u107 107),(R Z6130 u28 28),(R (R (R Z1816 u100 100) u103 103) u107 107),(R (R (R Z1816 u100 100) u103 103) u107 107)⟩,⟨Z3319,Z7005,Z3319,Z3319⟩,⟨(R Z4342 u112 112),(R Z7590 u28 28),(R Z4342 u112 112),(R Z4342 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4506 u100 100),Z7622,(R u65 Z20 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z5314 u90 90),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u104 (R u102 Z1954 102) 104),(R Z6254 u28 28),(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨Z3375,Z7064,Z3375,Z3375⟩⟩,⟨⟨(R Z270 u38 38),(R Z4950 u90 90),Z7778,(R Z270 u38 38)⟩,⟨(R u71 Z1161 71),(R (R Z5445 u100 100) u107 107),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R (R Z2289 u100 100) u107 107) u112 112),Z6734,(R (R (R Z2289 u100 100) u107 107) u112 112),(R (R (R Z2289 u100 100) u107 107) u112 112)⟩,⟨Z3566,(R Z7192 u28 28),Z3566,Z3566⟩⟩,⟨⟨(R Z545 u107 107),(R Z5069 u84 84),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1393,(R (R Z5616 u63 63) u127 127),Z1393,Z1393⟩,⟨Z2643,(R Z6820 u85 85),Z2643,Z2643⟩,⟨Z3763,Z7311,Z3763,Z3763⟩⟩,⟨⟨(R Z704 u110 110),(R (R (R Z5192 u63 63) u84 84) u127 127),(R Z704 u110 110),(R Z704 u110 110)⟩,⟨Z1659,(R (R (R Z5813 u63 63) u107 107) u127 127),Z1659,Z1659⟩,⟨(R u121 Z2961 121),(R Z6922 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩,⟨(R (R Z4126 u84 84) u90 90),Z7494,(R (R Z4126 u84 84) u90 90),(R (R Z4126 u84 84) u90 90)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4654 u112 112),(R (R Z7683 u52 52) u85 85),(R u1 Z37 1)⟩,⟨(R Z967 u84 84),(R (R Z5343 u90 90) u107 107),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z2105 u45 45),Z6378,(R Z2105 u45 45),(R Z2105 u45 45)⟩,⟨Z3425,Z7101,Z3425,Z3425⟩⟩,⟨⟨(R u71 Z330 71),Z4977,(R Z7821 u52 52),(R u71 Z330 71)⟩,⟨(R u120 Z1212 120),(R Z5488 u112 112),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R (R Z2427 u45 45) u63 63),(R Z6754 u28 28),(R (R Z2427 u45 45) u63 63),(R (R Z2427 u45 45) u63 63)⟩,⟨Z3612,Z7223,Z3612,Z3612⟩⟩,⟨⟨(R u76 Z588 76),(R (R Z5095 u84 84) u112 112),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R (R Z1498 u85 85) u125 125),(R (R Z5663 u100 100) u107 107),(R (R Z1498 u85 85) u125 125),(R (R Z1498 u85 85) u125 125)⟩,⟨(R u120 Z2697 120),(R Z6844 u28 28),(R u120 Z2697 120),(R u120 Z2697 120)⟩,⟨Z3818,Z7398,Z3818,Z3818⟩⟩,⟨⟨(R u71 Z742 71),(R Z5213 u107 107),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1714,(R (R Z5871 u63 63) u127 127),Z1714,Z1714⟩,⟨(R u57 Z3034 57),Z6952,(R u57 Z3034 57),(R u57 Z3034 57)⟩,⟨(R Z4191 u90 90),(R Z7525 u28 28),(R Z4191 u90 90),(R Z4191 u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4906 u84 84),Z7715,(R u65 Z69 65)⟩,⟨Z1082,(R Z5380 u90 90),Z1082,Z1082⟩,⟨Z2166,(R Z6542 u28 28),Z2166,Z2166⟩,⟨Z3470,(R Z7129 u28 28),Z3470,Z3470⟩⟩,⟨⟨(R u65 Z421 65),(R Z5012 u107 107),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5528 u100 100),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u121 Z2538 121),(R Z6781 u85 85),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3645,(R Z7253 u28 28),Z3645,Z3645⟩⟩,⟨⟨(R u109 Z629 109),(R Z5121 u84 84),(R u109 Z629 109),(R u109 Z629 109)⟩,⟨Z1580,(R Z5698 u100 100),Z1580,Z1580⟩,⟨Z2825,Z6868,Z2825,Z2825⟩,⟨Z3866,(R (R Z7424 u28 28) u85 85),Z3866,Z3866⟩⟩,⟨⟨(R (R Z808 u72 72) u112 112),Z5241,(R (R Z808 u72 72) u112 112),(R (R Z808 u72 72) u112 112)⟩,⟨Z1767,Z6030,Z1767,Z1767⟩,⟨(R Z3120 u128 128),Z6983,(R Z3120 u128 128),(R Z3120 u128 128)⟩,⟨(R (R Z4278 u90 90) u107 107),(R Z7562 u52 52),(R (R Z4278 u90 90) u107 107),(R (R Z4278 u90 90) u107 107)⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4928 u107 107),(R Z7747 u28 28),(R Z162 u12 12)⟩,⟨(R (R Z1124 u85 85) u118 118),(R (R (R Z5417 u63 63) u90 90) u127 127),(R (R Z1124 u85 85) u118 118),(R (R Z1124 u85 85) u118 118)⟩,⟨Z2213,Z6716,Z2213,Z2213⟩,⟨Z3517,(R Z7156 u52 52),Z3517,Z3517⟩⟩,⟨⟨Z473,Z5043,Z473,Z473⟩,⟨Z1374,Z5573,Z1374,Z1374⟩,⟨(R Z2586 u52 52),Z6799,(R Z2586 u52 52),(R Z2586 u52 52)⟩,⟨Z3708,Z7279,Z3708,Z3708⟩⟩,⟨⟨(R Z675 u30 30),(R (R Z5159 u84 84) u107 107),(R Z675 u30 30),(R Z675 u30 30)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5775,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2940 57),Z6893,(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨Z4053,(R Z7452 u28 28),Z4053,Z4053⟩⟩,⟨⟨Z873,(R (R Z5278 u107 107) u112 112),Z873,Z873⟩,⟨Z1827,(R Z6162 u52 52),Z1827,Z1827⟩,⟨Z3324,(R Z7014 u52 52),Z3324,Z3324⟩,⟨(R (R Z4366 u63 63) u127 127),(R (R Z7595 u28 28) u52 52),(R (R Z4366 u63 63) u127 127),(R (R Z4366 u63 63) u127 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4431,Z7606,(R u1 Z7 1)⟩,⟨Z882,(R Z5293 u112 112),Z882,Z882⟩,⟨(R (R Z1843 u40 40) u52 52),Z6190,(R (R Z1843 u40 40) u52 52),(R (R Z1843 u40 40) u52 52)⟩,⟨Z3337,(R Z7036 u52 52),Z3337,Z3337⟩⟩,⟨⟨(R (R (R Z190 u72 72) u84 84) u100 100),Z4935,(R Z7753 u28 28),(R (R (R Z190 u72 72) u84 84) u100 100)⟩,⟨Z1129,Z5429,Z1129,Z1129⟩,⟨Z2247,(R Z6721 u28 28),Z2247,Z2247⟩,⟨Z3527,(R Z7168 u52 52),Z3527,Z3527⟩⟩,⟨⟨Z493,(R (R Z5053 u63 63) u127 127),Z493,Z493⟩,⟨Z1379,(R Z5588 u100 100),Z1379,Z1379⟩,⟨(R Z2611 u118 118),Z6807,(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3716,(R Z7290 u52 52),Z3716,Z3716⟩⟩,⟨⟨Z681,(R (R Z5174 u84 84) u112 112),Z681,Z681⟩,⟨Z1637,(R (R Z5785 u63 63) u127 127),Z1637,Z1637⟩,⟨(R u57 Z2945 57),(R Z6899 u52 52),(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨(R Z4074 u100 100),Z7462,(R Z4074 u100 100),(R Z4074 u100 100)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4562 u112 112),(R (R Z7633 u28 28) u85 85),(R u65 Z26 65)⟩,⟨Z928,(R Z5321 u90 90),Z928,Z928⟩,⟨(R u7 Z1992 7),(R Z6302 u85 85),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3385,Z7075,Z3385,Z3385⟩⟩,⟨⟨(R Z294 u72 72),Z4956,(R Z7792 u52 52),(R Z294 u72 72)⟩,⟨(R u71 Z1175 71),(R Z5464 u107 107),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R (R u109 Z2342 109) u110 110) u125 125),Z6742,(R (R (R u109 Z2342 109) u110 110) u125 125),(R (R (R u109 Z2342 109) u110 110) u125 125)⟩,⟨Z3574,(R Z7203 u85 85),Z3574,Z3574⟩⟩,⟨⟨(R u76 Z577 76),(R (R Z5075 u84 84) u90 90),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5632 u112 112),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2648,Z6830,Z2648,Z2648⟩,⟨Z3780,(R Z7336 u85 85),Z3780,Z3780⟩⟩,⟨⟨(R u7 Z714 7),(R Z5198 u90 90),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u1 Z1674 1),(R (R (R Z5842 u63 63) u112 112) u127 127),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6933,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,⟨(R Z4150 u84 84),(R Z7503 u85 85),(R Z4150 u84 84),(R Z4150 u84 84)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4674,(R (R Z7695 u28 28) u52 52),(R u1 Z42 1)⟩,⟨Z976,(R (R (R Z5351 u63 63) u90 90) u127 127),Z976,Z976⟩,⟨(R u121 (R u109 Z2128 109) 121),(R Z6410 u28 28),(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨Z3443,(R Z7109 u85 85),Z3443,Z3443⟩⟩,⟨⟨(R u7 Z339 7),(R Z4984 u112 112),(R Z7838 u52 52),(R u7 Z339 7)⟩,⟨(R u57 Z1239 57),(R (R Z5498 u63 63) u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2477 u64 64),Z6761,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3617,(R Z7230 u85 85),Z3617,Z3617⟩⟩,⟨⟨(R u76 Z593 76),(R (R (R Z5101 u63 63) u84 84) u127 127),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u126 Z1541 126),(R (R (R Z5673 u100 100) u107 107) u112 112),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2735,Z6849,Z2735,Z2735⟩,⟨Z3833,Z7404,Z3833,Z3833⟩⟩,⟨⟨(R u71 Z751 71),Z5220,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1734 u38 38),Z5978,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z3071,(R Z6961 u28 28),Z3071,Z3071⟩,⟨Z4215,Z7531,Z4215,Z4215⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4914 u84 84) u112 112),Z7729,(R u7 (R u1 Z89 1) 7)⟩,⟨Z1095,(R (R (R (R Z5389 u63 63) u90 90) u107 107) u127 127),Z1095,Z1095⟩,⟨Z2186,Z6602,Z2186,Z2186⟩,⟨Z3489,(R Z7136 u28 28),Z3489,Z3489⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z5022 u107 107) u112 112),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1352,Z5549,Z1352,Z1352⟩,⟨(R u121 Z2548 121),Z6786,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3653,Z7261,Z3653,Z3653⟩⟩,⟨⟨(R u109 Z641 109),(R (R Z5134 u84 84) u100 100),(R u109 Z641 109),(R u109 Z641 109)⟩,⟨Z1590,(R Z5755 u107 107),Z1590,Z1590⟩,⟨(R u120 Z2852 120),Z6880,(R u120 Z2852 120),(R u120 Z2852 120)⟩,⟨Z3876,Z7436,Z3876,Z3876⟩⟩,⟨⟨(R u1 Z825 1),(R Z5253 u100 100),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1787,(R Z6094 u52 52),Z1787,Z1787⟩,⟨(R u62 Z3182 62),(R Z6992 u28 28),(R u62 Z3182 62),(R u62 Z3182 62)⟩,⟨(R Z4306 u90 90),(R Z7577 u85 85),(R Z4306 u90 90),(R Z4306 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4467 u63 63) u127 127),Z7612,(R u1 Z13 1)⟩,⟨Z889,Z5298,Z889,Z889⟩,⟨(R Z1894 u38 38),Z6206,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z3352,Z7045,Z3352,Z3352⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4939 u90 90),(R (R Z7764 u28 28) u52 52),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1139 7),(R Z5434 u107 107),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2254,Z6727,Z2254,Z2254⟩,⟨Z3534,Z7174,Z3534,Z3534⟩⟩,⟨⟨(R Z517 u12 12),(R Z5060 u84 84),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨Z1386,(R Z5594 u100 100),Z1386,Z1386⟩,⟨Z2630,Z6812,Z2630,Z2630⟩,⟨Z3732,(R Z7297 u28 28),Z3732,Z3732⟩⟩,⟨⟨Z690,(R Z5179 u84 84),Z690,Z690⟩,⟨Z1644,(R (R Z5800 u107 107) u112 112),Z1644,Z1644⟩,⟨(R u121 Z2949 121),Z6904,(R u121 Z2949 121),(R u121 Z2949 121)⟩,⟨Z4099,(R Z7472 u52 52),Z4099,Z4099⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4587 u63 63) u127 127),(R (R Z7648 u28 28) u85 85),(R u65 Z30 65)⟩,⟨Z943,(R Z5330 u90 90),Z943,Z943⟩,⟨(R u7 Z1997 7),Z6334,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3412,(R Z7085 u28 28),Z3412,Z3412⟩⟩,⟨⟨(R u7 Z315 7),Z4961,(R Z7801 u52 52),(R u7 Z315 7)⟩,⟨Z1187,Z5469,Z1187,Z1187⟩,⟨(R u62 Z2360 62),Z6747,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3591,Z7208,Z3591,Z3591⟩⟩,⟨⟨(R u76 Z581 76),(R (R Z5083 u84 84) u90 90),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R Z1470 u30 30),(R (R (R Z5637 u63 63) u112 112) u127 127),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2661,Z6835,Z2661,Z2661⟩,⟨Z3786,(R (R Z7360 u28 28) u52 52),Z3786,Z3786⟩⟩,⟨⟨(R u7 Z722 7),(R Z5203 u90 90),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1694 65),(R (R (R Z5849 u63 63) u112 112) u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6939,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,⟨(R Z4167 u84 84),Z7513,(R Z4167 u84 84),(R Z4167 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4706 u63 63) u127 127),Z7705,(R u65 Z62 65)⟩,⟨(R (R Z996 u28 28) u52 52),(R (R Z5358 u90 90) u100 100),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨Z2151,Z6434,Z2151,Z2151⟩,⟨Z3449,(R Z7118 u28 28),Z3449,Z3449⟩⟩,⟨⟨(R u1 Z389 1),Z4989,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u57 Z1248 57),(R (R Z5508 u63 63) u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2507,Z6765,Z2507,Z2507⟩,⟨Z3632,Z7240,Z3632,Z3632⟩⟩,⟨⟨(R u76 Z597 76),(R (R Z5108 u84 84) u112 112),(R u76 Z597 76),(R u76 Z597 76)⟩,⟨Z1553,(R (R (R (R Z5679 u63 63) u100 100) u107 107) u127 127),Z1553,Z1553⟩,⟨(R (R Z2766 u118 118) u125 125),Z6855,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩,⟨Z3858,Z7410,Z3858,Z3858⟩⟩,⟨⟨Z774,Z5229,Z774,Z774⟩,⟨Z1746,Z6006,Z1746,Z1746⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),(R Z6969 u52 52),(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩,⟨Z4231,(R Z7544 u52 52),Z4231,Z4231⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R Z4920 u63 63) u84 84) u127 127),(R Z7735 u28 28),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1100 u30 30),(R (R (R (R Z5402 u63 63) u90 90) u112 112) u127 127),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z2196,(R Z6646 u52 52),Z2196,Z2196⟩,⟨Z3501,Z7145,Z3501,Z3501⟩⟩,⟨⟨Z446,(R Z5027 u107 107),Z446,Z446⟩,⟨(R Z1363 u28 28),(R (R (R Z5558 u63 63) u107 107) u127 127),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2560,(R Z6791 u52 52),Z2560,Z2560⟩,⟨Z3663,Z7268,Z3663,Z3663⟩⟩,⟨⟨Z653,(R (R Z5150 u84 84) u112 112),Z653,Z653⟩,⟨(R Z1602 u127 127),(R (R (R Z5760 u63 63) u107 107) u127 127),(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨(R u120 (R u104 Z2910 104) 120),Z6886,(R u120 (R u104 Z2910 104) 120),(R u120 (R u104 Z2910 104) 120)⟩,⟨Z3881,(R Z7444 u28 28),Z3881,Z3881⟩⟩,⟨⟨(R u65 Z847 65),(R Z5268 u107 107),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1791,Z6114,Z1791,Z1791⟩,⟨(R (R u126 (R (R (R Z3210 u110 110) u118 118) u125 125) 126) u128 128),(R (R Z6999 u28 28) u52 52),(R (R u126 (R (R (R Z3210 u110 110) u118 118) u125 125) 126) u128 128),(R (R u126 (R (R (R Z3210 u110 110) u118 118) u125 125) 126) u128 128)⟩,⟨(R Z4322 u100 100),Z7584,(R Z4322 u100 100),(R Z4322 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4486 u100 100) u112 112),Z7617,(R u1 Z17 1)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R Z5306 u63 63) u127 127),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u102 Z1903 102),Z6230,(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨Z3359,(R Z7058 u28 28),Z3359,Z3359⟩⟩,⟨⟨Z247,(R (R Z4945 u90 90) u112 112),(R (R Z7768 u28 28) u52 52),Z247⟩,⟨(R u7 Z1146 7),Z5441,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2266 u12 12),Z6731,(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨Z3550,Z7188,Z3550,Z3550⟩⟩,⟨⟨(R u76 Z522 76),(R (R Z5066 u84 84) u112 112),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1390,Z5611,Z1390,Z1390⟩,⟨(R Z2637 u52 52),Z6817,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3759,Z7307,Z3759,Z3759⟩⟩,⟨⟨(R Z701 u110 110),(R (R (R Z5186 u63 63) u84 84) u127 127),(R Z701 u110 110),(R Z701 u110 110)⟩,⟨(R Z1656 u128 128),(R (R (R Z5806 u63 63) u107 107) u127 127),(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨(R u121 Z2955 121),Z6916,(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨(R (R Z4119 u63 63) u127 127),(R Z7489 u85 85),(R (R Z4119 u63 63) u127 127),(R (R Z4119 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z4618 u63 63) u107 107) u127 127),(R (R Z7665 u52 52) u85 85),(R u65 Z34 65)⟩,⟨Z961,(R (R (R Z5339 u63 63) u90 90) u127 127),Z961,Z961⟩,⟨(R u57 Z2093 57),(R Z6362 u28 28),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3418,(R Z7097 u28 28),Z3418,Z3418⟩⟩,⟨⟨(R u71 Z325 71),(R Z4967 u100 100),(R Z7815 u52 52),(R u71 Z325 71)⟩,⟨(R Z1205 u56 56),(R Z5475 u107 107),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2401,Z6751,Z2401,Z2401⟩,⟨Z3606,(R Z7217 u28 28),Z3606,Z3606⟩⟩,⟨⟨(R u76 Z585 76),(R Z5089 u84 84),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R (R Z1495 u85 85) u125 125),(R (R Z5646 u63 63) u127 127),(R (R Z1495 u85 85) u125 125),(R (R Z1495 u85 85) u125 125)⟩,⟨Z2665,(R Z6840 u28 28),Z2665,Z2665⟩,⟨Z3803,Z7377,Z3803,Z3803⟩⟩,⟨⟨(R u71 Z736 71),Z5209,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u65 Z1701 65),(R (R Z5862 u63 63) u127 127),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u57 Z3022 57),Z6946,(R u57 Z3022 57),(R u57 Z3022 57)⟩,⟨(R (R (R Z4186 u63 63) u84 84) u127 127),(R Z7522 u28 28),(R (R (R Z4186 u63 63) u84 84) u127 127),(R (R (R Z4186 u63 63) u84 84) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4731 u63 63) u127 127),Z7711,(R u65 Z66 65)⟩,⟨Z1076,(R (R Z5375 u90 90) u112 112),Z1076,Z1076⟩,⟨Z2161,(R (R Z6486 u52 52) u85 85),Z2161,Z2161⟩,⟨Z3456,Z7124,Z3456,Z3456⟩⟩,⟨⟨(R u1 Z402 1),(R Z4998 u100 100),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u121 Z1279 121),Z5515,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u57 Z2516 57),Z6775,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3641,(R Z7249 u28 28),Z3641,Z3641⟩⟩,⟨⟨(R Z621 u45 45),(R (R (R Z5114 u63 63) u84 84) u127 127),(R Z621 u45 45),(R Z621 u45 45)⟩,⟨Z1574,(R (R (R (R Z5692 u63 63) u100 100) u112 112) u127 127),Z1574,Z1574⟩,⟨(R u62 Z2777 62),Z6865,(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3862,Z7416,Z3862,Z3862⟩⟩,⟨⟨(R u76 Z785 76),Z5237,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1758,(R Z6022 u52 52),Z1758,Z1758⟩,⟨Z3117,(R Z6978 u85 85),Z3117,Z3117⟩,⟨(R Z4263 u90 90),Z7551,(R Z4263 u90 90),(R Z4263 u90 90)⟩⟩⟩,⟨⟨⟨Z141,Z4924,(R Z7744 u28 28),Z141⟩,⟨Z1114,(R (R (R Z5411 u63 63) u90 90) u127 127),Z1114,Z1114⟩,⟨Z2209,Z6713,Z2209,Z2209⟩,⟨Z3509,Z7152,Z3509,Z3509⟩⟩,⟨⟨(R Z464 u12 12),(R Z5040 u112 112),(R Z464 u12 12),(R Z464 u12 12)⟩,⟨Z1370,(R Z5570 u112 112),Z1370,Z1370⟩,⟨(R Z2582 u52 52),Z6795,(R Z2582 u52 52),(R Z2582 u52 52)⟩,⟨Z3670,Z7274,Z3670,Z3670⟩⟩,⟨⟨Z663,(R Z5155 u84 84),Z663,Z663⟩,⟨Z1606,(R Z5772 u112 112),Z1606,Z1606⟩,⟨(R (R u120 (R Z2926 u118 118) 120) u128 128),Z6890,(R (R u120 (R Z2926 u118 118) 120) u128 128),(R (R u120 (R Z2926 u118 118) 120) u128 128)⟩,⟨(R Z3947 u112 112),(R Z7449 u28 28),(R Z3947 u112 112),(R Z3947 u112 112)⟩⟩,⟨⟨Z864,Z5273,Z864,Z864⟩,⟨(R (R Z1817 u103 103) u107 107),Z6134,(R (R Z1817 u103 103) u107 107),(R (R Z1817 u103 103) u107 107)⟩,⟨Z3320,(R Z7007 u52 52),Z3320,Z3320⟩,⟨(R Z4343 u112 112),(R Z7591 u28 28),(R Z4343 u112 112),(R Z4343 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z4510 u63 63) u100 100) u127 127),Z7627,(R u65 Z21 65)⟩,⟨Z917,(R (R Z5315 u90 90) u100 100),Z917,Z917⟩,⟨(R u102 Z1957 102),Z6278,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z3376,Z7069,Z3376,Z3376⟩⟩,⟨⟨Z290,(R (R (R Z4951 u63 63) u90 90) u127 127),Z7779,Z290⟩,⟨(R u71 Z1163 71),(R (R Z5447 u100 100) u112 112),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u109 Z2332 109),Z6735,(R u109 Z2332 109),(R u109 Z2332 109)⟩,⟨Z3568,Z7195,Z3568,Z3568⟩⟩,⟨⟨(R u76 Z573 76),(R Z5071 u84 84),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R u76 Z1426 76),(R (R Z5618 u107 107) u112 112),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2644,(R Z6822 u85 85),Z2644,Z2644⟩,⟨Z3764,Z7313,Z3764,Z3764⟩⟩,⟨⟨Z705,(R Z5193 u90 90),Z705,Z705⟩,⟨(R u1 Z1663 1),(R (R (R Z5816 u63 63) u107 107) u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2962 121),Z6924,(R u121 Z2962 121),(R u121 Z2962 121)⟩,⟨(R (R Z4127 u84 84) u90 90),Z7497,(R (R Z4127 u84 84) u90 90),(R (R Z4127 u84 84) u90 90)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4659 u112 112),(R Z7688 u28 28),(R u1 Z38 1)⟩,⟨(R Z968 u84 84),(R (R Z5345 u90 90) u112 112),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u121 (R u109 Z2115 109) 121),Z6386,(R u121 (R u109 Z2115 109) 121),(R u121 (R u109 Z2115 109) 121)⟩,⟨Z3427,(R Z7105 u52 52),Z3427,Z3427⟩⟩,⟨⟨(R (R (R u71 Z333 71) u72 72) u103 103),(R (R Z4978 u63 63) u127 127),(R Z7828 u52 52),(R (R (R u71 Z333 71) u72 72) u103 103)⟩,⟨(R u120 Z1217 120),(R Z5489 u112 112),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R (R (R (R Z2452 u103 103) u107 107) u112 112) u127 127),Z6756,(R (R (R (R Z2452 u103 103) u107 107) u112 112) u127 127),(R (R (R (R Z2452 u103 103) u107 107) u112 112) u127 127)⟩,⟨Z3613,Z7224,Z3613,Z3613⟩⟩,⟨⟨(R u76 Z589 76),(R Z5096 u84 84),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨(R (R Z1499 u85 85) u125 125),(R (R Z5665 u100 100) u112 112),(R (R Z1499 u85 85) u125 125),(R (R Z1499 u85 85) u125 125)⟩,⟨(R u120 Z2703 120),(R Z6845 u28 28),(R u120 Z2703 120),(R u120 Z2703 120)⟩,⟨Z3823,(R Z7399 u85 85),Z3823,Z3823⟩⟩,⟨⟨(R u71 Z745 71),(R Z5215 u112 112),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1715,Z5954,Z1715,Z1715⟩,⟨(R u121 Z3046 121),Z6955,(R u121 Z3046 121),(R u121 Z3046 121)⟩,⟨Z4195,(R Z7527 u28 28),Z4195,Z4195⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4907 u84 84),(R Z7716 u52 52),(R u65 Z70 65)⟩,⟨Z1083,(R (R (R Z5381 u63 63) u90 90) u127 127),Z1083,Z1083⟩,⟨Z2171,(R Z6554 u28 28),Z2171,Z2171⟩,⟨Z3471,(R Z7130 u28 28),Z3471,Z3471⟩⟩,⟨⟨(R u65 Z422 65),Z5015,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R (R Z5531 u63 63) u100 100) u127 127),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u121 Z2541 121),Z6782,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3647,(R Z7254 u28 28),Z3647,Z3647⟩⟩,⟨⟨Z631,(R Z5123 u84 84),Z631,Z631⟩,⟨Z1581,(R (R (R Z5701 u63 63) u100 100) u127 127),Z1581,Z1581⟩,⟨(R Z2848 u56 56),(R Z6872 u52 52),(R Z2848 u56 56),(R Z2848 u56 56)⟩,⟨Z3868,(R Z7427 u85 85),Z3868,Z3868⟩⟩,⟨⟨Z811,Z5242,Z811,Z811⟩,⟨Z1768,Z6031,Z1768,Z1768⟩,⟨(R Z3123 u128 128),Z6984,(R Z3123 u128 128),(R Z3123 u128 128)⟩,⟨(R (R Z4286 u90 90) u112 112),Z7563,(R (R Z4286 u90 90) u112 112),(R (R Z4286 u90 90) u112 112)⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4930 u112 112),(R Z7748 u28 28),(R Z163 u12 12)⟩,⟨(R (R Z1125 u85 85) u118 118),Z5418,(R (R Z1125 u85 85) u118 118),(R (R Z1125 u85 85) u118 118)⟩,⟨Z2242,Z6717,Z2242,Z2242⟩,⟨Z3519,Z7157,Z3519,Z3519⟩⟩,⟨⟨(R u76 Z479 76),Z5045,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1375,(R (R Z5576 u63 63) u127 127),Z1375,Z1375⟩,⟨Z2589,Z6800,Z2589,Z2589⟩,⟨Z3710,Z7280,Z3710,Z3710⟩⟩,⟨⟨(R Z676 u30 30),(R (R Z5163 u84 84) u107 107),(R Z676 u30 30),(R Z676 u30 30)⟩,⟨(R (R Z1630 u30 30) u64 64),Z5777,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R u57 Z2941 57),Z6894,(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨Z4055,Z7454,Z4055,Z4055⟩⟩,⟨⟨Z875,(R Z5279 u107 107),Z875,Z875⟩,⟨Z1833,Z6170,Z1833,Z1833⟩,⟨Z3325,Z7018,Z3325,Z3325⟩,⟨(R Z4385 u107 107),(R Z7596 u28 28),(R Z4385 u107 107),(R Z4385 u107 107)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28728 ok28728)
