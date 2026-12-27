import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1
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
private def s14586 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1103500669115629636) (lf 155653) (lf 155653)) (lf 106115624272048) (lf 3227913) (lf 1117018059967332404)) (node (lf 1204243) (lf 5302214727) (lf 3424627) (lf 1117012562409111610)) (node (lf 4228112407) (lf 14832738461) (lf 116553870114856) (lf 9150593984532266614870)) (node (lf 1400999) (lf 17114734831) (lf 8486484153190006341676) (lf 1130534358420930582))) (node (node (lf 1409359877) (lf 125907840344261) (lf 3195163) (lf 7379562420672666271798)) (node (lf 14429905047) (lf 1744981) (lf 94560953106439) (lf 1144046255204073530)) (node (lf 125905692565667) (lf 15369789635) (lf 125351036928040) (lf 1130491476527284232)) (node (lf 3691421747) (lf 2007267) (lf 116553870164020) (lf 1130500274231050272))) (node (node (lf 1122313) (lf 5436416071) (lf 3522871) (lf 963875879145439290)) (node (lf 14564139145) (lf 53332287348809) (lf 1035913683047710748) (lf 9150503904843137646664)) (node (lf 22542605918217) (lf 1108016365720846502) (lf 1144034160575987752) (lf 1130493675819008012)) (node (lf 12953526455) (lf 8523800631) (lf 1026926274868150324) (lf 1130507971215212582))) (node (node (lf 94568470126724) (lf 13691871426) (lf 3490133) (lf 109958276907066)) (node (lf 15944730714125) (lf 16711885013) (lf 1144000075715264540) (lf 1035937872572366920)) (node (lf 1417261) (lf 7583899689) (lf 864785690750566444) (lf 1130507970007253012)) (node (lf 1564735) (lf 2056411) (lf 963886874261880884) (lf 1130507971886301232)))) (node (node (node (node (lf 286739) (lf 16844980294) (lf 286739) (lf 286739)) (lf 1597507) (lf 3244301) (lf 131948912394292)) (node (lf 10403094675) (lf 62128917192781) (lf 3408249) (lf 1117015860944044090)) (node (lf 10625756967207516225552) (lf 139653010899158) (lf 125351036878888) (lf 1080983764853407834)) (node (lf 1958055) (lf 62129856716849) (lf 1035922479409578028) (lf 1130496975293464602))) (node (node (lf 9463472261) (lf 125907840311429) (lf 3162407) (lf 8855301946572114755638)) (node (lf 10805764233) (lf 9003002018649834406036) (lf 85765799608348) (lf 8043681241621995257920)) (node (lf 1026915284114751620) (lf 1099004218327990436) (lf 136347495383080) (lf 1130500272620437512)) (node (lf 1499191) (lf 2056403) (lf 125351036928052) (lf 1130534359092019232))) (node (node (lf 9740205152083120300038) (lf 48933703852041) (lf 3162439) (lf 1035933474257109050)) (node (lf 32437673631771) (lf 66526963769429) (lf 1144000075715215388) (lf 8486457146985404858440)) (node (lf 2751782921) (lf 8121098343) (lf 1080990361923141672) (lf 1130507969470382092)) (node (lf 4228341803) (lf 16712130743) (lf 1116998268757737524) (lf 137999850012710))) (node (node (lf 253959) (lf 1679437) (lf 3473755) (lf 1117004865827602490)) (node (lf 88521223397517) (lf 16711885001) (lf 94561490010152) (lf 1144024264971468872)) (node (lf 26941055082509) (lf 1630361895557480490) (lf 1026915279751823404) (lf 1130488178931875862)) (node (lf 69823216705591) (lf 210015244697662) (lf 1117009263874179124) (lf 1130534360165761072)))) (node (node (node (node (lf 1204357) (lf 1130522267282505802) (lf 1204357) (lf 1204357)) (lf 46734412161093) (lf 3260687) (lf 1144050653250650164)) (node (lf 10182836931262867980292) (lf 101553901350691461298487312) (lf 3219847) (lf 126450951569466)) (node (lf 15101075617) (lf 53332287299617) (lf 136347495333928) (lf 9150666049822886068324)) (node (lf 62125695672361) (lf 16175186096) (lf 1144008871808679980) (lf 1130511268944838682))) (node (node (lf 10000375941) (lf 8412670172896167501956) (lf 3162411) (lf 9371864823832450269238)) (node (lf 14564139159) (lf 1761367) (lf 819740897712701468) (lf 9150485886046581620800)) (node (lf 30239321546787) (lf 7449927719) (lf 1035937872303685672) (lf 137997836664840)) (node (lf 105015777091751) (lf 2007269) (lf 136347495383092) (lf 138001058660388))) (node (node (lf 614411) (lf 118760746287240) (lf 3457357) (lf 1144019866924613690)) (node (lf 85232590957989897410068490) (lf 14564384981) (lf 954848888547131420) (lf 8412697192288196706376)) (node (lf 1400875) (lf 8121098341) (lf 1117024657037197352) (lf 1130522263121756172)) (node (lf 483381) (lf 16577781943) (lf 981894675969933364) (lf 1130507971483648042))) (node (node (lf 3288473613) (lf 112713566560397) (lf 3490145) (lf 1080980466318344250)) (node (lf 990879889489084556) (lf 190221619183642) (lf 94565113888808) (lf 8265105231896812109908)) (node (lf 96768634470564) (lf 62129856929871) (lf 864785693569187884) (lf 1130496975025029142)) (node (lf 17114341567) (lf 3187075) (lf 1117012562409111604) (lf 138004682702958)))) (node (node (node (lf 1597587) (lf 125907571876035) (lf 3162391) (lf 981884780365168694)) (node (lf 10256632915856606773254) (lf 6107619411) (lf 3408255) (lf 131948912394298)) (node (lf 11476967587) (lf 123709823844512) (lf 116553870164008) (lf 1130480481410842632)) (node (lf 11216124835161333628944) (lf 811091) (lf 1116992771199516724) (lf 1130522264061280282))) (node (node (lf 73735) (lf 98531217821735768159698950) (lf 3178801) (lf 9372026953419035902006)) (node (lf 14563844233) (lf 1777753) (lf 954848888547082268) (lf 8486529200181396406336)) (node (lf 10847144912192706764806) (lf 65427854647335) (lf 1008922871206674472) (lf 1130484879725854732)) (node (lf 9076653869361651925158) (lf 8121147479) (lf 954868679756480564) (lf 1130534359360454692))) (node (node (lf 95118293049477) (lf 58829979607107) (lf 3375445) (lf 981894675969933370)) (node (lf 14631002258) (lf 16711885015) (lf 1035913683047759900) (lf 8486529204579442917448)) (node (lf 10994736873683535806474) (lf 8120999977) (lf 1026915279751774252) (lf 1130491477332590612)) (node (lf 532509) (lf 136905708437688) (lf 1080973869248479284) (lf 138000118448170))) (node (node (lf 5435957257) (lf 120960037978252) (lf 3457387) (lf 1117010363385823290)) (node (lf 2214846487) (lf 14832853149) (lf 3892740136) (lf 9150593983432754987092)) (node (lf 1450155) (lf 61030076833871) (lf 9150485875051465343020) (lf 137998776188950)) (node (lf 35738356162593) (lf 3318163) (lf 1080987063388209204) (lf 1130522266477199422))))) (node (node (node (node (node (lf 286725) (lf 1130522266879852612) (lf 286725) (lf 286725)) (lf 106115624272032) (lf 3293449) (lf 126450951569460)) (node (lf 1543675923) (lf 7449731147) (lf 3473779) (lf 1144034160575987770)) (node (lf 1318945) (lf 17114603739) (lf 117653515960360) (lf 1035947768177016922)) (node (lf 1564843) (lf 139654084813030) (lf 8855419034664868462636) (lf 1130491477735243802))) (node (node (lf 2483101701) (lf 125908377215173) (lf 3178785) (lf 7527136373262611120182)) (node (lf 10805764245) (lf 1531272257522516036) (lf 94560953106443) (lf 1144050653250650170)) (node (lf 125905692565637) (lf 15369789603) (lf 126450682773544) (lf 1130493675550572552)) (node (lf 3959873587) (lf 2056439) (lf 117653516009524) (lf 1130507970812559392))) (node (node (lf 9740061023700435124228) (lf 44535120453641) (lf 3277119) (lf 981890277923356730)) (node (lf 828750302433935496) (lf 66526963769431) (lf 85769020932124) (lf 7896161336625625464904)) (node (lf 2751782949) (lf 7584145509) (lf 1035953265466703912) (lf 1130494775330652172)) (node (lf 16711622839) (lf 17114800375) (lf 1035933474257109044) (lf 1130511269750145062))) (node (node (lf 112160656171140) (lf 14631403723) (lf 3359063) (lf 1080973869248479290)) (node (lf 18143888187405) (lf 136904298930377) (lf 864776897476165660) (lf 9150620998433449492552)) (node (lf 26941055131685) (lf 8120770601) (lf 918828887084318764) (lf 1130514567077117972)) (node (lf 35738356244535) (lf 2056413) (lf 1008922871206674484) (lf 138000521019440)))) (node (node (node (node (lf 548883) (lf 138003205521478) (lf 548883) (lf 548883)) (lf 5033746499) (lf 3162383) (lf 136347495776308)) (node (lf 10403111059) (lf 62128917192777) (lf 3449251) (lf 1035953265466703930)) (node (lf 12953329821) (lf 17047486682) (lf 126450682724392) (lf 9372026973210245202010)) (node (lf 1958079) (lf 7583965233) (lf 9150620983040286703660) (lf 1130500273828397082))) (node (node (lf 10000343173) (lf 125908377182341) (lf 3227943) (lf 8412616117599299239990)) (node (lf 12416458903) (lf 9002984002601856041108) (lf 774704901304713244) (lf 8412616123096857378880)) (node (lf 125355399856260) (lf 134155788124324) (lf 139646432919592) (lf 138001058430984)) (node (lf 34638307581975) (lf 2056371) (lf 126450682773556) (lf 1130494776941264932))) (node (node (lf 13422895236) (lf 5436416009) (lf 3227975) (lf 105560230330426)) (node (lf 50031738724379) (lf 66526426865737) (lf 864776894657544220) (lf 9150539933640156676168)) (node (lf 26940786647049) (lf 7584145449) (lf 1117019159478976552) (lf 137998105100300)) (node (lf 4228341787) (lf 17114783975) (lf 1144019866924613684) (lf 1130534359494672422))) (node (node (lf 647199) (lf 44535388921925) (lf 3490139) (lf 1008922871206674490)) (node (lf 86322065875085) (lf 9150593986187843240136) (lf 94561892663336) (lf 9150666034429723279432)) (node (lf 97318390292645) (lf 1957999) (lf 94565114003500) (lf 1130491477466808342)) (node (lf 69823216705567) (lf 210015244632126) (lf 1008923970718318644) (lf 138001461477438)))) (node (node (node (node (lf 1335429) (lf 1130534361910591562) (lf 1335429) (lf 1335429)) (lf 55530505183301) (lf 3293455) (lf 864791188308705334)) (node (lf 10537312403) (lf 101553901350691461298454544) (lf 3416479) (lf 1080990361923141690)) (node (lf 2617548835) (lf 193520556769360) (lf 105557411708968) (lf 1080990361923174502)) (node (lf 11215908654132547092496) (lf 1974448) (lf 100059450884148) (lf 137999044624410))) (node (node (lf 11074117765) (lf 98530627489893313900199942) (lf 3195179) (lf 8855401025763917086774)) (node (lf 10805747849) (lf 12618104419557713788998) (lf 85765799706652) (lf 9371846814931498893376)) (node (lf 56628540153895) (lf 6912794663) (lf 1080973869248479272) (lf 1130514566271811592)) (node (lf 105015777091735) (lf 2007253) (lf 139646432919604) (lf 1130507971080994852))) (node (node (lf 80999653353768227677749252) (lf 1663051) (lf 3178833) (lf 918844280247222330)) (node (lf 120407060603027) (lf 123709622509769) (lf 963856087936090140) (lf 8486484168583169130568)) (node (lf 58827831877675) (lf 7584129097) (lf 1144046255204073512) (lf 1130534357749841932)) (node (lf 483373) (lf 2039929) (lf 1026930672914726964) (lf 1130511270018580522))) (node (node (lf 5435957261) (lf 120960038027460) (lf 3514795) (lf 1117009263874179130)) (node (lf 990878240020267148) (lf 9224362949183415074970) (lf 1080958476085461032) (lf 8855401042256591503444)) (node (lf 96768634470540) (lf 69826572574823) (lf 8412616112101741101100) (lf 1130500273559961622)) (node (lf 139650863194294) (lf 3195139) (lf 1026943867054456884) (lf 138001460543550)))) (node (node (node (lf 1597603) (lf 125907840311491) (lf 3227927) (lf 1035927976698921014)) (node (lf 10256777031044682629126) (lf 14430150867) (lf 3441023) (lf 136347495776314)) (node (lf 1351717) (lf 7181475939) (lf 117653516009512) (lf 1130484879457419272)) (node (lf 12953460909) (lf 1666396739890462770) (lf 105557411708980) (lf 1130534358689366042))) (node (node (lf 188423) (lf 44535120453701) (lf 3260721) (lf 900825483422728250)) (node (lf 14564139157) (lf 53332287348821) (lf 963856087936040988) (lf 1116998268758081600)) (node (lf 10847144912192639614982) (lf 135255904018658) (lf 1008923970718318632) (lf 1130485979237498892)) (node (lf 9076653869361651925142) (lf 8121147447) (lf 963875879145439284) (lf 1130496976098770982))) (node (node (lf 112710479093893) (lf 99740291233317385788735498) (lf 3391829) (lf 1008916274136809530)) (node (lf 1286173) (lf 136904298930389) (lf 85769020981276) (lf 1026930673317609544)) (node (lf 10994736881380184383498) (lf 6778593321) (lf 94565113954348) (lf 1130494775867523092)) (node (lf 434221) (lf 1121531563521802424) (lf 1117002666804314164) (lf 1130522265135022122))) (node (node (lf 3288604689) (lf 5436465227) (lf 3285391) (lf 1035947767908483130)) (node (lf 4228128799) (lf 15101304989) (lf 105557411659816) (lf 9150611997831264501844)) (node (lf 1450151) (lf 69826438324303) (lf 8486421102795223040044) (lf 1130514567211335702)) (node (lf 106115691389105) (lf 3514795) (lf 1117015860944044084) (lf 1130534361105285182))))) (node (node (node (node (node (lf 548869) (lf 1130534361507938372) (lf 548869) (lf 548869)) (lf 106115624206496) (lf 3178765) (lf 1080990361923141684)) (node (lf 1812111379) (lf 7449731143) (lf 3252619) (lf 1035951066443415610)) (node (lf 10625612834976808796176) (lf 17114603735) (lf 119852807651368) (lf 8855473103149164445786)) (node (lf 1958059) (lf 1974385) (lf 9150566939844758159404) (lf 1130493676758532122))) (node (node (lf 4630585349) (lf 117111478853765) (lf 3244321) (lf 8043645207327418089526)) (node (lf 10134659209) (lf 1531272257522515988) (lf 774704900767809564) (lf 7527172407557188288576)) (node (lf 94569074278532) (lf 134155788370116) (lf 7114014760) (lf 1130494775062216712)) (node (lf 12282388643) (lf 2023635) (lf 119852807700532) (lf 1130514567882424352))) (node (node (lf 9740205138888510980100) (lf 48933166964745) (lf 3350935) (lf 1008911876090232890)) (node (lf 972878685320429716) (lf 66526426882121) (lf 1080949679992504348) (lf 8265096218100487585864)) (node (lf 26940786663433) (lf 8121016421) (lf 1080989262411497512) (lf 1130496974353940492)) (node (lf 16711688377) (lf 16712130791) (lf 105560230330420) (lf 137999849930790))) (node (node (lf 253969) (lf 119860459299010) (lf 3359067) (lf 1117002666804314170)) (node (lf 2214830101) (lf 15101272265) (lf 8486403079600620503068) (lf 9371981927318366765128)) (node (lf 3288703019) (lf 61030076604459) (lf 981879282807029804) (lf 137998642053140)) (node (lf 69823350956091) (lf 16779215068) (lf 116555346772020) (lf 1130514568956166192)))) (node (node (node (node (lf 548899) (lf 138004682096710) (lf 548899) (lf 548899)) (lf 13624713411) (lf 3211535) (lf 139646433312820)) (node (lf 1220629) (lf 101553310987325458780586000) (lf 3506553) (lf 1080989262411497530)) (node (lf 15100813469) (lf 17047437526) (lf 7113965608) (lf 8855473108646722584676)) (node (lf 1071961176731369638) (lf 1974510) (lf 1080958476085968940) (lf 138001058578458))) (node (node (lf 11074084997) (lf 8412670172896167502018) (lf 3260711) (lf 9150485880549023481910)) (node (lf 12416376969) (lf 9003002017000365523092) (lf 774704901707366428) (lf 8486403099391829803072)) (node (lf 125355869642884) (lf 1892455) (lf 1026926274868150312) (lf 1130507969201946632)) (node (lf 11437512784544503578662) (lf 9224480056518695862450) (lf 7114014772) (lf 1130496975964553252))) (node (node (lf 221195) (lf 5973286921) (lf 3293511) (lf 1080969471201902650)) (node (lf 50031738740763) (lf 66526963769417) (lf 900805692213379100) (lf 8265105225299742343240)) (node (lf 2751766537) (lf 8121016361) (lf 131948912394280) (lf 1130514566540247052)) (node (lf 34638576050203) (lf 17114783927) (lf 918844280247222324) (lf 1130500274902138922))) (node (node (lf 9961593097067841011718) (lf 44535388921869) (lf 3318163) (lf 1035944469373550650)) (node (lf 88521223348365) (lf 1794139) (lf 981879282806915112) (lf 9150539935839179931724)) (node (lf 95119232770189) (lf 62129856929895) (lf 1080958476085575724) (lf 1130493676490096662)) (node (lf 11732417495893935570974) (lf 1148555360443678910) (lf 117654858416180) (lf 138002266783818)))) (node (node (node (node (lf 1597573) (lf 138003205521488) (lf 1597573) (lf 1597573)) (lf 55531042054213) (lf 3326223) (lf 900819985864540214)) (node (lf 14295474325) (lf 5839167571) (lf 3359103) (lf 1117019159478976570)) (node (lf 2886000675) (lf 193520556769312) (lf 109955995090984) (lf 9150666050922397696102)) (node (lf 11216124826914660876304) (lf 974947) (lf 864791188308672564) (lf 1130514567479771162))) (node (node (lf 11074183301) (lf 98531217785703672605851654) (lf 3244331) (lf 9371927874227233570870)) (node (lf 12416458901) (lf 14564384919) (lf 864776894657495068) (lf 954868681233039424)) (node (lf 10846928731713944436742) (lf 61029808365639) (lf 1117002666804314152) (lf 137997836746760)) (node (lf 101717107859607) (lf 2023543) (lf 900825483422728244) (lf 137999715713060))) (node (node (lf 81000833945388945089052676) (lf 58829979623499) (lf 3244369) (lf 954873077803057210)) (node (lf 14631010459) (lf 15101272279) (lf 981870486714007580) (lf 9150566955237920948296)) (node (lf 58827831861283) (lf 7584129065) (lf 94561892728876) (lf 1130485979774369812)) (node (lf 483357) (lf 206716307161176) (lf 1035937872303685684) (lf 138000118366250))) (node (node (lf 2214731785) (lf 120960038027404) (lf 3391851) (lf 1035945568885194810)) (node (lf 990879889489035404) (lf 14832853205) (lf 1116987273641295912) (lf 9150548947436481200212)) (node (lf 95119165653132) (lf 69826572574799) (lf 8486403088396713525292) (lf 138001058545686)) (node (lf 1581121) (lf 3252619) (lf 1035951066443415604) (lf 1130514569895690302)))) (node (node (node (lf 106663500726404) (lf 125908377182403) (lf 3277079) (lf 100062672142390)) (node (lf 10256777044238822162438) (lf 14698586323) (lf 3506559) (lf 139646433312826)) (node (lf 29140078370853) (lf 7181492323) (lf 119852807700520) (lf 1130485978969063432)) (node (lf 132504104607917) (lf 2023669) (lf 109955995090996) (lf 1130494776672829472))) (node (node (lf 319495) (lf 40136939708425) (lf 3309873) (lf 918839882200645690)) (node (lf 12416458889) (lf 48934106603593) (lf 981870486713958428) (lf 1144019866924957760)) (node (lf 126456052375714) (lf 1108016365720846502) (lf 1035947767908483112) (lf 1130488178260787212)) (node (lf 9076626847213796245654) (lf 8523800679) (lf 981890277923356724) (lf 1130500274633703462))) (node (node (lf 112711552835717) (lf 120410282221763) (lf 3424597) (lf 1026930672914726970)) (node (lf 18143888236565) (lf 15101272277) (lf 1080949679992553500) (lf 8855464086054305038408)) (node (lf 10994736881380117200906) (lf 8121098313) (lf 1080958476085526572) (lf 1130496974890811412)) (node (lf 434205) (lf 136905573990584) (lf 112157300195380) (lf 1130534359763107882))) (node (node (lf 5436088337) (lf 5436465223) (lf 3482023) (lf 119853881704506)) (node (lf 2080595991) (lf 14832804045) (lf 109955995041832) (lf 8855419057754612645974)) (node (lf 1564849) (lf 140203907735783) (lf 8855355984270085161004) (lf 137998776270870)) (node (lf 106115691389089) (lf 3178761) (lf 1035953265466703924) (lf 138001863196740))))) (node (node (node (node (node (lf 286731) (lf 138002265882694) (lf 286731) (lf 286731)) (lf 106115221553312) (lf 3195149) (lf 1117019159478976564)) (node (lf 1812127763) (lf 62127843434569) (lf 3375481) (lf 123152416636986)) (node (lf 10625756950164884652048) (lf 17114554583) (lf 123151745187880) (lf 9371981937213971415130)) (node (lf 1564839) (lf 7584210993) (lf 8486529189186280128556) (lf 1130494776270176282))) (node (node (lf 1409392645) (lf 125907571875973) (lf 3277089) (lf 864791191127326774)) (node (lf 12416376981) (lf 9003002018649834406084) (lf 85765396955164) (lf 7822320312737077985344)) (node (lf 125355869642914) (lf 134155788370084) (lf 131948912001064) (lf 1130496974085505032)) (node (lf 12282388627) (lf 2056419) (lf 123151745237044) (lf 137999447359520))) (node (node (lf 79791760605864921497911300) (lf 44535120437257) (lf 3547567) (lf 1026926274868150330)) (node (lf 1269787) (lf 53332287332425) (lf 1116978477548339228) (lf 8412670170690432434248)) (node (lf 3288670247) (lf 6913040425) (lf 1117018059967332392) (lf 1130500272888872972)) (node (lf 136352328261814) (lf 16712130775) (lf 1080969471201902644) (lf 1130514568285077542))) (node (node (lf 253963) (lf 14631395522) (lf 3391835) (lf 1144024264971190330)) (node (lf 88521223397525) (lf 16711950553) (lf 1080949679992946716) (lf 1117002666804592712)) (node (lf 26941055131661) (lf 1630363545429098570) (lf 1008900880973905964) (lf 1130534358286712852)) (node (lf 69823350956087) (lf 210015244697710) (lf 1080980466318344244) (lf 138000521101360)))) (node (node (node (node (lf 77978150488493595035746308) (lf 138002265931850) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 1613893) (lf 3244303) (lf 1117024657037197364)) (node (lf 46732801187861) (lf 101553901283135817486237712) (lf 3187075) (lf 1117018059967332410)) (node (lf 123708011454621) (lf 1843297) (lf 131948911951912) (lf 9150621013826612281444)) (node (lf 1450033) (lf 16175186096) (lf 1116987273641803820) (lf 1130507970409906202))) (node (node (lf 13221568645) (lf 7822338331541218279556) (lf 3309863) (lf 9371846809433940754486)) (node (lf 14563860617) (lf 9003002018649834291348) (lf 8043555121041219354652) (lf 900825485704495168)) (node (lf 1368103) (lf 7986864231) (lf 1026930672914726952) (lf 1130511267736879112)) (node (lf 11437512780695877238806) (lf 2040053) (lf 131948912001076) (lf 1130500274499485732))) (node (node (lf 352267) (lf 119310502109321) (lf 3195211) (lf 1116998268757737530)) (node (lf 85231410240267290920763402) (lf 136903762043093) (lf 918820090991296540) (lf 9150548940839411433544)) (node (lf 3288670217) (lf 6912811049) (lf 139646433312808) (lf 137998105182220)) (node (lf 532539) (lf 16577781975) (lf 954873077803057204) (lf 138001058709546))) (node (node (lf 1140957193) (lf 1495239061920104516) (lf 3408225) (lf 116555346772026)) (node (lf 990879889489084564) (lf 190221619183690) (lf 1035922479140667432) (lf 9150611993433217990732)) (node (lf 97318390243469) (lf 69826572574827) (lf 1116987273641410604) (lf 1130494776001740822)) (node (lf 140200686117047) (lf 3162371) (lf 1117010363385823284) (lf 16845832272)))) (node (node (node (node (lf 1335443) (lf 138004682096720) (lf 1335443) (lf 1335443)) (lf 55531042086981) (lf 3227925) (lf 918834384642457654)) (node (lf 117108525670533) (lf 6107603027) (lf 3383707) (lf 1144040757645852730)) (node (lf 11208532131) (lf 15101272225) (lf 112155286781992) (lf 9372026979807314968678)) (node (lf 11216124835161333661712) (lf 974931) (lf 100062672109620) (lf 137999044706330))) (node (node (lf 13221666949) (lf 98531217821735768226848774) (lf 3309867) (lf 1144014369366818870)) (node (lf 12416360585) (lf 1108004270019068054) (lf 900805692213329948) (lf 9371927879724791709760)) (node (lf 10847144904496058220550) (lf 61029808136231) (lf 963886874261880872) (lf 1130534357481406472)) (node (lf 105015642742935) (lf 8121147495) (lf 918839882200645684) (lf 1130514568150859812))) (node (node (lf 81000834017446539126980612) (lf 58829979639883) (lf 3342673) (lf 963880277192015930)) (node (lf 119857237680274) (lf 14564384969) (lf 1008892084880883740) (lf 9150593976835685220424)) (node (lf 10994520700901422022666) (lf 8121000009) (lf 1008900880973856812) (lf 1130488178797658132)) (node (lf 532533) (lf 136905708437720) (lf 109958276907060) (lf 1130514568553513002))) (node (node (lf 3288473609) (lf 990904631520952460) (lf 3441003) (lf 117654858416186)) (node (lf 2214846491) (lf 14832853197) (lf 1144008871808172072) (lf 8855446078252865290324)) (node (lf 96768634421388) (lf 69826438324327) (lf 8855337969871575646252) (lf 1130507970141470742)) (node (lf 4362592305) (lf 3285391) (lf 123152416636980) (lf 138001460625470)))) (node (node (node (lf 872488965) (lf 117111747322053) (lf 3293463) (lf 1080963973643714614)) (node (lf 84023517546408279781031942) (lf 14698569875) (lf 3539327) (lf 1117024657037197370)) (node (lf 55528894308389) (lf 15504023779) (lf 123151745237032) (lf 1130488177992351752)) (node (lf 131954281685164) (lf 2056437) (lf 112155286782004) (lf 1130496975696117792))) (node (node (lf 581639) (lf 48933703852103) (lf 3359031) (lf 954868679756480570)) (node (lf 14564139169) (lf 66526426882133) (lf 1008892084880834588) (lf 9372026958916594040896)) (node (lf 26940786663461) (lf 135255434215590) (lf 119853881704488) (lf 1130491476795719692)) (node (lf 9076653868811560468630) (lf 8523800663) (lf 1008911876090232884) (lf 138001058676774))) (node (node (lf 112711552966797) (lf 119860459299010) (lf 3473749) (lf 1035937872303685690)) (node (lf 18143888236557) (lf 14564368585) (lf 1116978477548388380) (lf 9150611991234194735176)) (node (lf 11544125602) (lf 8121098281) (lf 1116987273641361452) (lf 1130500273425743892)) (node (lf 368669) (lf 2089211) (lf 1117004865827602484) (lf 138001058758704))) (node (node (lf 5436219409) (lf 7449747535) (lf 3359091) (lf 1080983764853276730)) (node (lf 4228112411) (lf 14832803997) (lf 112155286732840) (lf 8855446079352376918102)) (node (lf 1958065) (lf 16175194343) (lf 9150503889449974857772) (lf 1130522263792844822)) (node (lf 106115288670369) (lf 3211529) (lf 1080989262411497524) (lf 138001863278660))))))
set_option maxRecDepth 524288 in
private def p14586 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x1ec03b87208b1f0e9c1d1838f067a163a389c0f901fa1e0a2c7c38706621c4a2c5c1630e81162601080428b0b1f1c19b88068b071e1c19b87928b0300cc0304287850e10aa2bfc36f0e0d15f63e3873309ea01dc413457b805201822bbc3df0d2e0dbc348455987c600a401580f287f30a0c1428806832710a421783f107f20ff42268193008d13de01e803f0f8913d608a813689e3013c0c187cc89df03a43d044ed81ee03e43c5811f0ee5128e0218001013106de0db806c837b06f413f8734887b01b4192c41b050f121420741bd81da1cd40368389036f104c0cb83f90879064e002823482e30134027878881db01fc03b8734806303b4018415587121fba096c3df02a614ac1bb8522824f0f7c27884f706ee13ba033c06702fa1fa2048c3250f51019e0488067031e060c0b840c9807a0f7c03684f3081e07d41fa81f3085606a409a4091830e06dc09680db08021e6c251806702da1f741f083df0fe203243d481fd00d21e0407e83eb01210326251806702de1fa40aa873702da1f743e5803d036e013c0b083df0192064c0f981f5024d055609680db080205543cd41b7825a036c200879b0946019c0b787e9030e1f2c0a2873702ab1fc405e80b70f5203743b3412d8946019c0b787e909da1cdc0aa812d028a15643e5412d89460a1c3d480e90f3605540d484ed0e6e00e4033816d0fba06f41f884190852022c3e581b70f0204b407e8098837b0554251806702de1fa4276873700ee00e414387a907560e8c1fe804309ea00843b380b5030e06f2074c0e90801055614387a907be05540f944f58072028c02180210ecd13b614387a9017a1fc2143c4a300ce05bc3f483e107be032403d81870f9600f414381a90fe206cc3c0812d013210641f88423020e12be187830a850f061c3e582870e6e00f4251806702de1fa403d80c902060f841ef81f307ee07d405681050f02108c09683f10832129604d83eb85620c32143c4a300ce05b43ee81870f9605bc3f4804f07be064c0f981f5050d064e251806702de1fa40a2816d0fba04540d483eb0325128e03384a182fa12360c1817288c3123c224443b89221032033c0670fe1109e1f88423020d105e082806d08c2108a200c3e101a90fde1ef81f305a305f4103406780ce060c3ee804f07c60f7c0c3817d0f961fa40b181670f721d4c019806101b60b440f981f503fa1ea41438737024a02dc00b856901dd0a1e0a2807b019200f40828423084a109c1f883f507ee102c200843b00da01240cc8287102d0b460c187dd00ce05f43f481630f72059c3a9803300c2061c3e58115035206cc168878087d700f409a842907e20ff403b80c907d6000402142d18066049400b85690f3603f404382d107d602dc39b43eb807a051404c8135083a11ec21642d18f36021c07e803d07c61d9c07780bd0e6e00840a2807704cb02640218419091e0ff2033c06704ca061c0be87cb0fd204fc00987b882ab07f43f84091812204b604080871069024601d83df03e606a40c3809f0f96107c08a813507f210ba033c09109e213ac0c187dd02aa0994168831b0942128c1f084ed07be13dc03383ab0746078409681f30352061c0be87cb037a1fa409a842b07ea103c1f5806d00f601dc3d48409817a1cda1f5c25707d60d9c1a7c499092611d2096c7f103ea1284251806703f61fa4093c34f102d024627583e109da0f8c08f879b0196024425280ef024e05f40538206825310bc03683f90825049e1ef848d03e5047e1f084f480cf03243d480670f3603f43c0809180d21fc2009c127002604b2034c3df036607f40f9406781921ea4033806504ca0b441f080d501b2039c06d80e90022005c04087670ea6009c029840907ea105c03481290f72047c04840c987c203dc07c879b09ea1e02045c115026901a603483e107be061c0be81830f961fa43ee8115061a0c2c15880c903e606a409a842d07ee1074257879b01b20204045809d0f0112be07e8193891a1e02064c06700ca0f840fa857703261e6c21c80f707e21ea4218810f02ae033406484ae8aef0f8406a80d9021e022c3d480f90f0113d604580d889e7064c036843908c3123c205434f80fe064c21c83f1081601b413e880c864b01f440b403180620182132c265074e0e8c0c3817d0f961fa40a384f5071e0cf4279834909dd0996230826507460e7c0e183d884cb0e9c1cf8325069e15fc2bb838d04c915de1cf83a7064a0e8c1a4833b0af509961f085770b1a160c110821904ca15f22bdc3e10aea16242c08221043209942bd457f86ba0d8c1c684f2869f0e9c1cf8325074615fc2bc84f5069e162c2ac833c8aff0f842c2858f044208642bf48358ad21e6a2bfc57f04cb099412a88128ad30f8406c455983621fc2246c1b30fe111861ef81f3038a1fc2153c37d07d9087e1d9821f05fa0a9a1fdc46107aa0fec24642d18ad207442ac429b87660a6c16882ff012a0aa2419c29705491206240839a88bb122c22e4465892e1192418c3af07ad118e24b8462905f0ec4192482d857a20ae14a82a290531a4c1a68526904f0654214848f087120961ef83e490470e340bf8392852309ec14843dd875e0f72410c3df0d39207e224881d891e114a40dc30107c9125624b84948dff0cfc37bc18906751bce37986f7057e1bfa379c2c305921bca40cc29905dd) (ReplayFast.packedGroup 6 0x23e0478757014a02c438f40a58eb202940a7878a816302dc3c640a5811e1d5c1d183a9016202e405980a501770adc05ac3e307c20f7c18c830881631c7c058808f0eae02ec3c640b18f32093401c808f0eae00b40d48759029a05243c687850f0e00d408b81b5024a1da405a816102de05ac38987830e7a1e240b88075003e01141fe848f083210c404c800902b1023e01687590f1a070404780ab017a1c7c0588637029e05ec3c540b1836205f405f408f811e1e2c1f1808d01de1e3401681c101620374098878501ee05ec016878d03821d643c38637028202b438f40f7811e0442058c4e3039e136a047c3e3011a03bc04784c303a2136a047c78307c60234016878d03821d641cf83a901620aa404781f90f1e06c40a38786811f023c2e240b1811a03743c1807b005a1e340e181c103521d6405880c10ed203dc38f803b06ea00840a5814508321e143c3848f006606c408b83fd08721e3c092804503f205840cb835d0d75023e04786b4826305bc2c0411182fa1e2a05fc787028a1e2a051c011005203d406b402d8146063c051802d07be07a441f40a3805a189c35e81e1017e04c43b48111014e028c1014111817e04c43b4802d0c4e1af41f1839f07c20e8c1ef83a90eae04443438309056a0aa43cc87970cde0c4416487830d3602ac1ed411187c60e7c1d481110cde0b74154411187c6044407784db011e16b2098c3e101aa038c30e882107820f8c1cf83a902620aa409f82990d3504fe1f083df059e0b6c1844131823e02fc01686270d7a07843ac83e30cde04c441e85ad0216071410280f50d3604fc15c82c906321a1a09fc77f01821c740a0876d02de076c2b541318cde16b405f861d10420f0401686270d7a06840d7883d087e071424b869b090e07f41ea40bf8c3a20841e083e10cfa00b431386bd03c204c409f81c50d3602fc20082990cde0a5c0fe81f307a90a661f0867d07c60e7c1d482a905360ae433b83d5053207ce244844105e102fe01686270d7a0784098861d027e02fc10281ab02f61e1a05fc1c50d360f8c1cf83e10752042c08880bf01aa1a1c15481f30f3104fe1f0878d093e080a098c02d0c4e1af41f081310d3607142c6878c826300b430e88210782189c35e813f03fa04c433741fd85720f8c164868702220c6209fc08d07c219f41ea84890926116c09888330cdd04c604a85ad03ba136a016c759005a04c43c783e101c603541f1839f075204fc3fc82a90cde07f434383f7821a0c620fec39f07460b241eb869a827f0f841ef830b05ce0b9434d83630cc104c63ac818702fa07f409887bf0fbe04fc3d841fd805a18743ac817d0316061c1d383a300d204cc0fdc33d0d2107ce164866e835b0f7c0fd81f2805b00b40c7c1d10b2d00b60e78447035a00b43f5813187ee1e340be856901d2005c008848d024900b60d68841039e1d640c781fd03f6060c0c3818b00d2019c098802d023e15a400b8011010204940b084350b1e1e8221ac069007a0f841ef81470ee613c427687cd02b210d40dbc48508361292016c06707c61e0c3c5878900f6051438f854f005a06dc05b816102ce03bc030873c831f06b43c7818f0fc207fc233c3e101b203541f18017002202242338124831f0f840c78205093f042c06a446782de03d2034c0690f7906b60e781ad088f07442e244418926119a0d6c8410782068c3ac8441035a051c0a187b10f6607ec3d7444187821104223849f07d121061ef883f83a218323bbc78f023e1dda41ec775023e1e3241ac49308b51d6629281d10a19189e0fa86270eb220822c8c3890d3115c61ef856b0b2207942b846bd8c4e192a31bc7870f1e0eac1d18769037e06ac30e862787be189c0f181e90d79189e1ef863703ca189a3acc1e70c391d4e1df83e88e7f057c39cc0170ad1163604480d881c30f8407040eb87c2007c01087490ec2038604480eb01ad037e06f80e08b171e241b2879481bf061c06f81470f7d049e0a587aa81c702242b440e189d6074427440df831e049c0c5806881bb038406f873901ba1cf206fc0e301be1d5a070c7590f06038439f41278316049a2c4c7a501f21dea2a7c0bd015a03da21dc56b03a2156a07bc7130ed203dc3b543f58f3e03dc07c8789023e1dc2093c147024d0dd604c808701061d5a093c067025e0e9c1d18341024d06de01e804f036e0dbc1ba815900da10ec21941b7809e00f40db819706f610e40ac848f086105a60b4858b0e890fc6142812d84fe2022064c03d00da103c1fa842b08160fc421c83df022a13d404580c9065a06a409681f30a9e07d41b98198882f01dc0388718836704fc0a2872282d305a40b387ac81fb00f40a2858880d3019c0c383df106e20d441e80fd023e06cc034878703e61e740fa80f7015a029c392875b0072037420b40fd830e20f441a806707c21dbc3a980f901fa1e743c3856901d2060c00c848d0e860e443e487bb04ce059c1c487c706ca163241ec04f03061eea41ac07b106a1e723a9c1870ede1d4c01d8067106e0f7c036840b081e0fc41fa8423083620f43ce81fd03e606a404c483d8ea600ec1f083df0132026c0d482b103e607d4084883b861e0c2241cc0db020920de13f87c8864b00ec0368325013d20d603b8827817a1c923a9c081010e1d4a3dcc3e107be0faa3d4c07f00d91d4e2b487868e83)) (q (ReplayFast.packedGroup 6 0xe141ef869d06e6008a123c5490a9a0ddc2a941a9881e1214225840b091e114c121803907c20f7c105843104660cdc15887bd06120e2412c415b866e12243de40238aee1a4a005c00b00f22024005807500de01e43a780770fce04b40e6804107c20e9c1d183df061605ec0bf8023102e0d0413187a70f9209c418b8337014e094432f402382fe203c40b8365004504b60bc87d8810f1084219815a80470e9c1d184870f91002e01181cd001606a4043812d1012059613f8189101904b61f08267041a1ff402687c5025a05fc3f18809028a04540128039048e0592043c1a90016008c142827d102e06241f08267041a08240bf8086814f091411e8802810f013401c87c90fce1ffc08a8145004a08f402383fd091e0fbc0078085010e1d943be80a70fdd06a61f083df00160c2c187830d0562099c106820904c609a407f804d007201b4205840f091e1214229844b03521ff44048247051906a601c81a9046608f43ff400b8016127c403800b093e12820aec1f90c95002e01180ff009a00e4036840d09221084219800b02ba056c403415d801620340c4880707c20f7c185830f0046013407f803900da103424884330816123c22981cd0f8a04540ae8255101a06341c18385052220220c6c03903190bc607f804d0649063619684348017008c02680ff007201b42078485089610342488433084207341f083df031a056c18682b1001a002c119400d8486203a005c43308420134005800d019e077c0ab4259861e0a4a0adc1cd01fe01340ad418d831a09640c4881284b3008c02680ff007201b4207848508961034248843308420f841ef824d03120c3415884f1046506361788023009a03fc01c806d081e1214215840d092210cc0e683df031a1f1c3f28115028a057427a831d06ce0ce423a849309320f9c295418d8046013407f803900da103c242844b081a124421984210816123c21c815103c20f841ef824d04b20c34185818d056208cc11c8245065a0e0c1c287c90fce20540a28317032e1e9a178c2f102fe204a178c023009a03fc01c806d081e1214225840d092210cc210824d04b205fc40b425980720f841ef8243094506a601c83e107be090c11981a90519008e07f804d05e2008c1fc818504b204b21fcc7d504fa1f62011c3e107be0c341588267041a082401c83f9030206140bc806d0816103c247848507fa112c21d84ed00461f12276c039046608e411e83370f850fe61f083df06160c3c133820d0412098c13487d50fa615c411e8449091e114c14687d885e30bc41fc80ff009a00e4036840f090a112c27681810fae1f540c0820b0ae300e41f083df061a0ac411982430fb113b617884ed02f215c407f804d0f8a00e403680238816123c21c83fd0fc605142c0816102be046401187b48b0306541c488088ae3013407f803900da103c242842b0816123c1fe85710f8e16143f28145026e000c0214571809a00e4036840f090a112c1f083df0416153c18682b10466090c3e4454f841600e4036840f090a112c1f083df066e0fac11c44ed809a03fc01c806d081e121422587d70f761f5419b84310fb10bc6178881305b603fc026803900da103c242844b101a082c27684f18486205a276c03907c20f7c251c3eb04650bc625182f089c705140c7c1ab031d128e24f8807094309ec404449f850209f440742f181fe013401c806d081e121422582f1030a1f52178c3e107be0c34158803905e2082c119824306e90c9604381ab064912261ef838907221a841bb8698890f0d0422dc3370d21111e03b80790fee05f43f3406980d21efa21fc0670ff510ee01c87cb101a1fa44028145004a08f402340c9828a032221ac149025110c613d80390416090c11a43d580ee01bc3a34165808e0ff4247843102ca055a1e0c00100890dd60c287d885e306143eb412d825a203216dc27b102d0a661348262850f0294132c58b0f35096e1b2825a84b30a1413e881682b70d940ae815b0012077c067424d839a002c00680d104b205720fec3f9101a0a0440941fb82e21e2408a812883e70cdc3e44129825204da0f6c3a7074607ea0e1c27b0ef905661f083df02b2078c0f38682836b0f841ef86250d6e07a43214023807205040118042836307340f641af8292063a0d4c2b11075007e00f80210e8603843ad419783f206620c7c039031e11b421781350012000c132418f8072100c20f84a282d70a1c09c415987c20f7c31a81e50c3105363f081ab0ee5052e313864a81ab046406a413f889608ca08ec11902e5046e0e884cc822f1244206806c81ef1f340e687e081ab05ac0af40bf83a21a32058c29705450296016808f016202fc02080a503820352071c1cf0d5d035606a81d7039e16b206ac4470c9502fe08f83ab074603a425081bf030205ec0b940b18162023c0168759008202fc06a80a50382038c39f87ad023e0eac1d181bf0f6615c40bd81650f5d0356047811f016202fc39f8759005a0f841d583a301aa03a43d8810b01c606fc3d9857102d205ec3d740e382fa06c43d781450f5502fe04780bf0e72049205fc3e100220362058c08f005a010405f80b1014a0704059c0b30b5902fe3ac80bf023a030e0e985ac817f023c08d80e9087602e60bb817902e902ce0e785c4816300b40478041014a07040e881d70c95029608f80e30185) (q (ReplayFast.packedGroup 6 0xd943dd87710356026420e847b082201b403a806f0f3e03a43a241a980021e4a06ac17f000200e41f083df061a0ac406a8267003208242b4879b0f0e160c1428239089a11b42178179000200e43c4814909e903561f083df061a0ac4185817f07460ea406a811f02830b5415b40d583fa000401c879b0f0e1e540b283370416035411c8785089a044c0a0846d085e04da0b2c001050d054601c878101a21f2a09ac1010f021dec096c3650ee103460d5809880f31f7419b87ba80d3000403a806f00f21e9c3a780e90f2d0026119846107f90006000807700f21f9c0be800880171f0421f83e1074e0e8c1a087f3066e1c0a004c00b000201dc03c800907c20e9c1d183df0fce1fdc40b812d039a19f434183770cf605ec1a04009800201e403b817f0fcd00160ac81b48003001400580d1000201a4033818700120f841d383a307be150429f8377068214f2034c18b000300043fb8069026a0004002800b039a0f7c1f086830cfa0e4412f881680d301a40c080010fb104d60c4806980d200044044069800201a4002800b07460e9c1a083e107be1f241c88817066e06a43824069826a0344000800b07c21f2403487f6826b00041ba40d1800200143f3404987fa0122000c005000209f413f880d02ca062c3f1827f04fa203400583e10f8a1fcc0a2818504b20fe2034c14504b100260a28068800304d400280010012061c12380668013002409a80d10fe606040028001072204d400583e1101a1f541c481cd0cfd0346004800500020e4409a800b074e0e8c406834102a1002600281350fc500060c58189026a07cc09a87f3000a0e4c0268039026a01b420684910842002c1ef8383000207340688009031a1f12000c135049206141258000849300143f1419187260e0a09ac00500160f841d383a307be04d41c88191030e019c1a0815104b61ef419b81a98afe1c0a0c8c005026a0e44121800b00720f841ef81a903020a340c880ff087e0c34185838902a20ac41878290832304d40d48181001600141c8828d0486013401c83e100da102c206848f0922114c2278191087e1f441c48249051e0a643fa4191826a06a40c0804d007201b4206849108661084205848f08a60ff4005800507220a34121824d039a0642126c3e107be1f741c484af052506a600281350722002c0268039074e0e8c1a081a900da03fc21f81510fc106a61f083df081e121422583eb035105461c4825a826b062c002818907c20f7c09a80ff061a0c2c158830f067104d6121804d007204d4036840b081a123c24883fd0842054412681cd0f820514024424d8016013401c824c82a3013401c800500da103424884210816123c1fe8151001603dc1264135864a090c0c28001809a00e4036840f090a10ac20684910842102c247843907fa002c1ef87bb0fa2051411b8047065a0004001838301a204d41c281e303310c9600281850f990646005804d00720f84068867f00020024023819102ad0a361f083df01ee1fa433e868304bf0dbc33f425b87c20f7c385870906ee1c1212cc1cd0a3900160bd80048493082c12d41f381fe1fca002c17d000905ae0b5806c800b00143fb800503e605fc4048285102d07ce00280ff009a00e40bf806d081e1214225881703e62022002c249000a1f0400583e107be0c34185817f05620c3c21f87f307c20e9c1d183df048606a419b834108921c1c381848f06de114c1494005800a092613e827f02fe2032002c3e107be0c34158817f009a03fc01c806d081e121422581a9081a124422784330842102c247845307fa0c2c18787c5101a0bc43bc82b5101609241468269000a098c403400580160134002825b02f21f520d4c039048606a2126c3c101a108de01c806d0816123c1fe8047000604a2002c0ff009a00e4002824d008e1f540a080d50f6906a611982370412082c13885851025056e0bc87d08017002c22381a902b620220d4c1a9030e09620d4c15b001606a421f825902fa091e1c883a707460f7c3e287e3068205141c4824684b3056c00587f28353002c0ad818b0fe5056e005815b0352061c3fb41a982b60964005804d007206a421f828503e6112c242840f00da03341d183a706821f241c88337004506a60ad800b03161fda0adc25907c20f7c185830f061a0ac4005804d007209f4121815b031210fc0c387e107120a4c22a8457090a11142258415046e01b4066848882b7090c13e825907c20f7c185830f061a0ac4005804d00720ce421f815b019a01b40d4825e82b70e8c1d3834102b60c9219cc24304fa00e40c581850fa21f043f08115028a0ce41198209041609c43fa433987be1124226848f08da114c2178293026e0e14196838284b305ec12c4291865a0a4212cc00b04b205f43fb41f3850a0f841ef830d056200e40f98209041609c42c2800d046d09c61f0826683e70a141f083df061a0ac401c81f304710966005817f087e096419b817d0f81096601c83e107be0c34158830b061e002c0bf843f048609c412f828507460e9c1a0804d04b20c961428577052308dc40f829284bf0a141f0840b081e123c242845308960a34119823704d2082412f858484e3090c005817f087e0a141d183a706820f841ef830b061e0c34158804d0072082c11984490896123c2428453081e0a4c146825504a20966066806c84a3) (ReplayFast.packedGroup 6 0x7340fe84f7004a00e43e587c900221e7201cc1ab0ef21e0404f833703d900961d183a70682187430d83650f960ccc406400d82fe008c1d583a3000606fc3e887bb0ee206ac1d383a30faa0d0403c81cb0c35000e001817f0046003405483e307c20f7c185830d056a0c62011c265011d004603e8117010d003600083a707461c9439687330e6e07341b2834108b61cc2004c80f00fa1e92003c7f700fa1e8a001c0010e4e02a40bf81710f3e1f5c3ee82830f7600f4001806d00fa1f62001c7dd05061eec01e80010e4e103c242844b0faa082c03c87d9046a08fc05787da8003000c0c383e10012003c0018001000e060c3c44007800e00043c58787028a1e4c006806b00ca000c01c802500ce160c27a819304861e5a004c00303060f8400480d90022005c08f800700060004052802500ce012401180e9091a037c09281688047003400080a507ea0d942c4400d800601a40c3802307c2003c01180070006000401c87870f261e2c0a2800d00ce0a1419b818303f5008e00181870006008c020817d00e9010603b800300020442011c0030306008c00380030002029401c804107be00940338049050a0a0c41b837906e20dec3ea81450a56054c2be40258316000a011c0030306008c02780510fad008e00080a5000e000c004818303160124033803900da102c24783fd036a0d9406487c6804309ec3cb40098006060c0c58164800f05f4001c00107c2000c3c780d90032056c0008003014a001c3e081810fa20d940c4843e800f014400080030eee1e3c1f080d901121d8420080db013a01d407587e101fa0ffc2488407000e03e43d187f701d21d241368054800f027400187e100021ddc3c783e101b202243b0807501fa0ff42478419010200e41ef84a480070274000803907c20f7c001800703020624004806500d60c34138826301160ac4104820d04d2047c15a878b0f261e6c05382330f2e112440e802080130f84000813b07c2003c004402184860e241474009800200e41f083df0f1605c43cd8077050a01b42078485089609c4104820d0f2208f4251400787c2000c04e800100720f7c003806500d60c34138808b05620824106811f056a1e443c587930f0e029c01281450012011a003c09d0002001c3f187930f8a01dc08f818e800f027400183e1000e003e06c801904cd001e006800100721e6c3c587870b060a1403b814504e208343c8823d046e064c0038136801b000401c818504e2006410685690f221e2c3c987870f12009411e8077028a011c1fe848f08520ccc27a40038002029400780030302059408f8135001a201c0078003030205941f080d90112027403a8001014a0124006803900a2008400f806c80430004052818100420d943ea40218816123c1fe80390ece00840a78042800700340d4811f000604043bc4003813a00340d48075023e000c0f987e28007003c04e800d0352047c1d583a3037e008c001801f85060b6a001c73f02c201441f080d90102100406d8075023e00e4036840b081e123c242840507fa106c0a880450006007c0298743008605b4093400380a200e4036840f090a10ac205848f087210140b08001014a05140ca84f306da0564094813904aa000c08981ab00ae1db40b6873a808b00e43b980d10f79008e1f080d90102047c0378148801b003c04e8001014a008c0c08165023e01d409a816507c2036404481fd007203543eb8763009e0084036840b091e0ff4006804481ab0f8406c8081023e0004052803907be014404f806d036e103a04fc12d0f0101263f287cd06ca1fa2011c09d001e008c1f083a3023e0f7c1d4814080470e8c1d3834103fa00041ef879b0f161e543c3833700920e443cb8023071207ac38b404980a200043c580770a9d003e0c4800f0352047c045809d001e06a408f807507c203640448185010200e41ef830d056201243dd876f0f8e013c04d8419083a123c23d83fd08220354036404987be02740c883e107be0c34158809d001e06a408f807501b202240c2808100720cb40a68145009213d40278115085e06342368403083e03543bd81ab013d035604e827b01a9053604e814d035e1dca0c7c4e30ef101260c78770801f0624024811f0116027403a8185001e1f940f9c7c709c61dea045c3e107460f7c1d4810101f61dac186830b062e0ada03ac07500ee13bc1ea400f84160a0402883e101b2020408f803900da102c206840f091e124424283fd07e6106c21581b5001e1dbc3dc809a801f0f8406c80890102047c01c8115001e00843af8755028a06ac04541b587c2036404487cd0eba03f43dd4141861a0504185404980021e540c4820b05020274000878b00ee0f841d583a307be1e1c0a2830d061601243cc82b505a60c5c3b481bf0f2e08143c181ab048607e4310404987c20f7c18682b1007209141198449091e012206ac0690f921d9407e87e6813b000405283e102fe02743c7843f01b2006406a836502b7099c3fa40d582b602760bd800107c2035404e813b84ce1e4c00c80d8813b03540bf8001014a00e41f083df0352047c06c808102f20c341588149036a0d943e3877b022a06ac04e841d08f610b4198813a836b047c3eb8771020201ba0a4c0390f021f743e581010356054420e847b085a0524045406f87c20364040811f0002029401c80510506)))) (q (q (ReplayFast.packedGroup 6 0xe2006c051000e000c08f802303860032011c03f0ef1008608f80010e521d0438e8721020207e4010871b0106000408f871d00760f841ef840101b604140db842480430004393872901c21c640b9816703921582002c0070006047c0638001000a1ddc39687f50fc2030420087f90f4603e4010800981b61fdc03d805100ca0c44213840a800b000c08f8021000e000400287330f8e1f942c487a50ef602dc0d5807b03f21d8c00480c108322044247842302120c4440740058006001c08f83ab074606fc102800501820e7c011403980a2010c03687e700f61e9a006c11f0ed61dcc07d807b03f201b4205848f0846041406d8400800b0014063802d04ae014408f802100020f8439287290e821c7439081ab020207e4036840b081e123c24284230836002438d80891072035a004c0830131001e0bd81790006001c08f83ab074606fc000803907c20364040840101d2031c016811f0012042c012817f00420f8c13a800d0fae204c3bd880f0e9a013c080809904fe01cc21e402f805e0012012c0250ee90046000872a801307fc05e800500020f8c39287330e3a06ac12a82750021001e00180090fea01443d180c70eee03e408f80210fee001c13d806d0816123c21187eb01f2000439680b701821d843fc831101ca041a018c0310009002e3e783650fe100260bc8003023e0eac1d181bf02fe031c016800b040601041c68008805700ac01e4009823e067c0ba80e1001101061c683e10b1a011201ec3e307c2028a006c005013e095401e801080170034063802d08ce02dc08f8009804201043e385890fae002440987b7022a013c1f88331001501060108051013e007c080804706ca1d9c04880830081011e08087bb0f3e1f743ec87ad035601f4198814302d501161f1819f02de03d420040418042014404f801f00da103c242841b013200f60d587bb06ca1f2a018c2550eea0094008402f84aa0042012c1ab0f7d0046008862280470f5c0e34021807600f43b7400d818e00b4000873302fe1cdc1b281790e4d000e006800303020624011400d80421fac010804900190086017800d00060eac1d18031004202f405481bb031200943f84021801a00c401080468063008400181810312000439487330e6e0e440374025804a1fb2017c003001a00040c08727017a1f3a006c02f0fea000c0c087d10042062421f83650fc2000439683e307c20e443fb83890d321c2406587eb001a139a017c021040a000c0c083df005e1f943d287d703f20734328864b0312019c409402f8006008410280310302010402281cd005e0604102804507c60f841d183df0752012c026831906120adc05680a1004a1fc2026c3e107be0b9416b8308808b0e443e687dd0f3e1f640fc838903961932017c3e307c200ac0148559005e037413b84d509b6095426740418312000a018c18100021ca40c48060804305ec001c00300621e3400080bd0e3d000e018879500061e2c3c1878f0f0e0084028804107161e5a020c07b01f600f4036840b091e10e40a38196806300c402080448093000405e872c80630004022805500ae000c022839107560e8c024806900d600c40dc81f702aa0f7c32686bf03d218a2018c0450002209c02680ff0006015c022839100d20a0c018806b00e202f41ef800107560e8c39a8389015606fc38e81ab0c3e079431c406b80d61f7a008c3df002207943184025839a0092034c0690fe1012607f804d03ea08040348283009201ac038c0bd00021c940768735007a01b41c481bd08160584247815f087204640d98198809308040348391009202f4037c0010e4e1cd40e683650b2101261c883a70746012407b869906820942035c001017a1ca2034c0010811019e1b783910c99018600087370e4e1c841b281cd02b9015602a873280af061400080310e66011402ac0bd0fd9011e05e82008063000c0188047008a02f43df4047800600c407f804d07c20f7c01e804506160c5c0238055039a0454030816100ae055c05e843708da104c3f7806584f61ea2030c10d0af5015e05e87de80ab0f841ef830d056203fc02687cd0fb21f6c03f8054808f0f841ef830d05620c2c18b803d07c605cc13a8057039a011c3f3874f02ce15ac2b282550ac5011e01e80ff009a09ec03087470ea201fc036840f090a011c3a5406184f60734039826d05e2158c0b380a90ee5015e1f083df061a0ac407f804d0f9a1d143ec87db00e2015613d806d081e1f542428047841608fc09f404587c60f841ef830b061a0b5418c404384f601b403f807d0f4100c607f804d00021c9439a87270e5200f403f827b039a0454036840d0822124423d84210866110c0ab816102ce058c38c87230066010c018871b00c2021406d80ce808703fc00083e307c20f7c39081f906160c340d8831903560ad438e4041800200e639680bd0fd500961b2814a80230f8430e861904aa185a006c0b701dd002e0a18128800705e41d383a3000605fc01180ff0fea1f043e8843f06ca0d043f9800b066e033434840038746000c00083a9001a1cb43f580c1017a02ea006c3a302fe0e9c1a0800d00460eac00181bf039a00443e3877b102616140d5861a802300340bf802307560e8c00181bf02e20734008802507460e9c1a080390f960d9431387bf03fe192a01cc1ab0ef21e0404f845a8023) (q (ReplayFast.packedGroup 6 0x1ba2064c37306de1b82063c0c50dbe0d7c29740c586c20d742a340238c0207443474005800a008a060c05f04f102f617a83e481770f0c01540b7878620c2057c3e900ca1272056c2f907c902ae18f833e80870f3402140a983ae16ba053c0f10b1a01b2051c05108d1014e0298399072e0d9c1a783e680a7014c17740a1863e20ba04fc219044e0072013c2e1004d011e1e58046813b0f14015409b860209d2047c25505dd021616783c71061020618d815304aa0da2031c3c705b2009a029c053093a11a4028836f06ce0e541f340558602017c07a404180820126024851106aa1802024c35f06a21422020c60f0a1e0d642ff4031810207540e880310082029404384be808307440ea81cf073a0e8c25a80830b7d00c61e183c9009202040e781d503a2023c1e383c5073a0e8c1d280310b7612d42ca81e90ea6126424e8835088201541f282ff06020be42dc85b7013a16f2018c1d303a207540e28031010a12aa018c1c5039e07540e8808f010e130425d84b103d21d4c24e8055013e081c100810301360c5425c82b90582060c0188041096e0bf4031409f833a13141a584a6811f172c04384c881030f0c04780a103ba027c040808709c102861e1808f014a16cc04085a6813f023c0ee8087014a135a044c2e70115020604781c5010207740ed8089010a12b2044c08103ba023c0e283c7010e134c0cd82070402040c0f0809b014d020604781c5078a012404483c7074a168c040809f0966077c2aa80a301420802051c4b303be15540f08753093a0154050820702060c5404d82b9058216840c1859d0062087c031c173044a018a050c19d0b5e0d2c27c409f8216080c0f087530932127441a844100aa0282040c39d0101023e1e483c707860e741d180a3011e07640eb84b30b46164c0f3809f0b4e1d4c24c849d106a110402a83e501430bfc18082f90b42167c04e85a4813f023c0eb81d9013e12ca047c3c30146166c050808f0c8902860ee84cb078e19041e28089076a0e741d180a907ce126424e88350882015405083e481530ddc32540a185fe0c0417c863f0c7a190c04ec29505760a8c40c826b0625023e047859a8123024422c849507cd023e0ee809f0995020e17d83e480930f0c050809d014602341e483c7073a0e8c02485a30b26166c0f381d9096602541f285a105f6023c2d340498786028404e80a3010602341e483c7076a0e741d181dd03ae132c3098641012a068431f83e5052a0bec32280910576116424a846300920f9c19a82b2814719440eb85b2813b071404281c5014202341e383c30146077426984e1014a135c04e80a7814e1342052c1c50149028e0e280a1011a0f1c1e185b30b46028c2d0809d014a169a051c1c5014d028605081c50146029e17083dc814702840e281d103aa02341e483c70786028c26484bb096212e40f4808f097e029617383dc8147021c050c1d103aa073c04683c9078e0f0c2ca84b50b9616ec0f480950b72023c2df809f85ce0bec1fb409d811e0aec04881e1106a080c23781030629024614a82bb0549023e14a808e81070f14048808281370aec3a983150133015424e409183a207540e785c3010e1302042c10b0109023e15d8753054a117424d4083878a16ac0ee81d709b219240e28083078a0f1c33a83c30d2e02341da810b012a080c33681e1052a0a9422c849507d1020e1e282b9010616ac34281dd03ae1364324808b82160bec18c40898b5607740eb84d90c92021e08581c5010b0b441014083810a1a5416482c30cda19d414d8082810b0ae41e38675057619b40428095010502161d2804105fe020e2d581dd09b102061d183e480ff0714013407d845a0054118407b853a00ba03cc46f062501de191801c80eb0bdc039c3b107c901c60ce839280df06741c8406d85f603d2035c2ff07c901a61d783e480cf1194177406580aa0c4a030c28904dd015e245848080ab11cc238405388e611aa028c47d08f1013e23e84508093125c024404d89060e6a024c47f0735011e1ef82a6808b0ec4193404387be0fb2020c3b3055100fe1f082f2807b0ec4195403b87620ca201cc3b3055d00c61d982aa805f0ecc156402b875e0f62013c3af07b5001612980048003000439b402580021cd2011c0010e6500860008730803f0004397401780021ca2006c0010e4d002e00087248013000438c400780021cb2002c17d000700143f68003000a1faa001c003023e001406383ab074606ec01680070302062400540078006031c1d583a3023e00140dd802d000e080400480e907c6009413a802e801300143f58003000e00140088009018e0eac1d1811f037600b410080310ad20e9c1d180170dee04f2004c0030056001408f83e307c2036404480c50096093c1394005800e000c0008005017a1ccc39680510802039c06d80e9023e0004394871d082e1c6438d803b0202009c0048053080e124420680650e690026000816102ce1cfc39340058002001439680c10ff2000c06387770f46001c3f087f501f200ec0048400800b001c0018001000a1ccc3f287a5016e01ec0fc80c1023e1dec3b1808300761e942c4840101b604142128485083600e404d4005800e00140c08205000600840608003000e0034080803b07c20364040801f0072008c04d4039856202d200fc189003d008e20e847b0822) (ReplayFast.packedGroup 6 0xd640ad406f816201bc03880b306b20d3408985fc816702cc0e881db09d502ce27c81d309d1002600280088163057c03740a38a6e0b0c29c406f80de0f4c020835906a205a2040c2e5011501be03780bf0bfd01be1af83d30a420744020406980be0c04078406780ce188403381630c75019e05981e3027e18ba021c043019901460e8851480870f7c0358043010101362ea81dd09c9010e021804d05f201a2026c04d00a2019c037808180a20132037c043060e010c026830301aa0bac17c807d104a20040e88164809b060432e81110cc9010e021806700a2010c026806787be015e0a8881a80a30744081404d899a07742ce404780be05d2021c043017605dc0b880430236011c0be80b101c5011e32c80b10cc1010e0a780b700ce037c02181f1008d010e02680430daa0d143694043809a010c36583450d91010e14b80510dce1b8c18d80a306d60cbc021806f0c5a15e40d180570101028e18d80a280a30d641a28530809b1b4436386db009a1b641be8128809b095414b86df063a0edc051836b008618ac0d1804d00a20da40a9811e8253074c08fc06f0ae5037e03380b701be047c0e786b1068a1ab206fc16d00cf197432a86590cca085c14b866104aa04f403340b7829e060c06f80c50252062c058817f030502c612a8217052e02dc15c80678162019c22c418b830606160e88026825304a40c1c65d0cc60d5428a41818176033a09ec655027a0afc182865682ff07442e7406987be01a20bbc1770ca505f60e786a882e305c432a4177839e1a920b8c1cf0d4d05b60e786aa829f194c0e885cc825307442e941258d96049436f411186b2145203dc2f500f5031e02f8176818b031409480c70dba0d8c2a240c5818a1bac0a78550818b031406383550a6903fe1a680fe820f0d7c0ad40ff8d26074430240dd857e0b2429d40d7863a0db405140c383aa074426340b3827e199a04fc149013d025634581cf0d7101fe06b81d103ba1372004c48d001101961ef83a3074e0cfc1c140278166009c0b6860a804f03742f680270c1a030c30480650129009e0b885dd022217dc0618609051203fc0b6860b078603742f6831308de20d4013807f0bca0ba408385d681ff05b430583c301fd05c60b6860b075e0f7c0b8881b0985037606e816d818605b20b9c3df00d5004e0ce801302810376031860a813b0f1406e81890155025604a85d680cb04442fb828b038a019424e80e1013a180a032c1110bee0b0403240c380e2030a0b7c31f0dee02aa088c17d0c16208c304817302fa182c4118609022205ba0bec82302d905ce1e2850d0696180a0b7c16f0bad05c60ea85ac82df0d84286416d8c120d7c28640c38186156a0b5c2f704ba086c13b40278786009a08ec1d10add004e009811d025505a60e88526826b04d430741678cc607442ec41658ba6173410b85ce82c7078c0f486b282c3074c2d3415f86fe0e320aec52d03ae14220adc50b03a2148a09fc1e7027d056635681d70ba9028e12a80a305dd039e073882a82a3208c1d883a1073a0ebc37f815082af181c0e8869482ab06240bd838e80d70ecc03540bd87660f8405e415182aa05442a385510686152a0aac15502ae15141a4854282af0d141a8854882ab0d341ac835f0e1905460a8871106961c3a0a8c34706aa1c520a7c35b0e2105360e8856c81b30f8417c806880c30aec03080d91055052e11180a080db043c03641498646048402240df83a21742004c0170012060c06f816700190516106801c827b04f432d82cb0cd504f6164813c8277076c09d41438be207443404141833a05da056c3b1015900fe17c803e815b0f84056403f853e034c130803e82730f4409c83ac827f079430a413d859a195209cc1a5027104ee0e885668273069c00e412d825a073c0eb84f8825b04b427d41378cca07442ed40f981f217a207bc0f703ae073c2d840f781ee172209ac1d10d3d04b60e8851282530d5c1ac83510a65049e14b82950df9049610b82150d81047e1be838c8147028c1b3411b8ba6075c355411984aa09ba05dc1c5017502561748094813f027c4174107842220b206dc189020d0366027845e80b70c0402d80d881ab046c06a80db0231046e092811f0235049637886f9058a1b1208fc2bf05961b3208dc6d7057a1c0208cc6f505821b2a08bc11706ba0d7c27e41178a1e0d8c2ec411586be0d34302407984aa01e2029c25500a502560e283dc80f301e440c403985fe025416f8038805f0bfc017411383b6161a072c3c501c901de01e8045045201da088c2e31061042610b882a820f0f3c19d410583160e42066c0cd03ba046a081c1d5096d033e06781d703a218ea080c1d10c99029e08780a680f3110403c40ff857201fa07ec1cf0b5503ee2d381cf0b7d03e60e8867281ef074432740ef83ae074432140ed8b4a073c2de40eb83aa12f2074c2210141039e10780a081bb0c7c06e40e5838a00aa070c3bd06e60f9a06ec3c50675036e16182cd0d8500ee11481230075015e02b847681b308a413c40d78b5e075426240d5858e0b2415d86ce81a30b2415d85ee819f16d40e7859c819b12dc0ea859c814f0bec0534091877e0242029c36f00a5030618080c0804f071401340298052012a031c1c500c500be04a802e81970a24189404383de010a062c3530189032606486e506da))) (q (ReplayFast.packedGroup 6 0x241c281d100c600240088068802b01a400483850042019400081d1004e004c022801500ba00cc048401580120e140e88063001200461a580ab0019002e00982890085001e005805f000e004400e82b1002a0c3c01883df0052016400d804701a201e400c401d8012002c016800b03a20054023803100220c3c00d805900ee0a5c003808f01ae11a4006804f0156007408c402d83a2016a00ac17300be002a008c02100ca00a4008801480530744005c06500420044005800d006200fc1a580288017002c055802c8017001c0218025006200fc009828907be002c0118355005100b6018806280170174009807300d6002c0308078805705cc012401f85360214012401d842e008a00dc015003e006a00cc00b0075005e032801180020092005c2f90059002603680668007000c036801a80070e1402080030056002c03680250042006c00480110019002600d8001002a013418f8009008e0a7414d806f00b600bc00b821d03d20064025400980360164000801d106a02ac150805b0012039a00ec2a1002a11bc0558009019500461a58010802f007401c8016801701b4016802b0016006a001c049003600ac005802d000601d2024c07100a2073c026401f85120162005c00700a60164024800b003d01de183802c80db00840388064803f007c0ea804c80d307440144027804e03e2011c027004500ce013803280cf009c09a4065804e02ca031c02700fd0186013808a80bf009c061405d804e19e202dc0270bdd016601385de80a3009c2e4404d804e16c2025c0270b31011e01385e8808b009c3514043804e19a201fc0270d3d00d601386728057009c3084029804e14a200fc027098d00460138510800f009c0c2869a8003022401f8081000200ac01a8001010200fc015807d0112001c06240018102005c01f82fb00e6002c05680a700b200a40088001045e01da008c1c10021001e02180070052007a021c151010500f60a88824807705441f24037817a00b2015c15105f6043c015881b00be01a401b8739025602e2016c02d007a021c01d403d804e050a01dc03b03a203aa01dc4d503ba169201ac02700f500ce351869f06de1a6a00bc017006a02940674017806a005c07280ce802f00ec01e8017009a00cc01a403d806a018c00b81588077005c01d80d50ba900ee01a809d0085005e41181670696005a01ac027026d00ce06c830880630e041c6402d81de03b2015c05f00d9009601380b48023012c0084021804e03da00ec2c10145006e013860e80330ecc04f401780a213f200ac0fb002a17e40388096802b141c00a835f0bf5005600a85f30a0e02741a585f4802b0d542834013804e1a2400785a703ae1912007c1c5006200aa006c02702ad002602e80b080070e9c01d800b006a01144178221000604c40148393002e00941c5816704820082001c04b07c2099c00480028017017c180805b0136003407980470242002a006c0c10436024c00e400b801e05ac0304007821e0bec0a080330025001617683088003005402580070002002c00180050209002e00a801900360032000c02d00ca001c00a804b0032006c000800d0009000600a804b005a005c000800b074e0e8c1a0803c805b001c00a804b0032006c0c38003001b051403b4007802a012c0038167074e0e8c1ef800d00ca000419e80c8801b05ec00b8189070e0002003c0150096004400a804b02aa002c00380bb016d001e00a804b02aa002c1d383a307be0e4c0d68179000e00340108067039a0cfc199819d005a054c2ba40bb874e0e8c097833e816f185428a81330cbd00f61c38331028e152200ec149003a048c01e40998626026407040b5818616c40ee84de816702cc2af81d30b6102ce0ed811c81470a2c05140b18bf603442f440af81ba037a04bc13b012d028e1df80ae813f0f8414e8138812f05842ab408b8d1219cc15d867880ff14a434f83550d1d01ee092807b0df6084410a86ee80f7084c10a86ec80ef009400f823b004101be115809700f50186069801c80bb03c42f082c30bc5011e0638179008d00fe16e808a806b0c8401a403780ba00dc13c40279046009c05d81d110520d240834027904601dc05f80b300de02ac0a5831f013e01fc05a80a301d2028410c803f041e009c06d80cd0bce07443384027817e01bc05980ab063e027c03f80b501d2028410c803f041e052c1af80b1004e0744292851f0a2e146c030851c804f140c013850709fe1414030c25500c102ce41180b306be02da066c3fb01c502a605481010b8d02a60e780a8812b025432381d10b8102d617282fb021a02d4039407f81ea208c06681d500fe0d7c27c40f583ba074403f835f095101fe411807e81e30b2415f85ea81c7049c15140db87720eec31940ab863e036c05540df81fa170a06ec1d103ae1922047c297011d02ae1e780aa81ab074432f40b7816e15740e985ae817f208c08b80d5017e074433140d586c60d740b44035843620ba019c033006a03d205dc11501750336253835f098902fe1af8050816f076c0a640b18a02074428c4077904601dc05880b68177142c1a4850e816f208c03b80b70692056a05bc1690a1d02c61af80fe81471bcc1af80dd014501de03783d102dd00e61118038807b00f410d8076812b073c0eb85a880df01bc05880b702ba0d3404a40b7868a) (q (ReplayFast.packedGroup 2 0x252003c0030151000604e8000800b04b4001c00f00030084000802b002e000401b8001003e0012000c0650002000c003803d06020092000c02500020f7c02b8006800307440088015011a008403280010012004c022803500c2017408580550086002c065809908de003441a882b0212083c05080228023) (ReplayFast.packedGroup 0 0x4118007000a0d2c0018001000a001c1aa80088007000c05740098006)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok14586 : (runProg 6 (evenMask 217) (s14586,get4 s14586 0) p14586).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1.H2 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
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
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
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
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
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
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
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
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  intro h28 h30 h52 h64 h76 h84 h87 h90 h93 h99 h104 h111 h116 h117 h118 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u87 (R u71 Z321 71) 87)
  have u69 := (R u87 (R u71 Z325 71) 87)
  have u67 := (R u87 (R u71 Z328 71) 87)
  have u79 := (R u87 (R u71 Z330 71) 87)
  have u103 := (R u87 (R u71 Z332 71) 87)
  have u12 := (R u76 Z546 76)
  have u23 := (R u87 Z1129 87)
  have u94 := (R u30 Z1500 30)
  have u47 := (R u111 Z2401 111)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have good : Claims4 f s14586 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z6614,(R u1 Z5 1),(R u1 Z5 1)⟩,(R (R Z1654 u94 94) u128 128),Z3353,(R Z5406 u90 90)⟩,⟨Z387,(R u7 Z1990 7),Z3837,(R Z5564 u93 93)⟩,⟨(R u7 Z722 7),(R u126 Z2394 126),(R (R Z5078 u84 84) u90 90),Z5800⟩,⟨(R u87 (R u71 Z1167 71) 87),(R u87 Z2860 87),Z5287,Z6232⟩⟩,⟨⟨(R u1 Z37 1),Z1750,Z3443,Z5431⟩,⟨(R u76 Z529 76),Z2136,(R Z4121 u84 84),(R Z5585 u93 93)⟩,⟨Z897,(R u121 Z2541 121),(R (R Z5109 u84 84) u93 93),Z5972⟩,⟨(R u57 Z1239 57),(R u121 Z2951 121),(R (R Z5330 u90 90) u93 93),Z6308⟩⟩,⟨⟨Z141,(R u52 Z1824 52),Z3579,(R Z5512 u93 93)⟩,⟨(R u76 Z592 76),Z2247,(R Z4947 u90 90),Z5661⟩,⟨Z973,(R Z2665 u99 99),(R Z5171 u84 84),Z6048⟩,⟨(R u76 Z1426 76),(R u57 Z3031 57),(R Z5346 u90 90),Z6416⟩⟩,⟨⟨(R (R Z294 u69 69) u72 72),(R (R (R Z1920 u69 69) u103 103) u117 117),Z3713,(R (R Z5528 u93 93) u117 117)⟩,⟨Z657,(R u76 Z2284 76),(R Z4978 u93 93),(R Z5698 u117 117)⟩,⟨Z1076,(R u52 Z2685 52),(R Z5222 u93 93),Z6136⟩,⟨Z1553,(R u126 (R u121 Z3156 121) 126),(R Z5373 u90 90),Z6500⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z6636 u99 99) u104 104),(R u1 Z15 1),(R u1 Z15 1)⟩,Z1659,Z3375,(R (R Z5412 u90 90) u117 117)⟩,⟨(R u65 Z418 65),Z2044,Z3859,(R Z5570 u93 93)⟩,⟨(R Z783 u12 12),(R u111 (R Z2450 u79 79) 111),(R (R Z5082 u84 84) u90 90),(R Z5832 u117 117)⟩,⟨(R u87 (R u71 Z1174 71) 87),Z2888,(R Z5303 u117 117),Z6248⟩⟩,⟨⟨(R u65 Z62 65),Z1757,Z3498,Z5440⟩,⟨(R u76 Z577 76),Z2185,(R (R Z4907 u84 84) u93 93),Z5590⟩,⟨(R Z913 u84 84),(R Z2611 u118 118),(R (R Z5113 u84 84) u93 93),Z5988⟩,⟨Z1341,(R u121 Z2959 121),(R (R Z5334 u90 90) u93 93),Z6348⟩⟩,⟨⟨(R Z166 u12 12),Z1836,Z3642,(R Z5516 u93 93)⟩,⟨Z602,Z2254,(R Z4951 u90 90),Z5667⟩,⟨(R u52 Z980 52),(R u52 Z2671 52),(R Z5184 u84 84),Z6068⟩,⟨(R u30 Z1449 30),(R u121 Z3048 121),(R Z5350 u90 90),(R Z6432 u104 104)⟩⟩,⟨⟨(R u7 Z311 7),Z1924,Z3738,(R Z5540 u93 93)⟩,⟨Z680,(R u76 Z2288 76),(R (R Z5057 u84 84) u90 90),(R Z5704 u117 117)⟩,⟨Z1088,(R (R Z2744 u54 54) u61 61),(R Z5229 u93 93),Z6172⟩,⟨Z1566,(R (R (R Z3234 u47 47) u61 61) u64 64),(R Z5380 u90 90),Z6532⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z6660,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1723,Z3386,(R Z5417 u90 90)⟩,⟨(R Z461 u12 12),Z2054,Z3868,(R (R Z5577 u93 93) u117 117)⟩,⟨(R u76 Z803 76),Z2472,(R (R Z5086 u84 84) u90 90),Z5860⟩,⟨Z1195,(R (R (R Z2928 u104 104) u118 118) u128 128),(R Z5309 u117 117),Z6264⟩⟩,⟨⟨(R u65 Z66 65),Z1764,Z3517,Z5463⟩,⟨(R u76 Z582 76),Z2189,(R Z4937 u90 90),Z5596⟩,⟨Z919,(R u52 Z2620 52),(R Z5133 u84 84),(R Z6004 u99 99)⟩,⟨Z1372,(R u126 (R u121 Z2996 121) 126),(R (R Z5338 u90 90) u93 93),(R Z6364 u28 28)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z1866 u99 99) u104 104),Z3675,(R Z5520 u93 93)⟩,⟨Z625,(R u76 Z2272 76),(R Z4969 u93 93),Z5681⟩,⟨Z1023,(R u52 Z2677 52),(R Z5190 u84 84),Z6088⟩,⟨(R u62 (R u30 Z1507 30) 62),(R u121 Z3059 121),(R Z5355 u90 90),Z6460⟩⟩,⟨⟨(R u7 Z337 7),Z1957,Z3762,(R Z5548 u93 93)⟩,⟨(R Z702 u94 94),(R (R (R Z2318 u46 46) u47 47) u61 61),(R (R Z5069 u84 84) u117 117),Z5754⟩,⟨(R (R Z1124 u94 94) u118 118),Z2828,(R Z5243 u117 117),Z6188⟩,⟨(R u87 Z1588 87),Z3318,(R Z5395 u90 90),(R Z6568 u28 28)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1741,Z3422,(R Z5423 u93 93)⟩,⟨(R Z514 u12 12),(R u57 Z2095 57),Z3882,(R (R Z5581 u93 93) u117 117)⟩,⟨(R u65 Z843 65),(R (R Z2506 u104 104) u128 128),(R (R Z5105 u84 84) u93 93),Z5956⟩,⟨(R Z1207 u23 23),(R u57 Z2945 57),(R Z5325 u90 90),Z6280⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),Z1791,Z3545,Z5507⟩,⟨(R u76 Z587 76),Z2242,(R Z4942 u90 90),Z5638⟩,⟨(R Z942 u23 23),Z2633,(R Z5150 u84 84),Z6032⟩,⟨Z1389,(R u57 Z3021 57),(R Z5342 u90 90),Z6400⟩⟩,⟨⟨Z290,Z1888,Z3707,(R Z5524 u93 93)⟩,⟨(R (R (R Z651 u69 69) u79 79) u93 93),(R u76 Z2278 76),(R Z4974 u93 93),Z5693⟩,⟨(R Z1046 u23 23),(R u52 Z2681 52),(R Z5202 u90 90),Z6112⟩,⟨(R u62 (R u30 Z1516 30) 62),(R (R Z3119 u116 116) u128 128),(R Z5360 u90 90),(R Z6476 u104 104)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z1976 u104 104) u118 118),Z3806,(R Z5557 u93 93)⟩,⟨(R u7 Z710 7),(R u126 Z2384 126),(R (R (R Z5074 u84 84) u90 90) u93 93),Z5772⟩,⟨(R u87 (R u71 Z1158 71) 87),Z2837,Z5256,(R Z6208 u99 99)⟩,⟨Z1614,Z3326,(R Z5400 u90 90),Z6588⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z6616,(R u1 Z6 1),(R u1 Z6 1)⟩,(R (R Z1655 u94 94) u128 128),Z3357,(R (R Z5408 u90 90) u117 117)⟩,⟨(R u1 Z389 1),(R u7 Z1993 7),Z3839,(R Z5565 u93 93)⟩,⟨Z758,(R u111 Z2430 111),(R (R Z5079 u84 84) u90 90),(R Z5828 u117 117)⟩,⟨(R u87 (R u71 Z1169 71) 87),(R (R Z2872 u103 103) u117 117),Z5289,Z6236⟩⟩,⟨⟨(R u1 Z38 1),Z1752,Z3469,Z5432⟩,⟨(R u76 Z573 76),(R (R Z2157 u46 46) u58 58),(R Z4123 u84 84),(R Z5586 u93 93)⟩,⟨Z909,(R u121 Z2542 121),(R (R Z5110 u84 84) u93 93),Z5976⟩,⟨(R u57 Z1248 57),(R u121 Z2954 121),(R (R Z5331 u90 90) u93 93),Z6316⟩⟩,⟨⟨(R Z162 u12 12),Z1825,Z3610,(R Z5513 u93 93)⟩,⟨(R u76 Z593 76),Z2248,(R (R Z4948 u90 90) u117 117),Z5663⟩,⟨(R u52 Z974 52),(R u52 Z2667 52),(R Z5178 u84 84),Z6052⟩,⟨(R u76 Z1430 76),(R u121 Z3045 121),(R Z5347 u90 90),Z6420⟩⟩,⟨⟨(R (R Z295 u69 69) u72 72),(R (R (R Z1921 u69 69) u103 103) u117 117),Z3716,(R Z5529 u93 93)⟩,⟨Z663,Z2285,(R Z4987 u117 117),Z5700⟩,⟨Z1077,(R u52 Z2686 52),(R Z5224 u93 93),Z6148⟩,⟨Z1554,(R u126 Z3198 126),(R Z5375 u90 90),(R Z6508 u99 99)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z6640 u99 99),(R u1 Z16 1),(R u1 Z16 1)⟩,(R u1 Z1672 1),Z3382,(R (R Z5413 u90 90) u117 117)⟩,⟨(R u65 Z424 65),Z2047,Z3861,(R Z5572 u93 93)⟩,⟨(R u76 Z796 76),(R u111 (R (R Z2451 u79 79) u103 103) 111),(R (R Z5083 u84 84) u90 90),Z5836⟩,⟨(R u87 (R u71 Z1175 71) 87),(R u52 Z2897 52),Z5305,Z6252⟩⟩,⟨⟨(R u65 Z63 65),Z1758,Z3501,Z5448⟩,⟨(R u76 Z578 76),Z2186,(R Z4921 u90 90),Z5592⟩,⟨(R (R Z914 u84 84) u90 90),(R (R Z2612 u116 116) u118 118),(R (R Z5114 u84 84) u93 93),(R Z5992 u28 28)⟩,⟨Z1358,(R u121 Z2960 121),(R (R Z5335 u90 90) u93 93),Z6352⟩⟩,⟨⟨(R (R (R Z190 u67 67) u72 72) u84 84),(R u52 Z1837 52),Z3645,(R (R Z5517 u93 93) u117 117)⟩,⟨Z609,Z2256,(R Z4966 u93 93),Z5670⟩,⟨Z982,(R u52 Z2673 52),(R Z5185 u84 84),(R Z6076 u99 99)⟩,⟨(R u30 Z1450 30),(R u121 Z3055 121),(R Z5351 u90 90),Z6448⟩⟩,⟨⟨(R u7 Z315 7),Z1925,Z3739,(R Z5544 u93 93)⟩,⟨Z683,Z2289,(R (R Z5059 u84 84) u93 93),Z5705⟩,⟨Z1103,Z2825,(R (R Z5231 u93 93) u117 117),Z6176⟩,⟨Z1569,(R (R (R Z3235 u47 47) u61 61) u64 64),(R Z5383 u90 90),(R Z6536 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z6672,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1724,Z3388,(R Z5418 u93 93)⟩,⟨(R u76 Z467 76),Z2055,Z3875,(R Z5578 u93 93)⟩,⟨(R u1 Z814 1),(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R Z5102 u84 84) u93 93),(R Z5863 u117 117)⟩,⟨(R Z1203 u23 23),(R (R (R (R Z2930 u104 104) u116 116) u118 118) u128 128),(R (R Z5313 u90 90) u93 93),(R Z6268 u99 99)⟩⟩,⟨⟨(R u65 Z67 65),Z1787,Z3519,Z5478⟩,⟨(R u76 Z583 76),(R Z2210 u47 47),(R (R Z4938 u90 90) u93 93),Z5597⟩,⟨Z926,(R u52 Z2623 52),(R Z5135 u84 84),Z6008⟩,⟨Z1373,(R u126 (R u121 Z2997 121) 126),(R (R Z5339 u90 90) u93 93),Z6368⟩⟩,⟨⟨Z268,Z1871,Z3689,(R Z5521 u93 93)⟩,⟨Z632,Z2273,(R Z4970 u93 93),Z5682⟩,⟨Z1032,(R u52 Z2678 52),(R Z5191 u84 84),Z6100⟩,⟨(R u62 (R u30 Z1509 30) 62),Z3071,(R Z5357 u90 90),Z6464⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z1971 u104 104) u118 118),Z3763,(R Z5549 u93 93)⟩,⟨(R Z703 u94 94),Z2346,(R Z5070 u84 84),Z5758⟩,⟨(R (R Z1126 u94 94) u118 118),Z2830,Z5252,Z6192⟩,⟨(R (R Z1602 u79 79) u93 93),Z3319,(R Z5397 u90 90),(R Z6576 u99 99)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1744,Z3425,(R Z5426 u93 93)⟩,⟨(R Z515 u12 12),(R u121 Z2112 121),Z3883,(R (R Z5582 u93 93) u117 117)⟩,⟨Z864,(R u57 Z2512 57),(R (R Z5106 u84 84) u93 93),Z5960⟩,⟨(R u87 Z1210 87),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z5327 u90 90) u93 93),Z6292⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),Z1819,Z3548,(R Z5509 u93 93)⟩,⟨(R u76 Z588 76),Z2243,(R Z4943 u90 90),(R Z5648 u117 117)⟩,⟨(R Z943 u23 23),(R (R Z2660 u99 99) u116 116),(R Z5158 u84 84),Z6036⟩,⟨Z1390,(R u57 Z3022 57),(R Z5343 u90 90),Z6404⟩⟩,⟨⟨Z291,Z1897,Z3708,(R Z5525 u93 93)⟩,⟨Z652,Z2280,(R (R Z4975 u93 93) u117 117),(R Z5694 u117 117)⟩,⟨(R Z1047 u23 23),(R u52 Z2682 52),(R (R Z5204 u90 90) u117 117),Z6120⟩,⟨(R u62 (R u30 Z1518 30) 62),(R Z3120 u128 128),(R Z5361 u90 90),Z6480⟩⟩,⟨⟨(R u7 Z342 7),(R u7 Z1981 7),Z3823,(R Z5561 u93 93)⟩,⟨(R u7 Z713 7),(R u126 Z2390 126),(R (R Z5075 u84 84) u90 90),Z5777⟩,⟨(R u87 (R u71 Z1161 71) 87),Z2839,Z5263,Z6212⟩,⟨Z1637,Z3337,(R Z5401 u90 90),Z6600⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z6628,(R u1 Z7 1),(R u1 Z7 1)⟩,(R (R Z1656 u94 94) u128 128),Z3372,(R Z5409 u90 90)⟩,⟨(R u1 Z392 1),(R u7 Z1996 7),Z3854,(R Z5567 u93 93)⟩,⟨(R Z779 u12 12),(R u111 Z2433 111),(R (R Z5080 u84 84) u90 90),Z5829⟩,⟨(R u87 (R u71 Z1171 71) 87),Z2878,Z5290,Z6240⟩⟩,⟨⟨(R u1 Z39 1),Z1753,Z3471,Z5435⟩,⟨(R u76 Z574 76),(R (R Z2159 u46 46) u58 58),(R Z4904 u84 84),Z5587⟩,⟨(R (R Z911 u84 84) u90 90),(R (R Z2607 u116 116) u118 118),(R (R (R Z5111 u84 84) u93 93) u117 117),Z5980⟩,⟨(R u121 Z1276 121),(R u121 Z2956 121),(R (R Z5332 u90 90) u93 93),Z6328⟩⟩,⟨⟨(R Z163 u12 12),Z1827,Z3613,(R Z5514 u93 93)⟩,⟨(R u76 Z595 76),Z2250,(R Z4949 u90 90),Z5665⟩,⟨Z976,(R u52 Z2668 52),(R Z5180 u84 84),Z6056⟩,⟨(R u76 Z1439 76),(R u121 Z3046 121),(R (R Z5348 u90 90) u117 117),(R Z6424 u99 99)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z1922 u69 69) u117 117),Z3733,(R Z5530 u93 93)⟩,⟨(R u30 Z664 30),(R u76 Z2286 76),Z4997,Z5701⟩,⟨(R u30 Z1078 30),Z2735,(R Z5227 u93 93),(R Z6152 u104 104)⟩,⟨Z1557,(R (R u126 (R (R Z3210 u94 94) u118 118) 126) u128 128),(R (R Z5378 u90 90) u117 117),Z6512⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z6652 u99 99),(R u1 Z17 1),(R u1 Z17 1)⟩,(R u65 Z1692 65),Z3384,(R (R Z5414 u90 90) u117 117)⟩,⟨Z440,Z2052,Z3863,(R Z5574 u93 93)⟩,⟨(R u76 Z797 76),(R u111 (R (R Z2453 u79 79) u103 103) 111),(R (R (R Z5084 u84 84) u90 90) u117 117),Z5854⟩,⟨(R u87 Z1177 87),(R (R (R (R Z2925 u104 104) u116 116) u118 118) u128 128),(R Z5307 u117 117),(R Z6256 u28 28)⟩⟩,⟨⟨(R u65 Z64 65),Z1759,Z3503,Z5452⟩,⟨(R u76 Z580 76),Z2187,(R Z4923 u93 93),Z5593⟩,⟨(R (R Z916 u84 84) u90 90),Z2613,(R Z5121 u84 84),Z5996⟩,⟨(R Z1363 u28 28),(R u121 Z2964 121),(R (R (R Z5336 u90 90) u93 93) u117 117),Z6356⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R u52 Z1838 52),Z3649,(R Z5518 u93 93)⟩,⟨Z615,Z2259,(R Z4967 u93 93),Z5673⟩,⟨(R u52 Z986 52),(R u52 Z2675 52),(R (R Z5187 u84 84) u117 117),Z6080⟩,⟨Z1461,(R u121 Z3057 121),(R Z5352 u90 90),Z6452⟩⟩,⟨⟨(R (R u7 Z317 7) u23 23),Z1928,Z3756,(R Z5546 u93 93)⟩,⟨Z689,Z2295,(R Z5065 u84 84),Z5715⟩,⟨Z1108,Z2826,(R Z5232 u93 93),Z6180⟩,⟨(R Z1574 u23 23),(R Z3259 u128 128),(R (R Z5386 u90 90) u117 117),(R Z6548 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z6676 u104 104),(R u65 Z23 65),(R u65 Z23 65)⟩,Z1726,Z3390,(R Z5419 u93 93)⟩,⟨(R u76 Z479 76),(R u57 Z2086 57),Z3880,(R Z5579 u93 93)⟩,⟨(R u1 Z823 1),(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R Z5103 u84 84) u93 93),Z5866⟩,⟨(R Z1205 u23 23),(R u57 Z2939 57),(R Z5314 u90 90),Z6272⟩⟩,⟨⟨(R u65 Z69 65),Z1788,Z3521,Z5487⟩,⟨(R u76 Z584 76),(R u111 Z2222 111),(R Z4939 u90 90),(R Z5613 u117 117)⟩,⟨(R Z938 u23 23),Z2625,(R Z5136 u84 84),(R Z6012 u104 104)⟩,⟨Z1375,Z3018,(R Z5340 u90 90),(R Z6376 u99 99)⟩⟩,⟨⟨Z269,Z1879,Z3691,(R Z5522 u93 93)⟩,⟨(R (R (R Z649 u69 69) u79 79) u93 93),(R u76 Z2275 76),(R Z4971 u93 93),Z5685⟩,⟨Z1041,(R u52 Z2679 52),(R (R Z5194 u90 90) u93 93),Z6104⟩,⟨(R u62 (R u30 Z1510 30) 62),(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z5358 u90 90),(R Z6468 u99 99)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z1974 u104 104) u118 118),Z3803,(R Z5554 u93 93)⟩,⟨(R Z704 u94 94),(R u126 Z2380 126),(R Z5071 u84 84),Z5759⟩,⟨(R (R Z1127 u94 94) u118 118),Z2833,Z5253,(R Z6196 u28 28)⟩,⟨Z1606,Z3322,(R Z5398 u90 90),Z6580⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z1746,Z3427,(R (R Z5427 u93 93) u117 117)⟩,⟨(R Z517 u12 12),(R u121 Z2115 121),Z3885,(R (R Z5583 u93 93) u117 117)⟩,⟨Z875,(R u57 Z2518 57),(R (R Z5107 u84 84) u93 93),Z5964⟩,⟨Z1223,(R u121 Z2949 121),(R (R Z5328 u90 90) u93 93),Z6300⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),Z1822,Z3550,(R Z5510 u93 93)⟩,⟨(R u76 Z589 76),Z2244,(R Z4944 u90 90),(R Z5649 u117 117)⟩,⟨(R (R Z967 u67 67) u84 84),(R Z2661 u116 116),(R Z5167 u84 84),Z6040⟩,⟨Z1391,(R u57 Z3029 57),(R Z5344 u90 90),Z6408⟩⟩,⟨⟨Z292,Z1902,Z3710,(R Z5526 u93 93)⟩,⟨Z653,(R u76 Z2281 76),(R Z4976 u93 93),Z5695⟩,⟨(R Z1049 u23 23),(R u52 Z2683 52),(R Z5205 u90 90),Z6124⟩,⟨(R u62 (R u30 Z1519 30) 62),(R (R Z3123 u116 116) u128 128),(R (R Z5369 u90 90) u117 117),Z6492⟩⟩,⟨⟨(R u7 Z343 7),(R u7 Z1984 7),Z3830,(R (R Z5562 u93 93) u117 117)⟩,⟨(R u7 Z716 7),(R u126 Z2391 126),(R (R Z5076 u84 84) u90 90),Z5793⟩,⟨(R u87 (R u71 Z1163 71) 87),Z2856,Z5265,(R Z6216 u104 104)⟩,⟨Z1638,Z3351,(R Z5403 u90 90),(R Z6604 u99 99)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R Z6632 u99 99),(R u1 Z13 1),(R u1 Z13 1)⟩,(R (R Z1658 u94 94) u128 128),Z3373,(R Z5410 u90 90)⟩,⟨(R u1 Z398 1),Z2036,Z3858,(R (R Z5568 u93 93) u117 117)⟩,⟨(R Z780 u12 12),(R u111 Z2439 111),(R (R Z5081 u84 84) u90 90),Z5831⟩,⟨(R u87 (R u71 Z1172 71) 87),(R u52 Z2885 52),Z5298,Z6244⟩⟩,⟨⟨(R u1 Z40 1),Z1754,Z3472,(R Z5439 u117 117)⟩,⟨(R u76 Z575 76),Z2183,(R (R Z4905 u84 84) u90 90),Z5588⟩,⟨(R (R Z912 u84 84) u90 90),(R (R Z2608 u116 116) u118 118),(R (R Z5112 u84 84) u93 93),Z5984⟩,⟨(R u121 Z1277 121),(R u121 Z2958 121),(R (R Z5333 u90 90) u93 93),(R Z6332 u104 104)⟩⟩,⟨⟨Z164,Z1831,Z3620,(R Z5515 u93 93)⟩,⟨Z599,Z2253,(R Z4950 u90 90),Z5666⟩,⟨(R u52 Z977 52),(R u52 Z2670 52),(R Z5181 u84 84),Z6060⟩,⟨(R (R Z1442 u84 84) u90 90),(R u121 Z3047 121),(R Z5349 u90 90),Z6428⟩⟩,⟨⟨(R u7 Z308 7),(R (R (R Z1923 u69 69) u103 103) u117 117),Z3735,(R Z5531 u93 93)⟩,⟨Z679,(R u76 Z2287 76),(R Z5051 u117 117),(R Z5703 u117 117)⟩,⟨Z1079,(R (R Z2740 u54 54) u61 61),(R Z5228 u93 93),Z6168⟩,⟨Z1560,(R (R (R Z3232 u47 47) u61 61) u64 64),(R Z5379 u90 90),(R Z6516 u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z6656 u104 104),(R u1 Z18 1),(R u1 Z18 1)⟩,Z1712,Z3385,(R Z5415 u90 90)⟩,⟨Z459,Z2053,Z3866,(R Z5575 u93 93)⟩,⟨Z800,Z2454,(R (R Z5085 u84 84) u90 90),Z5855⟩,⟨Z1182,(R (R (R Z2926 u116 116) u118 118) u128 128),(R Z5308 u117 117),Z6260⟩⟩,⟨⟨(R u65 Z65 65),Z1760,Z3505,Z5453⟩,⟨(R u76 Z581 76),Z2188,Z4929,(R Z5594 u117 117)⟩,⟨Z917,(R u52 Z2618 52),(R Z5132 u84 84),Z6000⟩,⟨(R Z1365 u28 28),(R u126 (R u121 Z2992 121) 126),(R (R Z5337 u90 90) u93 93),Z6360⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z1859,Z3663,(R Z5519 u93 93)⟩,⟨Z620,Z2271,(R Z4968 u93 93),Z5678⟩,⟨(R u52 Z989 52),(R u52 Z2676 52),(R (R Z5189 u84 84) u117 117),(R Z6084 u104 104)⟩,⟨(R u62 (R u30 Z1504 30) 62),(R u121 Z3058 121),(R Z5353 u90 90),(R Z6456 u28 28)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z1945 u46 46) u54 54),Z3759,(R (R Z5547 u93 93) u117 117)⟩,⟨(R Z701 u94 94),(R (R (R Z2316 u46 46) u47 47) u61 61),(R Z5068 u84 84),Z5741⟩,⟨Z1114,Z2827,(R Z5233 u93 93),Z6184⟩,⟨Z1586,Z3317,(R Z5388 u90 90),(R (R Z6552 u28 28) u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z6688 u104 104),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1729,Z3415,(R Z5420 u93 93)⟩,⟨Z484,(R u57 Z2089 57),Z3881,(R Z5580 u93 93)⟩,⟨(R u65 Z840 65),(R u111 Z2487 111),(R (R Z5104 u84 84) u93 93),Z5867⟩,⟨(R Z1206 u23 23),(R u57 Z2940 57),(R (R Z5323 u90 90) u117 117),(R Z6276 u104 104)⟩⟩,⟨⟨(R u65 Z70 65),Z1790,Z3524,(R Z5505 u117 117)⟩,⟨(R u76 Z586 76),(R Z2239 u99 99),(R Z4940 u90 90),Z5631⟩,⟨(R Z940 u23 23),Z2632,(R Z5148 u84 84),Z6028⟩,⟨Z1384,(R u57 Z3020 57),(R Z5341 u90 90),Z6380⟩⟩,⟨⟨Z270,Z1885,Z3696,(R Z5523 u93 93)⟩,⟨(R (R Z650 u69 69) u93 93),(R u76 Z2277 76),(R Z4972 u93 93),Z5691⟩,⟨(R Z1044 u23 23),(R u52 Z2680 52),(R Z5201 u90 90),Z6108⟩,⟨(R u62 (R u30 Z1513 30) 62),(R (R Z3118 u116 116) u128 128),(R (R Z5359 u90 90) u117 117),Z6472⟩⟩,⟨⟨(R u7 Z340 7),(R Z1975 u118 118),Z3805,(R (R Z5555 u93 93) u117 117)⟩,⟨(R u7 Z707 7),(R u126 Z2382 126),(R Z5072 u84 84),Z5771⟩,⟨(R (R Z1128 u94 94) u118 118),Z2836,Z5255,Z6200⟩,⟨(R u30 Z1608 30),Z3324,(R (R Z5399 u90 90) u117 117),(R Z6584 u104 104)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z1749,Z3428,(R Z5428 u93 93)⟩,⟨Z519,(R u121 Z2128 121),Z3886,(R Z5584 u93 93)⟩,⟨Z879,(R u121 Z2535 121),(R (R Z5108 u84 84) u93 93),Z5968⟩,⟨(R (R Z1234 u72 72) u84 84),(R u121 Z2950 121),(R (R Z5329 u90 90) u93 93),Z6304⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),Z1823,Z3572,(R Z5511 u93 93)⟩,⟨(R u76 Z591 76),Z2245,(R Z4945 u90 90),Z5651⟩,⟨Z971,(R (R Z2663 u99 99) u116 116),(R (R Z5168 u84 84) u117 117),Z6044⟩,⟨Z1393,(R u57 Z3030 57),(R Z5345 u90 90),(R Z6412 u28 28)⟩⟩,⟨⟨Z293,(R (R Z1918 u103 103) u117 117),Z3712,(R Z5527 u93 93)⟩,⟨Z654,(R u76 Z2283 76),(R Z4977 u93 93),Z5696⟩,⟨(R (R (R Z1074 u69 69) u93 93) u117 117),(R u52 Z2684 52),(R Z5206 u90 90),Z6128⟩,⟨(R u62 (R u30 Z1520 30) 62),(R u126 (R u121 Z3151 121) 126),(R Z5371 u90 90),(R Z6496 u28 28)⟩⟩,⟨⟨(R u7 Z344 7),(R u7 Z1987 7),Z3833,(R Z5563 u93 93)⟩,⟨(R u7 Z719 7),(R u126 Z2393 126),(R (R Z5077 u84 84) u90 90),Z5799⟩,⟨(R u87 (R u71 Z1165 71) 87),(R u87 Z2858 87),Z5266,Z6220⟩,⟨Z1649,Z3352,(R Z5405 u90 90),(R Z6612 u104 104)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p14586 ok14586)
