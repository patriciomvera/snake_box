import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s36706 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3441009) (lf 882806691430170636) (lf 155653)) (node (lf 12819095703) (lf 1523736) (lf 882793494874718240) (lf 12819095703)) (node (lf 175926223028272) (lf 12080300084) (lf 175926223028272) (lf 175926223028272)) (node (lf 1876069) (lf 82473304375316) (lf 1876069) (lf 1876069))) (node (node (lf 106507) (lf 85770967367708) (lf 720657311219318804) (lf 106507)) (node (lf 12282290339) (lf 139653412601880) (lf 8191327237512327004198) (lf 12282290339)) (node (lf 40136939708425) (lf 139651668459596) (lf 40136939708425) (lf 40136939708425)) (node (lf 1657386792662138960) (lf 6051207670890045292552) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 10805715081) (lf 136351925075979) (lf 7305631311597431685142) (lf 10805715081)) (node (lf 16040468655) (lf 1008892084881113116) (lf 7969876249829001691198) (lf 16040468655)) (node (lf 14966989007) (lf 14227767368) (lf 14966989007) (lf 14966989007)) (node (lf 3326221) (lf 7305676339897124077576) (lf 3326221) (lf 3326221))) (node (node (lf 48930482233365) (lf 15301640203) (lf 7969714100451206758426) (lf 48930482233365)) (node (lf 135802505322647) (lf 11543314476) (lf 135802505322647) (lf 135802505322647)) (node (lf 53332287332425) (lf 1785942) (lf 53332287332425) (lf 53332287332425)) (node (lf 3522871) (lf 7674512144379207122956) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1204359) (lf 3383707) (lf 8191246158425383026700) (lf 1204359)) (node (lf 87046201075363972919820304) (lf 123151745351704) (lf 7674593222366639472676) (lf 87046201075363972919820304)) (node (lf 4765294659) (lf 17047126068) (lf 4765294659) (lf 4765294659)) (node (lf 1612349146718330950) (lf 10738270240) (lf 1612349146718330950) (lf 1612349146718330950))) (node (node (lf 112710479126669) (lf 1035922481355735084) (lf 7305676346494193844244) (lf 112710479126669)) (node (lf 12416491657) (lf 9150359765465805717532) (lf 8191246174918057443370) (lf 12416491657)) (node (lf 57730333745161) (lf 139653010636896) (lf 57730333745161) (lf 57730333745161)) (node (lf 135255098540210) (lf 6125012661583527231496) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 12013723795) (lf 116557292929096) (lf 7969741119849947774998) (lf 12013723795)) (node (lf 12953460911) (lf 8486529180390187106332) (lf 8781541999571487998020) (lf 12953460911)) (node (lf 132505178595533) (lf 1117018059967332424) (lf 132505178595533) (lf 132505178595533)) (node (lf 3424537) (lf 891813890416492552) (lf 3424537) (lf 3424537))) (node (node (lf 102815008776339) (lf 139654620864632) (lf 792718203792261146) (lf 102815008776339)) (node (lf 1116998273120780468) (lf 1026915279752052780) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 136354476007636) (lf 139653010899040) (lf 136354476007636) (lf 136354476007636)) (node (lf 3227975) (lf 8781325796003048243212) (lf 3227975) (lf 3227975)))) (node (node (node (lf 2483134469) (lf 9060286488) (lf 7010438369321756573716) (lf 2483134469)) (node (lf 2885984291) (lf 1008922871206674456) (lf 7674737337554715590692) (lf 2885984291)) (node (lf 55530505183301) (lf 981901279213813814) (lf 55530505183301) (lf 55530505183301)) (node (lf 66528037642343) (lf 5903588682303826657288) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 647215) (lf 119858848161844) (lf 7969849205141493235732) (lf 647215)) (node (lf 837764100167843978) (lf 1026922980091658268) (lf 7969885249331675054128) (lf 837764100167843978)) (node (lf 981896882577490058) (lf 1116998268757803072) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 136905708208312) (lf 828750301493461000) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 117110136283283) (lf 116557292945492) (lf 972878684648833046) (lf 117110136283283)) (node (lf 12550824083) (lf 981883686356418604) (lf 8191327255104513048646) (lf 12550824083)) (node (lf 1744981) (lf 9150593979034708475980) (lf 1744981) (lf 1744981)) (node (lf 3277089) (lf 7674728314962298044424) (lf 3277089) (lf 3277089))) (node (node (lf 1279039888305635340) (lf 102266124468248) (lf 7305649331493499338784) (lf 1279039888305635340)) (node (lf 1482925) (lf 126455380754476) (lf 1482925) (lf 1482925)) (node (lf 140202833862875) (lf 131956428636256) (lf 140202833862875) (lf 140202833862875)) (node (lf 3375445) (lf 7231844329804901122060) (lf 3375445) (lf 3375445)))) (node (node (node (lf 188423) (lf 196619) (lf 7305604288900155785236) (lf 188423)) (node (lf 11611185315) (lf 126458467762200) (lf 7969849215037097885734) (lf 11611185315)) (node (lf 1630279) (lf 1144040761403949110) (lf 1630279) (lf 1630279)) (node (lf 132507192058031) (lf 5903624711100845686792) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 7600842271574581133446) (lf 1035927978913873974) (lf 8781559987581718446100) (lf 7600842271574581133446)) (node (lf 11611185293) (lf 1035913683047874588) (lf 999907981276201030) (lf 11611185293)) (node (lf 114362968260748) (lf 8855446067257749012544) (lf 114362968260748) (lf 114362968260748)) (node (lf 3318163) (lf 8191093033839028895752) (lf 3318163) (lf 3318163))) (node (node (lf 84023517438318590189256710) (lf 126453166162006) (lf 891795196571336726) (lf 84023517438318590189256710)) (node (lf 170428463505446) (lf 1144014372453400620) (lf 170428463505446) (lf 170428463505446)) (node (lf 48934106488855) (lf 1080983771564343380) (lf 48934106488855) (lf 48934106488855)) (node (lf 3457325) (lf 936823496263729160) (lf 3457325) (lf 3457325))) (node (node (lf 2214846487) (lf 954862082686615576) (lf 7969786161343779700768) (lf 2214846487)) (node (lf 140200686117023) (lf 12080185396) (lf 140200686117023) (lf 140200686117023)) (node (lf 12986944728738332016672) (lf 17047535718) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3514795) (lf 7969741114352389636108) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 155659) (lf 3539313) (lf 972878683977744396) (lf 155659)) (node (lf 1318945) (lf 954868679756480536) (lf 8191246169420499304480) (lf 1318945)) (node (lf 12953575609) (lf 1080983769416859700) (lf 12953575609) (lf 12953575609)) (node (lf 1603338648727093284) (lf 12349243412) (lf 1603338648727093284) (lf 1603338648727093284))) (node (node (lf 1155211) (lf 1035913685262712860) (lf 7305649324896429572116) (lf 1155211)) (node (lf 15503646887) (lf 1117024657037197336) (lf 7305703380186586021930) (lf 15503646887)) (node (lf 57730333745223) (lf 1117009268303659092) (lf 57730333745223) (lf 57730333745223)) (node (lf 132507191877809) (lf 828744803935240200) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 14027071633) (lf 105562176553024) (lf 720658410730946582) (lf 14027071633)) (node (lf 12819226791) (lf 1008926173768187932) (lf 8191246185913173721150) (lf 12819226791)) (node (lf 16040714443) (lf 704584) (lf 16040714443) (lf 16040714443)) (node (lf 3260687) (lf 8191120055436793167880) (lf 3260687) (lf 3260687))) (node (node (lf 10330573015638421454856) (lf 15436144742) (lf 6272640667264605274138) (lf 10330573015638421454856)) (node (lf 9076653869361651925142) (lf 8265060173910305767468) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 48933972287513) (lf 1117015860944044118) (lf 48933972287513) (lf 48933972287513)) (node (lf 3309887) (lf 5903633720499123699724) (lf 3309887) (lf 3309887)))) (node (node (node (lf 1335435) (lf 126452897726475) (lf 936825695286984716) (lf 1335435)) (node (lf 123708011454623) (lf 131948912115736) (lf 7305676355290286866468) (lf 123708011454623)) (node (lf 13356277955) (lf 954865387798429750) (lf 13356277955) (lf 13356277955)) (node (lf 135805726941383) (lf 12349472816) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 6346382602072256233604) (lf 11543863340) (lf 7969786154746709934100) (lf 6346382602072256233604)) (node (lf 96768164659336) (lf 810733699665920028) (lf 882806693846089776) (lf 96768164659336)) (node (lf 99135754527527676485877768) (lf 1080990366889279590) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 17114783975) (lf 7010456377123196321800) (lf 17114783975) (lf 17114783975))) (node (node (lf 7748434236364146507923) (lf 123154362794056) (lf 828755799991205910) (lf 7748434236364146507923)) (node (lf 11879686289) (lf 126454307012636) (lf 972885278631592004) (lf 11879686289)) (node (lf 132505178579089) (lf 16643981384) (lf 132505178579089) (lf 132505178579089)) (node (lf 3195163) (lf 999900281473581064) (lf 3195163) (lf 3195163))) (node (node (lf 6862900449933387776138) (lf 102265050595352) (lf 101165405372442) (lf 6862900449933387776138)) (node (lf 12550824091) (lf 139649520156716) (lf 12550824091) (lf 12550824091)) (node (lf 120410684874907) (lf 15436824678) (lf 120410684874907) (lf 120410684874907)) (node (lf 3457353) (lf 7010456379322219577356) (lf 3457353) (lf 3457353)))) (node (node (node (lf 10000343173) (lf 116557292929048) (lf 7969669061156398088212) (lf 10000343173)) (node (lf 12013838499) (lf 1080980466318344216) (lf 936838889426518052) (lf 12013838499)) (node (lf 117111747289283) (lf 1008926175513018422) (lf 117111747289283) (lf 117111747289283)) (node (lf 62129454227529) (lf 6493884492663606050824) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 1302673) (lf 12080734260) (lf 7453367392674450538516) (lf 1302673)) (node (lf 26941055131661) (lf 864776895194464284) (lf 936845486496284720) (lf 26941055131661)) (node (lf 44535388921869) (lf 8855355995265201438784) (lf 44535388921869) (lf 44535388921869)) (node (lf 140204310257855) (lf 7453205256490795139080) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 810733704834072708) (lf 1008922874092453972) (lf 7305766419586253045782) (lf 810733704834072708)) (node (lf 20669964308) (lf 9150395803058917769260) (lf 1071965570348154950) (lf 20669964308)) (node (lf 186922681532436) (lf 17047322700) (lf 186922681532436) (lf 186922681532436)) (node (lf 3227941) (lf 8781532959386884407304) (lf 3227941) (lf 3227941))) (node (node (lf 88521223397517) (lf 954857684640038936) (lf 828753601639006240) (lf 88521223397517)) (node (lf 1564735) (lf 9150666019036560490540) (lf 1564735) (lf 1564735)) (node (lf 140202699612367) (lf 1144050659827318880) (lf 140202699612367) (lf 140202699612367)) (node (lf 3490133) (lf 7969714092754625363980) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1237127) (lf 136348502523928) (lf 8191048004439824875540) (lf 1237127)) (node (lf 15369347237) (lf 1026943867054456856) (lf 7969876236634862157862) (lf 15369347237)) (node (lf 56630687948871) (lf 119859653853248) (lf 56630687948871) (lf 56630687948871)) (node (lf 140203773452463) (lf 828743704423596040) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 3288473613) (lf 1080963975456096310) (lf 999880488116797460) (lf 3288473613)) (node (lf 3288719399) (lf 981896879422406684) (lf 972888582535184458) (lf 3288719399)) (node (lf 5436465227) (lf 1144039662563393600) (lf 5436465227) (lf 5436465227)) (node (lf 3547567) (lf 6494001586253917896712) (lf 3547567) (lf 3547567))) (node (node (lf 819742003734659206) (lf 136348770959446) (lf 909809595080851478) (lf 819742003734659206)) (node (lf 101717107957927) (lf 12483657772) (lf 101717107957927) (lf 101717107957927)) (node (lf 1540279456911376406) (lf 1144037464882282580) (lf 1540279456911376406) (lf 1540279456911376406)) (node (lf 3260721) (lf 999873891047030792) (lf 3260721) (lf 3260721))) (node (node (lf 4228112411) (lf 1026919677798285336) (lf 909828290536620064) (lf 4228112411)) (node (lf 140200551866543) (lf 8855355988668131672116) (lf 140200551866543) (lf 140200551866543)) (node (lf 123710025113761) (lf 17047617648) (lf 123710025113761) (lf 123710025113761)) (node (lf 3457381) (lf 7010528436916257636364) (lf 3457381) (lf 3457381))))) (node (node (node (node (lf 548883) (lf 3424633) (lf 7969849200743446724620) (lf 548883)) (node (lf 53328528777241) (lf 1035933474257109016) (lf 909815092638990368) (lf 53328528777241)) (node (lf 106115691389089) (lf 8486529193584326639668) (lf 106115691389089) (lf 106115691389089)) (node (lf 125909249589412) (lf 87970996813846) (lf 125909249589412) (lf 125909249589412))) (node (node (lf 1155085) (lf 1080949681536499740) (lf 6494001592850987663380) (lf 1155085)) (node (lf 11879637157) (lf 7527046286976412385308) (lf 972878685991010346) (lf 11879637157)) (node (lf 57729796874309) (lf 1523798) (lf 57729796874309) (lf 57729796874309)) (node (lf 132507124760752) (lf 7453160220494521352200) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 1543675923) (lf 1035933476472012864) (lf 828752501456273430) (lf 1543675923)) (node (lf 35737416622125) (lf 1080983767806246940) (lf 8191327250706466537534) (lf 35737416622125)) (node (lf 1712209) (lf 136354072559688) (lf 1712209) (lf 1712209)) (node (lf 3227925) (lf 7231916385199915925512) (lf 3227925) (lf 3227925))) (node (node (lf 10404098780955983101962) (lf 1117019160485757030) (lf 828755800259641370) (lf 10404098780955983101962)) (node (lf 106115288719541) (lf 954857684774584364) (lf 106115288719541) (lf 106115288719541)) (node (lf 66526963769369) (lf 15435874390) (lf 66526963769369) (lf 66526963769369)) (node (lf 3473729) (lf 6493929530858903093260) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1597603) (lf 94567328481304) (lf 999876090070286348) (lf 1597603)) (node (lf 864779649745649808) (lf 1008918473160097816) (lf 7305703376888051138596) (lf 864779649745649808)) (node (lf 13624729795) (lf 1080966177365033014) (lf 13624729795) (lf 13624729795)) (node (lf 1108016365720846534) (lf 108864805060676) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 7527046286980775231620) (lf 864790088797028363) (lf 891813891221798932) (lf 7527046286980775231620)) (node (lf 25841543503907) (lf 98966515908636) (lf 101166881767472) (lf 25841543503907)) (node (lf 1486230763019452426) (lf 2080954) (lf 1486230763019452426) (lf 1486230763019452426)) (node (lf 2039929) (lf 7674539163777948139528) (lf 2039929) (lf 2039929))) (node (node (lf 15944596496389) (lf 136348502523976) (lf 7305703369191469744150) (lf 15944596496389)) (node (lf 16174686353) (lf 136349911810076) (lf 7969903275824812474438) (lf 16174686353)) (node (lf 1080978823360118928) (lf 139654620708936) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 3326235) (lf 7305766411889671651336) (lf 3326235) (lf 3326235))) (node (node (lf 8043618172539877081226) (lf 1026906483658555416) (lf 7969876230037792391194) (lf 8043618172539877081226)) (node (lf 855786745484361882) (lf 8486511174787770613804) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 120410617757850) (lf 2080986) (lf 120410617757850) (lf 120410617757850)) (node (lf 3260747) (lf 7674539165976971395084) (lf 3260747) (lf 3260747)))) (node (node (node (lf 11074117765) (lf 14630838296) (lf 5903651739295679725588) (lf 11074117765)) (node (lf 15235080355) (lf 123151745466392) (lf 7969786164642314584102) (lf 15235080355)) (node (lf 117111747289221) (lf 1080983769551077430) (lf 117111747289221) (lf 117111747289221)) (node (lf 13282160193960349040712) (lf 7305541231908302716936) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 1433739) (lf 139650057461812) (lf 7674737328758622568468) (lf 1433739)) (node (lf 1351106279510409228) (lf 8486367050803601473564) (lf 104465953521726) (lf 1351106279510409228)) (node (lf 1495237412451287052) (lf 12885606464) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 140204243140798) (lf 720650714149552136) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 7822230220957683957892) (lf 14630838358) (lf 7674728322658879438870) (lf 7822230220957683957892)) (node (lf 12416622757) (lf 7527091331768779194412) (lf 1071967769371410506) (lf 12416622757)) (node (lf 117112149942421) (lf 119860995211348) (lf 117112149942421) (lf 117112149942421)) (node (lf 3260711) (lf 8191246156226359771144) (lf 3260711) (lf 3260711))) (node (node (lf 10537361549) (lf 1026915279751708696) (lf 747685506053357600) (lf 10537361549)) (node (lf 11732417495893667069982) (lf 100067638165556) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 1144037465621479582) (lf 1144040764490956900) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3162463) (lf 7305649320498383061004) (lf 3162463) (lf 3162463)))) (node (node (node (lf 40133852274697) (lf 774704907143184412) (lf 6272613642368306118676) (lf 40133852274697)) (node (lf 1368103) (lf 139653009899544) (lf 7969885243834116915238) (lf 1368103)) (node (lf 113263053914246) (lf 112162668904520) (lf 113263053914246) (lf 113263053914246)) (node (lf 1144046262788145326) (lf 7453151213295266594824) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 5435957257) (lf 12483387478) (lf 828747003898052630) (lf 5435957257)) (node (lf 4228243499) (lf 981901277468983324) (lf 999917876880851032) (lf 4228243499)) (node (lf 5302214727) (lf 131954281152576) (lf 5302214727) (lf 5302214727)) (node (lf 3260681) (lf 7453232278088559411208) (lf 3260681) (lf 3260681))) (node (node (lf 819742003734659206) (lf 1026943867054456839) (lf 972859989864153110) (lf 819742003734659206)) (node (lf 135802505339063) (lf 8265006130714777223212) (lf 135802505339063) (lf 135802505339063)) (node (lf 66526426882133) (lf 126458065109076) (lf 66526426882133) (lf 66526426882133)) (node (lf 3391797) (lf 6124985642184786214924) (lf 3391797) (lf 3391797))) (node (node (lf 6375858207) (lf 1116991671687872536) (lf 101165808025632) (lf 6375858207)) (node (lf 7084410014100092207262) (lf 8412670159695316156468) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 123709957996704) (lf 91268592222216) (lf 123709957996704) (lf 123709957996704)) (node (lf 3178857) (lf 765688909446594572) (lf 3178857) (lf 3178857))))) (node (node (node (node (lf 1138821) (lf 3539321) (lf 882782499758440460) (lf 1138821)) (node (lf 53330676293657) (lf 112155286896664) (lf 972865487422292000) (lf 53330676293657)) (node (lf 12953460897) (lf 126455917625396) (lf 12953460897) (lf 12953460897)) (node (lf 61029942616135) (lf 108861986488346) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 80999653353768227677749252) (lf 864785695783780396) (lf 747678908983590932) (lf 80999653353768227677749252)) (node (lf 11879637129) (lf 8412490002516081475612) (lf 7674728333653995716650) (lf 11879637129)) (node (lf 57729259970569) (lf 1786042) (lf 57729259970569) (lf 57729259970569)) (node (lf 2023603) (lf 675614717875765256) (lf 2023603) (lf 2023603))) (node (node (lf 10403094675) (lf 1080969472745799744) (lf 8781388851895389683734) (lf 10403094675)) (node (lf 11215908654132681342992) (lf 8486511165991677591580) (lf 7674737355146901635140) (lf 11215908654132681342992)) (node (lf 62128917192777) (lf 139653009899592) (lf 62128917192777) (lf 62128917192777)) (node (lf 3277079) (lf 7969786148149640167432) (lf 3277079) (lf 3277079))) (node (node (lf 120407194837147) (lf 16644137080) (lf 7674611231267590848538) (lf 120407194837147)) (node (lf 16711622839) (lf 9150539918246993887276) (lf 16711622839) (lf 16711622839)) (node (lf 15034163412) (lf 1026943874973335648) (lf 15034163412) (lf 15034163412)) (node (lf 3457347) (lf 7453160222693544607756) (lf 3457347) (lf 3457347)))) (node (node (node (lf 1409359877) (lf 12483354648) (lf 6124994653782087483412) (lf 1409359877)) (node (lf 1008911880453079184) (lf 1117004865827602456) (lf 101166076461092) (lf 1008911880453079184)) (node (lf 15235375299) (lf 1144019870682710070) (lf 15235375299) (lf 15235375299)) (node (lf 1108016365720617126) (lf 14496366680) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 647179) (lf 954862086109429812) (lf 101165002719252) (lf 647179)) (node (lf 102816082649251) (lf 837769596718465052) (lf 7674728336952530599984) (lf 102816082649251)) (node (lf 120410416439491) (lf 105558888218688) (lf 120410416439491) (lf 120410416439491)) (node (lf 206716307046488) (lf 6051252706886319079432) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 29139004465157) (lf 17046241291) (lf 8781442895090918227990) (lf 29139004465157)) (node (lf 12550856883) (lf 1144050655263916060) (lf 7969930297422576746566) (lf 12550856883)) (node (lf 14295916739) (lf 139651667640396) (lf 14295916739) (lf 14295916739)) (node (lf 3522845) (lf 8191210127429340741640) (lf 3522845) (lf 3522845))) (node (node (lf 15944730714125) (lf 1116978477548142616) (lf 7969885237237047148570) (lf 15944730714125)) (node (lf 1532061) (lf 1144037462197927980) (lf 1532061) (lf 1532061)) (node (lf 1576312652513853470) (lf 125359358771296) (lf 1576312652513853470) (lf 1576312652513853470)) (node (lf 3457357) (lf 6125039685380314759180) (lf 3457357) (lf 3457357)))) (node (node (node (lf 13221798021) (lf 125353654517784) (lf 6493947549655459119124) (lf 13221798021)) (node (lf 1351717) (lf 136347495612440) (lf 999900283486847014) (lf 1351717)) (node (lf 954875284410613892) (lf 8855464076158700388406) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 13503521126143398363182) (lf 8190984947447971807240) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 1695879) (lf 918834388870463542) (lf 8781541973183208931348) (lf 1695879)) (node (lf 11611234445) (lf 954848888547246108) (lf 972885284000301124) (lf 11611234445)) (node (lf 112713566560397) (lf 1080983770222166080) (lf 112713566560397) (lf 112713566560397)) (node (lf 3219847) (lf 6493992579054663139336) (lf 3219847) (lf 3219847))) (node (node (lf 30238650343447) (lf 123154631229526) (lf 7453376400973216923670) (lf 30238650343447)) (node (lf 828761849185206420) (lf 8412535047308448284716) (lf 1071971067906293840) (lf 828761849185206420)) (node (lf 117112082825364) (lf 14227783764) (lf 117112082825364) (lf 117112082825364)) (node (lf 3195179) (lf 7969903241739952013320) (lf 3195179) (lf 3195179))) (node (node (lf 10537312397) (lf 1116987273641295896) (lf 765699904562872352) (lf 10537312397)) (node (lf 106115691372719) (lf 1080966177230815284) (lf 106115691372719) (lf 106115691372719)) (node (lf 53332690018337) (lf 9150666049822886068324) (lf 53332690018337) (lf 53332690018337)) (node (lf 3342687) (lf 6272640659568023879692) (lf 3342687) (lf 3342687)))) (node (node (node (lf 9740205143286557491204) (lf 819740903416971292) (lf 7305631310497920057364) (lf 9740205143286557491204)) (node (lf 10847144907794593103878) (lf 1117018059967332376) (lf 909818391173873702) (lf 10847144907794593103878)) (node (lf 1035941177349128326) (lf 17047175240) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 62129856913489) (lf 666607518621007880) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 9731940489) (lf 126456320581734) (lf 8191048005539336503318) (lf 9731940489)) (node (lf 7449600047) (lf 8855392004271011168284) (lf 1071978769453793374) (lf 7449600047)) (node (lf 7449731143) (lf 119860458258504) (lf 7449731143) (lf 7449731143)) (node (lf 3195149) (lf 8781397851398063046664) (lf 3195149) (lf 3195149))) (node (node (lf 18143619768329) (lf 1117015861950873696) (lf 7010483408616565243930) (lf 18143619768329)) (node (lf 105015642841255) (lf 9150449846254446313516) (lf 105015642841255) (lf 105015642841255)) (node (lf 53332287348761) (lf 17047388244) (lf 53332287348761) (lf 53332287348761)) (node (lf 3522869) (lf 7010429357724455305228) (lf 3522869) (lf 3522869))) (node (node (lf 14966595743) (lf 12214255640) (lf 7305793446681575456800) (lf 14966595743)) (node (lf 9371810785588483047582) (lf 9150539922645040398388) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 15369789603) (lf 81373255860236) (lf 15369789603) (lf 15369789603)) (node (lf 3342697) (lf 7674638245168773726220) (lf 3342697) (lf 3342697)))))) (node (node (node (node (node (lf 286725) (lf 3457393) (lf 891813890684928012) (lf 286725)) (node (lf 14966579351) (lf 136351925075992) (lf 7453376406470775062560) (lf 14966579351)) (node (lf 175926223028256) (lf 1026940573888315444) (lf 175926223028256) (lf 175926223028256)) (node (lf 195720049893444) (lf 84672327663636) (lf 195720049893444) (lf 195720049893444))) (node (node (lf 221195) (lf 85771235803164) (lf 8781370836397368541204) (lf 221195)) (node (lf 15503515811) (lf 16107044888) (lf 972868785957175334) (lf 15503515811)) (node (lf 48933703852103) (lf 1026937275756085332) (lf 48933703852103) (lf 48933703852103)) (node (lf 1657386792662138928) (lf 6124994647185017716744) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 11879456905) (lf 136351925231736) (lf 7674566193072293806102) (lf 11879456905)) (node (lf 11745452199) (lf 1026906483659030556) (lf 882809987549134910) (lf 11745452199)) (node (lf 16040730831) (lf 1080980466318344264) (lf 16040730831) (lf 16040730831)) (node (lf 3162383) (lf 7453250292487068925960) (lf 3162383) (lf 3162383))) (node (node (lf 48929945329673) (lf 1117018060974129252) (lf 720660609754202138) (lf 48929945329673)) (node (lf 135801968320663) (lf 1080958476085690412) (lf 135801968320663) (lf 135801968320663)) (node (lf 66526963769429) (lf 131956025983062) (lf 66526963769429) (lf 66526963769429)) (node (lf 3162431) (lf 7969660049559096819724) (lf 3162431) (lf 3162431)))) (node (node (node (lf 1335431) (lf 9059893259) (lf 891789699013197836) (lf 1335431)) (node (lf 87046201075363972919787536) (lf 125351037042712) (lf 747687705076613156) (lf 87046201075363972919787536)) (node (lf 5033730115) (lf 9150666023434607001652) (lf 5033730115) (lf 5033730115)) (node (lf 131407143526599) (lf 12349374500) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 112711552868493) (lf 1035922481624170540) (lf 828759098391920660) (lf 112711552868493)) (node (lf 12416589961) (lf 1144008873821437980) (lf 891806191687614506) (lf 12416589961)) (node (lf 99135754527527676485877828) (lf 15302344804) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 17114800375) (lf 6272586614173472079880) (lf 17114800375) (lf 17114800375))) (node (node (lf 14161207443) (lf 9060401224) (lf 747680008495218710) (lf 14161207443)) (node (lf 16174686383) (lf 125354795368476) (lf 7969930296323065118788) (lf 16174686383)) (node (lf 132506252353743) (lf 1080990361923141704) (lf 132506252353743) (lf 132506252353743)) (node (lf 3490073) (lf 909828288926007304) (lf 3490073) (lf 3490073))) (node (node (lf 120407194820755) (lf 774704900767711256) (lf 891813891624452122) (lf 120407194820755)) (node (lf 12819325107) (lf 11543429164) (lf 12819325107) (lf 12819325107)) (node (lf 122610245066955) (lf 15302606948) (lf 122610245066955) (lf 122610245066955)) (node (lf 3260743) (lf 6272586616372495335436) (lf 3260743) (lf 3260743)))) (node (node (node (lf 4630618117) (lf 9328721944) (lf 7305586274501646270484) (lf 4630618117)) (node (lf 2886000675) (lf 1026937269984591896) (lf 7969885242734605287460) (lf 2886000675)) (node (lf 55531042054213) (lf 116560447045686) (lf 55531042054213) (lf 55531042054213)) (node (lf 62129454243913) (lf 6051162634893771505672) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 81605370723245044590002182) (lf 1026919680415924276) (lf 8191210134026410508308) (lf 81605370723245044590002182)) (node (lf 837765199679471754) (lf 1035930179346415644) (lf 8191246178216592326704) (lf 837765199679471754)) (node (lf 981897982089117834) (lf 139650862219328) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16711876792) (lf 7010483398720960593928) (lf 16711876792) (lf 16711876792))) (node (node (lf 117108525670533) (lf 116557561380948) (lf 999900282413105174) (lf 117108525670533)) (node (lf 6863008549520194945170) (lf 8412526040109193527340) (lf 972886378143219782) (lf 6863008549520194945170)) (node (lf 186922882998340) (lf 125358016593996) (lf 186922882998340) (lf 186922882998340)) (node (lf 3293473) (lf 7969876220142187741192) (lf 3293473) (lf 3293473))) (node (node (lf 1279038238836817932) (lf 864785690750451736) (lf 7674584212968361459744) (lf 1279038238836817932)) (node (lf 1482909) (lf 8855473077860397006892) (lf 1482909) (lf 1482909)) (node (lf 123710025195679) (lf 136354475212896) (lf 123710025195679) (lf 123710025195679)) (node (lf 3391829) (lf 7305631306099873546252) (lf 3391829) (lf 3391829)))) (node (node (node (lf 319495) (lf 1138712) (lf 7453178241490100633620) (lf 319495)) (node (lf 15369281699) (lf 1785880) (lf 855775195645329446) (lf 15369281699)) (node (lf 47833655337027) (lf 131953610063926) (lf 47833655337027) (lf 47833655337027)) (node (lf 140203907735759) (lf 6124985639985762959368) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 1187857) (lf 1035927979182309430) (lf 936830093333495828) (lf 1187857)) (node (lf 792728653582860428) (lf 10469572636) (lf 108864000032838) (lf 792728653582860428)) (node (lf 112713499443340) (lf 1144037463540105280) (lf 112713499443340) (lf 112713499443340)) (node (lf 3326211) (lf 738665112659066888) (lf 3326211) (lf 3326211))) (node (node (lf 84023517546408279848181766) (lf 131950455947350) (lf 8781541974282720559126) (lf 84023517546408279848181766)) (node (lf 170428463505430) (lf 119859251085356) (lf 170428463505430) (lf 170428463505430)) (node (lf 52232641372183) (lf 8486511196778003169364) (lf 52232641372183) (lf 52232641372183)) (node (lf 3178801) (lf 8191327221019652587528) (lf 3178801) (lf 3178801))) (node (node (lf 4228128799) (lf 98961818288152) (lf 792721502327144480) (lf 4228128799)) (node (lf 105015911309487) (lf 1116991671688036404) (lf 105015911309487) (lf 105015911309487)) (node (lf 1585320401054597152) (lf 9150666050922397696102) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3539297) (lf 747674510937079820) (lf 3539297) (lf 3539297))))) (node (node (node (node (lf 286731) (lf 3252619) (lf 101164465848332) (lf 286731)) (node (lf 18144022470681) (lf 105558888153112) (lf 891800694129475616) (lf 18144022470681)) (node (lf 12953575601) (lf 1117012566435889204) (lf 12953575601) (lf 12953575601)) (node (lf 125909316706469) (lf 108861583835156) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 1269899) (lf 1035913685531148316) (lf 7674584206371291693076) (lf 1269899)) (node (lf 100617059360931) (lf 6641602571436743295004) (lf 7969786166841337839658) (lf 100617059360931)) (node (lf 48933166964745) (lf 139652205330516) (lf 48933166964745) (lf 48933166964745)) (node (lf 16175186128) (lf 7010438362724686807048) (lf 16175186128) (lf 16175186128))) (node (node (lf 14027202705) (lf 105562444988480) (lf 8781370837496880168982) (lf 14027202705)) (node (lf 16040452263) (lf 1026940572277702684) (lf 891817186803892286) (lf 16040452263)) (node (lf 14966972615) (lf 136347495612488) (lf 14966972615) (lf 14966972615)) (node (lf 3293455) (lf 765686710423339016) (lf 3293455) (lf 3293455))) (node (node (lf 10330573015638421438472) (lf 15435874315) (lf 7305658335394219212826) (lf 10330573015638421438472)) (node (lf 9076626847213796245654) (lf 112161729380396) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 66526426865689) (lf 139653009899606) (lf 66526426865689) (lf 66526426865689)) (node (lf 3350935) (lf 6051207673089068548108) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1597579) (lf 85770966892568) (lf 8781587004781436207116) (lf 1597579)) (node (lf 123705863938193) (lf 136347495497752) (lf 7969759141945038684196) (lf 123705863938193)) (node (lf 13624713411) (lf 102266795900982) (lf 13624713411) (lf 13624713411)) (node (lf 135805726941351) (lf 13960151120) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 7526974222789667537028) (lf 1116987274648551468) (lf 792714905257377812) (lf 7526974222789667537028)) (node (lf 101166211170440) (lf 981883685282676764) (lf 891813893100847152) (lf 101166211170440)) (node (lf 99135754527527676485861384) (lf 139653413290086) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 17114783927) (lf 7231817306008113594376) (lf 17114783927) (lf 17114783927))) (node (node (lf 1220629) (lf 126452897726536) (lf 7305676347593705472022) (lf 1220629)) (node (lf 16174686381) (lf 8855473069064303984668) (lf 8781623064364780814404) (lf 16174686381)) (node (lf 132506252353681) (lf 2080840) (lf 132506252353681) (lf 132506252353681)) (node (lf 3244315) (lf 101164197412872) (lf 3244315) (lf 3244315))) (node (node (lf 8043492070650799079562) (lf 85766739034136) (lf 7969849208440028119066) (lf 8043492070650799079562)) (node (lf 12550758555) (lf 1008926174841929772) (lf 12550758555) (lf 12550758555)) (node (lf 122060489244874) (lf 139653413552230) (lf 122060489244874) (lf 122060489244874)) (node (lf 3490121) (lf 7231817308207136849932) (lf 3490121) (lf 3490121)))) (node (node (node (lf 11074084997) (lf 116557561364504) (lf 8191029990041315360788) (lf 11074084997)) (node (lf 15235063971) (lf 1117009263874179096) (lf 972867686445547556) (lf 15235063971)) (node (lf 125907840311491) (lf 1026940574022533174) (lf 125907840311491) (lf 125907840311491)) (node (lf 66527500738633) (lf 828739306377019400) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1433745) (lf 1080962875944468532) (lf 7674728321559367811092) (lf 1433745)) (node (lf 24741897609229) (lf 864776896133988380) (lf 972874283515314224) (lf 24741897609229)) (node (lf 42336231399437) (lf 954868679890862144) (lf 42336231399437) (lf 42336231399437)) (node (lf 140203773386943) (lf 7674566185375712411656) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 954848892909928580) (lf 1035944471588290644) (lf 8191210135125922136086) (lf 954848892909928580)) (node (lf 169328347742228) (lf 1144013272941756460) (lf 8191291228506517274698) (lf 169328347742228)) (node (lf 1531272257522401300) (lf 9150666036628746534988) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3162407) (lf 7453376393276635529224) (lf 3162407) (lf 3162407))) (node (node (lf 10805813403) (lf 94563771711512) (lf 7231871362397781671968) (lf 10805813403)) (node (lf 35738356211759) (lf 1144050656337657900) (lf 35738356211759) (lf 35738356211759)) (node (lf 140202699612319) (lf 126459138850916) (lf 140202699612319) (lf 140202699612319)) (node (lf 3539285) (lf 8191075021639542636556) (lf 3539285) (lf 3539285)))) (node (node (node (lf 1368199) (lf 136348770959384) (lf 693635713455046676) (lf 1368199)) (node (lf 15369412773) (lf 1035951066443415576) (lf 882796793409601574) (lf 15369412773)) (node (lf 98531217785703672605851654) (lf 1026926280639807552) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1144046262788341966) (lf 7010429355525432049672) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 5435957261) (lf 1116992772475125814) (lf 1071938082557460500) (lf 5435957261)) (node (lf 4228259887) (lf 112160655638556) (lf 111063023288394) (lf 4228259887)) (node (lf 5436465223) (lf 126456722931776) (lf 5436465223) (lf 5436465223)) (node (lf 3178761) (lf 828753600028393480) (lf 3178761) (lf 3178761))) (node (node (lf 86871553228934) (lf 17046757462) (lf 7969930271034297679894) (lf 86871553228934)) (node (lf 101717107957911) (lf 1080966176693944364) (lf 101717107957911) (lf 101717107957911)) (node (lf 1777753) (lf 8486529211176512684116) (lf 1777753) (lf 1777753)) (node (lf 3309873) (lf 1071931485487693832) (lf 3309873) (lf 3309873))) (node (node (lf 6375596059) (lf 1035926877187244056) (lf 936849888300892192) (lf 6375596059)) (node (lf 140200551866527) (lf 1144026467618357300) (lf 140200551866527) (lf 140200551866527)) (node (lf 123709622460577) (lf 17047683192) (lf 123709622460577) (lf 123709622460577)) (node (lf 3506533) (lf 7305676342096147333132) (lf 3506533) (lf 3506533))))) (node (node (node (node (lf 548899) (lf 3449251) (lf 855760901994168332) (lf 548899)) (node (lf 53330676293661) (lf 12885426200) (lf 7969930276531855818784) (lf 53330676293661)) (node (lf 106115691323553) (lf 125356405981236) (lf 106115691323553) (lf 106115691323553)) (node (lf 125909249589412) (lf 12349259798) (lf 125909249589412) (lf 125909249589412))) (node (node (lf 24740957921293) (lf 1116978478555529244) (lf 828753600833699860) (lf 24740957921293)) (node (lf 12416508069) (lf 7822194192156302082076) (lf 101166479114282) (lf 12416508069)) (node (lf 44535120437257) (lf 131953878499414) (lf 44535120437257) (lf 44535120437257)) (node (lf 16174940336) (lf 7674521149379438624776) (lf 16174940336) (lf 16174940336))) (node (node (lf 1812111379) (lf 1035933476740448320) (lf 7305649325995941199894) (lf 1812111379)) (node (lf 35737416605713) (lf 1117012564825276444) (lf 972881980096708670) (lf 35737416605713)) (node (lf 53331750395977) (lf 1026943867054456904) (lf 53331750395977) (lf 53331750395977)) (node (lf 3162391) (lf 7305703361494888349704) (lf 3162391) (lf 3162391))) (node (node (lf 1270031589472165898) (lf 1117019160754192486) (lf 7010528444612839030810) (lf 1270031589472165898)) (node (lf 12416639157) (lf 981901278542725164) (lf 12416639157) (lf 12416639157)) (node (lf 66526426767385) (lf 16107044950) (lf 66526426767385) (lf 66526426767385)) (node (lf 3506497) (lf 828744804203675660) (lf 3506497) (lf 3506497)))) (node (node (node (lf 7158066364012550996100) (lf 98965106622488) (lf 1071933684510949388) (lf 7158066364012550996100)) (node (lf 1008894837821505680) (lf 1026932871938015256) (lf 7969786163542802956324) (lf 1008894837821505680)) (node (lf 14161600707) (lf 864791188845625398) (lf 14161600707) (lf 14161600707)) (node (lf 1108016365720846502) (lf 118760544075846) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 139275) (lf 864790093830291508) (lf 909828289731313684) (lf 139275)) (node (lf 10994466657705893576714) (lf 8855247889082935050268) (lf 1071957878195994672) (lf 10994466657705893576714)) (node (lf 113813212455107) (lf 1117024661466447984) (lf 113813212455107) (lf 113813212455107)) (node (lf 206716307046488) (lf 7969687068957837836296) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 29139004497941) (lf 136348770959432) (lf 7674638250666331865110) (lf 29139004497941)) (node (lf 132504104607889) (lf 17046929436) (lf 8191264204709729747014) (lf 132504104607889)) (node (lf 1080987069898670224) (lf 116561923440716) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 3391773) (lf 7453340364479616499720) (lf 3391773) (lf 3391773))) (node (node (lf 1286173) (lf 1035913683047514136) (lf 882790196339834906) (lf 1286173)) (node (lf 1581243) (lf 123156845821996) (lf 1581243) (lf 1581243)) (node (lf 999919527894007962) (lf 1117024663613931632) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3293515) (lf 7969687071156861091852) (lf 3293515) (lf 3293515)))) (node (node (node (lf 13221601413) (lf 14630871064) (lf 6051225691885624573972) (lf 13221601413)) (node (lf 12013887651) (lf 125351037157400) (lf 792724800862027814) (lf 12013887651)) (node (lf 125907840311429) (lf 123157516910646) (lf 125907840311429) (lf 125907840311429)) (node (lf 13282196226605860044872) (lf 7453115184498247565320) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 1695883) (lf 864791193073483830) (lf 7969885233938512265236) (lf 1695883)) (node (lf 97318390292645) (lf 105563585773596) (lf 891820490707484740) (lf 97318390292645)) (node (lf 1495239061920055308) (lf 1008926176184107072) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 140203706269886) (lf 8781370829800298774536) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 954862087519248516) (lf 14630871126) (lf 7969876227838769135638) (lf 954862087519248516)) (node (lf 12416622741) (lf 819749695953223724) (lf 972891875701358672) (lf 12416622741)) (node (lf 119311307415701) (lf 1008922871206690900) (lf 119311307415701) (lf 119311307415701)) (node (lf 3309863) (lf 891787499989942280) (lf 3309863) (lf 3309863))) (node (node (lf 88521223348365) (lf 1035922479140667416) (lf 7231889376796291186720) (lf 88521223348365)) (node (lf 1432179319744348190) (lf 119859251150900) (lf 1432179319744348190) (lf 1432179319744348190)) (node (lf 1144037465621381278) (lf 131956697071716) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3211615) (lf 7674584201973245181964) (lf 3211615) (lf 3211615)))) (node (node (node (lf 9739988966106397196292) (lf 810733703893778460) (lf 828750302298767380) (lf 9739988966106397196292)) (node (lf 30239724199971) (lf 1035953265466703896) (lf 8191246172719034187814) (lf 30239724199971)) (node (lf 1035941177349128326) (lf 1523784) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 9372026984762097385646) (lf 7674512142180183867400) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 3288604689) (lf 14631256075) (lf 7010456384819777716246) (lf 3288604689)) (node (lf 7449468971) (lf 8412670146501176623132) (lf 118759604682840) (lf 7449468971)) (node (lf 6375989323) (lf 136352327729216) (lf 6375989323) (lf 6375989323)) (node (lf 3293449) (lf 7674593206973476683784) (lf 3293449) (lf 3293449))) (node (node (lf 18143619768341) (lf 1026943869403299936) (lf 999881587628425238) (lf 18143619768341)) (node (lf 101717107859607) (lf 8412580083304722071596) (lf 101717107859607) (lf 101717107859607)) (node (lf 48934106603545) (lf 1144040763417215060) (lf 48934106603545) (lf 48934106603545)) (node (lf 3424565) (lf 6272559594774731063308) (lf 3424565) (lf 3424565))) (node (node (lf 10805829787) (lf 139650056749080) (lf 1071957877122252832) (lf 10805829787)) (node (lf 9371810785588751548590) (lf 8486457135990288580660) (lf 9371810785588751548590) (lf 9371810785588751548590)) (node (lf 123709555343520) (lf 104462731952136) (lf 123709555343520) (lf 123709555343520)) (node (lf 3211625) (lf 828759097855049740) (lf 3211625) (lf 3211625))))) (node (node (node (node (lf 1204357) (lf 3187075) (lf 7453376395475658784780) (lf 1204357)) (node (lf 53330676293649) (lf 116553870278680) (lf 999887085186564128) (lf 53330676293649)) (node (lf 106115288670369) (lf 1144040761269731380) (lf 106115288670369) (lf 106115288670369)) (node (lf 61029942616103) (lf 108862389141536) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 81000833945388945089052676) (lf 94567060389932) (lf 8781397857995132813332) (lf 81000833945388945089052676)) (node (lf 12416508041) (lf 8486276978811053899804) (lf 7969876238833885413418) (lf 12416508041)) (node (lf 57730333810761) (lf 131956026589296) (lf 57730333810761) (lf 57730333810761)) (node (lf 1859795) (lf 8781325793804024987656) (lf 1859795) (lf 1859795))) (node (node (lf 12013707411) (lf 1116998270033264704) (lf 6494001593950499291158) (lf 12013707411)) (node (lf 11216124826914795126800) (lf 123155772080156) (lf 7969885260326791331908) (lf 11216124826914795126800)) (node (lf 101553901283135817486237712) (lf 1035953265466703944) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 3293463) (lf 792708308187611144) (lf 3293463) (lf 3293463))) (node (node (lf 102814874558611) (lf 2080775) (lf 8191120065332397817882) (lf 102814874558611)) (node (lf 12953526453) (lf 1144030865128063020) (lf 12953526453) (lf 12953526453)) (node (lf 136354476007636) (lf 1035951074228093024) (lf 136354476007636) (lf 136354476007636)) (node (lf 3195205) (lf 7674521151578461880332) (lf 3195205) (lf 3195205)))) (node (node (node (lf 2483101701) (lf 12483387416) (lf 6272568606372032331796) (lf 2483101701)) (node (lf 1008911880453062800) (lf 139651667558424) (lf 7305793448880598712356) (lf 1008911880453062800)) (node (lf 1613893) (lf 1035927976699035702) (lf 1613893) (lf 1613893)) (node (lf 62129454243941) (lf 5460866824533992112136) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 385031) (lf 954862086377865268) (lf 1071957876316946452) (lf 385031)) (node (lf 6862972516324592599178) (lf 7822239228152575868956) (lf 7969876242132420296752) (lf 6862972516324592599178)) (node (lf 8043708269824413548682) (lf 1008911876090298432) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 136905775325369) (lf 6125039683181291503624) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 46732801187861) (lf 17046790216) (lf 882806692101259286) (lf 46732801187861)) (node (lf 12282388643) (lf 810742495758942252) (lf 8191291226307494019142) (lf 12282388643)) (node (lf 14295916691) (lf 14631403596) (lf 14295916691) (lf 14295916691)) (node (lf 3178785) (lf 855758702970912776) (lf 3178785) (lf 3178785))) (node (node (lf 18143888187405) (lf 139648445939736) (lf 972862188887408666) (lf 18143888187405)) (node (lf 1581237) (lf 125355869110316) (lf 1581237) (lf 1581237)) (node (lf 1576312652513787934) (lf 1144039664710877280) (lf 1576312652513787934) (lf 1576312652513787934)) (node (lf 3490125) (lf 6272613637970259607564) (lf 3490125) (lf 3490125)))) (node (node (node (lf 7231862348606289805445) (lf 126452897726488) (lf 828747003763834900) (lf 7231862348606289805445)) (node (lf 29140078338083) (lf 17046355992) (lf 101166210678822) (lf 29140078338083)) (node (lf 1026932878448541828) (lf 1144039661892304950) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 13503521126143398363182) (lf 630578721601978376) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 1433759) (lf 100064618528822) (lf 7674755343157132083220) (lf 1433759)) (node (lf 11879686309) (lf 85767678918684) (lf 107764488405060) (lf 11879686309)) (node (lf 114912724033677) (lf 8412724209487914467392) (lf 114912724033677) (lf 114912724033677)) (node (lf 3227907) (lf 7305649318299359805448) (lf 3227907) (lf 3227907))) (node (node (lf 47832447000599) (lf 125353386082390) (lf 7674737329858134196246) (lf 47832447000599)) (node (lf 1499191) (lf 8486322023603420708908) (lf 999917871512141912) (lf 1499191)) (node (lf 118761551593620) (lf 1117009263874195540) (lf 118761551593620) (lf 118761551593620)) (node (lf 3244331) (lf 8191264170624869285896) (lf 3244331) (lf 3244331))) (node (node (lf 720662262378037388) (lf 139649519812632) (lf 7231916398394055458848) (lf 720662262378037388)) (node (lf 106115691372703) (lf 981890283963154484) (lf 106115691372703) (lf 106115691372703)) (node (lf 53332689952801) (lf 1144046262049177700) (lf 53332689952801) (lf 53332689952801)) (node (lf 3408225) (lf 6494001588452941152268) (lf 3408225) (lf 3408225)))) (node (node (node (lf 9731907717) (lf 102265051504668) (lf 7453205263087864905748) (lf 9731907717)) (node (lf 10847144912192639614982) (lf 139653278367768) (lf 8781559997477323096102) (lf 10847144912192639614982)) (node (lf 44535120453701) (lf 112162668986444) (lf 44535120453701) (lf 44535120453701)) (node (lf 62129856913457) (lf 8781316786604770230280) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 10805715085) (lf 1523723) (lf 6125039690877872898070) (lf 10805715085)) (node (lf 11879702699) (lf 9150539909450900865052) (lf 130854232637544) (lf 11879702699)) (node (lf 7449862223) (lf 1117004865827602504) (lf 7449862223) (lf 7449862223)) (node (lf 3244301) (lf 6494019600652427411464) (lf 3244301) (lf 3244301))) (node (node (lf 48930482233367) (lf 1035953267681312868) (lf 7231844337501482516506) (lf 48930482233367)) (node (lf 105015642841239) (lf 954857684640268332) (lf 105015642841239) (lf 105015642841239)) (node (lf 66526426882121) (lf 1144050659022012500) (lf 66526426882121) (lf 66526426882121)) (node (lf 3359031) (lf 7231790286609372577804) (lf 3359031) (lf 3359031))) (node (node (lf 10671579287) (lf 12482838552) (lf 7674728328156437577760) (lf 10671579287)) (node (lf 9371806279240076607646) (lf 1144030865664933940) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 15504007363) (lf 12349177868) (lf 15504007363) (lf 15504007363)) (node (lf 3285391) (lf 7969786150348663422988) (lf 3285391) (lf 3285391)))))) (node (node (node (node (node (lf 548869) (lf 3482023) (lf 909828289194442764) (lf 548869)) (node (lf 14966841503) (lf 17047175192) (lf 7674737335355692335136) (lf 14966841503)) (node (lf 1441187619047604256) (lf 1035947773143072820) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 195720049893412) (lf 87970862596116) (lf 195720049893412) (lf 195720049893412))) (node (node (lf 352267) (lf 119857237549084) (lf 6272631656766815633428) (lf 352267)) (node (lf 12282355879) (lf 16643981336) (lf 828759099868315690) (lf 12282355879)) (node (lf 57729796874311) (lf 1035944475010842708) (lf 57729796874311) (lf 57729796874311)) (node (lf 1657386792661942320) (lf 6272568599774962565128) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 14026940553) (lf 17047175179) (lf 7969714098252183502870) (lf 14026940553)) (node (lf 12819226795) (lf 10469687324) (lf 7674737351848366751806) (lf 12819226795)) (node (lf 13893198023) (lf 139652204494920) (lf 13893198023) (lf 13893198023)) (node (lf 3211535) (lf 7674611221371986198536) (lf 3211535) (lf 3211535))) (node (node (lf 48930482233353) (lf 139653278367751) (lf 7305649328194964455450) (lf 48930482233353)) (node (lf 7010591510958326464662) (lf 1116987273641525292) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 53332287332377) (lf 15033172054) (lf 53332287332377) (lf 53332287332377)) (node (lf 3244351) (lf 666609717644263436) (lf 3244351) (lf 3244351)))) (node (node (node (lf 1597575) (lf 94567060045835) (lf 8781541968785162420236) (lf 1597575)) (node (lf 87046201075363972785569808) (lf 126450682888216) (lf 828755800930730020) (lf 87046201075363972785569808)) (node (lf 5033746499) (lf 1144046258827952180) (lf 5033746499) (lf 5033746499)) (node (lf 131407143526567) (lf 12349390886) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 112711552835717) (lf 11543085063) (lf 7305703368091958116372) (lf 112711552835717)) (node (lf 828759099600830600) (lf 6715425576528734748700) (lf 8781541985277836836906) (lf 828759099600830600)) (node (lf 99135164195684672269221896) (lf 139653279072356) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16712130791) (lf 6493947543058389352456) (lf 16712130791) (lf 16712130791))) (node (node (lf 12013756563) (lf 9328836680) (lf 8781397859094644441110) (lf 12013756563)) (node (lf 132504104607919) (lf 8855464061865049227292) (lf 8191291225207982391364) (lf 132504104607919)) (node (lf 132506252353741) (lf 1117019159478976584) (lf 132506252353741) (lf 132506252353741)) (node (lf 3522841) (lf 936849886690279432) (lf 3522841) (lf 3522841))) (node (node (lf 120409073901723) (lf 810733698323546136) (lf 909828290133966874) (lf 120409073901723)) (node (lf 12819325099) (lf 1080958476085805100) (lf 12819325099) (lf 12819325099)) (node (lf 122610245066907) (lf 1080989269525135460) (lf 122610245066907) (lf 122610245066907)) (node (lf 3293511) (lf 6493947545257412608012) (lf 3293511) (lf 3293511)))) (node (node (node (lf 2483200005) (lf 112159246352408) (lf 7453160227091591118868) (lf 2483200005)) (node (lf 11208532131) (lf 1035944469373550616) (lf 8191246171619522560036) (lf 11208532131)) (node (lf 55531042086981) (lf 1026920777310191670) (lf 55531042086981) (lf 55531042086981)) (node (lf 66527500755017) (lf 6124949611188743929864) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 1187979) (lf 1035926879402246196) (lf 855765300040679444) (lf 1187979)) (node (lf 1417261) (lf 12483526684) (lf 891809490222497840) (lf 1417261)) (node (lf 1679437) (lf 8265060184905422045248) (lf 1679437) (lf 1679437)) (node (lf 140204310388959) (lf 7231844327605877866504) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 117110136348821) (lf 119860995612756) (lf 101165136936982) (lf 117110136348821)) (node (lf 1482805) (lf 98967589650476) (lf 8781623065464292442182) (lf 1482805)) (node (lf 186922882998292) (lf 131955086458956) (lf 186922882998292) (lf 186922882998292)) (node (lf 3326241) (lf 8191237149027105013768) (lf 3326241) (lf 3326241))) (node (node (lf 1279039888305586188) (lf 94562832187416) (lf 738678306798600224) (lf 1279039888305586188)) (node (lf 1417373) (lf 136350985551916) (lf 1417373) (lf 1417373)) (node (lf 140202833862863) (lf 17047486560) (lf 140202833862863) (lf 140202833862863)) (node (lf 3424597) (lf 7453205258689818394636) (lf 3424597) (lf 3424597)))) (node (node (node (lf 581639) (lf 131950455947288) (lf 7674539170375017906196) (lf 581639)) (node (lf 125905692565667) (lf 131956025983000) (lf 8781505954281794551846) (lf 125905692565667)) (node (lf 47834058006599) (lf 136351656640566) (lf 47834058006599) (lf 47834058006599)) (node (lf 140203907735727) (lf 6272559592575707807752) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1140957193) (lf 12214919222) (lf 8781587009179482718228) (lf 1140957193)) (node (lf 1433647) (lf 1116978477548503068) (lf 1071965575314260038) (lf 1433647)) (node (lf 114362968211596) (lf 125357211287616) (lf 114362968211596) (lf 114362968211596)) (node (lf 3482023) (lf 8781388844198808289288) (lf 3482023) (lf 3482023))) (node (node (lf 84023517546408279781031942) (lf 131950724382806) (lf 7674755344256643710998) (lf 84023517546408279781031942)) (node (lf 170427993604118) (lf 1026922981165400108) (lf 170427993604118) (lf 170427993604118)) (node (lf 1540282755513507910) (lf 123159530176596) (lf 1540282755513507910) (lf 1540282755513507910)) (node (lf 3211569) (lf 972852293282758664) (lf 3211569) (lf 3211569))) (node (node (lf 6375612447) (lf 119858847449112) (lf 882806692772347936) (lf 6375612447)) (node (lf 105015911309471) (lf 139650056912948) (lf 105015911309471) (lf 105015911309471)) (node (lf 123710025179345) (lf 1144046262183395430) (lf 123710025179345) (lf 123710025179345)) (node (lf 3391845) (lf 8781397853597086302220) (lf 3391845) (lf 3391845))))) (node (node (node (node (lf 548875) (lf 3375481) (lf 1071957875780075532) (lf 548875)) (node (lf 35736342749209) (lf 119859652853784) (lf 8781541979780278698016) (lf 35736342749209)) (node (lf 12953575585) (lf 139652607934516) (lf 12953575585) (lf 12953575585)) (node (lf 15369781444) (lf 114359142055956) (lf 15369781444) (lf 15369781444))) (node (node (lf 1400971) (lf 10470088732) (lf 738671709728833556) (lf 1400971)) (node (lf 127005875298467) (lf 7084324429206577840156) (lf 792726999885283370) (lf 127005875298467)) (node (lf 57729259986953) (lf 125356808634454) (lf 57729259986953) (lf 57729259986953)) (node (lf 16175186096) (lf 7231799291609604079624) (lf 16175186096) (lf 16175186096))) (node (node (lf 7674638256168252833928) (lf 105562176667712) (lf 6272631657866327261206) (lf 7674638256168252833928)) (node (lf 16040583343) (lf 1035947771532460060) (lf 8781541996272953114686) (lf 16040583343)) (node (lf 16040714439) (lf 1785928) (lf 16040714439) (lf 16040714439)) (node (lf 3326223) (lf 8781415865796572561416) (lf 3326223) (lf 3326223))) (node (node (lf 1269787) (lf 15436177510) (lf 747682207518474266) (lf 1269787)) (node (lf 9076653869361651826838) (lf 8855355984270085161004) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 66526963769417) (lf 15301640278) (lf 66526963769417) (lf 66526963769417)) (node (lf 3408193) (lf 6124994649384040972300) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1335443) (lf 85771235328024) (lf 8191327223218675843084) (lf 1335443)) (node (lf 123708011454621) (lf 17046241304) (lf 765702103586127908) (lf 123708011454621)) (node (lf 14161584323) (lf 1035930181091246134) (lf 14161584323) (lf 14161584323)) (node (lf 131407143297191) (lf 14497022040) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 7527046280383705464964) (lf 1116987274916986924) (lf 8781442893991406600212) (lf 7527046280383705464964)) (node (lf 101166882275464) (lf 8412526031313100505116) (lf 972878686393663536) (lf 101166882275464)) (node (lf 1663051) (lf 16107651184) (lf 1663051) (lf 1663051)) (node (lf 16577781943) (lf 7305604282303086018568) (lf 16577781943) (lf 16577781943))) (node (node (lf 29138736029715) (lf 1105992) (lf 765694407004733462) (lf 29138736029715)) (node (lf 12953460881) (lf 1144040759659118620) (lf 999906876395864132) (lf 12953460881)) (node (lf 1080987069898670284) (lf 1117024657037197384) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 3277083) (lf 1071957875511640072) (lf 3277083) (lf 3277083))) (node (node (lf 8043618172539944263818) (lf 85767678558232) (lf 8191210137324945391642) (lf 8043618172539944263818)) (node (lf 105015911276699) (lf 14631141420) (lf 105015911276699) (lf 105015911276699)) (node (lf 122060489244826) (lf 16107913328) (lf 122060489244826) (lf 122060489244826)) (node (lf 3162443) (lf 7305604284502109274124) (lf 3162443) (lf 3162443)))) (node (node (node (lf 13221568645) (lf 9060401176) (lf 675621314945531924) (lf 13221568645)) (node (lf 11476983971) (lf 139652204494872) (lf 999889284209819684) (lf 11476983971)) (node (lf 125908377182403) (lf 1035947773277290550) (lf 125908377182403) (lf 125908377182403)) (node (lf 66528037642313) (lf 7010393326728413020168) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 1695889) (lf 1116991672695062580) (lf 882786897804951572) (lf 1695889)) (node (lf 26941055082509) (lf 981890282352541724) (lf 8781623053369664536624) (lf 26941055082509)) (node (lf 44535388872717) (lf 116561118134336) (lf 44535388872717) (lf 44535388872717)) (node (lf 140204243271902) (lf 7969714090555602108424) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 954862087519248530) (lf 14228185172) (lf 7305793441184017317910) (lf 954862087519248530)) (node (lf 169328347742228) (lf 837769597792206892) (lf 972888577166475338) (lf 169328347742228)) (node (lf 119311307530437) (lf 1144046260438564940) (lf 119311307530437) (lf 119311307530437)) (node (lf 3211559) (lf 7674737322161552801800) (lf 3211559) (lf 3211559))) (node (node (lf 86322065875085) (lf 119858310512664) (lf 7305658338692754096160) (lf 86322065875085)) (node (lf 35738356211743) (lf 7822239241346715402292) (lf 35738356211743) (lf 35738356211743)) (node (lf 1144037465621479630) (lf 8855473108646722584676) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3359063) (lf 720652913172807692) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1630343) (lf 17046757400) (lf 8781343814799604269076) (lf 1630343)) (node (lf 15369281669) (lf 15033171992) (lf 7453376409769309945894) (lf 15369281669)) (node (lf 98531217821735768226848774) (lf 12886425664) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1144046262788341934) (lf 7231790284410349322248) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 2214731785) (lf 12483387464) (lf 5903651740395191353366) (lf 2214731785)) (node (lf 7449485359) (lf 1144026466007744540) (lf 972891881070067792) (lf 7449485359)) (node (lf 6376005711) (lf 8855473088855513284672) (lf 6376005711) (lf 6376005711)) (node (lf 3211529) (lf 7231871349203642138632) (lf 3211529) (lf 3211529))) (node (node (lf 100065692762246) (lf 1785867) (lf 936831192845123606) (lf 100065692762246)) (node (lf 105015777091751) (lf 1116994973712973868) (lf 105015777091751) (lf 105015777091751)) (node (lf 53332287348821) (lf 125358553464916) (lf 53332287348821) (lf 53332287348821)) (node (lf 3326257) (lf 5682263784414951669772) (lf 3326257) (lf 3326257))) (node (node (lf 4228112407) (lf 12080021528) (lf 972878685319921696) (lf 4228112407)) (node (lf 140200551833775) (lf 954862082821095476) (lf 140200551833775) (lf 140200551833775)) (node (lf 123709958062288) (lf 81372987424776) (lf 123709958062288) (lf 123709958062288)) (node (lf 3539301) (lf 7453250294686092181516) (lf 3539301) (lf 3539301))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473785) (lf 7305793435686459179020) (lf 77978150488493595035746308)) (node (lf 35736342700049) (lf 1080969471201902616) (lf 936836690403262496) (lf 35736342700049)) (node (lf 12953526449) (lf 9150611980239078457396) (lf 12953526449) (lf 12953526449)) (node (lf 15369535652) (lf 114359276273686) (lf 15369535652) (lf 15369535652))) (node (node (lf 42334217707533) (lf 819749699509993516) (lf 7305658332095684329492) (lf 42334217707533)) (node (lf 11208532105) (lf 981879287236100124) (lf 1071957877793341482) (lf 11208532105)) (node (lf 57730333745221) (lf 17047175254) (lf 57730333745221) (lf 57730333745221)) (node (lf 2023651) (lf 7969669054559328321544) (lf 2023651) (lf 2023651))) (node (node (lf 1812127763) (lf 12885426187) (lf 7674584207470803320854) (lf 1812127763)) (node (lf 62126769446957) (lf 139652607737884) (lf 1071961172301643838) (lf 62126769446957)) (node (lf 62127843418185) (lf 15033172040) (lf 62127843418185) (lf 62127843418185)) (node (lf 3211543) (lf 7453277314084833198088) (lf 3211543) (lf 3211543))) (node (node (lf 1270031589404983306) (lf 139653412905062) (lf 7305676349792728727578) (lf 1270031589404983306)) (node (lf 12953526455) (lf 8486457131592242069548) (lf 12953526455) (lf 12953526455)) (node (lf 136904298930389) (lf 16643981398) (lf 136904298930389) (lf 136904298930389)) (node (lf 3522881) (lf 7231799293808627335180) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1089541) (lf 98965375057944) (lf 5682272796012252938260) (lf 1089541)) (node (lf 1008911880453079196) (lf 13690830872) (lf 792723701350400036) (lf 1008911880453079196)) (node (lf 15235342531) (lf 981890284097372214) (lf 15235342531) (lf 15235342531)) (node (lf 1071983720075411622) (lf 13288407110) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 253963) (lf 98965106786356) (lf 936849887495585812) (lf 253963)) (node (lf 10994466657705893576714) (lf 9150395794262824747036) (lf 7969849220534656024624) (lf 10994466657705893576714)) (node (lf 120410416455883) (lf 139654621249656) (lf 120410416455883) (lf 120410416455883)) (node (lf 25233924200) (lf 8191047997842755108872) (lf 25233924200) (lf 25233924200))) (node (node (lf 46731190542357) (lf 17046241287) (lf 7969786155846221561878) (lf 46731190542357)) (node (lf 8855301943827497320592) (lf 9150666010240467468316) (lf 909835983359918150) (lf 8855301943827497320592)) (node (lf 1080987069898653840) (lf 13690912844) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 3440925) (lf 7674701293364533772296) (lf 3440925) (lf 3440925))) (node (node (lf 18143888236565) (lf 10469212184) (lf 7453376403172240179226) (lf 18143888236565)) (node (lf 1532085) (lf 8855446056262632734764) (lf 1532085) (lf 1532085)) (node (lf 1826911) (lf 139654621511800) (lf 1826911) (lf 1826911)) (node (lf 3342667) (lf 693631315408535564) (lf 3342667) (lf 3342667)))) (node (node (node (lf 11074183301) (lf 123154362794008) (lf 6125012668180596998164) (lf 11074183301)) (node (lf 15235113123) (lf 126450683002904) (lf 936849888703545382) (lf 15235113123)) (node (lf 125908377182341) (lf 8486529194683838267446) (lf 125908377182341) (lf 125908377182341)) (node (lf 13282196226605860028488) (lf 7674476113383164837896) (lf 13282196226605860028488) (lf 13282196226605860028488))) (node (node (lf 1302663) (lf 864791193341919286) (lf 8191246162823429537812) (lf 1302663)) (node (lf 11879686315) (lf 8855301932278463594524) (lf 909834889216999492) (lf 11879686315)) (node (lf 114912724082885) (lf 1026940574693621824) (lf 114912724082885) (lf 114912724082885)) (node (lf 3187075) (lf 6125057697579801018376) (lf 3187075) (lf 3187075))) (node (node (lf 1237015) (lf 123154362794070) (lf 8191237156723686408214) (lf 1237015)) (node (lf 101716973625493) (lf 981884785868062764) (lf 8781623070961850581072) (lf 101716973625493)) (node (lf 118761551708356) (lf 1026937269984608340) (lf 118761551708356) (lf 118761551708356)) (node (lf 3326247) (lf 8781541966586139164680) (lf 3326247) (lf 3326247))) (node (node (lf 10805813397) (lf 11543085080) (lf 7305676353091263610912) (lf 10805813397)) (node (lf 106115691405495) (lf 1026922981702271028) (lf 106115691405495) (lf 106115691405495)) (node (lf 1144036915530023070) (lf 136354743648356) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3277151) (lf 7969732107153134878732) (lf 3277151) (lf 3277151)))) (node (node (node (lf 79791760533807327459983364) (lf 810733704162213916) (lf 7010483405318030360596) (lf 79791760533807327459983364)) (node (lf 56628540203047) (lf 15301640216) (lf 891803992664358950) (lf 56628540203047)) (node (lf 126457193447558) (lf 131953878499400) (lf 126457193447558) (lf 126457193447558)) (node (lf 1144045712428351662) (lf 7969660047360073564168) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 5436088337) (lf 14631256203) (lf 7305604289999667413014) (lf 5436088337)) (node (lf 4228243495) (lf 8486457122796149047324) (lf 1071975470918910040) (lf 4228243495)) (node (lf 7449731147) (lf 17047224384) (lf 7449731147) (lf 7449731147)) (node (lf 3326217) (lf 7969741112153366380552) (lf 3326217) (lf 3326217))) (node (node (lf 13745439023113) (lf 1035951068658057312) (lf 6272613645666841002010) (lf 13745439023113)) (node (lf 135802102669479) (lf 8486367059599694495788) (lf 135802102669479) (lf 135802102669479)) (node (lf 53332287348809) (lf 131955623329876) (lf 53332287348809) (lf 53332287348809)) (node (lf 3473717) (lf 6493920523659648335884) (lf 3473717) (lf 3473717))) (node (node (lf 10805829783) (lf 918834384642424856) (lf 7969849211738563002400) (lf 10805829783)) (node (lf 9371810785588751548574) (lf 116560312827956) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 15504023779) (lf 108860778528776) (lf 15504023779) (lf 15504023779)) (node (lf 3228009) (lf 7010555458514021908492) (lf 3228009) (lf 3228009))))) (node (node (node (node (lf 1335429) (lf 3219847) (lf 7674737324360576057356) (lf 1335429)) (node (lf 87045020344130017658339344) (lf 5771952152) (lf 1071944679627227168) (lf 87045020344130017658339344)) (node (lf 869299194036617376) (lf 131953475846196) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 57731273252903) (lf 114359947362336) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 81000834017446539126980612) (lf 94567328825388) (lf 6494019607249497178132) (lf 81000834017446539126980612)) (node (lf 12416589989) (lf 94568469331996) (lf 7674737340853250474026) (lf 12416589989)) (node (lf 48933703852041) (lf 136354073100408) (lf 48933703852041) (lf 48933703852041)) (node (lf 1859763) (lf 5903651732698609958920) (lf 1859763) (lf 1859763))) (node (node (lf 14161191059) (lf 139650862768192) (lf 828753600967917590) (lf 14161191059)) (node (lf 11216124835161333678096) (lf 8855446047466539712540) (lf 8191246189211708604484) (lf 11216124835161333678096)) (node (lf 101553901350691461298454544) (lf 15301640264) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 3326231) (lf 855785093397463048) (lf 3326231) (lf 3326231))) (node (node (lf 120407060603027) (lf 2080779) (lf 8781415875692177211418) (lf 120407060603027)) (node (lf 16711622837) (lf 119858310856748) (lf 16711622837) (lf 16711622837)) (node (lf 16644776148) (lf 15034171488) (lf 16644776148) (lf 16644776148)) (node (lf 3162439) (lf 7969669056758351577100) (lf 3162439) (lf 3162439)))) (node (node (node (lf 4630585349) (lf 105562176487448) (lf 6493929535256949604372) (lf 4630585349)) (node (lf 1335331) (lf 116554004594712) (lf 7674728330355460833316) (lf 1335331)) (node (lf 42336097181763) (lf 12214403126) (lf 42336097181763) (lf 42336097181763)) (node (lf 66527500755045) (lf 5534653800828964536328) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 385055) (lf 98965106901044) (lf 7305766418486741418004) (lf 385055)) (node (lf 783720904639398026) (lf 100066027552796) (lf 882802290967740464) (lf 783720904639398026)) (node (lf 927853687049044106) (lf 1035933474257174592) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 16712122584) (lf 6272613635771236352008) (lf 16712122584) (lf 16712122584))) (node (node (lf 83418980732527781374738436) (lf 112159514869836) (lf 891813891356016662) (lf 83418980732527781374738436)) (node (lf 12282388627) (lf 7527082324569524437036) (lf 936857581124190278) (lf 12282388627)) (node (lf 14698569923) (lf 1080983771027472460) (lf 14698569923) (lf 14698569923)) (node (lf 3211553) (lf 7305793433487435923464) (lf 3211553) (lf 3211553))) (node (node (lf 10477894764999764770828) (lf 810742494416699416) (lf 6125057710773940551712) (lf 10477894764999764770828)) (node (lf 1581229) (lf 8855464070661142249516) (lf 1581229) (lf 1581229)) (node (lf 12913153249393488019486) (lf 126458870415456) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3178833) (lf 828750301761896460) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1105927) (lf 126453166161944) (lf 7010456383720266088468) (lf 1105927)) (node (lf 55528894341157) (lf 123159932829720) (lf 1071957877524906022) (lf 55528894341157)) (node (lf 1026937276495052932) (lf 126456051843126) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 140203907735783) (lf 5534689829625983565832) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1695903) (lf 1008906381149601846) (lf 8191264177221939052564) (lf 1695903)) (node (lf 97318390243469) (lf 119857237000220) (lf 936857586492899398) (lf 97318390243469)) (node (lf 114362968260804) (lf 8486511185782886891584) (lf 114362968260804) (lf 114362968260804)) (node (lf 3252619) (lf 7453223270889304653832) (lf 3252619) (lf 3252619))) (node (node (lf 47832446984211) (lf 125353654517846) (lf 7969885235038023893014) (lf 47832446984211)) (node (lf 34638307581975) (lf 100067101294636) (lf 1071975465952804952) (lf 34638307581975)) (node (lf 52232775721031) (lf 139652204511316) (lf 52232775721031) (lf 52232775721031)) (node (lf 3309867) (lf 7969930263337716285448) (lf 3309867) (lf 3309867))) (node (node (lf 1302559) (lf 819754091852234776) (lf 7305703374689027883040) (lf 1302559)) (node (lf 140200686117047) (lf 105565196386356) (lf 140200686117047) (lf 140200686117047)) (node (lf 1585320401457315920) (lf 131956831289446) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3440993) (lf 7305658327697637818380) (lf 3440993) (lf 3440993)))) (node (node (node (lf 79174032212100) (lf 954848891969896476) (lf 7674566191972782178324) (lf 79174032212100)) (node (lf 10847144912193109417990) (lf 15435874328) (lf 936839988938145830) (lf 10847144912193109417990)) (node (lf 48933166964805) (lf 13691732044) (lf 48933166964805) (lf 48933166964805)) (node (lf 62129856716849) (lf 5682272789415183171592) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 11879456909) (lf 1523851) (lf 828750302432985110) (lf 11879456909)) (node (lf 11879702695) (lf 1144030864054321180) (lf 7305793463174249873470) (lf 11879702695)) (node (lf 14027448523) (lf 116554004594760) (lf 14027448523) (lf 14027448523)) (node (lf 3260685) (lf 7010528434717234380808) (lf 3260685) (lf 3260685))) (node (node (lf 48929945346057) (lf 1035953267949748324) (lf 7305631313796454940698) (lf 48929945346057)) (node (lf 105015642742935) (lf 94563771940908) (lf 105015642742935) (lf 105015642742935)) (node (lf 48934106505241) (lf 123159932829782) (lf 48934106505241) (lf 48934106505241)) (node (lf 3424567) (lf 7305577262904345001996) (lf 3424567) (lf 3424567))) (node (node (lf 12819095707) (lf 14631256088) (lf 7969876233336327274528) (lf 12819095707)) (node (lf 1581121) (lf 119858847727668) (lf 1581121) (lf 1581121)) (node (lf 15504007331) (lf 108861046964236) (lf 15504007331) (lf 15504007331)) (node (lf 3309935) (lf 792710507210866700) (lf 3309935) (lf 3309935)))))) (node (node (node (node (node (lf 155655) (lf 3506545) (lf 936849886958714892) (lf 155655)) (node (lf 8191210140627843104918) (lf 105557948629016) (lf 7969885240535582031904) (lf 8191210140627843104918)) (node (lf 175926222913568) (lf 14631206964) (lf 175926222913568) (lf 175926222913568)) (node (lf 195719848296484) (lf 90169885884436) (lf 195719848296484) (lf 195719848296484))) (node (node (lf 614411) (lf 1008892087498440732) (lf 6493992585651732906004) (lf 614411)) (node (lf 15503581351) (lf 2080792) (lf 7010555475006696325162) (lf 15503581351)) (node (lf 44535120453641) (lf 14228602964) (lf 44535120453641) (lf 44535120453641)) (node (lf 1657386792259289136) (lf 6493929528659879837704) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 11879587985) (lf 17047175307) (lf 8191075027137100775446) (lf 11879587985)) (node (lf 16040452267) (lf 1116978477548617756) (lf 7969885257028256448574) (lf 16040452267)) (node (lf 14966972619) (lf 123151745466440) (lf 14966972619) (lf 14966972619)) (node (lf 3244303) (lf 7969759126551875895304) (lf 3244303) (lf 3244303))) (node (node (lf 10330573015638421454868) (lf 139653278367755) (lf 738675008263716890) (lf 10330573015638421454868)) (node (lf 9076653869361651925158) (lf 918828887755554860) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 66526426865737) (lf 1080987063388209238) (lf 66526426865737) (lf 66526426865737)) (node (lf 3277119) (lf 8781316788803793485836) (lf 3277119) (lf 3277119)))) (node (node (node (lf 1204363) (lf 123154362793995) (lf 909804097522712588) (lf 1204363)) (node (lf 123705863954589) (lf 589848) (lf 7010528450110397169700) (lf 123705863954589)) (node (lf 1450199766641705027) (lf 864793395250855990) (lf 1450199766641705027) (lf 1450199766641705027)) (node (lf 127008828350631) (lf 12349423658) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 112711552966797) (lf 11543085067) (lf 7674638249566820237332) (lf 112711552966797)) (node (lf 101166882275492) (lf 837768497206820892) (lf 972870984980430890) (lf 101166882275492)) (node (lf 99135754527523827993837576) (lf 15436562534) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 16712130743) (lf 828747002958528520) (lf 16712130743) (lf 16712130743))) (node (node (lf 14161240211) (lf 14630871112) (lf 6494019608349008805910) (lf 14161240211)) (node (lf 12953460909) (lf 1144039660147474460) (lf 936856481612562500) (lf 12953460909)) (node (lf 123709085556881) (lf 16107044936) (lf 123709085556881) (lf 123709085556881)) (node (lf 3162395) (lf 972878683709308936) (lf 3162395) (lf 3162395))) (node (node (lf 120409073868947) (lf 819740897712504856) (lf 972878684917268506) (lf 120409073868947)) (node (lf 12819325083) (lf 1116987273641639980) (lf 12819325083) (lf 12819325083)) (node (lf 122610245001371) (lf 139653279334500) (lf 122610245001371) (lf 122610245001371)) (node (lf 3342663) (lf 828747003226963980) (lf 3342663) (lf 3342663)))) (node (node (node (lf 9463472261) (lf 112159514787864) (lf 7674521155976508391444) (lf 9463472261)) (node (lf 11476967587) (lf 14227767320) (lf 891802893152731172) (lf 11476967587)) (node (lf 97926090784102505085681668) (lf 12214517814) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 66528037642341) (lf 6272523563778688778248) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 1187975) (lf 12080701492) (lf 7305793440084505690132) (lf 1187975)) (node (lf 26941055131685) (lf 1116994972639232028) (lf 7969930285327948841008) (lf 26941055131685)) (node (lf 44535388921925) (lf 112163071557696) (lf 44535388921925) (lf 44535388921925)) (node (lf 140204310388927) (lf 7305631303900850290696) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 117110136283269) (lf 1008922873824018516) (lf 1071957876451164182) (lf 117110136283269)) (node (lf 20669964324) (lf 8855247897879028072492) (lf 999907975907491910) (lf 20669964324)) (node (lf 1531272257522401300) (lf 136353133035596) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3195173) (lf 882780300735184904) (lf 3195173) (lf 3195173))) (node (node (lf 88521223397525) (lf 918828887084204056) (lf 6272640670563140157472) (lf 88521223397525)) (node (lf 864793395117523100) (lf 17047060524) (lf 864793395117523100) (lf 864793395117523100)) (node (lf 140202833862815) (lf 9150666047623862812768) (lf 140202833862815) (lf 140202833862815)) (node (lf 3473749) (lf 7674566187574735667212) (lf 3473749) (lf 3473749)))) (node (node (node (lf 1122439) (lf 131950724382744) (lf 7969687075554907602964) (lf 1122439)) (node (lf 11611185285) (lf 17047437336) (lf 7305793449980110340134) (lf 11611185285)) (node (lf 56630687899719) (lf 17047142454) (lf 56630687899719) (lf 56630687899719)) (node (lf 140203773452495) (lf 6493920521460625080328) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 2214731789) (lf 12214951990) (lf 972858890352525332) (lf 2214731789)) (node (lf 3288719403) (lf 139648446300188) (lf 936859785516154954) (lf 3288719403)) (node (lf 1695823) (lf 8855464081656258527296) (lf 1695823) (lf 1695823)) (node (lf 3514795) (lf 6272640657369000624136) (lf 3514795) (lf 3514795))) (node (node (lf 100615985488019) (lf 136348502523990) (lf 8191264178321450680342) (lf 100615985488019)) (node (lf 105015777091763) (lf 1035930180420157484) (lf 105015777091763) (lf 105015777091763)) (node (lf 1540282755513507862) (lf 9150593983432754987092) (lf 1540282755513507862) (lf 1540282755513507862)) (node (lf 3244337) (lf 8781623031379431981064) (lf 3244337) (lf 3244337))) (node (node (lf 2080595991) (lf 1008905279020367896) (lf 891813892027105312) (lf 2080595991)) (node (lf 140200551866551) (lf 112162266251316) (lf 140200551866551) (lf 140200551866551)) (node (lf 123710025179297) (lf 136355548954736) (lf 123710025179297) (lf 123710025179297)) (node (lf 3424613) (lf 828755799320117260) (lf 3424613) (lf 3424613))))) (node (node (node (node (lf 286739) (lf 3408249) (lf 7305766414088694906892) (lf 286739)) (node (lf 35736342732825) (lf 1026926274868150296) (lf 7969903254934091546656) (lf 35736342732825)) (node (lf 106115691389105) (lf 123157382692916) (lf 106115691389105) (lf 106115691389105)) (node (lf 15369781412) (lf 118757188632596) (lf 15369781412) (lf 15369781412))) (node (node (lf 1663115) (lf 10469212171) (lf 8781388850795878055956) (lf 1663115)) (node (lf 8486322024707295297670) (lf 774704902646890524) (lf 891813892698193962) (lf 8486322024707295297670)) (node (lf 48933703852101) (lf 126456320278614) (lf 48933703852101) (lf 48933703852101)) (node (lf 132507124760752) (lf 7305586267904576503816) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 1204243) (lf 1026926277217255488) (lf 6493992586751244533782) (lf 1204243)) (node (lf 1450033) (lf 14631010332) (lf 936853183077679166) (lf 1450033)) (node (lf 16040845519) (lf 131956025983048) (lf 16040845519) (lf 16040845519)) (node (lf 3195157) (lf 828759097586614280) (lf 3195157) (lf 3195157))) (node (node (lf 10404098780955983101962) (lf 1080990363466727526) (lf 6494019610548032061466) (lf 10404098780955983101962)) (node (lf 9076653868811560468630) (lf 1144026467081486380) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332287234073) (lf 139653278367830) (lf 53332287234073) (lf 53332287234073)) (node (lf 3440961) (lf 6272568601973985820684) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1597587) (lf 94567060045848) (lf 972854492306014220) (lf 1597587)) (node (lf 123708011454609) (lf 954875276826345496) (lf 7010555471708161441828) (lf 123708011454609)) (node (lf 15235326147) (lf 12483739702) (lf 15235326147) (lf 15235326147)) (node (lf 135805189808295) (lf 1507432) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 7527046286980976582794) (lf 102266662117428) (lf 882806691967041556) (lf 7527046286980976582794)) (node (lf 101166882259080) (lf 8486313007608072929308) (lf 999900284157935664) (lf 101166882259080)) (node (lf 12175202411205714526218) (lf 16644522104) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 1144050661371723958) (lf 7453178234893030866952) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 29139004465171) (lf 589835) (lf 828759098526138390) (lf 29139004465171)) (node (lf 16174817457) (lf 131951865233436) (lf 7674755370644922777670) (lf 16174817457)) (node (lf 1008921229322190992) (lf 139654083772488) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 3293467) (lf 7231979435594699227144) (lf 3293467) (lf 3293467))) (node (node (lf 8043618171440365453450) (lf 119857236639768) (lf 7305793443383040573466) (lf 8043618171440365453450)) (node (lf 105015911211163) (lf 8412724198492798189612) (lf 105015911211163) (lf 105015911211163)) (node (lf 122060489179290) (lf 16644784248) (lf 122060489179290) (lf 122060489179290)) (node (lf 3195211) (lf 7453178237092054122508) (lf 3195211) (lf 3195211)))) (node (node (node (lf 10000375941) (lf 9328836632) (lf 8781325800401094754324) (lf 10000375941)) (node (lf 12013854883) (lf 14630436888) (lf 7305676356389798494246) (lf 12013854883)) (node (lf 125908377247941) (lf 14631223350) (lf 125908377247941) (lf 125908377247941)) (node (lf 13282196226605860044900) (lf 7231754255613330292744) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 1302667) (lf 1116991672963498036) (lf 7453376399873705295892) (lf 1302667)) (node (lf 1351106279510458380) (lf 8412580074508629049372) (lf 972881985465417790) (lf 1351106279510458380)) (node (lf 1495239061920104460) (lf 119859653034048) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 140204243271870) (lf 8191075019440519381000) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 954862087049461892) (lf 14228217940) (lf 7453367393773962166294) (lf 954862087049461892)) (node (lf 99517816152213) (lf 819749695013699628) (lf 999910174930747466) (lf 99517816152213)) (node (lf 119311307530389) (lf 1144050658485141580) (lf 119311307530389) (lf 119311307530389)) (node (lf 3227943) (lf 7969885227341442498568) (lf 3227943) (lf 3227943))) (node (node (lf 10537361557) (lf 1008900880973791256) (lf 7674593220167616217120) (lf 10537361557)) (node (lf 11732417495893667069982) (lf 981884786404933684) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 1008928926708908190) (lf 9150621013826612281444) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3424599) (lf 7010501415318493364236) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1122313) (lf 17046790168) (lf 6125039689778361270292) (lf 1122313)) (node (lf 8412526040113556504708) (lf 1080987063388209176) (lf 7674737338654227218470) (lf 8412526040113556504708)) (node (lf 98531217821735768159698950) (lf 1080969476168351808) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1080995317645164718) (lf 7305577260705321746440) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 3288473609) (lf 116560715931732) (lf 6272586621870053474326) (lf 3288473609)) (node (lf 3154468903) (lf 954848888681562140) (lf 114361558171728) (lf 3154468903)) (node (lf 7449747535) (lf 1144040762075037760) (lf 7449747535) (lf 7449747535)) (node (lf 3227913) (lf 7305658325498614562824) (lf 3227913) (lf 3227913))) (node (node (lf 100066162565254) (lf 1785995) (lf 8191327228716233981974) (lf 100066162565254)) (node (lf 105015777091735) (lf 139650460385324) (lf 105015777091735) (lf 105015777091735)) (node (lf 48934106603593) (lf 1144039663905570900) (lf 48934106603593) (lf 48934106603593)) (node (lf 3375413) (lf 5903624713299868942348) (lf 3375413) (lf 3375413))) (node (node (lf 6375596055) (lf 1080962874132037656) (lf 999900283084193824) (lf 6375596055)) (node (lf 140200551833759) (lf 981901279079596084) (lf 140200551833759) (lf 140200551833759)) (node (lf 123709958062240) (lf 82472499068936) (lf 123709958062240) (lf 123709958062240)) (node (lf 3457383) (lf 7969759128750899150860) (lf 3457383) (lf 3457383))))) (node (node (node (node (lf 1106053) (lf 3506553) (lf 7674728317161321299980) (lf 1106053)) (node (lf 53328528744465) (lf 139650862153752) (lf 8191327234213792120864) (lf 53328528744465)) (node (lf 12953526433) (lf 1144039661758087220) (lf 12953526433) (lf 12953526433)) (node (lf 1892455) (lf 10067181590) (lf 1892455) (lf 1892455))) (node (node (lf 42334217805837) (lf 102266125246508) (lf 7969741118750436147220) (lf 42334217805837)) (node (lf 12416589991) (lf 8264916049926136627228) (lf 7305793452179133595690) (lf 12416589991)) (node (lf 48933166948361) (lf 126458468450406) (lf 48933166948361) (lf 48933166948361)) (node (lf 2023635) (lf 8191029983444245594120) (lf 2023635) (lf 2023635))) (node (node (lf 10134659219) (lf 12886040640) (lf 738672809240461334) (lf 10134659219)) (node (lf 62125695672337) (lf 8412724189696705167388) (lf 7453376426261984362564) (lf 62125695672337)) (node (lf 62128917192781) (lf 1117015860944044104) (lf 62128917192781) (lf 62128917192781)) (node (lf 3227927) (lf 7674638242969750470664) (lf 3227927) (lf 3227927))) (node (node (lf 87421711769747) (lf 16107044875) (lf 7453250302382673575962) (lf 87421711769747)) (node (lf 136902151184567) (lf 116559775957036) (lf 136902151184567) (lf 136902151184567)) (node (lf 136354476007636) (lf 2080854) (lf 136354476007636) (lf 136354476007636)) (node (lf 3547567) (lf 7305586270103599759372) (lf 3547567) (lf 3547567)))) (node (node (node (lf 872488965) (lf 100064618266648) (lf 5903633724897170210836) (lf 872488965)) (node (lf 8265006124671624773776) (lf 1080976068271767576) (lf 972878685588357156) (lf 8265006124671624773776)) (node (lf 14161633475) (lf 105565330604086) (lf 14161633475) (lf 14161633475)) (node (lf 1108012517094375590) (lf 118761215164496) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 385035) (lf 98965375221812) (lf 972878684514615316) (lf 385035)) (node (lf 1342097980609806346) (lf 1144013271868014620) (lf 7305793455477668479024) (lf 1342097980609806346)) (node (lf 120410282221763) (lf 954868679756546112) (lf 120410282221763) (lf 120410282221763)) (node (lf 25233924184) (lf 693629116385280008) (lf 25233924184) (lf 25233924184))) (node (node (lf 46732801155093) (lf 17046757448) (lf 792716004769005590) (lf 46732801155093)) (node (lf 12282405043) (lf 1144046257217339420) (lf 8781560015069509140550) (lf 12282405043)) (node (lf 14698586323) (lf 1117004865827684428) (lf 14698586323) (lf 14698586323)) (node (lf 3473693) (lf 7969849198544423469064) (lf 3473693) (lf 3473693))) (node (node (lf 18143888236557) (lf 1080949679992307736) (lf 7674737332057157451802) (lf 18143888236557)) (node (lf 1532077) (lf 9150593961442522431532) (lf 1532077) (lf 1532077)) (node (lf 12913153249393488019486) (lf 8486529217773582450784) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3440973) (lf 8781343810401557757964) (lf 3440973) (lf 3440973)))) (node (node (node (lf 13221666949) (lf 125353386082328) (lf 6272586620770541846548) (lf 13221666949)) (node (lf 8338730055520019054755) (lf 704536) (lf 972878685722574886) (lf 8338730055520019054755)) (node (lf 1026937276964839618) (lf 125356540198966) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 1957999) (lf 7969624018563054534664) (lf 1957999) (lf 1957999))) (node (node (lf 1433735) (lf 100064618414134) (lf 891794097059708948) (lf 1433735)) (node (lf 11611234469) (lf 1144019868937879580) (lf 936856486981271620) (lf 11611234469)) (node (lf 114912724082829) (lf 14631305280) (lf 114912724082829) (lf 114912724082829)) (node (lf 3195139) (lf 6272631650169745866760) (lf 3195139) (lf 3195139))) (node (node (lf 47830433718291) (lf 123151745466379) (lf 882787997316579350) (lf 47830433718291)) (node (lf 12148056213) (lf 8264961094718503436332) (lf 999913473465630800) (lf 12148056213)) (node (lf 118761551708308) (lf 1035944469373567060) (lf 118761551708308) (lf 118761551708308)) (node (lf 3162411) (lf 7674755336560062316552) (lf 3162411) (lf 3162411))) (node (node (lf 10805813389) (lf 1080958476085461016) (lf 7674611234566125731872) (lf 10805813389)) (node (lf 140200686117051) (lf 12483723316) (lf 140200686117051) (lf 140200686117051)) (node (lf 1843297) (lf 17047519332) (lf 1843297) (lf 1843297)) (node (lf 3318163) (lf 738667311682322444) (lf 3318163) (lf 3318163)))) (node (node (node (lf 9740205138888510980100) (lf 819740903148535836) (lf 7231844334202947633172) (lf 9740205138888510980100)) (node (lf 10846928735012479320070) (lf 1080989262411497496) (lf 8781541983078813581350) (lf 10846928735012479320070)) (node (lf 126457663250566) (lf 136351925076040) (lf 126457663250566) (lf 126457663250566)) (node (lf 1974385) (lf 8191020976244990836744) (lf 1974385) (lf 1974385))) (node (node (lf 5436219409) (lf 125356808953956) (lf 7969687076654419230742) (lf 5436219409)) (node (lf 7449468967) (lf 116558702215196) (lf 122058139566174) (lf 7449468967)) (node (lf 6375989319) (lf 1144050657679835200) (lf 6375989319) (lf 6375989319)) (node (lf 3178765) (lf 747672311913824264) (lf 3178765) (lf 3178765))) (node (node (lf 48929945346069) (lf 15033171979) (lf 828750302701420570) (lf 48929945346069)) (node (lf 135802102669463) (lf 105564659515436) (lf 135802102669463) (lf 135802102669463)) (node (lf 66526963769431) (lf 136353669906516) (lf 66526963769431) (lf 66526963769431)) (node (lf 3506485) (lf 828743704692031500) (lf 3506485) (lf 3506485))) (node (node (lf 12819112095) (lf 954863182198259736) (lf 855771897110446112) (lf 12819112095)) (node (lf 9371810785588751483038) (lf 8855392017465150701620) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 15369789635) (lf 9127657480) (lf 15369789635) (lf 15369789635)) (node (lf 3309929) (lf 7305703363693911605260) (lf 3309929) (lf 3309929))))) (node (node (node (node (lf 1597573) (lf 3416479) (lf 7969885229540465754124) (lf 1597573)) (node (lf 87046200935750735069642768) (lf 14630322200) (lf 7305658340891777351716) (lf 87046200935750735069642768)) (node (lf 1597507) (lf 136351522422836) (lf 1597507) (lf 1597507)) (node (lf 61029808136231) (lf 118757993938976) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 81000834017453136196747268) (lf 1008900883591462956) (lf 828755799856988180) (lf 81000834017453136196747268)) (node (lf 11879620745) (lf 8855211860285916020764) (lf 7969885246033140170794) (lf 11879620745)) (node (lf 57729796874249) (lf 15033909344) (lf 57729796874249) (lf 57729796874249)) (node (lf 1728691) (lf 6051225685288554807304) (lf 1728691) (lf 1728691))) (node (node (lf 10403111059) (lf 112159514787912) (lf 7305658333195195957270) (lf 10403111059)) (node (lf 11879702701) (lf 1144037461124186140) (lf 891820485338775620) (lf 11879702701)) (node (lf 123709085573325) (lf 1080989262411497544) (lf 123709085573325) (lf 123709085573325)) (node (lf 3408153) (lf 882806691161735176) (lf 3408153) (lf 3408153))) (node (node (lf 120409073885339) (lf 1117024658312331376) (lf 7969786158045244817434) (lf 120409073885339)) (node (lf 16711688377) (lf 1008900880974135340) (lf 16711688377) (lf 16711688377)) (node (lf 16644833497) (lf 1080987070501879904) (lf 16644833497) (lf 16644833497)) (node (lf 3211591) (lf 675616916899020812) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1409392645) (lf 105557411430411) (lf 828744804740546580) (lf 1409392645)) (node (lf 2617548835) (lf 119860995194904) (lf 882795693897973796) (lf 2617548835)) (node (lf 46734412161093) (lf 112162400469046) (lf 46734412161093) (lf 46734412161093)) (node (lf 57731273498697) (lf 5682227753418909384712) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 647199) (lf 119858848129076) (lf 7453340371076686266388) (lf 647199)) (node (lf 837765199746654346) (lf 119859250954268) (lf 7674737344151785357360) (lf 837765199746654346)) (node (lf 981897982156300426) (lf 12885491776) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 16712122552) (lf 6493974564656153624584) (lf 16712122552) (lf 16712122552))) (node (node (lf 117108525670547) (lf 1117004867103031372) (lf 936849887629803542) (lf 117108525670547)) (node (lf 12550824099) (lf 7822230229749414133804) (lf 8781587036667273412678) (lf 12550824099)) (node (lf 14698569875) (lf 1117012568046501964) (lf 14698569875) (lf 14698569875)) (node (lf 3244321) (lf 7453367386077380771848) (lf 3244321) (lf 3244321))) (node (node (lf 1279039888305635348) (lf 819749693805658136) (lf 7231862355198526914592) (lf 1279039888305635348)) (node (lf 1581213) (lf 9150611975841031946284) (lf 1581213) (lf 1581213)) (node (lf 123710025195727) (lf 1144040764222521440) (lf 123710025195727) (lf 123710025195727)) (node (lf 3342673) (lf 7010483400919983849484) (lf 3342673) (lf 3342673)))) (node (node (node (lf 73735) (lf 1105944) (lf 7231817312605183361044) (lf 73735)) (node (lf 10773348923200854310916) (lf 125358956118040) (lf 7305766428382346068006) (lf 10773348923200854310916)) (node (lf 1026937276964839556) (lf 8855473083357955145782) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 132507192058063) (lf 5682263782215928414216) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1695919) (lf 1026920779927552054) (lf 909808495569223700) (lf 1695919)) (node (lf 11879686285) (lf 1008892084880998428) (lf 972886383511928902) (lf 11879686285)) (node (lf 936861435992506508) (lf 123158187999296) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 3260675) (lf 7969732104954111623176) (lf 3260675) (lf 3260675))) (node (node (lf 84022336846697872777953286) (lf 126452897726550) (lf 8191246163922941165590) (lf 84022336846697872777953286)) (node (lf 1396149973036613654) (lf 8855256905078282829868) (lf 1396149973036613654) (lf 1396149973036613654)) (node (lf 52232775720983) (lf 14631469140) (lf 52232775720983) (lf 52232775720983)) (node (lf 3391789) (lf 8191291192222633558024) (lf 3391789) (lf 3391789))) (node (node (lf 2214846491) (lf 98960878764056) (lf 7674638256163890004000) (lf 2214846491)) (node (lf 140200686117039) (lf 954862082686779444) (lf 140200686117039) (lf 140200686117039)) (node (lf 1585320401457315872) (lf 136354877866086) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3490145) (lf 7674593209172499939340) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1138699) (lf 954848892238331932) (lf 7969714097152671875092) (lf 1138699)) (node (lf 88859811120685952352403462) (lf 1080990361923141656) (lf 8781587019075087368230) (lf 88859811120685952352403462)) (node (lf 57729259987013) (lf 1080976073238118476) (lf 57729259987013) (lf 57729259987013)) (node (lf 62129454063665) (lf 5903633718300100444168) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 14026940557) (lf 131953878720624) (lf 7010483406417541988374) (lf 14026940557)) (node (lf 12819243183) (lf 119857237114908) (lf 7674728344649111994430) (lf 12819243183)) (node (lf 14027448519) (lf 1008922871206674504) (lf 14027448519) (lf 14027448519)) (node (lf 3293453) (lf 7231889363602151653384) (lf 3293453) (lf 3293453))) (node (node (lf 18143619751945) (lf 15301927012) (lf 7674566195271317061658) (lf 18143619751945)) (node (lf 135802505322663) (lf 1035922479140896812) (lf 135802505322663) (lf 135802505322663)) (node (lf 66526426882073) (lf 126458467762262) (lf 66526426882073) (lf 66526426882073)) (node (lf 3506487) (lf 7453151215494289850380) (lf 3506487) (lf 3506487))) (node (node (lf 14966579355) (lf 125356808634392) (lf 8191237162221244547104) (lf 14966579355)) (node (lf 35738356162593) (lf 1008905279020646452) (lf 35738356162593) (lf 35738356162593)) (node (lf 1035953273856082082) (lf 9396092940) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3342703) (lf 8781442889593360089100) (lf 3342703) (lf 3342703)))))))
set_option maxRecDepth 524288 in
private def p36706 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x17ac11a54ab8f0a0f4aa54c1f90bce08ca23cc06d08f1529e2f394a583f2174a9f4d3970ba51e2608485308f0b1f5c3c4474f85ea018c0f483cf27d21d3c4058784a9471a5c36854a183da1c6a3dac78b0f691c9e40d87268dff0ba407493e905921bfa3a4c08101d20b34020809884f3202c40e87490e9e1d9412f82790c760c6aa4fc11102e6057aa4ec08b03fe524aa4dc1f501c15106a2082b6a6e702349b95377809a4dda9f1c3070ce9030e061867d27c55266166949781d24f9aa4ac06304f14e6e061939b0fa91c2638480c2a8af018ca2b54938216524628080e0a91f0c84070548d86460382a45c79d0dd5522640487970f2a101aa43c7290f3d514ea298222a81f503c061548585de4fa2a41c79f0f5f20743d744bf811e12faa40c10704655046061941102c151fe1be83fa8987023c261547d80d60bf4070543b83d2020ca1d547b8a021752a3cc35d0e3551de28785d4a87704541ae943aa8eb00dc04e46dd81de13dc30e86dc8f7b1ef428d547381fa1a4a386c70d01851c0e061870310361bac03b547180be05e40b046dd891a017c36e53ed8e06030a9f1d3e306391d4e9f682788dff026437f8752a8df01549c4546b80be51aaa36c6ef0ecd51ae01d8072a8d305e407682e90e35507e02f93e0a7ef0ffc18e471b80be1c6c3eb875304ee003c00193f68e37017c379871b283d503ea07827c8f0f1fec3c353f981864fe41115457822a079c042835d031e515c38b872aa7ff005406193ff0dad1d763eb875ca8cf045ca305465860219d2a31c0df0a655186034820302d51e9e3c587a68e0b1c14061545f86021a2aa2ed44f080d516ea1e821ca8b31bbc37d5457822a057aa2ac2ff07ed0ace04282b2a8a71c5c39f47018f7e1e2c38054518eba1bfe3eb86fea84f022407e82dd284d513e408878ea89b512c4f68bf5026a2ac2a25d44b026604dc57b544b948e04ec4da5449a7f608829cdc7fb0e111b9e37387c89023204c408470b8e16030a3e1c81f0f851d5e3ab939b0631511e9b58c46a88b18f49b741d381f6074a387c70f103a1bb2a21c50301c11b8607c86e082d301a4100836f02d1510606193ff0eb150fe405874ea87b1cfc377c80b0ddd50ce0319432a8770184061941102c950e608485eb047150de1a393d1a7a21ad2a1ac04926fd50ce01c80728df3207437c53e5a7ca0c6aa13c05101510ad604280630486509c15a94318e9a50be40e8758a81f503c3a753df80c6509a3d0c1df036e030c04d870310361bda3a5c0e9059a0c6a370c089008e02a236ac74b0ea61b5437086eb0f4a4f7a383c70701851b7606187030e0e1b5436e86eb0f424f7e9ef8076a85b202c3d0542b840201a41b7816ea8531d4c3eb87a4a84f090c13c5425884a158c237542381c2009c0b55421822a5032a0fc0730002057aa0ec09928370c64a0cc6f9103a1d92a0bc08f282b13f40705413a822030aa06d40d01851c5e4058716a8231c5ca07c80b0e0d5036384939102bd1dae370876aa7bf001423541d38112074c9ef471390361c4aa05c061007603b40bc93e180e6030c9f086ea8e5b1fec39654098f3a1cea9f9d3f30e95501e0f3815ea80b206c3a54729903a1ca2a01c5070ba91e7640d879ca803030c39493ff903a1c129fec73b043d4fee06193f9a7c21cea0d6c08b03591b6606187050db21ca40c847198e321fec3a853f782be01cc9fac71327e7206c37553f18e7a207438753eb811a4faa9c5c08f27154fbe3708752a7db1d4c06186e10e154fae18282bea7d3090c13b53e786324f9606193e38ec64f8640d8702a7bf013c05448038192032c1fd46e58aa6053a1fac6e5100506c604581b087e70fd406d83f28f03197436746e98dd21e029eec24f04a21a828b1d163223e186c8b053db8d464f661cf86be8dcf1b9c40b53d78422177a9eac0a109c94f4e32286b2a7a3203c3b8c81f0ee14f3e2338564a79b08141fb80df0ba54f2e124803290430864201477b90421dea9e4c7c3103e1f6a9e3c21308054f160ad8362a7870e7c36047c590261f129e0c6a30d9d1c8e3738722a77f056c8ae47cd90421f329ddd3bb0d414ef639a877390261dca192c333064a03829ddc02d005e17fa9dcc255060e0af29dbc57902b6159a9dac30505754ece18182bca763113c26e53af8d2a4eb62ca86bca7571acc2eec5dd0a6b204440987dc8a5b14b40668534a75315bc2a153a7803600bc22c53a5848e0b5c15d434f869e046c0a453a3822e05229d0d3a11eba12147a753a1a72a3d842448f4ca73f0c6c9cec74b2737206c3b15399819203342e7478390361e0a9cbc0cd01ba08ca9cac49b09063d4a238c06d08e14e4e3d193918ff61c629c7c0d301b200ca124c24904961a829c6c06d0a0a11c29c5c50709854e261aa814899672f241db8cb2a70f1a2c3498301270b143c07053838a024e060fc85cea6ff040403ec06700f91f4640d87d08477031c06a8236846b08ec0648234a6fb1404299537b820e0cd29bcc26b0c294dd6047842b26e9174627f847380da10a423945cd8ba203742e6537780ce041403e537589aa13f425d5373860e0afa9b8c24d05754dbe35a936d8c0a203c3f2c81f0fc94dae2bf86b6a6d3049c0d553678a7214ec0195365862a1a1a9b1c24d06060a3a9b0c5750a264d7a6a0c5150a3235029afc4670945) (ReplayFast.packedGroup 6 0x55d602984d92ae710ac22c55718d7a55be34a860eaadb1de41a3556b8a6e155aab4c7e50c05559e29b8558aacb0cbc3465563865e1072ab0c69b0c1e183402c842d08b1557e19b8358aabb113c3095557aaae1512aadc19f0b5955662fc8032aaaf1f2440b86b6aaab08642f155538876180aaa8c1430ab1553e2fc85f70065553629b85aaaa971a5c2d555498da6551e332866301c254f4aa2c52b0be1550e33280e0aa831adca9fd44f080554f6115822701c10b3e18a82ceaa770f242015539848e0af2a9ad5350e6954de04180810383084c0e0553590221adaa99c5010a5603829f7c5090cdd1cde3dc87368017018c3d2942d27de1c1c0059494aa63021c27a87acaa5f022407d80e0a35b014c055514b897e130c21584e4a1f343e40f3914aa1f343e487981ef235943e60f681e903e243e2a7cc10929f1452e0f581e9229554b6212848d291711aca458076a72707e4084949082cb01842b187ff27260592a94c03f00c2039ca9487fd0e261bdaa95d137091a44c2a94c1bb0131549e01e80ef093201da1e7c2eb07fe1c2c3c283cea577120424592ba9f8b549c76480e51f89549e07680e71ca5549602380aaaa470c0434495218a0619baa8fc08b0b8a17040708021035554762d29368a9d70264a75821eaa371a8412480330bee09baa8cc3ff03c6516aa8bc1ed06ba057aa8ac11903e6071c0d45511835206b409385aaa697037c2985333840205aa997c5010ba51d6e3ad84ed09ee4cba3add34b09d64cca311c6230c521a8215bc24305de0adc3ad943f2a21544e2ff86a0aa230d74a4254f183d653c2a87c6ab0d9910d621a84330d411b6604282f10db11c661ae8111290a1c640af550d885e1162a85c4ff08f152ee9c385ec8f0f1e1ca5d446d8cc61b3213dc46d04f5542637584ed0f59541e2f48238aa0b015408b9388a7fb1c4c9fe5503822a0642a20c2ef048602140319440a9df50fca77549b80d2526aa80c4c5013553fe07294fd806e01caa7dc0df0a5d53e62f48236a9ef08141f854f583d20642a79c2ff040a524a9c2c205270953c627b8752a96b080403494b4a9df0d6ca4254ed843e026ca75c6f90e7953a6217845ca9cf00dc0db945aa99b143ca6654e58a1611e29c2c30d270950a6285847688db50a423654e3a87a087aa70c42929bf142c23854cd8d965332a6ec4ff29a9536e1ad83f0a8d30b24a3454d989fe11c2a6bc3470ee21e3420054d5885211c2a69c42908b15346018845aa73f0ba430d867b273e5252a67c7ad27f91ef63d687bca99b0c3433954cb805a09baa60d4c107e15326100816ea98f092413753f3a7e65212a62c6ef00ed530e2868472a9830c3436654bf80a203ec17094bd83ae02a2a4fc6cb0ba55266365830d07f151d63778072a8e303fc26d80ac903f013c0a98149015202c401680ff276209ba3abc2c905ce021440f80030ead51a604c9451056550ee04282c704821d5a9fad3f500e510be217842d0d415096174941d81d20104166881ea81f0424297540b822e05aaa03c179280d4fde375838d8e4e06421c2c3850d320e329f6c27d285211aa9cac72903211d5e1738756903f0204a0e46ff81021bfa40ec08129311d4e03187529037018ca0747a181ce1e8236ec2e90db91b5603286d490270784a05480b85d64fda402c2f528751ffe27994248ffb0784a4f47fb83c251c23fcc1e128d11fde0409474856b0bbc15a47f5893a4e5203bc05f00ed01ce02f807280f3017c03c407580be01d213bc06304ed0276040809c813f020404f4191810606420cac083032911ae032846a8133020404c446f80ca11ba236c06508d9064e041819284f7018c13d427f80c609fa13ec06304f90596030816482c301840b0416380c2058a0afc06102bd12be04384ae8137020404d42b7810a0ada258c08709611f3e40987ce8efb204c3be472190261c823f3c8130fcd1d7e40f875e8e67207c39946db90161b6a3f0c80b0fe91c4640587108f5b206c9f6479790361eb23cac7970f291de63cb87788e731e5c39c47258f2e1c923efc7e10fbd1f263f087c88f771f843dd47ab8fc21eaa213c805084d1fbe40287ee8f7320143dc47a9900a1ea23f4c8050fd11e2e3c587fe8fb31e2c3fc47d78f161f623dfc78b0f7d1f563eb87fc8f371f5c3fb47998ff61f523a0c7fb0e811b5e40e86d68e8f20743cd46e3903a1d1a213c799084d005637180148dbf1b7c00a46db8db6005236bc6d70029516e076805f28b552ee0f482f1079d52160319484a80f04540309406831f077c0c753b9811a4ee29d9c08d27654ed604693b4869f01541a753a5811a4e9225dc08f097502c604480b0815b022405644bd811e12f2260c08f09810a3e035828e8587023416142bb811a0aea15ec08d05790afe04682bea6e302349b842c1811a0b020b8c06902e102ae04480aa8153022405440af811202ba0b5c06902d54da604593688357022c0d541a9811606a20d7c08b035d11d6036847488ef01b423b54b98d4a1af29c6c431271952de026937ea6c701ac9b154b5861a510aa2dd45b00e552ce73881b91ca5063e0418113036a063aa19c11702db01a40b64761900a1d823acc0ef286505be034816e84f3018c3ad82790eb152c6a5881b7036a3dfaa58cfc5037241eaa57c06903ea05ba3abc757056d4e0e2f49382a95b)) (q (ReplayFast.packedGroup 6 0x599c470870f0a65599e35196530732035406393d9047205740338ecf2cce01b47638ed100d63aec30e80691cfe0d740ad8ec30d9618e44af566780ce01b47638ed100d63aec30e80691cfe20dc42d835d0c721b2c76156658ee20d22b31c30f05515986036806b00d205e40bf903920861874826565f9252210410c890882bb05742cc552b86ba47da83ac17902fe411a495c7730fb9057606a80c70d46594c9ec823907320364036806902ba14cc387892b20ea25d442d891111c2257c10c815b22121234880507592560364063852f0a66035411c806d00d254ac83a910922c2119cb2c921d92aa0864486507592560354063823901ae01b4035907502f2215441e88372cb2084c93a882b06ba0ee41f8930aa0eb01b4035921b23a2482c30f848108ce596490e920111b605d4365855306ba41d2a95c0d5018e08e4036863f091a1264a95965f23f2154c227907902ea215ab2fc0d701aa01b4035817910aa20f441b88570426113c41592672cbb0ee41ae83f125f954ae24c848d0c7e01b4035806922be44048b1914d0d121b2c227952b22920ffc487492b81aa031c11c806d00d601a449488411212235c491892b0432056c87d91090c3a4402387c06d00d6197431c415d81aa031c11c80690e1e057449488411212235c491821902b6440a387c06d00d601a49ab927d267a45b490a8179106e59641ae86390d964c3a0aec54101aa031c11c806d00d2123424c915b240a4c6407681790aa6215441e8837109a4344109815d007204f43878072acb7595c22e487388ce3a3a419c8731065596642d884108ce2132b2bc06d00d659562fa8636aca71a8c35f565185d2002ab27c2e90ea5593636a9494ac971a6c34f8256ac930b0c1db82bcac8f08fc17b9494ac8b011c07c807cac874e3c23c547f861251fa25dc42b0975590608981b9032158fe35586ce8fab16940d84659895e19643ea87b28e5f0b2439781910002003ca34472f8e5e1cb43ae86fd0566000c04c563d877202a2a34c2e728d11e2e21c86a08eab031c062842b00ae00ca13fc2ef04fd0c5e30f808704861d4ca4a82b50eaa0c5c3c58658ac77115402a8612ac7354fc35c5637839e054a579c135080615143e2878e93d308bc29385f09173142421c84bc90fb54f42f84849909221f44d8813715e521f6099813b148521264f48aad026a2fc2419c82b109204ec4194873917221cc09b887c917304d409988b8a84701a4a1149bf937e025c4d35635aad2203ab19c6a30d7958c632e962f8d521b32b16c6a707321b022a3c5472c571f2c3bc834aac531aac1ee86d0ac4f14dc2f485eb0b5a5454ab556258bea18323ddc7bb0fd555ce307860d00b255caab6c05301611fb6ab687ec9c531dc41a54e27912e02240468dfb1c520b247135623a526402c16492b0ac431afc3518906ac3f023c04484e0ac3b04d4afe47818d521e02b0dc3c90d9d58661668fe6ac2f023c04585ae9f2b585c7cd84c71f29585e26484cb22a1539e0ef94e6ac2b1a9435f561384ba0d2ab08c32f0d25583e2e786d2ac1b09ac307560ba0e6416c0db8f76ac13162cb03c1372c0522760ad889cac0b04ecb01c3492c031de4affc8190d6d57d613482e291e304cc1a4483b873620ec45783bf10f604cc1a487770f9223c4477887f11e923c6afe88f0abdf13d432dc65b0faa1c2a917c25d26dd3fd616582c71fe93f3e7e782c9245d3eee04780890a4a13827b9c08f011617042d748bb811a57bc45d81b7037241c245dd5ef011202347b981b51f7521fe047808b2be9212e43f88bb106a04ec42548bb826a04cc45d487f905a21d409b887eabfb15cc2a255fb8a8a57e61a495f78ef21f2aafac5370b6157ce0aa8362abe30fd434055ef811202340458fa322ea06ec82b552d806e3efe278952c9f5302240458f799f523de483a81b91f7d3ea67d49178abdb113c13755eb8a661382af4c027019e05c2af3c6e70a8957960dd81b51f614db69b686b29f5341740dd8fa89ef306d40db8f78abc706e47e455e180a602b2aefc25304aa1a82aeec08505ce1c2aaedd577078a02aaaecc4f1084a11bca4184b0abaf13d4212861f08dd575608a9410aba7021c27987acaba303a40798e40ab9f041cae6c1f701c1572e2d69374ab93041cae3c1f901c1571685a8493215d570e2868476ab830bec1698247057556fe0fb82ff08260fc2aded00b007e42e2addc04b00f956e632586471a45347e32086450c7a347aadbc64526ba4a0c30f9342ab6b0164a744f7b8992131c7bd55b38d0656c61fa8814ab5f1ed400a55ad85d20bb484d55ab893a124c8a94fd985ce0ba47ec55a980aa053aad3c62d051d569633c8d22ab47079ca81431b80820c6aad0c2ff07e1567ea3a86faab3b516404c550181ca00dca7c85e90a5e06cca80559b822204547b6541180c25042accc2430565565e02c8032ab2b090416582b2ab271ab4350559185ce090416382b286371324166809d28320c6aac7c67d0639504e0fd811f02e1117e282845e82c70784a098162ab1b07f41d7830507e11cde04b84d30e6e070aac5c0fd015956263b9878eab0f15b42a255858fca1812ac1c39f0d85560635386be82a704640d4414d82a6006c0a6557f8e661f6aabec69b0c1955ee29b8554aaf31654ab5445f886211e222bc457003e117aabbc0ff0159) (q (ReplayFast.packedGroup 6 0x259e4c8846712cd196632c921d0d824eacb4396612d36599ca4f569b81b2031c245935326b65a642995661ad0e1b0406c80c700d215ac940969d0902598499385330e1e2464b4d9200ad3b01b406c80c700d24cf48b085330e1e2464905969b82f221b2b43c6c1094212342cf949f81b20354063806d26824ce431c8532a757196490e806d293e4eac25084992d0e5a6c48c9206ad371b0403692812d2f24648fc568789321b0403680692d2e4a04b43914cad2f1284360806d00d24574b43c17910d2191442d53ab8d82599c036806922c21b0448c920b02f24eac434549f8d821204246848b293e167c994549f8916123432c86c12502527c48c9218a93f122c36086592502123406c80c7243a4d4c29784db205e039426a934d09e2021c035928326b601a4240966101aa01740bc968708ce187c0b1935d293e4c4ab43d3ab132159868b8928122ad1966b43921d01b2031c03596970902123424590e3213243a486685330a5e135426d8677098a437c7c2808709e2109401b80e52d32598487582f70c3e1962b30c069209a01ac84c86c10d1242ac174969b27c34f8448c9080a7c30174b3081e127c15a6e035806713220aa435c825906a2203c71488c4ad33036406a8638ad2f01b470546398e1e174a31ac6390d2a18d2b4ac0d5018e08e2b49c03727c15a1e03696872d2342c4b47c48d21715a1eb43968d80da5a22b45c6c12ccd5a26b4484a109164b8a89dd13b02f24792b44d2df091a4bcab43c6c100da165c2a99685ad0a126424092e2ad0b4b4c24692daad074b7424092d6ad030764054567f81aa008400b81cf2c6e0ed40a8565fa51e0b24955517d806e567c04d45658d7220343e685649f5b3eb48be81b91f853eb60dd81b51f594876b2f849f093a4874360806d0b3e4d0ab3ec17923f159de880817520f159d6b1a86b882c70d7417a8162accf16342ba8966acbf48746fac06700da37d2053c0a709c9575629b85cea9171b042cf5483847e593a9e4c6c10b2d4876360921ca503154c2d0521d80ce121424384830b3e3d92387c6a90e1d485ea4184aea2171094257510783ce575287dc0d5004206ac74ec3b90361260e06b80d508120fe2466c353077e0e82455c8ab119a09744c14e3b901e1dc41a348dd91ae398471d81b71cbd235e46b8e4103723a7246bc1bb036a38fa304c25d0c11005600a87a708dd234e03680671e421214795485f80da019c73c84851cdd1b0642f88d30d8223740ad88d712470e64ac048dd91a6248a36ad3c90a951b0636088d301aa2374063823902ba597c07880d901aa01b40358069220e442488090fb0ba613ac30e86d50006442ca4a40038026000ca45510b85ee0bd488586cb21fd1b06360806900ce37ba360c8d310be485c46980d511ba031c11c8067243a3b3c36096670d7d487646988dd2cbd234e06a88dd018e217c11c815d2cee1b0435f967525024874b3c815b0732234ab3cc06d00d2019c74c84851d1d59d60368069093e121c8b0817924154a0603680671da2121476348dd873e4a0435f86a50d82216c46e806b2cf24962b38c06900ce59c2940d281072f1a9c1cb86bea5034a041cf9674acef01b40339309268e127c7a8567582ba019c35f86c111ba4c2624384851ed14a0646b921700d24f641cf86c1228549ce0bc9206a42f056c4914275a8d61bac13a87aca2df1fb4302496b80da019c7b3861f1e9d05760ae86c12ced24a64b5892912aa163c49149298af215f4494496b90aa21042ba884c8d83036406a967482bb1b041cf815d00d649cc940806922de25acb3d86c101ae03540638239242e05e41cc883706ba59f4988527382ba25ac93993092cf601a4036915f0916035406382392cbe441a984c39f0d8149ce360839f12d615840ae967b02fa1b041cc806d01aa01ac93980d7106e0d74984967dac660fe2b3dc06d00d2019c7b18e970ac23d424b5c96b0d4659de0ae86bc8d830574b3b806900da01ac97892e1228649642b086c10d4a257cb3cc61d25ed59de06c80d50d8259d635185d2907b3c9c0bd8e8882bb036406a815d0ba620f2b38d66b2ce239a403480672ce705cc744567180d259ac0338ec0acdf008400b966d82960f0c0a7566bacd605e40bf903eacd741cc0ba90fcacd301a40338e5d00d6398c06b80d50042008c1fe83bd07660efc20482bb035239ac7328e5f06ba1d3a444c8c507862222487ce9302e639ca486c175227d20f641e8599121e01b40338021002e24644868f511ed23b3c484855306a63d140a4847f077e597a486d669073e2432b34c06d02f2486c904848d1246056cb33c39911ad243e41e80691232243c8a1817923dd246606a80c704720efc119490f80ce3ca2486c06d00d245cc8af9107091a597a484c06900ce3a5c76781731ced23861ce814e91bb01b4970483d90da057635193d911c2057442a883d042621ce41583b910710576470815d2ca60e6435193d911a621cc10c86a301b2031c036806900ce2554494815b1d263a3c29984670e1e25d2439c6a32ca64f641cc88e111a6057446e891100da01a4033890d1212056c43948ddaca61a8c9ec839911c2234cb2b870f121e246406c80c700d22434484853302b619248b648d391ba086446948e182ba035406386a32ca64f6411c839901b201b403580671d763b447658ec70c3a) (ReplayFast.packedGroup 6 0x158478d847d1142231678582c91135228606b8023057911f603385e91da201a474c856101aa0edc1e296371d6e06dc44040119ea611f47a34009a8220024008846e84b7019c06380d90a623f6472b8f6506a6008400b933900d6019c77a806d1e9e18742f48ecd01ce02040348e9503c2522c75c86890c6a3d9c14e88a1118a0bdc27c8edf04b61d4aa45c06b00ce3bd40368f4f01ce02040348e9503c2035c01182e929160b2415e8f06a91719dc02e948b27c93f6606380172bb520962b2806d00ce20947ec967b9e9e598e7a1847f1ec9506e06380172d013f66412806d00ce3f6479e84951ea54a061f88f309fb3019c23e84891e8d209631c8353104a008400b80232cde4a040a44825843618e4413856523fe131426a84db104a0d4c29280d7018e008400b8fd91d724fee19a9339878a052275cc06d00ce3ae27ecc06b00ce598a412c5e907663f6441283550042005cadb4fd980da019c20a8eb99e363c4c2448f18904b0ff41de933900ce574406b806d00d2017401182bb104a3f64b3d941b1db63a0476f8eb91dba0784b3e84f127f5506e020941b013959f60bd81e1044559ee035806705d20b9c7734fd980ce5744036806b00d201747288e411ca638f47ec81e109e24f9a99cc0d700ce008c16282bb2672390c1638e46a7a34f441a4533985920b3476b51ff80da019c7b18f5109123da22b2c8270c7201b4033856523fe17947a88f6908fe4b847a251ff8c7215948ff93392cf611ecb3e568381ae019c010801700460d4cb3781490aa60f141dc82bb1dfd59f603392e11e8d59ee31c856523fe4ce4aeac0671ec1522e232889aa7c33d5c2658e54a673019c242847f25c23d028ffc5650c7201b40338f4d23fe12449708f3ca3ff1594033806d1ea515962b588270c72086c036806923fe124c24c8481267216549f0933b22b6179c902817910d2159442653e180da4f8299cc4810932124c21d806d26724f862f29346a67301b40348021002e5a0c99d915b0bce053c0a5920506aa06cc076817903c24f249205325891a4bba98ec49f25c547fe31c8827043647fc2f2966f0aa601b498e9319091a4c9a98ec06d090e491624f931ea3ff491498e848725c24c942f591fea63b01b498e92e18aa659ba922d33900da01a4010801701da4f8498e92e122be154c0f0814f02960d540d993c924894f86246966f0aa64cb29e4d4e328d54ce601080172672154cb36533980da01a499c8487263a45342f3967ca6734ce499291510bce05e48fd53398bca17ac8aa817923fd209ea458826928f3cac23f8f1e904f251c10d882712f3121c24693392d3625d2413c21b0d8225e403393c912ea19144138f64a7931b044bc80d901aa031c036806712aa59ec2bd85d31eca1c3c29993a0a673119c4aa4973a7c21ae24a3c21b0d8225e4036806712e64ce44a3858727923d3c98d949f89324d0a99cd48b12e6036406a806d104e4d04aea855492e7086c36089790c7201b499c949f12e61444360897900da019c4a385870b2e5a62a4fc21b0d8225e4b5189470b0e165c360897900da4d0ca4f864512e95a8e10d86390d8225e499c806d12e7154c22789730c964d0c413c21b0d82209c4bc569dacca203a99cc0d9018e01b40338025002e14bc22c85532d3a4ce432c8f4cad3b0364063852f004a005c22c855300da019cb4cc6591e9d4ce603680670fe9196632c849d093e4d0a32cd33909424cf231cc06d00ce1964737863921a25a2e24f90d6a7c3203c3e1854a8c73196410d8638922301b4830907903b624447be48278af6255231cc06700da39bc86a80d901aa031c86b84a121a6179436089790a66191431c89748cb3086c06c80c700d601a432c84870902123424590e721c6433484c904d21d2179441385330a5e135426d90df1f0a13c4b4c803701ca25d430f90eba1d61a2485582e927c145f60db917c922306dc415465980ce39dc32c86c11252167c73a465980ce01a472e89111cc2599c32c8e74accf05ec9c8c561109924462f385e91cea120c73946598bca19623d1c6e70d65196642f8e728437036406a80c700ce175c90e86590d82244410d8e731cee39d4299852f0b2e173c29b8559089e599a004c7a3285a4e44383800902c1599e033806b1cc601b47378e792d3218744b38990843724442eb86c10cb201b4033821b0b3e3d3aadbc3bf029124462eb968a84371b04b33821a8e43195c036806b0c3218d442d82192aca244210dd21d0cb2086c39086c10b3e56daaf6c47f1e813d267b5847f1e9156de06c80c700ce008400b80231eba3b7c7b2852f06aa56a423f81491e864a061e295ec8e431b0432c80670b3e3c9a10dc659243a1b0410d96670bc21f744088721031625ee35b88688437096432c80d9018e01ac033969d0a66086c34482a8915717d4307421bad3a0364063852f0a66096403580672d460aac035806d0c6a131412c86c100ce0174010801704364a0430a835302920cac0e781d91156259c77b8f6b1d6e396c27c82f7010601043d049678c8a192c4bd421b80d601b431a806900ce10544b3858d2b6e3d9c74a8ef51052244427c82f703c208fc10d8752ad4701ac12c96a180ce0aa2b4fc7ab102d5a7690e86c100ce5a74b338f5cad3b019c90e86c125023d0423f8f60ad0f020c3d05661810e204a9d5c2f528f1)))) (q (q (ReplayFast.packedGroup 6 0x576c22c8f7d0b2a2444422917d105606a404b83b7105d45f6033806d1cde01a4821817901da01ac84a80d7004606cc1dc83c5077e0f0c10f82bb07421cfca7790a0879f019c0368e6f00d2410c0bc80ed03de175c2da80d5098a135426d8525219e3df404384f3006e176483083cf2a2206cca7643cf80ce01b473780ed00d2410c035909501ae031c02e83b3076e0e9c19a90bd214a0d741e745d982f217624b5c25b001216d406c80c70a5e4b8426a85990a9a16ac26d896aa2a71ae4b4f84a292d701b4034904300ce39bc87d8919122225160bc9078917f10ec12d856b001201b4012801712d6454c22c845d09aa45f4858967f00ce16d403585af128a0aac12c826b0a9658ac45f517d92d6454c004917d24d125462d78950a4d3019c012801708b2135479184c51e56109403380691d1201ac77584f700ba490e30e92170ffd1ebe3d784aea2fb096c970968ea2a7019c12d806d0aa65a44734498f9cd242c424390b492d7019c4b5898f264a3c924c7c96b090e234a38ec71d0b7b1f5c2de496b80ce01b4790931d25b924a637385428bb303b48be425b843600242ec896b131e24a48a9848d091616d412d90e6a2a725ac036806922a647fe8ae84a122c146c696084a12589454e00485d912d6263c49485b500da46c40be9152a36325ac00485d9131e24a42da91b10abe21328d8c06d22a7096c869400181de0ba43d694110dd60004039492992520364063852f098a01ac034806700ba008400b9153091a18e487392cb250645c426a84db01de0ba40f7934d205e574c01b82a90dee026c1aa81b30291454e49480d9018e14bc26285330cee01b4035806900ba008400b90d325824574938882701de07bc17484d509b64cc480f808709e6574c01b93e50dee026c16681b32712490a4c7d68d12d701b4033898f0bb200244b5892901b2031c297806d00d601a4033805d1e323d3c74a8ef509ee07bc7b2847f0c3a3d0c26a84db1eb2395c3ff80e92ca125ae00485b504b625aa7ecc489092a3cf212dc25b0bdd25ae036806712d5255620b85ee8bb301b403385d912aa25ae7378e75091239e24aac5d912aa123424590e692ab01b486984a121ad1766004821b00da1764b4485b501b2031c036806b00d20a7412d85ef0a6614bc344863512aa1234245928322e24d742b1861f12bd2556036806b00d2209c26a896b0942490c903915d24e24d144aa933092d701b403580692692491c93a916124164cd44aac4fb05ee59822ecc5b501b2031c036806900ce3f6412d85ef0a661a244b58f4f1d1e3b1c2af85d912a925ae035806d0c6a01a403391531d2a3bd44b5856312bd454e033855d091225542ec8ed09fb301b4033898f9e423c9c2448f2a904b01b4033929f1049209e413931b09424c7a413c497293d18e6240848d09164ca22b2c56312a9086e036806704361fd42b28fd91e991596244848b1ec1086e10d91ff1fb1086e036806727423d92004c21b0c72209c2b28009131e121c246848b22a64d4c245848d00da4fec8d89688a3fb008400b83c1267146c606b80d5018e01ac0348415053a492c90c928322e200ec076817903c201cc37586f1280a1d0410f91b1066a1a249ae861f2c8d46c61db82df2c6e40bc0db91baa2a700244c7848b090e18e4413856522a64bb412d85f2a2a718e441385650012263c245848101ae0354035806927f617bca4591fd25b2454c93492bb01da05e40f087f905d251e41ad9301130610241f886cb074e0e9499591b1253613e430f80832d03090c3a9548b8c72209c2b28009131e122c9fd85ef091a035c06a806d00d601a4b449219250645c496580ed02f207843fc82e928f20d6c989898308120fc42e086cb074a4dd49ae92a7269a13e418b544185de56529fdc5e904b64bc294fc48b23ff12342439352931f1594004806d0cb2209c2b2800923fe0354036806b00d217a49fd92df22ba49c490380ed02f207849a1929f25820ba43fc947906b64c1c20494990d1a18d49a2861b0cf6263a94fc06d082a0a74921803b00da01ac93880d7018e01cc37586ed280a1b8c94f83350d124d1430d9646a53f08fc16282d504be4a7c31f93df85de4f7a9fdc565001201b4b4480090942125c41386390aca47fc2f4806d00d2482c8b0931f01da07849fd948b2616260ca2085c126ea4cd2a45c06900da45840f0817901da01ac9d59274a88301ac036927501ae035420483f129320e949a492a309ea51029fdc06900da45840f0817901da01ac93a80d7018e008400b835b0ff24b14a458353082a4feaa45c06d00d2458403592750d124d2417b871aa3ff01b49a084a1268d3f660368658914307b4a3c40098aca01b4033800927423d4c0368067104b4e847b2806d00ce4e842418f6084b7008400b835303aa0522004c8270aca47fc036806900ce17a40048f211d123c9cb338ec08013209c31c856523fe17a410d806d00d2019c412825b001212247478ec71fb205ec4508e509dbf0edc0d448a180ce01b41a985e91d8e008400b88a11d5a3ae60e781489143039c033806d00d23a3c0f081b7043e1cf439495a288fb01acb5040098012019c7ec8e5a801301ac0338ef704b601b40338f53018e036429880810bd201a4033805d1d323b442b0817b03c2039c23e86891ed60bdc27c861f001111f603380691d32) (q (ReplayFast.packedGroup 6 0x456c7cb87a109e916f606a80c70042005c0e88edf015113d606b806d00d2008c0dd888707720f1415d889f22560b241659131053a444a211c0d901ae0354063806d00d601a421181e103be078c0f2913d21ea45248af90fb08120e9c1fb86cb0b8214cc3879163131111f6acf838c884711f406c80c7084614bc2628df5000205fc076803900da01cc37686f9071a37f223ec0d9018e108c299852f1bea00040bf80ed007201b406b80170046136c26b80730dd61bb423e82e12c7a0aec718803900da01ac034805d093249d48b09335254604442de447d81da01b406b80c700ba005c011847d06561a24b1e82bb09ea20a442d9531262e126499a485ba64212649a4482985ee0bbc95244f580da01ac034911f24da493c90f9277010e0bcc27a8812884737d4000817f01da00e4211843da8ea1cfa211c5d71bea00040bf80ed01aa01b403580690042087c0d981bb08463f747d68f9703520e9c1d5900f0e323faa211c1b3018e005c05584db09ae031c0d98017015206d40bf80ed00720354036806b00d2017401082d905c20edc0d491b5230a46548d7918b21ea108ca358111087a1bb23d0c5db24391c8617795988b7b108c21e438d83760e3221ec08504861b5a1c6c0e701350d4e2de870c84ef00fc0dc813c842f035401081cb074e06a20b1c69b0ab10026227957d0ab1000606c80c700da01a40338021002e0024000885f02c647f429784c504ee085c79e8e8f1cde07bc48c8ec706a610f40a48e510366073c073804301363ab437b81150719085e06c80c70a6601b4035806900ce13dc10b8eed1d1a3d1c48c81ef0ac6187476287a11e221a2431a8f490e4225d23d0c61d05d203cc005846f001a004cb27421789ee0364063852f098a14cc035806900ce01740108017084211fc73c8e990ac624640f78ed11dee085c3448f1b05d20d4c21e81491cb6073c04080430f423ada10bc06d00d6019c31a8f4900ba0bdc30f897510b620a4237942d042e1c1a13bc85f000201b40338276a3fb000442f806d00ce096c9228f3c84b739b47a3847b1ec1058e42f800104b601b4033816323fa3cf476385eb248b3d342488f52a3fb019c8fe8ec50bd639b47a351fd80ce11fc8fe85eb1da147f623f847b2ba922fe04082e901d21c320b1c85f000201b4033816304ef251c7904163917e217c000825b00da019c0b18f3d1cde01b403382771ca210f68fe941a84ef019c03680691d1e035c02e80230102039c02183532cde47f4970859503660ee40e788cd05763ab41ad8f01022a0bbc12182770e9a1be436b843d0135231617488c482c7002412d800110be058c45f4e6d890a57b26fbc0671bed23161778efa913711fc74c416389ee0794034806702c6226c74c416380ce187423f8e6d06a64b84b37968303b20efc2ca808505de393c1d080e702c5226e2b180d700ce008c44d8351248a39e472d92e1053a47f41dc8f1b05762312922c06705c2506c73c489b8ac6019c73c8ee30c2a0d4c8fe889b117a09744ad48bf90be0004036806b00ce3bbc776847f1ded217e45f803d0932217c12d800901aa01b4034924524ce175c2f5926901da079495d90b1227a4a6c97083b5078258dca0d90eb234606dc80152e18042005c0a4529b80d201b489e80ed25354aee07685d700da01a4010801721ae45841a98149253706cc875526980da482a933c8bf0932217c03692671232482a933c8bf0932217c000825b001201b4b42806d21ae16d403680690042005c8b081792cde153c1a9814910a2073c2d65245917e1264249885f00da4cf2921c35d0ff143ae0bc90c7a9c601ca84cc2cd013922fe42f800100da22fc4b5d245263122fe036800110be4b4c12d90c700d2453445f896b02f25a5a4b5c06d263e01ac9338069229a035c06a8021002e25ac43486bb27b20e741cc81492cba20da470c3b907e122fe036800110be4b4c12d90c700d2453401080170bd647e40bc88bf12d621a42ca88e092d71914325885b2c4a215a45fc00110be01b498f485f891a121c2408001264e096c45f85eb10be12342408001079e05e490048bf90be1234240800100d222fc488c17922ad22fe48c920090bf00240008481091a0f3c2ecc56310990f3e034915682c70d6c40d400184b6002406c80c700d2009400b88bf079e000422c855302c6121c246904d21c6158c29785eb109a05e4840416380ce009400b84590aa6116c06c80c700d601a472e8e6310be39e42b18e730c3a14bc2ca895f2cae17d4b3486ad0c1e09ac1d0400184b64b842628009079e13dc45f825b0b6a035c06a80c700d6017448890eb248607bc2b1896b091a438c84c84d509b614942f590df1f0a420404380e502f21764000816320d642ac86283a7082a0cd41e2951092d7131427b806b00ce01744b58e72a487019c0349216a1d7019c1e7800900d243ac2b192179cba45f6246904ca1d7244400483cf22fa12348be84c509ee0364063806b00d2438c84c904d09aa136c29990df1f0a021c212803701ca485c23795d721d545f603384c509ee01ac034805d1ce639744b5ce6309aa39c421292431cf124461e78067090e21162428e78879f01b403383cf108a4344b458e6e908b4b8412d43cf917e096c004896b25c201b403385eb0bae03540638069004a008400b8e6f208641e40f78179079e) (ReplayFast.packedGroup 6 0x108c7b2847f1e8616f472b81bb1056076c204885a8847019c7668f5d084617cc42a46df90460784033811100ba20dc36f940d01ea039c7ae87151cad1b7e03580671dea0ba417b8f191ece086c3448f6510ca0e6432688688047063c412815d082e019c0c780d5018e000410b86f1046e1c7472b8081007e01ac77a811101ae017401181cb078a0ee475982bb03ce5904783872b0e5a090c38b86df08c605823d7c4070bc61f7c3c9471d80ce1c562de96628de3044403385d70bd23d8c376c1ef09ee158c38e8758842f019c0ae818f000204ac06a80c702e63b3410b8f4308f63d7420b8239046217a42ad8f630ac6250409b83c3117908ee34b869f071d085e0c780010256057403381731d9a209403380d5018e38c448c85e91ec625542b18231039625420aec00100ce057410b823b02ea05dc793423b842e063c03480671d12122c8a04217800204ac0ae967100ce063c03482171d12121c4c4890c842f019c0ae800102ea04acb388989042d0576033823b02ba085e4698f2482bb019c11d818f128e0004033806904763a24088806b1dd6063c02e85bd1c961fec26284d51e4613c421282731d821ebc38a951702ba3c740f382171d4d057611d806700ba00040358eeb00d23a242de8e4b0ff613140c784d51e4613c421282731d821bb428881112a2e058478e85610ac63c9c794815d2706165c29b82170b6109ce01f8081022207841c680e70df61bdc38b86db0f5a09cc0af46ed8dda08ec0c780670de11fee11d818f01b2031c033852f0dda1bc62f585e91e4e3ca42ae884c8ddb019c034823b1d12063c7609667109a3c9c2b185e51e5116f6063801709b6576a11dc18f01b2031c0368487091a08ec07280ed2d0a5a24977900b23e2136c2f5852e8477000401c8073031e123424380d9018e01b437587972d0a5a24977823b0bd614bc26284d525d613d6278910a84771bac38986ed000200e40c7848b025601ac034805d104616f427a91ed2282495c71887fd03c2044497484f1084a08ea2dec00100d2208c37587130dda063c243803900d601748f5913f24aa1ff40f0811102c2118c232823b84761b5a27ac00100d21bb437c818f090e00e424580d9018e16f42978855098a136c37884f50b6a05742ee897a8de343f41c68f928b7b1bc43a0800100d2175c2f284f521fa450c0f2821f037606d47c985bd21e113d600088230dd61c4c0c7811109ea47bc3acc1ef0ac6058227ac00102221bac38986ed0072063c035805d0ff61ff40f084630ac6119436b9259047709cc3d6418f80da37d427a96850eb237d4000806900da13d489e8175031e00e406c80d5018e0084971849f25ba17ac29784c509b6400c07280730dda1be404d81b3037208ec8d1882f876606a23accdf500da5a2427ac18f1bea0004036882f09ea46c427a8e19031e00046fa875900da031c00b88732bb619623acc851022205d4077812b01b20354063806d00d6017432c8e1b1c6225ac2509275266a0ba43ac86eb0dda1c4c37c951726161044a8088a1268d25ae0ba80ef01b20354063806d00d60174938896b26620ba43ac84110dd61bb437c950111424d02718c025002e13549ba956b08b1386e81184a1203d22860f795d290a301b403491fe89eb00046fa818f131213d238dc1ef02bd13d641780d701aa031c036806b09ea05d4088882311421044b4a82310bce06cc70d849f24de4afc99d82e901de1d640f786eb0e361c9c1ad83f1032221440cf91b69c3705d4036806b00ba49d499e92c5268e0ba4078875903de5422450c4f500da01ac70d9275267a4b1498582e901e2228270dc06d00d6127c93792bf260a0ba407788a089eb01b403484f49c33063c6fa806d104e26244434dfd862a101a4c4c5eb123125ae077806d00d601a48ae9271260e0ba4450488792d6124c24c933c905f01b40958025002e221c417882708b2116c4bac5570d36227e14e860e910f106c06a80c7105e08c41e2806d0cb2106c06b80c7066a149448c482f910e106c03680d701aa031c03480232d2a08c42f583b9078a0aec14e889f093e456c920901d105e4a7244fc06d00d2458492392a3204620be0ba82cb105d221e20d885e90e7196426d882690bf0354063881383ae08c23d0c1ed2755063e0c7806d1c3513d68ad849f22c1108e2eb87a085b30784a2d418f884637d4000806d018e01ac034801709ea063c0d981b510e6124c24f885f1f5a462c8d780ab0152136416c82e1236a46548c2808709d243d4177881290e701b480e85bd236d063e211818f0bae37d400080ed007201b4034887322b6078487548739bea00040bf818f09ea175c076803900da01a424f885f00e61bc43a0821f03c2077c87a485f80da16f481144f59bea00040bf81bb10e5063e21184f51bea00040bf80ed007201b403480730dd61c9c0c7915b236e06d4ad1418f9bea00040bf80ed007201cc375872700da01a43d0885f031e43d242fc0ed007201b40f090eb036a386227acdf500da16f427a901d093e408a42dc0d701aa0e9c1f844f5800206ec2de84f503c237d40bf80ed00720354036806b004220a43d0926f10b606a41d583a7253a4c14177947890b701ac036926f03c205fc07680d701aa008c1dc83c5077e0aec94e82ef28f21c6ca6d93049053078407690ea89eb00040368069227a))) (q (ReplayFast.packedGroup 6 0x16042b68d089e3b15c4b024f118b065812783c2132a813bce2b585429dbf17c40f982309d8707cc0704e8d9416119c50848b5800222d2736c2690c2938c640786b2941f08445074e1b9c324ef41a6492d800224b2490c0011241386610981be9bef0c1c3464df58426178cabf81be8607093418182c29b9f032c06482c3005a06a2692c6a30da1348608c81509a3f16042c1856d1a15152eafc854a9a370cac3494a25860e19c218bc2e7062d1cbe175872e9323039ca7546d983d21b6237fc0630dfd15960768564931303a4a3449839fea3f3a4bdc0f72b1d05960f7816492f307fca8f471983da1c623abc0e90ead217e34e885e904b14444124277822609da4b5c0412131209e2468e6c8c7318e4413496783d606524b1c63d2b71257e17f95ce85670bc4159480b81e6202a3ffc0650ffd1c560ff871492b707d40b54951840251fa4a5c0ef2ba1251e18595a692830814a4c491981fe576a486c1f929f11fde07287f6824f07fc09346f1860a1bc2484c1ff2a39236e181937091a7014413748bf897e12f429b88bd88561562450c2a30d21226e0cf85ae91274ef41a446e78dce4daa448c8110d6922260cf872a91031dcc1a3487786720e1a439c1372bf921b635293d890d31a5c35e486587ba58fa42fc3b1076e4ee242dc0fb2979215e34e863690ab1a1cad886b890a31a7c1c5484d82fe00e4a8c483981fe02ba001c0032c9909fe121827e906f01540a8421b8436578c8c048338c92190c3268dce904b121c44347fd9456190451246598cb24e823fac6591ec21fd47b24659a53e19623fdc63b0c92191c69247d59a42347c68d45bd806e16f2093c1270fa91e9e07c95248e5714dc2d6471d83fe054a360c6a1085e19b62fe80328cd70fec1d983f88bb309349d945bd81ca5674039456583ce05e49fe940688fb0fdca8783f0884708041fc43cf848a0a3a1c6c66b01be19b212dc0530151085e041811503ce4ffa0c7c5730af215fc6b3415d803e11c202ec63d004758d435a400180d2063c011800100ba122c246917080bb01a40338e9509123a62000c023031e01a403380010902226a000c05d123201a40338023031e000406c80c702ba39fc746825b1d2614bc2de84c509aa38f4748803f042d096e011967882bb01a4243848d22da12340348989079e442403485bd01b2031c29784c5091a00e4076817f08fa3e7a02ec023031e000402e815d091a17942f5806904b60e340f29172871b01a4884425b891a17ac0349109091a1204034825b22ae01a42de8f9e84b705fc07680390bae06ec863415d80ce008c0348dee80bb01a4033802300ba59e4749405d831e008c0348487091a45b2011c18f02ba1204243848d00ba4c9c0118989000205740ba818f00461594000815d02ea063c24684810072017401181110bae179490080ed08460e320aec05d004600040c7815d02e6019c12d85111312209423f8ec482bb008c0c7815d0acb17642cf415d80ba008c0c7806704b621342f285631e8a11fc7b4405d8e3a008c0ae818f000204ac06c80c700d6019c3fd872b02ea20943fe86c100ba159475d8ecb0c3a26444b3844f0a5e17944af856312111596035806713123bcc30e89190bce257c2b18f5e80bb05d43fe86c101aa031c0358067004a008400b805d08b617d4b2b860f0d521ab41a889830742105c1df83b31d763b0c05581a906ba235c43b405d8c2e05d43fe86c10a9a04ac035806700ba167c4198ebb1d9616f426a85e50a4a390476489090aca13c43ff81ef1d7e1e9c45f483381b2035406380251312179c20b823110be072c270882b8b5a130a3fec025002e11743fe96570d7616723fec06b00ce20943fe861d1de6262475d47fd929604dc09a88888d831aec03580670b2a1b042b187fd12b62094324863f12c6257c48c83990e1e3aec46d898306ba3b0a412c0671ec2262476847fd81b2031c0358067089e595c297895f1ec21874779472b8046063c39587fd0b2a17623fec15d00461cac35d818f004a005c3fe48238f861f6c2f147fb80461fec2eb859f0ff6175c0008173031e17662ec86c08ff700040b9802302ba063c012801710aa1fec35d85950ffb596cb2c47fb800205cc395c02310d21674395871d004615ac0c7806d00d6113cb2c88570c6a192c32b86b3102a0fd4436870f0d022192395c18f004a005c22d96592cae1aa4436471d831e12142438df68e2b169c0d546f1874a4e92376c0f31e351b7e159875d2bb9159606b80d5018e019c0108415066a0f1416f83b70352235c44988811122158c3268f68871b0784088838d0e2e1cfc10f81bb2031108e07685bd27ea0e363ac932c842f0e3427884250dee1e5c2574023831e2094011818f091a12042459329031e00040118217091612342de9219025605d421190fb2ad620e41dc83b51065108e09581db1056086e0dd81b51f65085e00082170bd2175c0c7802302ea0444376818f091a122c9ad42178002008c0ba818f0bb2085c011800102ea1b044344217831e085c2b289790045085e06c80c7043614bc262818f0046122c0008175091a121c095806b00ba1ae440b87df0c724a0c71885bd269a40bc278842504e6178a011c001004605dc9c8818e8047063c10b802308ca2132011c21700ce000409580231d9a01ac77a815d031e1b7c1ad835d1e6e) (q (ReplayFast.packedGroup 6 0x98c30755ed874e1b42af1c5f904ca183aa28d4510139569e29285f12b4e08c2aeec2830bfa095aaedd5db097a00c4012801f1179576e06684fd289d54ee21d812b0ab153b635686c0a8d714dc938c0590c7b01542ac42d185a218f46af509986721a9c3504da3a1320af24f9d1fd0981253619c83b08c7b0b444a689f305a218f43518d250fea130c21b843907461a8231ec2d10c7a0edca7682d11b5e0b4460383b924ce49c231ec9f32c620b44a9d946b1b4636bcaed863d1b51576e9178bacaa7754ec25f427380c609caae8c1370a8942662fc9098ab9f16042218542a9db14942f894ed0986452c00f885aaad3016422e553b8656536aa8ec4452ad12d86144951c93e70b446d8494da3fa53bc261488d96c22ea40ad89da8fdf03ec05447b9826a27ca3dbd45f28b91e9634c869d0c6118163518d250fea1b3425e88b9086e16b41d686a08adb1e6c3d2454988ce19142bd860485a30b442b686210a92575433284b5011e2534ae84621834a0faca5185ac8a9315b416895d50cca195c1dc9631297a12d425b808f0a9254ec3db8b05111a2ca457184670c42573c59847b78f7204ec3db8d290fde3652a9dd63117c230044638c1908ce54ecae7cd252ca652341f580e10a521fa2a9dc621183d1fbe2b795fa8fd30a7434946058c0a1ada3dcc13b1a4a58cc1d3856b0b5a1a6c307860d04b210ec2a346218f721914302c8150fde18822a4c56d077258c41db854915622a745918b2904ba0d1c3ba87e90c0a18fc571497f841254ea2a4c56d05a2573c1d984b5011e25fc2a4813b06921ddc3e48545288b15acb194e0784ba51122a4c13b0f6e0d242a484431a5125fe09d95d50cca381c672897f1baa0d24692877107920fac3c680e1080614a410482130be236e2aeac6d30d9a1a5c1d385acab9f58c425a808f1826231c60c95cf1a4a0fa41f595d181c214a4aac55cf983e01742218be0aab30cc4349548d8c2a183c22995588adb15b46bc54658fc21c1aa2fd45f0d253b7ea3286928adb0ee459982d10ada14942f885ed291a0ecc0d995a71dbe15ac610813b2aae37aa76fcedf0d2616b434b869b2b73227c35f55a7820e1a4aa8fc6ad071515b61d98cf518420ecc6e28213027606cc6cb856d2b0e1444a8f87caab3f036c118559d826e26aaa46d48d07722ccaaccc25d1c7738ec35b553186620382a8fc795080e0c3c349548d876e30846eb8bc704ba04ec1a6813b0a92110c6954ef3924637aa703c13b2aae161c68e4873abf221ca6a1c5250be134ce3e58725030d1f1634f83b08f73161c35b476186625232268c5250d150b461dc94f909a20b4457b44cf8d461b32168c3b729f2134425687c5172e34cc6b6825d012e0d1c3ba87610f720b44a4584ce8f8b53e45fa84d1876e0ee426887c515d62a74591844504ba1fb430347c587722ac2268d531076e134409d87c52a3e1f140d98b8b04ba53bc25e8031005e007c13781511c0d1f160d98bbb1a86025ca7784bd005e007c05881511bf11ede09d92692aad1346b1884ad17ce2d146098c19088a025c26887b70fce1f14301863d183e3bccb195531aa6235e2ac7c051016154c61dc95311665562612e8346aa6354c4a7cd1fd29f154c61db95308f1710dc3c5557f8ae22e8aaa8c8ab0c6a0a44348548b861e522aa98cc210276375c6a484450a92584c5e355258a120382a8fc44528fd54763568876aa331a5c2d64df79bee0af2055c0510155545e27e85ecaa1f10e42ff5509acca1e32a80d4db097a10e4ab954f9897a53be27e94ed8a121a2aa75d4db0979538e8fe84bca10741b484181b71f0d536e27e910aa97b14fc0d385ac925324a435b549f89fa12f2a4cc63d0d69522e2888692a8971ad4407877128960d22a3fc3490a9315243bb547980ba33aaa35cc1f18262f9c60c844500b951a61f385058d561b42218c4310a0a12f2a2ec5090ce9513e11885f0a83719f44cb541189aa13f42aa85390a6e130aa03c4fd0a6529a6109820f14d14fee6ce85771b014fd604793670aaa155c21593bd827e00ca714ce290d654eceb00834aa757130c27e84e4917b023c01981491179283e5078ace9a274eac689859314d14eae2c6859114454e8606e83f8a723084c4da5383a7064e2698b8d150b22289a9c1cd291b8615d46ca537180ba36f29a2c213161d4ce632386491a514cae2289550a64b0e541c253218ab24c7608c8148a63754542f753198a32178a98bc58d0af63612980c57b1b1924de00089369263000449852e18e6615640958e189bcb34bc6f2863f1bb54aee0fe83f6a537009494d52a5a8ba1ada94fc5250bd94a76017801f029d4a6e06c84c2a4ef10e426151fd887247f26fbc2fb1bed3ece12a8fb2a4e3581458752698ae2161c68452678b0649562b88d84a49f190435952458c9a1aca90fc1fb023e06aa783c3c91e0d48760848532a3ff54d470c51fd885618328dbc80f0d6946d609d8b28a36317d48c251af842607122a4c7c90a9115b667a8b331af215b46cb518b855a0b4c15551858d4a18c2714ce29101d1fd6351846c8cb319643fa518182762c3a8a4c3492b12101a895d44f0d69442e284868ea1d7036c11c50c78bc614d629a86b8a133091c309482388864ea22b6c56d0276084c41195869feb035c0194fcf8a4a1a4a7d9c2470c1d3d2609d8b329e47) (ReplayFast.packedGroup 6 0x1a826a6c05708b2053c19b842e9a5f34bc2898d4cade3046c08e86a0addf033406e8238addb0cf41c356eb8362076a67cc23903b5332e03480d507ee0e1265cc53f0b5932de28c8d0f19f128265098cd10afa32fa503ca09140e16242b78a0a9413332c65b857d1411281e503857319715ba629e84bcadc315fc5244a47adc2291a259c4e1229612cc9c556e79a5615ec6cb557faafe3424b72c59314ad55fe2bd857f144d2e46abf8b910afe2722934d2691a0215ec6ac56e39af25b86b6f8a570ade289ab6fc5890ae63422523cd59148e5b762be8d00adb735dc54285891a515b665cc8ba70ae62762619ccb91866056c50356d7986e284c0ad8cd0adab0af418382fb0d215b4e06580c907f15b462f685f30b8a54f2b67c42908e9562615695bb054d378e31f8de2aa630bfc1fc4e1bac621e0470d83e92a65386eb18865d0f02171434883e92a611dd612e958929ae1dd41e483f51c35556e2e0955aad9b03342ea56cb87d2199436756c9aa8e1b32b63c5270a3e0382b62c6a31b5d384e0ad8e12ad871a6c29c94988cdb17ec33656858bfa5a12b60c57f14e15afe9b396bd88921562b5dc59f0aad5ae632e96310d1a53cc34555e7abce1ae236fc2e70dbd5ade07b867d05da4f92b5ac3c927895ace69296a70b9d1fae09b83488f571eac3f547e78fce1f72b58c05529955abe3ca8dfcad5b01f41545489a9121a1ab55c31526ca1e442004e1b9c364f02a84d50910415aa63b8871ead4f4f042878d24ad4b141c2e756a38a121e2c26156a184322742683c39d2ca533f618382bc8aeb15d467e8579143528f651e8d070ae62882b38d6710b611e461fa8790ad3f0374297569b88ce4d0ab4cc12302d912fe28384be947b15bc2c48a508aeb15d42c78a3cad2f0074016814e900f1f7c40356958b3258cab48c2930c6d1a0e18a868290e704dc439568f819a174ab46d1fd2d17141c25e53a9887e4ea2b44c6570d995a161418636acb7091cb2d567f8b6a1b42b2cc5b52cb117762ee86b6abd700740188458ab27013415452558bea564a6b4c26d0c29358e2c68d629acf35a42c68d049ab7187cb274d1f8a0212d426e418f8112023c06280d32bd504e66b38d1f0272292c0c78d5a9acf359c92a967e9acf354c6b3857b19fd5a0e2388634a7ab04249ea54a1a282495c79392ad216e4b3c17a835d02ea03bca50567f9a2e15bc6c456798a0e142426744638a6e118ab38c5070ba52ffe31b8631050e19c24f3d67113ce15fc5ff56718b2215dc4f1566f983a19345f0566993b215e45d353818a1e4e02b33c33f068200cab31c51926c94eae9d584e2acc3138c07f8532acbb0c54200565b85f60af2b2cc3d70da1593622795f1885612f2af6c33f0bf21a82aedc2930d7d508603094209a1f145c2898d0e9a4f145c2898d26abab1ab414485f50c65569e34b854d0d7953be40a85150c9a57c2a4cc6370c6651e62868470a5c3113cb12529b8d3618ca8ffc13b15c5215618a85190c9a2152783c3152291386e32b86829c3317d43084dbd82662a12663c033067e1b02449c42b09811b5e36b86470c9a347236bcdd30c96349a168c04f015104be168812f2535181610985de825f0ecc168812f0a6e16b40d294bd1112569caed44ad91e227521a5c8f114e904be1d982d1025e0edc2568605111253e461085370b5a06346e2834b166512b609782d10a6e16b41d38d25184204bc16885370b5a0e9c69288892c9a2ccc1d985370b5a0e9c69283b7031a37141a5ccf5178e375c12e8cc71c3504be1d9812f05a214dc2d6818d11120d2c60f8bdd1562303ca7c8c13184258c460c949900ba203c21d92e086970b44444812f095a53e41db85370b5a063436b8dd51a8e2cc46798dc3178a0974b00834b0e691b5eb188dbd0dae2c8c54e8e0716511b5eb1885370b5a0634449812b2ad622fc2ac856b0a1210ec3698f070dad36f66dc8bb31c0e36f2256c3b70959331e0998a86895b37ac1688537111216b40c6812f1b8a12b42b585772ad604ac5828893912638640e18cc7012e2dda256c2d1111204bc6e28b330a6e16b40c68cf50d6e203c3998d492c022f1a213c4fd29c504be16885370b5a04bcb1895d52bda0edc32b8427095a307c5f08c190a923002256c53708c610ec2569479027247faa3ccdd5178a34a46ef937184ba18fc8b751ff8d6e203c3b883490256266e2cf956a8daf51e467244ad9b864dc46dc44638b3e1552213c6950383113c306412fa3fe0b441d98889125a12d425b94bd011e53bc6e2965908a200cc610823d087614dc2d6818d095a04ba09cc5770b1a3422097ccf51bd6375c599899d133634ac109864b0b1a1ae44078815102e206439987df0f2a38640e085df0bc64f1c203812f027203ac0f884ed05d61c1436b8d9708c6109ab2cc2d1111252f429b91ff0ab213940278148aca30bdc3a954ef8a6e113c1db96250ab2139402780a9019603f4a08c6750d2147fe16885370b5a24b425a81a5011e14a407091ff0cca57528ffc2d10a6e16b41d9888909aa156409594110ad606346e28cf51bd647fc59941bfaa6a06fa94dd29b077253bc2618031005e007c21b88bcac9b14dc227861528d64c82b1bc6ad0bfa1a82a9dc04f01fa02a2303c5f90c190d2e3b987e7069654ec303562b8856584e02b845aac03025c0e055f98bf2))))) (q (q (q (ReplayFast.packedGroup 6 0xa0419d825681b30ee4197832310d622d400b8455089a036409f8551271e538c0e7910a927721bc2c9893a81b30ee4197832310d622d406c83312bc2005c22a844d27ee4b649c794e30cea4a2c34553f78aae55ac34b869b0d3e546c307822705220a741fb8386a51717ac2f281db2a9a022c87d8032916b18543068291053a5d0206cc86b07725cdc1918331002e4fdc22a844d01a60364b7e88b501b2113422a80d30b3e359a92cc297071d28261c282910c1e25a634e8695071122d62fc82630502095a435c01724b209b4131886b0c1a1a6c2fb8559027e4e3ca71928b1b6121ae92c80170772098c305886b027e1544b79486ba8ae15ac00b844d24b25404198826d015a098c12c8323065e0c3c2ab956b0a764e3ca8d88b5126254f44b489330afa21aa45ac2091412101c3c687712c8600cc1a388b4ac87214c492c57f0b262492a8dc1db21f65d3aa2bd259002e113414f829d2a020cc413680ad0522098c1dc9737065e515c09f8553271e590ca7192e8a8af02b41f981b32976089c0e5816f28ae15342f389f2aa034964131826d06460cc400b95010c1a1a6c2fb8559027e4e3c9fb5501a4b20cbc49b829d05220a7c131826d07725cdc1918331002e1134a80856b1ace034c9fb5501926e02b4a80813f0aa6590c91592e8aa0302b4a5d96ef27ef19d4ba4525986460cc419780170c2a183c22a85f9051e0e8403e82aa93e75c446d84017802e58944f995610c0e35a430a860d0bee1a5434e92590d1a1a4c291867501a2035ca8d92d9ae2a36c2523c3a12b1127ce00b860d0d2a1a7430a83b9065e0c8c148829d2dea291c00b860d077255843038d692c4a18542fb832f24b20cc4056829d05220a7c16092d9029e0754b8a89f30b3a17cca8592e8a5b30fcc0d994bb0396167496c8f2725e6402496790b7234e039401b849900ee044c0f493f6a977076ca09974aa4b324dc6d897152e224e3c0198ccb819e174a00bd3a72e7e5b8c00b95012ac2332c0e5910b8b6236c2665c01719960ee492c86930a461a34ba38675050a51c49bb80db06b64e9c0ed81b1221617940b597172e46280c54086451459332e92c80170d26148c34683b9274e55849bb83bf07420ab415782450616182c1a18675004b18ac35040178772496419783312bc2009419193a72ac25cfc00b8ccb1b6252ec0e585b12d1a16b2a5dc1db011652ea00bd3a72e7e496419895e10646558414e860f0d3a1a54a868019002e36c4a5d953d039616fc2d654bbadd6076a012c3312bc20c8c92c93a707725d0c136860b053e0a4414e84592ae600ac01284292e9a15acb9f974f2a7a089c29194baae9f17cc2f7949d03b55d36af097370b3a4ba2ba5d3f114095bae0cc80e10a4616fc2f85259a4b25d1cb9892592e8e0ee419895e12e6e5baaba3c8ab0bea0a24ba2826d29a55baeb75826d0c160a7c148829d08b255cc214859702724ba2b92c20507ed4ba697992df2522402479392e924ae13c4246861d01ca0bbc00156eb86460cc419793a72ac2183c34e86952a1a015cba3867511725c942d596eaae8f5d24ba396eaae9314bc3455259aac25d24ba5860b2ae649648858db0ade70d0cb79574b91565cc2ba4d3a707720cc4af0974304da182c131829f05220a7469884592ae60d0c214842f0d5e185c31a86890b2e402497992e925be3c9c97680eb2a595d0e19783231156183c34e86950bf25434147804d2e855d1eb92868b0b5613f429757458d5a18daba1c3a105555d0634e86952de943ae06590eaadd70374b7796eaae7f015c0a7573d867a06c2b92d6fb0d16143c33a567383ee076ab34d7030d1d586691c900b05964a4aa6dd669176d4fc6b358ec12ce639a2945c5370b62073c2ac5287a7e204f25f2cc1b0c8a2f92942c44f09c948ce288935ea44f113429c8558a44b4a14b0c92249fd3260c9438fe9059a489a915c08f2e49442eab085ab29b6538a7f7c52122153f567ea928b1ff60b2c9194fd59faa0b1c1668fee9fab3f54164922aae77185426a868aae731a5ca4c4cb9833a32e2b9bc2fb057d5cd62e985aeae670bec15d569f81925a7ab98d6ff2e5f5c0c346572dae065bfa0fdc1fb02d55cae02c860cae53091c16054579e4e469c92b9291216e4b3c8a0817528ad5c9e0fe81b090835c8c4205725885600cab91d10520fe39d40bc9048ae4304440b05105ae3e3a540bf9104ae3f05cc0ba8ecc8eb713cc3ad571d8ab21a5c34f853b26ce0914999c38b26660e1ab66c0c92d995c6e2929576ae330c3433a5717a4323d9496591710ff24a0a883c563220d5c5629f819d2e225c4eb4585b0ae2316ac2d684bd033a4e3ab87c1990b59595e34c96572ccd5bfe34996ff0d195c3635696fd0d411b6608986d8ae170e2cb84c1230d415c1e9569237058e4a429abd34726124d5ab82c485093e3c82b7ec33b2df9332e03580d7199551c60299470ae07032c0668674ae03173429b9258adff140c29756fd867a00cab7dc5010a5d4abe74c85631ea549662e685b10332174c28791438a021a42794d2591e524abc8a187f923dd5be628985e2adeb0e1cb7a838aadef06742d856f584020fda7d9cfb3058537260cb80e09acf4d9c019813f0aad34c669896f51acd35ee34f83869a6334c46bd85811b915bd62c385831a313c8e28a935e8aeb3c8c2ba56f38d5e) (ReplayFast.packedGroup 6 0x17943668657061a19bc34092e98c921afc62b85f52c4a183ca6a9690a5bf09a445552d9ac6612a262ec4a90d46517469248b589521a8c2528c3f0a4e147c47388e51a3e34942f293c2895327e42528c3f0a4a144496c8c6518c630f43268c4725d220541fa8c3726ca4fd2252d2df098a14444fc88b511ce239462394bb0a5630f4254857d24ce19742e38c5d08ee119c9fb86a30d7a1afc2ca8c43087e4ea43e387c10f521f34252856902f205d48fc9079073a4e9cb9f53f793f2311c61e857d116a31949fb9343268e482c2ce94e5282645840bc8173255e435ca7ac04900f953963958c4ea97712a432b8c63188e4b7c262851113f230f429894bb0196319433786a329ca165462193a90f961de435f839d0fd62f42a72c9f918c6195c61e94bb18ca1aa435e54bb8c9a500634095b125d315fc35944a9987a12a463192e92976193463244a993f2311c61e857d25be144447388e50a5652ec63293f7280217942ce86d30d9a58bc1e48d1f0d2e317461b846726d6203c40a88190ee21ea43ca840326be12a4107843b02fe2af41a48559028a2f42974d2e929771a8c267945d8bca1af2974d2e918c614446328c4713f215fc359881507ea1a1c36983c925b230dc4fc831516ba55041079457878a2af296fc5c50a0613f4366869725bd511e35486690d9d500645a92e90bdd4fde47388e50c8a31749e9d6b90f0122464488800a68322d49a0538f80ae11629a0d2e90be12bce2e385f0916b239c47288b525d21b3436881f7061a3b7c57989f89dbf0424a214af3a682319497485ed0b2a310c2b58edf186e22d436686d1061a0f2410488e711ca4e3ca9e8af315794e3e9748edf116a1b440fb86cd061a0fc406685090462226c6275341916a4ba43688edf079227e461b820908061e3c40894469dbf22d49748edf0da124861178d1e916b4fdc631938f0d46319445a8c4312421adc40787c326824ba4369534191ce239433186652a7a2af42a2813513f122d696c8c370d5231743518c65271e311c1049341102a20643d48795080e0c3c9e98bd1116a179c3698c3d0cae152245ac8e511ce1a5c9c793f718c650043518c65188e1aa462e8555087627e42bf94570bda144445a8c3ca8af4fdc63192d9121a1b143485401844e55240a285e70aad4f4e3518c650d2e4fdc6318c472682203c3b8938f11ce23941a4812b27a6155c55e85e7044e55229a0d3410d6d4fde3518c6525b230dc3548c5d0412190435a88190f2a37f49facb5d076e30ba9e9c13313f14e3e3518c6525b230dc62386a918ba08241e4938ea79b54fc35a538faa7e4d049e98c3c880b0c5420253418af630f2974c5c1189d4b7e2d58c4ea5b30ecc617528b8266580a933c6632a853b7e1eb8c2e9a630c04ae44d1f87c20f7c07049378b8217c2498cedf0d1524866218571188d21062fa960c856f499c680858d1ac9035685b8f2702ea4502063c05300ae076a00bc0cb019a19c2000c3c3078a005c00080d5126e113c06340d58a4a517c345962528ba1372063c017000214947dd8693066216742f685f3044e4e1a000c017148e57e4000844f10d6183434d8559027e01a449b803280d3022404784e28003005c1df8a470b420adc010806700d2031c06a814f04722484498800124ce210215bc5a1002e0ee41df8a472bf234c4b1286150c1a1a6c34e86950bee0b046d881391fea00cc65c8d1f0ba6036c10182b7279a43ea7fac08b011e16c26e4c6392cf534c600b83bf148e57e42258dc91a621a6c2fa860b1b6232e40ce85b1096a174c06d86752e7534c6afc83b91b620b0400b95f9148e0efc2258dc90a7e06742d884b509aa55d465c810f03663fd4499938d1a613fd6307810f29ca34c42e993cd01b6059c33a8ff50d2134c62d083a107e634c497691a72522402496f92cf09d6020c0f494f505e203ac0329400a2174d6c9a0848d1ec543ee1c48293071d0ade1d083f3051e4a449679141056e495a1b8c3710d413fd614e8a089b9300ccb9f8cf98116022406280cf19f1291e2298d68802f0f1400b493b8bea24ce35682892931234607c80ac90d717dc226860c81b348ac2d840d781d21cba036c6150c1e17dc22c4017abf2005c06c81d501ae589445585f5089a0964435868d0d26197c330852b2e36538c49983bf11a2359c035806d2e8a291a468c9a1127638ec46849f381ca54b2499c54d0aa617942f5971103b64a2c04590fb1b9121ae06b80172c4a11340ea80d92bf221ac48e89371acd247606296fe90d7005c06b9625089a075406c95f90a9a21ac32f94e31b625c04b88486b81b21a3206bc01703aa0364afc886b0d1a1a4c29180d70c1a1a6c2fb85590cea04fc0688ff481af21ac06c86930a461a3400b81d52bf2113448e867501a2035c6b3491d81b221ac3498017089a0754afc854d0bca27ca45ac64526bd21ae06c973083ab11546b440d9802e0ee419880d92c4a22ac2fa844d08aa5784131829f05220a7443588b529321a5c2ab813f03aa4e3c2f986892d0522d6b9b94990d2e155c49b813f1ace4fd49c7852f08e219649749389126521ae06c88ab053a0a4414f826306625894af0801708aa11342fa8323065e0c3c1dc856b0a9a154c2cf94990d321ab4a5d8209044e072c0b78129271e37ac9528937123a54f206cc3b92e6e21ac06c85f904c6)) (q (ReplayFast.packedGroup 6 0x154c1df85f129c2040c1fe85d70a82001c14d82a1062e228431a800b017a02fc06181e1226e44cc898911b0c3a1214ad240c38102030c85390872156424485284eb047e1874b2840c3837613a411091372262443c88d873f0c3a50fcb2340bfa27213a485640bd817a030c03182e9017e147417b90d88a3b06ec274942522310bde872908f09d6207205fc2e900c6020417b861f09f2593c05f881d001e44546ad908a85ef0ba403182f7037613a4a12911285ef422486884ef1039030e06182f7212a13a488f42f785da020403284f9103a02fc91040c3a24a13a484d40bf85da030a05ec635017e07843a180bd12f619f43b686ff0f7e0bdc28e848522451bfe31a904322c606ec59540bd83c202f488a86ff208d1d0e0f080bd2232413c37fc1bb28390bde30f867d1656082c53f400b8c6a0bdc3a182e90dfe002c0f08f9b1f423e7c33e84850c3e348a3a1cfdf1ee23e347f18fdd1fca19f424281731451002e00584eb09f240aa37fcf971efa4074811902502e619f430d8a7e8017002c7c29029206619f430f8a7f02e63e7a005c61d1316002ca4184851fa50bde7c88ff71ff23ffc7fe8fdb03c213ac242861905ee002a274c1111ab50e6e017845a862f0824a0a8105009a001c06580cd0be20a841cd839501f2040c1d98693002e24dc362815f062e12cc22d4317915619ba0afc031005e414a003c209282a04142f9804d01f2154c1df854d0b2a15ac2f881030192032c2eb8541083a0eec1d9815f000e0c5c36586ff07f60cf4094431787fa3e4c0f08f772b36088c39f87430e221dac27483171eea3e044bd8f86862f06d418b44e99f623e944bd8fb6862f26e44d2813d008a38ea003c541009a505408280f9020608242f885f329c215342a9815f07660ef41dd841d077e16542b580cd0192032c03383fd0bae13a41ad83fb126e1b24365868f000e0c5c15d84b309762c6445e8b8c963301840f08d5b163208843a1876b214642d44bd90ba9633020410481b721064164832905709de5a0a18bc2090bae150411e93dd2bbe2c640f08d5b096612ec81e81b72106415482c906520ae41848d284ef062d40f60f0822128124f7425d903d02b642cc85890bb2bae424a81ec9b92c0626926adc1e102e606ec01f928704452c66040903d117b06ec87881df04421d0c3b5912f228e44fc33e8b18800f0204104841d021e003c45e93dd0492001c81e811321e1001e00380811ab522f606288bd006616c4b6686c907ba414e1a1842e9ab70784088811520b24194836905309de0b34b5b46ff8206041406480cb018a013403386cb2d9a0fec2d8842b24565bf4b1b8d5a89d30134a0a810501f2040c10485f10be615342a9815f0766107406480cb018a019c274842b0dfe1b2c1fd96fd025253b46adc69329991bfea0a810501f2040c10485f30a9a154c02685f129c2057c274808107660ef420e83bf019a032406580c500ce1bfc9da88db047a577c3649453225e43c489e9147227e44740ef84eb1ab540f68239043207a40d4827903909d656b40ef968ca8a702040f09453214642d485890bb212656b4275968d8c3e1d4a37fc42b0102452caf783fb2dfa04a491582810dfe01840f094532146427c85a90b121760b2427596b68dff020437f9047208640f481a903b209e019427581df2d070b24b5b46ff837600fc89791290dfe4472274c209083a17c42d896cd07ba12920afc20907660ef420e83bf0192032c1fe85d7035a06a449b85a7005a00bc087812507f6138415d845b06b64954b81868f02be0204b41806103c2514c851909f216a42cc85d82c909d25adaa29c17328a55a0e5c681bb225e1d5c8944b8da08e411481e903b209e132433e82c91719514e0dd89ba82bf3e4c0f08f7728a6057a7bbc1731eed2c66897912905ce0c72568cb19136608645684ae195c2192459541fb823e07eab3fc049274559ee024814e9597040411c400d82de05b4064801b00f9002e005846b001a004c3a94a0b9416086410989ac9417282c1088aca95af59ec6718a1704222b5ab3dd67b163e083c538567b8432084c4dd560d887216c42d686112bef10acb4555ef8b8216b2ad8c1372cc9545e2df95170b5555260dd81b7216e1c748d3554384b238eaaa0c30b079d54fe02c826e925310ec49444398d3616b42d884392d15522ea4585e2828b0514ab5552d97225b62a8dd3670aa954061ed841ca9cb0cbc45586930d1a185428186752e060c2ca5dc2a9282b013403e40c18c3e186c97140bb83e6022c0849414816f07cc0d44021839207cc0d480212a5d005606080bb016e0052381c05f0e0552460828067040a5242a2ec11303be0642a2bd5f72b0d50f61e4967ea81b09bc15453f78b224a2a9fac133207d0876076821d00eb50f403a53c989024c9a9e1c17502e63b429a0c69d0d2a0e2a974c4f70b754b6634e838e92f70bb44bd48b582e622d23adc5b50eb525ae074896a84eb018c13a427985d209e262ec0872bdd30fe030940c91cb03b49e448b583c25c82252c4a5268112a602b93a70295129625486a3094a5174404c6a30d9a0c3469244a5894a30fc28f8c3d0a4a318c25486a311ca239cb6385c70d9a19bc97488b5186e34941e48c5d10121e5428889f908065aac107945716b9317625486a3094a30fc2928c63187a147c2888c5d25b2) (q (ReplayFast.packedGroup 6 0x1d42a085d707fa13a410e8081025a1794a70823d03f60bdc1128ead1d4e3ac403284eb06de0dcc7548ea103c60bd4a24423d84120ff42eb8e9327e208f40f184091d1508f601f80e704421cf439486f9013613142648e910a0e12ec2d396411cf904b605f80e7000e01d42a085d707fa13a410e82090be253740968e971d1e079427b82210e761f440f285ba825b08242f894dd0a9a02fc07380750bae0ff40fd95cb025a08960ef82210e7a1ca4a2e412d81ce001c0fd80bf027a087401f83bf00ea02041fe85d71d6a3ab47538eaf03ca019421282210e7e1cf439d86f92ba6026417282c5025a1b6c11e82b11d460ecc15d412d821e04b40b683b307222a9a09ec0e7000e01d41df80bf007e15042eb83fd09d2087410482250e7e1cf438886f9027a09dc04d810f098a0e041d785f129ba10f40b5816d040222f41ca9562887b0ff407382250e761f4474b8e8f03ca4ba21d7c5e528c23a4c73e84c90e2a3a421c0c5f30bde1c5c0b08e7c843b175c1fe80e7017e00fc03a817f087a089205fc0e7000e01d405f821d075e08242f894e10702077c0f0851d03f61dac8234381806e08242f894e101ce0ff42eb82210e7a1ca43ac876d03f651841c0851c8eb30ff4a2d440fa1c6121c86b43af81ce001c03a8209017e08742f894e1108908761df821c849b077c11093950e7908761048ae7126e2b7205fc0e7000e0efc03a80bf075e00dc10e840f03be079412681fb20d1103e073800700ea0efc05f83af006e0ff42eb8221298a1cfa10ec3fd081e08242f281610e2e412481a818503be0872207c1e102f208721d7c3af0bca058473a8e5d02f626aa1d7ce7729ba2b6c73785631cba07ec3958adc817f08240738007077e01d41fe85d7017e07ec38b85e5075e0934110840f0e76397473b87d109ee382a207c3af091a07ec20789ad0b6f05e4826440f891a07eca6e8223844641321d7c1fb29ba39bc821803710510e060878190817f0ff407380750bae001c05f81df04421cf4394819282c3179410185570a7605aa05fd4dd1bd901d610481b3036e06ec1c080750eb2537405f81610e2e419c245906082c302fc1c080750eb253740db81bb0bae17946ad81bb03f60584126c1e503c2412a0b0c1bb02c1088e874856321ad05860fd94dd07fa05848be904282c300dc0738eb6817f0e043ac94dd0412039c0038161036606dc0dd83fd0bae39bc72f81fb1cba078438b85e51cee13dc2b1824d017e088c39d87d10b6d0936a6e8e6f0bca39dc27b80650102175c2078e6706a60b9417382e91cca398c1d7824d05851d661d987588f330b2417383188eb301d40738007036606dc0b082090aa617bc38e840929c23a9c0db8b190916468a37fc97b1d6605e487b416180ea0e04073800704121bfc1d981610aa617bc0d9871d0aa606dca6e8b8d2345058610486ff037606dc073800701220ff42eb80bf02c2397c7bc803703c62caa0b0c1b30412058438bc5ef1212155a0b0c20901ce001c0fd838100ea53740db81bb0dfe02fc1d983bd083a06cc1fe854d0bca5cdc7018161035206bc2d584d50f31058607380810bae006c017810f08b61354a8881dd04461cfc39d8717216201943ac81610f5a0bc484f416188ca13c427b816122cd1d6686187592081380e0d9838104121bfc20e83b30bca113c45095110f330cbc45e46ff882a082437f85ef0bae039c003838100ea154ca6e8e0303f606ec1fe8e6b03c61e647379043006e3ade0bc8b2a8f33039c0408eb71cba39dc73384f705d61e6275bc06503c6039c040848d21d2413485584f702f20bac9fc4e6b9cd642f424690c48f3301940f187ad0e121cec3cc822302f239dc705c5630b6d380e0db81bb1bdb397c6add061091a41aa595c43d04451bfe03a8381037606dc0d980e7000e179437f855729ba24248308e5f0916419a37fc1b307661c740738007036606dc03a83810bca0eec5958d5b171a113402b93a31c161bfc6f680371c051bfe0bd81850dfd382ea7091b89c0711341c081b701ce001c1fe85d71bda51d439f82232cfa38060f190f29bdb53647564d5b80ae348e22d802f02912cae02b838100ea039c00381b3036e10541dd83fd08922cac0a44b8d971a122c2448eb6971b3acc24691ba965717942eb810f022e53645958b8d02f205ec7594b8d81ce0204595806103c2088c39f87410dde1c5c0b08b8d0ac211948d5919f05d61c225c6d4fd1d592cae73e90f7091643d24fdc61d00051bfe9d18e7c80eb082437f85530bde015c0d980e7000e0ff42eb83b30e3a0eec4fd81b70366052408b897b00e927ee1d989fa963306ccaa4497b830a05ec73e407581ce3acc87b803703c205e403a82228dff039c0038a27037606dc37f48bd8192037429848a189fa57c2422ce6f108a39ca3dfc09713b11db60bc90750ed7121c8214381841217cc2a985f129c206ec0db80e7000e1bfc1c0474383520e6e00d839a8dff37b4701817903f638021c0c1bb04120e0228ed06120ca121c72f43819c1a382c6f68487145a24dc50f40bf817e07ec82d431783fe06a217bc20302dd030e81a81791cbd02fe10493f080170164019844d2a7d001e10494150192040c003800d02d60e5419e802d083a0eec1de838106fa5c2c00582a6817b02140418fa28017182ca9f40078412505408285f301f2) (ReplayFast.packedGroup 6 0x23c0468f030112394c27b806500fe1e7ca16942f0e0e56540748edd053a3c52397c6170e5d20ee30b808f1e6620ec745872f1e7120ee0478f3301123934352802b003220c49d686bd08ba17944138f2f09be132c48f483181a6332a397c5632bb11b7e35283990dbd0bb600a89a0842f0ecc47e40158c76005410b82ed13311b7e14486370d3a0e1a176d65305da0bce1d9883a85db3494b299633068a1e04354861701a2033c0628089004e0064046802901160e640b886df07620ee41db869f1fea08c40a4833504de056417682f313063ea443842f3ac6634940ac82ed011e022c178872f1d5e39f40f682f28e5f58cc692815905da0bc4047808903d20bcc7298f1529661cba179d6331a4a05641768065019e01fc27884250e0e50b4235848505e65acc2f28f168dbf23dc47f864911d90bce0158019090a0bcc9d685e508ba209a179c0d3019e0314044808b047214cc79a8e551d623b2c0f481b70e5d0bb603280c5011e01fc046808b1d463c0c77e8efb09e210940f482eb0e0e50b423584851e0a17949be42178f022664b29839d1186232c32488b6802b00540b2d6531331005631d8999002a0f5c41d401590b2185c03280d1019e0314013808d0116059400a839907e220c4149829702e2085c36583b904620bcc7518efb1e1a20f417686de85e7090474f8ee51db220f417986df8cf6317210bc00f01161b7c1208e9f1dc2085c74046df811a022c7518e851e12085e3ff948712cd0596b198831052e0566067808902b239244a580f7287239520acc0e901d6039c78b94391d7d005642c842509e201940678089004e023404581591d46391c0b280150d9618d478682931dae0a5c02081711df63a141768216802b023442c815901163a8c0b280891c8e1094278861700ca033c01396311e121b7c1498ed7008205c474281150ac6005410b41658c2e0d6c1b6836f0c6a3a14365811502ca3c220acc859084a13c430b8159106318d432e86df81a2033c062801900520e741cc83f1076e0cd4a06415980ca03440678089004e0234045836d05260fc414b817105c605647528e491db23a1c02082cb022a085c418889502b600520acc08902b20b241638e4282b3033c0138171018a20c444c88950dbe0ee41068159046239fa42cd63301a2033c062808f011202347298f0310b2219c1b682931dba21b414b804104820b2c1f882e31e2a20c444c8989041e0ee41188ec890cf02340478f0301163abc30b807f1de218d417782430d9653c47ad4859811e022472980cf01d63f147ab841128711b967238ed7059a3bea31dc63b0dca2662423c0d3019e1752372c6a50d7e0234780808910da0e741cc8847052e0a4c3728f1305c63b6c1638830908f185c0468f0101a2033c00c80291dde090c9ef874d285e211c76d826f058a0edc1599280908f0234780808928823942372c0cf004e0e640b88e8f011a3c04044829705263c4c1718edb058e227444a463b819e031401580270032238c4cc8f83108e18ec42c863f073e0e741cc81711d1e210c3728ec704723eec22d46e5804e00640b9817b1cde1b947a7485991b23e0a31dcf83019e009c42c8f83019e009c31d839902e2219c4748e8f02b62592423c0891ca2023c7a58f3d0996138c42348d9819e009c42cc39910b205c44ae8f8511bd211e0678027073205c442388d9127a3e160ad8e8e9f07594c35f80d301a200a43538675051e25867aa861b1ddd238e4c980cf004e248c471885d02e23a3c0ad89609efb034c0689633297219d27bbc999236226327bac031005e0d0a0b1c44f02c6557218bc5b1062e16aa4fbc4b50b7e16aa132c5f904ca55723fbd4590fed277608095ba934f27744fb813b134d3dc626b80ff09fa14c275bc58b13c53ace12e916e9d53136c8d64ea7805611e2735c30d0d192ad657d81371569399e332868c9ccb0c8c14282ac9cbf22843454e0b8b16294a701c6611dbd37b6330868c9af73fd42e74d5b8d5a0e3a698c68b0eb21a3258cd67929c5168e0f99480886f10dc2d184c295bb100432b961a954f0074a6849ad809e02c24d4c2690c1d25ee080823291df145434348d1889e1552450c50f1a61211602f806100ca3a3a41ec1e703be39fa3d6c3ff05d650723acc4cf29e64f02023c04711a1093602b855484431d64110824c8edb135c02795768ed7046408e85ac8ed3149426e4759837609323a0c2f504f91cf634b8d7a8e77187417a93ec8e2f039403b438d871a19bc28786d08e230c1c16146ff89fe11da36dc3950a3b0a2415344e99a3e1b4225dc4410c0510f62f681090bdd0ebe1d79279266a187c9a843af875e49b430c927a875f187430d933687230e440dc81b51f810e467d581bb22f509de13b8f7c870323bc09d88ae85633e0c83381b720fd09de83c81b720c109367de81b51f4d08860dc9176843b06ec0dc9182800f0efc003412d861a19c205fc2210e821da203ac83d030a05e48a040078412039c00380bf0aa604b410e85ef00ea175c1264225844a06140bc9134844b0894743424d80ae039c1fe83bb0766052438e810f049a1bfa11ec4d5114108960bd8f18843b01d41df83b3135105860168148827b00ac22d4099806e0262096c209017e154ca3385ee817f039c0038209017e04f40c0812d0be617bc0b09722825b02fc09e80e7000e)))) (q (q (ReplayFast.packedGroup 6 0x3dcc00c814b000621bc85b857f0b16250a36fc6df1ee6158236fc0cf018a0efc11c466b90fe009c00c966c873b034c067808f01165cd2001c31100050d8e1788c3e86c30b2c16490868623034c01584708007000c1da8903073a58820c9c3b511f9030e01b86550e2e003e3ec86f48007003c4cc82170006248c18883b9019e009c0b880c50112006404581490462064c03780c302ea05fc8764311819e009c49181710006085c06880c500320fc41b0814904620c441b1884a8623023c044807f01160c447b6906320ba418482880e5006e0bc40f1848d09e21c0a1b0c0d1042e033c49183f1004e022400c808b06c2076c1b1814e8187030c8284003842e03440678089004e0064045800306c2076c1dc814f12460fc41b1c9072c66024c6924361842e033c062823912460d841b18561877232c21fcc48d110d0d8eb1985e71a490d8606880cf11c1000e10b80cf018a08c400c80270292034c06880cf018a000c425942310fe02240458361032720b40c9884286c305d40bf83f92201000e00c80270292023c044808b00060594a58848d10861584246890b01a20224014820f1ede41cc072803707323efc30b861d051e41ba001c019004e052443a887b124620b40678027011a022c0b8887906220d243b7877b00060f241d8869f1fea2212001c06f011e0d841b180ed02f20d7c8229043242e0bbc278800286c7023c04490791ede27cc83d436186c20d8c30e89448ac3033c0138397073e05c4b3543f9891a249a188c08d117641c481d81791059064e24681648127034c067887f0b2a173a007c093001d056630e8f54801f003c0ac81930bea26a447e83b3062222ac14887b08623034406283350f021eca0c9c159001e0344044808d00520a3c188856107f2064c335829d11f2211c36f872f0596225a397cedb0c3a3b5236fcf010c3a3b9a0c9c00f02b20c4406980d10cea064c7bb43f9801e0564046808b07f226641d886990d3a56e21fcc00f018a03442b08159042e0ee41da831100520a3c0678089004e006404583f90cd60a740a482310dbe244c445885d11ae083c73046df8112023404588470e5e18747808edb0dbe39ba397c089011a022c7738ed51cc61b7e16588d710e119ae007815906220344014828f2ca6264c775861d1e41158600781590622034c06880cf077a26a419586950cde0edc1f886cf0e5d0c4614f82a3042e183c34d869d0d2a0c4435f890286230344067808d01160ec41fc96531fea36ba0acc2b302b109deb2f900282cb3eb413b4159801e1b7c0b288fd0eba0ed40688029051e0f242b082a904b2056447588cf115a264c1a3883d0ede0c4c3bd95f31075056600785610dbe059447e866b07ae1d740688029051e033c047807f004e0234045963302e2056441d88a310ae0c447898f151df63a947748e8709e20bbc12181e70ea50c46422800f0c02023c03f808d01160c4416483150f3e3a8c7818e850c9e079c278946490af023c044807f011a022c7238e531ca238fc7248e451c7a090c27881e72c9d20ee044883d1076211e728861d1c8920f6789861d1dd120ee42280d301a2023c03f808d01161e7c30c861d1dce3bc47508e831df20b2417384f103ce19bc33b93e48f3f023478082c911511d76068802902ca0a3c36f83c9001e022404683b50cd60f5c46a88b312261584154889904b20d1c3b7877b06c218747808e5105923c4a335c6df01a2033c33541658dbe003c0b287b10ac21d743cf87b38e1a37aa3cfc8fd07ae246c44c965305261e7a3d8c0d1019e5954354866a8ebb17d414a860e82cb003c2fa86df01a2033c1fe83f90d5218dc3ae829b02c91d7600786df01a2033c1fe83f90bea1aa4318865d0c6e15844a083f1076a0f24047808b0eba594c14985af175a1e7e044808d0dcb1b943cf8e43058e39223cfc2c905963b623aec089011a233c4cf88ad062a3bec72482cb29ad1b7e4cc800f0dbe1c34af480d100520a3c6f78df11be60d74473472f932a064e06880d30cea00a414789610c3a064a386c5f50d4a18dcaed88aa8dbf266447e808d01160ec434c869d0d7e18ee150860e8ac3022404695f4801f0acc00744b18d32215a237c08f01161a5c2d842b3818a006403e4093924626840498015811a022c176400f811a022c007801505660bb61f3894c8567003c049c92312050056049800f801e005431d419381a2034c33a80d100520a3c77c86191319005600a861d1319005601380cf01a200a4147801502e23a0a00ac0d100520a3c0478ef1084a13c40458ea1022a079c0ca87310f6a12c2007c00f002a0344067866b0127248c4d0400f802a18ec032808f011201fc046808b05da1b7caf4883b0ac243e42378e7d1c7a3a1474b8e9109ee109425882f10f661ec43da875d0e5a1c344b381930126003c1594561908e034c06785d310fe1a94047802b0032023404586bd08ba16c42f2869f104e0ec4476446f8d4a1b7cb0a95e91076185c0448027011a022c3978e591d6a3c24178846f0f3e50bc39495952b463b840d981b928de39da237c08f1eb61094278808b1d6a022472c8065019e0314015801908de11ac2b0847f22163d1422d845d098a4eb42a98e77042e00fc11c96871d9d1cbe0f68617011e00ac00c808d09ee158c3978f0305e220f423784211e7e117443f8952907b) (q (ReplayFast.packedGroup 6 0x24f44484549984215243e09633183d1f062a480f3184258c460c8be10c8a17b460086ff0af65a6a2a4c0f3184258c460c8e8717ce2f843e08bf50b2a300460f8e8108761104609860d0d2a5a242a44e818f822fd42ca8c1f13da30846008e8117ba4dac40a87a901e658c460c8be10c8a15ac9af85110be21a4c104830f25491f064f6856b01e63084b188c191d0e2f9c5f08e89183e30049d484670f821f342b4815b1d17248c5e84e898a821ac42ce4e8781e62f5c6a18525076e04bc3b484e100a603ecb1e4e85ae8e5892740cc21077e232446380f31d0a2f84b188c190c8a58a45e88e8704523a044f685ed0b26300437f816f08ce4efa743cab117ce03ccb188c1917c217c429583bd18021bfc5a280af08ce025c8114e818bd608bc7404e858a4a350c4f48e818452499c20c868e8dcf04d4373819281e73a0461040bf81e602fa740c5c1180d39f62e084ce9ceb10f429885ec86af0d5c0a640d98d3e0ce419d81a901b1399e22b845d00a6138272fd295201a0b249594e59a3e6451c0bc8f2c9b9b020402f80e52d2509ee281827a9aa717f41614cff85c60edc3884a419aba162c52d4a3d9cbe1a4a2bac575147a33fc520857d1aa534f62a98dcc915f34f44578f8e9cab0e4c0a644359eea10d2726c15b1515392602b8553274e053a723d1c9223a05e47754e4586120a3a721c5950d8538fe148868c912322443404e2384ba56122f0c5b50bc1202e144862b004a4f741a140bf817e202a702c6cb0a1e5c6216cc17905b137ce35485c50cce1b324b7c50712dd37c686090a9209239d483f9243212d37be0d481af03fe16aa6f1cf4109923cfa6eccf95229d373602b929d08b934f604888af221a0b348934d0f886a11c2665c01d005a052a65bc30929ed3176065959e987f00b401895eb291a11725f9cfd11fee403c7e18ab31fd521d643a8bf3026a04ec4f54bf3948a04cc5f94c2381f602ba59fc05329d12cd635486d095f353043684af585e20bd48e34adba37a3ee416591c6956703cc1ff943a955f0314067823691d323a49924a8b8266061cb54834893e710d423a49a195ae08d48f64833996e343c69e47d58faa20cc4d0864b0c8a37324d0c833134237624dec5c32e1d268630088331bc5267e1028780932b14e449949938646399a4c6c4510ab12626107963893071394270896f8856130a4b3c02f003e05224b2c965026a04dc559496595f204cc5fb496392c62bc40998bee92c704d409b8aaa80d7023c035830b2a49258604785072b8d249e4938ffd1fae0b1c7f84959966a04cc611495383fe5a924a7c1ff0361060e19c973c81ab03544a7903f03063a224a7c17d02ee39a24a4c6970d3e0e22417c3bf105d250e04082e705924f9249ecc190c82307246ac2ef11a922de085937c80eb01d445b47b5a5060d748b84731840a174a396d6bf00651bf607f80a8895f1a7434a838683230c34ae6400589da03ac26481910e621cb43da86fd095e001404d4927924e4a341659234924f0b34164922c923f07f4b39491b86021a2419a47fb89ae55dc00f949e8fab1f544b187fb1a59244e24690d092171354298456d890e15b247cc10b11f1241e28085e50b9d1c2627987090e5a259a313c6270c5e1a82481c33d023e0df447f40258c4a009247fc3b70bb20ec247cc30128851cee00f807c84f71a24299401386ba187424685630e76004c13d48f7abbe0b0a476c0f10e0523ae100817091d30a6420e48e78d62167a471c1212e11019e033810301c1237e04282f10e0d236621795968adb03c403b446b8ada11aa46bc61d292919461838509097a00c4b24456d8ada194221bc507086d23560429680919f4e7413e40bf87fe078c05f48cb81c2499c8a1846c91870cc43498105055d0886110960a91770f3c15748b7a3da3b040be90fc916705f40c18185206d22be45782cb058e3e42457cf8b0592443a454c7b91499228e45188a9152604dc54548a9826604d459f48a39392268c09d89bc913b253464c4899a2763c7a44bcf7b2195225644a90db09963e0244ac4cd098e3dfa1b1c08506c5222e2e2846c910f015c0a8488383fa04a2380c20303fe04a228dc7010a3521e626b843090eb26cc57a8137155d21c624680c28f733d243dc8ab690df4424a9591d090cf05d438c48638902480242ec1250351216608294f48b1337244d545738ae62bbc2c48ada8ae715f42b98ad890af0eec423c3bf029920f609991489077040ca0a4835890e11ec7a347b3803a00c422e479f9ebe123499d43118bea197435483110c611cbe455828f05511b7e14482ac8cd719ac2b8858312b119ae4a1857712910ac604b8df8832715c42a240038dbe0224045800303b619ac4b740038dbe000c158887f032621d4425872f11660ecc457472f8cd620d41078e048563064c00188c08437086c15840038f6621fc429872f0266000c3d9960310fe590c001472f80061e7c397882d0afe220a3cfc7b310fe1b7c044808b0f3e076c442479f82561e7a3d9c7b30006253c2c588628f67000c36f83450032009c0a780890116076c42596028f63113c034479fac06000a36fc6df12dd1d769128e23058e0b2c7f94753842e033c06282310e5f0ee447e46df819e031436f82310776033c06286df04620bcc06286df019e08cc045808f0b5e009c43f884b2952) (ReplayFast.packedGroup 6 0x3c16a30838e96fb04bcaa64b4f83ca07bc8844b3b80c2018c8914a8f96fa27145a78b3b1c9a2a3a781d52d216d3bf62e0962e936f25944db813b13dd0d861b08df88cf74d5433d92c686e35bf41b848a18d9e22843684efb807203b40bf80729de3042c2994eeba712345c2bc8a2a9dd303b40728fc29b131494685c69309c203f47724a59a7122964685858f1b113b9e34c869d0c653b96270825b09b93b864b388be9dbb1704b184ed9878a0edc56344bb8c7e12ea76bc6ab0b821b4276ac3ed288d3b3e468869b2ab93afe3b885de9d6b0cac34683c504d23a967528e6c9d6307fc0d6482185d61e364b594190e95181636887df0b6a181209ec0190279177e3ed878d0432177c41047a38c961e8cae745dfa87a177a757c64d218d3aa6134832b0c2a1a34752d5e30d26303c67f4afd83ee2be2454c17b1cb91e9e3d382e28f731ee44548afd02662fea751c02702913a863ea92f286a7020c27983529d3f098413380329d174e9c4434bf9a7ba189c144834292c7258c51f813b13c92ad621e82310bdd292e07d823093e327c455a813502662fe24f8ca4b137204ec4f84e89825219b24acc95915113a1e07687a09d0342049e191089c1b21749dd81a89b9f463c8ba918921de1fe47514d4d8872184a66fc7770e461f7c0c5849f0bc5307e0798ac50276321a58dcdcf05c52b7e2c18cdf1636083c5364a1594de285410989b695932b2410c8ade983b22e42d54121824223aa60cc64d22a525fe084897e87a307c41e84835890a20d23ccc0e90f31304e0fc950697bb00b45ee4bd18d362f42387c70f0f01035e0f480d684f7042c13d491b8216246a38bc0370e2d02f604080bc981f03fc7544c01a74e35325fac4f7220d2f9e19e970a97c31a94319427382e609ca18dc0e906352f7600d971497a314f4b9c470f8e1e5ae25a2c1772e3d2b4e93496da8c43172c3104ab1885210cc2ac4a13a71a537427048bb91760ab24a9c5a712a527ce02a93ca93db05240a680572af5026616480989217015401995a904de1134a8d44d980a610ac26c845a919313f448543d185f20f42463c5a72715214634b88508cb707c432d48918d2a1a744f947dd828604fc33647c1ac6232dc3c045838b06084410c8ad28b074e445094535888a160cb3a435f8b2214d49eb40f393da1f3c60e87c106be307c0798c0f168a2f742c88c0126d6205c3ef948b25491f065a28bdd01e61f0460747af84261eba3e7c67706be307cb378c0106be307c0798c0f0aee0d7c60f86b3102e1f7c0798c0f168a2f7470685e30f8308644f645e18f564d822a2c7df0bc10d7e0798c0f06be2f9c2a2851317c115163e78bf501e6303c3e08b4517ba27b410c85e30fb61f0c2a2813511222ac23e7c35f17ce03cc6078b4517ba1f3c60e85170a5a2f5c4f682191c3a0ee411a47cf98023a2c1af889118421f3c2da87f51a4a301c395954d03fa04bc0a988be8f9f0d7c5f387c1168a2f740798c0f11222ac41098be12df21f743e78bd086bf22441af477d889e21ac306869b0bf2156499593bc86bf1f040798c0f168a2f7455882130efa30746098be10a32178c3f1879506be1f0446388c918323a0422788d104ca156c34d963b26cd3a060798b45046a27b45ee8c0f1562084c5fa814d026a41fa60cc0f30b32113c7364c1381e62d1411a877d183a2ac46098b4517ba03cc60782131c4219245f0477d956227b46008c21183216d45a2877d17b9306646388c927a630640798c0f0f822d145ee86050fba1f3c9e78be09c1b03cc607851917c12f469db89ec8f831f046004b4587662f5a448c3b917ad204e2e4846c8f8f1a9445582932ca91df669283c901e6303c10c840317ae1e3ca34877d278a2f423e0c0f3181e15e44f6427183f24fa2079c0f304e11a06ad986b48c8f0a2499245498d4a17d445595db2931101609a95e686bf37f45a2427198421f042a48c1d118e23241388c1f0b2a349440484cf17c22fd41e4865718020d7c20285030cde191c5f396c707d62f5a323d3a90f8e1f2c1fa87950d021924609886d25be2f74b2e8b44880b0d7c3e08271183e30042ca8bf517c234942b58549183a17c42028df30c8e30645f38643275210fc3e387a926bd10161af87c104e2307c2ca8bf513da202446388c910fa2ac40a681351c190d7e3e08271183e16545fa8c011a4a0f244f68be11012152460e88c71192144428a85f117ce0824323892110fa2f7455881352bfa1f2c3ca840506bd191e066967903ee103440984e084e330043e082710a2217c44f682090ad6152460e8be1248a203440b88190f9a1c8c3ca86472c522f440ad8189090e15a2323cbdd1bfa0d7e5a283b717ad09c61388bd10d561b3432b8c0113da152460e936b102a0fd4743427198021f042b589ed0d6e20343e6815b0ad21f04740865713da056c2a48c1d0ad61adc406877b102a0fd423088910d020f243638647127a0d7c60982712ca93a1eb3786809d03152460e87c10ad61b4cb178c19249e20343bd89ed2d6a30023e0c5490bda14443e08bdd13da300444883d717ad224660e8d250da62cd460f8657127a50023e0c5ed0a2215243e085ed0bde10f446388c912fe22442678c1e91232324463843d0bde17b44bf962f0a92224449e912a92ff140c0c8489192fe17ba3e0cc1d1a4a1b4c59a8c1f0cae))) (q (ReplayFast.packedGroup 6 0x51a41c785c703f605ac1d8802d2c91431e2bf857114853c360ce8f0ca18b51aca6350c383f6356a5b0c3d5072a2d82860d3f714e9337e0998cdf06913a2674492eca17714942f950b3aa9a08f42f850ad82764f42855c20701c142a601d88289dc33b84b4550a7abbe0b02852c339040607fc851c8ff071d2a2e1078a8aa13f0e6c7bb509b8b9634940fe872aa12f52e4b1880930e1d42562e78af89c9b17045be4579842215e47265093871a1b3a848c6210b822ad2847ce310aad3d567aa86cca11714dcab595ef0b824c6a843c8e30709420e094898d0065419e065934aa00f0c7c19480e09e373c6c1ff8ed0a00b032c18596ac899b1b4c0fb847c8997033406e8230824f049c83344c78996133426484c72001133696a84cd2009378e6f193e1098e133472944cba00e4b9c26592d6a0cf419c368507f91fa347a83dc5c71f5141c6b9381b120db171c36850698da24e043675067aa9a5c9a831c6a3275941760af845a844b08948f0505b8d463d54267505995f2247c368505785564154153483b855620ec1535055820601f2829cf751a1d265634d8994a0a334a4ace5045865a411270dd6310b8e386a7c5c0fd015d24b64968f8a9eef24b47bb4ec3925a3b0a7b6c92d1ed93d7e4968f5e9bb324b46ec4f55925a3d524f9c92d13e5228649688a09d3f24b474f4371925a0dc23eec92d0fb9036649680d892ff24b44bf4a3d925a28f23bec92d0ef9242e496890a8ec324b43b04961925a258261fc92d187d21f6496887c8cdb24b4336504f925a505a46cc92d11b123e649688f8832324b40c8472d925a1cb2465c92d1195412e496970ca09324b4aa75045925a523a274c92d09d11d6649687589a6324b4698400b925a002a701c92d1c05347e4968d1e924324b44904edf925a3b7a05dc92d017541064969266a07f24b4915503d925a5c726b3c92d1acd386e4968e1aa07724b4b645037925a5b1a81ac92d2df940ce4969666998f24b4663502b925a5232360c92d0d81409649695c892bf24b44af500f925a54ba806c92d2a793ffe49695469ffb24b4a994ff9925a4e4a7f9c92d27093f9649694f29fb724b4a4e4f95925a524a192c92d064939d6496938681c324b40704033925a00ca718c92d26cd34a609d813513bd11162228a189a3b07ec1c44d15925a5b42684c5c12bde5ba42d74cbfaa963f72639c92d0d561b441f796c8970354442d7492f8b823f7c73a86972a2d216e49686a91be613a2408c0fd09c11e3e2c58582860b0b0c38883050d9d1c96029885a8dd324b4355963f29e61b322c1d51d1c6104c60988d2a8acf02c4ab6804f0ab10f3609d95e6837f55842d54131826206fc6868567079a34922b3c78f01e604c46808d0910e6289a1e6c5c12d290f2e8ff80f2837f04c46808d2918e60ed40799609144d04c668681bf18e620440988d290d46160a098c811144e3f6c65f892f1a1a06fcab5856b18e657fc35b87250dd2203468e87cd0d560ee461e8d0915c6056c9e283cd041e061c2b3856903120f2c09884f71f2a1c0a408ca271a1a06fcab5856b18e63f940798ff317021a8c68a813310213fce68681bf2ad616545c04fe5876a31ca68ec58318e52e0668e8d291a1a06fcab5856b18e60edc1da8b812b3203ca2c1c92d0a6e156443f8009244e1154af6966700661a840d38438837f34340df8a590d4604ac63985830ad60ed468acfdb197e289c68a8fb901e5160e63983b91a1a06fc52c8fdb046a289c6848d150b0615e470f4a598d4616547ef41bf8256343429b8fdb18e629642e0955b2bde18840c68ab50ad632fc6948ae3144e083c0df4a5998e60ee42cf8a591fb608d470f85838b0634527efc92d0b823dcc7aa8fdc8f1f1e3c6838d288f1f0f247ed878f197d3f762e086cc8f1f289c639878f0806083c408c3b915c51e3e3c7881126d63422775c5230d1529667758a589fb70ecc6394fd38b3e38da708c15b1c213efe2e085ee900f178c40393648b0b04dc2c28fb99d7e0d227dbc1f3038e08c27d8c4490aa93ebea7792449f57042ca3e48e391c605aa6f1cde31c9d3ea633786d28d03195c34044478842111a7d3c13728fd3e969d685950d2e155a7d1c0ad03b5004e27b80129f4339fc0bb8e609f374c54932861d26193e6648c81da9f2b03b407792a49f23079410f48358a6e4da2412c8251ec24f2499e4825904a20d47a94c719f2231c428b8c749f23144c28c8c7e9f1f0bdca648d249f1b1a543084193826a064a7c5d6f10aa227ca122c5f9048a183a0dcc3a5060506d60da81b9036e41f20dacdf9036a3f1a33cc6790cfe4b327c3c6d71baa4ce46f34ec381163b0a06bc1b701ad3e1680581bb23e13a7674e81da87f71b341fd4f7f81ee3dfa7c1c081010e3eba7c0c08328413dfe07a91dc9ef7478c7fe81b723413dde9b3855897eb020c5fa4f6f9ede4564279915e9edf13dc27891669edb1a847afc53f0a7a00ca744d2f50cfa4ab26ecc69b1d110d8e7ca8dd91f3213348b241ed83da0d8a7abc5f303f217b27aac6d10bde25fc2f64f498a561a3a1bac3750d413cfe2a9814c9c034abc7b441e983d2079c0f081ed22f107a670081df03d243fa700ce0121d93ce62f2852c9e6701dc38b80391bf13cb60ba8dcc9e2f15c4b704f158a1212f2786c53f02510eb60fe83ad10b93c2606480dd0a65) (q (ReplayFast.packedGroup 6 0xdde1bb82590d6204e48cf47018d56000c1ca83dd2c521c04849832f127b1a4c7fc841c8e030efc1ca80cb01b608cc86c437786ee1c045ca836d0d6207141ee83e7079204e45f6861500da3adc187910686ef431c5f68377127a40ac3808b9506de0d9c35881c507ce04e464c8cbd1e1a340c67f4cbda18e0ddc3588139025633fa637ccbd18dd33feb01893c9803033419a4b958d6204e489c47a78f4e428a5bdc345127926ce32c81308e030ddc5f68615218e071435590930d9e032c142830129750dde0e28003221a198c1bb83ef20821d84349810521450dde0e28bed0c1e1c0435586d10d3a4434afc86150d6204e42cd90c706ee01b460093a7009a014ca30838f16f60a5c67f89b296f707145f6860f0e021a748868e550d56000c1c782970d260b8c7ea969f1dbe5c8c4e9864513891c0635586d1221a000c4618969040641021bbc1c50d561b445f6910d0cc6183c34e869b2bf23954523917d06ee1c040018a458ec245221bbcbed148e57e48be81c50c1e1aac34e869b0d6204e42cd90c7000604ac0a68a4506ee045c1e290a707120a5c0ec8fd52aae2dec3228b94a2f345e407051ad9aae1aac00191ab9caa222c78ecf1d01c14696b0180f2a34738ec49e51a1851244dc70c519f9c7603ca8bcc5c51ea944de2fa965508525262886c0030d161ba43465107abfe1e542008c6c868b0d14a269602a1470abc1b682a88c23184434e90518d560e3c142909286fb0dbc1be883a9e3b1d84733c52b0d2538de2968d9d106638da681c34510ea191432090511a0532f6320864d197939561f686652c7d34661c9826b2abe4de40a085531d9d337e29d8be4838b07143268d2a838b07146f44cc39ebe16aa5f2c26d04c600ca573d517097924ee08e973e8897184434d855486ef1a7434a9049022e0e3a17dce3b18410a362fa86ad0006386422a844d051907165f68eb506ee1ac45f68001038a0bec349868b08960cc449d80dd0a1e513a49dc93110d624ea49cc4190be124d62e185f09207006c22a893913411c162c9857b14a90bee5f681c50d6200041bb852b0a4614940a0870504b221ac22581d5000657e4718893b00660bec2ab856b12690bee29182fb0a56000c08c83e392060f8c1e34903929a0f1a17dc2bd27c60bec3464705abf221ac00181d5006640d4718844b0c1e1a541e383e3148a01f4573890302ce1c12573c3e302520e3c0d0828501c1291608b8119214524e643580030c1a1a6c34a910686ef1ac45f680011d520dda49ace3b17c90dde3588bed000207141bb84d102822b4c522436b86d65432225d565226e0c341ed8e6686ef1ab4b1285f505123a142259498838b2fb433b86b10002450c1bb8d7302824e2456b8cc317ca337c516893515ce346449c81c499bf19145408b2d19be36fa0a0d5f900060e4c19b826b26f2183c1ac85f702824e3a535cad1041e084c5354d73865e5cb4ab24d6384265be2682c5871ac529165f28a450c8a3412522cd732c0a2cb250ec54d0d4127ae2e994e32a99277eb45812e93670af417d80cb2dfd268600186150c1e239e22a904886ef450c3588bed0002239c9c491652bf2291c8bc823522fa00bc19e847513420e4c72a89b313be5c8c0fd816702460dcc1bb86a113d60aa4134860b1b921a4c29480a904362b9a4f5c00306620c8c19580a919de086c32c8ae693bf0a8403e829b05461854b81910c9343450c5f686b10002239c8bc9389134126ce4ef8645136629144f58f1d14a9277e4d589df143a3c7450d517d8006454a8bdc07514cd45e65238395065e559434985030a5201f47328674a2df000c82488d90c19459e79390b702fe47b28b2c44f2afa23428a9c0332092453e225860ca057000c30a844b205545263498cef8a5214840704cc399de1914661514397da000c3569625115617d402c9143218f2fb48638e84a28721ac146c28d2931431e7058beca0db033406e82369a0b2b9cb028d049c1758942fa844b1265355e35583ef20d935568638e0b1aa91ede3db8d570afe29123dbc58b0ae22952268c4d10a4a1edc6c45141ac963dda5f6cbed026244ee32586451b951ef69458a7c8e67140434547058ec20aa20e2c5910d6e20643ca88170fbe203c399821927ae178c952840309da03dc0f882eb27ca1ef438280972c021ca40e28113032944e62cd8e2c9ccf0cbc00186932aca140c733513780060e54197868d0d26107428181090452038418595888b13086c2c451338e56141c893512b849a05223a1d5670e861caa893c537224b0c5c08c85b0a23f0324b47428d851a446a88ec5370d41446e718904a87c70f8c1f280e09a3b0ce468e41479fca1a2a0a0c147028144662e981ff0b614456099820f20e521de19c88771a3b347447f5113aa8a0382733c52b01c12cfe26e8b3f09c11da62928e670ed1443e7e780fd096509361268556a21b1a449bb82a8a20f27cc2ac4eb780b2564a5f6c6d721fe29366eb864b1a55278652689e10afe2fb2526c5711d6d290652085710afe293287fc2890d5a43de32e963121eb18cc31a85fb29bd362e87a8d8b0b22296a87ac5772d8143ce0fd885ea18b14dc86250f189fe343a877c119035d43b6b14850f10c943661ee962910ca107486c850f06020382874d607150505060a08032a1cb08bc86cc395065a1072865c33907ce) (ReplayFast.packedGroup 6 0x2b74341468184d62da464c8c6d062a1a047ee414582621ac498b859f0f464c5c1358c99028a201a3d1cca3190e1e8c64f480796d231b45628a01193e083c28c880698eb166c71c4c6f8b8224dc57ecafd0da1319e1358e2e983b08d456f8e2097db32c48458c988cf72da46ff8ac5012e31f233cc6790cf52f0e2528c6690fb17046f9962f0cd221f216ec2dd2b152e0e0ad856896ff05b4a19853b0aad2dee3548fde958704acab34a4d8422178a1fdc5010a060fea2eec5dd0d52596250ec0550ab527ae34d869d0d2a04a410182010da126fe9d980f2928306942d84929874222ea481c34107d606841d8489d9ada36e47888b228ffb35bc2c58a7a8f8336ec3dec59114f51e9e19782af055a0f3c185868c8e0b18d421885ab0d2e4a6a36bc9bf13e9196e27d865a8aef15dc5d14389ad3e3b7a135c1310c8a0e2413583b5194d0e2609880f30c8a19341358ddd07121b5c322826b02821ac43e08903077e0e8438286b1000209ac0a095f913260a3caa190568daf09ac36b86450e091b5e13586450f7a2ca22c3c59325150e26098826b0c9a19146ee838904d60f14322864b0dae161c7548d6a8daf19143258ea91821161e75485870c8a192cb028b20871304c413586450712161c6b8438981e60e241dc87a70c8a1b5a3d3c64504d646d4b014389871204c22a1c69518390e2613586450712161c642438981e619342a1826b0f4e0e2435883bf0f8200044c981410006580c71d812b04b218543078695111640343db85c70be251c482c47c18c8a192c1358dca8a8704c413586451a0a09ac89d8bd70c8a38ec35b8259101e18543e1843b0a861b5a3d3c26b0c8a1b5cb01813b15851b5e1358d708c83264c147437da24e55aa146c641225655aa135c1310f4e0ee4326826b0f820a3436b92e10bea0df43548df30ffa36b21d6c5c10759209eb6685f08ffb1704684911d075b0eb436847c184d619343e0826b0c9a370413587fd0dae0a342fa81c10c9a1e9c1dc86b7165e33c46a2881704261f7cb7c47fd87661e9a3e0c57b0b1a361a3d3c26b0c9a32b236bc26b0c9619346e9461189123cc2135c26b25be18421fcc3f9104e3cf42488f4c86ef5c14792848d25b909ae14686112c4a22ac36b87a706ee1984a9c826b000621acb12845502821c3c358800111560ddc32f83c72cae1984afc8be51c6200941d087b701920684ac483b1123625040c885f08f6f000c78e4641834e19023d3c0030e1e1ba61d98cb08daf000c308870f0bea0a3443581c11b62589429b86d70cbe1ba42d585010a165542374c431293e554236bd64d0a6e16ac2d881ff13d51846374861102820ee436b87018d521974b1887c121e91ba6308814100061ba436b86a90cba1e04b1885c721ea0c2470d83f08dd3184436b864b0f020f24374858d1b711ba6aff879519ca36e49e38b228daf192c6eb46418a6e1cac2d885bf1dc118461dd864b260218441dc864b1945184632580f316464a2c53a42fb9b724304591428d851a340417d828d0c9a35d2146c1310c820a34135828d0b0e18420ccd0710332170457c4641826203cc2c3864d05f643a2308c9291c31112e0a68df886fb19346f442fba4d20a34455826b051a000c38788ab04b20bea1bbc68d05220bb634594dd0c690a3636b8a4d00061c3a0e2c0cb050e56220c1c2030da105060a081c50d562fb4001818325be09a44d4861513421a6c34e844f051a0bb46ab8611183a0f141db81ad07da0df47d981290f4e154c194917885db2fb40c181c5051a09a41bb428d84d244341e2832b1d49060e5f68141038a1aac001828d04da098c718818307ba0f9c17685570aaa1134305892c85db05045f68d190c8207120c1c1c50896355c8a182ed0d561b4484986cf0b820a14183818311391906131800304da38c4355886b17ca40d41e3813f06b21562225d14302822fb4146825905da34649c491a2851b2fb40a0828d05da34640e2861107ba0f9c1e4800310d657e448183c71ace15ac35b88190f2a31bc20083890c82193418a8b7e871332a43228c7486ef2fb40a086b10b3e3b3c22584552712000cafc89a11c620ddc71b42ed97da050468c81c50d62000c38781d5235a21acafc80331c62167c3808d671caa57e415e855702320bb41e34377aad60464b0643598c1628720a0cbed06ee09ac1c981c50d560cdc1ac83c326f2015c0a581170712050400190c707da332c1f787b7197a0ed464c414197da0ddc1358393066e0f0c0e283bb046a1ac409c859b0d560d649bc80570296045c1c483ef0f6e0e2c08c83c119960ed4160860f0d36431c0a0889116f61ba4b22807d10b203344c146e98006428c3fe95230dd12dee35885ad0b62533411e95750ffa0a647ea8b7b1d122f0a5bdc6450c822e0a3fec0750cb21ff23dbc003118641048864377a18e07143558bed00060ddc8d68b7b04da098c3db83ed07ce326465ec5c11fba3d7c9f785aa8f6f07141bb91ad1aae431c35586d10d9e424c2e08307050a060c4a681c506ee46b48638b7b04b21eda0c1c1fb03060e3a3dbc7b7233d307634d85c1183a3f723dbc7b70c823c5c6494b7b97da07141bb91ad218e1ac4569859d0c222dec1f68d570d56000c68a8f5529223e5485146118d561b44367909306020a14802801b1d6e518430847fd8ffa28a25cac4af11c5)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x19343258a769c73051465a4e378902479a600c0df1801386e06d80c9066928465358a109b930c8470d4d6d872e37aa67fd6710b592b7679591f102f24512537c92716dd28de8ab847b22c1220ea6186588f43022404780c501a62b72254d34919fe3daa112d2b5226a494411287a08227154c25440058226001231cc2eb1ad916de90a84872415126e740817f0b6d1256349868d0a52148418694b511060382247c48f14de128424a849b1e8100466e486391fb2004244bca371d31125e7f9868e8723059446e8481072237e424b81b720bd225644a88972191125e83b848120f1123e5378e37092e123c7b04e379e8e12749934e1f89ba117c1fc4d8d805e1172488d20112223d1a68bcf6522e2486481791bb02f2539a67dd16b2b563a52537cd8d14de12442498f6494df3d7424c9352945334b467d85171a2d28869e18e988f6b4c4c3da9716943328a450c8517144128de8b6849322ad28c651b8a6f0a2a28c2544d38325e529e6544864914f1386e6a5841c946f144c28c8a369bf70a642584ddd8b3215d46e4415982b23bbc30c8ef89b9739640608e4697eb0ba45fa4db987f204c26c9d2191eca05e48b84d8da6524c8c24f8f429b0f015c22e4d85845e41020acc61b02b135c624092749adb03bc18e946d00e535ae95592a909023c3a6acc02f003e052a6a5c0cb01b608ca412d4910bdd0b4e169965a806f00e401b8df887f30fe44124d459a8a124c24f90189a8b40a424c9016802318e40084d358a0217ba67fc48726b1310e6218cff093e124478f4cff9e56124c96d437786ee33fa33ec44f0a5919e633c935d259619f49a94d198ac64b9267fcf2b25de121c9714ceba852570c2674cdba99232f617b86d0994f190c5394c678a26352a631d2e524ba187497d4c53a72e4872623c3771995310e9778f2509324b5a492c7610d25213e3558fde90872494427857b10851ec622a81432acd09961328162824f14ec09342658f62113c91393ab00a23ddc13280a9019a03fc26193b094973d5c5254c379aae1aac5e185c11fba2e0428484bd1a1230be01781a897870f9c76b4ba38d563f725cbc53702ee10ac2d84b83963a58d25b8d4e31a1216ac34b819896530c2c3674b23953a04ec5cb4b1d8876559a58bc6a9160b0eb43504aeb889e559a571d10f1ce92b162d381ff280505de29b97130e5505160bb8145158a289a567c12b27a105de0a285910b1615fc2b5826b0d6236146ac8b7f0d6a3244407877102ee365c8488d8082ef0f0c1d080f3069205dc8a24abd84222dc2541c20f15a929d69c5812e949305b49f84a0f828604fc82449b7ac1228024b2c9b712ca29224fcc8590dcf12047954145941e311c0a28c4313f21b9c55e83b9185d283e58e8c66901b4124307480798ba403a17ec2fd051d1f368b8816f286600340fa90e71eca05fc90c456982de504ca1980c903ea3e8a1a5c16f05ee07d42f84145828a30f435881450ad20e841a5826b0d6620541fa8c3701e61f341e28b5d100e318c00084a51979201e9b2851916511f361e28b168ad30f0c1a54145826205143e688070696051413586b30d620f0c1d080f31c76580c567825902562b8c40685690002183c0ea85f90c82415a2b4ca751b1a056c2338568901b20541fa880d02c6283c233856902b6275451a8cff1505283e5d18d9319fe34d2406c80d0ef620541fa8a751b1a2eec6e9815b0d06283c1b24ae38772329a566c3b919451f3613586b3101a1f345914a0fa28a0304a198ab108e9201e1e2834a8ad320343e68568895b113c30a434b900e0d2c55e8aeb01e50d2e5718a0f100e09ac359880f0ee21ac41d080f3095a0d2c71d9603251609640958163159a025c6fd8a632ada559a571c14504d61acc4068b0515c52ca65e18c52900f201c5e18b1d828a2c72591ccd119d65b5c2338568963b2c8c13586b3101a1f341da8131194e2c746484b23876a2802582c7cd136a2ca45828b1d88ce2e0a56acad504322c72575d28b13f12b3651a928b15d529a610c8acc941f1ac41e08b22936326c45348a0f19b521f67b9887c87cb0f948524c3f87ae41fa04cc0e5013124ee0148c3e875b1a641d645518aa224ea682c52509c90c46188870e982704246094bdd805e2f72681c5f7229d0dee0418f8282430dec0904c578a725af206cc33d01b1250e074894284f308fc13c49fb891a27ea61fc01d187d23a61ca88e8800b07ac002477d8f621df2567c26b245e2b3a58bc26b18ae48bc5ae4acf87722da24d8cacf1362086458b4cff8a2a4d921a5c26b0d72203c3b8834b095905160a28c678d622c8e1d08c66869748bc1a58b22895b12b454e4cf1ad3a1aca665d2db25c611ec977414587820512517c26b2bce357a420d32d268e12047b44743a6163cec24093028e23449c25e80dd02a644ca1d6c69f075a57ba380c7110c690fde2218441145d0e2e358826b15a6167471c433781ba1d0a0a2c84102890716350842f0aa24e3a0a2c3bb0e02051419b86ad07260a241c3838b040243fc1da83f728aa0712380c3bb076a05143808cb0997b167c9794ca9ae6e0a9a0a2c145076a32b24c4ca7b19d226245934145828a32161da8cb095bb14cc26f414587760ed40a24ac58af65b92403c6b10b3e08d456f8e1e8d03554cab341458d521a040a247a390321e5440a83f5062a) (ReplayFast.packedGroup 6 0x2e8c76b85c11a7616ac1f685092019349e2028d1d0d0e355c3558d271a1934d668e86871aae1ac469a88e320ee326269dcba31dae24dc1f695209a6b1a1c68e8d570d5610143588e550b3a34d481d8ffd1a2934d600c806c9a4f3dcc2e0903a9a3b32c41dc8404983b05d4880480d9a6a17ca202c405071a1ac460e8d1d101a349c2cf8d48901b34744068c1d080a0e343438f231a4f349c69d4f2387ce0ce4355911d087207ec8284d1d983a20343438d57186e3264471c6ab06720f9cb1f905121e6238a60ec38d04d630741c98687071a20347918d571caa1aac00a83e7219651a468e8ffd1c3b0a5c3494d27826208d42968adf1c3a1454693480d901a32c2791cea9078d203630a8db1080a115443f880d1c1f069c5cb440587261ac4202859b02720534517d44d1c1d1016934826b07261a1c5178c37166635e42028a869bd304bc1e34de180321d82517ca2f180e46046af4a0f8d36283c2ac4dc1a596492c873902f059a228a6c0c455006535261be956b2af610ac388438d877e0e346c0938891df155c126931c871b0e3434386e98d5a46821c6c6e90d0e0e34374826b1b820c3c359881507ea352409888ef1bd10e361ee86ab10ca0c04197838c9b830cbc3744d8593ce559a374c6870dd2370428e46e9877e1a1c6e086e907ba1aac20e8de11a9636148494de1ac520f7420e81f910ca1aac2f4869321260c2c25790869b935bb4a3083849b830e543434d9787ba21946e4838c9b0b230cb7f4387872a1a5434e83dd070e424a6c0d1330d0e30dc37441278d2e049a693cd271b8134361dc8c9898fb0e4c07946878d0e0efc0a24c19887648ca58bc5ef083a08142ea4acf845236124f3c9670e211a1e0a283bd0d0e0e4c135944b01e51a1e0a286870c2a22aca72832f132657e4497c28f218d1a1e1c986870ad609ac4978acf13ce4fea567c56b1b6214dcab595172af60934b268b97224e069c0a4492f8d0e24bc9fd856b072609ac4f3d56b159e279a497c6870ad624bc686857b1b011a1e34381450e3b0ecc65646878d0e05141d98c7c8d0f1a1c358852d026214547e946878d0e37a4343814511561c746d6468784d62c5c6cb86b3102a0fd46d885372c1a352443f8e1908aa1134ab6843b04d604c47d785150cae30643438461061e18d414185d90066249c0d38b689b2f2c5c1358db11a92365c21d956702560e4c8d24d978d6620543d48de102623c8c6cb4b17828a41ec58b91338766326283dc14507261c743e78da1961e580c45fc13314c51c7683d853707661704af781a92a9a1c7401788bf293e142449b840d0da52c5658a8c0d1b424fdc533512b8a06143c2f6510d938e04cc59e47f78fee53fa883cc9518f2119c6554d3983fe0382576c6b3101e1f0c2c18aed1a72587451d50ff8c4636e287ad0491ed943a635588e301c20fb482845778aee536a7efc5e5206e0fb43684721a90a50c43904fd9984620e42f942498492544a212c4252b5e13d216ec05105b916f67b285bd205d376629692ec860b577c1824d3787be511a58bc5370a862c5a575c69d1bb1099657582648eff2e9c04b8d368e473efc7ec8fde8aff1c8c3bf45778aee273c2bf8b9e9f53471488b81791dc51c760a9871d1f514366085852e921b243451e4867a52642e48a2925b1e56219c968507b81b603741f0907a9f53036c06e83e11f5123ae81b84e0830705c44758182a193509c3494a898b3e2a224fcd2e325b627e466550c79e3a0aa283ac8090cdd32161bb813087270ed41c98c84866f0cdc1cd83169a9b3534309808b2091341e28486cc8727341c1c98cae921f41d44874b29851e39145944e419bf239040ba8f88a183179c57e50a782ca123446e50a58b3a17ba058d58f1f161b8405780b10552032c848c01d051d422e9b993eb0d9d42161f89092a0ff07dc36850778b3a24ba808cfd516d932f6a158cbc835b06b40fe8a3183fe1b4250cca3114313fee9d5804f0dfa02a426e80cd24ed3f267e48ffb1cae3f847ce9243202141b61b09084a0bf1d847e7502b9aae4102015c02b08ba01a2803d2bb2e4a16b21c3c6ab07da0a141c34fb384323eca802c6fd09b92d8e35c87a3993631a43d18b629cb33b5c6ab85c117460fb49f78b80872739640a083931c5d3f6634b95152bdd0e4e1dd839302893ece1078a969e935c0c7a4440f881e39e2380c3030e0122560dd882886c722546f1817506c535662a98d589f47037c1474f83a00e0aa27b4c8af02ea1b9274bc5e50bd6081c81b4a21a2aa3a5c240915e8937126c5108e789e5f570c37f868a8e873cbc3a14b039606119c5904f5d834604a27abd54d14cd3d36add829f1ccd3cbe7a68f2f091a4bf27a6c49908fe3cc2222ca1b088a288a7a1c3312cd13d06a7a82fc9e3b01349bb955900f9361e0a28cae9ab335646c34f17820a22ea788d06d24393c3ea0384e29e1b21642724337912657dc19b88be9d834bcc8f8817b228938de7608e3723c93be606f93a09dc35bbca534e478c36186492f4a799c8e29e497e84912609391e9858e47261d3a9606580cd0ce53a2618083348f3f1e7c24f93091ea13a0624881309a833cec987848726150bf615782fd055528a66a08a288973315c18b84b9117d39661dd81449c8f11ec9814a79890a11fc97f464b8c9629e271dc145133119360a28dea8c97)) (q (ReplayFast.packedGroup 6 0x1ab45f397450a3a2f94214860c95872a8c7678cdf11a12ade165928895632244b67860c91cf239c5074a23994e288a54dc20f160118f6137953f0c792a4e81f84e094ab14944c14a53966204ec6bb4a4381460432520cf0f0a590d866fc8361059a4272519c967156128a61c38d6c9427259c23a49ff92ce315a4fbcbb713b208445504827845e209a2f0c4410bc212ea467c33d022e233a4f7cfcf13c7115c1fc49e180a21bf24e3d38d1426138a4e0ccef1e8633bc0708fef1dc925865148dc718ce34b2497d00509c50e1e43283dd21da355c872902b070e0382467c2892a3d22fe02a826e90ef1aac1f38876907707fc997483988ce38d23fbc83b0556415c02485588fdb355c3558fde8f7b08a4a8047b185121ab420e86472dda256a18cc8cf06311e3e06d80dd0ce91c767fa89f701c10cee016833b05024cca33dcd3d13f118262c181448bbb3cac3fb900a8b432584683458b8b92199cb1745158a2a04c22c1c3bf051515c6985861f24c50a2e14581448a6b0964a1b428b84d60e4c1de828b01e648bc9e8812b00462c745d64517a45e2f1a145c60101e648bc1458b2319e111160d3803285f70154a65814880bb0e4c22281c500ba0bec079405d838a111402e81410a6a15c49e8813314f6297c3558141088a07145e180b10a2d15c660b8c0317862f5229acb2716162f0c56045178ae22f52222c393088a01740a08023087603cc9e8812b2ace22fc587444581e601740a0944a816314dc2a18b0480bb05140e280b100ba344c1c983b317aa27fc9458ac0851b0f74b1486a90689017602e80b1271101761de826b00b9064e12e87ed0c1101760c9839318fa01742228583051a4db412e8a91221a4f42146c53526da0974146928b13ae145c2ee89c0851b4db412e8a9327a21adc146812b1705160e197865d0f021a441eb88390cf5017663e84450b0601749b6960904ba271a2c1c53500bb4db412e8583251627244e993d100ba04ac21d95671399160e5498a9b27a20174095843b2ace2a52222cc7d01624db412e8a972516273a0c9c0b1038a064c6dd8b270f7a07141c98c17251629ea0c9c0b11b1609ac058844503260e4c35c96032c6a04ac21d9567162911161c98c20832709ac0c943f79466290c21f8a2287db0fdc22240b181620e540a08e2e870f0f743559629068a0e541428387210d0d161ca82890c8e5bb4a3040b184d602c2146ca9525162732058c3450ad60e4c0e280b107da0a343e786b5101e1dc453188f1161d0fb6058839328961f3a058c3450ad60e4c058858307d90a3614683368b0736b41468cac87db02c41a2839312ca4f445fb858b13dd0d160e28345071b0ecc651434581620d141c986b30e3a58d43e7843b27a22b0c6d04345872607141a288492c06579c5f8434581620e4c35c880f0ee20e341a287ce871b25941a48bf70b062fa2145cb911aaa48bc4f04193838a0e4c52086b3101e1dc41458aed07d902c613583bd0162559432e8193038a0e4cb7386b3101e1dc43d8878e81630ef41c981c5026202c42c9857b13c6272c5298e0714a902c61c68193038a1ac4ab28665065e0e4c0588ab715ce085c4978acf0be616842f74ae78cc60f5c36588fd187e2484aa2492f8cca0cbc10b8acf07661a4c29585e520821b4434b892f0ab250cc8778206925f2a9c4974ab7829a16746e044058aae09346918554832709ac1de8ab71dba064a1f6c7b906922fea0c9c1c50726064c1d98336832707140a687b90326115c84690cd080a09741f68bea956f0714358838d07663dcc2e08393156e2b3c19b90a4956f0ecc2e086cd0da616f434b83e1035216ac0a9802f0736559c2ce8ae6954714e47d84a6b87262fe24dbc08b222526b662b908290170e4c40549638a52443a1a9c393298d07ae0f583528cb70be432d48e387fa29aa3fec1e71f011f060d98962871b07143fe88e3072602c44d6838d0f8126b65518b4b17724fdc4ed438d871a46da471c7fd0ad6559419780b122564f8c4938bc68ffb0714359880f0ee20e4c3c780b10ffa0e361c68dfe8f631ec43fec9db154623c45a547b19c4630323d1c14d0f72439a145c28b1add0e36711838c8f1f29ec59388f1182d1ba62ac805b22810a3629b828c8d0f30bca4f46138b3a17b22ded5190d9916862e38ffc8ae32b046418c8d0ae20f3219bc53713ce0cdc6c24463aada20e461189ad015e559c413440593b62e3c3c78b9a832735bc53d8b270ffa1acc40787c30326363a1f6c44102610e3655b809717d50afe08296fe85172c9c1e68c1684af3dd43c541c58d0e1ba40d8c405078a06c43589383080a095c0d883b9038a0e3435886871a3a1aac13586b90516118c3d1428b87721aac64c844d08aa21fc81a8bdd2092447212bc40507260ee45eb89b7190d071620283c50d0e347435584050772071464c8bdd10fe1ec48248d4d223a113481a41c5880a0ee464c86151a3a101435881b10b4204e41dc86871caa0afc0d9826b00da183c78e805324964a9c21c902f03f6072c1658d930b7906c62028d1d0d0e34d46938b630ad6210c30986ab1eaa17141f683c51aae238c8458455089a359c81a802d0bf2095c0e290e903620a2c1158f991a29184e507861296c734d43438d1d0d5610141e2826b071a349c6ab88e307da2d8a69dc6cd2a4217c21f6c87f0a6e) (q (ReplayFast.packedGroup 6 0x3c401d839703be074c0d8859d15a638b20e9d4e5065e3d3415641b1872a077c01d81d302820184078828d0362079cb2295bb13ba402c066810523e211dc0038ccb1a55079e1ca806103a6050401d83b301e2077c1de828d0362496c136835b055a3cacae09293290a501437581e7077e118c805871703da40f450989f883db001c20c91f083cf079c0e041b1855606c40f68859089e08ceb2284e483db0e5415281b12aba079e20584ae83bf074c0a08395072e2a220e9c39500c235b4078c6ab07ba3724b1440618076018414a829905120e5c1ca83bd07661764078859d15a64bccb83814116d903c61cb81d303da077a030c061108e0efc1ca803b072e0a24119814115120ef41d988db070e018414281d305221ef407884e70632399c07041d3895a06c2078cf2b00be4a4c1fe835b0f7a4ac4a05815301de0b9c8a291a903ce1ff407881d315b908ce01d8a2903bd07b61c38dea83bf0e5c1ca859f270608cc5618db5159e25846ec4061872e0e54030859d15a642dc0f6839503bd07b61cb83bf13e10186144828100760e540f6922708ea0ef413f8141055609b41488e311eee40d4004855706b20e0c1bf841d0bce0efc2b380608557058c0d8427f807628a40f6c397072a167c9c1956b03da08ce1ca893d0a3907b66da81df82824bca078d2b1017a588ca4b900a80c34b449588f2b25c64bdc805914521720bac27b81f11e5900ee1ca803b0d560e1c43283dd2c5243b40988dc9068a11dc030829904f60dda030c39500761aac1ee96291b920a141a290ed08ee04c41df8387083a07e47fc897b06ed00ee1ca80f107b600ec144806103be0cb403e801b003e05ac9a0893283bf0184078839500760f5411981ed05120f6c1ec839703be547c428827f0b3a20942f9427f872a0efcac4833d00f604144139035029212e20efc395077a1ab419d816b003609bc36d406181e200ec20583950dbd00ee07883d507b608cc1cb839506b607b41de80612c8a00ec197832d053e1f5403e91f12016007400d8049276a05ac85c96192a52451201dc06100760e541ed83d903be1d0424b41dfac8a1f54ac4925b054e033475286f108ee4bec949962301820ad2030c03b07aa0f6c1ca835b055a0cbc82287d509ce496c1558f2b23e2018cae080ed25260214a4282ef287e1c1c0f081df228a07ec8d4403b872a0ef41ea83db07b20ff44a888db0076591414c829500c2230c24b40618faa402c8f8929306324ac48a2923905ce01840f0881c80770f541ca89510bae09fc1fe832f05221f548f88f2b228a2b7491c80ed00760784595427f87aa0e541de88db12a20a041ed83d904fe3d2424b427f8faa0abc56e88d32c46276a0f6c40d01e308cc1cb839506b60ef4078827f0766107419783210be617bc7ca8fdb0406191c1c288e900ea1f5446d91f11e5646a418c92d1228a4a4c076811503d909fe119839504520c74119822901e243941cb839504fe50d403e801b02d60e144a482850aae0384569912b2aca3a8213fc233045203c41cb8419072a0ef4872827f070a0a940b5802d003609ba13fc39505020a14070912b1dd63a8456982af04de54fc50e40f184660e541df83970b3a09fc20e832f01e21ab414483450c8e5bb425785f102d622f44ff893281e30e5420e8321065e0ecc2ce83bd21ca1f548f8831901e256ec14c873d0fed03c61ca92d106420ff41ad80f1070a0aac92d81fb274a46a43a792928633139c23b867325c613e497d40f191b64a4c17880851e560a4491c803b01da078c0788703283e1bfc0bf867b217109fe1cb859d046643941ca82290bce17ac18c827f063b1ab41448b950c8d0c66a1a807d296e006c58a427f883209fa078cf2b00be4bbc07888db05224a4c91c808505e2237c01d86ef0ada23b497196cf188509fe1198395077a0efc872839707fa0ecc34987d525a24ac4ac482af25ee4bbc79582eb01de236c3f781f109da017c9499623010a4f9a119c3bf072e4e0c2cf839507fa0d6c119964520120c741ec83db07aa25ec8f680e707a2185c35682890676495c13f82c5064e4ab4174831884ff0e541fe835b05764a4413f943f0ece1e64956829f246e4bcc165814113ed0f462cf93831d420cbc1e84741820a1a4a18ec3952706167cb2290090e823a8433b832f255a03a418e4233872e4e0c2cf83951e4e08cc7508677065e4ab4077831d07b20f6c1e8c3bd138235ca18ed2ad07fa0d6c967841d05d6352c9cb8271063a4bc43b1878307a219d497a4233872a1ab41448b6106761d04119929123164ed2119c74107b60e5414492571e4e0ff41ad9485287e50143b386eb046647b477d90b7119e502c4f6917a8467520411980fb255a1e648044741872a0a2492b86ad06762d8430b83fd06b64b3c32387b10e8207ec19397330ea2469c3c3929096c742d4857847b21612d2e28585f0964741d426741b5836a45fc0da95e520c92c7674f82e2892f038429184970be12c564ad89490ab12c163558d57235527663708f8b2b1e0aba158c9d9147205344f880af056226e2580d5f9148e454a576c59f029255aa573c6ad15ce58923f7c0510fdd2b9e1449136959f14dc43581d5206a49546b9493d9caa0cbc1ee893d2c511e7e3cf93568a3b1aac1df8d97051b0a342fa95d505125d14286851d064219c228ec2890bea) (ReplayFast.packedGroup 6 0x135c26a94d9293200d403b859f27060e8438d4077828a19dc35e86bf0b320a6c2a08bc70dca249c45782b90ca630cc3f987d90e8e1bd438b807700f22fcc10a8313088e476a15cc743091a126427c929724762acc95b4255948a1d846f64253aa1e0ed40978437096a023c1db83b907661a8419c821b1262193435e856b0a221344997878f0d1a0c3c1298b330f5e33d2129c0f319c62c7c3c58a708437172c4c98a4482a30eac1db83a51bee0ae412a8253096a023422e8437043605442e1905e8437172c677868b0d8a1a820a8c3b7074a117421b8df704a6176425a8151126233fc39882030766356caef81450d4a37aa0a8c3b707720e9425b845d086e37dc15c802d003a12d404684d709aa33bc7fc83b507665364aef83850d4a1ab40a28aed005a00740a881390b2e086c59c43859bee0ae412a8253005a00742ec808d27c60e14346445d876a04ba1c2c437204a3f9410183b507661a840a49567070a117435d82211665117636182a30aea0cec2c443858272165c357821b070a0a8c008818113550e961db83a5075616c429b853d1512138427185250a42117400e8aa8958706044dd4a89876e0ee41d583a5151202a4772801d0a4a1484554ccfd0b621a5c2d786cf2c92036c2e94a8981fa14a43494a83845e08a469b8df301c11b1e197841d0d261a341f0830d0d8e0414465444b93e2112a10ed413295e50cc10e906b036e4202302d04d0c3a40e209ac13502662f32273d64529ea076a128cd4109ce4c142468f34849f022c185850f051e0384128824f0d421b14b8140e781ce03a48f141cd842658e435c83c90c0a205a027c04f023207340a44a5b8bea1834a6a87c694a31a6c3058558946f00c400f826e945f1a94b1288ab0d7e1f1c02c94d2945b0f3c1858e3e9453504c17b96990b5928968068a1d8b823f7418686d094374fcc38b48ad924e22b24adc95b1c49285693e93590c3e4cf2509d27f0c3a4cfa4adc0c118c521e606781ff116600ca2e6d1190b99047e08f895a886310c443c89c6942312140984a078d260a7c30749fb80920e4c0a449f78d16594c2879615126127ce246813093930e4c030816e938305340a4811d0aa9146e249813081d7127c098409b81d6146c04d47458726053210fc745043d22d60dd93fd116925eeb7889f292d31a8c26794f70d9d23b63558f051a4923a60a0922e8f233d7cb7b80328c6719cc11c450d8c6618dc2868a248d0b0984aee440188021e4434246318c6237ec1fc80110bca09ea471c6a50b39114e2658c5d1d86526c0944319878a0e4c96f8ea904d2578c4d486150d2a114c1de83b711c623a44918cb106322ca4065831f2d5923a61e284ad029a167456988e9289a439a474c2c504d6377c09886431965238e13484ad078a23861c9814d0aea1664517473b8e76285239ec73d142110960328087084914ce08285328eab13549ba88c90a5a2a9c22b839b0eaa55e246fd2f91a32451a46ec8490c1227c2441c883091d0f2e1e58aa91a522f7a1e5c3cb15b204cc50d48d3853a1b0a467d619115922ce34d869d025108362a9973e84170834105941c915322a44598a3722d922ce23f848522a122a68b0915b09224532428c35b02b62142432c2ef2d9e11d437f802f02da33ea428c85105de5b3c23a86ff005e05b444b4851a2c252bca19800d2416435c0bf8f52908f19cc4708234907b153422e48279ed20d861b0906c82c300740b045b7904e16da241c83d108e3b2c2418ecc908f121c2459212907b4814763849d240d209e413848d090a3b2a413d205093e3b1a412c1b7201520763ea90b88ffb4bac264900a8fef2ce45e580971a9d1fbe7f982050a56174a3ded62529c21f1a3d8c39512791e2e107883c8abb15742b191708a731a5c35e8697275a5bbc29c85370d3e1a6c2a694991a1e18c418593ab281e1e2c3388e1d0d7d1e2e3398acb1b711e1e6f98d571daa03823c1c36707411c6e95692cf252240248f680d7234d0446088871a8b6f16dc76841ed86ee07b23b1c6950d3a49644b44751a3fa3c523a7d0330761059e0b38f5c8dbb498479b930726224c4c36e92b48c7326ec01bd0a71ef223747bd80370c711d068fe84bd2d161424369470780ca021c27887068e7b2b44471821119b91cee56a821115063382381c3b911e905f63ee855882f705ec0be8ed089f313e423f84991d8d13769c686ff2d9e1372378d05308e11b6e13586b48cf7032c06483f081df03bc17489fa8ce707dc0fc8d2483035c8c4598673168a060473f4673916622a47304647941629420a5c019004e052a2b9c5e7016e16b22b7cd0f21e22d2a2b6c48f21e2004228ed3c1196e133a27cd1f9091a3b12273c49f090a3cc225cc63f124d12be3448758892f1e2ca4f44638afa32521edd6ef281d0f669cc96fa87ab006c6c643d18d464304b1943879e12241c57c4383adde48721bfc0cb29f50d1617f93c086775c8c50388b30ae6083c7d04327939215bc4e543198d460c648424321a0fa3b2c0ba9102863b2b24108820f197506d646e81b5090e059218cc0dd0b8e2c8a177c47708ea033439d42b581c2526c0fb8948851b400c7258481200109fe519847483db33045728a2b222a2f8a0f3ca2d1502119c52d41df84f61d620e9c9230b3e4e0c71641b196e65a845d740f1ae5232a2030c39500c2)))) (q (q (ReplayFast.packedGroup 6 0x6046f88639079507e60fc85e50d16143c349808d0b2a27dc517829d126201b42e38de083f3179434983310d16143cb08821b0b8e1b1436581f90ec20a7414889991b92051210dd5f90d260cac6fb868b0a1e58441c99477000224c40ff82051156589414894e1078e12c41d841ed8f1e1a320a8d6cd28f639d2054c2251e3102360098525011a24dc5798d431f762b8a046c0131a861494046868b13ee517c2878a5b0ce90236000808d115614940a881ed0632291c0544151811a004c2928d43115613842838930811b004c6a185251f7602342708d05096610ac21b85070c16016449a804b1f9e24c4192904b1c71023629290c880271d4c04685eb0d26041c34585e700260e4c1978eb502a2086c1138fff0001054604685eb0d161d440a8826d2bf21d4c04685e71986094c3a98b051b61094e04685eb0d260cbc3a9868b0bce004c0a282530772089c7ff8cb484a702342f5869302a209b41698eb5065e0e4c3a981070d16517c00983c709963b0c0c8874f10d61672046c01302a2094c2f48a3d0d260234044808f00063eec20c829d05220a7c12a8145127e1ff4977425586b64bbc79592f320164a4c712849d1435094e2f6825304aa25fc20683c9002608240018999279a245a12ac253081a07dc34682ff08fa0ee455a425384a617b4291843d02a256ec12a822908320ecc34682b911fa380c3d342b9ac52399436f867484ab05441348255087a0ae417ac393078d0ae600982270002141436981451332410212ac1510bda10f4add82530a4652fc94f801307720ed41db8c5d0462091c76181f50762253434f834f028a155c06a80d70895094e2f68523087a004c0a88351082e0e8428295f91d6a00046fb83c718ba3b0c4a6401384aa149421381510bd61af4a5f94b90a4658cc12986c30bd2255444f868d0d4e55043c7971905421834a6e86b10c0219dc2eb8ab5295e0ee40e590f9140a31e4231801284ab1a2c12a8f7d147a17b212ac2530c1a52dc2f38693020e1a2c49c889f2ca658543c78f2f04620ddc1dc8c7884a7054434a86bd0d7e17ac3f4415191560544ab885eb0bce1a4c49c810704a6132c11886731261094e0a895710bd6179c349893904a60ee41e88cb084a7248c0a8421b9bd23b920fcc21b208106fe21381be82a3054408381f908360e4c1d0832b0c1e0c8cafc8df70d2a094c29285230d1217a40e28ec30d9a00044cc83e284a707e40a8841b0726183c19183a1020e22ac3458253044e09542f68a3d1c0a009c0b5876284ab07e40a8841b07261a2c455810707420c8c12981cb0772183c34d85e70b5a3262129c4cb0462355c33a41f984a607e40a881070a4a148c34485e9038a183c34e86950bf21b34000899918ba257c7619649076232d2129c68b03f2054408388ab0c1e185434d85f904a638140fb832b046252dc9dc87250772072c17e94550b5a2c143318a5500060714467425382a207e408388ab04a61e3c2b0823084a7183c34a88a104373eec10ac1c5133107e6197815182a2105c0f5c6150d264ddc15740d181a2034c33a41518d1a22ac0a881eb038a05147dd8b0483d722ac0a886630cca07ac1dc81d7201a0f149b98003115907ae73388ab02a208c42e381f72ade1b420a8c0011e921e3c1184115822a1284245930a822b184479d40ef9ea213cc7a540e981d2408c2458e5a81d312242508e5080270dec36e815101d23e74009902c81d303a40fc8f6281d321140f580e909ee158c8908e9501de44d2074d2c122ba4cc48dc82eb01d2045438441eb826207ac9609331042a46e20f5cb8d091a3bd47ac8f1905ea07aa10ac2eb03d703a40f541f9a216030a009ce57203e004c7f04151a3764b2c9a6902f250645c49a1935b01d213c42ae880481af28e43df89b880f3037406480db03f23b0c4154077a5a246a48f892932562035c805404b8772012a028d2c524ea4584905930b24863d4a025c253042a10dc03b83b7076a054451b88c7096a00ac12383b30436243403c835300aa014402c804b271a04c41c88b32848f091c6fb421584a60edc0a8802b00ee0ed451b8d891a16148410a853704361732129c077076e0ed40a88a37025e2df46858215aad22784271415182a2585ca5e8b0082a30edc03b82631bee0ecc13681510a6e10dc7af8d89073a5a5400a8e3a82a3340c03b826d1fea40cc58081a70b620ec425a82050ec239ac5224077876e01dc3078615148e1a6c34e86950bf237dc7fa90f5034e52f42d883b1096a08f4102892480ef0edc03b83b902a2264c3108d0b19de00ae00c887f0055054603b83b702a20ee46c4839d042a0cc41918ee519de14840d282530e6216ba10ac3b702a20ee403b8d89073a1a34349821504a633bc18582a90dc2431c2714253834a1f144a042158a523fcc18685af034a33ba0f6c0fd2cd101de0a883b5011e12d425b812f0b4e01e403b801d067e57743a78e05040a1d84347852519de0fa49974079825e023c34c83b1040a1b243b082551c0a1a3c292932e80ef05441da812f0b4e0ecc1dc84b7096a023c1db8253121a09542e1820504060f941d8874f028a1a741a0807700f208542288887009a526423882970d7e07b210ac5c300f2051410184e50dc254ec34e949908e20a5c31886bf27e228aa03cd4d904f61e9203bc08f0e1e185c25b84c50d26) (q (ReplayFast.packedGroup 6 0x3eb445180e105260b940728e511d8e03bc7478eef04e602540b994ce81cb031c4d7403982a2003c10a808d000e004c2eb958123ce3c840b6817f007244f450f83771232225480140c380e2002c0468013072601ce72485ee80bf05440038f2f001e085404680710016004c7d28e6f21aa41e48589561274e11641c9892302da410c0bc8a4f143e157c24f90d321a21aec350815f12320ee41d48165135d003e0468071000e4ebc9d3800f124605b2007c00f00e2001c9d7808d0d3a1a54a868053274e17dc9c785f51122182c2fc86b102a2002c00985d700be01cc6fc80c3035e39dc72e85631b22187430c8e6301ca39ea0d7c6010cee21c2061cdf90bae39bc86a90792086422427981e502f2287c6e690a90366429c0d781ab03fa42f41d582f1214101ce2eb8013011a002c0a880070bf217d4038860b11221a542fb93af271e1a74a86803500a6003c02f83930d62180403980c3018e0786763816982e63a3a063c17f1839030e2eb8601002602340058151000e1ac42fc85f500e2182c9d788910bee4e3c34e86952a1a00d40298393001e017c0398677018e05fc24680c31c81031e00785d70c02004c046800b02a2001c35885f90bea01c430593af112217dc9c7869d0d2a543401a80530726017c03980c70c3a186408881731d76039476941119d363a0c072c30b12460a3a063c0070d2a0e4c03893af011a1a74a8693a70bea004c43a83b9018e41c46554073949e287c03980e5021b119c53e40e59ca23b1c7478edb037607844c882c5059637dc78040738cee0394039848d021a04443e090a8822322547e8410d9f2e06ec77d86ef22be1cfc7c8407381ca0434088807310e24402088c871241101ce04384f30ac607bc8e0941f00e60b9437586f30e261e6c088864f06b609d414791cc821b3f2c0868fc281cb3ba407680e51f9604362b18f8880bf126c5278e010446017c90d903122e60434926405f969e017c2b190232416491c086c1bb2151017e7cf9109222e06ec472400f800e1a5435f839300e24ebc046869d2a1a014c01a93a70bee4e3c2fa889111261ac40a8800b0026180433b85d71f8a017c00790df269e484499a9027093645a45a7821c80bf014c7e2816b03f605a40b680c706f634941b9878f075e21d486e8e71217e438402f865a801f3f1433b8247001e06cc086848d2406433c0dd901a801f0ac42468f33001e1952158d20310524562123cfc51d923d6c7388f4b1ca63a440f28173043b158c45a410d829a0f2c6fc80c31ce101c600389231b623e3c00386150c1a1a5435f8393021a248c01380710a560a7434693af04b2002c0468d2520820f241f581fd116604ac10e8247146909562338850843b0874123c0f3094a0d343b7877b278a324210ec6bd0ad628fc50f89e5087e151a086c0070c2a589430686950d7e0e4c14e868d275e17e42fb869d02a2004cad4826d17ca248c8b780d1197a126c4294071ac4a3cbc0a88db8806f437c86d849f1ce1001e6d7808d038a09a40058db1006e001c0a29469193100de3318eea800f004c0a8808d038a09ac1df958f021a36c4005962907fa0c441238259072619dc61f86d10da61a54797860d087617c428886890bde3cfc2b5859d0d66095440788150ee21ea4003921f006e04c42518071095500de01b8a26800f36c410e8006821b14ac199810c800f02340e2826b077e563c00596290622091c00985f10bde085c291852b1a3e13a436986952a8218340898255000e3fc47f18f9f0e32404a003c00710de1b5a12ad081000e37e210ec00b02a209ac1df808d038a0e4c009849b15ba01540a4802702325594b0889930812198c29590aa806f00dc1a389a480e3532402f807102fe3f3490d91d923ee460c10e84f70db101de03b90b884a7088459841218da204843504227828a36ba112c38110f5086e1108ac6842b5cac30741f99f0a42e20f6d1a9104a47c20a8c00b00263d3430a93770be101de1c9884b072627c40a28b050f71002e04681f9001617142e3963300ee05443b0829d0429054603b81f90016054475489932c66171c1c986931ffa266417981ec80ef57e404681f9001605447548df70b8a171c4c987b70622004c4ec821b0d261a342958e0512f201da10dc1f90016054475485c50b8e58cc1c9832f0ec226640f6c145002a0f1a0a8c5c50b8e264c3db9633011a004c1df85f31ffa26640e2814502a2210c979415186b6009c0b582a1053a0a4c4219716801707e40a8800b00021b0cab894b9053a07b2005c151040a07fc00596cd03f257e41c98ea91bee089c112878f04361a3444f83c70d3a0ec20a8c15101a6175210dc6c32bf202347548df70726004c0ff820504061e3c3468a09078e05141d8869d0c1e086c3064225abf23aa46fb800b03f20e4c00981d510d617cca3d80cf03fe08141124227ad9a023475495f91bee002c0fc8393002622acb1294b915ce09b40a2899902a207fc10280ab043621ac112c74f078d086e74595bb15a6459c15840ab87260e82005d6cd03f257e41c9808d097e004c300867707fa5844ac1832f29ca5594291947b000202ac1368269162e0ecc06781dd03fe0814101878f00fa37dc14986172c4a537400593a704365b9c657421b9f921ed4003826b0c9e47848fa920f240e2bd43f0894b0e0d002e005883715a6) (ReplayFast.packedGroup 6 0x237c72f8ba680ef0e4c05d8f730b821b4436980770d2e198c33285ab2bde403409780b7005e3f3c25e40bb817604342e086d10d2e002caf781f31a4a08c40cf8d86821b02ec2e086d10d2e16ac22f8d250726002c084810101cb0e8464240bb821a170405d80cb019a040459180e4817707dc0058f730b8204440c8830d0a1202ec1f8411183ee04441848fdd0d2e17042678393001616ac22f83a102cb05144ad8dde822317047ee86972bde002c7b9811101c10436005810700ee56fc0fb83b9046102ee44d823080ef041c2e086d10da61a5c18085ab0a1201da035c0010016170403585af0b5607cc34b8af9143a3f740cf84cb0cdd01ae2e0806b099e002c3698fdd0d2e57bc0a28ddf08be0e4c1d0811101760404761830912b502ee00585c100d61b4c7ee86972bde133c1c983a1028a504c08685eb017603541f48a0282a30724403410d8b8201ac0058fdd0d2e57bc088810d02475934ab3411181be132c0cf84cc821b170403584cf0c2501ae000850900d619ba072c393001624a203bcf730b823b0c0c894a32bdd01ae0658a1d0d2e57bc2e088090016036c035819f046101ae6c3800b9ee617041d9962900ee002c116822912422a0c1178a291702038469286d10da601ac33283070d2e57bca8a80b7003600bc25e80e50bda08b49bf859d04ca1f5420b886681cb01dc2e0800b045a0ecc1148b811ee62484369822f01c21b4434b95ef016e006ca8a830100d63494b148a290bd6589c4aa8ad300fa5282005c0770b820ecc49b83bf001616f436983e1187e27a4003400b877e24dc03b83b30b82002c06489e9000e3422005c3bf126e3efc03b85c107663dcc61f84e91a4a1a5c2d595ef0016036c0a980c3847a15642ce400b8b8201dc7b9885b012a002c000866e80170e4c1df83b3066e3dcc03b85c109d2002c7df40958b82350c337408d90c6482a03bc5c10766037403b893709fa0efc5c040778b16037406680df0b8258a41d9822d170213f428485a10bda1b4c34b85730822104c00d937f117501ce905920109023b42038c5c90a125532036c4c500b9017e0258a748073057cb0940138d460f9c19c8013278243cc1c74013a1320f9c19c823b024623b2008c5370b5a559ca35931c801f144c26987bb0975002e351859c800f1a1ca884001801e001c046805f0b561704003808d00be003c2d8818d0b5616fc2e18ff50002004c0389413001600c4017801f0bee21ac18b882f00da18341da83b707520e9c41b843b11b21d84349868d0a2217947fe866106161abc36182a106762b0c51d944d0e6e27146f88737064d002e003808d00be003c2d585bf0b8616c47fa8001002611c41c995f91d6a1d84349868d0bca3ff43f7830b00e6002c01c801b034e4e9c03683c700220a8420e4039abf200e475b803280e707542228d488017001c046805f1fea003c2d585c30b7e1d843498ffd0d1a0c2c2f2852b00e216c4a0980010016004c03993772b761852039ceb507260aa41368be51a42069c0c083c72b0628aa007d1fd001d01c60058ef28073185430685f717c9000601c8007002600042f885bf0d2624c403888ab2c4a3fd414894e10d2e5952038c007002600042f885bf126a2492000c3b90072001c0468bdd0026148c00094e300be16ac4de85b10bca05ac0e795710d860a840c08a0480bf14dcab04039800e02345ee83bf0772004c49b85c11ee6148c6398b708017001c009800b077e051401c89371ee62e8c295902a8073002c3588000801f0234009968b293e17c2005c00f001609ac04681c50d62001c306869b0bee10e42a18ff51cda0e4c5f281a7078e58440df85e515a61e8a007c08d038a182c0058007001e02340e2800b04d61ac400380130766051401c82a1053a0a4c349868d274e16745698e85037e3814a3087b480730ecc04681c500160d5c13586b100ed003e9d395612ae60c5a005c393011a0714003946b0a6e002c2ac896713ce05240d381768017001c04681c510fe2e5c226800b000e003c2df85c310fe02346a485e50d260b6c19283c6801f001c00990b28017069c5f240078016004c003805f001e16542f7400f800e248c003800f0c1e01c404680ef0186224c10a80e508b2107c04a80390d62054400580130c0219dc1c98073021a044432787f10f3a05942468e711cee1ffc72e416588c2287c2358c3b02b63dba088c61d08ce18148378e6302f2287a086c131091a398c30e8d908187001c007860f00be030c077c9231459030e0038071001e085404680e501de293c0038071001e08540098151011a039402f8095007204c424695eb0186187430c811102e63aea077c039000e017c077846714fa030e0038071001e085402f812b011a11640a8801303024fc41c986bb018621d2077c00700e2003c10a812b011a11640a88013143e06049f883930d760f2c061c3b91246057a04ac039001e08540468071000e0544009805f01863e94072849b012a043450f40e5a74e05b4ac086a706d5025624d8a56807300e4003805f1e5e38d202fc08d00bd00e6003808d0072017ea5c8595145d00e600580130bde001c491800f042a023400580130be224642958523000e054479780c31f4a558402f8071274e00e435d86a10726116420f80030c1e224c2eb816d02be21141dc83a307520edc0f4820706f6))) (q (ReplayFast.packedGroup 6 0xdda039c4f900e504ee109813b02ae561c3e587950e721de42038403235e20841a641578b02358c21f86d482a307cc0a8405f80be277a0a9c53f02cd048e216883c824318fc2f040b181ba02c2072c0270929030e3178a6a816f1aac86540b181be0fea04fc259025622ac155409d84d2026618c81c4812b1654ac1408d82ea45b203bc5eb070501c644b817521c6124c866406ba1ce4b2c7b2902f2626059490c405b806a1faa01bc4792d9e17dc30640358eee1f24ae8400b8d4a1afcb1287c708521522003c5c11ee6002c03596310d523bf46f98b7b166a19a42b583c9000e00d403883ad006e016c29b872b2a9a559c0918623026207f421d84d501c224dc1d3820902022be403b8f87081d01de1c983c700ee05043258ed912b204cc3248c1480ef0e4c1e380771db203cc0998a0280ef1ae4b1c880f0fca180c635403780d601c435480b1000e00da038c035000e01ac2e08b7b10fa01c434f80c280e300d403586a91ee60ee443e8b7b0016170403880770fda135c82c407780e201ac43e86a9092d01c603585c1000e2decaa6859c806b17043b5839300d62dec77e8035041a01dc04683ad02920534024853700e243fa046c077006a001c0358b7b10fa01c429b859c80ef00d42e0876b072601ac354800b2a9a16bc0a6819f033101c61c9806b1dfa19a42e08b350d52002c7b995ef03fa2be481b955b01c900d601a805b800e01ac01bc59d16f500d62e0806b1dfa19a46ab8f7328d200d481b8c37036604c42a1878701fe04145bd85eb00ee038c1ad800707262cd43548617001614dcaa68553223a048447b938d0f060de471b8e251ad60a3479482e90102079413e881b0e9a13dc37c8f2101324a3a01ac3930b8201ac49b887d2a2a1cac0a64007924601ac6f98f730d522dec0038a25075a343c77e866900b60384080900f0b822cd44bf820900ee29642b5800b00e2594c1c980350a86342435086372b1a16a414982e3011a228c6fc8a8f081e00dc5c584c9122639ca01ac06b00161704b188efd14b23dcc6f9866900b6038403b80070d52289459a897f201e04041d68d0f00e231bc7c783932d0a52f407185d7098a0edc58082bd02620fe43cf94e92b6a00d475b8025012a27544938361109219244b24095904e228c6fc840f013a1bdc39387970fa202542d4809f03de16e40ab8563032a418204fd047093e397204ac75b006e16ec27a81ef2085001e0358df30b823bf4334805b1ee624dc81b8d090a862cd4354800b2ca6001c65c819f03320d9c1b6856f0c6d001e035805b1ee63bf43348937206e37cc2e08d09166a0e9c003408da89a0d8203bc107021624da02dc06b14b23bf42e08b350d5258c40058f73019219cc49a81fd2bde16bc34d869f1ee2232403b891b05b60f141e082d50d0a05347b696530546016a03bc5c100d658c43398935166a07f42d78f712bde1884064800b011a139c03b408d80d6032433989350b8258c459a81fd0b5e232445e81311ee257bc29f84c50862080431081dd14b2002c2eb8095016e06cc1e283c327d6053cad48035011a13e40a98a21115e06bc04f8f97091a38f20d7c6fb0dee1bbc3e885b90b7611948a68e8f2a4e44c20a9c8290dca02ec04f86f70e4e540c755847f1d5902ee727847f1ca10236493808d0fa61ca437c809f1f6a540c7cf408d908216e42dd8e0108ca02344149160816f002c03585c1166a296431081fd2bde16bc33989352c623dc43a28095923e01deb298bd107260a4c0dc80b680d73dcc2e0806b126e02ec0a980950d46349440481af0d1214ac46581fd00ed06be2e0809500d624dc05d8b2282f305e45708b2082f318fc3218b2482cb06ec426409580d624dc04a8fbf0b821674aa6823d2acd030e06185aa82a701ac49b80bb00163dcc2e084cf17463f7436983930d2e16acaf7845f03fa0e840b28fab06123c5c82741118c8604c2086c77f160d03062dd85b908ca13ec9a440bb8b8213f42818cbe812b02ec03589370b8203046a1851f021a1a5caf780950da607f41d38152812b01ac49b80c10b82350c28f810d0d2e16ac11e8b2307263efc7b987ed017621640059523012a0c2c2ce83a100220a92086ca1d0cde3f72060c0bb00d624dc0868fdd0a060304684410d926e170434b85ab072603964b3949e818301ac2e086d1143a3f740fe89b70cdd02ee05d8697039e57ba05dc06b126e3f742818a1d0b821b4405d81fd136e34ea05dc06b126e3f742818a1d0b8234ec03bc5c11a863422035cf730b8201ac03b822b038e57bc2d78697143a168451240778b8201ac3b5800b017601dc57e87230d2e15ca03bc06b072617043b589ed0b8201dc34b85ab08be01ac05d807107261dac4fd800b0bd6039203bc06b0726002c50e8fdd09960534726866e80e329643a2406b80ee01ac4278ba30d563dcc0608a2500e21672060c06b0177355c0058231020e1704a348e591f9e30da05bc2e3078d01de491806b9ee6170403580bb00ee416c52c87f51cfa349467585eb0322257c098810113dd01de00580bb028a17041c98ddf00ee07dc0868fdd016e1a5c2d5812f08be0fc418483a101823892086c07703ee0e4c00580bb1ee6198c186904112be040449440b783ee0e4c00581450b823f7434b85ab2bde04bc22f94132b1a19ecadf83f101be0e841188151078a) (q (ReplayFast.packedGroup 6 0x34f41378a37041200b40e7814f0e564eaa042c0ed01ce3f32041c5e50a4a1f5418c80818b3a01fe22786150c1a1df468180111ff501d64ce807512ee001c4b6407580ea09ac041807f072603cc91788a7078a223ca9b957f2a6901fe4ce88fb130201fc407875f0106020404280b5059e0edc45340b5932e01d404183fd028a1aac13580012afe0ee444781cd12ed02ce8fe805e810724541d988fa80ff1b6c03ac0b500ea20fc1c988b100fe02cc05a8075107e0e4c458808100fe04cc04181c2816b218463e807f010602041078133037a02ce39a877311e102860998df480ff223c03f83b9120101fe03a80d500fd021e09b8d6480ff0ee448283c5036602cc05c80b500fe020c04283930d46021cb3c80f1014234942678809211602f48cd80f90cf6095c0c8917510561fec26191990a6e176c2dd8d6501e6255c3eb8873043d03e61f7807f01c20d6c0418085017a464480780f901fa0dbc1b68dce814303c40439679078a1a8c0418085022607449e0919303d60e4c12b8083010a02f403f81f70b965a2c0eb80a122ea0384180918f07fe24520fbd6a31eea4e2a0f5c39923210746041808501e20f140438113017a1fec8cc86cb233a0814b3c86a300fe173c0e88439014203840fb82ff2836463a0e8c4370106021435081d106ce46420e8c0850106467465b918917c2262c22f861f2329044e351908a81e31a8c1e2908b010e07444a98081010a349440481fd07e20e647f34087878a1a8c0418087010a03c4845919681e30f140e886a3010e0204042908b1fd903561dc88f3000e241203ac0750766241203ad3db07662402036c39301e601b4474858280db05140a0922f18f900961d9802480cb311c098406180323a8a012c8fd065e1a34030832f00ea197c3308693020a0384ac4806100ea4ddcb1283bd01e2019419783fd004a0a5442c964500da09ac089841d077e07f410d407580c20ef4032832f055e0ab414188fd0e1e5594349862b0c4a01d420e8e0303ea044c06a96f11215044e114859e80eb25444bf93f100ea0efc4b388570a9e25ea030c1130f4e062403080d12ac9018608980610f4d06261de832f1c4e24f2089c3bd01e2019419782b32c8a062408995bb13ba032c06681050d8e5042089d645077a03c4032832f07fa07ac153802500da09ac6ea863f18ed01b6958900b2526588c3cc87650df248e40368bbf12d61d245a48b85098a06cc09984412172044c96d41899bbe09acb118b6680db48e44b58749036601b2032c32f0cee248cb0a86c327b60ef42b587a701e201bc1779645001a0884122815b228a44bc89e91291f260b9c032827d0c3a11a4712818912860a54105911084fb0b245e04245991e0bbc0788ba92c8a588c13b86190c3a397c71297030616424403e422185de30b4615964501e230f45ae846704ed03c62ec80f0800b088483991eb23de3ef48bb800523d107b6487832081db03b437641858bc61f9c301417b85520da41574171a86a156208dcd9302f60612012c2990d264ddc08d80250776105c1df868d081a0c2c28181ed0202252415a967f0ab605c20f6c55500c205c60a68003109642e208dc02507fa0efc349868d020a0c2c28183b3077a0e5446d86e12a020384045800303da4ac4805875725250096012829b07260a54ac183bf042e046c0b8828f04fa0c2cab28245009a185446e881c848b032c03e417182360ef41d988db077e1b84012829905360a54ac1801d005a091403e80c90202230c41781710faa249c76082211345046e1418025042e09f41de83b311b60a6414d8393052a046a13ec55b009a423a08dc8ab077a0efc370958311ba0d841de95831e05009614c829b0726012408d9435083a09f41df885702ca05842a893771c8a0094345427d85320a6ca1a841d023601241c982952b060efc1d983bd10ae05940b09645276a15449bb8e45004a17cc455827d27063f5213ed5830aee19e45e485831779046e1c98049023656da0c4c15b031215fc1b242758ab601240b24273921223ba136c0cb28c5061674c8185221109962c78519149904d64d38135157604dc55242518cb25b3c247424788ce15f4432915d2866434a11dc47508ee00c47d1422f9d2a3d8c2b18f4e845b28cc23840c192be2282010c22d076e0f141de8235044614dc2b980210782179c395811909960044a6a800710fe16544ee85eb190a03046f5422d878a0ef411a83b717d900861e283bd18ba132c11a83b707820084111887f0e56170c81285e7201e0b8cab582c3005a27b2111c3b71931087631f8130823f0b8c18182a880433b0c01081071635030610e8c57078a105c26584710d6202ac0a08c5d013a0edc2eb825904c2099ca5f82a1053a0a4c74f8e31206a3f3c229855700ee038c2f384e1130620ac0039007023e19c459d936f02620944254879f03e213ec17c80c1130e4e6a10ec3c5013a0edc1e0833719310826b58946e840f35e40038d5e8403171c83f8af283ef410407086cf05fe1a3a0f9c301068907a63398aca83bb07740f441ef8d4642520f4c9a31386084c4e741dd9f662af454641d980b20d4a0e9c2e103b20b420a8c1510392132a0dfc3150ee906e6b3c84bc835f2f741e3419982821ad20cac04b13fe0994227805f1ff658ec49741678732074a0b2c9c10ab5055e35286bb1562) (ReplayFast.packedGroup 6 0x410b80db02ee204c1d981f71bde068c19281eb005a1a34b7f86930c16199408287b10e5d036e10483d704120f841ee800101b6085c387820b06661a4c08283dd08121e9a105c0e1208202c4345420980ea000422786d107b25842100c44d0d3614ec30783b311fa2f920fbd4eb08161d020f5c44f089a05dc88e8813024a59346f74075877e44cc1d995670a6e44948fe87112af600040e0859f0d2a4f62031c063090213dc2108f0b118a090c03a41e3a4d635c477b40db81b6037c1ef86652c1d075e61085171bad074e0a086b118e9074614490c2837f382c63e81410a6a071207ac1e309de03d41e9878502e906f60a0943680eb01d49ff417580ea1c2a0a7c50f0d961cc208acc71193d03e696d86e725c50226044806a81e3077403689b0804f1a8c0788393037e04c407c81890d7e0a8c1918331124633ac08a8d25099e074c1f8868920820ee40458019004e02240a48231036a221208ac13101e203e40df818919d61a8c1c982230c021af435f82a30662248c08a8595012618cc25783f90b6e34f44b781bd029e3b941dc8c970c7e07440eb414f8c020e6caf081750772253c0ed41158d4603c430081bf02621afc35e82a3029e179408a89e28313585414b8188837f0e4c0798223175a04c49b886a30d7a06fc0788da92c6219744838690837f03c40988393037e248c0e98d250b8e07ac31f8c05189a298464b8d7f1b360ee42bc8b0c83d703c40df8da90262088c07881bf1246075c1c981d083af27345aa82551739074e07881bf044604c41c983eb192e18fc5d681d19d6603ca0e1d1b3257a24448ab8bf524d506fe4cf9630837b06f4108820f19a506f6506821314b906460fe81ff1a49062635190f682eb2bfc5868b0902422ba20b1c52f2df61fd20a7d6951b61045644585251f763f3c1008760822723e43ac410d841e2bfa076cdb101da29941c98c092c6616546c188731ac103b64918c511b620e4c5328c0901e2369435181311b3e163c07c8cd90b0a177c6b0877106920d1c6c18cdb025609640ad816301d903e69ed8db081e303c46af8c7d0262110c7d38a6281e303e407883b713f903c663e80f9026203c43248db1139a04340df8a0c821b0ecc4fe40f998fa36c4b29839f01f20e6408680f1026219246d886a3022a35f466780e9029e044c0ba90690792542208ac13101f236c41cc80f10c920454b19814f02b6313a0a7c1310a3236c43518cdb22da0e0c1c39109077208445344115826203e408a839919a631240ad8a8b16120ee464f41158afa163c6be410d873203e46d880f1026219241cf810d03d23e3c0898e211c2e056c62482191869044e6d886a30d7a04c46be8ccf0a320864a449215062a0e1c1db8b9c821b0e7c07c813101e219246d88f8f1d32044c0ad8d7d021a333a089cc49186a043628c82191ec20e0c76840f9a0c636c2078c0e90b2a059c0748a651b06165462883931812367c2bc8b110772326a076c52d10663852074d6331b61039e1ca818881af0b24166922881ab3bdc7a9861f1ed502f6a2b834c816b1a9c1f3946907ca5aca055c5011a71020e157817b06e9015600386ab28d239546ab888b12c6038200bc007027100461aa814d0542182c0b0844f0aa6004402a814902325414030896702565bc400b852d0526020c35481310cb218a4a6f87051b61020e227852d0103094409840178c16113c1349383054238c42b3829d0526005c35486ab04fe02ac3468417081205dc1fe86c51a2e3f2413580d7021a377c6888467045e49cc12340179c62159c9c18081223602ac1fe84092aca5844281940f002e345a040c567270609fc357839506e208d405a80179f9209ac3fb401181020d540a6816100c201547188555002e0042040c355029a0004150844f0aa6020400bc35500aa17d40a6896700024b8414981492de21aa404194d90c6a140c00b853081070d540a692e112ce0a8402a81490bea5bc4354808304d604640bb816100c2446c05583b318ee130471883bd0ace02f479f80d51bc634fa06ac7f71a8902f620b85f28107020c008835501063cfcb12408386aa0534150816100c20154718950502920d3c4b389c122ca182cb7880bd24aa1aa40558083077a2554204841505263f6408d87b529be04c407496e701ad02f61aa814d22ca0a840008081aa0a096404040b582361ed40288131022a122c78d8e8c810304ac05a826b2afe020205acddf0262379c3218a850236020c1ca84cb0f120942041c417015500461aa800104b204ac2b58131137e377c00886431bcd0046095825906aa00442b58f3f029a01540a4811912ce05dc13489bf04fe0a84000813107f217942889505069e0a4c04183c70c1a102434a86d11bd5020e1d9860d01561a541c79469079236cc5e596ab19ed020671480f280230d540a6806102c2015471882a125c2234422780111c3e04c2008c3550bca0204041814d13fe058479f80110a9e4b8431e82e12755020e04085e501060d5402a83bf078a02ac13786ad00fe17d4b7895a8810700c41258933119902061aa88590526020c14e85e50bd6149c28f85d703a6020416283bd076e09a41e282d7015634f40a6801121de541423b835b016a02e60398130816b02d477b918d224615940db8fe2816b1c84785928d0ff244b2040c3550a4e074c02a85e50102))))) (q (q (q (ReplayFast.packedGroup 6 0x248c0058f2f0d1602f414e86150f1e154c0b780b4817b00dc198800100fe16640ea807d017a1afa05ac0b50261039e01b832f066201fc00580e7053a1afc34a80db00025bbc2cc8931038214ba073c0db0016000430a96ef0b3224c4227852e800b00dc005807f06620cbc0008005046a18cc1dc9106817b055c098407f91a655c2002c005006e0cbc49180db2a6207f406783f30646108c77c8461066257e41c98eb5000202f40ea886b1c6240cc019807d026204a42a9807f21b20fe206dceb50002039cb1940059d6a57e401b8005053a37dc44f869d0c2a55c41518d2508c20c8c491800b051e0cbc00085990aa6113ca7c954d220e0ec4a098131016a246c2308a671b56126c2468158816b02d453340d182b236aa002c0010d8600142cc40ad841a2922002c0370d7e1a54307829f0c1a08543618d2508c2248c0058331065e3ad40008553038202b4a7c81e727e207ec0b785692d3e0ddc18e8004817b00042cc4037817a1a4c346850329ba589401b40bd8d2603448fe949f017a03440478693000213542cc95f907263ad40ea8e3100fe1562068c70d01b635a430680bd0d1a3ad4000859900220344b818a0f125e5bfa06dc0bd0d261a342818eb50002036c1bf867501cf00442cc40db817a00042278598817b1a3400094b90d7a58cc34b9703017a5bfc4688574817b248c34694b92c661e3c0b780012e06560c11c86c32ae21a4c15086bd0d2a183411e83930d2e0964b7f88d10b56036c1dc8c8b194232545028c0d220a02f206dc14d0302299a06cd4f92a9902ee509861b0c3249ba059c0631af6019a055c0ab03fe39d204ec68d0d9e051c3664025873e009203ace470ae101ae07b84ed02e9004e04e801280cf018c07090410d1a0bfc367404392460004008859b008623f4355806707de1414101806b14120a5c96c889e80d7019c1f785050406172c064804301ce57e4355908b0726000400881390d265bfc6818a47206a43ec30a860f087651c443c8fd5025601ac5428b79176e2d242c28b9880d709ac4b98b9280cf1aac031804301ce004400081391caa0e4c3b080e10d1a1a4c8a48427281e03fc082956100ce1a740bd833d0c1a085403582f52b523a72035c0d90b56053c2d881cf03f60604542826b00d5019e0088e550d56018c3b091492ac20384349810501fe0004021908b02721a842fb8075274e019a03acbe5038a4042033c56d0261010e008800102723954355867707260ee41d980b3002a51a41f3833907ca58fc8209399009657e41989561057a1a4c35085b101fe17dc0d38be5038a3f540988ba716f22edc5a48b9902762a82009c1452afe00040e980118086004c0ca8011000221aca7580670a6e16c42cf8537072655ec126855700ea3ae2033c0430d26065400096ff020a1a3433280db07b21b44033860f0bf2428c39740678002010c349819507b25bfc08280c9018a036c435801300220754afc8e3100ce1a8430581310137167c2b64067a06a40cc57c404380ce010c0ca800101b6018c86c868b0cba004c098859f1106040ca7a4067832a036c43583b900ce050c09f81cf02ee23d4824860f125a1832033c0bb032a026c03381da81370b7407e95e10c29019e00080db032a004c031886b097a010c1dc81272d75010e1c98011032a004c43580db00c612f407780430a6e16c4ab38075078e0ea422a95ed21e9010e0ca80db00c6004c43584710176010c1c980ef026219dc0ca886b01b6018c25e800121b23e2c04d868b28be094c1bb81ad053e281c03386150bf24ee44818d8081370714135829f06ee4b8c97790b9201656f497584eb1f0a132404d40ef90fe26640e2957f2a86230205dc00101b6018c00880c110fe1c0c55740438026010a031c6630e6611b2021c0010b3e25d2009c0db0022000435e80130086183c30a855319f234c4473866300c61d840c889ea816b07b424d85b7093e12140b48e6e80c7036c35e80130002004402186150aa633e469886630c1e17e44358195163211543c883b92dfe1a4c06481052d66428c0f7404381b61af44359653032a0044000804308aa154c1ac8cf9053a264c5f28d310d260e240928f98808700043068a0f018a0a74b7f40138002036c35e8011046a425c6759653032a0e4c1e396cb00861154ad38f3f2ada57b46fb80630c1e02d414b82a30026336c19881630d1603bc24d81310176022c0da882c817702ec82440ef8006268405dc903208102d6307845500025bfc34980c5020a412470780b50e5d018e22a886b00020d6414e891d2065010e06d839300220f1cb6580010d7a21ac84b8ceb2ca6065458c860d0c2a368c34d8a5124e251bc40f80ef05420a749d19321021e240cb7f869302ee241c07181a3026208d403981dd03ca02ec0f18043258a4a8c16490228087070c24080630086396a05dc0bb09ee123423f8eed1dfe187446a40bb835e07ac16480bb093240520f5d2b709323c4a0d7cf0109324a5a0d1c2350262210403981dd03464a8481082c92585068e246847f1e89065600883930efa06541e340db8022036c35186ab044d036e34a886b0c1e18340e08011072621fc5f280759c1e06ba008c075089e036c34a80110c1e000414f82bf140d004606d80750d2a183c35586a30d521a5c1df80010f4e0044b5d40db80ea080422783bf089a) (ReplayFast.packedGroup 6 0xecc0058cb082d3009c1c540f586b605040cc881510320fd43ca868326ca37f4b2e82f901e905760358ca482b301ac6d341578a6e004a0aac17d0d4101ae03583b7192218240cc880f0f8604c4411857b193231f43f28141190e580c0958680829f01a47bb4147893628020a1c4b5002503662d5801280d701ac1d980d881e31cac009406b80d6036630080d880db170c009406b828618240cc88190f2a205c3ef814106b6180403683b901e22a744ea8b77114a2ecc20184070b220d7caaa82eb03e252ac0354143877201c414581410c020e4c0eb413b8096004a09cd3db294d0436016909e81fb04e407e849108f6408c92382cd258903f607e810d090a4064166923e827304e409d847f257248f4166901682774b2492482cd205104e680e92bf059a4902094c129240a485423f91fa825304a4900848523f104a6248847b2415049e75b82a902460d4a086d23b059a405202cc45700b20f5454940ff82f204c207ed2bd090a4ada07bc6a30726248c37840ef949617ca076c369096103a60798de7178a3c1c67940e7aace004a06ac1f503b503460988c4301f2027e27f822c804f0e4c079826b013e009a05dc4d5062d02de2c68854816b49c41a94071800e004a013c0b50289004e68680128047165422788d11d9e156c29d81611215004e5318131004e36bc03885870726009c605859300e244cc5ed820f0d6e20643ca8bd31b6244cc1c98bdb00460edc5a08dfd181200040094071804e0e4c5558b130b2601c4068960280e3009c589826b00e2009c58983930b261adc4078aab016e06fc5858e23152a0edc55f4071804e0e4c038827f15fe2c4c5868645107102de1c98aab013e02ea038c02716260e4c2c98aab01a2555c578402781d2008c03880b70b2a03541078af110e6009a06ac02300e202dc2ca8027226621cc66640b7a26604346674071804e008c2ca80d1072605342b59133016e3544ad8871f030e062c0aa806f0a9610ec24c9081295a01c205bd1330726008c2ca814d004e034405b856b0732035438f818702b621cc62040d581a2599205bd073099652b405b8e69296e4dfc0ae8b62816f01bcae294d5131d009e1c980231556009c05b85950f8205341cc8e08816f58b4013c39317fa15f48998bdb1556083c0118bcf02b602dc2ca8b7f004e0004a5c8c03180a18fc8b840b797de1f04699961c804f0e4c604839317fa2f3c0ad857d0d7a1f3435286431809008e1c9802301aa001401380b71805009e073802301aa00146d880270d4604c45858d9914be163c75f88f081cf44cc06a8023000a02dc66a40d59b5e44cc011814501aa3ad40218db081ab32648998023002636c205dd13301760a2c62540238046326c011913318d2008c1c98bd301aa008c55f82131b6204c428c80e7193a51142f187db0ee223c453140d5993e008e8998393161e008c66980f31b3e29743c58315076e2eaa011c39301e62c3c06a813101da008c53140d5a266035411340e78a32163475740d581aa248c6d740d5a26636b46ce8cd72afe04c40cc88170fbe14649a285e281a304cc09b8af0816f009c6d840138726004c0a283e70a0a58fc35583e50cc6015402e80b70b9e0edc86240b79caa02dc149887680ab1aac1f3850507ca0054b1f8663009601542e740bb86b60512018c62d128e00c423c409fa86e027c9e8402391e224ac13240138176004c1358023017b110c09840bb81aa2bdc00580d1199a359413580bb2afe0732009c0d501a20e4c009889d01e5004e05e8199102e1f7c06a80d10016004c0738d65199a35d457b82131a020adc98c40e78016004c06a80e7165e0e4c06a80e70f9e58244da40e784d60e4c85680f281b706f407940d5817a0f141dc80d501b32da40368ca281ab002c0688199077220541fa8141008632b46368b69193e598c09840d181a20ee41038007161e02f4abf81410726001c1e68c0681a3001c64c40a39be63b546ab80070f0e40dc051914b11d502ee35580bd0176001cb6240bb8d5602ec05ec00b028902ee05d86a30d56319205dc6a31b861a8c63e80bd0176031c57d83b91911031e2bc8a84817b1a8c05d8c7d10e62a1205dc6a31b29023634f885d1eea5c4a01dc08d1ec1005e05d8a14801744cc1df83b30726005c005887f0449002e1c983bf002e04ac00580070d6200ec4cd88dc802f0efc1d98007072602f4001887f0cd6005a05ec3bf017a16d41d9800b000e0e4c01d85831a261adc40788170ee21f7c64f8a0106924f5c55640bdac52002c05ac5830719005e6438c1f2bcd002e135800b0d62005c0038c7480ff12b40e2400b876614dc1c9800b2ad623441df89e680171ac4003859e800b0e4c06d80050002002c418911f265e39d2005c00b00fe1e3cab2407f800a08140ff80dd019e002cafc8eb5000237dc05a878f1a06291c346874f00fe0f1c3be8598816b24c4000852f21b25cba03ac15901a900de03a8f9a800b00dc19783931d6a001405a829d0d7e11bc05e804b160232e41e340bd806e01fc002800101b2166205ac03700fe00140008599095a0362002c0e701b6248c0058f2f000a57e401b8323051e01fc198832f1d6a00042cc81d500fa02d448d80bd286605bc004969e817b299c6d58dcb22c60a7430a8553093603440638944816b00dc198800100fe16640ea807d01b6)) (q (ReplayFast.packedGroup 6 0x2ac9ee86a1020a04c42ff8923085e026a014c3b7003201a41dc80892d962ca419f83b300520fac51888fe805301a45948029013a1a24031801d0dfa01bc1e7936300e2019c6778edf020a04c40188aa7008e01ca044c6a3001d006600c83eb001e3494025c5cb00250066038801901be19941f486d30b9e012c1bf4019876e022400c800f095e001435186bd072601c400982a9218a1662046c1ab26d204949dd408980e20064677810502c6003a00cc3b705660ecc00180c500e20e4c1dc82370032246c00786a30d7a133c049884b02962b7c8404019803200a41c982a904de020e002800e80ff53d42ac8598805700ac009404793621cf425c81dc8057003c35186bd001e1a8c015881300e2020c02393c111fa01fc348816327b219ea03fc3252b41011e034800f0d46023429b807b00560224aa686cb01061994409887f000a16c470683bf03660384514807f016a33ac03883930ec2011a03dd3dd1651011e09882a9008e0414565807b20ba03f44548a79025206c4048835d012e18fc4e98b7504322ec204bd2531fc61eb4911409196ae2d4c5a8812116b5023603885988107003c038808281131a8c1c98257037100ae007800500560234294800f0d4601c4048808920810246698800e811b1a4c007961f0d46204c038876101131af4041d09b0b3101fe68d807f001e0f1429486a3000a01a403886bd0b3214dc84d8e0d016616b203fc00f0d4601a41c98d1b00fe10d4a85407f9a3601c403f800f000a04c40b18457020a377203fc00f0d4600140348393078a14dc84d8e0d087216b4046911c80df01a4afc864080d31974034868c80d748a47e882c9246101a60c4800e80bb144c0984055833a004a013c8890025001e0038dde8023001c4b0400f800e37ac003800f19e60ecc657400f801e0edc02e400f800e003c0138b3100e2370c10983fd072603cc6d780e90256294c0088068801f001c0138b3100e2370c02e806b07ce1e046ef83b7178a010c6ea80551a8e025c0988441001d01ae003839301e631940138b3100e2370c0638d9480d3001c6ea8de71662084cab595670ad610ec0988f870a320612008c007004e2cc4109839301e60ff40088dbd01d101760038cae804f001c1dc8cae801737ac003c177004e01741c9800700d2002c09d83c6804f01bc0b4400780fe002c0358013004e339403580071ba5009e03580691775001e1c58027026201ac05b80f512e2001c4c2406f84b20e4c06d4069871601a40bb817500b901a61c5802700de099c1c9817713fe01a4b0f903504c238c40a0809104d2020c14e82a101120edc17089c709ca13842a98021148617c405186ab0f0e0922051c50702ee0e2c0518eb10baa080c4d640a3826201ac0bb85a7036a2b02034c06f04d202441c58177004e0504041829d1f9e0a4c044839313fe5364293851f0bca0edc034899501da23f431a8787025a074404cc5ad002501a61c580270282020c03581312602066440a87a900d2045a048c089071605dc013814100de09a40418267098a0b1400583930d620244a5685270a4a0b848f8807d05b603442ee8f2b0dbe154c0bf881c8123022403782690716009c0a08177026201ac04884dd19964b8c1bb855316062774b2281f881230e2c013806f072605dc4ff961f1d3e05041348083026201ac98086ad05125bb4051817a81130e2c013814100de09a4098806b26024bcc0378269071604c40bb802700d64c04133826102820d6c1c98293053a0a840489717274650ac044908e812300841c54083826201ac980817700161ac42cf89b1046a4862037c13100d6026498080a500de02ec04889c713660e2c052808300de0264013814102ee002c035807d020217cc4d89218817701bc1c58027028240bcb22839300de05dc1c5808302ca029455183b7013204c4005806b01de13644d8823506fa120c26e947929be58bc0ac40a580de020c1c58177014a0edc26a837d002502961c5817707260592041c38b00de05dc098839308a2093413a86970d3e15b2037c38b076e02640138199102a1ea40a0813100d61ac42b5817d00d201bc22880a50b3e045c272406980d22574b0f8c1912f901be1c58177004e02641db83930d6227fc2cf903500de020c07c831f0652415416a82df0dd2048c05d814509c200844b785f0828b0e2c01381178fda057205dc38b076e009c0bb871d0042054c05d893481f31ac404c806f0b3e0edc154807d2c8a033429381451305020e0bb80991ab2020cb228f0c81070e2c037839302ee052408c81170a9e02646ac80270d62167c0be83b70262002c1548e1f063e1fb474b9007002501be1c580270d62167c1c9817713fe05f426e8099028204c41408285006601bc6ac8117023227e414d836d1d2e387a037c38b004e0a040a7843b02fa15ac04c8199102a1ea40a08177026201ac041806f26fe591414d84a723e2402c85c81bb1605020e07c839302ee0e2c4ff8027050238c40be80990bfe020a07cc38b02ee009c0be84dd01320504098800b00d61ac41959055052e0ddc97180f905be52b458185531f0a20720bec3b711fa0e2c01386b10b3e026403583b7014632920bdc3c902ee002c035898882f332e4009417780fe01ac56641758726096406d8026828b01ac0038ca480ff0e4c005838b028a01fc12c80da8017) (q (ReplayFast.packedGroup 6 0x4eea7a80e68263003c1de93d90d2a1a5c436839f072e0efc1dd85590c1a058417d82fc8257003c1cf83bf012a04ac007965304e204b62d180f08257003c1df80951a964f6434b886d073e0e5c0b888ba8253598429640db81b603ac7408a111e79036e0948f4701b63d4a094c51b01a24c7a048c0910149049662b872d0cda4f74a4c4123821a3c82090c121021b03b408692e282433cac790800101d9045e1db83b903b9043eb0a800e821b03ac96e4097838e08d2002c00f000a14b2010c097001e0f042ca80210be617bc13990bb001e055c05288d10eaa155204bc00f0782165401085ef04e6025a047c00510d21012045c08b011d04269c680ff82ae036207ecdef0149030e2ac8155027e1e940618ee681db03b44f98a111e4903b60768f2a81f3026478f80d125a5026606d851b1e4101b6036809881eb0294b458098807745b469e90e3007605cca5b921481df30847598bc681c31b34368865707921002047c08f0149025e0ab80f1014a155404b95f081af0244009400b8016003a06ad0431cba03448234047808e0fda005c3bf001502ee06b91e7105244f2005c09510da0e7c1c9800b029a02a685c80a9215e5b3c85889f3142239a49bb90b481533a0406290b50dfe42c2005c393077e002c03887b880eb180c3d580e0802f005c902921513e63b2a00bc01701a2284476840179d8e03ac905401183da126c0758a1103c1002e04a800e800f505406582a1019a22ac337863b0d2a0acc22a95f91c62593406480d9000e4eb49ec839912d2174a003d415019a0a84065844f115619bc239829b26ee001c00b800b002100fe89f817323d5000e22685488003000400786a5275a000c002867c8007003c491800f007e01d405480010d4a4ddc00194dd0176037c06680dd0a02140c8c2816f0cda1f74575810d10da066c26d85211aa60f1419a80ee817700fc03a80a90002000c05d869d0bfa19b43ee810d09b603540b78055135903be1dc83f11a4a02d40638b6e81c7275c05589d081ab19b40cb80d515d502ee007803f00ea02a400086a5275a000c31b93dd10da02ec00a823d006d031e37289f3005502ee06380bb0d41031e224852c817700cc6b381252de201dc08684db03b502a6000800f0d4a000c71894dd2d0900fe00780010d4a4eb405485010176153401f8015047a173201fc00f0176153400086a50eaa00fc05240bb801e52e400040a981e2003c00086a5007f4f6400780010d4a4eb40548f09106a53742968449098a3c443aa8c0f00ea000c06c937d116e4cbc06581052c66594c2a981fb014202dc0d4810f007d02de0498cc6807f0e4c47b83c705c60a4c01f40a1936202ac39d403f940239040508e611d923b1c75e8ebb007e090c21240a9801e000435293ad002a569c11e80a510760362050c9f32ced01d600780010d4a4eb4228852d2b4e0054b4f932f047a0362005c07100150006000800e806f173406c4001806e001400a807506b600041c99377017e028453d8015182e00546c7801502b602dc6748a8b164e0ee465240a1843a364400a8a81183636fc2bc8cab07722cb201bc0010cfa00dc05093d90d463792050c037000219f4054807506b61d541c98f090a22000c6f286a32c66044c2b5854d26ee01ec09380a5078a0edc0c680ff193e28040508bd8815333b410e8ce680eb00dc00080bb00ea19f40548c588177248c05d40bf873e1e9a05dc005002a316c054c21d006e01d462f801518c101d60008166806f00dc33b8001022202ac296844f02ce315201bc6770002000c1ad811101563c24296844f1b6e0e4c60880370a9a36449bb8a730af203fc6e886a302260f1403d8126806f02ac08896331ba100062e8800f1f4a21649d686a72866569c2ca8071072600dc0008525080a01d453d821d150101d60008075015202dc05d83b9195502ee0598e328153364410e8c4480eb01d46c8821d1b1d00de0078fa5275a1a9ca1988590b2a01c42e880371b2231845408075816e056c8ae89f31d2900de00780951c863e949d686a70b2a01c49d78111043a02a403a80368153113c6ed4037901a0874088885900e214c47528ddb006e031c30c89f31ecd00de4d4803680eb17a40848fb701e100dea38943310b201c41c985d70ba2203429880e302163a94b698111000655c4afc8293121601d401b8119017646e4903901f015206dc05f40ed81a24bba074c59d11c61afa070c4a30261036e23d813081af120409840d1890e04c2063c4890261031623f81308183146409840bb894204c205bc57d026102ce23381308157192409840138b5e004a052c5b10025028e2d98012813b0694009409b896e004a04bc5bf0025024e0d380128123067c009408d800a2a9a039c07103d101be038863280d70054591402587260092034d0eb108d019e4f7813080c707fc12740478c020fb2015c06b00563fac1638ff68057035c55b4015802a00ac00cc923001d005604480150d2600641518030803301c400a83b900c61a4c1d98019155e0302018c6bf001d006600a807107660ee4034801902625b3c0184019802a1a4c198806300d236e40238ea70031011e6dc80692851010e2e4801280632b7c2db402980be138200cc6cd0da20fac820401580d201c400c83b700521aac72a8043002a0f9c19c946911fe0ee41f2808d0b4a) (ReplayFast.packedGroup 6 0x5914012c0251b7101a60c4819b00cb52942cc817d0aa6153422881c302f20492023ca0106c6320201ec00d017e00f4038806903aa064201ec17d007a069c0ef8d0303c100f600680bf072617d4041817d02ca066c1dc86f117fd00c6333850b032500be0bd81cd033e2a6a006c019001900969c68012801b00340b780dd02da00bc17b9699282620ac00682f72d32028a00ec0c100ba05ca006c10f004a00c41348083001a0074023807d00ca09b401e407d804a00c41348083047611dc0a082ac80cb03b47158099021a07ca023c01d030a00342cc8025006209a404180cb019a22ec23b801b1c56048407c401d830a00342cc8031004a025404195bb2c8a0414942801c806300943078695006100f600d88ba804b025401240278196073a012c0251bae08747174025812a00940878a80804b0094087800d012a31846c88dc504320e4c60d818502b615e42cc90fd19562cb40988026804b05ec012809502c50096709809502b10076296812d1c55006e0858170801b00741c98185029e00340a680710f7202a2006c00d00e20ee4502400d830a003400d80250bd617941c981790159006e00e8185001a06cc0a783930036021c0188695078a183401e93f12d2e22fc17e403d830a01f4032814f007a1494023407da5b64b4c4f98f1e807b175c03e81391e5600f405d40878dfe50a42f8407d80e222640f392d2803700340c285eb1c56007401880db0d2e07c2006c185003a0bbcb22814f00e2006ca0a80cb02060f141dc8b6f220e09dc00682ba80370ee400d401d830a053c074401b830a053c038801b053e4154074801f08ea021c88380a125a5006e03896450036041403e95bb078a007200dc1852c8a053c1c9801b2cf64a7408c811d01eb139407a401bac8a139400d401d803a07d200dd64503b62774b2282b303b64dfc115801d0036007c0fb8b1d060656220fbc0712c8a07d65b782c10eb9076e03885f103b62b142638c80804b06140a780e9004907ce96994151e4107c69c6942901b106a60d480dd00d503be0778a7a801b00343d9412d825a3712006c2630019045e0be9684817b142c34f8d0e8143322c05e8ca48017002c08b408d80160282007c08d001d03de07b800e83df07cc00740238046003a0f5c00b0e79044e089800e83d3002c1ed41e5801652b20f1c00b21d501ce0058073001d07862a4800e80ef002c03b4151801605420eec00b03b9077e517800e83af003c005853880df003c005806e83ab1ef400741d3801625a40074069801601a400741d1801619ea035c06b001d073e0059084839b002c32341c58016147400741c3801633e20e0c00b1c3506fe0058e88837b33ac00741bb80162b7a0dcc00b136106de7c7800e836b002c26541b180164dea0d7c00b0e7506b63e3800e8357002c62e41a980162be20d3d3ad001d06960058ad68347002c609419f8016282a0cec00b2da5066e00596ee83335a9c0074197acf2003a0cad5a7001d064e267800e83233494007418dac66003a0c5d3c1001d0626a5c800e830f002c1e341858d86003a0c0c6bd001d05fe353800e82fb1a94007417b801633420bbc00b199905d60058cc482e7002c664417180160cd20b4c00b07e1059e005823082cb002c11a41638016285a0aec00b19c105660058c38829f1654007414b8016309a0a4d27d242a45b4743930e828b0104166874d287e1b8c3b3825f01561d2a0a0c00b180104c60058ee0812f002c04b412d818234ba095c0dd019a037c280813082135384084408f811e003a091cfa5001d038e9c684710866036205fc399001d02c600786a301625a9a04ad653001d021e0078f8d0d7d003649d86068017003c00695830016166203ac08701e50036007839f0019000e001800e807f0004629849a801b04ac00683bf181e591401f400d877a043c007812b2b0600349bb80010aa60efc04a83fd00ea314c2968f09031e272405495bd1e5647c48a28f8505b101d60078923017d00fe007812b2c2a009607696cf02450036007812d001a248c007886d025600944eb8015065e1a4405f97032829009600783bf077602540128b5f174a2ed45a38579153d0036007812d2b0604ac43696cf0aa60efc1dd80950cee052c03a93d9089e1a8c0a089db25ba02a407694b7001a00fa03ac00f0cee04ac21d9583012a15ac0a289d313a2272c4e780e30166030403a4145801e560c0958553077e0eec04a81530156053c0a286a319b603cc5cf8b5702922a5a0a9cbaf16862d6454c85791741053e0558145177104b600783970259052e1cb800e825b003c43695830256154c1df83bb012a04b401293d90d4602a40a580f302662c7c06092ef02222cb20a5cc2502662cda0a4c15b27e9051606092ee825b5844007812b025a113c1dd80f310da10ec00781392ca6064c53d4139827229dc10e8a7e827302ac511412d801e560c1df8095028a4e5c09c800f025652dc1df80951a9621b409688ba817f003c43680be828b003cac183bf025621b4b678553012a0524b08814482934f6c0074145943226ec0f390d1203a06ec9024141828a050450c414580ba14545da414196a22cf45c48b870af22a4209fc1df001d04c682780fe8257003c1df83bb072e0e7c43693d92ca61a5c34a83bd025604c420e83b30c1a156440182fb02c23d02098c32d0262)))) (q (q (ReplayFast.packedGroup 6 0x1354002962a8067055c11e8558805f00ac013806b004e03fc22f8013002e00740d2402b804e03fc22f801d002604ac0cb802a804f007400980270a1604ac021802a804f055c01780a5004e447c2e9803308be14bcaf88db88067117c00383b5003a004c04d805f1e1200ae0d28016804f055c01780a508be001c1db801d0026005400c818d05ee009c015844f037602e2015c1570112006403d801d0116004c015402f800e0edc00e81570116024c04e83a70e2a174c00c818b00c6022400a818d0306009c58080b5055204fc40881be804f50a40098f39002e36e401781af03d6154c01380b30222286499e402b816a0aa409f80258376005a00ec3b9000d004e00383b902ae004c2aa80250aad004e0a78164800f32c40448393003200cc00986f1000e595401580031c31001e00e8393030e32c400c80130066005404489a904d2578c73681a90d362ca4003808b00963e0a00ec01319620054038877d003a045401c401d996201c464f801d002632c400c8015078a1df40c6856b011200fc63f80c100aa27d45a88219062a37f407085450f250156500815b18f500fe00e8cb1003200541e2803f186228040ad8c92807f01740c6856b007e28040ad8c90807f280400c82192aaa1f8cb578b4c803b00640a58cb100e20054009877d003a00e40bd815b1401007600e81750a2a057201cc01319620e4c00c801500e201940448cdb00661bc48ad916d018a27cc8a880071d2500ce00c80df01ba05a40cc40138726004c07940278022000424d4013807e32c41c980190112057c036804d08b6009c009801500e2336c0c6964500760acc82a941500d2014c2a6855303a25a1401c8305006626b4171805500ce0234500806f06c22b6c4578fe902660d7455c406f82a602ac5b5406d99620064044803f004e004c66d818d0aa601b4000814680db32c400c808919b6009c034803f031a154c009806e807f009c6588019011200fc0ab80e7038a202c31296f0807f32c40388015007e009c1c9801900d236e429687a1002602e404480392d8605540dd4069996200c407b403f804e32c400c801500e2022402396450076014cb61830500ce00fc058853280cf0b8c4938b68807f32c404480270726006402996c3060a0acc01c81550076591402380130c2e00540388067011a3a048e78fc723be470c01f91d680cf32c404483930032009c0298039056600ecb2280470026185c00a807102aa0c1404691cb23a646fc8ed8fc1007f4f7c1738241028900e634e8f752931009e01f80271962005403880670a5a00640db81bd0726022401c815f032a116c03d8eb7009a07bc1e281b102e200440e88139143205247b040679962006400a808900ce0f140ca845100da0d4c03d82a903de07040e7403f996200640c681b7037a0054038806900ce154c0368073007e2802039c16500df0044500406d9962006400a8089282a032c06481ce80cf32c40de8067046636e2034ccb1031a01a42a9802680d332c400c83930112055c073807b02be0e6c22d8aa701fa3adc1a181ef0d4222e40e94027996206f40338db9031a006400a8071011206a40ab804b004e01fa033ccb10032005403880b104da19bc0e940658efa0012004c0090009007e0ab938d01fe142c9c685cc8023004400f81ec801b053c2f94007800e003202cc1ad0019015ea37800c80a70a6c00640478546003201ec297001900ee150800c80570a4c006402580ae0e4c0129435002603c40d18080804b071c98e401f803e28440758e6e803f009473c4013801a02fc0c480130356059403881e502fa069c01e801f08ae587c1ea94b7036a179c0718117069600ec0338bff0056014c336402b80b200aa01dc00d02fa06240098165034e00f400f8457036a179c071807103560a5c08386350c6e059c338869b0bf601e43b4402b801a01c405f839300560edc08f402b829a0af43dc8361111a0352012c0d121ad007e006817d0312004c0b281e5036a179c07181ab1b720a6c080863702ce3b0c34d806c802700340c4817d004a01c42f5803b0056029c68d80132c8a0a6c15182a126fe0b8c00f850d0d36011c9c68f150c69011e2f380d8802700340c480250bce17ac01d80bf069636e49c68013038e07246dc938d00e2035c023402b831200942f3802b0396004a023c4df008d00ae006802500e20ee401d81890bd605f40d3803d271a045c6dc87012c8a0a8c15080a100e200ac5378a11253248f495c82c716dd00ae0158b6e80770f14392800d02fa00940d3803d08ae06241c985eb0bce02fc0e5803b0772271c27080df050e057c31b869b105500ee006817d004a069c01e87b3017e06242f584572c3e40341c983d507720d0c0a18b3e804b06240be8599007607a4032806900fa01bc04b9435004901be0eb855880d3066c09880731b7203dc9c680bd012101960c4803b0b32066caf8854d0396029201dc1890b32066c0f1803b002a529403293d51d8603c2032c189033600ec00a8064807700340c483b9017e52bc2cc819b072600f40be807700d201cc03783c5211603dc07d8107022e36e4a9f8553010e00ec4ea8095818e249a01dc00d0b32154c05f94af104e2dac0068077017e52bc1c980c1007602ac5b2408794da209c5d9406983120ee42cc819b03c605f433880690f42055c061407d82a2) (q (ReplayFast.packedGroup 5 0x3b8a005c157001a000c2ac800502fa4b8400383b7131a06041c9801d13fe0024a6a80d3019a050481994150c4e049a001c157001a15640848007076e000c0ab800502fa016405a400382ae00342ac800b00060012005c157001a15640048001003a00140be81a70026001c1cd813d02d6006c00b8011037231f4046800b14320974924401b800a05f40ab804d0d82001402984b0801300140be80010012006c0418157001a15641cd816b002a00741c981a700261a4c34580470cbe08b42e995f100223d5a00dc01d0726001c4ff802880130004006801d02ae001c1db855928e6096a000c007000200140be81a7002a4cbc1c9812f01fd0006006800502fa069c004801d0726004c0ab80070a5a09b426283b713fe26342ac809f03b2006c37e9377000202140c78cc7005a0af404a81dd2102478c8e28fcd23b20114a289590801b0074002817d03020e4c0d3801302ae001c2a9801f263a013c0249271004236e405c800d004600bc997803901fd00be0118013000a05f40c08553003a0e4c00f931d0092008405c8db902ae49c40278061034e001c08982a9076e176404a81dc80470074002839302fa060400f931d0092154c0108db9009e259c0d380072d3e3c2402f84e280430e4c00e8967271a537c07f401f800a0e4c0be8181003a259c2a98157003e2164b2280f4803f00140be818107260074006822d0aa658940038157076e02d40d380131b7202e406d81b9001631f412e88811002007c0948f09011a06bc3b6940b1dc63ea48c3936529ce3f5a00fc00502fa069c00e81810aa6004c1c9800d045a02e400a81a4801b00140be81810aa6001c1db8393003a259c0d380cd29ea0b4400694d90a0613f4520863509c600f4b7f400d800a05f40c08553034e36e4018801e800b001c1dc80050026053c406800d005e0084298810b006500860098005001a053c0ab855526ee0e4c09180610042069c0bf94330002046c038802301dd00ce0098005034e05fc0919433029e00340ab855500024ddc08d8071005e53741c98161101a14c4833819d051e079c028402f800a0e4c0a780132176023a002c0050066011c017403382ae21649bb8558805f00740dd8005007659140178477002600dc01f91c323be48147e38053006500fe002803b2c8a00bc23b801314223f0c8e091dd1efe0104166867f00a6473413c82e9047e56443c6831b273e475426292030ca2483201bc0131c4100ce8e782e9047e051446b402f800a0334015d4150275009eaf88036800b009c07f845f000e03c4049801d00260e4c015802f0066001405c8057009e00e61db812f03ba0eac7788094800b) (ReplayFast.packedGroup 3 0x5a7c0138db880170014006801d02fa0e4c0d38157000e0edc4ff855900be00f4685827b05d9002600080cf001a0074002817d0726055c0038009001627fc4c68559198e40cc34681a10d42039442f400b8012002c002808300060004064801d02fa069c00981572d3e02bc6dc8017001e07640ee96d50129002e1db80068013000c000801d000a05f40d380131e120092001c001019200aa000c0010566001c0ab800d00062634002817d072600744ff85592066331c016801902de02dc4d640018016055c00680030ab200140be92e1000e0edc0ec8009000200740d38013002e06e463e808d03ba0974924924701a2))) (q (ReplayFast.packedGroup 2 0x31f400080030726006409b8005026a0ee461440058002000c09b817700e20e4c03a8089043204cc00c8cdb000a05947088aee800b0ee40008c8680070004001807111c1000e1dc8a008003003400080dd0006535407340038002001c0048003076e0702001c0090006000406e800502fa069c0ab80150016) (q (ReplayFast.packedGroup 1 0xc00096dd1ab900160018005000235e2002c0350691000e0c6856b0006001463e8007000257ec0bb4007800201c4003805b1ac9001e0448fb8800b) (ReplayFast.packedGroup 0 0xc543839300020014079813700061ee41dc8c8a800b31f400296df000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36706 : (runProg 6 (evenMask 217) (s36706,get4 s36706 0) p36706).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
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
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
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
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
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
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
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
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2934 := (m.upC 56 0 [57, 60] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3907 := (m.poolC true [21] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4237 := (m.poolC true [21, 52] [2] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4509 := (m.poolC true [35, 62] [2] 0 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4717 := (m.poolC true [52, 62] [2] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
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
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [60] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 10] [60] 0 0 (by decide))
  have Z5979 := (m.poolC false [3, 18] [60] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 30] [60] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 34] [60] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 51] [60] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 34] [60] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6103 := (m.poolC false [9, 10] [60] 0 0 (by decide))
  have Z6107 := (m.poolC false [9, 12] [60] 0 0 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6115 := (m.poolC false [9, 17] [60] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6143 := (m.poolC false [9, 34] [60] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6175 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6195 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6215 := (m.poolC false [10, 39] [60] 0 0 (by decide))
  have Z6227 := (m.poolC false [10, 51] [60] 0 0 (by decide))
  have Z6267 := (m.poolC false [12, 34] [60] 0 0 (by decide))
  have Z6323 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6331 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6335 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6343 := (m.poolC false [15, 51] [60] 0 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6455 := (m.poolC false [20, 27] [60] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6603 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6647 := (m.poolC false [34, 51] [60] 0 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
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
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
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
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h61 h64 h76 h84 h94 h100 h107 h110 h116 h117 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u57 := Z2931
  have u121 := Z2932
  have u58 := (R u61 (R u57 Z2934 57) 61)
  have u59 := (R u61 (R u57 Z2938 57) 61)
  have u49 := (R u61 (R u57 Z2942 57) 61)
  have u41 := (R u61 (R u57 Z2943 57) 61)
  have u25 := (R u61 (R u57 Z2944 57) 61)
  have u125 := (R u61 Z3124 61)
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u63 := (R u62 (R u61 (R u57 Z3125 57) 61) 62)
  have u53 := (R u62 (R u61 (R u57 Z3129 57) 61) 62)
  have u45 := (R u62 (R u61 (R u57 Z3130 57) 61) 62)
  have u29 := (R u62 (R u61 (R u57 Z3131 57) 61) 62)
  have good : Claims4 f s36706 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3828,(R Z6993 u28 28),(R u1 Z5 1)⟩,⟨(R u71 Z748 71),(R (R (R (R Z4822 u29 29) u53 53) u76 76) u117 117),(R Z7466 u116 116),(R u71 Z748 71)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z5386 u53 53) u107 107) u117 117),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2560,(R u61 Z6103 61),Z2560,Z2560⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4086 u107 107),(R Z7080 u116 116),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z945 84),(R (R Z4897 u63 63) u76 76),Z7627,(R u84 Z945 84)⟩,⟨Z1822,(R (R Z5541 u29 29) u63 63),Z1822,Z1822⟩,⟨(R (R Z2899 u54 54) u64 64),Z6750,(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4415 u29 29),Z7195,(R u71 Z365 71)⟩,⟨(R u71 Z1165 71),(R Z5022 u107 107),Z7772,(R u71 Z1165 71)⟩,⟨(R u71 Z2012 71),(R (R (R Z5668 u53 53) u100 100) u117 117),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3380,Z6822,Z3380,Z3380⟩⟩,⟨⟨Z559,(R (R Z4679 u53 53) u117 117),Z7303,Z559⟩,⟨Z1386,(R (R (R Z5254 u53 53) u100 100) u117 117),Z1386,Z1386⟩,⟨Z2253,(R (R (R (R Z5792 u45 45) u53 53) u107 107) u117 117),Z2253,Z2253⟩,⟨Z3579,Z6896,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3881,Z7019,(R u65 Z25 65)⟩,⟨Z782,(R (R Z4842 u76 76) u100 100),Z7496,Z782⟩,⟨(R u1 Z1663 1),(R (R (R Z5414 u53 53) u63 63) u117 117),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2634 u49 49) u59 59),(R (R u61 Z6343 61) u116 116),(R (R Z2634 u49 49) u59 59),(R (R Z2634 u49 49) u59 59)⟩⟩,⟨⟨Z288,Z4234,Z7111,Z288⟩,⟨(R u84 Z1010 84),Z4935,Z7670,(R u84 Z1010 84)⟩,⟨Z1838,(R (R Z5571 u29 29) u63 63),Z1838,Z1838⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z6766,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4474 u100 100),Z7223,(R u65 Z427 65)⟩,⟨(R u84 Z1213 84),Z5042,Z7802,(R u84 Z1213 84)⟩,⟨Z2059,(R Z5696 u100 100),Z2059,Z2059⟩,⟨Z3434,(R Z6841 u28 28),Z3434,Z3434⟩⟩,⟨⟨Z637,(R Z4732 u63 63),(R Z7351 u116 116),Z637⟩,⟨(R Z1443 u76 76),(R Z5279 u107 107),(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨(R (R Z2294 u76 76) u100 100),(R (R Z5822 u45 45) u63 63),(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,⟨Z3645,Z6916,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4002 u76 76) u100 100),Z7044,(R u1 Z41 1)⟩,⟨(R u1 Z817 1),(R Z4861 u76 76),Z7547,(R u1 Z817 1)⟩,⟨Z1724,(R Z5465 u45 45),Z1724,Z1724⟩,⟨Z2671,Z6716,Z2671,Z2671⟩⟩,⟨⟨(R u7 Z316 7),(R Z4284 u45 45),Z7141,(R u7 Z316 7)⟩,⟨(R Z1074 u117 117),(R Z4973 u29 29),Z7714,(R Z1074 u117 117)⟩,⟨(R Z1922 u117 117),(R Z5596 u100 100),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R (R Z3120 u122 122) u128 128),(R Z6783 u28 28),(R (R Z3120 u122 122) u128 128),(R (R Z3120 u122 122) u128 128)⟩⟩,⟨⟨Z476,(R Z4554 u107 107),(R Z7253 u28 28),Z476⟩,⟨(R u121 Z1280 121),(R Z5200 u45 45),Z7827,(R u121 Z1280 121)⟩,⟨Z2136,Z5736,Z2136,Z2136⟩,⟨Z3472,Z6858,Z3472,Z3472⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R Z4770 u29 29) u76 76),Z7404,(R (R Z676 u30 30) u46 46)⟩,⟨(R u126 (R u94 Z1544 94) 126),(R (R Z5303 u53 53) u117 117),(R u126 (R u94 Z1544 94) 126),(R u126 (R u94 Z1544 94) 126)⟩,⟨Z2430,(R (R Z5847 u53 53) u117 117),Z2430,Z2430⟩,⟨Z3707,Z6938,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R Z4035 u53 53) u76 76) u117 117),Z7061,(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z891 84),(R (R Z4878 u45 45) u76 76),Z7601,(R u84 Z891 84)⟩,⟨Z1765,(R Z5502 u63 63),Z1765,Z1765⟩,⟨Z2858,Z6733,Z2858,Z2858⟩⟩,⟨⟨(R u71 Z333 71),Z4350,Z7162,(R u71 Z333 71)⟩,⟨(R u94 Z1119 94),(R Z4997 u100 100),(R Z7751 u28 28),(R u94 Z1119 94)⟩,⟨(R (R Z1974 u110 110) u118 118),Z5635,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨Z3326,Z6803,Z3326,Z3326⟩⟩,⟨⟨Z515,(R Z4604 u107 107),(R Z7276 u116 116),Z515⟩,⟨(R (R (R Z1363 u25 25) u28 28) u59 59),(R Z5221 u63 63),(R (R (R Z1363 u25 25) u28 28) u59 59),(R (R (R Z1363 u25 25) u28 28) u59 59)⟩,⟨Z2198,(R Z5765 u45 45),Z2198,Z2198⟩,⟨Z3531,(R Z6876 u116 116),Z3531,Z3531⟩⟩,⟨⟨(R u7 Z710 7),(R Z4789 u76 76),Z7440,(R u7 Z710 7)⟩,⟨Z1589,(R (R (R Z5359 u53 53) u100 100) u117 117),Z1589,Z1589⟩,⟨(R Z2479 u64 64),(R (R (R Z5865 u53 53) u63 63) u117 117),(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3763,Z6967,Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3832,(R Z6997 u28 28),(R u1 Z12 1)⟩,⟨Z758,(R Z4828 u76 76),Z7471,Z758⟩,⟨(R u94 Z1633 94),(R Z5394 u45 45),(R u94 Z1633 94),(R u94 Z1633 94)⟩,⟨(R (R Z2586 u54 54) u58 58),(R u61 (R Z6131 u28 28) 61),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4102,Z7088,(R u71 (R u65 Z221 65) 71)⟩,⟨(R u84 Z952 84),(R Z4901 u76 76),Z7636,(R u84 Z952 84)⟩,⟨Z1826,(R Z5549 u29 29),Z1826,Z1826⟩,⟨Z2914,(R Z6754 u28 28),Z2914,Z2914⟩⟩,⟨⟨(R u71 Z369 71),(R Z4422 u100 100),(R Z7200 u116 116),(R u71 Z369 71)⟩,⟨(R u71 Z1172 71),(R Z5029 u45 45),Z7779,(R u71 Z1172 71)⟩,⟨(R u71 Z2019 71),(R (R (R (R Z5676 u53 53) u100 100) u107 107) u117 117),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3386,Z6826,Z3386,Z3386⟩⟩,⟨⟨(R Z571 u28 28),(R (R Z4694 u53 53) u117 117),Z7320,(R Z571 u28 28)⟩,⟨Z1390,Z5261,Z1390,Z1390⟩,⟨Z2257,(R Z5800 u107 107),Z2257,Z2257⟩,⟨Z3611,Z6902,Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3955,(R Z7029 u116 116),(R u65 Z29 65)⟩,⟨Z794,(R (R Z4846 u76 76) u100 100),Z7505,Z794⟩,⟨(R u65 Z1689 65),(R Z5421 u29 29),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2656,(R u61 (R Z6495 u28 28) 61),Z2656,Z2656⟩⟩,⟨⟨Z294,(R (R Z4240 u53 53) u117 117),Z7124,Z294⟩,⟨(R (R u84 Z1019 84) u116 116),(R Z4940 u100 100),(R Z7689 u28 28),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1843,(R Z5578 u29 29),Z1843,Z1843⟩,⟨(R u121 Z3055 121),Z6770,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z436,(R Z4486 u100 100),(R Z7228 u28 28),Z436⟩,⟨(R u84 Z1220 84),(R (R Z5047 u53 53) u117 117),(R Z7813 u116 116),(R u84 Z1220 84)⟩,⟨Z2072,(R (R (R Z5703 u53 53) u100 100) u117 117),Z2072,Z2072⟩,⟨Z3443,(R Z6845 u28 28),Z3443,Z3443⟩⟩,⟨⟨Z646,(R (R Z4737 u29 29) u76 76),(R (R Z7360 u28 28) u116 116),Z646⟩,⟨(R u94 Z1479 94),(R (R Z5284 u63 63) u107 107),(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨Z2339,(R (R (R Z5828 u45 45) u53 53) u117 117),Z2339,Z2339⟩,⟨Z3656,Z6923,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4010 u76 76),Z7049,(R u65 Z63 65)⟩,⟨(R u65 Z845 65),(R Z4865 u76 76),(R Z7559 u116 116),(R u65 Z845 65)⟩,⟨Z1743,(R Z5481 u45 45),Z1743,Z1743⟩,⟨Z2678,Z6720,Z2678,Z2678⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4300 u53 53) u117 117),Z7146,(R u71 Z320 71)⟩,⟨Z1079,(R Z4979 u100 100),(R Z7725 u116 116),Z1079⟩,⟨Z1928,Z5605,Z1928,Z1928⟩,⟨Z3256,Z6787,Z3256,Z3256⟩⟩,⟨⟨(R Z487 u76 76),Z4564,Z7258,(R Z487 u76 76)⟩,⟨(R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58),Z5206,(R Z7832 u116 116),(R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58)⟩,⟨(R (R (R Z2161 u41 41) u46 46) u58 58),(R (R (R Z5749 u53 53) u63 63) u117 117),(R (R (R Z2161 u41 41) u46 46) u58 58),(R (R (R Z2161 u41 41) u46 46) u58 58)⟩,⟨Z3491,Z6862,Z3491,Z3491⟩⟩,⟨⟨Z680,(R Z4774 u76 76),(R Z7413 u28 28),Z680⟩,⟨Z1553,Z5310,Z1553,Z1553⟩,⟨Z2441,(R Z5852 u63 63),Z2441,Z2441⟩,⟨Z3713,Z6942,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4042 u76 76),Z7065,(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z903 84),(R Z4883 u76 76),Z7608,(R u84 Z903 84)⟩,⟨Z1782,(R (R Z5513 u29 29) u45 45),Z1782,Z1782⟩,⟨Z2869,(R Z6738 u28 28),Z2869,Z2869⟩⟩,⟨⟨(R u7 Z337 7),Z4360,(R Z7170 u116 116),(R u7 Z337 7)⟩,⟨(R u7 Z1135 7),(R Z5004 u45 45),(R Z7755 u28 28),(R u7 Z1135 7)⟩,⟨(R u7 Z1981 7),(R Z5642 u63 63),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3339,Z6807,Z3339,Z3339⟩⟩,⟨⟨(R Z540 u76 76),(R Z4616 u107 107),(R Z7281 u116 116),(R Z540 u76 76)⟩,⟨Z1369,(R (R (R Z5231 u29 29) u53 53) u117 117),Z1369,Z1369⟩,⟨(R (R Z2213 u41 41) u59 59),(R Z5773 u63 63),(R (R Z2213 u41 41) u59 59),(R (R Z2213 u41 41) u59 59)⟩,⟨Z3548,(R Z6881 u116 116),Z3548,Z3548⟩⟩,⟨⟨(R u7 Z719 7),(R Z4793 u76 76),(R Z7447 u28 28),(R u7 Z719 7)⟩,⟨Z1594,Z5370,Z1594,Z1594⟩,⟨Z2489,(R (R (R Z5870 u53 53) u63 63) u117 117),Z2489,Z2489⟩,⟨Z3780,Z6973,Z3780,Z3780⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3860,Z7005,(R u1 Z16 1)⟩,⟨Z771,(R Z4833 u76 76),(R Z7477 u116 116),Z771⟩,⟨Z1638,Z5403,Z1638,Z1638⟩,⟨(R (R Z2610 u116 116) u122 122),(R u61 Z6175 61),(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩⟩,⟨⟨Z247,Z4110,Z7096,Z247⟩,⟨(R u84 Z997 84),Z4926,(R Z7648 u28 28),(R u84 Z997 84)⟩,⟨Z1830,(R (R (R (R Z5555 u29 29) u53 53) u107 107) u117 117),Z1830,Z1830⟩,⟨(R (R Z2929 u116 116) u128 128),Z6758,(R (R Z2929 u116 116) u128 128),(R (R Z2929 u116 116) u128 128)⟩⟩,⟨⟨(R u1 Z389 1),Z4450,(R Z7205 u28 28),(R u1 Z389 1)⟩,⟨Z1184,(R Z5033 u45 45),Z7791,Z1184⟩,⟨Z2030,(R (R Z5685 u45 45) u100 100),Z2030,Z2030⟩,⟨Z3415,Z6831,Z3415,Z3415⟩⟩,⟨⟨(R Z621 u45 45),Z4702,(R Z7333 u28 28),(R Z621 u45 45)⟩,⟨Z1421,(R Z5268 u107 107),Z1421,Z1421⟩,⟨Z2261,(R (R (R Z5807 u53 53) u107 107) u117 117),Z2261,Z2261⟩,⟨Z3617,Z6906,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z3984 u76 76),(R Z7034 u116 116),(R u65 Z33 65)⟩,⟨(R Z805 u76 76),(R Z4852 u76 76),Z7515,(R Z805 u76 76)⟩,⟨(R u65 Z1698 65),(R Z5428 u29 29),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2660 u116 116),(R u61 Z6603 61),(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨Z298,Z4263,(R Z7130 u28 28),Z298⟩,⟨Z1024,(R (R Z4948 u53 53) u117 117),(R (R Z7695 u28 28) u116 116),Z1024⟩,⟨(R (R Z1897 u45 45) u53 53),(R (R (R (R Z5583 u29 29) u53 53) u63 63) u117 117),(R (R Z1897 u45 45) u53 53),(R (R Z1897 u45 45) u53 53)⟩,⟨Z3071,Z6774,Z3071,Z3071⟩⟩,⟨⟨Z451,(R Z4506 u100 100),Z7241,Z451⟩,⟨(R u84 Z1227 84),(R (R Z5052 u53 53) u117 117),Z7819,(R u84 Z1227 84)⟩,⟨(R Z2079 u100 100),(R (R Z5707 u63 63) u100 100),(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨Z3449,Z6849,Z3449,Z3449⟩⟩,⟨⟨Z651,(R Z4745 u76 76),Z7373,Z651⟩,⟨(R Z1499 u125 125),Z5293,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R (R Z2346 u110 110) u125 125),(R (R (R (R Z5834 u45 45) u53 53) u63 63) u117 117),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3666,Z6927,Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4018 u45 45) u76 76),Z7053,(R u65 Z67 65)⟩,⟨(R u65 Z853 65),(R (R Z4869 u76 76) u107 107),Z7584,(R u65 Z853 65)⟩,⟨Z1756,(R Z5485 u45 45),Z1756,Z1756⟩,⟨(R Z2689 u20 20),Z6724,(R Z2689 u20 20),(R Z2689 u20 20)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4312 u63 63),Z7153,(R u71 Z325 71)⟩,⟨(R (R Z1102 u30 30) u54 54),Z4986,(R (R Z7739 u28 28) u116 116),(R (R Z1102 u30 30) u54 54)⟩,⟨(R (R Z1949 u46 46) u54 54),(R (R (R Z5621 u53 53) u107 107) u117 117),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R (R Z3260 u125 125) u128 128),(R Z6791 u116 116),(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨Z491,(R (R Z4590 u45 45) u107 107),Z7267,Z491⟩,⟨(R u94 Z1325 94),Z5211,(R Z7842 u116 116),(R u94 Z1325 94)⟩,⟨Z2171,(R (R Z5753 u45 45) u107 107),Z2171,Z2171⟩,⟨Z3503,Z6866,Z3503,Z3503⟩⟩,⟨⟨(R u94 Z686 94),(R Z4778 u76 76),(R Z7421 u116 116),(R u94 Z686 94)⟩,⟨(R Z1578 u63 63),(R (R Z5323 u53 53) u117 117),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R Z2450 u107 107),(R Z5856 u63 63),(R Z2450 u107 107),(R Z2450 u107 107)⟩,⟨Z3750,Z6952,Z3750,Z3750⟩⟩⟩,⟨⟨⟨Z159,Z4056,Z7070,Z159⟩,⟨Z917,(R (R Z4888 u63 63) u76 76),Z7614,Z917⟩,⟨(R (R Z1813 u100 100) u107 107),(R (R Z5521 u29 29) u100 100),(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨(R Z2875 u117 117),Z6742,(R Z2875 u117 117),(R Z2875 u117 117)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4388 u29 29) u107 107),(R Z7178 u28 28),(R u7 Z341 7)⟩,⟨(R u7 Z1143 7),(R Z5013 u45 45),(R Z7763 u28 28),(R u7 Z1143 7)⟩,⟨(R u7 Z1990 7),(R (R Z5647 u53 53) u117 117),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3355,Z6812,Z3355,Z3355⟩⟩,⟨⟨(R Z545 u107 107),Z4649,(R Z7288 u116 116),(R Z545 u107 107)⟩,⟨Z1374,Z5240,Z1374,Z1374⟩,⟨Z2245,(R (R Z5779 u53 53) u117 117),Z2245,Z2245⟩,⟨Z3564,Z6888,Z3564,Z3564⟩⟩,⟨⟨(R u7 Z725 7),(R Z4797 u76 76),(R (R Z7451 u28 28) u116 116),(R u7 Z725 7)⟩,⟨Z1600,Z5376,Z1600,Z1600⟩,⟨(R (R Z2504 u110 110) u128 128),(R u61 Z5979 61),(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,⟨Z3793,(R Z6980 u116 116),Z3793,Z3793⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3864,(R Z7014 u116 116),(R u65 Z20 65)⟩,⟨Z777,(R (R Z4838 u76 76) u100 100),(R Z7484 u116 116),Z777⟩,⟨(R u94 Z1646 94),(R (R Z5408 u53 53) u117 117),(R u94 Z1646 94),(R u94 Z1646 94)⟩,⟨Z2619,(R u61 Z6267 61),Z2619,Z2619⟩⟩,⟨⟨Z268,Z4204,(R Z7105 u116 116),Z268⟩,⟨(R u84 Z1002 84),Z4931,Z7662,(R u84 Z1002 84)⟩,⟨Z1834,(R (R (R (R Z5562 u29 29) u45 45) u53 53) u117 117),Z1834,Z1834⟩,⟨(R u121 Z2957 121),(R Z6762 u116 116),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u65 Z418 65),Z4458,Z7214,(R u65 Z418 65)⟩,⟨(R Z1203 u20 20),Z5037,Z7798,(R Z1203 u20 20)⟩,⟨Z2047,(R (R Z5692 u63 63) u100 100),Z2047,Z2047⟩,⟨Z3427,Z6835,Z3427,Z3427⟩⟩,⟨⟨Z629,(R (R Z4716 u53 53) u117 117),Z7338,Z629⟩,⟨(R u84 Z1429 84),Z5275,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R (R (R Z2290 u76 76) u100 100) u107 107),(R Z5817 u45 45),(R (R (R Z2290 u76 76) u100 100) u107 107),(R (R (R Z2290 u76 76) u100 100) u107 107)⟩,⟨Z3627,Z6911,Z3627,Z3627⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z3994 u29 29) u76 76),Z7040,(R u1 Z37 1)⟩,⟨(R Z809 u76 76),(R Z4857 u76 76),(R (R Z7529 u28 28) u116 116),(R Z809 u76 76)⟩,⟨(R u65 Z1704 65),(R Z5442 u63 63),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2664 u116 116),(R (R u61 Z6695 61) u116 116),(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R u7 Z310 7),Z4274,(R (R Z7135 u28 28) u116 116),(R u7 Z310 7)⟩,⟨Z1060,(R Z4952 u29 29),Z7707,Z1060⟩,⟨Z1908,(R (R Z5589 u100 100) u107 107),Z1908,Z1908⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),Z6779,(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z457,(R (R Z4511 u63 63) u100 100),Z7247,Z457⟩,⟨(R u121 Z1274 121),(R Z5056 u63 63),Z7823,(R u121 Z1274 121)⟩,⟨(R u121 Z2117 121),(R (R Z5724 u63 63) u107 107),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3458,Z6853,Z3458,Z3458⟩⟩,⟨⟨Z657,(R Z4749 u76 76),Z7379,Z657⟩,⟨(R u126 (R u94 Z1536 94) 126),(R Z5297 u63 63),(R u126 (R u94 Z1536 94) 126),(R u126 (R u94 Z1536 94) 126)⟩,⟨(R (R Z2424 u45 45) u63 63),(R (R Z5839 u53 53) u117 117),(R (R Z2424 u45 45) u63 63),(R (R Z2424 u45 45) u63 63)⟩,⟨Z3675,Z6933,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4028 u76 76),Z7057,(R u65 Z71 65)⟩,⟨Z864,(R (R Z4874 u76 76) u107 107),(R Z7594 u28 28),Z864⟩,⟨(R Z1760 u100 100),Z5496,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R Z2848 u53 53),Z6728,(R Z2848 u53 53),(R Z2848 u53 53)⟩⟩,⟨⟨(R u71 Z329 71),Z4328,Z7157,(R u71 Z329 71)⟩,⟨(R u94 Z1110 94),(R Z4992 u100 100),(R Z7744 u28 28),(R u94 Z1110 94)⟩,⟨Z1957,(R Z5629 u45 45),Z1957,Z1957⟩,⟨Z3320,Z6795,Z3320,Z3320⟩⟩,⟨⟨Z499,(R Z4596 u107 107),Z7272,Z499⟩,⟨(R Z1338 u122 122),Z5216,(R Z7848 u116 116),(R Z1338 u122 122)⟩,⟨(R (R Z2187 u110 110) u122 122),(R (R (R Z5757 u53 53) u107 107) u117 117),(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨Z3519,Z6870,Z3519,Z3519⟩⟩,⟨⟨(R u94 Z695 94),(R Z4782 u76 76),(R Z7432 u116 116),(R u94 Z695 94)⟩,⟨Z1584,(R Z5337 u29 29),Z1584,Z1584⟩,⟨Z2461,Z5860,Z2461,Z2461⟩,⟨Z3757,Z6959,Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4064,Z7075,(R Z165 u20 20)⟩,⟨(R Z940 u20 20),(R Z4892 u76 76),(R Z7621 u116 116),(R Z940 u20 20)⟩,⟨(R Z1817 u107 107),(R (R (R Z5531 u29 29) u63 63) u100 100),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2884,(R Z6746 u116 116),Z2884,Z2884⟩⟩,⟨⟨(R u71 Z361 71),(R Z4404 u29 29),Z7185,(R u71 Z361 71)⟩,⟨(R u7 Z1149 7),Z5018,(R Z7767 u28 28),(R u7 Z1149 7)⟩,⟨(R u7 Z1996 7),(R (R Z5655 u45 45) u100 100),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3373,Z6817,Z3373,Z3373⟩⟩,⟨⟨Z551,Z4666,Z7298,Z551⟩,⟨Z1378,Z5245,Z1378,Z1378⟩,⟨Z2249,(R (R (R Z5785 u53 53) u63 63) u117 117),Z2249,Z2249⟩,⟨Z3570,Z6892,Z3570,Z3570⟩⟩,⟨⟨(R u71 Z740 71),(R (R (R Z4809 u53 53) u76 76) u117 117),Z7461,(R u71 Z740 71)⟩,⟨Z1604,Z5380,Z1604,Z1604⟩,⟨(R u121 Z2542 121),(R u61 Z6031 61),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3800,Z6987,Z3800,Z3800⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3829,(R Z6994 u28 28),(R u1 Z6 1)⟩,⟨(R u71 Z749 71),(R (R Z4824 u29 29) u76 76),Z7468,(R u71 Z749 71)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5391 u45 45),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R (R (R Z2581 u49 49) u54 54) u58 58),(R u61 Z6107 61),(R (R (R Z2581 u49 49) u54 54) u58 58),(R (R (R Z2581 u49 49) u54 54) u58 58)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4088 u107 107),Z7081,(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z947 84),(R (R (R Z4898 u53 53) u76 76) u117 117),(R Z7628 u116 116),(R u84 Z947 84)⟩,⟨Z1823,(R Z5545 u29 29),Z1823,Z1823⟩,⟨(R (R Z2900 u54 54) u64 64),Z6751,(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4416 u29 29),Z7197,(R u71 Z366 71)⟩,⟨(R u71 Z1167 71),(R Z5023 u107 107),(R Z7774 u116 116),(R u71 Z1167 71)⟩,⟨(R u71 Z2013 71),(R Z5669 u100 100),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3382,Z6823,Z3382,Z3382⟩⟩,⟨⟨Z561,Z4686,(R Z7305 u116 116),Z561⟩,⟨Z1387,(R Z5255 u100 100),Z1387,Z1387⟩,⟨Z2254,(R (R Z5793 u45 45) u107 107),Z2254,Z2254⟩,⟨Z3606,Z6897,Z3606,Z3606⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z3895 u76 76),(R Z7020 u116 116),(R u65 Z26 65)⟩,⟨Z783,(R (R Z4843 u76 76) u100 100),(R Z7499 u116 116),Z783⟩,⟨(R u1 Z1666 1),Z5415,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2651,(R u61 (R Z6363 u28 28) 61),Z2651,Z2651⟩⟩,⟨⟨Z289,Z4236,(R Z7118 u28 28),Z289⟩,⟨(R u84 Z1013 84),(R Z4936 u63 63),(R Z7671 u116 116),(R u84 Z1013 84)⟩,⟨Z1839,(R (R (R Z5573 u29 29) u53 53) u117 117),Z1839,Z1839⟩,⟨(R u121 Z3045 121),Z6767,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4478 u100 100) u107 107),(R Z7225 u116 116),(R u65 Z428 65)⟩,⟨(R u84 Z1215 84),(R (R Z5043 u53 53) u117 117),Z7808,(R u84 Z1215 84)⟩,⟨Z2064,(R Z5699 u100 100),Z2064,Z2064⟩,⟨Z3437,(R Z6842 u28 28),Z3437,Z3437⟩⟩,⟨⟨Z638,(R Z4734 u76 76),(R Z7355 u28 28),Z638⟩,⟨(R u94 Z1474 94),(R (R (R Z5281 u53 53) u107 107) u117 117),(R u94 Z1474 94),(R u94 Z1474 94)⟩,⟨Z2332,(R (R (R Z5824 u45 45) u53 53) u117 117),Z2332,Z2332⟩,⟨Z3647,Z6920,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4004 u76 76) u100 100),Z7046,(R u1 Z42 1)⟩,⟨(R u1 Z823 1),(R Z4862 u76 76),Z7548,(R u1 Z823 1)⟩,⟨Z1726,(R (R Z5469 u53 53) u117 117),Z1726,Z1726⟩,⟨Z2672,Z6717,Z2672,Z2672⟩⟩,⟨⟨(R u7 Z317 7),Z4292,Z7142,(R u7 Z317 7)⟩,⟨(R Z1075 u117 117),(R Z4974 u29 29),Z7715,(R Z1075 u117 117)⟩,⟨(R Z1923 u117 117),(R (R Z5597 u63 63) u100 100),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R (R (R Z3123 u116 116) u122 122) u128 128),Z6784,(R (R (R Z3123 u116 116) u122 122) u128 128),(R (R (R Z3123 u116 116) u122 122) u128 128)⟩⟩,⟨⟨Z484,(R Z4556 u107 107),(R Z7254 u28 28),Z484⟩,⟨Z1282,Z5202,(R Z7828 u116 116),Z1282⟩,⟨(R (R (R Z2157 u41 41) u46 46) u58 58),(R (R Z5739 u53 53) u117 117),(R (R (R Z2157 u41 41) u46 46) u58 58),(R (R (R Z2157 u41 41) u46 46) u58 58)⟩,⟨Z3473,Z6859,Z3473,Z3473⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4771 u76 76),Z7406,(R (R Z677 u30 30) u46 46)⟩,⟨(R u126 (R u94 Z1545 94) 126),Z5304,(R u126 (R u94 Z1545 94) 126),(R u126 (R u94 Z1545 94) 126)⟩,⟨Z2431,(R (R Z5848 u53 53) u117 117),Z2431,Z2431⟩,⟨Z3708,Z6939,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z4036 u53 53) u76 76) u117 117),Z7062,(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z894 84),(R (R (R (R Z4879 u45 45) u53 53) u76 76) u117 117),(R Z7603 u116 116),(R u84 Z894 84)⟩,⟨Z1767,(R (R Z5503 u53 53) u117 117),Z1767,Z1767⟩,⟨Z2859,Z6735,Z2859,Z2859⟩⟩,⟨⟨Z334,Z4352,(R Z7165 u116 116),Z334⟩,⟨(R Z1125 u118 118),(R (R (R Z4998 u53 53) u100 100) u117 117),(R (R Z7752 u28 28) u116 116),(R Z1125 u118 118)⟩,⟨(R (R Z1975 u110 110) u118 118),(R Z5637 u63 63),(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨Z3327,(R Z6804 u116 116),Z3327,Z3327⟩⟩,⟨⟨Z518,(R Z4610 u107 107),Z7277,Z518⟩,⟨(R (R (R Z1364 u25 25) u28 28) u59 59),(R (R Z5227 u29 29) u45 45),(R (R (R Z1364 u25 25) u28 28) u59 59),(R (R (R Z1364 u25 25) u28 28) u59 59)⟩,⟨Z2207,Z5769,Z2207,Z2207⟩,⟨Z3545,Z6878,Z3545,Z3545⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z4790 u76 76) u107 107),(R Z7442 u116 116),(R u7 Z713 7)⟩,⟨Z1590,(R Z5361 u100 100),Z1590,Z1590⟩,⟨(R (R Z2480 u46 46) u64 64),Z5866,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3764,(R Z6969 u116 116),Z3764,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3854,(R (R Z6999 u28 28) u116 116),(R u1 Z13 1)⟩,⟨Z759,(R (R Z4829 u76 76) u107 107),(R Z7472 u116 116),Z759⟩,⟨(R u94 Z1634 94),(R Z5395 u45 45),(R u94 Z1634 94),(R u94 Z1634 94)⟩,⟨Z2596,(R u61 Z6143 61),Z2596,Z2596⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4104,Z7090,(R u71 (R u65 Z231 65) 71)⟩,⟨Z954,Z4921,Z7639,Z954⟩,⟨Z1827,(R (R Z5550 u29 29) u63 63),Z1827,Z1827⟩,⟨(R (R (R Z2925 u116 116) u118 118) u128 128),Z6755,(R (R (R Z2925 u116 116) u118 118) u128 128),(R (R (R Z2925 u116 116) u118 118) u128 128)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4424 u100 100),Z7201,(R u71 Z370 71)⟩,⟨(R u71 Z1174 71),(R Z5030 u45 45),(R Z7780 u116 116),(R u71 Z1174 71)⟩,⟨(R u71 Z2021 71),(R (R Z5678 u100 100) u107 107),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3388,(R Z6827 u116 116),Z3388,Z3388⟩⟩,⟨⟨(R Z572 u28 28),(R (R Z4695 u53 53) u117 117),Z7325,(R Z572 u28 28)⟩,⟨Z1391,(R (R Z5264 u53 53) u117 117),Z1391,Z1391⟩,⟨Z2258,(R (R Z5801 u63 63) u107 107),Z2258,Z2258⟩,⟨Z3613,Z6903,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z3974 u76 76),Z7030,(R u65 Z30 65)⟩,⟨Z799,(R (R Z4847 u76 76) u100 100),Z7508,Z799⟩,⟨(R u65 Z1692 65),(R (R Z5422 u29 29) u107 107),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2657,(R u61 (R Z6551 u28 28) 61),Z2657,Z2657⟩⟩,⟨⟨Z295,Z4246,(R Z7126 u116 116),Z295⟩,⟨(R (R u84 Z1020 84) u116 116),(R Z4944 u45 45),(R Z7690 u28 28),(R (R u84 Z1020 84) u116 116)⟩,⟨Z1844,(R (R Z5580 u29 29) u63 63),Z1844,Z1844⟩,⟨(R u121 Z3057 121),Z6771,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨Z440,(R Z4494 u100 100),Z7231,Z440⟩,⟨(R u84 Z1221 84),Z5048,Z7814,(R u84 Z1221 84)⟩,⟨Z2076,(R (R (R (R Z5704 u53 53) u63 63) u100 100) u117 117),Z2076,Z2076⟩,⟨Z3445,(R (R Z6846 u28 28) u116 116),Z3445,Z3445⟩⟩,⟨⟨Z647,(R (R Z4739 u76 76) u100 100),Z7366,Z647⟩,⟨(R u94 Z1481 94),(R Z5285 u45 45),(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R (R Z2342 u110 110) u125 125),(R (R Z5831 u45 45) u63 63),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3658,Z6924,Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4012 u76 76),Z7050,(R u65 Z64 65)⟩,⟨(R u65 Z847 65),(R Z4866 u76 76),(R Z7562 u116 116),(R u65 Z847 65)⟩,⟨Z1744,(R Z5482 u45 45),Z1744,Z1744⟩,⟨Z2680,(R Z6721 u28 28),Z2680,Z2680⟩⟩,⟨⟨(R u71 Z321 71),Z4304,Z7147,(R u71 Z321 71)⟩,⟨Z1082,(R Z4982 u107 107),(R Z7728 u116 116),Z1082⟩,⟨Z1931,(R Z5608 u107 107),Z1931,Z1931⟩,⟨Z3257,Z6788,Z3257,Z3257⟩⟩,⟨⟨(R Z488 u76 76),Z4570,Z7262,(R Z488 u76 76)⟩,⟨(R (R (R Z1312 u25 25) u28 28) u58 58),(R Z5207 u63 63),Z7834,(R (R (R Z1312 u25 25) u28 28) u58 58)⟩,⟨(R (R Z2162 u46 46) u58 58),Z5750,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3498,Z6863,Z3498,Z3498⟩⟩,⟨⟨(R u94 Z681 94),(R (R Z4775 u76 76) u107 107),Z7415,(R u94 Z681 94)⟩,⟨Z1558,(R Z5312 u63 63),Z1558,Z1558⟩,⟨Z2443,(R (R Z5853 u53 53) u117 117),Z2443,Z2443⟩,⟨Z3715,Z6943,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4044 u76 76),(R Z7066 u116 116),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z905 84),(R Z4884 u76 76),(R Z7610 u116 116),(R u84 Z905 84)⟩,⟨Z1788,(R Z5515 u29 29),Z1788,Z1788⟩,⟨(R Z2872 u117 117),Z6739,(R Z2872 u117 117),(R Z2872 u117 117)⟩⟩,⟨⟨(R u7 Z338 7),Z4364,(R Z7172 u116 116),(R u7 Z338 7)⟩,⟨(R u7 Z1137 7),(R (R Z5008 u53 53) u117 117),(R (R Z7757 u28 28) u116 116),(R u7 Z1137 7)⟩,⟨(R u7 Z1984 7),(R (R Z5643 u53 53) u117 117),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3351,(R Z6808 u28 28),Z3351,Z3351⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R (R Z4618 u63 63) u107 107),Z7283,(R (R Z541 u76 76) u107 107)⟩,⟨Z1370,(R Z5232 u29 29),Z1370,Z1370⟩,⟨Z2242,Z5774,Z2242,Z2242⟩,⟨Z3550,(R Z6883 u116 116),Z3550,Z3550⟩⟩,⟨⟨(R u7 Z720 7),(R Z4794 u76 76),(R Z7448 u28 28),(R u7 Z720 7)⟩,⟨Z1595,(R Z5372 u63 63),Z1595,Z1595⟩,⟨Z2498,(R (R (R Z5871 u53 53) u63 63) u117 117),Z2498,Z2498⟩,⟨Z3782,Z6975,Z3782,Z3782⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3861,(R Z7007 u116 116),(R u1 Z17 1)⟩,⟨Z774,(R (R (R Z4834 u53 53) u76 76) u117 117),Z7479,Z774⟩,⟨Z1640,(R (R Z5404 u53 53) u117 117),Z1640,Z1640⟩,⟨(R (R Z2611 u118 118) u122 122),(R u61 (R Z6195 u28 28) 61),(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩⟩,⟨⟨Z261,Z4114,(R Z7097 u28 28),Z261⟩,⟨(R u84 Z998 84),Z4927,(R (R Z7650 u28 28) u116 116),(R u84 Z998 84)⟩,⟨Z1831,(R (R Z5556 u29 29) u107 107),Z1831,Z1831⟩,⟨(R (R (R Z2930 u116 116) u118 118) u128 128),Z6759,(R (R (R Z2930 u116 116) u118 118) u128 128),(R (R (R Z2930 u116 116) u118 118) u128 128)⟩⟩,⟨⟨(R u1 Z392 1),Z4452,Z7208,(R u1 Z392 1)⟩,⟨Z1196,(R Z5034 u45 45),(R Z7792 u116 116),Z1196⟩,⟨Z2041,(R Z5687 u100 100),Z2041,Z2041⟩,⟨Z3422,Z6832,Z3422,Z3422⟩⟩,⟨⟨(R (R Z623 u29 29) u45 45),Z4704,Z7334,(R (R Z623 u29 29) u45 45)⟩,⟨(R u84 Z1422 84),(R Z5269 u45 45),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2262,(R (R (R Z5811 u53 53) u107 107) u117 117),Z2262,Z2262⟩,⟨Z3618,(R Z6907 u28 28),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z3986 u76 76),(R Z7036 u116 116),(R u65 Z34 65)⟩,⟨(R Z806 u76 76),(R Z4853 u76 76),Z7518,(R Z806 u76 76)⟩,⟨(R u65 Z1700 65),(R Z5431 u100 100),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2661 u116 116),(R u61 Z6639 61),(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u7 Z302 7),Z4264,(R Z7131 u28 28),(R u7 Z302 7)⟩,⟨(R Z1044 u29 29),Z4949,(R Z7696 u28 28),(R Z1044 u29 29)⟩,⟨Z1898,(R Z5584 u29 29),Z1898,Z1898⟩,⟨(R (R (R Z3092 u58 58) u59 59) u64 64),Z6775,(R (R (R Z3092 u58 58) u59 59) u64 64),(R (R (R Z3092 u58 58) u59 59) u64 64)⟩⟩,⟨⟨Z452,(R Z4508 u100 100),Z7243,Z452⟩,⟨Z1228,(R (R (R Z5053 u53 53) u63 63) u117 117),Z7820,Z1228⟩,⟨(R Z2081 u100 100),(R (R Z5713 u53 53) u117 117),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨Z3452,Z6850,Z3452,Z3452⟩⟩,⟨⟨Z652,(R Z4746 u76 76),(R Z7375 u116 116),Z652⟩,⟨(R u126 (R u94 Z1530 94) 126),(R (R Z5294 u53 53) u117 117),(R u126 (R u94 Z1530 94) 126),(R u126 (R u94 Z1530 94) 126)⟩,⟨(R Z2347 u125 125),(R Z5835 u45 45),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3668,Z6928,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4020 u45 45) u76 76),Z7054,(R u65 Z68 65)⟩,⟨(R u65 Z854 65),(R (R Z4870 u76 76) u107 107),(R Z7586 u116 116),(R u65 Z854 65)⟩,⟨Z1757,(R (R Z5490 u53 53) u117 117),Z1757,Z1757⟩,⟨(R Z2691 u20 20),Z6725,(R Z2691 u20 20),(R Z2691 u20 20)⟩⟩,⟨⟨(R u71 Z326 71),Z4318,Z7154,(R u71 Z326 71)⟩,⟨Z1103,(R (R Z4987 u53 53) u117 117),(R Z7741 u28 28),Z1103⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z5625 u45 45),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R (R Z3261 u125 125) u128 128),Z6792,(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨(R Z492 u76 76),(R (R Z4592 u45 45) u107 107),Z7268,(R Z492 u76 76)⟩,⟨(R u94 Z1326 94),(R Z5213 u107 107),(R Z7844 u116 116),(R u94 Z1326 94)⟩,⟨Z2177,(R Z5754 u107 107),Z2177,Z2177⟩,⟨Z3505,(R Z6867 u116 116),Z3505,Z3505⟩⟩,⟨⟨Z689,(R Z4779 u76 76),Z7426,Z689⟩,⟨(R (R Z1579 u29 29) u63 63),(R (R Z5332 u29 29) u45 45),(R (R Z1579 u29 29) u63 63),(R (R Z1579 u29 29) u63 63)⟩,⟨(R Z2452 u107 107),(R (R Z5857 u53 53) u117 117),(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3752,Z6954,Z3752,Z3752⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4058,(R Z7072 u28 28),(R Z162 u20 20)⟩,⟨Z928,(R Z4889 u76 76),Z7615,Z928⟩,⟨(R Z1814 u100 100),(R (R (R (R Z5528 u29 29) u53 53) u100 100) u117 117),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2876,Z6743,Z2876,Z2876⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4391 u29 29) u45 45),Z7179,(R u7 Z342 7)⟩,⟨(R u7 Z1145 7),Z5015,(R (R Z7764 u28 28) u116 116),(R u7 Z1145 7)⟩,⟨(R u7 Z1992 7),(R (R Z5648 u53 53) u117 117),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3357,Z6813,Z3357,Z3357⟩⟩,⟨⟨Z547,Z4650,(R Z7290 u116 116),Z547⟩,⟨Z1375,Z5241,Z1375,Z1375⟩,⟨Z2246,(R Z5782 u63 63),Z2246,Z2246⟩,⟨Z3566,Z6889,Z3566,Z3566⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z4798 u63 63) u76 76),(R Z7452 u28 28),(R u71 Z733 71)⟩,⟨Z1601,Z5377,Z1601,Z1601⟩,⟨(R (R Z2506 u110 110) u128 128),(R u61 Z5995 61),(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩,⟨Z3794,(R Z6982 u28 28),Z3794,Z3794⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3866,Z7016,(R u65 Z21 65)⟩,⟨Z778,(R (R Z4839 u76 76) u100 100),(R Z7486 u116 116),Z778⟩,⟨Z1649,(R Z5411 u63 63),Z1649,Z1649⟩,⟨Z2620,(R u61 Z6323 61),Z2620,Z2620⟩⟩,⟨⟨Z269,(R Z4218 u107 107),Z7106,Z269⟩,⟨(R u84 Z1004 84),Z4932,Z7663,(R u84 Z1004 84)⟩,⟨Z1835,(R (R Z5563 u29 29) u45 45),Z1835,Z1835⟩,⟨(R u121 Z2961 121),Z6763,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u65 Z421 65),Z4464,Z7216,(R u65 Z421 65)⟩,⟨(R Z1205 u20 20),(R (R Z5038 u53 53) u117 117),Z7799,(R Z1205 u20 20)⟩,⟨Z2053,(R Z5693 u100 100),Z2053,Z2053⟩,⟨Z3428,(R Z6837 u116 116),Z3428,Z3428⟩⟩,⟨⟨Z631,(R (R (R Z4717 u53 53) u63 63) u117 117),Z7340,Z631⟩,⟨(R u84 Z1431 84),(R Z5276 u63 63),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R (R Z2291 u76 76) u107 107),(R Z5818 u45 45),(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,⟨Z3633,Z6912,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z3996 u29 29) u76 76),Z7041,(R u1 Z38 1)⟩,⟨(R Z810 u76 76),(R (R Z4858 u63 63) u76 76),Z7539,(R Z810 u76 76)⟩,⟨Z1712,(R Z5449 u100 100),Z1712,Z1712⟩,⟨Z2667,Z6713,Z2667,Z2667⟩⟩,⟨⟨(R u7 Z312 7),Z4276,(R Z7136 u28 28),(R u7 Z312 7)⟩,⟨Z1070,Z4956,Z7708,Z1070⟩,⟨Z1919,(R Z5591 u100 100),Z1919,Z1919⟩,⟨Z3107,Z6780,Z3107,Z3107⟩⟩,⟨⟨Z459,(R (R Z4512 u63 63) u100 100),(R Z7249 u28 28),Z459⟩,⟨(R u121 Z1276 121),(R Z5196 u100 100),Z7824,(R u121 Z1276 121)⟩,⟨(R u121 Z2119 121),(R (R (R Z5728 u45 45) u53 53) u117 117),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3469,(R Z6854 u116 116),Z3469,Z3469⟩⟩,⟨⟨Z663,(R (R Z4750 u63 63) u76 76),(R Z7393 u116 116),Z663⟩,⟨(R u126 (R u94 Z1539 94) 126),(R (R Z5299 u53 53) u117 117),(R u126 (R u94 Z1539 94) 126),(R u126 (R u94 Z1539 94) 126)⟩,⟨(R (R Z2425 u45 45) u63 63),(R Z5842 u63 63),(R (R Z2425 u45 45) u63 63),(R (R Z2425 u45 45) u63 63)⟩,⟨Z3677,Z6934,Z3677,Z3677⟩⟩⟩,⟨⟨⟨Z87,(R Z4030 u76 76),(R Z7058 u28 28),Z87⟩,⟨Z869,(R (R (R Z4875 u63 63) u76 76) u107 107),(R (R Z7595 u28 28) u116 116),Z869⟩,⟨(R Z1761 u100 100),(R Z5498 u63 63),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R Z2850 u63 63),(R Z6729 u116 116),(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4334 u107 107),Z7158,(R u71 Z330 71)⟩,⟨(R u94 Z1113 94),(R (R Z4993 u100 100) u107 107),(R (R Z7746 u28 28) u116 116),(R u94 Z1113 94)⟩,⟨Z1963,Z5632,Z1963,Z1963⟩,⟨Z3321,Z6799,Z3321,Z3321⟩⟩,⟨⟨Z503,(R Z4598 u107 107),Z7273,Z503⟩,⟨Z1341,Z5217,(R Z7849 u116 116),Z1341⟩,⟨(R (R Z2188 u110 110) u122 122),(R Z5759 u107 107),(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,⟨Z3521,Z6871,Z3521,Z3521⟩⟩,⟨⟨(R Z700 u110 110),(R (R Z4783 u63 63) u76 76),Z7436,(R Z700 u110 110)⟩,⟨Z1585,(R Z5344 u45 45),Z1585,Z1585⟩,⟨Z2463,(R Z5861 u63 63),Z2463,Z2463⟩,⟨Z3759,Z6960,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u84 Z179 84),(R Z4068 u29 29),Z7076,(R u84 Z179 84)⟩,⟨(R Z941 u20 20),(R (R Z4893 u63 63) u76 76),Z7622,(R Z941 u20 20)⟩,⟨Z1819,(R (R Z5533 u29 29) u107 107),Z1819,Z1819⟩,⟨Z2885,Z6747,Z2885,Z2885⟩⟩,⟨⟨(R u71 Z362 71),(R (R (R Z4407 u29 29) u53 53) u117 117),Z7189,(R u71 Z362 71)⟩,⟨(R u71 Z1158 71),Z5019,(R (R Z7768 u28 28) u116 116),(R u71 Z1158 71)⟩,⟨(R u7 Z1997 7),(R Z5661 u100 100),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3375,Z6818,Z3375,Z3375⟩⟩,⟨⟨Z553,Z4674,Z7299,Z553⟩,⟨Z1379,(R Z5248 u100 100),Z1379,Z1379⟩,⟨Z2250,(R Z5788 u63 63),Z2250,Z2250⟩,⟨Z3572,Z6893,Z3572,Z3572⟩⟩,⟨⟨(R u71 Z742 71),(R (R (R Z4814 u29 29) u76 76) u100 100),Z7463,(R u71 Z742 71)⟩,⟨Z1605,(R Z5381 u63 63),Z1605,Z1605⟩,⟨(R u121 Z2547 121),(R u61 (R Z6063 u28 28) 61),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3823,Z6988,Z3823,Z3823⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3830,(R Z6995 u28 28),(R u1 Z7 1)⟩,⟨(R u71 Z751 71),(R (R (R Z4825 u29 29) u63 63) u76 76),Z7469,(R u71 Z751 71)⟩,⟨(R (R Z1630 u30 30) u64 64),(R Z5392 u45 45),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R (R (R Z2582 u49 49) u54 54) u58 58),(R u61 Z6111 61),(R (R (R Z2582 u49 49) u54 54) u58 58),(R (R (R Z2582 u49 49) u54 54) u58 58)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4092 u45 45),Z7083,(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z948 84),(R (R (R Z4899 u53 53) u76 76) u117 117),(R Z7633 u28 28),(R u84 Z948 84)⟩,⟨Z1824,(R Z5546 u29 29),Z1824,Z1824⟩,⟨(R (R Z2902 u54 54) u64 64),Z6752,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4419 u29 29) u63 63),Z7198,(R u71 Z367 71)⟩,⟨(R u71 Z1169 71),(R (R (R Z5025 u53 53) u107 107) u117 117),Z7777,(R u71 Z1169 71)⟩,⟨(R u71 Z2016 71),(R (R Z5671 u63 63) u100 100),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3384,Z6824,Z3384,Z3384⟩⟩,⟨⟨Z564,(R Z4689 u63 63),Z7313,Z564⟩,⟨Z1388,(R Z5256 u100 100),Z1388,Z1388⟩,⟨Z2255,(R (R (R Z5798 u53 53) u107 107) u117 117),Z2255,Z2255⟩,⟨Z3609,(R Z6899 u116 116),Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3907,Z7021,(R u65 Z27 65)⟩,⟨Z784,(R (R Z4844 u76 76) u100 100),(R Z7502 u28 28),Z784⟩,⟨(R u1 Z1672 1),(R Z5416 u63 63),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2652,(R u61 (R Z6411 u28 28) 61),Z2652,Z2652⟩⟩,⟨⟨Z292,(R (R Z4237 u53 53) u117 117),Z7121,Z292⟩,⟨(R u84 Z1017 84),Z4937,Z7672,(R u84 Z1017 84)⟩,⟨Z1840,(R (R Z5576 u29 29) u63 63),Z1840,Z1840⟩,⟨(R u121 Z3046 121),Z6768,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4480 u100 100) u107 107),Z7226,(R u65 Z430 65)⟩,⟨Z1217,Z5044,Z7809,Z1217⟩,⟨Z2070,(R Z5700 u100 100),Z2070,Z2070⟩,⟨Z3439,(R Z6843 u28 28),Z3439,Z3439⟩⟩,⟨⟨Z641,(R Z4735 u76 76),(R Z7356 u28 28),Z641⟩,⟨(R u94 Z1475 94),(R Z5282 u107 107),(R u94 Z1475 94),(R u94 Z1475 94)⟩,⟨Z2334,(R Z5825 u45 45),Z2334,Z2334⟩,⟨Z3649,Z6921,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4006 u76 76),Z7047,(R u1 Z43 1)⟩,⟨(R u65 Z840 65),(R Z4863 u76 76),Z7549,(R u65 Z840 65)⟩,⟨Z1729,(R Z5475 u107 107),Z1729,Z1729⟩,⟨Z2674,Z6718,Z2674,Z2674⟩⟩,⟨⟨(R u71 Z318 71),Z4294,(R Z7143 u116 116),(R u71 Z318 71)⟩,⟨Z1076,(R (R (R Z4975 u29 29) u53 53) u117 117),(R Z7716 u116 116),Z1076⟩,⟨Z1924,Z5601,Z1924,Z1924⟩,⟨Z3254,Z6785,Z3254,Z3254⟩⟩,⟨⟨Z485,(R Z4558 u45 45),(R (R Z7255 u28 28) u116 116),Z485⟩,⟨Z1288,(R (R Z5204 u53 53) u117 117),Z7829,Z1288⟩,⟨(R (R (R Z2159 u41 41) u46 46) u58 58),(R (R Z5747 u53 53) u117 117),(R (R (R Z2159 u41 41) u46 46) u58 58),(R (R (R Z2159 u41 41) u46 46) u58 58)⟩,⟨Z3475,Z6860,Z3475,Z3475⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R Z4772 u76 76) u100 100),(R Z7409 u116 116),(R (R Z678 u30 30) u46 46)⟩,⟨(R u126 (R u94 Z1546 94) 126),(R (R Z5308 u53 53) u117 117),(R u126 (R u94 Z1546 94) 126),(R u126 (R u94 Z1546 94) 126)⟩,⟨Z2435,(R (R (R Z5849 u53 53) u63 63) u117 117),Z2435,Z2435⟩,⟨Z3710,Z6940,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4038 u76 76),Z7063,(R u7 (R u1 Z101 1) 7)⟩,⟨Z897,(R (R Z4880 u45 45) u76 76),Z7604,Z897⟩,⟨Z1770,(R (R Z5504 u53 53) u117 117),Z1770,Z1770⟩,⟨Z2860,Z6736,Z2860,Z2860⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4354 u53 53) u117 117),Z7166,(R u7 Z335 7)⟩,⟨Z1129,(R Z5000 u100 100),(R Z7753 u28 28),Z1129⟩,⟨(R (R Z1976 u110 110) u118 118),(R (R Z5639 u53 53) u117 117),(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨Z3335,Z6805,Z3335,Z3335⟩⟩,⟨⟨Z519,(R Z4612 u107 107),Z7278,Z519⟩,⟨(R (R (R Z1365 u25 25) u28 28) u59 59),(R Z5229 u29 29),(R (R (R Z1365 u25 25) u28 28) u59 59),(R (R (R Z1365 u25 25) u28 28) u59 59)⟩,⟨(R (R Z2210 u41 41) u59 59),(R (R Z5770 u53 53) u117 117),(R (R Z2210 u41 41) u59 59),(R (R Z2210 u41 41) u59 59)⟩,⟨Z3546,(R Z6879 u116 116),Z3546,Z3546⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4791 u45 45) u76 76),(R Z7445 u28 28),(R u7 Z714 7)⟩,⟨Z1591,(R (R Z5362 u63 63) u100 100),Z1591,Z1591⟩,⟨Z2485,(R Z5867 u63 63),Z2485,Z2485⟩,⟨Z3776,Z6970,Z3776,Z3776⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3858,(R Z7000 u28 28),(R u1 Z14 1)⟩,⟨Z764,(R (R Z4830 u45 45) u76 76),Z7473,Z764⟩,⟨(R u94 Z1635 94),(R (R Z5396 u45 45) u63 63),(R u94 Z1635 94),(R u94 Z1635 94)⟩,⟨(R (R (R Z2607 u116 116) u118 118) u122 122),(R u61 Z6151 61),(R (R (R Z2607 u116 116) u118 118) u122 122),(R (R (R Z2607 u116 116) u118 118) u122 122)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4106 u53 53) u117 117),(R Z7093 u116 116),(R u71 (R u65 Z232 65) 71)⟩,⟨Z958,Z4924,(R Z7641 u116 116),Z958⟩,⟨Z1828,(R (R Z5553 u29 29) u107 107),Z1828,Z1828⟩,⟨(R (R (R Z2926 u116 116) u118 118) u128 128),Z6756,(R (R (R Z2926 u116 116) u118 118) u128 128),(R (R (R Z2926 u116 116) u118 118) u128 128)⟩⟩,⟨⟨Z386,(R Z4434 u107 107),Z7203,Z386⟩,⟨(R u71 Z1175 71),(R Z5031 u45 45),Z7781,(R u71 Z1175 71)⟩,⟨(R u71 Z2022 71),(R (R (R (R Z5683 u45 45) u53 53) u100 100) u117 117),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3390,Z6828,Z3390,Z3390⟩⟩,⟨⟨Z599,(R (R Z4696 u53 53) u117 117),(R Z7330 u116 116),Z599⟩,⟨Z1392,Z5265,Z1392,Z1392⟩,⟨Z2259,(R (R (R Z5803 u53 53) u107 107) u117 117),Z2259,Z2259⟩,⟨Z3615,Z6904,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z3976 u76 76),Z7031,(R u65 Z31 65)⟩,⟨Z800,(R (R (R Z4848 u63 63) u76 76) u100 100),(R Z7510 u116 116),Z800⟩,⟨(R u65 Z1694 65),(R Z5426 u29 29),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2658,(R u61 (R Z6555 u28 28) 61),Z2658,Z2658⟩⟩,⟨⟨Z296,Z4248,Z7127,Z296⟩,⟨(R (R u84 Z1021 84) u116 116),Z4946,(R Z7693 u28 28),(R (R u84 Z1021 84) u116 116)⟩,⟨Z1871,(R (R (R Z5581 u29 29) u53 53) u117 117),Z1871,Z1871⟩,⟨(R u121 Z3059 121),Z6772,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z443,(R (R (R Z4498 u53 53) u100 100) u117 117),(R Z7236 u116 116),Z443⟩,⟨(R u84 Z1225 84),(R Z5050 u63 63),(R Z7815 u116 116),(R u84 Z1225 84)⟩,⟨(R Z2077 u100 100),(R Z5705 u100 100),(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨Z3446,(R Z6847 u28 28),Z3446,Z3446⟩⟩,⟨⟨Z649,(R (R Z4742 u76 76) u107 107),Z7367,Z649⟩,⟨Z1485,(R (R (R Z5288 u45 45) u53 53) u117 117),Z1485,Z1485⟩,⟨(R (R Z2344 u110 110) u125 125),(R (R (R Z5832 u45 45) u53 53) u117 117),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3661,Z6925,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4014 u76 76) u107 107),(R Z7051 u116 116),(R u65 Z65 65)⟩,⟨(R u65 Z849 65),(R (R Z4867 u63 63) u76 76),(R Z7564 u116 116),(R u65 Z849 65)⟩,⟨Z1746,(R Z5483 u45 45),Z1746,Z1746⟩,⟨Z2683,Z6722,Z2683,Z2683⟩⟩,⟨⟨(R u71 Z322 71),Z4306,(R Z7150 u116 116),(R u71 Z322 71)⟩,⟨Z1088,(R Z4983 u45 45),Z7729,Z1088⟩,⟨Z1937,(R (R Z5613 u53 53) u117 117),Z1937,Z1937⟩,⟨(R (R Z3258 u125 125) u128 128),Z6789,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨(R Z489 u76 76),(R (R Z4574 u53 53) u117 117),Z7265,(R Z489 u76 76)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5208 u29 29),(R Z7838 u116 116),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2164,(R Z5751 u63 63),Z2164,Z2164⟩,⟨Z3500,Z6864,Z3500,Z3500⟩⟩,⟨⟨Z683,(R (R Z4776 u45 45) u76 76),Z7416,Z683⟩,⟨Z1559,Z5317,Z1559,Z1559⟩,⟨(R Z2448 u107 107),Z5854,(R Z2448 u107 107),(R Z2448 u107 107)⟩,⟨Z3716,(R Z6944 u116 116),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4046 u63 63) u76 76),Z7067,(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z906 84),(R (R (R Z4885 u53 53) u76 76) u117 117),Z7612,(R u84 Z906 84)⟩,⟨Z1790,(R (R (R Z5517 u29 29) u53 53) u117 117),Z1790,Z1790⟩,⟨(R Z2873 u117 117),Z6740,(R Z2873 u117 117),(R Z2873 u117 117)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4376 u29 29) u100 100),Z7173,(R u7 Z339 7)⟩,⟨(R u7 Z1139 7),(R Z5011 u63 63),(R Z7759 u28 28),(R u7 Z1139 7)⟩,⟨(R u7 Z1986 7),Z5644,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3352,Z6810,Z3352,Z3352⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R (R (R Z4635 u45 45) u53 53) u117 117),(R Z7285 u116 116),(R (R Z543 u76 76) u107 107)⟩,⟨Z1372,(R Z5233 u29 29),Z1372,Z1372⟩,⟨Z2243,(R (R Z5775 u53 53) u117 117),Z2243,Z2243⟩,⟨Z3551,Z6885,Z3551,Z3551⟩⟩,⟨⟨(R u7 Z722 7),(R (R (R Z4795 u53 53) u76 76) u117 117),(R Z7449 u28 28),(R u7 Z722 7)⟩,⟨Z1597,(R Z5373 u107 107),Z1597,Z1597⟩,⟨(R (R Z2501 u110 110) u128 128),(R u61 Z5959 61),(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩,⟨Z3783,Z6976,Z3783,Z3783⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3862,Z7009,(R u1 Z18 1)⟩,⟨Z775,(R Z4835 u76 76),(R Z7481 u116 116),Z775⟩,⟨(R u94 Z1643 94),Z5406,(R u94 Z1643 94),(R u94 Z1643 94)⟩,⟨(R (R (R Z2612 u116 116) u118 118) u122 122),(R u61 Z6215 61),(R (R (R Z2612 u116 116) u118 118) u122 122),(R (R (R Z2612 u116 116) u118 118) u122 122)⟩⟩,⟨⟨Z263,Z4196,Z7100,Z263⟩,⟨(R u84 Z999 84),(R Z4929 u45 45),(R Z7651 u28 28),(R u84 Z999 84)⟩,⟨Z1832,(R (R (R Z5558 u29 29) u63 63) u107 107),Z1832,Z1832⟩,⟨(R u121 Z2955 121),Z6760,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4455 u53 53) u117 117),Z7210,(R u1 Z398 1)⟩,⟨Z1197,(R (R Z5035 u45 45) u63 63),(R Z7796 u116 116),Z1197⟩,⟨Z2042,(R (R (R Z5689 u53 53) u100 100) u117 117),Z2042,Z2042⟩,⟨Z3424,Z6833,Z3424,Z3424⟩⟩,⟨⟨(R (R Z625 u29 29) u45 45),(R Z4708 u63 63),Z7336,(R (R Z625 u29 29) u45 45)⟩,⟨(R u84 Z1425 84),Z5272,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2280,(R (R (R Z5812 u53 53) u107 107) u117 117),Z2280,Z2280⟩,⟨Z3619,Z6909,Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z35,(R Z3988 u76 76),Z7037,Z35⟩,⟨(R Z807 u76 76),(R (R (R Z4855 u53 53) u76 76) u117 117),(R Z7520 u116 116),(R Z807 u76 76)⟩,⟨(R u65 Z1701 65),(R Z5435 u45 45),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2662 u116 116),(R (R u61 Z6647 61) u116 116),(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4266 u100 100),(R Z7132 u28 28),(R u7 Z308 7)⟩,⟨(R Z1046 u53 53),Z4950,Z7701,(R Z1046 u53 53)⟩,⟨Z1899,(R (R Z5586 u29 29) u63 63),Z1899,Z1899⟩,⟨(R (R (R (R Z3093 u28 28) u58 58) u59 59) u64 64),Z6776,(R (R (R (R Z3093 u28 28) u58 58) u59 59) u64 64),(R (R (R (R Z3093 u28 28) u58 58) u59 59) u64 64)⟩⟩,⟨⟨Z453,(R (R Z4509 u63 63) u100 100),Z7244,Z453⟩,⟨Z1232,Z5054,(R Z7821 u116 116),Z1232⟩,⟨(R Z2082 u100 100),(R (R (R Z5721 u53 53) u107 107) u117 117),(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨Z3454,Z6851,Z3454,Z3454⟩⟩,⟨⟨Z653,(R (R (R Z4747 u53 53) u76 76) u117 117),Z7377,Z653⟩,⟨(R u126 (R u94 Z1533 94) 126),Z5295,(R u126 (R u94 Z1533 94) 126),(R u126 (R u94 Z1533 94) 126)⟩,⟨Z2401,(R (R Z5837 u45 45) u63 63),Z2401,Z2401⟩,⟨Z3670,(R Z6930 u116 116),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4022 u76 76),Z7055,(R u65 Z69 65)⟩,⟨(R u65 Z856 65),(R (R Z4871 u76 76) u107 107),(R Z7592 u28 28),(R u65 Z856 65)⟩,⟨Z1758,Z5494,Z1758,Z1758⟩,⟨(R Z2692 u20 20),Z6726,(R Z2692 u20 20),(R Z2692 u20 20)⟩⟩,⟨⟨(R u71 Z327 71),Z4320,Z7155,(R u71 Z327 71)⟩,⟨(R u94 Z1104 94),Z4988,(R Z7742 u28 28),(R u94 Z1104 94)⟩,⟨Z1951,(R Z5626 u45 45),Z1951,Z1951⟩,⟨Z3318,Z6793,Z3318,Z3318⟩⟩,⟨⟨Z493,(R Z4594 u107 107),Z7269,Z493⟩,⟨Z1328,(R Z5214 u45 45),Z7845,Z1328⟩,⟨(R (R Z2183 u110 110) u122 122),(R Z5755 u107 107),(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,⟨Z3506,Z6868,Z3506,Z3506⟩⟩,⟨⟨(R u94 Z690 94),(R (R (R Z4780 u53 53) u76 76) u117 117),Z7427,(R u94 Z690 94)⟩,⟨Z1580,(R Z5334 u29 29),Z1580,Z1580⟩,⟨(R Z2453 u107 107),(R (R Z5858 u53 53) u117 117),(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨Z3754,Z6955,Z3754,Z3754⟩⟩⟩,⟨⟨⟨Z163,Z4060,Z7073,Z163⟩,⟨Z935,(R (R (R Z4890 u53 53) u76 76) u117 117),(R Z7616 u116 116),Z935⟩,⟨(R (R Z1815 u100 100) u107 107),(R (R Z5529 u29 29) u100 100),(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨(R Z2877 u117 117),Z6744,(R Z2877 u117 117),(R Z2877 u117 117)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4392 u29 29) u45 45),Z7181,(R u7 Z343 7)⟩,⟨(R u7 Z1146 7),Z5016,(R Z7765 u28 28),(R u7 Z1146 7)⟩,⟨(R u7 Z1993 7),(R (R (R Z5649 u53 53) u63 63) u117 117),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3359,Z6814,Z3359,Z3359⟩⟩,⟨⟨Z548,Z4654,Z7295,Z548⟩,⟨Z1376,Z5242,Z1376,Z1376⟩,⟨Z2247,(R (R Z5783 u53 53) u117 117),Z2247,Z2247⟩,⟨Z3568,Z6890,Z3568,Z3568⟩⟩,⟨⟨(R u71 Z736 71),(R Z4802 u76 76),Z7457,(R u71 Z736 71)⟩,⟨Z1602,(R (R Z5378 u53 53) u117 117),Z1602,Z1602⟩,⟨(R u121 Z2535 121),(R u61 Z6003 61),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3795,Z6983,Z3795,Z3795⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3868,Z7017,(R u65 Z22 65)⟩,⟨Z779,(R (R (R Z4840 u76 76) u100 100) u107 107),(R Z7488 u116 116),Z779⟩,⟨(R Z1657 u128 128),(R (R Z5412 u53 53) u117 117),(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨Z2623,(R u61 Z6331 61),Z2623,Z2623⟩⟩,⟨⟨Z270,(R Z4220 u107 107),Z7107,Z270⟩,⟨(R u84 Z1007 84),(R (R Z4933 u53 53) u117 117),Z7668,(R u84 Z1007 84)⟩,⟨Z1836,(R (R Z5564 u29 29) u45 45),Z1836,Z1836⟩,⟨(R u121 Z2962 121),Z6764,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4468 u63 63),(R Z7217 u28 28),(R u65 Z422 65)⟩,⟨(R Z1207 u20 20),Z5039,Z7800,(R Z1207 u20 20)⟩,⟨Z2055,(R (R (R Z5694 u53 53) u100 100) u117 117),Z2055,Z2055⟩,⟨Z3430,(R Z6839 u28 28),Z3430,Z3430⟩⟩,⟨⟨Z632,(R (R (R Z4719 u53 53) u63 63) u117 117),Z7342,Z632⟩,⟨(R u84 Z1435 84),(R (R Z5277 u45 45) u107 107),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R (R (R Z2292 u76 76) u100 100) u107 107),(R (R (R Z5819 u45 45) u53 53) u117 117),(R (R (R Z2292 u76 76) u100 100) u107 107),(R (R (R Z2292 u76 76) u100 100) u107 107)⟩,⟨Z3642,Z6913,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z3998 u76 76),Z7042,(R u1 Z39 1)⟩,⟨Z811,(R (R Z4859 u76 76) u107 107),Z7541,Z811⟩,⟨Z1713,(R (R (R Z5450 u53 53) u100 100) u117 117),Z1713,Z1713⟩,⟨Z2668,Z6714,Z2668,Z2668⟩⟩,⟨⟨(R u7 Z314 7),(R Z4278 u107 107),Z7138,(R u7 Z314 7)⟩,⟨(R Z1072 u117 117),(R (R Z4962 u53 53) u117 117),(R Z7710 u116 116),(R Z1072 u117 117)⟩,⟨(R Z1920 u117 117),(R Z5593 u100 100),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R (R (R Z3118 u116 116) u122 122) u128 128),Z6781,(R (R (R Z3118 u116 116) u122 122) u128 128),(R (R (R Z3118 u116 116) u122 122) u128 128)⟩⟩,⟨⟨Z462,(R Z4520 u107 107),(R Z7250 u28 28),Z462⟩,⟨(R u121 Z1277 121),Z5197,(R Z7825 u116 116),(R u121 Z1277 121)⟩,⟨(R u121 Z2126 121),(R Z5729 u45 45),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3470,Z6856,Z3470,Z3470⟩⟩,⟨⟨(R Z673 u30 30),(R Z4768 u76 76),Z7398,(R Z673 u30 30)⟩,⟨(R u126 (R u94 Z1541 94) 126),Z5300,(R u126 (R u94 Z1541 94) 126),(R u126 (R u94 Z1541 94) 126)⟩,⟨(R Z2426 u63 63),(R (R Z5843 u53 53) u117 117),(R Z2426 u63 63),(R Z2426 u63 63)⟩,⟨Z3689,(R Z6936 u28 28),Z3689,Z3689⟩⟩⟩,⟨⟨⟨Z88,(R Z4032 u76 76),Z7059,Z88⟩,⟨Z882,(R (R Z4876 u45 45) u76 76),(R Z7596 u28 28),Z882⟩,⟨(R Z1762 u100 100),(R (R Z5499 u53 53) u117 117),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2856,Z6731,Z2856,Z2856⟩⟩,⟨⟨(R u71 Z331 71),Z4342,Z7160,(R u71 Z331 71)⟩,⟨Z1114,(R (R Z4994 u45 45) u100 100),(R Z7749 u28 28),Z1114⟩,⟨(R (R Z1971 u110 110) u118 118),Z5633,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨Z3322,Z6800,Z3322,Z3322⟩⟩,⟨⟨Z509,(R Z4600 u107 107),Z7274,Z509⟩,⟨Z1358,(R (R Z5218 u53 53) u117 117),(R Z7851 u116 116),Z1358⟩,⟨Z2194,(R (R Z5760 u63 63) u107 107),Z2194,Z2194⟩,⟨Z3524,Z6874,Z3524,Z3524⟩⟩,⟨⟨Z705,(R Z4784 u76 76),Z7437,Z705⟩,⟨Z1586,(R (R Z5348 u53 53) u117 117),Z1586,Z1586⟩,⟨(R (R Z2475 u46 46) u64 64),(R (R Z5863 u53 53) u117 117),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3760,Z6964,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z4082,Z7077,(R (R Z189 u76 76) u100 100)⟩,⟨(R Z942 u20 20),(R (R (R Z4894 u53 53) u76 76) u117 117),(R Z7625 u116 116),(R Z942 u20 20)⟩,⟨Z1820,(R (R (R Z5538 u29 29) u53 53) u117 117),Z1820,Z1820⟩,⟨Z2888,Z6748,Z2888,Z2888⟩⟩,⟨⟨(R u71 Z363 71),(R (R (R Z4408 u29 29) u53 53) u117 117),(R Z7192 u28 28),(R u71 Z363 71)⟩,⟨(R u71 Z1161 71),(R Z5020 u63 63),Z7769,(R u71 Z1161 71)⟩,⟨(R u71 Z2007 71),(R (R Z5663 u100 100) u107 107),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3376,Z6820,Z3376,Z3376⟩⟩,⟨⟨Z555,Z4676,Z7300,Z555⟩,⟨Z1384,(R (R Z5249 u100 100) u107 107),Z1384,Z1384⟩,⟨Z2251,(R (R Z5789 u45 45) u107 107),Z2251,Z2251⟩,⟨Z3575,Z6894,Z3575,Z3575⟩⟩,⟨⟨(R u71 Z745 71),(R (R (R Z4818 u29 29) u45 45) u76 76),Z7464,(R u71 Z745 71)⟩,⟨Z1606,(R (R Z5382 u45 45) u107 107),Z1606,Z1606⟩,⟨(R u121 Z2548 121),(R u61 Z6075 61),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3824,(R Z6990 u116 116),Z3824,Z3824⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3831,(R Z6996 u28 28),(R u1 Z9 1)⟩,⟨Z754,(R (R Z4826 u76 76) u100 100),Z7470,Z754⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z5393 u45 45) u53 53) u117 117),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R (R (R Z2585 u49 49) u54 54) u58 58),(R u61 Z6115 61),(R (R (R Z2585 u49 49) u54 54) u58 58),(R (R (R Z2585 u49 49) u54 54) u58 58)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4094,Z7084,(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z950 84),(R (R (R (R Z4900 u53 53) u63 63) u76 76) u117 117),Z7634,(R u84 Z950 84)⟩,⟨Z1825,(R (R (R Z5547 u29 29) u53 53) u117 117),Z1825,Z1825⟩,⟨(R (R Z2904 u54 54) u64 64),Z6753,(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4420 u29 29) u63 63),Z7199,(R u71 Z368 71)⟩,⟨(R u71 Z1171 71),(R Z5027 u107 107),Z7778,(R u71 Z1171 71)⟩,⟨(R u71 Z2018 71),(R (R Z5673 u100 100) u107 107),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3385,Z6825,Z3385,Z3385⟩⟩,⟨⟨(R Z569 u28 28),(R Z4691 u63 63),(R Z7318 u116 116),(R Z569 u28 28)⟩,⟨Z1389,(R Z5259 u107 107),Z1389,Z1389⟩,⟨Z2256,(R Z5799 u107 107),Z2256,Z2256⟩,⟨Z3610,Z6900,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3947,(R Z7025 u116 116),(R u65 Z28 65)⟩,⟨Z788,(R (R (R (R Z4845 u53 53) u76 76) u100 100) u117 117),Z7503,Z788⟩,⟨(R (R Z1680 u41 41) u49 49),(R Z5418 u29 29),(R (R Z1680 u41 41) u49 49),(R (R Z1680 u41 41) u49 49)⟩,⟨Z2655,(R u61 (R Z6455 u28 28) 61),Z2655,Z2655⟩⟩,⟨⟨Z293,(R (R Z4239 u53 53) u117 117),Z7123,Z293⟩,⟨(R (R u84 Z1018 84) u116 116),(R Z4938 u29 29),(R Z7683 u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1842,(R (R (R Z5577 u29 29) u53 53) u117 117),Z1842,Z1842⟩,⟨(R u121 Z3048 121),(R Z6769 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4484 u45 45) u100 100),Z7227,(R u65 Z431 65)⟩,⟨(R u84 Z1219 84),(R Z5046 u63 63),(R Z7810 u116 116),(R u84 Z1219 84)⟩,⟨Z2071,(R (R (R Z5702 u53 53) u100 100) u117 117),Z2071,Z2071⟩,⟨Z3441,(R Z6844 u28 28),Z3441,Z3441⟩⟩,⟨⟨Z644,(R Z4736 u76 76),(R Z7358 u28 28),Z644⟩,⟨(R u94 Z1476 94),(R Z5283 u107 107),(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨Z2336,(R (R Z5827 u45 45) u63 63),Z2336,Z2336⟩,⟨Z3651,(R Z6922 u28 28),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4008 u76 76),Z7048,(R u65 Z62 65)⟩,⟨(R u65 Z843 65),(R (R (R Z4864 u53 53) u76 76) u117 117),(R Z7550 u116 116),(R u65 Z843 65)⟩,⟨Z1734,(R (R (R Z5477 u53 53) u107 107) u117 117),Z1734,Z1734⟩,⟨Z2677,Z6719,Z2677,Z2677⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4298 u53 53) u117 117),Z7145,(R u71 Z319 71)⟩,⟨Z1077,(R Z4977 u29 29),Z7723,Z1077⟩,⟨Z1925,(R (R Z5604 u53 53) u117 117),Z1925,Z1925⟩,⟨Z3255,Z6786,Z3255,Z3255⟩⟩,⟨⟨Z486,Z4562,(R Z7256 u28 28),Z486⟩,⟨(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58),Z5205,(R Z7830 u116 116),(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58)⟩,⟨(R (R Z2160 u41 41) u58 58),(R (R Z5748 u53 53) u117 117),(R (R Z2160 u41 41) u58 58),(R (R Z2160 u41 41) u58 58)⟩,⟨Z3489,(R Z6861 u116 116),Z3489,Z3489⟩⟩,⟨⟨Z679,(R Z4773 u76 76),Z7411,Z679⟩,⟨(R u94 Z1547 94),(R (R (R Z5309 u53 53) u63 63) u117 117),(R u94 Z1547 94),(R u94 Z1547 94)⟩,⟨Z2437,Z5850,Z2437,Z2437⟩,⟨Z3712,Z6941,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4040 u76 76),Z7064,(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z902 84),(R (R (R Z4882 u45 45) u63 63) u76 76),Z7605,(R u84 Z902 84)⟩,⟨Z1773,(R (R (R Z5505 u53 53) u63 63) u117 117),Z1773,Z1773⟩,⟨Z2868,Z6737,Z2868,Z2868⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4356 u53 53) u117 117),(R Z7168 u116 116),(R u7 Z336 7)⟩,⟨(R u7 Z1132 7),(R (R Z5001 u63 63) u100 100),(R Z7754 u28 28),(R u7 Z1132 7)⟩,⟨Z1977,Z5640,Z1977,Z1977⟩,⟨Z3337,Z6806,Z3337,Z3337⟩⟩,⟨⟨Z531,(R Z4614 u107 107),Z7280,Z531⟩,⟨Z1368,(R Z5230 u29 29),Z1368,Z1368⟩,⟨(R (R Z2212 u41 41) u59 59),Z5772,(R (R Z2212 u41 41) u59 59),(R (R Z2212 u41 41) u59 59)⟩,⟨Z3547,Z6880,Z3547,Z3547⟩⟩,⟨⟨(R u7 Z716 7),(R Z4792 u76 76),(R Z7446 u28 28),(R u7 Z716 7)⟩,⟨Z1592,(R (R Z5369 u53 53) u117 117),Z1592,Z1592⟩,⟨Z2487,(R (R Z5869 u53 53) u117 117),Z2487,Z2487⟩,⟨Z3778,(R Z6972 u28 28),Z3778,Z3778⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3859,Z7002,(R u1 Z15 1)⟩,⟨Z770,(R Z4832 u76 76),Z7475,Z770⟩,⟨Z1637,(R (R Z5399 u53 53) u117 117),Z1637,Z1637⟩,⟨(R (R (R Z2608 u116 116) u118 118) u122 122),(R u61 Z6155 61),(R (R (R Z2608 u116 116) u118 118) u122 122),(R (R (R Z2608 u116 116) u118 118) u122 122)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4107 u53 53) u117 117),Z7094,(R u71 (R u65 Z233 65) 71)⟩,⟨Z969,(R Z4925 u100 100),(R Z7645 u28 28),Z969⟩,⟨Z1829,(R (R Z5554 u29 29) u107 107),Z1829,Z1829⟩,⟨(R (R Z2928 u118 118) u128 128),Z6757,(R (R Z2928 u118 118) u128 128),(R (R Z2928 u118 118) u128 128)⟩⟩,⟨⟨Z387,Z4446,Z7204,Z387⟩,⟨Z1182,(R (R (R Z5032 u45 45) u53 53) u117 117),(R Z7789 u116 116),Z1182⟩,⟨(R u71 Z2023 71),(R (R Z5684 u45 45) u100 100),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3413,(R Z6829 u28 28),Z3413,Z3413⟩⟩,⟨⟨(R Z620 u29 29),Z4698,Z7332,(R Z620 u29 29)⟩,⟨Z1393,(R Z5267 u63 63),Z1393,Z1393⟩,⟨Z2260,(R (R Z5806 u63 63) u107 107),Z2260,Z2260⟩,⟨Z3616,Z6905,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z3982 u76 76),(R Z7032 u116 116),(R u65 Z32 65)⟩,⟨Z804,(R Z4849 u76 76),Z7513,Z804⟩,⟨(R u65 Z1695 65),(R (R (R Z5427 u29 29) u53 53) u117 117),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2659,(R (R u61 (R Z6563 u28 28) 61) u116 116),Z2659,Z2659⟩⟩,⟨⟨Z297,(R Z4260 u29 29),(R Z7129 u28 28),Z297⟩,⟨(R (R u84 Z1022 84) u116 116),Z4947,(R Z7694 u28 28),(R (R u84 Z1022 84) u116 116)⟩,⟨(R Z1893 u45 45),(R (R (R Z5582 u29 29) u53 53) u117 117),(R Z1893 u45 45),(R Z1893 u45 45)⟩,⟨(R Z3069 u107 107),Z6773,(R Z3069 u107 107),(R Z3069 u107 107)⟩⟩,⟨⟨Z446,(R (R (R Z4499 u53 53) u100 100) u117 117),(R Z7238 u28 28),Z446⟩,⟨(R u84 Z1226 84),(R (R Z5051 u53 53) u117 117),Z7818,(R u84 Z1226 84)⟩,⟨(R Z2078 u100 100),(R (R Z5706 u63 63) u100 100),(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨Z3447,Z6848,Z3447,Z3447⟩⟩,⟨⟨Z650,(R (R Z4743 u45 45) u76 76),Z7370,Z650⟩,⟨Z1487,Z5292,Z1487,Z1487⟩,⟨(R (R Z2345 u110 110) u125 125),(R (R (R Z5833 u45 45) u53 53) u117 117),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3663,Z6926,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4016 u76 76) u107 107),Z7052,(R u65 Z66 65)⟩,⟨(R u65 Z851 65),(R (R (R Z4868 u45 45) u76 76) u107 107),Z7571,(R u65 Z851 65)⟩,⟨Z1755,(R (R (R Z5484 u45 45) u53 53) u117 117),Z1755,Z1755⟩,⟨(R Z2688 u20 20),Z6723,(R Z2688 u20 20),(R Z2688 u20 20)⟩⟩,⟨⟨(R u71 Z324 71),Z4308,Z7152,(R u71 Z324 71)⟩,⟨(R (R Z1100 u30 30) u54 54),Z4985,(R Z7737 u28 28),(R (R Z1100 u30 30) u54 54)⟩,⟨(R (R Z1948 u46 46) u54 54),(R (R Z5617 u45 45) u107 107),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R (R Z3259 u125 125) u128 128),Z6790,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R Z490 u76 76),(R (R Z4576 u53 53) u117 117),Z7266,(R Z490 u76 76)⟩,⟨Z1322,(R Z5210 u100 100),(R Z7840 u116 116),Z1322⟩,⟨Z2166,(R Z5752 u63 63),Z2166,Z2166⟩,⟨Z3501,Z6865,Z3501,Z3501⟩⟩,⟨⟨(R u94 Z684 94),(R Z4777 u76 76),Z7418,(R u94 Z684 94)⟩,⟨(R Z1574 u29 29),(R Z5319 u45 45),(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨(R Z2449 u107 107),Z5855,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3719,Z6950,Z3719,Z3719⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4048 u63 63) u76 76),Z7069,Z141⟩,⟨Z915,(R Z4886 u76 76),Z7613,Z915⟩,⟨Z1791,(R Z5518 u29 29),Z1791,Z1791⟩,⟨(R Z2874 u117 117),Z6741,(R Z2874 u117 117),(R Z2874 u117 117)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4384 u29 29),Z7176,(R u7 Z340 7)⟩,⟨(R u7 Z1141 7),(R Z5012 u107 107),(R (R Z7761 u28 28) u116 116),(R u7 Z1141 7)⟩,⟨(R u7 Z1987 7),(R Z5646 u63 63),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3353,Z6811,Z3353,Z3353⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R (R (R Z4636 u45 45) u53 53) u117 117),Z7287,(R (R Z544 u76 76) u107 107)⟩,⟨Z1373,(R (R Z5234 u29 29) u63 63),Z1373,Z1373⟩,⟨Z2244,(R Z5778 u63 63),Z2244,Z2244⟩,⟨Z3563,Z6886,Z3563,Z3563⟩⟩,⟨⟨(R u7 Z723 7),(R Z4796 u76 76),(R Z7450 u28 28),(R u7 Z723 7)⟩,⟨Z1598,(R Z5374 u45 45),Z1598,Z1598⟩,⟨(R (R Z2503 u110 110) u128 128),(R u61 Z5963 61),(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,⟨Z3789,Z6978,Z3789,Z3789⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3863,Z7011,(R u65 Z19 65)⟩,⟨Z776,(R (R Z4837 u63 63) u76 76),Z7483,Z776⟩,⟨(R u94 Z1644 94),(R Z5407 u63 63),(R u94 Z1644 94),(R u94 Z1644 94)⟩,⟨Z2613,(R (R u61 Z6227 61) u116 116),Z2613,Z2613⟩⟩,⟨⟨Z267,(R Z4200 u29 29),Z7103,Z267⟩,⟨(R u84 Z1001 84),Z4930,Z7660,(R u84 Z1001 84)⟩,⟨Z1833,(R (R Z5561 u29 29) u45 45),Z1833,Z1833⟩,⟨(R u121 Z2956 121),Z6761,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4456 u53 53) u117 117),(R Z7213 u116 116),(R u65 Z415 65)⟩,⟨Z1198,Z5036,Z7797,Z1198⟩,⟨Z2044,(R Z5691 u100 100),Z2044,Z2044⟩,⟨Z3425,Z6834,Z3425,Z3425⟩⟩,⟨⟨Z626,(R (R Z4711 u53 53) u117 117),Z7337,Z626⟩,⟨Z1427,(R (R Z5273 u53 53) u117 117),Z1427,Z1427⟩,⟨(R (R Z2289 u100 100) u107 107),(R (R (R (R Z5813 u53 53) u63 63) u107 107) u117 117),(R (R Z2289 u100 100) u107 107),(R (R Z2289 u100 100) u107 107)⟩,⟨Z3620,Z6910,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z3990 u76 76),Z7038,(R u1 Z36 1)⟩,⟨Z808,(R Z4856 u76 76),(R Z7527 u28 28),Z808⟩,⟨(R u65 Z1703 65),(R (R Z5439 u53 53) u117 117),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2663 u116 116),(R u61 Z6675 61),(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4268 u100 100),(R Z7133 u28 28),(R u7 Z309 7)⟩,⟨(R (R Z1049 u29 29) u53 53),(R Z4951 u63 63),Z7705,(R (R Z1049 u29 29) u53 53)⟩,⟨Z1902,(R Z5588 u100 100),Z1902,Z1902⟩,⟨(R (R (R (R Z3094 u28 28) u58 58) u59 59) u64 64),(R Z6777 u116 116),(R (R (R (R Z3094 u28 28) u58 58) u59 59) u64 64),(R (R (R (R Z3094 u28 28) u58 58) u59 59) u64 64)⟩⟩,⟨⟨Z456,(R (R Z4510 u63 63) u100 100),(R Z7246 u116 116),Z456⟩,⟨(R u121 Z1265 121),(R Z5055 u63 63),Z7822,(R u121 Z1265 121)⟩,⟨(R u121 Z2115 121),(R Z5723 u107 107),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3455,Z6852,Z3455,Z3455⟩⟩,⟨⟨Z654,(R Z4748 u76 76),Z7378,Z654⟩,⟨(R u126 (R u94 Z1535 94) 126),Z5296,(R u126 (R u94 Z1535 94) 126),(R u126 (R u94 Z1535 94) 126)⟩,⟨(R Z2423 u45 45),Z5838,(R Z2423 u45 45),(R Z2423 u45 45)⟩,⟨Z3674,Z6931,Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4026 u76 76),Z7056,(R u65 Z70 65)⟩,⟨Z859,(R (R (R (R Z4872 u53 53) u76 76) u107 107) u117 117),(R Z7593 u28 28),Z859⟩,⟨(R Z1759 u100 100),(R (R Z5495 u53 53) u117 117),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2825,Z6727,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z328 71),(R Z4322 u100 100),(R Z7156 u116 116),(R u71 Z328 71)⟩,⟨(R u94 Z1107 94),(R Z4990 u63 63),(R Z7743 u28 28),(R u94 Z1107 94)⟩,⟨Z1954,(R (R (R Z5628 u45 45) u53 53) u117 117),Z1954,Z1954⟩,⟨Z3319,Z6794,Z3319,Z3319⟩⟩,⟨⟨Z497,(R Z4595 u107 107),(R Z7270 u116 116),Z497⟩,⟨(R u94 Z1331 94),Z5215,(R Z7846 u116 116),(R u94 Z1331 94)⟩,⟨(R (R Z2185 u110 110) u122 122),(R Z5756 u107 107),(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,⟨Z3517,Z6869,Z3517,Z3517⟩⟩,⟨⟨(R u94 Z692 94),(R Z4781 u76 76),Z7429,(R u94 Z692 94)⟩,⟨Z1583,(R (R (R Z5336 u29 29) u53 53) u117 117),Z1583,Z1583⟩,⟨Z2454,(R (R (R Z5859 u53 53) u63 63) u117 117),Z2454,Z2454⟩,⟨Z3756,(R Z6957 u116 116),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4062,Z7074,(R Z164 u20 20)⟩,⟨(R Z938 u20 20),(R Z4891 u76 76),Z7617,(R Z938 u20 20)⟩,⟨(R (R Z1816 u100 100) u107 107),(R (R Z5530 u29 29) u100 100),(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨Z2878,Z6745,Z2878,Z2878⟩⟩,⟨⟨(R u7 Z344 7),(R Z4400 u29 29),Z7184,(R u7 Z344 7)⟩,⟨(R u7 Z1148 7),(R (R Z5017 u53 53) u117 117),(R (R Z7766 u28 28) u116 116),(R u7 Z1148 7)⟩,⟨(R u7 Z1995 7),(R Z5652 u63 63),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3372,(R Z6816 u116 116),Z3372,Z3372⟩⟩,⟨⟨Z550,(R (R Z4659 u53 53) u117 117),(R Z7297 u28 28),Z550⟩,⟨Z1377,(R (R Z5243 u53 53) u117 117),Z1377,Z1377⟩,⟨Z2248,(R (R Z5784 u53 53) u117 117),Z2248,Z2248⟩,⟨Z3569,(R Z6891 u28 28),Z3569,Z3569⟩⟩,⟨⟨(R u71 Z739 71),(R Z4803 u76 76),(R Z7459 u116 116),(R u71 Z739 71)⟩,⟨Z1603,Z5379,Z1603,Z1603⟩,⟨(R u121 Z2541 121),(R (R u61 Z6023 61) u116 116),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3799,Z6985,Z3799,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3875,Z7018,(R u65 Z23 65)⟩,⟨Z780,(R (R (R Z4841 u45 45) u76 76) u100 100),Z7494,Z780⟩,⟨Z1659,(R (R Z5413 u53 53) u117 117),Z1659,Z1659⟩,⟨Z2632,(R u61 Z6335 61),Z2632,Z2632⟩⟩,⟨⟨Z272,Z4226,(R Z7108 u28 28),Z272⟩,⟨(R u84 Z1008 84),Z4934,Z7669,(R u84 Z1008 84)⟩,⟨Z1837,(R (R (R Z5568 u29 29) u53 53) u117 117),Z1837,Z1837⟩,⟨(R u121 Z2963 121),Z6765,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4472 u100 100),Z7220,(R u65 Z424 65)⟩,⟨(R u84 Z1209 84),(R Z5041 u63 63),(R Z7801 u116 116),(R u84 Z1209 84)⟩,⟨Z2058,(R Z5695 u100 100),Z2058,Z2058⟩,⟨Z3433,(R Z6840 u28 28),Z3433,Z3433⟩⟩,⟨⟨Z635,Z4724,Z7349,Z635⟩,⟨(R u84 Z1438 84),(R Z5278 u107 107),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R (R (R Z2293 u76 76) u100 100) u107 107),(R Z5820 u45 45),(R (R (R Z2293 u76 76) u100 100) u107 107),(R (R (R Z2293 u76 76) u100 100) u107 107)⟩,⟨Z3644,(R Z6915 u116 116),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z3999 u76 76),(R Z7043 u28 28),(R u1 Z40 1)⟩,⟨(R u1 Z814 1),(R (R Z4860 u45 45) u76 76),(R Z7544 u116 116),(R u1 Z814 1)⟩,⟨Z1723,(R (R Z5460 u53 53) u117 117),Z1723,Z1723⟩,⟨Z2669,Z6715,Z2669,Z2669⟩⟩,⟨⟨(R u7 Z315 7),(R Z4282 u45 45),Z7139,(R u7 Z315 7)⟩,⟨(R Z1073 u117 117),(R (R Z4971 u29 29) u45 45),Z7713,(R Z1073 u117 117)⟩,⟨(R Z1921 u117 117),(R (R (R Z5594 u53 53) u100 100) u117 117),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R (R (R Z3119 u116 116) u122 122) u128 128),Z6782,(R (R (R Z3119 u116 116) u122 122) u128 128),(R (R (R Z3119 u116 116) u122 122) u128 128)⟩⟩,⟨⟨Z473,Z4548,(R Z7252 u28 28),Z473⟩,⟨(R u121 Z1279 121),Z5198,Z7826,(R u121 Z1279 121)⟩,⟨(R u121 Z2128 121),(R Z5730 u45 45),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3471,Z6857,Z3471,Z3471⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z4769 u76 76),Z7403,(R (R Z675 u30 30) u46 46)⟩,⟨(R u126 (R u94 Z1542 94) 126),Z5301,(R u126 (R u94 Z1542 94) 126),(R u126 (R u94 Z1542 94) 126)⟩,⟨Z2429,(R Z5846 u63 63),Z2429,Z2429⟩,⟨Z3696,Z6937,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R Z4034 u53 53) u76 76) u117 117),Z7060,(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z887 u20 20),(R (R Z4877 u45 45) u76 76),Z7598,(R Z887 u20 20)⟩,⟨(R Z1764 u100 100),Z5500,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨Z2857,Z6732,Z2857,Z2857⟩⟩,⟨⟨(R u71 Z332 71),Z4348,(R Z7161 u116 116),(R u71 Z332 71)⟩,⟨(R u94 Z1116 94),(R Z4995 u100 100),(R Z7750 u28 28),(R u94 Z1116 94)⟩,⟨(R Z1972 u110 110),(R (R Z5634 u53 53) u117 117),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨Z3323,Z6802,Z3323,Z3323⟩⟩,⟨⟨Z514,(R Z4602 u107 107),Z7275,Z514⟩,⟨(R (R Z1362 u25 25) u28 28),Z5219,(R (R Z1362 u25 25) u28 28),(R (R Z1362 u25 25) u28 28)⟩,⟨Z2196,(R (R (R Z5764 u45 45) u53 53) u117 117),Z2196,Z2196⟩,⟨Z3528,Z6875,Z3528,Z3528⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4787 u76 76) u100 100),Z7439,(R u7 Z707 7)⟩,⟨Z1588,(R Z5353 u100 100),Z1588,Z1588⟩,⟨(R (R Z2477 u46 46) u64 64),(R (R Z5864 u53 53) u117 117),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3762,Z6966,Z3762,Z3762⟩⟩⟩,⟨⟨⟨Z194,Z4084,Z7078,Z194⟩,⟨Z943,(R Z4895 u76 76),Z7626,Z943⟩,⟨Z1821,(R Z5539 u29 29),Z1821,Z1821⟩,⟨Z2897,Z6749,Z2897,Z2897⟩⟩,⟨⟨(R u71 Z364 71),(R Z4412 u29 29),Z7193,(R u71 Z364 71)⟩,⟨(R u71 Z1163 71),(R (R Z5021 u45 45) u107 107),Z7771,(R u71 Z1163 71)⟩,⟨(R u71 Z2010 71),(R Z5665 u100 100),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3378,Z6821,Z3378,Z3378⟩⟩,⟨⟨Z557,(R (R Z4678 u53 53) u117 117),Z7302,Z557⟩,⟨Z1385,(R Z5253 u100 100),Z1385,Z1385⟩,⟨Z2252,(R (R Z5791 u45 45) u107 107),Z2252,Z2252⟩,⟨Z3578,Z6895,Z3578,Z3578⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z4820 u29 29) u76 76),Z7465,(R u71 Z746 71)⟩,⟨Z1614,(R Z5383 u107 107),Z1614,Z1614⟩,⟨(R Z2556 u117 117),(R (R u61 Z6095 61) u116 116),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3825,Z6991,Z3825,Z3825⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36706 ok36706)
