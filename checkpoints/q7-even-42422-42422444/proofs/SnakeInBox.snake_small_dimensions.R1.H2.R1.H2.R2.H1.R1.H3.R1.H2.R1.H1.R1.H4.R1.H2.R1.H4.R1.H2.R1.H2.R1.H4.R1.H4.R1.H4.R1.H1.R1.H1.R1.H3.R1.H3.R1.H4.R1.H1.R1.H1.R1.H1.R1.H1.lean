import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1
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
private def s31355 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1008889888475185176) (lf 114360350015526) (lf 155653)) (node (lf 2617548835) (lf 8855211860285916020764) (lf 2617548835) (lf 2617548835)) (node (lf 56630151028807) (lf 864791189114060854) (lf 56630151028807) (lf 56630151028807)) (node (lf 15906676909) (lf 8855446081551400173658) (lf 15906676909) (lf 15906676909))) (node (node (lf 106507) (lf 15435874315) (lf 114362363281476) (lf 106507)) (node (lf 1400875) (lf 1035913683047907356) (lf 1400875) (lf 1400875)) (node (lf 6376005711) (lf 136352327729216) (lf 6376005711) (lf 6376005711)) (node (lf 7986667575) (lf 111059801817096) (lf 7986667575) (lf 7986667575))) (node (node (lf 12013723795) (lf 7084252369413516525592) (lf 12013723795) (lf 12013723795)) (node (lf 132504104607919) (lf 119858310889516) (lf 132504104607919) (lf 132504104607919)) (node (lf 12618104422856248573974) (lf 963875879145537600) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 3293463) (lf 82473304375316) (lf 3293463) (lf 3293463))) (node (node (lf 981870491076804746) (lf 9150449835259330035736) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 69823350956087) (lf 7379562419573154644020) (lf 69823350956087) (lf 69823350956087)) (node (lf 6510338129) (lf 9150666034429723279432) (lf 6510338129) (lf 6510338129)) (node (lf 3244363) (lf 7674701301061115166742) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1204363) (lf 1026906483658555403) (lf 122057602613296) (lf 1204363)) (node (lf 1351717) (lf 7084369465202851627036) (lf 1351717) (lf 1351717)) (node (lf 8486466154191170060422) (lf 900819989488533558) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 110621361578709332299202606) (lf 1035951066711900256) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 702640716170477700) (lf 963880280480464968) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 1351104630041640972) (lf 981870487788011548) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 16040845519) (lf 15435874380) (lf 16040845519) (lf 16040845519)) (node (lf 2105533) (lf 81373255860236) (lf 2105533) (lf 2105533))) (node (node (lf 86321931657349) (lf 774702703892070424) (lf 86321931657349) (lf 86321931657349)) (node (lf 12148170899) (lf 1008900880974053420) (lf 12148170899) (lf 12148170899)) (node (lf 16711950551) (lf 8855419045659984740416) (lf 16711950551) (lf 16711950551)) (node (lf 3227943) (lf 87970862596116) (lf 3227943) (lf 3227943))) (node (node (lf 88521223348365) (lf 83569997873176) (lf 88521223348365) (lf 88521223348365)) (node (lf 175926222913568) (lf 8855337974269622157364) (lf 175926222913568) (lf 175926222913568)) (node (lf 6778806339) (lf 1117012562409111628) (lf 6778806339) (lf 6778806339)) (node (lf 3490145) (lf 96767358402586) (lf 3490145) (lf 3490145)))) (node (node (node (lf 9463472261) (lf 900818890580885556) (lf 1605700) (lf 9463472261)) (node (lf 12148056197) (lf 123155772080156) (lf 12148056197) (lf 12148056197)) (node (lf 114912455614601) (lf 963870384271835190) (lf 114912455614601) (lf 114912455614601)) (node (lf 132507191877809) (lf 1117024657439916144) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 927837190414745734) (lf 136348770959436) (lf 927837190414745734) (lf 927837190414745734)) (node (lf 4228259887) (lf 1035913684658733084) (lf 4228259887) (lf 4228259887)) (node (lf 132505178546321) (lf 131956025983066) (lf 132505178546321) (lf 132505178546321)) (node (lf 3195139) (lf 7010456379322219577356) (lf 3195139) (lf 3195139))) (node (node (lf 84023517546408279848181766) (lf 8855247886883911794712) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 99517749035156) (lf 9150611975841031946284) (lf 99517749035156) (lf 99517749035156)) (node (lf 52232909840411) (lf 105561572851776) (lf 52232909840411) (lf 52232909840411)) (node (lf 3473717) (lf 108861583835156) (lf 3473717) (lf 3473717))) (node (node (lf 6375596055) (lf 981868290106933272) (lf 6375596055) (lf 6375596055)) (node (lf 5033730115) (lf 9150548929844295155764) (lf 5033730115) (lf 5033730115)) (node (lf 130307497435301) (lf 136347495776332) (lf 130307497435301) (lf 130307497435301)) (node (lf 3408241) (lf 114359947362336) (lf 3408241) (lf 3408241)))) (node (node (node (lf 1122439) (lf 100062672109575) (lf 1949806) (lf 1122439)) (node (lf 15503515811) (lf 9150449837458353291292) (lf 15503515811) (lf 15503515811)) (node (lf 119860392116362) (lf 8855473083357955145782) (lf 119860392116362) (lf 119860392116362)) (node (lf 2023635) (lf 5682272789415183171592) (lf 2023635) (lf 2023635))) (node (node (lf 11879456905) (lf 119856096591962) (lf 11879456905) (lf 11879456905)) (node (lf 16040452263) (lf 100067101294636) (lf 16040452263) (lf 16040452263)) (node (lf 14698602707) (lf 136354877866086) (lf 14698602707) (lf 14698602707)) (node (lf 3195149) (lf 104463000387596) (lf 3195149) (lf 3195149))) (node (node (lf 1261021641035644936) (lf 117657945423896) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 135801968320663) (lf 8486322028001467220020) (lf 135801968320663) (lf 135801968320663)) (node (lf 69825498701915) (lf 963880279876485192) (lf 69825498701915) (lf 69825498701915)) (node (lf 3547567) (lf 90170020102166) (lf 3547567) (lf 3547567))) (node (node (lf 87046201075363972919820304) (lf 1080947480969691160) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 55530505183301) (lf 1035926878798266420) (lf 55530505183301) (lf 55530505183301)) (node (lf 135805726941351) (lf 8486529212276024311894) (lf 135805726941351) (lf 135805726941351)) (node (lf 3416479) (lf 104464611000356) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 286739) (lf 1116976279532273688) (lf 108863060230186) (lf 286739)) (node (lf 3422871587) (lf 98966515908636) (lf 3422871587) (lf 3422871587)) (node (lf 98531217785703672605851654) (lf 8412580088802280210486) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 69826572574827) (lf 8855464095949909688410) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 1155211) (lf 16644104312) (lf 8191291226307494019142) (lf 1155211)) (node (lf 96218878664867) (lf 85770363306012) (lf 96218878664867) (lf 96218878664867)) (node (lf 6375989319) (lf 119860189937736) (lf 6375989319) (lf 6375989319)) (node (lf 16577781975) (lf 130851011411976) (lf 16577781975) (lf 16577781975))) (node (node (lf 7748434236364146507923) (lf 8043483061248158040088) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 132504104607917) (lf 11543593004) (lf 132504104607917) (lf 132504104607917)) (node (lf 16577716439) (lf 1035933474257207360) (lf 16577716439) (lf 16577716439)) (node (lf 3244315) (lf 8191029990041315360788) (lf 3244315) (lf 3244315))) (node (node (lf 18143888236557) (lf 8265042148516679974936) (lf 18143888236557) (lf 18143888236557)) (node (lf 11732696719070564040734) (lf 8265006135112823734324) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 1585320401457250336) (lf 1008923970718318668) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3178833) (lf 7674728322658879438870) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1597587) (lf 1080949679992307723) (lf 130853695766576) (lf 1597587)) (node (lf 55528894341157) (lf 8043600157037493141532) (lf 55528894341157) (lf 55528894341157)) (node (lf 44535120453701) (lf 1026920777310109750) (lf 44535120453701) (lf 44535120453701)) (node (lf 131957436235950) (lf 1080987064327864416) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 139271) (lf 109960223506504) (lf 139271) (lf 139271)) (node (lf 97318390243469) (lf 8412724189696705167388) (lf 97318390243469) (lf 97318390243469)) (node (lf 53331750395977) (lf 1032268) (lf 53331750395977) (lf 53331750395977)) (node (lf 1720444884563640414) (lf 6051207673089068548108) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 12147957909) (lf 774702705905336344) (lf 12147957909) (lf 12147957909)) (node (lf 1482805) (lf 1116987273641558060) (lf 1482805) (lf 1482805)) (node (lf 1843353) (lf 8486511185782886891584) (lf 1843353) (lf 1843353)) (node (lf 3195179) (lf 93468420816916) (lf 3195179) (lf 3195179))) (node (node (lf 846764701413228692) (lf 8043744270026546003992) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 141300197744817) (lf 981883680853688372) (lf 141300197744817) (lf 141300197744817)) (node (lf 15369789635) (lf 123152416637004) (lf 15369789635) (lf 15369789635)) (node (lf 3424613) (lf 111061009776666) (lf 3424613) (lf 3424613)))) (node (node (node (lf 10000375941) (lf 963869282075574279) (lf 122059079008326) (lf 10000375941)) (node (lf 125906229502117) (lf 131951865233436) (lf 125906229502117) (lf 125906229502117)) (node (lf 13490495625) (lf 981884781439172662) (lf 13490495625) (lf 13490495625)) (node (lf 1153054011731837104) (lf 6051162634893771505672) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 5435957261) (lf 1008923973604081750) (lf 5435957261) (lf 5435957261)) (node (lf 7449468971) (lf 9150666010240467468316) (lf 7449468971) (lf 7449468971)) (node (lf 1080978823360086160) (lf 126458870415456) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 3449251) (lf 87970325725196) (lf 3449251) (lf 3449251))) (node (node (lf 118209782145171) (lf 7084369463003828371480) (lf 118209782145171) (lf 118209782145171)) (node (lf 34638307581975) (lf 1116987273641803820) (lf 34638307581975) (lf 34638307581975)) (node (lf 122060489244826) (lf 1026930672914759752) (lf 122060489244826) (lf 122060489244826)) (node (lf 3424567) (lf 5903651740395191353366) (lf 3424567) (lf 3424567))) (node (node (lf 35736342749209) (lf 8855446045267516456984) (lf 35736342749209) (lf 35736342749209)) (node (lf 13624713411) (lf 981883681927544884) (lf 13624713411) (lf 13624713411)) (node (lf 1062975421309026468) (lf 136347898544204) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3359091) (lf 7305766425083811184672) (lf 3359091) (lf 3359091)))) (node (node (node (lf 1122313) (lf 12885426187) (lf 107764890763326) (lf 1122313)) (node (lf 127005875364007) (lf 8043681221830785957916) (lf 127005875364007) (lf 127005875364007)) (node (lf 44535388921869) (lf 100064014712886) (lf 44535388921869) (lf 44535388921869)) (node (lf 1728691) (lf 82472499068936) (lf 1728691) (lf 1728691))) (node (node (lf 14027202705) (lf 1080989262411497483) (lf 14027202705) (lf 14027202705)) (node (lf 62126769446959) (lf 7896026213243641315372) (lf 62126769446959) (lf 62126769446959)) (node (lf 14698569875) (lf 1032298) (lf 14698569875) (lf 14698569875)) (node (lf 3211535) (lf 114358605185036) (lf 3211535) (lf 3211535))) (node (node (lf 84122774184073) (lf 10201415704) (lf 84122774184073) (lf 84122774184073)) (node (lf 1107986125593821334) (lf 105565196386356) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 69825364418591) (lf 8855419050058031251528) (lf 69825364418591) (lf 69825364418591)) (node (lf 3227973) (lf 93468555034646) (lf 3227973) (lf 3227973))) (node (node (lf 106113677893785) (lf 1080947481909264408) (lf 106113677893785) (lf 106113677893785)) (node (lf 11953940559313576148996) (lf 109963377180726) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1108016365720846502) (lf 8855473100950141190230) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3506559) (lf 7231979450987862016036) (lf 3506559) (lf 3506559))))) (node (node (node (node (lf 1106053) (lf 10470121500) (lf 7231979454286396899370) (lf 1106053)) (node (lf 12013838499) (lf 7896017197248293535772) (lf 12013838499) (lf 12013838499)) (node (lf 127007486189767) (lf 864791192469504054) (lf 127007486189767) (lf 127007486189767)) (node (lf 62129856897103) (lf 1035947769519194202) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 1155085) (lf 900825487650652224) (lf 130855172161606) (lf 1155085)) (node (lf 94569476931722) (lf 8486466129995403804700) (lf 94569476931722) (lf 94569476931722)) (node (lf 14027448519) (lf 13422641224) (lf 14027448519) (lf 14027448519)) (node (lf 2039929) (lf 8191210127429340741640) (lf 2039929) (lf 2039929))) (node (node (lf 29139004465171) (lf 702645111867277336) (lf 29139004465171) (lf 29139004465171)) (node (lf 132504104607889) (lf 7379562415175108132908) (lf 132504104607889) (lf 132504104607889)) (node (lf 118211661586583) (lf 105561572606016) (lf 118211661586583) (lf 118211661586583)) (node (lf 3178785) (lf 7010456383720266088468) (lf 3178785) (lf 3178785))) (node (node (lf 2214830093) (lf 8855337958876459368472) (lf 2214830093) (lf 2214830093)) (node (lf 12886466734) (lf 8855301945472603127860) (lf 12886466734) (lf 12886466734)) (node (lf 17248821457) (lf 1080981565829988428) (lf 17248821457) (lf 17248821457)) (node (lf 3359063) (lf 108861718052886) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1409359877) (lf 819749699509993516) (lf 114361960628286) (lf 1409359877)) (node (lf 12148056227) (lf 819740901202378780) (lf 12148056227) (lf 12148056227)) (node (lf 1477224663142154308) (lf 1116992771199696950) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 1974385) (lf 125352782151780) (lf 1974385) (lf 1974385))) (node (node (lf 1187975) (lf 123151745384455) (lf 1187975) (lf 1187975)) (node (lf 6936768500368374268044) (lf 9150593952646429409308) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 62128917192777) (lf 14362165334) (lf 62128917192777) (lf 62128917192777)) (node (lf 17249018081) (lf 7010438364923710062604) (lf 17249018081) (lf 17249018081))) (node (node (lf 12147925125) (lf 6715425574329711493144) (lf 12147925125) (lf 12147925125)) (node (lf 1387137825643986964) (lf 8486466138791496826924) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 16711950537) (lf 8486529200181396406336) (lf 16711950537) (lf 16711950537)) (node (lf 3522861) (lf 108861583835156) (lf 3522861) (lf 3522861))) (node (node (lf 2214846491) (lf 963853890255241240) (lf 2214846491) (lf 2214846491)) (node (lf 869299194305052832) (lf 98963160662068) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 1035953273856082082) (lf 1035953265466703948) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3457383) (lf 8191210137324945391642) (lf 3457383) (lf 3457383)))) (node (node (node (lf 13221666949) (lf 12214951990) (lf 122059347443786) (lf 13221666949)) (node (lf 30239724199971) (lf 864776895462899740) (lf 30239724199971) (lf 30239724199971)) (node (lf 58829040083011) (lf 1008906379203444790) (lf 58829040083011) (lf 58829040083011)) (node (lf 1153054011597390000) (lf 5682263782215928414216) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 3288604689) (lf 1080981565829988363) (lf 3288604689) (lf 3288604689)) (node (lf 11879702699) (lf 7379508371979579588652) (lf 11879702699) (lf 11879702699)) (node (lf 1728595) (lf 15033417824) (lf 1728595) (lf 1728595)) (node (lf 3383707) (lf 7674566187574735667212) (lf 3383707) (lf 3383707))) (node (node (lf 963870386017198214) (lf 8412535036313332006936) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 11437512780695877238806) (lf 100067638165556) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 745549) (lf 1117002666804346952) (lf 745549) (lf 745549)) (node (lf 3277119) (lf 87970996813846) (lf 3277119) (lf 3277119))) (node (node (lf 53328528777241) (lf 1026904285038542872) (lf 53328528777241) (lf 53328528777241)) (node (lf 14161600707) (lf 8412724202890844700724) (lf 14161600707) (lf 14161600707)) (node (lf 13208400242012121219142) (lf 8855419057754612645974) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3408249) (lf 7674737335355692335136) (lf 3408249) (lf 3408249)))) (node (node (node (lf 9740205143287027277830) (lf 622603) (lf 8781541996272953114686) (lf 9740205143287027277830)) (node (lf 11879637129) (lf 900805694495195164) (lf 11879637129) (lf 11879637129)) (node (lf 5436448837) (lf 109964048269376) (lf 5436448837) (lf 5436448837)) (node (lf 8121147495) (lf 7674566185375712411656) (lf 8121147495) (lf 8121147495))) (node (node (lf 1812111379) (lf 131948912394251) (lf 1812111379) (lf 1812111379)) (node (lf 62126769446929) (lf 8486322023603420708908) (lf 62126769446929) (lf 62126769446929)) (node (lf 1613973) (lf 900825483691229248) (lf 1613973) (lf 1613973)) (node (lf 3178773) (lf 7231979437793722482700) (lf 3178773) (lf 3178773))) (node (node (lf 10268876937) (lf 7379562404179991855128) (lf 10268876937) (lf 10268876937)) (node (lf 12953559197) (lf 119858847760436) (lf 12953559197) (lf 12953559197)) (node (lf 123710025195727) (lf 1026930674659786824) (lf 123710025195727) (lf 123710025195727)) (node (lf 3211591) (lf 107762206408726) (lf 3211591) (lf 3211591))) (node (node (lf 123708011454621) (lf 94568469331996) (lf 123708011454621) (lf 123708011454621)) (node (lf 15369576645) (lf 123157516910646) (lf 15369576645) (lf 15369576645)) (node (lf 9076870067985174806694) (lf 1117010363385987158) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 9328754695) (lf 114360350015526) (lf 9328754695) (lf 9328754695))))) (node (node (node (node (lf 1597573) (lf 85767007469579) (lf 130853293113386) (lf 1597573)) (node (lf 15235080355) (lf 8486313007608072929308) (lf 15235080355) (lf 15235080355)) (node (lf 127008023044291) (lf 8486403093894271664182) (lf 127008023044291) (lf 127008023044291)) (node (lf 69826438324327) (lf 1117012562812010586) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 81000834017446539126980612) (lf 105560230330375) (lf 130855843250256) (lf 81000834017446539126980612)) (node (lf 26941055131661) (lf 963856090620674076) (lf 26941055131661) (lf 26941055131661)) (node (lf 14966972619) (lf 14362001484) (lf 14966972619) (lf 14966972619)) (node (lf 3080313) (lf 108860778528776) (lf 3080313) (lf 3080313))) (node (node (lf 10182836931262867980292) (lf 6641602569237720039448) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 3557187619) (lf 9150485875051465343020) (lf 3557187619) (lf 3557187619)) (node (lf 1761481) (lf 8486466149786613104704) (lf 1761481) (lf 1761481)) (node (lf 3326241) (lf 84672327663636) (lf 3326241) (lf 3326241))) (node (node (lf 103914654638235) (lf 981868287690899480) (lf 103914654638235) (lf 103914654638235)) (node (lf 35738356162593) (lf 7896107282434980642868) (lf 35738356162593) (lf 35738356162593)) (node (lf 1153045214564843680) (lf 1026940568519524428) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3162463) (lf 7305631313796454940698) (lf 3162463) (lf 3162463)))) (node (node (node (lf 2483134469) (lf 94567328743468) (lf 108864805060676) (lf 2483134469)) (node (lf 125906229436579) (lf 109961632350236) (lf 125906229436579) (lf 125906229436579)) (node (lf 1477224663142137864) (lf 8486466144289054965814) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 1657386792661942320) (lf 1080990362862747750) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 1695883) (lf 125353654517836) (lf 1695883) (lf 1695883)) (node (lf 8707709974640019669132) (lf 8855464061865049227292) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 101553901283135817486237712) (lf 123159932829786) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 17248821441) (lf 82472767504396) (lf 17248821441) (lf 17248821441))) (node (node (lf 47832447000599) (lf 7896017195049270280216) (lf 47832447000599) (lf 47832447000599)) (node (lf 99517816152213) (lf 981879283881033772) (lf 99517816152213) (lf 99517816152213)) (node (lf 1117015867253129368) (lf 1035933474525855808) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 3309873) (lf 1212436) (lf 3309873) (lf 3309873))) (node (node (lf 2080595991) (lf 8265123213309972791320) (lf 2080595991) (lf 2080595991)) (node (lf 1153027620231053472) (lf 8265105214304626065460) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 195719848542244) (lf 126450951569484) (lf 195719848542244) (lf 195719848542244)) (node (lf 3539307) (lf 104464342564896) (lf 3539307) (lf 3539307)))) (node (node (node (lf 73735) (lf 1008906378532012039) (lf 1704016) (lf 73735)) (node (lf 10847144907794593103878) (lf 8412580074508629049372) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 120410416439491) (lf 1026920777712959542) (lf 120410416439491) (lf 120410416439491)) (node (lf 811059) (lf 7453151213295266594824) (lf 811059) (lf 811059))) (node (node (lf 10805715085) (lf 1026940571136852058) (lf 10805715085) (lf 10805715085)) (node (lf 11745452199) (lf 8412526040109193527340) (lf 11745452199) (lf 11745452199)) (node (lf 1761491) (lf 136354743648356) (lf 1761491) (lf 1761491)) (node (lf 3260681) (lf 93467883945996) (lf 3260681) (lf 3260681))) (node (node (lf 13745439023113) (lf 819738703521300504) (lf 13745439023113) (lf 13745439023113)) (node (lf 100617327796375) (lf 7896026217641687826484) (lf 100617327796375) (lf 100617327796375)) (node (lf 630813) (lf 8412679177889687191624) (lf 630813) (lf 630813)) (node (lf 3408193) (lf 8191075027137100775446) (lf 3408193) (lf 3408193))) (node (node (lf 53330676293657) (lf 1035911484293300248) (lf 53330676293657) (lf 53330676293657)) (node (lf 8338874188302428700867) (lf 8486529193584326639668) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 131407143526599) (lf 8486511197877514797142) (lf 131407143526599) (lf 131407143526599)) (node (lf 3506553) (lf 8781587015776552484896) (lf 3506553) (lf 3506553)))) (node (node (node (lf 10268844169) (lf 15033171979) (lf 122058542137406) (lf 10268844169)) (node (lf 96768164659336) (lf 963856087936237596) (lf 96768164659336) (lf 96768164659336)) (node (lf 12248998395249496195084) (lf 123158187999296) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 8523800663) (lf 6494019600652427411464) (lf 8523800663) (lf 8523800663))) (node (node (lf 10403094675) (lf 6346382606463792283672) (lf 10403094675) (lf 10403094675)) (node (lf 11879702701) (lf 105564659515436) (lf 11879702701) (lf 11879702701)) (node (lf 52232641372183) (lf 8486403099391829803072) (lf 52232641372183) (lf 52232641372183)) (node (lf 3162391) (lf 108861046964236) (lf 3162391) (lf 3162391))) (node (node (lf 85232590831888008332066826) (lf 8412580072309605793816) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 864795044384964764) (lf 12080463924) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 123160269373646) (lf 1035937873914544200) (lf 123160269373646) (lf 123160269373646)) (node (lf 3457353) (lf 122055857782806) (lf 3457353) (lf 3457353))) (node (node (lf 1008894837687255184) (lf 7895981168451274506268) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 1026930679425286276) (lf 131953610063926) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1630363545428901930) (lf 1117010363788755030) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 83567984181255) (lf 104464745218086) (lf 83567984181255) (lf 83567984181255)))))) (node (node (node (node (node (lf 286725) (lf 1008889888743620632) (lf 130853024677926) (lf 286725)) (node (lf 2885984291) (lf 9150359765465805717532) (lf 2885984291) (lf 2885984291)) (node (lf 56630687899719) (lf 7896071254737473241142) (lf 56630687899719) (lf 56630687899719)) (node (lf 131957302001836) (lf 9150593986731289870426) (lf 131957302001836) (lf 131957302001836))) (node (node (lf 221195) (lf 868363) (lf 122058944790596) (lf 221195)) (node (lf 10994466657705893576714) (lf 85769021128732) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 7449747535) (lf 12885934144) (lf 7449747535) (lf 7449747535)) (node (lf 16712130791) (lf 114358336749576) (lf 16712130791) (lf 16712130791))) (node (node (lf 14161207443) (lf 7379400274593406222360) (lf 14161207443) (lf 14161207443)) (node (lf 12953460909) (lf 123156845821996) (lf 12953460909) (lf 12953460909)) (node (lf 14430134471) (lf 981890277923455040) (lf 14430134471) (lf 14430134471)) (node (lf 3408153) (lf 7305586274501646270484) (lf 3408153) (lf 3408153))) (node (node (lf 119857170497674) (lf 864774699795087384) (lf 119857170497674) (lf 119857170497674)) (node (lf 69823350956063) (lf 864790089602433076) (lf 69823350956063) (lf 69823350956063)) (node (lf 6510338081) (lf 1080973870188331080) (lf 6510338081) (lf 6510338081)) (node (lf 3342667) (lf 8191210135125922136086) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1335435) (lf 85769020735499) (lf 1441840) (lf 1335435)) (node (lf 29140078338083) (lf 7379517370382741323804) (lf 29140078338083) (lf 29140078338083)) (node (lf 8486466157489772093574) (lf 963870381587398710) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 132507192058063) (lf 1035951068054077536) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 774698310208405636) (lf 1008916276754251848) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 97318390292645) (lf 8855419025868775440412) (lf 97318390292645) (lf 97318390292645)) (node (lf 8781650092566125297862) (lf 868428) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1941693) (lf 7010429357724455305228) (lf 1941693) (lf 1941693))) (node (node (lf 99516339658901) (lf 8264916047727113371672) (lf 99516339658901) (lf 99516339658901)) (node (lf 12282388643) (lf 1035922479140929580) (lf 12282388643) (lf 12282388643)) (node (lf 15101255833) (lf 9150566950839874437184) (lf 15101255833) (lf 15101255833)) (node (lf 3260711) (lf 6272631656766815633428) (lf 3260711) (lf 3260711))) (node (node (lf 103914654638229) (lf 1080947480969445400) (lf 103914654638229) (lf 103914654638229)) (node (lf 106115691421873) (lf 9150485879449511854132) (lf 106115691421873) (lf 106115691421873)) (node (lf 7181492323) (lf 119855223881804) (lf 7181492323) (lf 7181492323)) (node (lf 3514795) (lf 104463939911706) (lf 3514795) (lf 3514795)))) (node (node (node (lf 10000343173) (lf 98961147199495) (lf 130855037943876) (lf 10000343173)) (node (lf 15369412773) (lf 125354795368476) (lf 15369412773) (lf 15369412773)) (node (lf 13490512009) (lf 8265123229802647207990) (lf 13490512009) (lf 13490512009)) (node (lf 132507057660081) (lf 5460866824533992112136) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1140957193) (lf 9060728908) (lf 1140957193) (lf 1140957193)) (node (lf 7449485359) (lf 1080949679992946716) (lf 7449485359) (lf 7449485359)) (node (lf 132506252353681) (lf 136354072559706) (lf 132506252353681) (lf 132506252353681)) (node (lf 3227907) (lf 7305604284502109274124) (lf 3227907) (lf 3227907))) (node (node (lf 84023517546408279781031942) (lf 9150395792063801491480) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 846776247694688404) (lf 1035922479409578028) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 122610245001371) (lf 963880277192048712) (lf 122610245001371) (lf 122610245001371)) (node (lf 3522869) (lf 111060607123476) (lf 3522869) (lf 3522869))) (node (node (lf 6375858207) (lf 8412724187497681911832) (lf 6375858207) (lf 6375858207)) (node (lf 5033746499) (lf 963869284760207412) (lf 5033746499) (lf 5033746499)) (node (lf 129757741859012) (lf 8456585292) (lf 129757741859012) (lf 129757741859012)) (node (lf 3441009) (lf 122056528871456) (lf 3441009) (lf 3441009)))) (node (node (node (lf 1237127) (lf 100062672109579) (lf 7305793463174249873470) (lf 1237127)) (node (lf 12282355879) (lf 864776898818342940) (lf 12282355879) (lf 12282355879)) (node (lf 981897982089117834) (lf 1035927978309894198) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 2023603) (lf 6493929528659879837704) (lf 2023603) (lf 2023603))) (node (node (lf 14026940553) (lf 123153758814219) (lf 14026940553) (lf 14026940553)) (node (lf 16040583343) (lf 7084369473998944649260) (lf 16040583343) (lf 16040583343)) (node (lf 14430134467) (lf 15436071014) (lf 14430134467) (lf 14430134467)) (node (lf 3244301) (lf 107761535320076) (lf 3244301) (lf 3244301))) (node (node (lf 1261025489527685128) (lf 123155503644696) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 855784546461073558) (lf 8855256909476329340980) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 69825498701911) (lf 8265123239698251857992) (lf 69825498701911) (lf 69825498701911)) (node (lf 3490115) (lf 90170020102166) (lf 3490115) (lf 3490115))) (node (node (lf 87046201075363972919787536) (lf 1116976278525526040) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 55530236715013) (lf 9150666023434607001652) (lf 55530236715013) (lf 55530236715013)) (node (lf 131407143297191) (lf 1026938369899003990) (lf 131407143297191) (lf 131407143297191)) (node (lf 3359103) (lf 122056797306916) (lf 3359103) (lf 3359103))))) (node (node (node (node (lf 548883) (lf 83571944439832) (lf 122057199960106) (lf 548883)) (node (lf 6644097059) (lf 7084360458003596869660) (lf 6644097059) (lf 6644097059)) (node (lf 98531217821735768159698950) (lf 8486367065097252634678) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 62129856929871) (lf 1026940570264436826) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 1269899) (lf 16643981323) (lf 114362497499206) (lf 1269899)) (node (lf 783720904639398026) (lf 8043744272225569259548) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 7449731143) (lf 123158724870216) (lf 7449731143) (lf 7449731143)) (node (lf 16577781943) (lf 7231979435594699227144) (lf 16577781943) (lf 16577781943))) (node (node (lf 1220629) (lf 8264843990133075312664) (lf 1220629) (lf 1220629)) (node (lf 12953460881) (lf 131952938975276) (lf 12953460881) (lf 12953460881)) (node (lf 14967038103) (lf 105560230428736) (lf 14967038103) (lf 14967038103)) (node (lf 3277083) (lf 82473304375316) (lf 3277083) (lf 3277083))) (node (node (lf 15944730714125) (lf 8412616101106624823320) (lf 15944730714125) (lf 15944730714125)) (node (lf 106115691372719) (lf 8412580087702768582708) (lf 106115691372719) (lf 106115691372719)) (node (lf 15101321425) (lf 1026938369496236108) (lf 15101321425) (lf 15101321425)) (node (lf 3211601) (lf 107762206408726) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1597603) (lf 1116978478555529244) (lf 107764890763326) (lf 1597603)) (node (lf 55528894275589) (lf 8264961085922410414108) (lf 55528894275589) (lf 55528894275589)) (node (lf 40136939708425) (lf 1035927976699068470) (lf 40136939708425) (lf 40136939708425)) (node (lf 131957436039342) (lf 1117015861346893920) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 253969) (lf 117656804573260) (lf 253969) (lf 253969)) (node (lf 130304007577741) (lf 8486511165991677591580) (lf 130304007577741) (lf 130304007577741)) (node (lf 62127843418185) (lf 123159664394326) (lf 62127843418185) (lf 62127843418185)) (node (lf 1720444884563640382) (lf 6272568601973985820684) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 99516339626117) (lf 8855211858086892765208) (lf 99516339626117) (lf 99516339626117)) (node (lf 29140480991253) (lf 94566456328236) (lf 29140480991253) (lf 29140480991253)) (node (lf 2040009) (lf 1008911876761583680) (lf 2040009) (lf 2040009)) (node (lf 3244331) (lf 96766955749396) (lf 3244331) (lf 3244331))) (node (node (lf 846764701413228684) (lf 8265105198911463276568) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 141300197744801) (lf 1008905279020564532) (lf 141300197744801) (lf 141300197744801)) (node (lf 15369789603) (lf 1080987063388209228) (lf 15369789603) (lf 15369789603)) (node (lf 3457381) (lf 114359544709146) (lf 3457381) (lf 3457381)))) (node (node (node (lf 11074117765) (lf 981883684142137396) (lf 1622086) (lf 11074117765)) (node (lf 125906229436549) (lf 136349911810076) (lf 125906229436549) (lf 125906229436549)) (node (lf 14027399305) (lf 8855419040162426601526) (lf 14027399305) (lf 14027399305)) (node (lf 1085498367919390896) (lf 6272523563778688778248) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 2214731785) (lf 1026938369496236043) (lf 2214731785) (lf 2214731785)) (node (lf 4228243495) (lf 1080949680932519964) (lf 4228243495) (lf 4228243495)) (node (lf 1080987069898670224) (lf 15033253984) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 3482023) (lf 7010483400919983849484) (lf 3482023) (lf 3482023))) (node (node (lf 819738705199775878) (lf 7379517368183718068248) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 11437260579116744491030) (lf 94566456573996) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 122060489179290) (lf 1035937872303718472) (lf 122060489179290) (lf 122060489179290)) (node (lf 3473719) (lf 84672461881366) (lf 3473719) (lf 3473719))) (node (node (lf 53328528793625) (lf 9150593950447406153752) (lf 53328528793625) (lf 53328528793625)) (node (lf 14161584323) (lf 8855419039062914973748) (lf 14161584323) (lf 14161584323)) (node (lf 129757741613220) (lf 8265123247394833252438) (lf 129757741613220) (lf 129757741613220)) (node (lf 3391859) (lf 7453340377673756033056) (lf 3391859) (lf 3391859)))) (node (node (node (lf 9739988966106397196292) (lf 12886040640) (lf 7674737351848366751806) (lf 9739988966106397196292)) (node (lf 8486322024707295297670) (lf 8265042150715703230492) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 5167996997) (lf 9150666024534118629430) (lf 5167996997) (lf 5167996997)) (node (lf 135255098540210) (lf 5903651732698609958920) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 7674638256168252833928) (lf 1080989264223535204) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 35737416605713) (lf 8043600165833586163756) (lf 35737416605713) (lf 35737416605713)) (node (lf 1728709) (lf 136355548954736) (lf 1728709) (lf 1728709)) (node (lf 3244303) (lf 122055186694156) (lf 3244303) (lf 3244303))) (node (node (lf 10268893333) (lf 131951596797976) (lf 10268893333) (lf 10268893333)) (node (lf 1107989974220062870) (lf 109963242962996) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 105784551419033653416149022) (lf 981894678385999944) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3293509) (lf 96767089967126) (lf 3293509) (lf 3293509))) (node (node (lf 123705863938201) (lf 1116976278928293912) (lf 123705863938201) (lf 123705863938201)) (node (lf 13490495683) (lf 12214435894) (lf 13490495683) (lf 13490495683)) (node (lf 1071983720075411622) (lf 9150621006130030886998) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3539327) (lf 114360215797796) (lf 3539327) (lf 3539327))))) (node (node (node (node (lf 1138821) (lf 864776894657298439) (lf 104465013653546) (lf 1138821)) (node (lf 15235063971) (lf 8043591149838238384156) (lf 15235063971) (lf 15235063971)) (node (lf 127008023060679) (lf 900819986133090358) (lf 127008023060679) (lf 127008023060679)) (node (lf 62129856897071) (lf 1080983764853407834) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 42334217805837) (lf 105562445021248) (lf 114362765934666) (lf 42334217805837)) (node (lf 95668988559498) (lf 963856089278496796) (lf 95668988559498) (lf 95668988559498)) (node (lf 14966989007) (lf 131954818023496) (lf 14966989007) (lf 14966989007)) (node (lf 25233924214) (lf 104462731952136) (lf 25233924214) (lf 25233924214))) (node (node (lf 29139004497941) (lf 8855139800492854706200) (lf 29139004497941) (lf 29139004497941)) (node (lf 8855301943827497320592) (lf 8855301941074556616748) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 135804653068487) (lf 8043744292016778559552) (lf 135804653068487) (lf 135804653068487)) (node (lf 3211553) (lf 7305604288900155785236) (lf 3211553) (lf 3211553))) (node (node (lf 1946329101) (lf 9150485864056349065240) (lf 1946329101) (lf 1946329101)) (node (lf 105565935550638) (lf 9150449850652492824628) (lf 105565935550638) (lf 105565935550638)) (node (lf 15101206689) (lf 1117010363385823308) (lf 15101206689) (lf 15101206689)) (node (lf 3490135) (lf 7674755344256643710998) (lf 3490135) (lf 3490135)))) (node (node (node (lf 2483101701) (lf 11543085063) (lf 122058542137406) (lf 2483101701)) (node (lf 15369281699) (lf 8855256896282189807644) (lf 15369281699) (lf 15369281699)) (node (lf 12101424440460528091144) (lf 100064014467126) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 62129856716849) (lf 1117019159479009382) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1433745) (lf 123151745384459) (lf 1433745) (lf 1433745)) (node (lf 8707709976289488486564) (lf 1008892086894460956) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 53331750363153) (lf 131955757547606) (lf 53331750363153) (lf 53331750363153)) (node (lf 17249018049) (lf 7231799293808627335180) (lf 17249018049) (lf 17249018049))) (node (node (lf 6641530511650192507012) (lf 98966247473176) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 169328347742228) (lf 963864885371519020) (lf 169328347742228) (lf 169328347742228)) (node (lf 15101141145) (lf 1026926275271098432) (lf 15101141145) (lf 15101141145)) (node (lf 3178801) (lf 111060607123476) (lf 3178801) (lf 3178801))) (node (node (lf 2214846487) (lf 8855401009271242670104) (lf 2214846487) (lf 2214846487)) (node (lf 1153027620231151792) (lf 1080962874132234292) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1876069) (lf 125351439925324) (lf 1876069) (lf 1876069)) (node (lf 3391851) (lf 91270202834976) (lf 3391851) (lf 3391851)))) (node (node (node (lf 13221798021) (lf 900819990092513334) (lf 1654858) (lf 13221798021)) (node (lf 56628540137507) (lf 7896071240443822080028) (lf 56628540137507) (lf 56628540137507)) (node (lf 58829979623499) (lf 8855446061760190873654) (lf 58829979623499) (lf 58829979623499)) (node (lf 974947) (lf 5903624711100845686792) (lf 974947) (lf 974947))) (node (node (lf 5436088337) (lf 117657073336406) (lf 5436088337) (lf 5436088337)) (node (lf 11879702695) (lf 810742496027377708) (lf 11879702695) (lf 11879702695)) (node (lf 6107619411) (lf 126459138850916) (lf 6107619411) (lf 6107619411)) (node (lf 3178761) (lf 87970325725196) (lf 3178761) (lf 3178761))) (node (node (lf 963870385950048390) (lf 8486322012608304431128) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 11437512784544503480342) (lf 7084369478396991160372) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 745501) (lf 109959619117128) (lf 745501) (lf 745501)) (node (lf 3309887) (lf 7010483406417541988374) (lf 3309887) (lf 3309887))) (node (node (lf 53330676293661) (lf 8855464059666025971736) (lf 53330676293661) (lf 53330676293661)) (node (lf 15235342531) (lf 8486511179185817124916) (lf 15235342531) (lf 15235342531)) (node (lf 13208400242012121219110) (lf 9150566962934502342742) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3424633) (lf 8191246169420499304480) (lf 3424633) (lf 3424633)))) (node (node (node (lf 9731907717) (lf 14630871130) (lf 111063425695806) (lf 9731907717)) (node (lf 11879620745) (lf 8855337961075482624028) (lf 11879620745) (lf 11879620745)) (node (lf 44535388872717) (lf 12885524544) (lf 44535388872717) (lf 44535388872717)) (node (lf 8121147479) (lf 6272631650169745866760) (lf 8121147479) (lf 8121147479))) (node (node (lf 3422724115) (lf 136348770959466) (lf 3422724115) (lf 3422724115)) (node (lf 11215908654132681342992) (lf 819749697295401004) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14094467220) (lf 7896107289032050409536) (lf 14094467220) (lf 14094467220)) (node (lf 3195157) (lf 8191210129628363997196) (lf 3195157) (lf 3195157))) (node (node (lf 10805780617) (lf 864774696439644184) (lf 10805780617) (lf 10805780617)) (node (lf 12685058221) (lf 123157382692916) (lf 12685058221) (lf 12685058221)) (node (lf 123710025162959) (lf 1035937872572366920) (lf 123710025162959) (lf 123710025162959)) (node (lf 3260743) (lf 108861718052886) (lf 3260743) (lf 3260743))) (node (node (lf 123708011454617) (lf 7084324429206577840156) (lf 123708011454617) (lf 123708011454617)) (node (lf 13490495621) (lf 125356540198966) (lf 13490495621) (lf 13490495621)) (node (lf 61030076604459) (lf 117656200757334) (lf 61030076604459) (lf 61030076604459)) (node (lf 774702708119928856) (lf 122056931524646) (lf 774702708119928856) (lf 774702708119928856))))) (node (node (node (node (lf 1204359) (lf 85771235721244) (lf 104465416306736) (lf 1204359)) (node (lf 12013887651) (lf 8855247889082935050268) (lf 12013887651) (lf 12013887651)) (node (lf 127008023109831) (lf 900819988146356278) (lf 127008023109831) (lf 127008023109831)) (node (lf 61030076833871) (lf 1026943867457142880) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 95118293082253) (lf 105560230330379) (lf 95118293082253) (lf 95118293082253)) (node (lf 24741897609229) (lf 8265123215508996046876) (lf 24741897609229) (lf 24741897609229)) (node (lf 16040714443) (lf 14630469708) (lf 16040714443) (lf 16040714443)) (node (lf 17249018103) (lf 114358336749576) (lf 17249018103) (lf 17249018103))) (node (node (lf 99516339626131) (lf 6715389545532692463640) (lf 99516339626131) (lf 99516339626131)) (node (lf 3557187603) (lf 900814491930394668) (lf 3557187603) (lf 3557187603)) (node (lf 2040023) (lf 963875880487796800) (lf 2040023) (lf 2040023)) (node (lf 3195173) (lf 87970862596116) (lf 3195173) (lf 3195173))) (node (node (lf 86322065875085) (lf 1008889885857775640) (lf 86322065875085) (lf 86322065875085)) (node (lf 175926223028272) (lf 8043681235024925491252) (lf 175926223028272) (lf 175926223028272)) (node (lf 1859683) (lf 1035947767908483148) (lf 1859683) (lf 1859683)) (node (lf 3211615) (lf 7674566195271317061658) (lf 3211615) (lf 3211615)))) (node (node (node (lf 4630618117) (lf 963864887586111532) (lf 111063828348996) (lf 4630618117)) (node (lf 12148121765) (lf 10469605404) (lf 12148121765) (lf 12148121765)) (node (lf 114912455614661) (lf 963870382929657910) (lf 114912455614661) (lf 114912455614661)) (node (lf 202317723467824) (lf 1117019159881777254) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 1433735) (lf 7114162187) (lf 1433735) (lf 1433735)) (node (lf 8707709976289488437388) (lf 1026906485403975708) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 132505178595529) (lf 125358956118106) (lf 132505178595529) (lf 132505178595529)) (node (lf 1157561459784024256) (lf 5903651734897633214476) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 47832446984211) (lf 8264952076524132401176) (lf 47832446984211) (lf 47832446984211)) (node (lf 103915996881045) (lf 9150566939844758159404) (lf 103915996881045) (lf 103915996881045)) (node (lf 1794139) (lf 1035933475868033088) (lf 1794139) (lf 1794139)) (node (lf 3375413) (lf 130851816718356) (lf 3375413) (lf 3375413))) (node (node (lf 4228112411) (lf 981868288764755992) (lf 4228112411) (lf 4228112411)) (node (lf 1153027620096835744) (lf 8412679166894570913844) (lf 1153027620096835744) (lf 1153027620096835744)) (node (lf 1603336999258325028) (lf 1080990361923141708) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3285391) (lf 107762877497376) (lf 3285391) (lf 3285391)))) (node (node (node (lf 188423) (lf 1026920777309929479) (lf 130855843250256) (lf 188423)) (node (lf 10847144912193109417990) (lf 8486367050803601473564) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 981897982089117834) (lf 8855464076158700388406) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 679987) (lf 7674512142180183867400) (lf 679987) (lf 679987))) (node (node (lf 11879456909) (lf 119856096428122) (lf 11879456909) (lf 11879456909)) (node (lf 12819226795) (lf 8486313016404165951532) (lf 12819226795) (lf 12819226795)) (node (lf 1794259) (lf 15301853284) (lf 1794259) (lf 1794259)) (node (lf 3293449) (lf 93467883945996) (lf 3293449) (lf 3293449))) (node (node (lf 18143619768329) (lf 105563317338136) (lf 18143619768329) (lf 18143619768329)) (node (lf 105015642742935) (lf 8043600170231632674868) (lf 105015642742935) (lf 105015642742935)) (node (lf 1567305452923486236) (lf 8486466154184659615816) (lf 1567305452923486236) (lf 1567305452923486236)) (node (lf 3440961) (lf 87970996813846) (lf 3440961) (lf 3440961))) (node (node (lf 87045020344130017658339344) (lf 8855473066865280729112) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 1613893) (lf 8855464075059188760628) (lf 1613893) (lf 1613893)) (node (lf 131407143526567) (lf 1008923971389489238) (lf 131407143526567) (lf 131407143526567)) (node (lf 3539321) (lf 93469494558756) (lf 3539321) (lf 3539321)))) (node (node (node (lf 13490069641) (lf 15033524320) (lf 130854635290686) (lf 13490069641)) (node (lf 11141415048) (lf 981870486714155036) (lf 11141415048) (lf 11141415048)) (node (lf 1695823) (lf 125357211287616) (lf 1695823) (lf 1695823)) (node (lf 8523800631) (lf 104462731952136) (lf 8523800631) (lf 8523800631))) (node (node (lf 12013707411) (lf 6641530511643681980440) (lf 12013707411) (lf 12013707411)) (node (lf 132503030849709) (lf 109962706092076) (lf 132503030849709) (lf 132503030849709)) (node (lf 12618104422856248672326) (lf 900825485704495168) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3211543) (lf 130851279847436) (lf 3211543) (lf 3211543))) (node (node (lf 120407060603027) (lf 8486367048604578218008) (lf 120407060603027) (lf 120407060603027)) (node (lf 1564735) (lf 131953475846196) (lf 1564735) (lf 1564735)) (node (lf 123160269340878) (lf 1080973869248757832) (lf 123160269340878) (lf 123160269340878)) (node (lf 3490121) (lf 1228822) (lf 3490121) (lf 3490121))) (node (node (lf 1008911880453062808) (lf 8043555121041219354652) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 1630279) (lf 136351656640566) (lf 1630279) (lf 1630279)) (node (lf 1630361895557480490) (lf 8412724223781565628506) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 83571944030232) (lf 107763280150566) (lf 83571944030232) (lf 83571944030232)))))) (node (node (node (node (node (lf 548869) (lf 1026904287253135384) (lf 96768432144426) (lf 548869)) (node (lf 3422855203) (lf 774704906270769180) (lf 3422855203) (lf 3422855203)) (node (lf 56630687948871) (lf 8043645207327418089526) (lf 56630687948871) (lf 56630687948871)) (node (lf 1957999) (lf 1008926171754922074) (lf 1957999) (lf 1957999))) (node (node (lf 352267) (lf 16107044875) (lf 130855037943876) (lf 352267)) (node (lf 90068884478223274941366282) (lf 1080949679992700956) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5302214727) (lf 13422395464) (lf 5302214727) (lf 5302214727)) (node (lf 16712130775) (lf 122054918258696) (lf 16712130775) (lf 16712130775))) (node (node (lf 12013756563) (lf 702645109854011416) (lf 12013756563) (lf 12013756563)) (node (lf 11879686289) (lf 125355869110316) (lf 11879686289) (lf 11879686289)) (node (lf 14430134423) (lf 1008911876090331200) (lf 14430134423) (lf 14430134423)) (node (lf 3490073) (lf 7453160227091591118868) (lf 3490073) (lf 3490073))) (node (node (lf 1286173) (lf 900803493458673688) (lf 1286173) (lf 1286173)) (node (lf 69823216672815) (lf 7896071253637961613364) (lf 69823216672815) (lf 69823216672815)) (node (lf 53332689952801) (lf 1117002667207360584) (lf 53332689952801) (lf 53332689952801)) (node (lf 3391821) (lf 104463671476246) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1597579) (lf 85771235967004) (lf 130853695766576) (lf 1597579)) (node (lf 55528894275619) (lf 819740899189112860) (lf 55528894275619) (lf 55528894275619)) (node (lf 8486466157489704943750) (lf 981884780365316150) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 132507192058031) (lf 1117015860944126048) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 774704907479523466) (lf 109958276907019) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 103915460059301) (lf 9150566931048665137180) (lf 103915460059301) (lf 103915460059301)) (node (lf 1712209) (lf 16107044940) (lf 1712209) (lf 1712209)) (node (lf 17181802684) (lf 81373255860236) (lf 17181802684) (lf 17181802684))) (node (node (lf 10537345173) (lf 8412490000317058220056) (lf 10537345173) (lf 10537345173)) (node (lf 12282388627) (lf 94565114150956) (lf 12282388627) (lf 12282388627)) (node (lf 1843401) (lf 981890280339488832) (lf 1843401) (lf 1843401)) (node (lf 3309863) (lf 6493992585651732906004) (lf 3309863) (lf 3309863))) (node (node (lf 103914654638221) (lf 1116976278525280280) (lf 103914654638221) (lf 103914654638221)) (node (lf 106115691421857) (lf 900818889976905780) (lf 106115691421857) (lf 106115691421857)) (node (lf 7181459523) (lf 1026943867054456908) (lf 7181459523) (lf 7181459523)) (node (lf 3375461) (lf 107762474844186) (lf 3375461) (lf 3375461)))) (node (node (node (lf 11074084997) (lf 98961147199499) (lf 111063962566726) (lf 11074084997)) (node (lf 15369281669) (lf 126454307012636) (lf 15369281669) (lf 15369281669)) (node (lf 14027399365) (lf 8412697182392592056374) (lf 14027399365) (lf 14027399365)) (node (lf 141303419117745) (lf 5682227753418909384712) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 2214731789) (lf 8456339467) (lf 2214731789) (lf 2214731789)) (node (lf 3154468903) (lf 1116978477548781596) (lf 3154468903) (lf 3154468903)) (node (lf 1080987069898670280) (lf 14630764634) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 3293443) (lf 7674539165976971395084) (lf 3293443) (lf 3293443))) (node (node (lf 100615582834835) (lf 810731504266543128) (lf 100615582834835) (lf 100615582834835)) (node (lf 103366241058964) (lf 9150620983040286703660) (lf 103366241058964) (lf 103366241058964)) (node (lf 120410684874907) (lf 981894675969966152) (lf 120410684874907) (lf 120410684874907)) (node (lf 3359031) (lf 114359142055956) (lf 3359031) (lf 3359031))) (node (node (lf 1318945) (lf 8486511163792654336024) (lf 1318945) (lf 1318945)) (node (lf 97322144410151951708749891) (lf 8265123228703135580212) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 129757741858980) (lf 1117024657037197388) (lf 129757741858980) (lf 129757741858980)) (node (lf 3457393) (lf 1310752) (lf 3457393) (lf 3457393)))) (node (node (node (lf 1368199) (lf 100064887128118) (lf 7674728344649111994430) (lf 1368199)) (node (lf 15503581351) (lf 900805692481929244) (lf 15503581351) (lf 15503581351)) (node (lf 44535388921925) (lf 1080963973644107830) (lf 44535388921925) (lf 44535388921925)) (node (lf 1859795) (lf 82472499068936) (lf 1859795) (lf 1859795))) (node (node (lf 11879587985) (lf 123154631475296) (lf 11879587985) (lf 11879587985)) (node (lf 8781505959783715651750) (lf 7379517379178834346028) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14430134419) (lf 16107044970) (lf 14430134419) (lf 14430134419)) (node (lf 3260685) (lf 108861046964236) (lf 3260685) (lf 3260685))) (node (node (lf 1261025489527668744) (lf 125354526933016) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 1107989974220161190) (lf 9150404814656219037748) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 69825364451415) (lf 8486484168583169130568) (lf 69825364451415) (lf 69825364451415)) (node (lf 3178821) (lf 91269531746326) (lf 3178821) (lf 3178821))) (node (node (lf 87046201075363972785569808) (lf 83571340296216) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 11953832472922519257092) (lf 1116991672091082804) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 135805189808295) (lf 8855464093750886432854) (lf 135805189808295) (lf 135805189808295)) (node (lf 3383707) (lf 1343524) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 548899) (lf 774704900767711243) (lf 1392682) (lf 548899)) (node (lf 11208532131) (lf 7379508363183486566428) (lf 11208532131) (lf 11208532131)) (node (lf 113812943986883) (lf 864791191127326774) (lf 113812943986883) (lf 113812943986883)) (node (lf 62129856929839) (lf 1035947768177016922) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 1400971) (lf 16644137080) (lf 8781587036667273412678) (lf 1400971)) (node (lf 783720904639398026) (lf 8265105201110486532124) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 7449862223) (lf 125357748158536) (lf 7449862223) (lf 7449862223)) (node (lf 16577650871) (lf 7305766411889671651336) (lf 16577650871) (lf 16577650871))) (node (node (lf 15944596496403) (lf 8412417942723020161048) (lf 15944596496403) (lf 15944596496403)) (node (lf 16174817457) (lf 136350985551916) (lf 16174817457) (lf 16174817457)) (node (lf 16577650887) (lf 1080969471202000960) (lf 16577650887) (lf 16577650887)) (node (lf 3293467) (lf 8781325800401094754324) (lf 3293467) (lf 3293467))) (node (node (lf 18143888187405) (lf 8486403077401597247512) (lf 18143888187405) (lf 18143888187405)) (node (lf 105565935550638) (lf 8486367063997741006900) (lf 105565935550638) (lf 105565935550638)) (node (lf 17248821471) (lf 1035945568885194828) (lf 17248821471) (lf 17248821471)) (node (lf 3244369) (lf 7674737329858134196246) (lf 3244369) (lf 3244369)))) (node (node (node (lf 7158066364012550996100) (lf 1116978478823964700) (lf 108864402407486) (lf 7158066364012550996100)) (node (lf 10773348923200854310916) (lf 8412535038512355262492) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 44535120453641) (lf 100062672289846) (lf 44535120453641) (lf 44535120453641)) (node (lf 1080995317645164718) (lf 1080989262411546724) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 81605370723245044590002182) (lf 119852807847943) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 103915460010125) (lf 1008892085552283676) (lf 103915460010125) (lf 103915460010125)) (node (lf 44535388905489) (lf 125358687682646) (lf 44535388905489) (lf 44535388905489)) (node (lf 1720444884563509310) (lf 6493929530858903093260) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 10537312389) (lf 9150359763266782461976) (lf 10537312389) (lf 10537312389)) (node (lf 169328347856932) (lf 8043744281021662281772) (lf 169328347856932) (lf 169328347856932)) (node (lf 1646745) (lf 9150593972437638709312) (lf 1646745) (lf 1646745)) (node (lf 3309867) (lf 96766955749396) (lf 3309867) (lf 3309867))) (node (node (lf 846763051944411276) (lf 8412679151501408124952) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 106115557105825) (lf 1026919677798481972) (lf 106115557105825) (lf 106115557105825)) (node (lf 15504007363) (lf 1117015860944044108) (lf 15504007363) (lf 15504007363)) (node (lf 3539301) (lf 122056126218266) (lf 3539301) (lf 3539301)))) (node (node (node (lf 13221601413) (lf 12214255623) (lf 130855172161606) (lf 13221601413)) (node (lf 8412526040113556504708) (lf 10470015004) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 936859236700815496) (lf 8412724203990356328502) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 9445818464107209818288) (lf 6493884492663606050824) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 3288473609) (lf 1026938372113596502) (lf 3288473609) (lf 3288473609)) (node (lf 7449468967) (lf 6715425585324827770924) (lf 7449468967) (lf 7449468967)) (node (lf 8855446076609906933904) (lf 131956428636256) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 3514795) (lf 7305631306099873546252) (lf 3514795) (lf 3514795))) (node (node (lf 963853893275631750) (lf 819738700165857304) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 11437512784544503578662) (lf 9150666019036560490540) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 120410617757850) (lf 109958276939848) (lf 120410617757850) (lf 120410617757850)) (node (lf 3522871) (lf 7010456384819777716246) (lf 3522871) (lf 3522871))) (node (node (lf 18143888220177) (lf 1008889887871205400) (lf 18143888220177) (lf 18143888220177)) (node (lf 15235326147) (lf 9150566944242804670516) (lf 15235326147) (lf 15235326147)) (node (lf 1892455) (lf 8412697199984778100822) (lf 1892455) (lf 1892455)) (node (lf 3252619) (lf 7674701306558673305632) (lf 3252619) (lf 3252619)))) (node (node (node (lf 79791760533807327459983364) (lf 13422878792) (lf 8191246185913173721150) (lf 79791760533807327459983364)) (node (lf 11879637157) (lf 8412616103305648078876) (lf 11879637157) (lf 11879637157)) (node (lf 42336231399437) (lf 1080963974583681078) (lf 42336231399437) (lf 42336231399437)) (node (lf 2023543) (lf 84671522357256) (lf 2023543) (lf 2023543))) (node (node (lf 1204243) (lf 1117018061242564708) (lf 1204243) (lf 1204243)) (node (lf 62126769446957) (lf 8264961094718503436332) (lf 62126769446957) (lf 62126769446957)) (node (lf 1728661) (lf 16107159664) (lf 1728661) (lf 1728661)) (node (lf 3260687) (lf 1146892) (lf 3260687) (lf 3260687))) (node (node (lf 10805780631) (lf 136349643374616) (lf 10805780631) (lf 10805780631)) (node (lf 12953559221) (lf 12080218164) (lf 12953559221) (lf 12953559221)) (node (lf 105785658228184424664121374) (lf 9150593976835685220424) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3342661) (lf 96767089967126) (lf 3342661) (lf 3342661))) (node (node (lf 106113677893777) (lf 6641602571436743295004) (lf 106113677893777) (lf 106113677893777)) (node (lf 125907571876035) (lf 117659958689846) (lf 125907571876035) (lf 125907571876035)) (node (lf 1108012517094375590) (lf 1035945570495938646) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 83571943604235) (lf 108862791794726) (lf 83571943604235) (lf 83571943604235))))) (node (node (node (node (lf 1204357) (lf 864776894657298443) (lf 108863060230186) (lf 1204357)) (node (lf 11476983971) (lf 8264952078723155656732) (lf 11476983971) (lf 11476983971)) (node (lf 118211393151171) (lf 7896107283534492270646) (lf 118211393151171) (lf 118211393151171)) (node (lf 69826572574799) (lf 119855224012890) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 80999653353768227677749252) (lf 1026926274868150283) (lf 130855440597066) (lf 80999653353768227677749252)) (node (lf 1417261) (lf 8855401011470265925660) (lf 1417261) (lf 1417261)) (node (lf 16040730831) (lf 136352864600136) (lf 16040730831) (lf 16040730831)) (node (lf 25233924214) (lf 107761266884616) (lf 25233924214) (lf 25233924214))) (node (node (lf 29138736029701) (lf 9150287705672744402968) (lf 29138736029701) (lf 29138736029701)) (node (lf 1466419) (lf 900814488574951468) (lf 1466419) (lf 1466419)) (node (lf 9076798001593970114710) (lf 8265105220901695832128) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3244321) (lf 7674539170375017906196) (lf 3244321) (lf 3244321))) (node (node (lf 88521223397525) (lf 900803496814116888) (lf 88521223397525) (lf 88521223397525)) (node (lf 12819284142) (lf 864790092957876276) (lf 12819284142) (lf 12819284142)) (node (lf 17248821409) (lf 117656200593484) (lf 17248821409) (lf 17248821409)) (node (lf 3178845) (lf 114359276273686) (lf 3178845) (lf 3178845)))) (node (node (node (lf 4630585349) (lf 11543085067) (lf 1556542) (lf 4630585349)) (node (lf 99517413499043) (lf 819740902544556060) (lf 99517413499043) (lf 99517413499043)) (node (lf 1477220814650114056) (lf 8265105215404137693238) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 202317723713616) (lf 126452293779558) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 1695889) (lf 123154631229516) (lf 1695889) (lf 1695889)) (node (lf 8707655931444491223180) (lf 8486529180390187106332) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 62127843385361) (lf 136353804124246) (lf 62127843385361) (lf 62127843385361)) (node (lf 17248952545) (lf 7453160222693544607756) (lf 17248952545) (lf 17248952545))) (node (node (lf 47830433718291) (lf 7379508360984463310872) (lf 47830433718291) (lf 47830433718291)) (node (lf 103915996995749) (lf 963864886713696300) (lf 103915996995749) (lf 103915996995749)) (node (lf 16711950489) (lf 8855464081656258527296) (lf 16711950489) (lf 16711950489)) (node (lf 3211569) (lf 114359142055956) (lf 3211569) (lf 3211569))) (node (node (lf 4228128799) (lf 9150548914451132366872) (lf 4228128799) (lf 4228128799)) (node (lf 1153027620231151776) (lf 98964502839348) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 55531981545509) (lf 1080989262411497548) (lf 55531981545509) (lf 55531981545509)) (node (lf 3441003) (lf 7674611234566125731872) (lf 3441003) (lf 3441003)))) (node (node (node (lf 7231862348606289805445) (lf 963870384875814966) (lf 130855440597066) (lf 7231862348606289805445)) (node (lf 56628540203047) (lf 8043645193033766928412) (lf 56628540203047) (lf 56628540203047)) (node (lf 99739700883462732043010058) (lf 1008906380545622070) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 974899) (lf 81372987424776) (lf 974899) (lf 974899))) (node (node (lf 5436219409) (lf 1008926169741606919) (lf 5436219409) (lf 5436219409)) (node (lf 12819243183) (lf 7896017206044386557996) (lf 12819243183) (lf 12819243183)) (node (lf 5839151171) (lf 15301689444) (lf 5839151171) (lf 5839151171)) (node (lf 3211529) (lf 8781370831999322030092) (lf 3211529) (lf 3211529))) (node (node (lf 1253401) (lf 819738702179123224) (lf 1253401) (lf 1253401)) (node (lf 105015642841255) (lf 7379517383576880857140) (lf 105015642841255) (lf 105015642841255)) (node (lf 794701) (lf 8043744296414825070664) (lf 794701) (lf 794701)) (node (lf 3350935) (lf 7453205264187376533526) (lf 3350935) (lf 3350935))) (node (node (lf 35736342700049) (lf 9150611964845915668504) (lf 35736342700049) (lf 35736342700049)) (node (lf 14161633475) (lf 8855446060660679245876) (lf 14161633475) (lf 14161633475)) (node (lf 13208400238163494748198) (lf 981902374967394390) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3449251) (lf 108862389141536) (lf 3449251) (lf 3449251)))) (node (node (node (lf 10268778629) (lf 15033171975) (lf 8191291221909447508030) (lf 10268778629)) (node (lf 96768164659336) (lf 9150485866255372320796) (lf 96768164659336) (lf 96768164659336)) (node (lf 5436448781) (lf 117660629778496) (lf 5436448781) (lf 5436448781)) (node (lf 8121147447) (lf 6493992579054663139336) (lf 8121147447) (lf 8121147447))) (node (node (lf 1812127763) (lf 1117024658312331376) (lf 1812127763) (lf 1812127763)) (node (lf 11216124826914795126800) (lf 8855256905078282829868) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1761367) (lf 8265042170506912530496) (lf 1761367) (lf 1761367)) (node (lf 3227925) (lf 104463000387596) (lf 3227925) (lf 3227925))) (node (node (lf 720660063086346376) (lf 7896071238244798824472) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 12685058205) (lf 125356405981236) (lf 12685058205) (lf 12685058205)) (node (lf 122610245099727) (lf 8855473093253559795784) (lf 122610245099727) (lf 122610245099727)) (node (lf 3293511) (lf 111060741341206) (lf 3293511) (lf 3293511))) (node (node (lf 123708011454609) (lf 7379472334386467536924) (lf 123708011454609) (lf 123708011454609)) (node (lf 125907571875973) (lf 126456051843126) (lf 125907571875973) (lf 125907571875973)) (node (lf 1630363545429098570) (lf 9150666042126304673878) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 10201653272) (lf 1359910) (lf 10201653272) (lf 10201653272))))) (node (node (node (node (lf 1335431) (lf 981870490002604060) (lf 108863462883376) (lf 1335431)) (node (lf 15235113123) (lf 810733703289798684) (lf 15235113123) (lf 15235113123)) (node (lf 7896134315035445444742) (lf 8855337975369133785142) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 61030076833839) (lf 8855464099248444571744) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 95118293049477) (lf 1080969471201902603) (lf 95118293049477) (lf 95118293049477)) (node (lf 26941055082509) (lf 8412697168098940895260) (lf 26941055082509) (lf 26941055082509)) (node (lf 14966972615) (lf 15033172044) (lf 14966972615) (lf 14966972615)) (node (lf 17181909238) (lf 122054918258696) (lf 17181909238) (lf 17181909238))) (node (node (lf 10537312403) (lf 94568200896536) (lf 10537312403) (lf 10537312403)) (node (lf 12282405043) (lf 963864884029259820) (lf 12282405043) (lf 12282405043)) (node (lf 1761433) (lf 8855401031261475225664) (lf 1761433) (lf 1761433)) (node (lf 3162407) (lf 7010483405318030360596) (lf 3162407) (lf 3162407))) (node (node (lf 103914386186389) (lf 1026904284635693080) (lf 103914386186389) (lf 103914386186389)) (node (lf 175926223028256) (lf 8412616116499787612212) (lf 175926223028256) (lf 175926223028256)) (node (lf 6913040483) (lf 119853881704524) (lf 6913040483) (lf 6913040483)) (node (lf 3277151) (lf 87971265249306) (lf 3277151) (lf 3277151)))) (node (node (node (lf 2483200005) (lf 12080021515) (lf 114362363281476) (lf 2483200005)) (node (lf 11611185285) (lf 117658213859356) (lf 11611185285) (lf 11611185285)) (node (lf 13490512069) (lf 8855401025763917086774) (lf 13490512069) (lf 13490512069)) (node (lf 132507192107185) (lf 1117024657037197418) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1695879) (lf 9329000524) (lf 1695879) (lf 1695879)) (node (lf 3288719403) (lf 1035913683316555804) (lf 3288719403) (lf 3288719403)) (node (lf 132506252353743) (lf 126458467762266) (lf 132506252353743) (lf 132506252353743)) (node (lf 3162371) (lf 6272586616372495335436) (lf 3162371) (lf 3162371))) (node (node (lf 84022336846697872777953286) (lf 8412526029114077249560) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 103366241173668) (lf 981879285223211052) (lf 103366241173668) (lf 103366241173668)) (node (lf 6376087635) (lf 1080969471202246720) (lf 6376087635) (lf 6376087635)) (node (lf 3391797) (lf 7453376399873705295892) (lf 3391797) (lf 3391797))) (node (node (lf 6375596059) (lf 8855419023669752184856) (lf 6375596059) (lf 6375596059)) (node (lf 1597507) (lf 8486466143189543338036) (lf 1597507) (lf 1597507)) (node (lf 195719848296484) (lf 126452293746764) (lf 195719848296484) (lf 195719848296484)) (node (lf 3309935) (lf 108862389141536) (lf 3309935) (lf 3309935)))) (node (node (node (lf 319495) (lf 1026920777309929483) (lf 1818718) (lf 319495)) (node (lf 11745419427) (lf 864776897476165660) (lf 11745419427) (lf 11745419427)) (node (lf 113263322349706) (lf 1026920779055136822) (lf 113263322349706) (lf 113263322349706)) (node (lf 1666396739890462770) (lf 8191020976244990836744) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 14026940557) (lf 1080983764853276679) (lf 14026940557) (lf 14026940557)) (node (lf 16040452267) (lf 9150395803058917769260) (lf 16040452267) (lf 16040452267)) (node (lf 1728707) (lf 15435907174) (lf 1728707) (lf 1728707)) (node (lf 3326217) (lf 96766418878476) (lf 3326217) (lf 3326217))) (node (node (lf 18143619751945) (lf 109961363914776) (lf 18143619751945) (lf 18143619751945)) (node (lf 135802505322663) (lf 8264961099116549947444) (lf 135802505322663) (lf 135802505322663)) (node (lf 1826911) (lf 963880278534307912) (lf 1826911) (lf 1826911)) (node (lf 3473729) (lf 6272631657866327261206) (lf 3473729) (lf 3473729))) (node (node (lf 87046200935750735069642768) (lf 9150620972045170425880) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 55530236715075) (lf 1026919679543509044) (lf 55530236715075) (lf 55530236715075)) (node (lf 127008828350631) (lf 8855446079352376918102) (lf 127008828350631) (lf 127008828350631)) (node (lf 3187075) (lf 93469494558756) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13490135177) (lf 15301640203) (lf 108864805060676) (lf 13490135177)) (node (lf 11812520072) (lf 1008892084881031196) (lf 11812520072) (lf 11812520072)) (node (lf 5436465227) (lf 126456722931776) (lf 5436465227) (lf 5436465227)) (node (lf 7986798679) (lf 107761266884616) (lf 7986798679) (lf 7986798679))) (node (node (lf 14161191059) (lf 6715317487938654404632) (lf 14161191059) (lf 14161191059)) (node (lf 12953460911) (lf 11543347244) (lf 12953460911) (lf 12953460911)) (node (lf 12618104422856248672278) (lf 8855337980866691924032) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3227927) (lf 6272568606372032331796) (lf 3227927) (lf 3227927))) (node (node (lf 85772310036618) (lf 864774698452910104) (lf 85772310036618) (lf 85772310036618)) (node (lf 35738356211759) (lf 136351522422836) (lf 35738356211759) (lf 35738356211759)) (node (lf 122610177982670) (lf 1117002666804592712) (lf 122610177982670) (lf 122610177982670)) (node (lf 3162443) (lf 130851950936086) (lf 3162443) (lf 3162443))) (node (node (lf 1008911880453062800) (lf 8486276978811053899804) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 47833655337027) (lf 12214845494) (lf 47833655337027) (lf 47833655337027)) (node (lf 16175177957) (lf 8486511200076538052698) (lf 16175177957) (lf 16175177957)) (node (lf 963853892201398296) (lf 7674737338654227218470) (lf 963853892201398296) (lf 963853892201398296)))))) (node (node (node (node (node (lf 286731) (lf 1080947480969019403) (lf 96768432144426) (lf 286731)) (node (lf 2886000675) (lf 6715425576528734748700) (lf 2886000675) (lf 2886000675)) (node (lf 98530627489893313900199942) (lf 8265006136212335362102) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 62129856929895) (lf 1026940568922259546) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 614411) (lf 16107266160) (lf 111063962566726) (lf 614411)) (node (lf 10994736874783047434250) (lf 1116978477548535836) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 7449731147) (lf 117661166649416) (lf 7449731147) (lf 7449731147)) (node (lf 16712130743) (lf 1114120) (lf 16712130743) (lf 16712130743))) (node (node (lf 14161240211) (lf 7895909108658213191704) (lf 14161240211) (lf 14161240211)) (node (lf 16174686381) (lf 126455380754476) (lf 16174686381) (lf 16174686381)) (node (lf 14967038151) (lf 1026926274868248640) (lf 14967038151) (lf 14967038151)) (node (lf 3195163) (lf 7674521155976508391444) (lf 3195163) (lf 3195163))) (node (node (lf 18143888236565) (lf 8043681219631762702360) (lf 18143888236565) (lf 18143888236565)) (node (lf 11732417495893667069982) (lf 8043645206227906461748) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 6510223393) (lf 981902372551442508) (lf 6510223393) (lf 6510223393)) (node (lf 3440973) (lf 7453367393773962166294) (lf 3440973) (lf 3440973)))) (node (node (node (lf 1335443) (lf 1080949679992307719) (lf 108863462883376) (lf 1335443)) (node (lf 29140078338053) (lf 7896026204447548293148) (lf 29140078338053) (lf 29140078338053)) (node (lf 1646665) (lf 1008906378532192310) (lf 1646665) (lf 1646665)) (node (lf 131957436235982) (lf 9150666047623862812768) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 774704907278172292) (lf 1117002667811340360) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 95119232770189) (lf 981870489130188828) (lf 95119232770189) (lf 95119232770189)) (node (lf 62127843434569) (lf 16643981388) (lf 62127843434569) (lf 62127843434569)) (node (lf 69826438225983) (lf 5903633720499123699724) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 99516071190661) (lf 8486276976612030644248) (lf 99516071190661) (lf 99516071190661)) (node (lf 819754100241744018) (lf 1080958476085723180) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 2040033) (lf 8412724209487914467392) (lf 2040033) (lf 2040033)) (node (lf 3162411) (lf 6494019607249497178132) (lf 3162411) (lf 3162411))) (node (node (lf 720662262378037388) (lf 83571340050456) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 106115691323553) (lf 963869282075770932) (lf 106115691323553) (lf 106115691323553)) (node (lf 15504023779) (lf 1035951066443415628) (lf 15504023779) (lf 15504023779)) (node (lf 3391845) (lf 108861986488346) (lf 3391845) (lf 3391845)))) (node (node (node (lf 13221568645) (lf 98965375254580) (lf 114362497499206) (lf 13221568645)) (node (lf 99517413499013) (lf 10469851164) (lf 99517413499013) (lf 99517413499013)) (node (lf 114912455598217) (lf 8486484158687564480566) (lf 114912455598217) (lf 114912455598217)) (node (lf 1153054011731837136) (lf 5903588682303826657288) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 3288473613) (lf 981902375839809622) (lf 3288473613) (lf 3288473613)) (node (lf 4228243499) (lf 85770363551772) (lf 4228243499) (lf 4228243499)) (node (lf 1008921229322158224) (lf 125359358771296) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 3318163) (lf 6272613637970259607564) (lf 3318163) (lf 3318163))) (node (node (lf 118209782161559) (lf 100065759117336) (lf 118209782161559) (lf 118209782161559)) (node (lf 1499191) (lf 1035922480751755308) (lf 1499191) (lf 1499191)) (node (lf 122060489244874) (lf 1008916274136842312) (lf 122060489244874) (lf 122060489244874)) (node (lf 3408183) (lf 122055723565076) (lf 3408183) (lf 3408183))) (node (node (lf 18144022470681) (lf 1008889886529028120) (lf 18144022470681) (lf 18144022470681)) (node (lf 13356277955) (lf 8412697181293080428596) (lf 13356277955) (lf 13356277955)) (node (lf 125909249589412) (lf 131949851967564) (lf 125909249589412) (lf 125909249589412)) (node (lf 3482023) (lf 130852622024736) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1630343) (lf 1080963973643681803) (lf 8191237178713918963774) (lf 1630343)) (node (lf 15503646887) (lf 7896107269240841109532) (lf 15503646887) (lf 15503646887)) (node (lf 5436448843) (lf 1116992771199942710) (lf 5436448843) (lf 5436448843)) (node (lf 1859763) (lf 7674521149379438624776) (lf 1859763) (lf 1859763))) (node (node (lf 14027071633) (lf 125351439925259) (lf 14027071633) (lf 14027071633)) (node (lf 1450033) (lf 819749695282135084) (lf 1450033) (lf 1450033)) (node (lf 14698569923) (lf 16643981418) (lf 14698569923) (lf 14698569923)) (node (lf 3162383) (lf 111060070252556) (lf 3162383) (lf 3162383))) (node (node (lf 88520954929301) (lf 126454038577176) (lf 88520954929301) (lf 88520954929301)) (node (lf 1107989974220161174) (lf 819754096684089396) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 69825364418639) (lf 981894677043822664) (lf 69825364418639) (lf 69825364418639)) (node (lf 3195205) (lf 6494019608349008805910) (lf 3195205) (lf 3195205))) (node (node (lf 88521223381137) (lf 9150666008041444212760) (lf 88521223381137) (lf 88521223381137)) (node (lf 97926681079912863791333380) (lf 105565330604086) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1108016365720846534) (lf 1026938371241181270) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3441023) (lf 130852890460196) (lf 3441023) (lf 3441023))))) (node (node (node (node (lf 77978150488493595035746308) (lf 819740903416971292) (lf 130853293113386) (lf 77978150488493595035746308)) (node (lf 11476967587) (lf 810733699934355484) (lf 11476967587) (lf 11476967587)) (node (lf 127007083520195) (lf 8855301946572114755638) (lf 127007083520195) (lf 127007083520195)) (node (lf 69826572574823) (lf 8855473103149164445786) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 1663115) (lf 1138814) (lf 122059079008326) (lf 1663115)) (node (lf 95669055742090) (lf 8412679153700431380508) (lf 95669055742090) (lf 95669055742090)) (node (lf 14027448523) (lf 126457259802696) (lf 14027448523) (lf 14027448523)) (node (lf 1117028512710705334) (lf 7674701293364533772296) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 29138736029715) (lf 8486204919017992585240) (lf 29138736029715) (lf 29138736029715)) (node (lf 16174686353) (lf 11543756844) (lf 16174686353) (lf 16174686353)) (node (lf 14430036119) (lf 1116998268757835840) (lf 14430036119) (lf 14430036119)) (node (lf 3326235) (lf 84672327663636) (lf 3326235) (lf 3326235))) (node (node (lf 2214830101) (lf 900803495471939608) (lf 2214830101) (lf 2214830101)) (node (lf 12886466742) (lf 864790091615698996) (lf 12886466742) (lf 12886466742)) (node (lf 15101321377) (lf 117654858416204) (lf 15101321377) (lf 15101321377)) (node (lf 3342673) (lf 8191246163922941165590) (lf 3342673) (lf 3342673)))) (node (node (node (lf 872488965) (lf 819749693805658119) (lf 111063425695806) (lf 872488965)) (node (lf 11611185315) (lf 8486322014807327686684) (lf 11611185315) (lf 11611185315)) (node (lf 44535120437257) (lf 1080963973643862070) (lf 44535120437257) (lf 44535120437257)) (node (lf 131407076245678) (lf 1117018059967381604) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1187979) (lf 119856096297036) (lf 1187979) (lf 1187979)) (node (lf 130303739076749) (lf 8855446047466539712540) (lf 130303739076749) (lf 130303739076749)) (node (lf 62128917192781) (lf 126458199326806) (lf 62128917192781) (lf 62128917192781)) (node (lf 17249018097) (lf 82472767504396) (lf 17249018097) (lf 17249018097))) (node (node (lf 12147990677) (lf 774702707247513624) (lf 12147990677) (lf 12147990677)) (node (lf 169328347856916) (lf 8412679162496524402732) (lf 169328347856916) (lf 169328347856916)) (node (lf 2039961) (lf 1008911878103760960) (lf 2039961) (lf 2039961)) (node (lf 3391789) (lf 104463537258516) (lf 3391789) (lf 3391789))) (node (node (lf 846764701413179532) (lf 8486466127796380549144) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 141300197630113) (lf 1035926877187440692) (lf 141300197630113) (lf 141300197630113)) (node (lf 15504007331) (lf 123153758814284) (lf 15504007331) (lf 15504007331)) (node (lf 3359079) (lf 1261594) (lf 3359079) (lf 3359079)))) (node (node (node (lf 11074183301) (lf 12214255627) (lf 114362765934666) (lf 11074183301)) (node (lf 1368103) (lf 7379562406379015110684) (lf 1368103) (lf 1368103)) (node (lf 1663051) (lf 8486511180285328752694) (lf 1663051) (lf 1663051)) (node (lf 1153054011731607728) (lf 5534689829625983565832) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 5435957257) (lf 1080981565829988359) (lf 5435957257) (lf 5435957257)) (node (lf 7449600047) (lf 98967589650476) (lf 7449600047) (lf 7449600047)) (node (lf 1080987069898621072) (lf 136354475212896) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 3547567) (lf 7453205258689818394636) (lf 3547567) (lf 3547567))) (node (node (lf 7896026202252887867526) (lf 8264961083723387158552) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 11437512784544503578646) (lf 1116987274044571692) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 794715) (lf 1080973869248512072) (lf 794715) (lf 794715)) (node (lf 3244351) (lf 8191048005539336503318) (lf 3244351) (lf 3244351))) (node (node (lf 35736342732825) (lf 8486529178191163850776) (lf 35736342732825) (lf 35736342732825)) (node (lf 13624729795) (lf 981883683269722164) (lf 13624729795) (lf 13624729795)) (node (lf 61029808136231) (lf 8486484176279750525014) (lf 61029808136231) (lf 61029808136231)) (node (lf 3375481) (lf 104464342564896) (lf 3375481) (lf 3375481)))) (node (node (node (lf 9740205138888510980100) (lf 13422911560) (lf 108864402407486) (lf 9740205138888510980100)) (node (lf 11208532105) (lf 8486403079600620503068) (lf 11208532105) (lf 11208532105)) (node (lf 5167996941) (lf 1116992771602710582) (lf 5167996941) (lf 5167996941)) (node (lf 8523817079) (lf 87970057289736) (lf 8523817079) (lf 8523817079))) (node (node (lf 1543675923) (lf 125352782102539) (lf 1543675923) (lf 1543675923)) (node (lf 62125695672337) (lf 8412535047308448284716) (lf 62125695672337) (lf 62125695672337)) (node (lf 14161584277) (lf 16644030584) (lf 14161584277) (lf 14161584277)) (node (lf 3293455) (lf 130851279847436) (lf 3293455) (lf 3293455))) (node (node (lf 88520954912905) (lf 10201579544) (lf 88520954912905) (lf 88520954912905)) (node (lf 12953559213) (lf 117659824472116) (lf 12953559213) (lf 12953559213)) (node (lf 105785658228184424395685918) (lf 1008916276150272072) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3162439) (lf 104463671476246) (lf 3162439) (lf 3162439))) (node (node (lf 123705863938193) (lf 6715389547731715719196) (lf 123705863938193) (lf 123705863938193)) (node (lf 15369543875) (lf 119858981978166) (lf 15369543875) (lf 15369543875)) (node (lf 1108016365720617126) (lf 1080981565830152278) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 100064618266635) (lf 111061815083046) (lf 100064618266635) (lf 100064618266635))))) (node (node (node (node (lf 1335429) (lf 85767007469575) (lf 111062083518506) (lf 1335429)) (node (lf 12013854883) (lf 8412526031313100505116) (lf 12013854883) (lf 12013854883)) (node (lf 127007486173379) (lf 8043681236124437119030) (lf 127007486173379) (lf 127007486173379)) (node (lf 69826572574767) (lf 1080983765792981082) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 81000833945388945089052676) (lf 1035933474257108999) (lf 122059750096976) (lf 81000833945388945089052676)) (node (lf 26941055131685) (lf 9150548916650155622428) (lf 26941055131685) (lf 26941055131685)) (node (lf 13893198023) (lf 13422805064) (lf 13893198023) (lf 13893198023)) (node (lf 25233924214) (lf 8191246156226359771144) (lf 25233924214) (lf 25233924214))) (node (node (lf 10182728842672787832836) (lf 702645113209454616) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 3691421747) (lf 7896107278036934131756) (lf 3691421747) (lf 3691421747)) (node (lf 1843415) (lf 8412679173491640680512) (lf 1843415) (lf 1843415)) (node (lf 3277089) (lf 8191048004439824875540) (lf 3277089) (lf 3277089))) (node (node (lf 88521223397517) (lf 963853888912982040) (lf 88521223397517) (lf 88521223397517)) (node (lf 1581121) (lf 900818886621462580) (lf 1581121) (lf 1581121)) (node (lf 141302345375905) (lf 1008926169741606988) (lf 141302345375905) (lf 141302345375905)) (node (lf 3195229) (lf 7010483408616565243930) (lf 3195229) (lf 3195229)))) (node (node (node (lf 1409392645) (lf 11543863340) (lf 130854635290686) (lf 1409392645)) (node (lf 125905692565667) (lf 105563585773596) (lf 125905692565667) (lf 125905692565667)) (node (lf 1477224663142154248) (lf 8412679167994082541622) (lf 1477224663142154248) (lf 1477224663142154248)) (node (lf 202317723713584) (lf 9150666050922397696102) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 1433739) (lf 125351037075467) (lf 1433739) (lf 1433739)) (node (lf 8707709976289488486540) (lf 1026906484061798428) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 101553310987325458780586000) (lf 14362329174) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 17248952513) (lf 7674521151578461880332) (lf 17248952513) (lf 17248952513))) (node (node (lf 47830836387863) (lf 810731500911099928) (lf 47830836387863) (lf 47830836387863)) (node (lf 103915996995733) (lf 8265123224305089069100) (lf 103915996995733) (lf 103915996995733)) (node (lf 16711753881) (lf 1026926276613275712) (lf 16711753881) (lf 16711753881)) (node (lf 3244337) (lf 122055723565076) (lf 3244337) (lf 3244337))) (node (node (lf 6375612447) (lf 963853891597418520) (lf 6375612447) (lf 6375612447)) (node (lf 9445602264933595480224) (lf 8043744285419708792884) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 195719848542276) (lf 125352782102604) (lf 195719848542276) (lf 195719848542276)) (node (lf 3457387) (lf 96767761055776) (lf 3457387) (lf 3457387)))) (node (node (node (lf 1105927) (lf 963870381587218443) (lf 122059750096976) (lf 1105927)) (node (lf 10846928735012479320070) (lf 8265006121918684200988) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 99740291179273090748661770) (lf 8486529194683838267446) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 811091) (lf 7305577260705321746440) (lf 811091) (lf 811091))) (node (node (lf 9731940489) (lf 1008926172627337306) (lf 9731940489) (lf 9731940489)) (node (lf 16040468655) (lf 8264952087519248678956) (lf 16040468655) (lf 16040468655)) (node (lf 5839151123) (lf 131956697071716) (lf 5839151123) (lf 5839151123)) (node (lf 3227913) (lf 90169349013516) (lf 3227913) (lf 3227913))) (node (node (lf 18143619768341) (lf 8855256894083166552088) (lf 18143619768341) (lf 18143619768341)) (node (lf 105015642841239) (lf 819754093328646196) (lf 105015642841239) (lf 105015642841239)) (node (lf 794653) (lf 8265105225299742343240) (lf 794653) (lf 794653)) (node (lf 3375425) (lf 7674566193072293806102) (lf 3375425) (lf 3375425))) (node (node (lf 53328528744465) (lf 1026904286380720152) (lf 53328528744465) (lf 53328528744465)) (node (lf 15235375299) (lf 1008905281033994292) (lf 15235375299) (lf 15235375299)) (node (lf 13208400242012120989734) (lf 8412724221582542372950) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 3473785) (lf 8781559994178788212768) (lf 3473785) (lf 3473785)))) (node (node (node (lf 13490004101) (lf 15033491552) (lf 114361960628286) (lf 13490004101)) (node (lf 11812520100) (lf 900805695837372444) (lf 11812520100) (lf 11812520100)) (node (lf 5167947789) (lf 119859653066816) (lf 5167947789) (lf 5167947789)) (node (lf 8523800679) (lf 91268592222216) (lf 8523800679) (lf 8523800679))) (node (node (lf 10134659219) (lf 136348771008632) (lf 10134659219) (lf 10134659219)) (node (lf 11216124835161333678096) (lf 819749698637578284) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 47834326425623) (lf 8412616123096857378880) (lf 47834326425623) (lf 47834326425623)) (node (lf 3277077) (lf 7674737324360576057356) (lf 3277077) (lf 3277077))) (node (node (lf 10404098780955983101962) (lf 8265006119719660945432) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 12684992669) (lf 126455917625396) (lf 12684992669) (lf 12684992669)) (node (lf 123160269373654) (lf 9150620998433449492552) (lf 123160269373654) (lf 123160269373654)) (node (lf 3408201) (lf 114359276273686) (lf 3408201) (lf 3408201))) (node (node (lf 864779649611399312) (lf 774704902915325980) (lf 864779649611399312) (lf 864779649611399312)) (node (lf 15369543813) (lf 12214681654) (lf 15369543813) (lf 15369543813)) (node (lf 1630363545429098538) (lf 1080981566769725526) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 900803497418096664) (lf 130853024677926) (lf 900803497418096664) (lf 900803497418096664))))) (node (node (node (node (lf 1597575) (lf 1026906486007955484) (lf 114361021104176) (lf 1597575)) (node (lf 8338730055520019054755) (lf 100066027552796) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8486430125394151096454) (lf 9150485880549023481910) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 69826438324271) (lf 1026943868799320160) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 6346382602072256233604) (lf 109960223096904) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1351106279510458380) (lf 8486484144393913319452) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 16040714439) (lf 15301640268) (lf 16040714439) (lf 16040714439)) (node (lf 2105581) (lf 130851011411976) (lf 2105581) (lf 2105581))) (node (node (lf 12147925139) (lf 7379472332187444281368) (lf 12147925139) (lf 12147925139)) (node (lf 12148170915) (lf 981879282807177260) (lf 12148170915) (lf 12148170915)) (node (lf 15101255881) (lf 8265123235300205346880) (lf 15101255881) (lf 15101255881)) (node (lf 3211559) (lf 7674566191972782178324) (lf 3211559) (lf 3211559))) (node (node (lf 103914386186381) (lf 1035911484024651800) (lf 103914386186381) (lf 103914386186381)) (node (lf 1441187619047604256) (lf 8486403092794760036404) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 7181475939) (lf 1080983764853276748) (lf 7181475939) (lf 7181475939)) (node (lf 3318163) (lf 93468823470106) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4630814725) (lf 900818886352863239) (lf 122058944790596) (lf 4630814725)) (node (lf 15369347237) (lf 119857237147676) (lf 15369347237) (lf 15369347237)) (node (lf 14027399367) (lf 9150548930943806783542) (lf 14027399367) (lf 14027399367)) (node (lf 141303419363505) (lf 136347898544234) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 1695919) (lf 131950724382796) (lf 1695919) (lf 1695919)) (node (lf 3288719399) (lf 8855473069064303984668) (lf 3288719399) (lf 3288719399)) (node (lf 132506252353737) (lf 14630600794) (lf 132506252353737) (lf 132506252353737)) (node (lf 3187075) (lf 84671790792716) (lf 3187075) (lf 3187075))) (node (node (lf 84023517438318590189256710) (lf 8486313005409049673752) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 103366241173652) (lf 1008900882987483180) (lf 103366241173652) (lf 103366241173652)) (node (lf 6376087627) (lf 1116998268758081600) (lf 6376087627) (lf 6376087627)) (node (lf 3424565) (lf 7674737328758622568468) (lf 3424565) (lf 3424565))) (node (node (lf 4228112407) (lf 9150566928849641881624) (lf 4228112407) (lf 4228112407)) (node (lf 4765294659) (lf 8855401024664405458996) (lf 4765294659) (lf 4765294659)) (node (lf 125909316706469) (lf 131948912394316) (lf 125909316706469) (lf 125909316706469)) (node (lf 3375473) (lf 111061412429856) (lf 3375473) (lf 3375473)))) (node (node (node (lf 581639) (lf 1035927978913873974) (lf 130856782774366) (lf 581639)) (node (lf 12282290339) (lf 8855301932278463594524) (lf 12282290339) (lf 12282290339)) (node (lf 119860593516682) (lf 1035927976967716918) (lf 119860593516682) (lf 119860593516682)) (node (lf 2023651) (lf 81372987424776) (lf 2023651) (lf 2023651))) (node (node (lf 10805715081) (lf 1117012563684425818) (lf 10805715081) (lf 10805715081)) (node (lf 12819226791) (lf 810742499382820908) (lf 12819226791) (lf 12819226791)) (node (lf 1728659) (lf 131956831289446) (lf 1728659) (lf 1728659)) (node (lf 3178765) (lf 96766418878476) (lf 3178765) (lf 3178765))) (node (node (lf 1261025489527685140) (lf 10201169944) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 135802505322647) (lf 8412535051706494795828) (lf 135802505322647) (lf 135802505322647)) (node (lf 53332690034775) (lf 9150548940839411433544) (lf 53332690034775) (lf 53332690034775)) (node (lf 3522881) (lf 6493992586751244533782) (lf 3522881) (lf 3522881))) (node (node (lf 87046201075363972919820312) (lf 1035911485635477528) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 55530505150531) (lf 8855473082258443518004) (lf 55530505150531) (lf 55530505150531)) (node (lf 135805726941383) (lf 9150593984532266614870) (lf 135805726941383) (lf 135805726941383)) (node (lf 3219847) (lf 96768029491236) (lf 3219847) (lf 3219847)))) (node (node (node (lf 7379382255801213173892) (lf 15301959780) (lf 111063828348996) (lf 7379382255801213173892)) (node (lf 11812503688) (lf 1026906483658948636) (lf 11812503688) (lf 11812503688)) (node (lf 5436465223) (lf 12885770304) (lf 5436465223) (lf 5436465223)) (node (lf 7986798647) (lf 108860778528776) (lf 7986798647) (lf 7986798647))) (node (node (lf 10403111059) (lf 85772107743256) (lf 10403111059) (lf 10403111059)) (node (lf 16174686383) (lf 117659287601196) (lf 16174686383) (lf 16174686383)) (node (lf 12618104419007622332438) (lf 9150485886046581620800) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3277079) (lf 6493929535256949604372) (lf 3277079) (lf 3277079))) (node (node (lf 119857237680266) (lf 8855301930079440338968) (lf 119857237680266) (lf 119857237680266)) (node (lf 35738356211743) (lf 12080627764) (lf 35738356211743) (lf 35738356211743)) (node (lf 1843297) (lf 109959619362888) (lf 1843297) (lf 1843297)) (node (lf 3195211) (lf 7453340372176197894166) (lf 3195211) (lf 3195211))) (node (node (lf 1008911880453030032) (lf 774704904928591900) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 47834058006599) (lf 7379562420672666271798) (lf 47834058006599) (lf 47834058006599)) (node (lf 16175177901) (lf 1008926170412744794) (lf 16175177901) (lf 16175177901)) (node (lf 981868290979348504) (lf 108862791794726) (lf 981868290979348504) (lf 981868290979348504)))))))
set_option maxRecDepth 524288 in
private def p31355 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1186047846084d701941354293811a0a4a146c08d05190a3e046828e85230234148441f80ce107a0a8c06302a1054e031815280ff018403f409f8112027a052c0890149053e031814e829b018c0a6417d811605f20c0c08b0301108603384208847019c211441d80ce1072861c3cf218542f602390bca143019485040a1834202828e1c6d50de71f7c3798116a3034604035517d810603c40c38176a2bf03dc0a5c0630295451e024913a8e4f03348af42878e4e0a1a394d1470e51453e02080d72275028604480d901414476044914e8ea745f41c4442580ce10923a7c5790af61c86270854c87731e7c3a94387859601740dd8387223a1c843e6874e87630ee435083b0a3833fbc1a48f74a37f183c70647838eaa1e0a3f4c081018e0a7401c80948e4b003c3f48724a37b03bc0ab813ca377051408450b3811a42ca223c047088d46e624e85f0a36f0a74376c0c72235096602e8258815b1bb405651b58082035c89e46fd80ba1bf28d9c0e92363124c060513fa27e026251bca4d143e0e0451b51af85fa03028d6c2ff01811bde3dd86f6a35712fc32851a98ede1b4a8d3c7610ebe0e82374c0ad0efe1ba28bbd17703c54696162911c8eff1f7c3bf51a381ca07e28d0c35b0729118e0478462a33f328c654919d8c323282004c349001146668cc8462a33700bc04c5199803e03028cbc593098d465635383888dcf02b437387dd0da601ba8c9c05902b604fa8c8c6e7015944868908258a2fb45f405647cb8fc21f2c32e514b80b2452a8c7c6d70e6d01c602c8070a29700cc035512f82b6032c15f80088e03016488c400980b21c043cf872504ae0024001912e8e03016436d8701229545f637687518f761d42384c2d507291bf607a81b9010a0d240bb917d0dfa1c22899c00f015a44cc360472d8f3e1cb289ac08d2269463616b862e8547083c151518b817e13328c4c0630a160532386c1bb01061c323b4c7cd0ed1461e10782b68e1b0e1c0bb87530f3e1c3289fd13f0159461616b8646a1a302348685183a2ea0e82151c08d05460a428c0d16503b545fe36b86e2a2fb03d409e517b85aa0e42141c085050545e6278844ca2ef1bf438a515b8112036c154915aa2eb1f4c3ad50d1842a0b6414947e98f3e1b123e9c7d50fa51bbe37780ac8f271e4c3d187e88e4f1c9c86882f2a2e7442c196517183e20eda8b7c6790ac61ab288ac3bb221f036488a47e38fca1f8c887516d892a03028b5c4a10af145a624487328eeb035c3ba51678f9a1c828b2c7150daf1f3436b515f80ba457a8a1c15b03b5050e02d80ad2286050a8b1d10b0d294586394914705e9432e02190caa2bf00c403546e18fbe1b82399c73305e9028e04480a2a2bb42ac3d2515b8096027a8acc7df0e51455e0f883baa2ab022402580a381ba028a22fc08f08bd44fe37387dd0dbd1dd60448041013d1c763048ac08d8f023c247845e8d7f1c7439286bf0d8e1b4c3ba913e8dd71bac056513fa27e01ba8a9c7250f3e1dd28a8c63319bd453e14a80a2a29b03d48a0514b80d6000409e5149812a0bcc37091478fbe1cd28a2c08f091e03028a0d14101591bf63e686fca2871bf43e686eaa2831bb4864813c8e731b1c39c513f800a102289ec0890145445604481a122291be63ee86f8a23301ac05691190da51c2e3dd870aa2770224050512da25a1c7289cc7dd0e391c1e3ef8706a26f0adc15d808d05b644d610782928edf1f743b751338fbe1ba20bfc08b02fd44c61ca82d507751bfe37f87bb0e4544be09e806b0df244b63ee86d2a2571c4c894c7df0de5449e27c8b34a23f023488f51258d8e1c92891c1f10b311ece3f087b2a2431c9405686c70ddd447e16d828ea23b081c12b511b85e61cce056873322331f7437351178792170a88ac049013d1f1605983948d971b2c3e251138486435a0c1c08b030542b633790ac8e9b0b8c1c846cf8d9e1d3210bc217043219aa368c6d10fc5051e0a38368a22319c4349510f8cde1ab2886c697065e442e3e8873d8fc21cf2364c7d30d921d6c1cd46d18da21f3c34b510981ce07f2883c67d080613ea882c31d067d440e1c89101817e15ea87fc323005943f6085832ea1f71abc34e50f98cde1a5a87bd0c5005943d633d86aca1e707641ce50f18eae1d163f28744a1df079c09281a88e7f1cfc1ce86c90eb543b63f187e50e7543ae18b832ea11b183c201908ca1d304e41a74107820e1c16082866a8d9b1b3438250e78d921d241a747918fca1e42872c7d50e7d0c0618883010181438e01380290b61438634090df827213f2145c2db0515437617881d50741133e16c828c898b131405a84cea1b719ec1c0834ca1b3083c152828aa1af0db419e50d582ce434e07b8132a1a31f7439950cf86de1a92866c0b503f1432e03080df02de01fa864c7bb0dfd431e05c80bd0059431610882130cd5430e033849708394306323865105ae42fe25080c0a17b037c0308173089201fa3ccc7dd0f3142ee07283128b2f165c35250b98486172a22dc08f0792116a223c06101c6111c03f445b891e116a85bc3770d4942d61b886a4a1670b7414750b18d2a16e4857c7d10f4f1f843d350ad8d2a1aac3e790ab8fca1f8a854c6730d2d429e33a8696a14b137426f802ca1470bb431d50a1842a0b64135509f8952426a84ec4ab096236b284dc4030861) (ReplayFast.packedGroup 6 0x1a0c34e48e191ca235c2b188e091cb157c2b288e4903b1acc34e481b903a154440d52cb83e60eea964d0ab0d554b1e2fe86a4a55f022404592ae9e1f3c6c78781891d414b162ac8553115d4b0e2dc87970e814b061b78089011a0c2495c52bf862e044c19752bd8112022c0d6479586e2022404592bc8c43121c31087950ddd4af60f881aaa1d31a0487451fb811e022c8fd4ec186e63b0295dc6cb0c694ae62ff82b6a56b167c2dc4ec184760ae2751cea31d81054e01081530a3a052a78ec67525713a8e7518f1d03163b2a873d0e70fcd3b067608f96869f4ad41a752b9869e4ade34b92b58d9e1f6a959c27307754ac6047808b0e414abe1b881e903554996044808b03553b160c681871d893c461b792649d833c440c68ec09d47061c0c48ea2a55b1584439421b8436087433552ab810a0af437752a98b1e15ea953c0e909954a9624383c30b9e102a951c2cb03861baa950c6770d554a7e2a4845aa53b127c21142d59f7a407481682d5074e0e3294dceed006e3ce294cc04500fd4a5e3078d808fc71f8c3e752958b3e42c2949c5bd215f42bc34a451389c6144c1e9866aa523167c2dd528f8c6e4a3636587d6a41f45d48534353a41e101a1a5c34b0caa0d4a945c02f251311a404b517f85aa0e32371d1910dc502568bf8094a50f04140c152858d821b52941c299040e0a0a940c053005949fe06f817300fd49f62d6927b8d1619aa394c2bd05e61ca414152798c660bda93bc0ff02a549d62839273893a108a92bc49724ad49c618e8375067d49be16d838ca4db036c89e526ba1ca1d6a934c59d0b71499e2e987a58f1e1e92932c3030775498e091833ea4c308ec19e525f82520cfa92ec4e10a91496e07c817ca4b318243555257879e107a92ac6af0d49494e2fe8650a4a31d0c196524f89b613ca14fc081010a0a7a926c2430681492e3468514a4931a341b352478d6e0c34324524586da090c1a252438d6a1a92920c31707020d3a91fc36d0d4948f618e8340a4770db419f45f98c1217e291cc1f1076948de35186a10c8d48d635b830d07751e2e1f387630f1548ce35b86a4a4630f6c2db522f825a13ca916c5ab0b5200b2915c4db0a8d48a604380850bf145d68ba839ca44f07bc0605225825e0d0a14fc2ed053d1cc639882a0a447083c1465221810e021490d521f8fa61ed290ec3030765486e2cf85faa4330b6c1ca5217810e121c3be5215878e10f420e4fb181ba3e0e026913a9e9f3d3c0dc8f829e9f3d3c7a681c11f613d3e0df81bb03863d3a7c1c1bd03763e0a909c6e10ee1484620491a9a35201ba36fc03700b6031490887b10df21b7a908c18d0129483e8d4806c8aeb15d42708546a41b03fc0be520b816a02cc3155209820a05f2282c5050a8d481e33590c5005a16a41265205873206d48c05203837e0d2409e52018a16054a8ffc0f9032a05f28fec0c9007611cc04c45df809a44f22ecc5d90bbe19aa8fdc4db0a9947e62d8866aa3ef0f4c1e8866aa3eb0dd419e512da25a096237fc34901de469437f813ca383470481751f3875e0eb435251f18922107a8f2c1a123c947be32f869ca3db0c7419e51eb888601fa8f4c0492279479e008913aa3cb059c0fb464580c60302321c6450c861a928f1c0bf098d478606d804b055244f28efc3770bfe0ae28d9c2d5236547761df8406a3b703dc0a951d98942471a8ebc35f06ae19aa85fc2e3217d475637a86e2a2cb45940ee51d38316045a8e8c4910839473e24884c6a39b02cc1c842ad855e0ab435251cb80560fe28e4c0270499471e171862ca38b142c0a851c3a18a09328b0c6d700dd0ad60c2811685630ad435182b0850b0af48b082848f131e2425b51bd8096036415681a5013d46de06c913ca337009c080833f0499464e17180c0a3231b5c03551498362061c0189180a27f0124053512f80621f1e8e1806a850f0a6415e80850f8e000c1435121810a0a5c1018286a23b039c0fc47e5879a0f2c33547e18e8a1cea3efc0c700720a743e347dd81ce131a3e6c7cd02991f562a881788143012405047cd8d1a0d921b5d16704ad0d8e1b1866306d50bd688e82f48f93454c2044287857a0a1a3e3c08122911ef604091b68f77020489f47b780ba448235fc05f0d7d1ec60d991bc8f5f06cc8c947ab836644ba3d4c081233501be02c806e80d70164035406d80b201b20bbc08302ed095e02e82568133020404c4285810a0a120bcc08302f1102602f8408812b020404a4457810e115a203c05f080d102e02f840a84b7017412d413f80b604fa0a0c05b028104f602d813c88ab021c22a40978102025a3a4c7d50e911e8e3ea87a88f0b1f843c2472f8fc21cba361c7cd0d851bd63e686f48efb1f748c846bd8fba1af23b0c7dd0ef91d7e3b0875e8e871d843a147318ec21cc21e2c7a307891e863d187a08ef71e8c3bd479f8f8e1eda3cec7c70f611de63e387788f2f1f1c3d5465d8fca19723c7c7e50f5d1d563aa878e8edb1d543b647958f3e1ef23b3c7bb0f391c5e3dd87168d8b1f7c36246c18fbe1b023b1c7df0ecd1c6e3ef871a8cbb1f2432e455b8f2a156a362c7970ab50f163b183c4801f1b1400746c38d86003a360c6c1001d1af635e800ea303032c02c9180a34b01748d2517d836245f2267c08d099d0a2e046828aa1b3023486c40a78112029a22ec08f08b9)) (q (ReplayFast.packedGroup 6 0x3f5415a8585260e3e6400480cb0062459403380631f213e360d99180856b3e6415a93070012018c0338f8d01de0574065912e9f3300240c2818d00ce3e6477c516583664592761c1b3019645920cfc01b033e05f215acec30366018c03381b71f1e162c15a4ec3884e02f405884c7260e00240ae80cb00623b0c8c8d1910e293b0e2bf9307001205740658067003607740c2934d02fa3b0a9a7c5910d494d360c28f988b0b161400851d3806e474a9a3c3db249d4cee33284f2a6631364279400980123d62993c06700ca1a242f6531ba51a18d2901c3490f5545960ad916500d5458e369806a81330a7404c4f458b264caa790c5fd25c11ff63eb86988013002403382f48013002421380bd0162018c8b184f1240610b47858f4509f2131c28b85290b261ff40ad8f20a40701842788e5ea2c713c49935089832e44ea841c60f0ba141f6307838125411b8e0ad86e28ef71dec2184ffd89e23ce2735ce551e6210b479a480b8cd2198c28a46e381961b8a404c0bd016239ac26447e38fc643e23fdc5ff0d491fde8b190ea80131fec03080090fee162c74e47f78fee0024404880b085201842788e94901700240308e9a90134c1c004c7fb00ce0194031907d085e10ac28b85290a4e420c8448ffd1f1a163c7e880cb02b606cc40487fd0ce61a4c3e790ab10160024356508380ce162c847507d8fee1fec841858b09e24204033842d20f944a67e0842d1f79420e27890829f7745948a547fb8fee3eec3fd842700c213c474a842922511fee21687fa9f774c1c901842700ce41f42178fbaa60f019c0308e98a40713c43fb51e78fa21cf487547f7a64e109c05e80b10fee10b47a28f470b16131a371c1890dc54756349865d0f9d44a69958e9a9ee3169c2e2477b8ef61f62004c2cb001120ae2ab882a8ff7109c2788f7108561fea7ddd32b21153dc605e80b100ce131c84547fba65642022f7c73d066517ae2f7865f0bd51ea6017911889673dc40ad8fba85eb4104215904a856b109c995401180ce018498d8e7f268a4d1c033931b00c239fc82480631ee601947f684a9096612c40858159006203bc8ea86d30daa1b6c37c86e122521ce4901902d0f523b9400882f502ea0ad498342f5a63601840338e7f00c63dcc0ac87fa8023019c0328fed0162004480e82bf05e91ea603080671cfe00c400e80970f5206140c682951f7a0a2c9839009053240728eac06100ce39fc01880631ee6056403546e3805e1b8c04b4f998162479a766c18d23a93b0e7618f9903163b32761c18d030e3b0a27dc65b0caa13ea993c0671e814c969798698a64719bc354531b885a3d62735c01f002217f41fc46e98dd21152729c01b0305391e1e184549c8b1cf41964e439c8a394c72181891ca139167228e47031639aa722c18d030e3912908c2290b79475604b91d5022d1fd628d87f49eb3018474347f780c2397a3fac7f5264a1fdc7ac81390a564c8c4294f59a64a4c9a3fbd3250fee02c43fa815503fe4c6c05e80630af63d62006c00d00064842993c52b11414c6e295931aa64b4c9405e857b26611fde99d86b30a5e14ac99387f6a69717f42e1534987ce1d8c36a47fb89521fea99bc06300c24cda9a3c4f11e614d16216842f20714d0e369876f080d4cee9a0852b26754d06343881ca6771acc993933aa663019c030933d211d4c9e99280610d3a4cc4993933d885a3a7299dc85326764cf299fc6010d494cf6031881d26623de299dc13911421a1440e5331817a1a142bd5325817a4c9499853379e024cdc72a806300c24ce60ab8e64a66f018c78080611cdd3c0699b815b02ba3c0299bcf1b266b05647a84e679cce055c72d533382b23dda998c52b2656415a997c15b1f854cb60ff837103f14cae05e80b1098d4ca67428f7902b23cda3fac52f0fe94c9e0339048a64b146c2bd53238176019403183630d0e20741c85321870243d41cd931f8ebe1faa98ec73d065d4c6e45187f703b2224298cc15b02ba3c1a98bc06700ca1dce2d385ec80db1b643b9842d080e00140365315842a0c1c14646bf8d7e0962989c20126230b3412c478d896e45843c640418082035c03f478188fa119422a83e50ed31da43c0530fa18e107a986c49f083d468616f91a0a61702d4059862ea6130f24231530781ca0e9c2c781fca32b070c1679194a60b016c0e086eea607138c327c3d70cd5059e0b3814c8c97192c34f864ea603066c92d52ff87ee013c2e452fd83b245d68ba8698a5f7067492d52f989360f5c22e52f780c6053401080c0a5eb246c04988fca5e71f443d385b6a5e31364977c68d0cd54bb635c90cea5d7196419852e98b3e16da973c3e10b6d4b9697287970b72194c32c869522160cc2972c7410fae0cc432a8694a2e31a8c34f9170a5c71a8c8f4c1ab23d206a2970c5a70b854b7e190811f06850fd630385a30be90fb61f683f500594b761c0839ca5b7013405352d987660b9c31b52d7a0863a24215904ca5ab1e8c3e152d38d062072928d2510f594b46044808d0c02092415c52cf8112023418192cd84760ac2439c23b06892046966887b0f2a20442a98872a25b44b403752cd8a9e21ce8fd88729f134034776829920453b663c884fc91a70a7476c48c9895618d2463c8c7119215844694eb7811e022c2a54eb39f123adc2328eb29f1311a42368f8891cb) (ReplayFast.packedGroup 6 0x4dac9d85417821643aaa0ac5ab04661712a09c555155550462d193d6a81f1a24335540d8caa4dbaa05c10b09e55026505855717115016a029407950e155455854058ab2155c6d654038702429c9c187cf0b0642ac87a53fba7f650062aa855714fd4ffe9fe8d050ab2295a9fec5550aae29429fdcda50ab22aa29fcd3f91b5e156455953f98aaa155c54453f79c3e15546db53f5a7ea2eac2ac8a14a7eb15542ab8a0ea7e72eb42ac8a16a7e3136c9f7c05327db013c27953eb8bfa445a9dbc5fd276d1b263648694a7c717f49f150afa15e4ba29f4c1e9035d4f9e55693e58a9e2a829f1d11708c14f8630c86770d51475618b91d4a7bf2bdc59a8139125d4f7606c809ea7b70c3432553d98ac61aa29ebc40327ae1a5a3c7c78f0f9d4f5e3eb879d0ba14f562ce8671216119fe18b867f0cb94f4e1878650a7a3168c30c9358a79f0c341d95185a30a19428c6d18d0ca14f363458368a797169c9d4c68b27514f261149173a2e6429a9e3c6af278546b618791aca74b4e945ca53c583a6073c49d53c38d0e1a729e0c26706c94efe02580a6a77b0b9c32553bb84524ee618b832c87ab0f5432753b78d5e191a9dacf710bd609b432553b384520cca9d8c5a30c3217d29d7c4bf0c8d4eb624d80c0a757012c89d53a984ce17b29d3c307272d4e9630c8b8ca7470f5c2d853a184fe4e7e8a782baa73b1174247849b0c994e6e247845ca7330f3c24b845ca72f08fc1595173862e45ca9cac32f062e2fca9c9c1d3039e270a9c8c30304ed4d561b79354a71f1a643e8873d065e0c5c5fb538da6c21a5a885d10b0d314e2e34990f90ce619d46205197811e00b40999196a6234c4452c538983a624429c3c5631b994e160e79382914f00244534891801222429c1c381241d4e0618b8330a6ff1ac4352537d85ce0e829bdd1830d2d4de618382ba8d5719ec1c086aaa6ef099c2f5537581ce06aa9b9c5a30ce2475288bc3d7222d087610e820f0b89411e338904707e94d369a687e6a6e3183c856536fa2e61a629b6c49b0c554dae33790468fa71f4c34c53698f8218d298ac30326294d9e33b860f0d514d9634185e6a6c734f43078d389aeb182430c8d74a6c317bc3e8535f89ca19aa6ecc5651bb1492e272814924954d7630c90aca6b71ad42cc5359880617429abc609027d4d5618182ba901320246bd5353817600b29a8c6092159479e8f390a6a69b1f4c87c52a18c1e4a82420c00910814cde11f85caa66719bc8585315847e0aea988c1d112f14c1e90f85f8a5e7076447d52d19992186466852ab8cde19d45b3478d819e1e328cdc0f72335420e33b908280db033c036478187821e0293cc0d524f14a8e02e92a2a3a7124c2bd46ff837e1bfa143c0c7050d026607891d2807300e404c42d985b24c528d5c6b5235545260ae9148a4c70dd4931525f86da497a933c38121e91ec602d87b090430dcc968480d824649c2398c081010a208c406873110414816025824ca3cb117c22e91d189b6465e1e484f2801b173c0065165816602d4146802b08b9458e24e8507242944be17383b6a0a308a415047b982160cca398d22104521cc43dc5047a43e1a5a80ec6670bd93fc631d928d0d313e6633483689eb3057401892048d7f0374052400d801a1afa7a2d05320c217cc8064ee58cfa19cc33c8e3a9ccb20246bc86071afd202630786091ae5200634585a70bcd025601780948fdf080416582568fdb136c2a447c78192120c3dd47278b5e00b209fc66f027d1bee1e391d0899f1adc3264215842a133a04ac0c3012a01aa368c0d923c918a624c85430af1189e1bb85918d6a1fea231c20d04d50ffe31380bf0c510bd62ce92690c1e499a16ac71b0e3d0946338859d25e61a520eec5cf2621067e2a48462827f1b44354401da24a0962008c2830e5a4aaa004c0090216007499b80610022109c031813f1cca10b47a29332827f007400481591eb102c629481f6803b3d640088427017a02c4216801d019641648cb8fc4803b0024018806b002210b421380bd0162019c17a9059232e007202bd05f20a217cc805401d833e0184004810b00c605d43f686d30df21b54008842d0062019402b8fc11eee3fc43d881b301de04fc1fe83ff003a1b020cfc427017a02c440484c70db21c5c00480630afe16442c586a504a23d447bc81b703ba06340c38eaf033e3d2a128c0610012042c03181750fda1b4c37c801101de09447e182b5838213e409f4251801203bc36986f90daa00c4008806500ae1ebc3d881b307fa13e41ff86c11fe60076128877c8023002403180671ee64c1c0ac82b50062109c7a29047019e458c983800900c6019c7b9815901de109c15a8f45208e033c008858f2092070424087ef06f6071437c813d068e0b5403380651fda018402b801d05ce0afc3e34011a60e019c2138009056a018c7b981591e8a411c06780ef00ca3fb40308057003a004482481c109021fbc37d901d057e1c9c36987c78efa021404090091dca09d4153828a8df74c1c004806300ce3dcc0ac80ef084e00c415a8f45208e033c0089049038212043f780b1074e07f40c287c68de71bcc37d47ef80c6019c7b980651fda015c1b1902d05960d243f7914080234c1c004806300ce3dcc0ac8427056a3d14823855d0022200405e851d2551161617683a0834b069435242b580ce))) (q (q (ReplayFast.packedGroup 6 0x423e847933d212d4d7e346935e8237046c016524b863e0c84016502186ea0fbc81050ff8646552259fc0650176545a59ed24b21fe4bc259acb3f167a157c59a554b892a131aaa4c3250059551e24984c6aa8b18bc32546fda0163fcc7bc8fad0dfa40caaa1ce6909f23a62a9fc57b0942124c3255021825e4e9210ec21d2a7e192a3d5cff31d0a40847bc87ab1f85374e2b18dd2aa7f478c14944a3805a0304a9f84a2aa830e441b2553f8aee05ec2a652d1a33a155496853a5a5be0d0c18f802c971f4e945c752d1a5a2332a8ced19d194554f6673861919c154ee0978344aa7317f416e821d0525139634684e5064a19aaa9bc4d30aca441aa9ac6a90d562fc42b08bee828f1a340a3553382460d12a98c66906c954be6448565190d54b61c08becaa571aac5fd55298956426a4d4c9a9137215944d54d139382157c4db4cf59a2633d2a93c38117f554966c184a91b8d548e63b855118e554863a487e6aa3b1a1ca8e40fb81f603f43354c3f8cde30faa8fc0b503fd54761928364aa37079c0605519862e2fc268ad3b917f933d667a8d1f1a5234542b284032091545e031951587220d8aa89c4e90a9154465c385651709543e3388decaa1b2ecc2548ba0aa171824a84c3812159541e34485e899e733cc5ff813912e15416606897d0272346a6b3cd4d0aa2359aa81c59f25cd54066e394ff8aa2385a9bfc66f0ce637da6f5c66f0cea31b25f2d27703512f362b2932297932f2c2a88bb297632ec42a88bc897832f3c2a88bb4972706bc06ec0dd0bbd2d96301937e937f26fc2a889a4928719dc6f5479397262f045b28943179a2f942b284d30f2553f60598392a9f7177c27954f9878e1082a7bc59f0be9466624d9198a9eb09f494c8276a1bf159486f54f3a91a1a4aa78c6b90c0648fa897d35128ae0dec89754ef8cea42baa76c22926df4dbc32c87fca9d7536c19e54e987020e6a86fc4d321bd539e059913ca6b3181c9ac53698f4e4da261fc6790cf630faa72c0b50af92eb62aa8bac81e303c438654e38d6e0c041dd54e18aaa3092a6fd13d03555376344866b0e4f16b439354a38b5e528aa64d42900591e4e33c813924ce1e4c27e47fd8ffa16e2a0dc2c101aa446a9e7c6b7279d4d369a6916e9db33b643e75251a83613ca872d2512521161e17690a30b0e0e823d1c7a321ca0ccc196810b0cb2532427954db8462090401654d98d16099c2d6840f0bd9535e17194d585be17aaa69c4e30b5a503a964c4e324f91ff63cb87fc80230af400851d581aa18cc16187328f7f19d48ea4767861e1304325456ba5921efa056c0ad0ece15aaa68c5651b11533e62183811c0946660479198a99b04bc19f54cb8216057aa64c3db0b75531e2b085631ba143b693390ed277126a62b085631351344e2b08d12a98b167c2fb47cba1fa1f2a935d0f324d60cba381c73d0e05530e1149268a98347dc21254bf8c061a92a48c673292152f605a857a8ebb1b2c3ae54bb81ce07faa5cc2430b8d52de271866aa8af1824947536ba8ae4daaa5ac44904f552ce8db94b1809a06b2870c4d30abe4382a57c3ed0b8552b630486aaa9570bb431b51a7a34e1faaa54c49908b9529ea2c928d222152963eb879d0ba5528e13085ec8e57080c361872b05055286110949f8b4e171aa4ec5fd1ee1526e2fe85caa36f06a48db81aca933182431a5497808e09e293dc5a724f5525612285caa92712642bd54918b46181c9eb548f883a17aaa46c66f0cea19c4631548b829a0d8a451c5ab0466172244fc009113e15544515489893251a2a43c4af09622e5a877c12521de177c0d654858b46181c2fb54838cea19cc5ac542ba85613caa40c5ed0bce0994315547f8aaa2eca5dbcbb7179e157c5e14bb78ac615845db4bab975615542a78ba8a8fb0fc429c547b815e07fc93254798b56087a691c6750ce6300a687cd230aa2343aa3bc4b1214551d60d481ad01b207faa39c5550a9e3092a38c2ed073551be168828ca8db09142e3546b87b200b2a34c3c908b94c8e3049322a7d74fac22e514d80b64532a33c9bf0a3a374aa28c60928a151962aa8d86a8c715546cf546183da0eda9f4c12527d1517e34582670b4e17a287ec4d10cb643f2689c5631a2551762fe9254a7831a2c9e052bb8fae12ac95d545b8aca4c8a947d28f21f151663078634a8af43e43e790ab0a7e4f82a2ac5ed0bd2514e24f841ca8a312c498dd31b21f1513e13785eaa89b159435450fda1fa13ca846c4ab2119512e6218551184d51261eb85c2968709445a154478ab22b1aa22c40321053916114866f1c89510e1e48460a217442c1994e45a1f242c43e886591c895106024809e9bff37fc2aa854f1b3937fe6ff85511b514f96a20855727c951066ff8553155950fe57992bf125150f662c92bf13a150ee3028648a86f50dca1cc5570aaa2a0aa1bcda90ab22ab2a1ac55715894e1e2b09386a86715542a78d98a8630e048b74dada86215442a78daca863380c2aa8da0a85f09c42f5542d852e4ee2a15c1250a7150a634585af0cd5377e2b285611bbd509ea138e030aa62ac2a13c54f0aae2a925d5cbab0aa22f12a12d4250a9e15546d154259b5e15447025423a84634142a88d1ea847153c2aa8d02a84336942a88dfaa83f29542a78a569baf15946eb541d87b613caa0dc3db215d506602883f8a6d7) (ReplayFast.packedGroup 6 0x1de43e8873d06664cd421c41e787323cb40ae81571cc506764b3909b12c102ee00d85fd282a02ec350956c817717f4919958d113e015c85280bb0b96170c27986670cbe047490340bb80360fbc2fe92332b1a015cacf84f1035e06740f380bb09475554ac0419dab3e06bc70180b328cd015e2fe83f72929006e02b85fd00363dc41368273046608841878f210bbe0fdc1f785a705fe0c3417384eb09e2128c294851728aa198c336868b2b2e06642c781510212554486381c5033a229c3c992268947006c79084f109d6015c2fe8f7104da09cc1198221061e177c1fb83ef0b4e0b4418681850946515429c86630d1605541c795910dc606640b68109218e00b495491fb0dfa238446346e3834e49dc0ba44a3861a006c79084f10bfa3dc4136827304420c3c2ef85a705fe0b9c28e86890bda143c0ff95152b2d015e2fe801b1ee209b41198221061e3c842ef83f707de169c168830d05ce490c352863f276a541c2f4948f2ae21274336868b218e48ac08e91b7035e03fc0e2819d071e47046e98057206506769bd957280370b440ce801b0b5608cc12f8323043d006e2fe830d05fe067437184f10bfa0c3417f819d0dc6128c18785df07ee0fbc28b873b10a2008400d955501821ad418785fd061a12f4860923726b618140e288529123330c2a88ca690a70b9c4298cef1dca4dec69285511a21214e42989431a1e0e843ab90ab0d5232d42b28cc290a743e43ed875f0742548a428d0c727d618bc91b88418b26162c0d3922b03051cee2fe92428dc7172c2e1826d2a81128e0ce82d105fe0c3c371884109e2128a371c3f707de0bfc18685fd017202f487f83910dc602f41f783f7017243fc863873b0a720524924473b828a1cea420c62f098e48da39dc36304da1714382c6670cbe0d9a251c3f707de0b4417f830f061a5634a33851d08422cfc87f84a30dc716ac119825f043d128e1fb94670a3a56341f785fd005a4294aaa93e30d4a190c31f84a2833b0bfc187830d05ce17f49688221048a08cc139913d0e0a14a4921873b0b8619942d484f30a2e04740d1819d029e431c9f5862f2b0a48dc2c586e3114e00b43c9c8c10aa2237a371c38f291a345421087930dc6557481b47938f2600b44208891001243b4429479390d64c84428473ba5a216fc1f782730bfa1c14921830f048a09b4119822105fe0c3417384f1227a14a41c785172b2e1a3c0e2815109d6164c2c7866b246e554418a86052332460ca888793065a1cec855952b1a1d544687c813f0fa21f6c39e875f065a0e84a884705a5a208cc122822105fe0c3c18685fd2b221c142e186650b5213cc08e8125218e00b431784c7246e51ea382d2d104420c341398245061e0b9c38284f1227a07fcacb5467a27a33d60ff81ae8e0b13ac2fe830f05fe0c34968824504660884ac883ef0b7e147434787050d42551c210812502aa44f4136838f05a20b9c0c2866b2aa20c9c082810127c6069c37e81c519ea460ead291c099eb33d48c194668e0b5634877802d214a1c12968c2ff061e17f42e585c507ee16ac13595350a524b42a9ac07f04f54b4618682ff0bfa17142d5826b0cca0c3c2e585df07ee0fbcad186a12a8e5544a128dad291a43e43e790ab28464b44a9a55a5a91a3452ad1c125035e568685e827aab3f44f40519578ab3b1c1c36a5597834e559cacb46e3aaf61a9c7b78fb91dc239ec8178fa308da1b8aacdc5e10cd556661b881f1035d565e72a896d12de43e43ed95730ebe53a44a3523386e248caacac5750181564e34585ecab232104453800922e6214a810c3f72041015e02b8cc2ab1f136c26f8182ab1b4af4092947a846f16ac11b85c4aa83199c32f9540a76b17f4321863f2769562e05981fe9c07547c3ee95449bbf0c940c14dd39bbe374c7015589a56255540165547aa8e191c250862eaa1f131c32554b789c60f6204ac0951cf51f1e01d87c6a6731a34a5b4ee59dca543a17dc2b905760bec1494f01863a49f2737cfe51dda0a6c8064e559e0239bc99c8e549a2b1a5c3e88bc10e7a3452ac3cca90aa23312ac2c4db0a9a0674279512ba256045aac1c3ef09ba13caac0d5811972154464e55818a9e55fe2aa8c9aaafb2bf42aa8b02a00b333c2aa8ca69fb71a840d748d3a00a234c7ed557ba05640fc3539042aaf34c2c3255565811e5592abbc6a10c9155d61c08ae0a5df43fc977557396d245cc5f355718bd6541c8615183a30643e2a89c17b2a250b46168828ea5df1384977548faa0e523aab7c10b221555b6aa5930b0c9155ae985954a9fc3406c770829d1fc155a602985c2841f083c148556781fe052aab2c3c90059558e171839486130c2415d556185b60a4aaafc4f30a2e198433484df214a14a41069527829a0da2a33cddf28ce158c7014057aa4e377c02b8d3e8e7f1cfc19649439dca250a078c2c701e1557635392d72a5d524ea49854caab70b8c3175559893a107a920c67b24811f363e68362a25344a473740bba18e00b426380bb2a89555e8f8930d0c955556274817b2aa2554ea54854caaa3151c2a4845d02f6431a3f0d3b90fc24902aa5c6512a9619221a7c66f069e43e27accf591f8d553e34b87cf21565094a9a9422aa9b1a2c87f866aaa93549c64051c198de38fc6e48e1908a64702a8bc3c7249548069008174a67b0da484bc1030cd5)) (q (ReplayFast.packedGroup 6 0x1fb472e845b091239641e1854108de11523eac397018a06442bf85170a523c640d881e10e261b84383802f012e162c3f6845b0faa3c147a1814d01da05e2782c46f1e091f560d880f50fa93d1e2a08e589e873d1c2a08f429e1306dc0d98f089e833d1c27c8f4085e70a6415e82f283c746440f14f4d836a3d32799c0e909913ca621d86fa88130f0c24284089e27123ca344f0d889e151a77fc15b26323bf62168f029d7b05f423ec01508f93a867898f15085a3942593c1c51ca9245e029802d07de519a1afc35b076104f60e286b92aba038428b8529027a05440a68325004e0eec1d8836d06de0d7c1ad933d050e09da2a1c08501063af2143c5bf28cd080e10182970e5103be077828688fb00a41fc428d87f200ac014828c850f06cc0ab818d006e44ac0f1413d808e557407180d701c21ae40e2859922c6149428b84eb09e214a409e8286851b0c9c3f24287816a53948f2854c84b728a42a88a24827b071435c83bb06de1a8c1d8959901660e5c2bf817f02fa150c013802901da04141ca828d07f20d1c93d930b099e04f4040828700b606cc12d8f2b1e523cd47998f3b053211f48ea425b82ae096a143c917031a3dac7ba8f691efa17cc14349179e0e3c1477f8efd1e1a11a43198299164d096e12d818d1206244c4838917211a243a09eceaf03663a848bb813c9d43055c750555d8a52553e023844900fd551e30085c2aa832aac48781d914b554fe07f814ca1a7010c869553981be07fa24bc497079e10924bac56312ea07640e9890692eb25d40e88a52aa6b54d4697898303a2298aa9ad5351566073c4e6553583b2074c48b5533a65e15342a494890b8d54be2fe9246aa57016c02e8350aa47010413a551581ee053aa88c1290689541e1708462a8db07a41b89234897311f425c546780a60932a0dc69f25c14fae12193eb067a1a8c35091ef0b894fae33186670d3a1a7c2e253e38bd6110413e53b58486169c9afc33d26a71a8c2e2533b8b5a10642f653358bfa0fc42e55271825e49c2354c6710c321aa2997c6650a9215341eb94a8a65718249b492b4a5b3183c9348ecd0f4e0dec3e092d8a64f12ac1f092d58c6a4b542db5317a15a398c94753158c1242bca7b92d188ca18d295bc4c509564162952c5a707e2171a731c37b1cc54a3683790271df20a2c14c9014a50b181485651c18902070ca0d477b8ef61a4a8d8c36d23d945be1338276a2bb0c3435b949d0ca2192424a862f05c209da873c2e3118d3b36950915d24d1230e9699341214209da455c1e907611e7e06a848122351e5e2cf87970f3e3b342dc48a980a655923f0c67b0fc122862e7904a90bf19ec87390f48dcf0164373406181c601848d84407890a0f0c20343ab87560e94352406380c601848e047f5819a01ba05ec8ab0fea21dc85487cf215602f42bd885f1142230a42fc877017a15ec46190a90f9e42ac033806500c6158c8b7813f20923fcc1bd860511520d8c2f5885e914301942b188a122dd22ae4558876a4f319e4873916e914322847f95261844209e2924c0ef09ae13f2912c2550ba5481e7bc932f1d0901b6245820100d947060f4812502e9466618b88909157155445548c38aaa230a840c5810c6922a62e7813e9143018c1a48f78911310ac84047f590ee002444487f50a5622842b188a8a31b0dc40be51838c6e454e9468694a2830884885512380ca018c864c6670cbe0da24a1c7d107b6250a7ddd28500dd3cb618b92b706a1000627c80009d9b531411082810565398e17383b29ca7180499d85c89c0717f41f892e08fdf086c149472584021c943f74d2586de4c5217ac67705e9345616192789a1f0dd4a994bb186da48d25b8c6b922451f2630093368073031c01c42378c0208da0b3c0f702cd188604386208f5f016c8a0435381963eea12dc0371d9907762e792a522a6096a036c5cf0f920772000c15b00da10b486487af001600041a94b3f860e08ec13f4961808601fa4a1c7a70b7923861b9926091bf170ca0a83ec918f039c8b648a7844216f244fc5fd0b890e7e176839e9123044c88648538ab230b2428d18d0c8d210619283230d164c5c2d394d907da51b487f401b8bfa006c1ba82430b8a199c91247938116023c2a646fd8d421942371d0ff26bd128e045808f0e9e3ada10ec14506d1079e17f86250c95006e2fe801b06ee08fc18393a70576026c92195390439069e345826728a906762d483ef0b8502ee317950e803717f4a0a801b00ae02ec79083ef033a1ad432486510c46189426180a309d613c42c585932aa2069c0458e530181067605d8f2107de169c02b801b0bfa5054275819d23f65554aa8802d264e54fa0cec0bb033a188c3028f2109e213ac2fe801b24660fbc2d38057282a128c35086512a964cac05187dd015e00b40f381a68947169c8db818303cf0414335927b0cda553c6d6419d81763c842fe801b246650541f780570c92192c350932b2b1a128c01640bb80ae006c2fe941501761ad43248651097a06742e186650b5213cc317811d016e4d4a0cec01b0bfa02ec35a865107de0f6c91984c300ae028c294807f097a12943248605282a13ac27885170b16164c0d3862f27d65544170884104f2041407f82210b7e19ac33688912b0e1a5c3eb8779027e42b4a91952f033a079c3718bb116e24dac5bb46e38fae) (ReplayFast.packedGroup 6 0x1f443ec873d0d9a0cc4a3e8cca866313cca15810b025e109c0af816116e6032c18b8f2d06620d3c1658201006644b2a3ed5a50cda1a2434183db28fa42bc66355a599a21a2434186610a5a50ac64583db21f21f5c3658ccb1e82331c00d8ccd2b473274acfc60911911cce0688732a77b04e41a751eba1f20e043ed90ad0ebe18149de839a914f0f6c45350078d162fc27efc44509e52f965f28174905720ac43b495b8cce197c1b247f58c0208fc7b8477d8902070c3be478381a21fd2387c94712de0e044ad470b86e20eda372c04323d5001624080c908d215040bc870f0e161e0c3728455000a025a7eecfdd200e0a6c7ef4fdd853a0a647ee464185ae1904189559b86da4412000c0cb000108361069280ab2f0f1c20e556d8a1e05328b6c42d2ad91fd616186ea82db05b40a645e581d245b2001c7f50006095a2eec5dd0bca19aaac8c5db2b351e3601a878ca2db0b5c8b65587803201faac2c42923b955d606786e6a12f040484b5573810a0b1c37552818fca4a02ab8c50b2a7d55b6067806e85bb0b7424d845d00560a4a142c633050955761bb809b035d5526187865101c609fa787c5531b31382e55d85531c153b262ff83071d911e3e888878f1e35116e22d8f0e98fb31ec1c08bf297eb31f41c08bf48a071434281866aa9472be48a1d575161d0a1606a82849ebf118c13f4f2baa9233ba78dc59d0ba93ab606591429d533aa414d82971d593aa675482991ebd39f673e845b1e3539f61cc845b1e5512ce2598e7ca83f0f44279475588ca1d523d7c0850f5d12e623284b8a81f0e045f846ff82b21bfa251c57909460302a05c0e312c14d7e1c08be8a693308c2ac8a26a63f35bc2aa8d52a6133954968c9850aaa262295ccc130ab2288a74ac42d08523a5294fc4d9281d499e133827ca43b048c95e516184863dc2797c013004609348b08f2e9d83022404685ff1d81477e8fd85251169206e962881a91b322e42a888d89a4b47ec45a48d78c02349245ac8d7116a153c45748d78aa2155446b484b9096154442351cb811202348ef51618026008c8b04f2f86ee3cba8c8c0d5040546262d38517034d45f61ba812f257945de09781f8896f12dc9335161860e0932251c0b909454576350947a8f5f0b1c3d74f2585360a647925153860e19227dcc6630cce179a797c089011a4ae273acfb902b63dba726c1591e5d392e2fe915c9c93392c73a8e49052e393273ac299053639d28a5c4eb0cd544ee22485ca871b02dc408838ca03b198c80e512b816e0e42846c0b7017218ba7cfc02500260fe2739c68b1ce539e61b7921c9ce7099c2f6866706c9392e7258e73053a39e27cec65f0cc64d7a7b5c02b00520c9a7a3c267060e09da7a1c23b1a1d3d0633990ae9e7b05f42a64f199e163c5e65c8557147d3c2e2a9854f14813c2655385571c093c1ea0f85570aa6347a782cb6d194e45cc5f54f038aaa15645204eff85723bf606d913a9d930dcc11d82b282230c6c088832e9d7f037c94c4209840208241964ea18cb20cb23b2c76f0ec939860f992349cbf0bfc131827c9a27036c0d749cd8c4a231a4d4c9a91a26273272ec60725a20fd272dc369267a4bc40a64e59a4b6153272bc01723953946066914a9c9f0124016811d014d2c9e1f894b8952f502c19849fb8c021712483c0df03f11f56255863a8dc71b8c016477f8a4a0fe218cc319065d1da62a88a788eab0f0422b876907cd17de30485f688df080ca62445b8eaa116c23740fd81f203f42a44755831a11ba38ccecd13d51c5633095308e2702140418f9e8e231a24a51933b00590036245800c8e0f00d41e0846d26921bee061806e8deb0b74149465b8922108a2b7c65b09fd12de98f92dc88df3b240c38ebe88b7062c7ce41e1a2a618ea01bc4f1006d05de171862a827b009c09940ef8aa227ea062c551137902661b881aa806f00dc062813d038a39540bb80c5032215fc1cb809903620784389870722f90266062813d0a52145ca9f845b1cd900de062813d03220244acc8177006e15fc1cb80ef08b614a428b81e50e2a1bd408b809901da05340be8e6088b715fc1cb80c502ee00dc0c8815d232207920bbc0c5027a14a428b819108b61494293846f096e1ae40e2859922c605dc0d881b31d4254fc77e8f0682ef00bc35c81c50b32458c06283970afe078438987070ade3bfca9f91891d4203b40bb456f872e460225bc0c5027a397a237c6b9038a16642ae80912b320e5c2bf890314ea11bc72d8b2722c6395c23f80c52a7e462472880ed0362078438987190e0e1d540bc84b70a7611a472c8499261111be062857f005e15bc0da87e314ed116e29485170b16116c0d881b71e1254fc78b445b818a04f40c880912b3214a422d846f005e0e5c2bf856f83c2458438a446f8b16145c72e852509d61bec5338e5709f2393ca9f8e510fda4a7c7a38a6888b71294062813d0a520244acc851703220e5c1ed857f08b654fc293858b08de3c240f0877f0e22393c72e8799091213e42b78a970cde1a5c3eb877908711dfea9f877f120e056c785477faa7e109c37d8f411e1511bea9f84270df6395c781802f1d85116e28b84270df6031409e8191072e15fc78c81b103c21c4c370877f1cae00bc04b858b0fda116c2378f3c8eff0e5c06281910afe04f478c81b103c21c4c3bf87d50b16)))) (q (q (q (ReplayFast.packedGroup 6 0x538a7a9c31f24bd3d360ea937b019a0592305c60b094e18d27a4c6070317487c31a4189a0f641cc2f9901280034174825848920963f1482c8f7b00023a1a0c3c1870316062478f41879d4a061c7684edd95362a342b28ab2978b43441594bb981160302064cbb717722f12063c0c71dd2035476e40c7818e032480f40838106453276fcfb71dbe06247d04c3f8ce630fa75ac5ff23553ace85284f28dc74ce437143999eb63e141cc8f6c89cf13a4273802c8f5f3acc7ae8eb508e63e4a326c1bf0f5d0a16261864c840f081c1424e9daa863a720ddc1bb037206cc0df8f9683773d240d881bb1ea53d267a68f488f3f07043cf4e4d9c9a39ea439c37310e558760ac8140955f2abc54285571b55484e24d845ca3fb13a40844e1fab0a484c8fe4bb997ae15945dc4dd79bae387a6b0c5610abe358290fc4650be92c5e888921f290902b645880ac8e072c5c48f8ae515a21c0c4fa4f25a0c222847fa4b4596822d345a78ecd16891be67928ea4899b03a4266440b8df2102ab0dc66909ba137ca6d91f4ac33198c33385e8ac2f4eb48f2561586ee292ab09c5511549584612f827aa3770c948dd56038d421a8cb0150f1a1e20e72b01c3070c920ddc35086a3047e580c99b560f87424dec3ac865526394d7e9af8c96ac1b086c158560b8aaa2a02b04ca410226258ab03ca3902262572b02c5171e31580e11b92531f6248fa681c089056129466818a550aa22942681c5530ab2340ab00c22f047a00b2afec5172bf957fe1288cc6abfb0ddc80d55fb8a3650123c7c6710f1d406e7818c9d0aae28ea564cac913cd2abe2aa8559155d18ce818901b0c6640daa57c667064a52baafcc1d9039e2902afbc47d09e557d623e8f3ca71319d46194aada71234ac55681cf138d57ce285920d24b931f663e8cdaabe3198c33487eeab77199c33186690436434437a85e898df04140c04c3f8cea19bc6204681987e1a046374e199ba63862ad4c4b12b5151866fd83e11b2d4a0e15f9282a7b319e49ec42f3818e0bcaa0fc37128c13c6e3388f1a9d5b06cc7564e47804e507a242c4851c8d1fee35b87faab0b11fcac255ad8d1256b2372c1710dc919060748640a1a705a4869428784260a1a37dc02f0df54cee344933a9dcb1a4477243098bfe0c22aaac44b2b75150e0408542a67b0c9499e42fb8bfe0bea8eac48323a950a633993d683bb0b340ee541f802a555286fc67921bd466e00a919a9dcb19bc772430986de0c229d3c601274d35ae19194289ac70f1ca0f4d559aaa35ac2b18d629ebf3d7c13e508981b2422287bc04f21ed57be02683c907f157b61d183a90d493e663308f98abd7197c33395beabd304b408e8726a7134e240e881d914b94e269c4897c8c270ba43098636abcf1814a2f55e5a73248aaaf1c4a50c7557861c79034abbf17fc85b55dd827256baaedc3712bb30c2c0f683baabaf09a49cb4ed99db21a4a9cbc4a10c5538ee2148e3aa6d3099c1b1511983d616627e3c137026a44ca73ac59d25cd38ee2ce85d09c6f18041b78303272d1ea68078eef0532409237cc6f91c6e186471e46f98c12183c719440b9c7639043038e3e856b39d473d42559f8e3df40ad8e888283020402c80c30f51002e061802f00d61b4c37c876f010201640e08489056a13e488c800b02820954205410182020c9a91fc6f505613aae304936925d13aa635c923e8ad715ac31a409181223aa475555d581ca07fa7d9cf6b23ed3d9612782e704ed1c0e09c87029cef3ecc7b2815b1ced574616f826aa9c746d40ba50f1a1e20d32975c22925d53a8611487a70e7a3a842dc546b80b601640b15123889e48aa180c3010d6e1c2a7c6c30b077501961718f8d0e9a0dc403295d101161284a71920a80cf04b4278946a80cb019c03282e309420e5489195932ab5574e250955aaba30b8c85f808b1f1b02641c8463f82b63e3231ec63f0c7a1a92a8bd3ad0b62438c00b8132a2a71abc8a94f878d660db41da4f6780ce545a7aeceb31f0d02460488ea91eba0a747b355cfa3ee1072ae6c0b303ed572e06c80a4ab931824a6255c79916076463855c5885646a29a1d16d08fe4d0aae1c1ab009206a28d4d1a9080d532605781fc9e030c7478094c88ff70dbc3fd4249a45a09241a755c186e609249d247038226057c38190eaab7f47dc21055bd980e15546004e2b9ba638aaaddc17128154b8e2ff92e2ab7348b42e355b7895e18d2975c7a70e7a4bac2dc53798bfe08f49bc549589b213740d348df91be505491683ed292956d62e385cb0cce1a8c1a155b386da0d12ad8c36d2362013c8824127863a049c1a05377839e45d2702c66f1c09104e2099376ab5f1a640af86cd0fb156b62d684190bcd051e18e81469c0b38146eac66f0ce6145c6ea55ab86e608ec8f655a98956365a1cfc2ed073e1d7431b53ad805200640994fdd811e019417093ac9daf023c24c80c097c73f7476f8ed7052e3b6a564cac902262f8a79ac69f0d460eca741cf771e6a056474155a78abe37da6e7cdcf0ac637f270bce01298e385aad2c9cb0aaa26924c3c9870a9e2622a3ed0cd0af54b56330866906cd494625594a68baf100c2eb52398d720dc491c512d8b3a4b52106c0650419401e26d866f24a13cb63038634869f18042e443318d1232ac8038cd10d121a0c33686610b9a56944b181392152) (ReplayFast.packedGroup 6 0xae2b2fc31d029a03dc19f565d8fb643e2b28c1312ca1596e287901c8a2319942889592acb34e6c2a3565788ba48aaa4bc053292d3ad61838eb4a247157489156558aba1fb465c565388920022b10d6211a4d58e626d963894cf155c5334bad975a2f42a3fc3eb005948be1f9922ea6d34da44ad909697ab51fc5ea5651823e00b2b27c1f506160ec253fca9d0aa229fab26c68b04ce08740938f00ac9719942f4421d864a0872b24c5511b6d2dc62b8854716e211649cd51fd82f647f26b5c4db1ad613cc1f983eb1c8e00b2b23c5551b69591622484f2ac8704740165639a7e2470ab1ac555133958862aa8d06abc70c74acd929101ee0da2adbd33d2a4d049e1208126a9ab158c09f5291a68a46c2900c66f1eba48e4173837b0d261f8c3eb855d0d96578c5b84f8d83ea3e326a6cd4d0ab229c28f2c09d07f145c68c88634a07b3a7c0208efa99ef1824adb4c8986f61c2a4fac9f50ab22c52642c2e5192907ae19081ea982f0c343ee864a982b1f140fc42e585ca40f2536c36d279d07ce0f983b0931729b467b938513150b961729639182a325c6468c8b182e1fecb104c1786e2324487c87d10f4e04bc2a78c8909b613cc1ed9635252130561729639182a325cb2190f90f9e1d1429487e30aba2dc425e851712ba321464390e90aa20c5c6448b6b245604bc8f24c1585ca58e4610920106f60dc460d86b70fc642b42ae86050c322dc460c84c30a2e30542b28c1724561a9432190c3228a53548b8564386f64806186870a83d707ac0d7862722aa46d4900935aac8335542b085651aad0d2e8be954c85cb58e49af8be9192e0e3c63882e519164d34643851d12ba571c90742e598e21ad4294895d214e54243f187cf0fb618142ae87450ebe4e0ca7481c505ce4d6c28b84c3190a321c2a8813921d23224920834b062a48ac5b595df049e47d48a2820f05c958e6b1c8c94a4f304e493c563f8272159442f563d8a52581ab1dca770ab2354ab1cd03d1926325cb1d963906f648e47b6563b992e4d7cb1cd351192158de181952326a91c2e35c81f10e1558d61108344a5971ae496556338c1253dab18c2ed29d13b0e0198ec2a6bf4d7c6385617ac2e52a2b17c21b05214bfe23e8008a2c7458c2f54a65a5fe2992b16c9030ab226127b0c557131129ce7b08a72ac5705447bd4d4782723dea00fc129003d29ae26c94dc94d3073c2c24a6594d215445324247848e15642ab8d46848f29ac2aa8a64846b0dcc27981e509be13741238235005940f651c855919093da617c830501813d862ac8d4e9dd302cc0fe4a759aa2156453a4ee7949e15646784e1fa0963bb482e90591ef6387c8204ee3816a07da058c0b103f93abe7578f6105363da2236c46d1dce11a42328ee29dcf40ec2398ee688db3ba4827846d207958a60c181acac4f060c04c562587b6588e87e87be9edb3db4645562197d22bec9e48b6aac3f43fc1b4561b9ac64072b00d33b285557a613d95b904ed570613d8277008e56e6070807eab67562428a8538ab2b54fca3a5589aace51d2a4ac6652929559685e8041035d557e02082ab04f146be18591ae9d67036c052400980123aca5dcc0091771139e00484e68dc7002437150f7801243daaa6c0092c35550e0049600a95f0024a57551b801257a2873c00921cd46b600491ac80cf002403354eb80125702a71c0092b71092600482489daf002476b472780121c9aa6ec00929b93c060048f0086030024180514580124512940c009250122a600488a88bcb00242f251938012464aa6dc0092a9948b6004922c8947002425151af801246ba727c0091c9d245e00489168e23002438849cd80122732463c009118d237e00488dea9630024ac454a58012546a9d7c0092b294e960049564a6b30024aaf52ef80124bba59ec0091679492e004924aa0430024810534980124e9287fc00921fd4d1600494daa32f00248cb43ed80120fb2913c009244d42fe00490bea36700248d950c180124302060c009018100b6004802ca14b0024852533986da0c0c11d9338a2a717fc8a9533990e609fc86583baa5ff15642a98d44a5770fdc97f84f2a4bf029c96d804909e52c463448538926b24d4114898a8e072c4448f8703039e27d23aec00929d51d4e2c2875d295507860da918303c20b3c24180d30ea5387e27c8e1e82370024095811aa43f1ad49d751aba5761a4a8abc0f70299425e84b814ca29b168c9ac5073877e0f9280fc73d257d404e35b92529ebb1ae41b8915683cb3d4c1a141df825e3d72055c1e50156077a7dbc3951e693e8630394aa85d30ba405e4f5da3ea3d4e33484f29287180485b4877847647d2436c1cf2bb902f633886072305002600485190a4a02f242ac12f06ea20ae2798669067d0026004886c903f1674a52406380a252c200fc36d24be56cc40891050cd20c8411085290a5e147400f94db00c621dc41588550d26250c40f48558ce619d442a49438fa21e9ca0e85bc903f155c40f401f90e656cc1208f5d0a5e14a4a0295b3048221cc7ae851d06da441400f86730cea4d2200fd5b3048221cc7ae801f0a5208844088f5327f61a4c4a18eb291133a5474d888921150b6e16d95f09d2b4d1474a8e989f2f3e5c64284af19253e5e25484b119493e4e2ac8a429edb15546424f5d86da04a4882851d236e07a40d78f5ba4ee)) (q (ReplayFast.packedGroup 6 0x2d2cb838d409e131a2480d837522fa04bc42a811b067e0f242d6841929664a1c2ba948095673c242a78553156550762cd85ad0b5e16dcb28941cae1f04a491e8231024e4294b26570d86ea51ec08d570b848201441a25709aca24d141a24413863a1a2c133836529b2104c0bb82e30172578c1c8570785da53a467451718cea1a4c3eb86cb0fa21ecc94a859f0c12515c8b885f68adf04e42b790e8ae0b5c141ba917d025e553429284f307b60fac1f9869926921f4411093450f4e16f47239420ae0b149480d563186da19a426f84dd0eb92c965928559146227fc52e9631158d2c966858dc3164a58c4616570394fe4ba4a778aa10aa22a0aa77c5530ab23672962c58515e520961ed96bb27f619d48579436873304e41cc480f91b24b1441294ef101d5bd635d86a4a997532cb7a5701847e0c0c13f56598b165962a0fc0b3072a507aa3fc1f12b3203e404c487790ee077c96f831f07e651faa19cc4f0aaa30aaa10d43328415bae5dd96eb1b9958d6b1a89c2adff043c10056fd8c124f62b7ac9c30aae2432a65c1392dea2aa452c854f03b2532c54e56f58aae154c6938dfb2726532ea65924e97cb5bd454745a586e207a45f242018e8a04e4874835104020b2c12c871f0d82169426a865cad931a7c35082b298a75b24629424ba3ce45cc085822109e619942e34239825e077c279824b04715bee4ab917312810fb6333831f06420fb4a5c56f982724902936c2a924d95bde2ac89a29e1f0db411d830311c256ec1594a7f94fe156478756f58ab2362ab79c54f14f95bc66da855915715bbe1b7830325955bb62ab8a94add7493c08591e6add319cc33a8c3cadcf0fc43e45387825e08d41f983eb04764d226ebd3871bad0016818902f20663e8c0028ee0adcb5b943a187db0d2e19d43388c56adcb4ee45f9544f84ee428415953bb8882513a9bcc377013a4de25e2cbc504f12fd65fa8ce2a66f32b457f93bb17d937661bc92c69b9f19c499b45619b9e15846ec56e38896192ab5fd6bf2d751d9e985876688c70c3413f827d08c60b8416f9672adc3482492d833eadbf04bc1ba8855067e5b761f983eb24955b665f8964b8aaa2faa919ccd10aaa32a2095c5fd2465046e09582410462046a8fac5eb2732592a095c37523ea0d14095924a82370dd408d924b067d4f8e18693cf072a189413293e303cd592e2a386612c950c0605980b503da0e5418056bbad765b6297ad2f512995b6e0e7894eadb328942aa8a2aadaf599c3254d079a0e156452c55098c325422a09c55928254cde3398675187137f62a885551bf93e0e2ff83072c064cdc11f8f8305755a66b4c890eadab28bc2ac8c2aa943006c17253aba7560aca06cc0d9056d35c627594a122e508e611c90a494bf4c8c89185f894031a44172498b931635c2062c0c5134520a64148a850aa22a8a414c5590aa6367a413c55913464e146e347339a1a156452f445184c2087c8598733051d0f16a728598870b5b4c6f596d10b9a0c5c8f391732daa1a5c01e822110522b0c5008827150a244c56587cf0fb2145ca4f8223021e1d1454a83db21d204e41c2835104b21c7c36085a507fa135422883c481b7177c05980db072a1c2ab6ac6750ab246644d156d3985e156451956d19766156450d56cf8486343ab66c3ef063e5942b65c55519495b262aa8c2ead8f090ca884f5b86e2147409281e9035e3d6c0d4523fad8a48fc13082769b6f36dc2ac8abaad8b010413f56c3941e154450956c18ab2154c61256bb8aae5aeab5fd17327e95af626c854d241259aab5dc559184d5ae6619855914692e4ea84860529d24e0c17381c51726192ab5bcc290aa23112907ccc7241e07644b256b5933a4e146db56b38ab2341ab0bc4db0fda15342b89616acfb59f46634c4d989a155461456b18cea46642ac899c9e5328b42ac8c288e6702fca47461f8c9209b43238f290bd512361c09509091a1f8a0f5d26306ea048c0f58d0e891b187c85387db0ebe5424246938329d206dc39956af872a5ab6059826529e95aae1c7836d176239841ca80bf0c4a305a4e6c9cd07615aa639385e88837188c20d85eaad4f09bc1b44b89971215545c156a58d2214e28a5c5bf22955a8e05a8312a73f4e7c13c53a7ac064e9ab50c04b009e06bab4fc5a70ee60f1ca2a569d97a615545d7569b9b1a156454856998ab2267ab4bc5571389237e08e88dead2b14a4a1544e789ce151ab49c24323d95a461818f5ca5db1804976568f848a08cc0164f0d8aba3c32b46c85109423b8c2cc51898bfa06748c4568ba3e61662b44c5530ab2366aabccb970ab228327d8d0d104f13e0e7d88f8301b655e2b05c49f089909a6345862504d217a2aa0d541039e074c4e24aabac162aaa9d5d3ab056d5a1e1fb922ca0270c348095685816a07f2b41ca5b0ab234226d8cab50ab236c2b40c5511c21139687184e4acfb155464f4aabacfa2aaab3fc555133d59f62ac8da6ac17155cb05567b802a44f29f4c37127d159e626c85149baf375c6fd56778fda1264b37567582ce0d8aae1d5c3227a0262b39c6b71e6a1922b38c4c70fba03a41d84ebda49e3af43f6566f89b63962b36d65f06d159ae26d866a8dfb1a8c37e4bd7976a15545eb5669808613ca76ec1131db9599e25d84c101815996ac8864aaaef1a8cabb56638cd20d6428a5661abfa) (ReplayFast.packedGroup 6 0x2ecc5c18b572a162ed200fd6c7003d13bea8a814f064248ea101c87302620c0c27790d1040520ee8be902083cf099417c82748047008c0f3837304765442418cac7122228c454990df1541209e2ac8a30903741bc749842b20d1203e4d0855912211fce34486672562492a399c2bb05720be414944ef91c208ec13a804100fe4b3405995f088a337fc9749420883753bc54143edacde117492d9676843f099417c827683cf008c0f3821f1e1e1a7c99c421f80460dcc11d81e7043e0e662ff8307071b2f14172c0410575087e011823b043e077cad581e711c256ec10182e705ca30fc34987db0ebe209c475873328ae31fa172c517114d0a2664d85531475087e01184f110e5080e11d96c52599079e011823b03ce4b3c86b83032dbe09fcadd914f2599079e011823b06e6079c2ff8ec91d820c1c8688877273d079e011823b03ce077cad58525114d079e01187f52b560f6c0f383f307d60f6c01187f506e608ec96f95ab10ee5b749a4802d0e4e13bc1308519043e30fc14486950fa21e9cb818f3d29524db48fa41e7a3f645f4407402383ce090c7b886a32a22079c12185a72972008c922911310223e7407d805107da0fbc1cc40238406079c1218f710d465a4ca4e85a729724b7c1f783f7071a0e64011808d015e02dc18982e48733492c228802c871b079c2d394b907ee0fbc94f84d90a2e492c3c988b485cb4b7c1f783f7029e00b404480af071a45f45f181f710d620c43f983991075080e0f385a7164d079e10181e717620b94acd830d24ce099c18e868b06d2059c20d83650716037c322808f24e259bc40d41e785ca080c0b4831d0d16099c1b28267072245ec31281e71cbe5ab49dd827685cb080c1728db506da4f3c9f196aa9b6b0b942948db49deb19a426f84dd268a0d026dac2e5071e36d48be8ef49b6b36d4b5d4ef58a3a30fc34886930fa21e9c296812924c6343caa69695023608841ed8d630b7a3ee49fb8c7d250936d69ff93f9070240d2172c20305ca0db45c94c8383f2037c073966504f92e4e9e7830d27c65aba443c559132d0b9644382030d22145c61f852505ca06441ba917d025e553427983db17262fcc8578bf697270f6c61f86930fb61d7c6418b9318f642bc63f4c83987e336c8578ce88323064455ccf291566289c5188a2507c23d02559c55917d5209e1d088270735064661f81911a0e31cc2ac83e1215e2972475ca630ab234420c8cc3f0d261f6c3af838f11d60e049c191eb29d21afc77a8191148627c4523829d252923ae61f8cdb195215641f090af158d221e44386911e12229e9fc96bb27fe4e0ca0195f912c5221e28c869109b21a244438375025e5c346b195ad2b6618142ae813f2465221e9ff81fb071e40d47e2882799061c3a3a6c2d104ed0bbe63e920e84071d341778203110e5c3a3a6c2ef04061d3429496e919ae1a4c3e887a7104e292468788a710a9209e2ab8ccc8e9b1474177c2030e9a1a2c18e826706d20bbc1b691b123360c74345826706d20db4b2f8517063a1a2c133836506d20db4b2f95b109c249c48d8822106f62acc9f2866f215a4a5430288eb25910bbe3a6831d0d16099c1b2836906f6080c177965f029a56dc1ba802102064dfc34987d10f4e5074209cd3513a64ddc55c42ef88260bba3a6cdb5104e080c34894f10e995376524855919491d364088ccd0aae1d345244db5840637ac28b8ccd0aaa155c52488550be20f6c11092931b6948069bb81cf070257746fb4827840637ac34a87d10f4e335c413917d025e553427983db25d23392413ca4917f2209c39949bd937a153c4e44f09a2fa1d36b6f85388be30dd4a9d420384063c2400f8169863a1a2c133836506d217c491e917b02d209d22f8c68b04ce0c741b2912b063a1a2c1338365043a049cb2693450e4e0f443a685f09e13080c18e868b04ce0d941b4837b2e0a3c24900836d236256c4b2f919b215a4d443f1860509c24b2404788db0a7e414a964d5b104ce1a2caf18727256310642f852019e120c74345826706ca0da41bd82ef212e54fc0a686650b3616b407b8391247a02fc11090f926a21f8c3e8855d0f4e15240cf85b920a614fc70342ef863a1a2c133836522f647341c882ef016e2d2a784c31d0d16099c1b48f0906da4804b2f44e1a5621384a6e5201863a1a2c133836924e2145c559d5f315653c2618e868b04ce0d941b4837b22f647341c880b705de08845a590972cbe166c1ba87fd18ab275c69b937715752d2e18e868b04ce0da40a492c926890bbe91e896104e9080eb828691190a3c24177801f1696080c2948c3f0d261f6c3af971117ed2d2e00f8c3f19b614a434987d70d9631540948b4a98ab315457b947718212d2e34987db0ebe560492783db215e2d2a177cf0905de5a92731d13309ae13fa177c2ef2e0e0db435c92011cc65c5e52397158ab2328a731d3511cc6515ab83c20317ee30fc34987db0ebe31fcb838b0885df53c461f86930fb61d7c66d82ef18d2256457b8c11215e4a5417683db04420e6c2c281df1907073c51b42ef8d261f6c3af8b0f05de42bc94a83db0442077c6418585149a073c4b756a59e125c14b52571394ba155c695571198fe500cb838b0285df35043ed875f2e0e2c3a101d0f90fa21ecc33793510c12515c63e94a3298a0bbc94a82ed04053c2628b8f089697))) (q (q (ReplayFast.packedGroup 6 0x45407981190d321f3c2e6867522e607840038205912a25e412c8d16800f17340038223062e1f6c3af87cf0e8a1f5c36587d10e5e0814116896504b300f43a283172a565bfa116c29f11d108164d688cb1bca182c86e94ab0b0a18340e481570f6e0d42003c925000e2cba0f0c29522e619d43488c8502321a644b28cad000f00f43e78745062e54ac3e887b3021e04e41008351000e48a498982d50459046634c87d10e7a1e9c3e7859f25d24ad4a8187bf07b60cac87e865d0ce6308a079c1150d22321400e86990fb61d7c3ec86cd0fae1b2c3e8873d23ce0c6419786590caa03cc62d8c0910b6254442e860b1e9a046457794ab0b0a0bb430481e10d91046642d8c090d321f443d9829518ba4d44a2b85f707060042079c6990fa2479c3d3950317d5017e08587cf0f221f443d987a7030a167c97492b524420f741ed803f09e6134432e820501e6046437886bd00b6017c27f8848822b1a44642811500462dd208ac6990fa21e9c00e9503004621ac00ec0230d321f4439e80d10d222de400e85a70fea14e41c2810b04b2088408a8f710b8e541435194b32ace3dea12cd3b917ed04562bf87db0ebe08847b886a3109a20bc9628c64803b1a44642802316f21a643ed875f0f9e1d143eb86cb0fa21cf42e68831003a34cc6f188e718b227447168673062e45cc09c90dd022a43a41a8837d06fe082412c87b70e3e129c38d90a30459007601180d10d2232144188b790d321f443d385cd29da4dbc115822506560f7400e84391611007634c87cf0e8a348ca82897d181a226c44c8f1d06a2043c00782cb003910e6011843916f10f761ee85a10b6d10e61bb810b0d321f6c3af87cf0f221f5c3bc87d10f4e21344aa8c3b18ca218c4308c2d21ba043c3398c6907c212ac8d592e70872185430b86570b4205740ac913322ea070c27e484d909a07149c18ce8909f154470a484d835e06a402095671caa25a2418cb790d321f4439e87a723ce0cbc62c865925ce30b23ddcd331bc631644e88139248238c210fc10b00462de4a76936f04562c2411086910a7215fc068821f06ee4af44178fc50b26163c913815120ba11ec7bd81c100b6541482c86990fb61d7c1d0917505ce0b04b6280c71dda11d43dd482f830a07140d781a90082559c7438ec31ef5064e52c890d03b22aa2068c02301a214940fd8fc50d321f4439e819307e2527c11093f527725aea0c9caad03260a969fd87bf054a252451081d1180d0a9615285572db50a9651581d911f9064ea048191a78a4bcc50a40d18d2214e401180d10322064c0dbc6b51bb1064e01180d1036e064415285a70d321f5c36581932da64ae41c28831105e2882418c55902262532417c9ef144a104e25590a2870b442c79c822109e2171a0c9c6990f9e1d143e8873d0cea0c5c9dc91e71ae2088408584f325b65704776824f042a064c1a88e6f11f204e44fc42a5a9061a4c3ed875f08260e1479c82a5141615645c142a58fb61d7c1528559031e1cc65d9858515a50e16278949f208209140538eed08ee21aa0c8c1b701a217340c886990fa21e9c1c292b91e5253b4a818ae6870b1efc8b991e70cea1a643e796b10e61064601194830d261f443d381b703224ae45af950316ad064601180d1036e520c34987d10f4e0e144178191173920beabc8ec12a06042c5078b83126e21b45d34385836e03443488c850046173434c87db0ebe0e14418882f18b62bbc4a88c0914d228b2417c6990fb61d7c3eb86cb0fa21ecc3d394ed256a4ba4910822515ea2b8c48d89ef105e2ba411583dd0c1643749bb81cf02263c3a418c6990fb61d7c3e8873d0f9e19d48f393b90f7e1cc4089818f13a625e42c289248e6300f43a283172a56243454787312dfd1efe34c87d10e7a1e9c2cf962525d10e1634c87db0ebe104c1c28ad9127a285c5ed8a6917150e1634c87db0ebe1f443d392e907b60e14085924f054a154c0c78b8725ba2f3a209cb5316c62b344988a69140d0e1634c87db0ebe0a941c28b9122e22e521c2c385128a542c4a04385a402073ca85858515bd0a965058a1b2a1628720dbc02301a22de41c28699054a1f44a4e80570e7a088405381b727723bb4518809318590a9634c87d10e7a0a921c2c0d11a9a008c5bc86990fa21cf415287db0ebe2c941c242a5836e53b4a1e8ab6836f50fc4ff40d18d2214e414a84130c6217fc18386b50ca21924811934f0b26162c261923f054a3f1482e929929ea403406881b71d0e178c04282bd00b245a48254413909a1fd44278831109e1fd43488c850f7e31f462a9351082520c60118db51062335243bc113148d20c634c87cf0f2220c492783db0d321f3c3a287d10f4e16f41958b2712d1213e01187f50d2232147648b78909b008c0858db50fea1a4464286990fa21f5c3ed87a70e7a1b2c3af88772216479c9ca8319143e2fb45fc8be7128e2134427822b25d2182c86e81cf26ee0f74787d60f2b5e0b047e348778046042c6da87f50d321f443d3869110ee32126dad38f16f121de43b8db48f7f167c34c87d10f4e1cf4a8192e907b6493c87e87bf2d822892764d4830d261f443d393f31d83540c9748a0f07b6493c45a4db597ba2d7c5ed950b171520c641881130aa626ea593cc3f11222a4c5188a5d2df22b1a45ac5531751229e820904b0852416243bd50310d7) (ReplayFast.packedGroup 6 0x29c455e8ab71cea2a0a09ac1350bfe0c1c0b19603047e0e320b1c1631566287a0b1c691026a32142d080071b9e0b542fb816304424a54b728b7482c7058c08a87bf12c9058e3498559060e1f6436687d70f3a2ddc2d18655049e09d40348b831266073c9bb834902c519562ea8403174d17de50487bf1485174e50c87bf15690b5634987d10e7a1e9c5bc82d523ce1c6c43b84388b4304d434884fb8a720afe2ff8373248504d609a82bf047e001c6e786930fb21b343e787910fae1e742d085d32daa168c2e68c1d181e2d8c5198c3d12ae219c20193d726ee073c448811309f6186c8ca861d02be3d341dc93048ba71a4c3e8873d0ba62dec52492bf2ded174e11f86930f9e1f5c3ce85cd11022ddc8b991e72d360964b4c45cd8b462c5c30380bd0502174c17382b1049e548a2d0cdcf0d261f5c3ce8b790b42306c5188c5f18ca255461d8403112231a432c90828b43479c08586bd0e36394c1ed85a10b9a278408a8ac28b9b1f5c3bc95291a9916864d08115150504d615f80d1847e03441f783f709e204d2068c37325be034409881e4857f001c6e786930fae1e743e8873d1402173415f86f10bee0b5655b89d1257e2de215fc0070b9a28046e786930fae1e743e887b30e7a1e9c3db865507ba4ad4974922107c60b546078b63146630f463089570222100c9bb82bf1e350b566e786930fa21e9c97483e30f66488495a83dd0fb61d7c3ec86cd0fae1b2c3ce860b0b422d844a98a2f181630e411281cf21ba4ddc08983a102be0b0416a47b78d261f5c3ce87d10e7a1e9c3db92b525d208843dd880d1042100c78d904b049e108400c95e8904316d45df480d8b6a2f7a3ddc6930fa21e9ca8192e90fae1b2c3ce85a10f7e2eba3dbcb7923ce1af42da904129f21c6c392c40320951c6e55e811313b116d68b983db0b6a588a35eca93022626c22e6ca01000e373c34987d70f3a173435e86f198b6315c62c801d186d1af65008dcf0d261f5c365879d0fa21e9c32a8681a5d2540c61785a11855195662f8c6518761674a228c688327064c9c993111a4d173650080070b9a17dc66a46159a6234d400e8d168bef373c34987d70f3a2f94b78801d1b61173611d83731402001c6e786930fae1e743e887a72e2e4ba4a8183db03ca042c2e68d011a1a007468445cd8d261f443d395030b9a3644542886d1345173634987d10f4e4ba4a8187d70d961e742d08d8d133e57740e78a808b43181c71d8f2c88ef39d468544399cea26820f5c80d03d50e163319662850b1ad414243318ce61a0200fc36d003d08e641d917d04710cae8be96de863300a472342d580b63f1a033c4ed00cd0b2e14a928c857f0174392424980b23eea116c42d2685081601a95c4826b2084a7541158cea4662001c2bf000503ce0448e4e801b0b3400640d19042092200ec67d2299001e00380230d2200741f8949f044203cc782401d80460344003801d02f2149408a81350232313209ac525189a14941bb958d0d321f443d3859f25d24ad41ed86990fa21cf43e790fd026a19cc32e831506563ce4276951b0cd6592c19841359846155461a411580460344003801d02f214942138c0d12aa316461d811518a207649b7854f044204d411641798a4a109c5bc948316a62d644988b5d03b2153c5ad84db026a13cc1ed83f1215e2d7a09acfc50d321f643668185021606840ca95af02ca3bb47d78135026e1becace8178803b001c0118525040a380c1f8824b003a2dba102c675000e008c29286990fa21e9c3e785cd05aa0b2c8f391730f7e0bbc10242cb80461a643e887a705960b565bc8b6f071e40d43878c7d02724ba47bd83db2a2a053c26f84f2859745cc11091e70216001c068822d053f3354130d4ed161108b629283772b1a37fc92783eb07e61124723802d04c209ea10fd5152b1100765bc8bab249e54544358f7b0aaa04e449d400781a21a440038539003600740118b51043e1a4400d8bf2843f189c08cd4ed15c1045662c94ed15e500762e686990f9e19d400e91e722e604543df8205043e154408c421f916e362c12c899c82331efc8b9822123ce0c5c33a86990f9e04644b287450b9a04e412c924111dd046601186990f9e1d14b7595c1049e436c6f341158d321f3c3a2821f0f75007601186990fa21e9c5bc8a0116da540c49e81e11775001e0688007022a04643fa801d0d321f5c365822d15ca30745ff94ab0c123082116c0d1000e1a442d38115070a042cac181190a7208b46078c01095615440799059180a13acb2c422d81a2001c08a81190fea007434c87d70d9608b46178ae729561824619422d81a2001c34885a7022a0e140859583023214e43fa86990fae1b2c2a880f309d62fe425590592146596457541198d2214e42bf87f5049645cc27883f704423dc4af486a304ca5594417827f21763f1208ac0070fea008c34c87d70d9604545a98b6316aa2d5c2098acc822b008c00e800710d6154407983ef09d62dac34880230a72034408a8b91170e12acb2c9058822b008c27886910a721fd434c87db0ebe1f5c36581150232078448c84132df5078609c962a82332efc2098ad4822b15fc1108f710d465594417937d04fd03ce3fa949f208211c423b905922aa3bb2003c691190a007408a80f30232001c62d8c370ce630a48d5860918b9001e00e8691190a)) (q (ReplayFast.packedGroup 6 0x10de4bd84751a3108d63eb879d0fa21e9c8be812f047613ec11a823907b64ba430a44019b9e1a4c3e787910e8a25f4a828d1b0d7a34e208bc11106ee045c0b1c5ff0d22490c29c413b977a1efc6f041178d22001c6e786930fa21e9c3eb879d0d961f3c3a28111022e04ec14a873d02c610043988317277254ac11085cd100e12344f4440182c6001c08b8dcf0b460a5434987cf0f221d143eb879d0802100c09c84ff0baa15bc28084d304a60dfc32a85a32852187430d86190fae1de43e887b30aaa15b43cd9159050617ec233846b2135100614a8223119e23442468df68447168c34987d70d961e743038f2d0b9a17448d58221047e10a49498d8a82c7001c08b816313b6542c4ef416382c6001c44086911b9e1a4c3e887a70fae1e743658111022e04ec12c8bdf04462eba12cc7d10e7a1f3c9dc825921d5088e6e786930fa21e9ca8183770fae1b2c255863b05ce334c11f86010269058e00381171bd2542c6f6413b869604bc11d84fb09e608e41ed92e919a604ec00e8cd6827737946c586071191045e0888377000e373c34987d10e7a1a4408b85ff060e13ec5bc93b9044204d615982bb2142548a08bc111030a001c6e786930fae1b2c3bc87d10e7a04d45bc93b921d600f466e8cb10806057c09c813b022e26844f086f709561b6431d8e51086d057e3e787910fa21cf427f90fd29f2050e0a88f72826b1f5c3bc8007069604bc11d84f304720f6c66e82511b66378ca948e2c8223001c6e786930fae1e7409a8163044610e42ac8c0104462fa40038163026a088c6e786930fae1e7421c853d0222254448d94ed126104466e786930fa215643ed875f0fb21b343eb879d0e7a073c9bb83a105ce0b045ab8111022622441998f4d02ca057c32c822100d206fc13a824f08ee1754201840110ae050a23bcaf129da315a21ccdcf13de281c5138a2f1462288c23b94ed0806168c51685d50ba217f445082d5833a1082111c1630446156416a8b83022a25ca1c6cb85171a00745c842d58d2214e416a80071b9e1a4c09a816304460e3421c8703036e1f5c36585f7131a3e844c845f78fb61d7c3e8873d257e073c2c28ba088730b54111813502c6001c6e78693071a15643ed875f0bee17f40ce86c1084210e40e7904b0806265a2fbc6930ab21f6c3af87d70f3a17dc38d86e88e63250400e89388dd324fc4ed892723ce063c2c245f78bee1a4a16ac22302c60e342ac82d5170604543df897885ab001c6e786930fa204d40b18223071a1e9c16a898b0e064ad4a768935270a2e9216ac22302c6001c6e786930fa21cf41c6855905a91b061d08fc505ce573477185931ebe108c85e88a685ab1b0495f81cf1d920b545d346c1933a1efc49b45f78fb61d7c3e8873d257e073c3984439975e04544cf438d96f20454407422382c604d40038dcf0d261f3c3c88745087217dc2d1838d149e282c4f98a53102a2404409917323ce0c5c33f82270446100c9eb84d309aa04e408790e90d82140430c861b0f36070c9fe856c871b1a4429c8163071a2834b0391e68c431f4439e87cf21fa19fa2fbc88114322a444878475a2e609648f3438d88ea001c6e786930f9e058c21c81350fae1f440db86cb0e7a17dc2d1838d12262a5450d88290272100c33f961721fa49dca7c8f728bef1ba44fe4475800e373c34987cf02c617dc21cc62114e1058e0038163087211d429e8559180114f66e786930fb61d7c3eb879d10a61564609894d184630ac2ab81cf003a168c61383a12da650a435a82e70bfa50ea23ac439000e289c5178a311446168ca148619146910e629e8163026a001c6e78693087211d42ac8c7288eb1f6c3af87d70d9615643db84750f322c547d08d4e8f6f090c2fe8057014e5054148895f039e2bf41d082e717c51e662ac87d70f3a195423a471b932e00744d14655994a007464c4475933e073c23a4439887228e229ed7150caa29c223ac7db0ebe36ec2c28b22887319540038dcf0872296c52985a30a7910e609a81630caa090c0038dcf0d26291421c85fd00ae227c2e595eb014e0f6c3eb8779147628f4201909b08ea3be221cc69308721f5a374cabf08262a0235ec4030ade140427f865727ae1a9c6a04655800e373c34987cf2e2a18863c8874514ba244455e8a93080615bc1c08ac682c71a440b18538890f5bcc53d416382c62ae450044779466289c00e8a2e86fb39d46164163826a001c0b18a0106fa121cb598dcf0d261f443d3950318e50df650084870ab25ad46e786930fa21f6436687db0ebe121c2ac87b30f4e4ad41ee855312be48840e79377074251ac1bf837d08ee528a2d0c1cf26ee0e849c1946b06fe0df4175829724361884a6244879b9e121c5278a5914b6294c2cf853da7ae186453144879b9e1a4c3e8848714021a4c3e887a70a7a2434a8189048a7b1a4c3e787910e8a1f443d3853d1cea290a29ec5a30afe29e42018139285215bc28084ff0c32186c1bf853d0ada1e642ad44878f4e29bc55a9503150111de17582972436531424386e8887329241c6c6cb0f3a181c00e94ab13f1058e0038dcf0d261f443d3816319f634e423b8d3282c7373c34981630fa21e9c1c68dcf0d261f3c3c88691039e321466e8cd51962094420181392bba0f6c27f810b09a213ca1c6c9d9131e10e44e842d5821657720b1c7d10f4e) (q (ReplayFast.packedGroup 6 0x43408881c90402341c34987d70f3a094c11384270fb21b343e787910fa21ecc3d392b525d2488401f83db0a4a072c0e686930fae1e7412982270fb21b340e3810b249e3c1a0e5c1cb1201080652985591a010726088810d00be001c6e786930fb21b340af81c9022e2094a6541c99b9e1a4c3eb879d04a6089c21387d90d9a1f443d987a7256a4ba4910803f07b614940e481d583aa075e48585551209057e2928235151a155453c411180be044455b85250aae386a088c05f0222043408b8aad148e057c085825107b6493c9f241cd8aae25da0e3c1392bba05840e381cd0dcd072e09c8a5721c22954927810b2bba05840eb81cb0dcd07562ac85571335072610081392bba05840e481d50dcd094e2d1861b080a174211ac5590aae3622113c5a30c3a48920afd5dd0aae271a08bc52500bd044654985570a4a376a086c05f000e373c66e8117021a5a0c34987d10f4e1ecc3ec86cd0fb61d7c0af8db10d261f443d392e907b614940888201821607969278f1882bf2cc468c8a91135e37840e792b50b0a168208bcdcf0d261f3c08b82390ba61efc2ab852517a5045e5488bbd022a26ba086c0071b9e1a4c3e887a70f9e3374440805f06e608ecb4d811714b625ec44b8d31256a4ba401f815f021604341a183150401057eaee81d10a4a34a208bc0071b9e1a4c3e887a719ba5a6c11d837300be334c97483db03ca042c2928111aa825774b4b890e80bf04440038dcf0d261f5c365879d0d22017c08b8bff1832306c500815f15ca3e8400d8c1c82bf1a4411f801b0b9a307208bc05f0222001c6e786930fae1e7408b822702be08d41298c03003a100c12c8c0e84a7001c6e786930fae1e74088805f0d22045c113815f046a094c36582610806096402f822702be001c6e786930fae1e7434886cb0222045c11a825304c200745fc426195d23e8400d8c3c84b317f40ce84212095094e2d18dcf0d2208fc00d85cd187a50a430c8c6c846b08d45a8825315c653b460442538b46373c34987d70f3a094c20185d500ba1de43e8873d2852186c30e820904ae1c8c8b391250ea2046442e895115de09641ed94f9213610d406786eb026e050a12cd42908061a4c3e787910fa21cf487e910709fe4c148ca82eb0d91094e61b94ed15d108d63488dcf0d261f5c365879d0fa21e9c11a86270a7108d66e786810de1057e113869100be04440038dcf0d261f5c3658779181a30ec0af823515e6094c00d8c6484a752ac3078c68846b219411a801b07b63194a948c2c82bf373c0af8692844f017c08880071b9e1a4c3e887a7044e317c6e786930fae1b2c348801b18c230ac464860918c508d6300823f069e394c45185a9025a590a113cc5f18ae540c61541178222001c6e786930fa21e9c1a5812f02c613cc1ed811702be4ba45f9415f8fa21e9c1be8c58822f315c9748c5e80bf04440038dcf0d261f3c3a2805f02be045c5c08cfb19f233cc18b91730b460d4411086210447093cae041178d22001c088811700be057c6e7869304463244500801b0fae1b2c57d8fa11925088e12c8d7282bf058c500405f822e04440038dcf0d261f3c348805f0802057c1118c75046a006c2d186930fae1e7420185d504a601749eb861b003a1f3c3c887450ef20e344bf889d162619fc09c856f22e6089c31084d709aa140436183db2546426c2568d0c846b10042d18dcf27ae100c5c785a31b9e1a4c3df862112f253e409c814282bf1a4c3e887a7069604bc0b184f307b64ba46988d170b464f5c30c8d3680bf0444348805f0036057c11a85a3022e001c6e786930fae1e74130801d2852186467642619b9e1a4c3eb86cb1966181c8d594ab1639017e348826102be08d42d18117022206140038dcf0d261f6c3af87d70f3a1de43e8873d0872100ca1485d50c36187402e824f04a6017c5ba93b921d6188411083db086a14e4034857f04ea0b9c1cd83a106fe05741a9405f8d261f3c3c887d10f661e9c974922107ba1efc02f893307c6577409c81c903aa398a21cc7d10e7a10dc99b8bba886f1efc5b7426182be08d42d18111000e373c34987d10f4e0d2c097816309e60f6c9748cad2852186466d423582be045c08880071b9e1a4c34882350276006c44086930fae1b2c3e78261086e11d44ed8927214612ac4cf44378fae1b2c5ef8adb214612ac5d742618fae1b2c5988de9214612ac6c6413b8d261f3c09d82390f7e2dda11cc881139e11d45ec42358fa21e9c1a5812f02c613cc1ed92e919a5057e08b8111000e373c3498691046a2de41308cdd02be006c66a415f8fae1b2c11c840302be04e449489a10826278211ccb331bde104c6c74235869604bc27983db19ba058c1288cd482c7090c11c41178222001c6e786930fae1e741bb8117046a33ec67c8163140233f411f85cc846b045c08880071b9e1a4c3e78691046a52843eb879d1b9e280411f823904b21734649425991022e7c4c682591ab508d63a290ab000e1a446b98d5d131e04e411a84fb16f249046bf42359af641f46bf411782220ddc0b181168447220421b8b8c822f1a440038dcf0d26044408b8401046a1f3c3c887d70f3a0e3418b843926e61344111801d0806134c4bf8d21027214042ae85472a26430c0a68f728447088c68e4439800e373c34987d70f3a044408b84010d2208d41c687cf1102) (ReplayFast.packedGroup 6 0xdb428b80931c5e10e48d8959b2b620884276811f1e0238fc96c8e32887337c44f18c6709de351a049cac501a22d246e084ab0126416435f8eec886f155c7124435a86a3892202c527286d10064048d7e87eb34fc293971287c748b487f92f0871b35e471c8b47082636f21a8c3f7025a493a1a1ca6506860e341bf83dd06a24f442a98a8887bb361c2a98a78873337f46cd854f1b4d0e362a88559154e2a2c9e88a9e86ff5a24540428991d63b9c144855914a64f4452d437d8aae154c6cb435384c200746c443519b4635149e88d9a851334446808cf127a23422077c2890ab203ba144c9f70aa62c7a0c7c2890ab2063a1a1c6731baa154c3b442ef9f26327a175c4db038e0f242a642d38ab61d8422a42b9a4fa1c9ca6d424b8bfe092a152d3b11e1a4f8214fc6732821092e18382672a460aea11ac2210541001e11a8006844f08849b74007800e5b6208cc10b268d001e0038529000e147433a82270d2a1f3c855811904961554665424b9b52370ca188d8e844f046411382351a55089e08c822683cb023404482b883bf4884a7b921b05921caa08cc0070a5204620c7c551147d046608c818f02c604640ef80230495063e08c80070252063c9fd8675215e0f6c0f2418f8cea0464b3e90af031e4a52141c5590aa2155454d425b8fea3e0a12cc2592d85046611a825b03be04645ea950b16fd046612d93f50232001c348852d0035096e00385292036046412d81df0cea1a54003852d0fae1b2c141829f0aaa3334a858cd0853f32746528afd1f2e428a141c3770c021a44b7a425b823256048b982210cea1a543e8873d21d6042c8fd924f06320fdc916889e84b3156445a4119800e14a412c86750d2a1f4441293fb27ea167c08c4259800e14a4b3e81250cea1efc8579347175508e605780b7062508d6294800683bf001c2948258838f136caa987ec831f08841ed81de82bf169c94f4135825a047491641198e7a0c5c3e540bd8fea08fc300944e800f001c0c780bd038e145c62840bd826a063cb5d80070a2e063c05e885507b6058c34c87d10f4e057a05ec135023202f40c780072b7a146434c87db0ebe1f5c3658bf917e208d44a59477123508d60ec92fd0b0a450a0e4d473289504663488007047202f40c78bf302322d4205ec0bd026b145c00340bd800e57f40c782350d321f5c365825b047e18043fa81c9026a0b9c62980bd0c76306462784a91855096e003818f189a1a643e887a70a322804a81964b184d08d6afe82350d321f443d385190732088495a8bf284a71824a2b93512646470431a421f958e4afc4f2418f831e087c00342278aaa342a10fc517199607362aa8ca2831f063c01181cc831f094c003821f0cea1a4c3e8873d0a32145c26293f5048e07ec557905921d63f1425884ab031e29f210fc253044e001c0e6949d044245cc10f41cd84a60734003851703f63f14aa095092a69073612981cd000d094e12d8253000e145c141950b24650a0e66694030aaa371a130c4b11e59096e003851704b331cc2aa8c7884a7001c11386910473146400d4235847e1fd4afe83070bfe513a113c0070a2e089c01182350472092e9fc9509155508e611a90a70fa21e9c00388550a2e0f6c97482ee846b19d400382350a2e588211ac6930fa21e9c00392e907b621540e64227800e089c33a86930fb61d7c11a851712ca331c63e90f2846b1efc28b8b7328062dfa113cc7b0cea1a4c3e887a725d20f6c26c873d09e6042c8758b68843f145c9fa4201896236920f0d40b03ab10ac74341cd8a2e4ffa0e5d0a104e907263fa823f06ee1f243008237296a513c0bcc2d304d504367d08b1c80bf599c328400f8bfa42e2003c10d00be001c6e786930fb61d7c00783f10a4a1f240bc886512aa30346288af303b2153c2c28c4918ca155c92785fd11be28c20bcc05f0a4a0434b5d8007021a003c02f852502c605e46e794330d261f4439e83f121fa4dccb259518801f0434007805f0a4a31440e3c5551859003e007810d00be1494b5d4191ad82096a007c00f021a017c0038dcf0d261f443d3852510aa0f6c0afd2e91899003e007810d00be14940af8a070aae2d720afc1fb054a3f12007c05f0a4a003a088c60707ea119c31a400f821a017c626800f023205e2007c295021a001ca1980071b9e1a4c3e887a725d20f6c95a803f021a1ecc39e8111044a43f49b9831b2c96488442c8c2707be11ac00794f724361cb430e8282822304340bc805e821b017c086811107e2058c292824b02772dcc08bc55516d9044608b810d00be001c6e786930fa21e9c0888191038e04ec0e483db02be053c18c84508393168c31081e11265071e42a83db25d259f20c8ccad25d210dc1ed885482bf1a4c3e887a707b64ba43e782390b462eb433f843d1ef613dc8254111822e0434003811119ba057c42a829f16f1057e1ed82511b6615546634111822e043402f80071b9e1a4c3e8873d06ee087cac68cb102222de47bd813913b227442da825082230ddc9c3410d80be001c086852502224ffc6e786930fae1e740af8525038e094c0ea85a303f60fc43ec86cd0fae1b2c3e887b30c4207240c88fc4839304e42d183f1084e090cada93350216545455795dd02c23e2c30386351e9207643c641c783f655047e2411180be14940fd8aad1f89043602f80071b9e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x774845416f976208b41b690cb091a05bc1a2417182e2007c1168273008a0db4246807f08eb1f141d84171845a0db41a290cb02e209dc39583b082e308b41b68345008603840b8807e845b11d4938822c88eb14f423a822d0ad708ec2f84475845a058c408822d06da15ac23a86b707660eec0f683f52326543a23ac22d06da53342b5822d06da11d40f481231a1e0ec41dd8fdb0096539c1ca4475863e0c8433386630ad62044116809306da146c09788550be21c7464283db0f3652cc11084c52ace59e42ae81830aea09f4a4095d107fe0ec423a81c508165234a7992930fb21e846638cd7096216222b5c8110c2a15aa374ce4d1edd1856116809306da04bc42a833f2e160fe41e482fd06160c8493693af2c5115ae2f8822d845a14f628b809288eb424429e8e9e845b024c28d84750ad608b418e80930d1a47dcad8959b236208c430a811f261d1af61ff86f0845b007c23a856b0c2a15ac26284752b361eec8d895ab277e047c35e90cd0baa18b411680af03f108b604984f525220ef42008efb212242641168e9e8d7b11d4acd856b098a1eec8d880930d1a1af4136835f076259e48ec82030be51af623a959b063a024c1b696930ad656ac26287bb23624efc110868d06ca09f41d486bd09e21b0230ac36d2d2646c41108093169621bc01188f511e623dc476909d265511d623a851b012511d6408847506da18541188241095a0f1c2b58243098a1ba230ac7110c2a0bf43d747bb89e2222223ac61505fa1c442b587af0486131423a47afa1ae09ec38dc31f04d51c46408809306da1c4420c84d1253e0c8418f97088e23204430a809306da134494f8321063e5c2400c871b04da1c4238dc36d0ad613141a284f1293e1c6a378c40120c118562b5809306da007c3d7834504621edc30a86f08f6f43341fa83b08c2b0db41a2824110220cfc92582310c2a099431595ac8c2b0db419f83210cce198c1a2801f266222a4b5e924b0642052c30a46f7aba21bdc13547af8f5e0ce413f47af823e04c4408801f01260db419e8a6b04621bc22b5c30d0ad51e6eb858f668f330b3416290188ad7007c1b686b70776024c2ea90cd03f21f74057856b063a4bc426895448ad70db435b856a845b00bc11645078a0e5792035c2c100d5186e3cc861b085610bc8354799a0ca3a2c21690628ea31d4473444cfa17e133a30ac6630fe610648b59678891b3afc30a420388020952049c093091a080c42a448d812612347ae923924e21c223c6c17904fd12be6c08d51095e35b23b4c991130a12bc4c447519f2a10bc7c5461b9d1a10a47474093803e0db404984f70616037c277861b0a711c76b85808f079212b2378c27d0ada3d7cae886b90ded1a0637889c90956266a101c36d103a198c278833e81270db410180930d02435c1a288111d521c74b6685f70c051c76340871d04f51cc622c80c08e3b024c34090d71d520db433391b10d72080c38e83b30e570b7c1ca471d861a171c30146818e3a0c3400f86810e5609f2396c1591ee51cae536823106da1c8e5c995d08e071ebc6534681ab3613c438e809306da080c35c959b0e06007c2938bb114da0c3427785b50b1e164c1bd96e10fda09f4325929d1fba22242368d511aa61a043f145b584ce16d238ec0930406090ca78471b914e3212381d15b2229165e2368c308127007c29c809308734b4c2cb4203803e080a049c01f0a721a441cb843901251bde2ea83b088eb11dc642440188ea1002256d24b09591bc625484b113451ba627d8c848d9310dcad484b129a11b0682c904108e63bb235ecd531a9e352c96c8d488d03354c6a285651a8519fe12a88a11ced19566bc8d5b0aca3592310ceeb1fc60a6c805461b86da1acc1dd4615a1960d122fbc30d04fd165e9a0846285ef165c88e416f8d6e0db4139816f25960eec1d9910510220bdcab1864a85ef439c1fa8c1680d7033417b918f00d50d268198f7906923fca2f9cf611205175605981f88ba7180c9a745cd87ea558ca4745a18b4217b22dac36d063a1a2cb3645a1a3ee431cae7456fac8235546b08d6e806300c40178ea488eb399423a456d84fa57441d9456b877630541d9455b893a565a29ec42d2131140684890870be6405227fc0371f8913ee82c8e87085e410227bd29900fe04c41a244ef8d723e32198c9b513d60cc4304856a89af279c6fa8b4d18d604e4757448d803e14e221cc5270872149c96983ff003e4d046498e65091a299c6ab448d89de3df426b8f87219a51f424644d7886a0fd4246d05f084613e482644398872123223bce8720b210b48254439a5a60ffc00f934109de4b4c1b684391f0e4334211881d0cc60cf419f8ebf09e211da21cd2d30d66007c1b684ef07ea108c40e8663067a0cfc12084f108ee49fc9594437886e10e2246c48d2dda3772246c01f0d660db42468f8709ab468c1d9448da5a64d041b696e1003e13bc21a83f50fda108c24689bc89a7199c1ec44d18cce16b42d784adaca20cfa246cbf902723dcc2018cde88ef4b5c7bd86070c1237b44ef813918c511d66ba8d8288cf12842bd445589523712228c6070e3910e66ee8e290aca385a21bd4c72b4e385a21ac57b07eb02fc1ca409387ea024a202c0e709950fd62958ac50a4a10da049c3f5003e024a0b7c16f2565024e1fa8405086a1ae46be8e3d11e6) (ReplayFast.packedGroup 6 0x190413e44199d2641dc216906e87b33bfc1594349a29e072a068c0d10a520d220bcc27f02f209ea1cfd09d095d0d2606883490a5e50121b6d1d11e790d2606881292a22090c110851d187e20ac1ed929327f50d164f389dd0e3227520e9c92712562494766892e83a3466c0a741cf83a2073c69641819396074c4c040d181a21494295839e81a3034427b81810a4e007ca7e800705973cac81a42bf9e56102c81b40d1859621cc47083210cd2007c0c0852701a213c464282bf1dc6164c0be858f0a920284003845f0bed0afe00f82bf0a4e21cc28b951501a20e3c0038f2b056a278c4ea89eb13ce167c304932713490cfe00389be8597060400f85170a4e0b2c1a2833f105608841188243048219a419083db274a053c79e8339871e0ce4795833d8dd226fa19ccc3f252629fa165c1810a4e145c00f838f023e13b42789515067257342c9817d0b1e443c2ca8549000e3cac16592c70486527c85d833d0e3609d2165c007190a186c8618597059626fa19cc1810a4e145c00f8007071e545479582b506d9060600f8181015e13dc0a9d1fb02a602e40fd85790672481c43d92ad111d0ce6401854f0ffd06060c0887311c20c7cb288131047619a43318767167e007c1c7832101a213c419c851b029e17cc1a488a7079e59bc2bb83d913521c3c83a9067085e3a421ecc8730262034427883390a36238400f81fb0642053c29e434991c208ec33486630ece2cfc262433991c20c7c11d8539190a1c0c20c86f08303007c0c0800706720cfc33190fb28090ce634d8241014e13c434d8231048212b48528181003e07ec19c940b0c861c741a4853921f61a0c32f8f5f0cb65b841ec80bf0dee117a1a4c38f000e146c38882b512d90ce634d8339046209042568029214a007c0c08007069213dc139826f0c964c2c26887af267616821a4c4f1067200a4118801f071e07ec37285f3114e0f3c1e9966f0cd6140c2bb87af084602fc1358711056a26a4779834925e91c4629e870e8dcb57ec0a7469b83020cf433190fb073f007c2844181830213dcb7087110462090425680e304e60104852801f071e07ec1cf85090a361bdc39190348a13001ca02439f816a001c19c84f1073e1ebc2848423071e40d4453935e8a13146c28486e4873f0e3c3cd903483031c441188241095a00a4852801f03f61cc41cf8e55014e060492793a51e790e7e00f8711048608c412087310f420e7c34d94be8f5f1a0c58847a189e21c4419c801f0462090439885f3095a0e3c0fd839f0a361e6c15a91f707aa229cb3791d313523a44833842b20d91e6e51b85530aae0f54b3794cf1e0d0e7e0fd853d073d1cc6256871d8052052a1cfc70f000e278c496891513ce27ac4e589810c12074c1cf4711867a0c7c96f9709068a04c439884f70cd2198cb17920b063e1c44059871c8e230104904801f071e038407186692b5a52f437b87110c6610dc8194731867a0c7c96f9709068a007c8af87310be70e3c0fd935f056a17ca398c345067a007c8af831f0262482426287310e051e3605f96a28e6313c41c781fb114e0f3c20b84192cde1d3c29e870f13521cc23b3c4f7008203843aec0b3028d1cc6340907483031c3c1c781fb03023a8c0eb4723946e39f4783471d84d657a2388cbe329451c0e3c695e88de31314453464fa8de085413e416f8816417a00fc01f02dd17de23685b5950e154c6d0436d922a15644d242f58c9e2d120e0c1c11f5905be0b7852501250b2e381846d0272364a0b7c16f01260db419f88110cd25b74279416f86da024c165816f061a48d48bb807b24ce1d9a0b7c12f02dd0776b3a83b082df024c29584ed023e0b2c0b785b503ba090c1b682f52dc21bdc1bd9405155e4fe49a88dfe85eb08840a68363049e09b41d886f1155e4fe49fd82f507310b2e1b6809310220b2c18693cf0e220db41659235061a07744088339048208c404990a50bed1c4618083f51726464cb7184628bef07e42ea8c8300f63d7a165c5f705951bdea498548859705bc16580930a561a3c08f836d10220774118970906723c641ebd66b07ae59ba378d1ff28fa1fb2165d2d302de0b2c01186f086630cc44f346f186da1bc41d896e1086a1b92378d1ff28fa1b963f694268c9f102c3d442cb81260cac16546158e624eba2fbc32b012516261d780988ac3032c01a91a885970774408823104820db416584ac8a7b3a1c7e2815b1ef514062b08e110abe37b2246c5611c450b2e0ee80930a3214ac408963106720b2c20783d30d1e19aa165c3eb04da0c2c139844d05961a3c327966f1e310b2e2f58495099507761b691b121ae0c7c0ee830d14da1c8c13b422d9ba638ac70c855f1bf10776049832b0126435c331822d06da0d14333831f2362077403d87b70dca09dca4086f6845b024c19590d70cc62074103c2e702e107762fb827f23620bf43d790d7063e0c84408809306da5c24b6e840f089a3ee424a92a682e350dc557940528ae4fe20b7c5190125051e3f782b0812708b404984f506da05bc0b883472362566cad8831d0d1a09cc13790cb0762051c1b4837b008201fca0581492b5608c405780b50eba4a041458b4b238e47dc981848d03ba140480a8fff2122409c165820683bb0774ac284290ee210048ac9019200640a49418efa83bb3fec83f81dd2109123684c90012126)) (q (ReplayFast.packedGroup 6 0x428c5f1840104e23a521e2d3f92c6650da18fcef5001219ac871831e86eb136cb358375274639621bad1fb2cd6493c871928086e71ff49fd43418c1e52ac582433d867a0cfe34992950fa21e9c9348cdc867b194c3fe433b8c1e52aa19cc4db025e396219bccd1281e31e2195d4cf1a3d073e0e7832b03b22ac2142d30b05090cd692b922b2ab2144c939432b9302073c530429b8a4a501210cca4b0ab2329a0e8c0bf04d5067e2488f32831312842be41819ed209e20a9c09102b23922091c181122903d609195f481a34a7432d8646814f280c2a98b3a801f003c0688375003e14a42978508801f029c07a800f0486227c3338340801f062414d8449001e062429580d101ea1464347801f06ea149414d83eb02a65b7477a83410cd608c42d8418981a21a8c35080a7001e0a6c0e8837306ea4b6c07a801f071e08647cf8e5708fa05e419a928102fa06243428527029e07ec72a87111d4623fa0c4c29b01a21a8c35080a7001e08647cf81d11cae05e423e83352502067c0c442198486015c10c4321800e3caa18fd28106810afe9df954901490a6e05380f5053643ec33084f2813f4a64139809e853703d400f80d1071e0dd41e68007011602240578f2b105a02c475140f589e203d210cd4152a9201fc0bc41eb92c205e207ac0d10676029c00786a10d4604c407a85250a4e145c34795492bd201fc0bc84ed042d03d60688375003e03d4295850881eb007c00380d10d42029c351833b2a920dd40fd8131023e526c19b800f071e57a403f8179005603d428d814f084217cc388881a81eb08641c78c851e5614e4281881a801f003c29280f482c7011c03f409f89861942007c01f01a21a8447280a7000e3cac1c786a301ea003c27881d10a2e0dcc35088e506ea1a8c04f8243066a187c64286230a2e007c27592152b2212b423b409f8a2e007c7b88123068219a4190814f1e7a1ba419f400f81ea007c06886a111ca029c0038f2b071e003c28b8c85013e0f3418f8025015e058ca2992991035027e00f86a111ca003c642851706e6001c1ba86a3066e0cec09895152a9257a403f809f042a0a6c19584ed03d648da14dc92d13aa26941f0829a83a3011c22393d300fd03d60e880d0814f029c29581890a4a029e07a8527014e0afa198c66b033f145c34740a781ea034435184f7014e458464240a7814e090411880d10676007c07a84f7033e1a84294800906623afc94c826f088e166490591628663007c068837501ea13dc0cf80a7067608c412182411dea0cc400495f5003e034407a84f7033e029c19d82310486090429480090a2e11f4068833b048208c400483db048608841ba801f029e0ce2198c1230011067e003888c814f034435180f509ee0dd4350801f014e067c198804709e2145c1a08669064214a479e927f088e0f1403f4331800e3cac1c7837509e2145c1a085290cd20c8479e814f0679067e7b884f10245029e06880f509ee0dd4350801f0a2e067c18f8131025259bc053807f2196140218fcf530681029e28b80071e560dcc1c78375026204a4a8a966f014e1294195831e814f001c05385f6833f03d428b80d1003e13dc0038f2b06e60e3c1ba808f218614a40cf8331079b3bd427943318a2e05443ba80071e560e3c098940b00fe482c8b280e10c66135a0cfc5170c361294247831f0656559c0a791c5020600a40cf432b8b260ad218fc33113c508ee363925b0b161fb20f5d5912bd103d600f80d106ea03d4af041d1803e001c1ba86a111ca50120c4c01f01a20dd42844123a886522475e40f5946e4ffc9fc8557281d0346068832b01e9046e8fb90c7298103d609180d101ea0f34121823b03d606240e8801f0a4e0e3c0038f2b025e2154ab2859681eb048c08d93eb063e21cc5b240059e9e3dbc7d180f50009046e08d82bf87fe007c003838f057d1406a0583c4879b17c4068429ba0223fa414d8ef082370344a6680d102360c7c6b1831f0cd23ee480e82e1272e4db42a383cc89ef1ac4472411ba2fa046a1e6c0d110e60c8400c8500863f04bc06841898a2e048e068801f024616b20b1c08f011a0e3c4798f2b0311048e18f801f01a2058c27b8123000e3cac1c78855078e0f342d084d189a241ea2d0cfb90bce498c3d744d1aa7a33ba1e5c59d0ba21e942dc434baa3e4aa20b1c0d10696058a18fc32b01a1058e068816301a2048c00f84d10b420f342f683cb003200a409785f110e652cc30186a50d76146c297831f1fb646d42ef926d01663d7a2f6c01f26ca3ee49da86bb11c252fa269c66909a5134626880d08247034400f81230b5b046c90e947a82470344091834b878e2152091c0d102460d2c27bd0fb0cc653321a5c1230a5e0344195812327d6007c27b80d110aa5c2c23e812f0696146c43991b7063e06bc90585de8b432154068456b816602d4316431faa3e060c9548546824703442b585ad0a5a498c7a1831f02465b3c42a8f9f0a3a43bc31e92770b4209f40ba82e104d6188ca5245ad803e1aec068856b1e865b3ca5f45a1a36a05cc0d742d785ae0c4a2b5c01f01a251ec08d856b0b42034400f812f10aa4c2c2ef8cf48b4303442d6832b003e03440038f2b071e1ebc09785f10bda562413785978dd225b2280c183236d13de068808f023613461e48854895f32dca968c74891b140424644ad8bd6) (ReplayFast.packedGroup 6 0x154472a89c08a03213c6e142978396001c1b881f101ba03140a5800706e207c435c912f0a5219d434987cf0f221f4439e90eb0216566428b81a9236a49dc14b8d9d1342437c6c742978aa239544dd414b8d72003c5bc912f1781031600785030cea1a4c3e881cb000e14a406e8bc903e20dc439e90eb018a042cacc8517035246d493b8e5481bb072c00386750d261f5c365879d0fa21cf4289850903960c64294800702961ae428b81f106e20e5c2818675030a003c5bc912f15be2ed44a28bc30a4a04e428091ab09560074306863b17c20b9ca4f870b1ec63e5490c87df052e037476d45138396001c39e8503001e2dec284d41701b7136c27980db2b31140e0e5873b06e2001a1a7c34f026a394a280cba109ff44bc5d244f7a66a006a26bc0e1057512b627f8eec88a7180415d437d974a12ac5da429fa75a0fb20e5c007053e18049aa914f06061fd40e58e36853f001c725829f155e0a7c0078f0306fa43e49c4869286fb1f5c365837d1506290454493570c1242021bec7cf21561f443d9873d0d224fd41be93f92d7605c4a1b85572772297c14b8b2088370444a09429f801e0a7c20d8bb3185e2a1408a85291345106e14f855914910a7e292800f053e145c9c58c3f0fa21f5c3e786cb21560f7429487b30e7a527c96d800f083611442568453151112b6a2b8a5f05ce0a045f18afc88a75ae45da92bf134d11465bc8a83185a4afc4d0441ba93e4b6c1ed800f08361564b1d89f51a9a288c50694570a02297a20dd1ab095618143bd863b07f60b9c2f5821517c60cd21eed38b0f9e42ac228841b07ba114c5448bcd14f5114e2a9852908a511469c587d70d96154453285591542567c553429f8a4a003c256851729e61f5c365829f09ae0f6c927810b08a21004238863488a3523400791ab09ee156422844f796f2479c413429f8a2e53cc3e790ab0fae1b2c3e887b30e7a13dc14f840118262e5c31b93b92c7627d414b8a5e89ef13dc541429fa9e61f3c85587d70d961f443d9873d053e36f46158b23175e515ca168a5e853f181ca42829f0c6e2e9c58e8c230a030a5c8b944f796f230b495f85291341135ea7987d70d961de43e887b3291a12be2ac84af1a9a044453744afa35612ac2288431157a100c54944ada91a145c1bfca65095a106c1bf949107b912b62ac855123562a7c3038aa0891f12c46b784ab1b5d114e6128ba9022a26621ebc4af26be100c5fa43cd80462c82198c4eb06610f266528ccd1966337c84f8c92878b0f648a380b305250dd65958d111b7a3e846e1434398e62bf48cf94aa86731ae4352433595fa15644f8428981364dd20b5c7e5024d05a63398ed88263329c2298cc282533e2470f4127a18a47e2011c5570aaa27da00fd00d1e723dec7fa8e870dfe40d2007c1270a3604a40938689003e003c18e826706ca008c8958129063a099c9e68149026229aa011c129024e003c011923d111a2d2a093c129024e239434186a1001e0c7413393cd220a03dc0b59526824f04a400f828902d2003c18e868b04ce0d94895839105c60cd4093821d2d510cd618e93cd063f0534a9f84e90ded05a6094801f063e05a4007431f85123c241a182898a52003c094868b063a099c9e693b52b6e549c8ab85af0042005419c4243809a1cca0f0d04b208207844534129825249c40074231815e01fa100c4ab040104a6094852b0461090672c94a924b61522118c2890253003c0948687031e0c741ba800f07924412094c129001e1a340c7831d23f60dd4118800e825309040c7800f063a04a492683c48483063c007831d00460cd4120853909e2136c92d85490b16229c53a4241831e136c007923d09e6090c07a4231863a48f4118824304820c7a1e4c6a127850f1629684db01ea493a1bac3d707d90d0e0119426868316d42ac9612867f4c6473343398a4a4bfa14dc4f31cae1f942d842898536008e01195ab001d0a1634087688047008c00796930d4642e40118243001e13c491e411f8df23c8a011c023023d08ee1878284823f003c11d851709b21a34938831d27f24feca1b866f252a088491e811f02fa19ac9978f188477003c9388341047608841208525078a113c19c8a7f2cde0a2219ccee50d261f443d3929506e908ee00f800f1dca0d0434987d70f3a1f443d39271047648f48f6833f078a113c19c8a7f06860dd21e2cee50d261f443d987a705de0dd42cf85f5078a4ec4647950323390f16b1d950319510dd66a68ca30ab239d455e43419dca1a4c3e887b324e24fe4a1b8341044248f478c966f089e4ec45554341a7f64a54a1b433f8d6a1a8c90f84bf0a665a3219ec53d135108ee011800f04760cfc1109271067a29fa19fc23b046208840079271003e0c741ba866d0d261f5c365833f19b631ec669834119ad0a2692784db27f614943bf847d06d908ee0079271003e08ec34882891052294407782ed0a2e05c2144c6911dca1a4c3eb882914a203bc3ce86cb05da428c0b8852514ca0d0c255841a8477003c91e8129026249c418e801f2cde113c1f683d50cda1a4c3e887d70f661e743658289047636dc6d88341276238b2144c68d0cda0ffc9ff88eb0a4a0a249b1906084770fb4b3783c927320f1455785250476229c53943c587da00ac148966f07924e6489f844f078a149411d95e9079a229c4fa43cda956))) (q (q (ReplayFast.packedGroup 6 0x2aec5ee92bf18b90b4e3f692fb1d790a5e186967285031e545b880c081eb136c292829f01ea04aa052d2db0d7e572c89f80a5249e0f22130c60f1191096e7508559143905a63538168841727b42ac8ad281c30a5c19a40c59ed60f52048c0ad0fea0314056809101c105c68fd84db29b50386a4e916f04ce517c13d80e105ad04469d284e6815b05c41f881110a6602b20e5c3ef07ee47ec87f8319245a59aa0b8c111015a0244348801b0d76250c0889581001e02b40b881110d220314048853906321a4400d8d2506a248b426d86990f9e42ac3eb86cb0fa21ecc39e92f105a20c54927810b065e2f545c48b7f07060cea0b8c691012202b4088801b0d76250c0888d252b02044405680c5024a560c18c8351005a43fc2be80bf051e140a088c525015a072c088860106ee07941a783db0a2e3b9434a87d10fae1f3c3d987790f3a1b2c3c8826102e2096c140836b04150a066f98d7f1c6a54a46e1425b9dca1a543eb879d0f9e1e440b88ee50d2a1f3c85587d70d9602b41bb860104b64c8ca2b860905ce0acc1408b170caa2324650425b8d2a1f3c3c887d70d960d4a0b8cee504b605c4a7f4261815a0444300837703ca0d3c1fb8319245a27ea088c0ad039602442bf81850a2e3b9434a87d10fae1ecc3ce86cb05d209841ba8ee50d2a1f3c3c887d70d961e743e887b306a64d5c304863509020444650959f0ca9044608885a3208e17441e1853f05a50ba677286950f9e42ac3eb86cb0fa21ecc26d82e906860e0c674811107190e0e1c182a52b3e323a1c1cc7f1922104c58442e99dca1a543e790ab0fa21ecc17443758a020dd41b5c1112d010d4e6b385ad119215448df42e999da33941528cde84c3540412d85511ad2374470793d11c25096e6c88dc71b7e353c9e88dba839702b434884f682e332cc66f8c932a6e33020a5cba70ab22842076c049078902b6048869104b61a643eb86cb01da02b41f8814b286e2abc9ff93f902e24d5c30482ed0c6a16043e48b20829703b412d86990fa21ecc3eb86cb286e106c55740ad81da024412d86990fae1b2c3ce814b015a091c557943706a62aaa056c6910d321f3c85587d70d9613d41238aaf27fe50dc9fc817103962aac13082e926ce182c178838326d622cc056414b81da096c34c87d70d96091c9fc8aaf2b3e50da076c52504b61a643eb879d0a2e052c0768dc71b86082e6ca8dbd003a354a076c14b018a145c772809104b61a643e887b30f9e42ac3eb86cb0f3a0d1c076820b19421aa489193b08417342c45d8db91b1e35346df945908064dc49b3860f0c2612d425390830bae4a8c105836a8297145c772825b0d321f443d987d70d9612bca23855902962b0472e8aca895f145c772825b0d321f443d987d70d961e743bc85590b6a12bc23894a70c6a182455e45b5958629cc54a93d1157d096e12d800f012206dc80d45ad9b723674a9b8d8e86772b4c5d9833b175d0e361c68d3a840f07a41dd4091840e02441f885250a67171c692813486ff136c92791ff0ded04d6332813509e5081e04892a5040e0dec2998091001e0fc42d6812b06bd081e04893350a661a44103837e8b5b14b404845a1a1a257c414980270f9914ce292809086ff09fc79a913a85a30fdc1f783e281230244181869105a214cc04880c506160bf41bf95808b2f0054096962886ff0c641a8913d27d214e41a891fb06fd15f628e81252b06144a299c2d101221e54976830b05fa0cd4ac780c116e20a5e0c1967b052d0cd60f883712b850b46048830301220b447598e6f0669144e2bd965687931ae42cc851729c9072e557943726a24fe2095c29f249d0246062916f0d2202441b884f70396180415982bb05020234868834f07b63d7413a80410a3a049445581e90352558401381831dca1a4c3e790ab0fae1de43e8812b0791142686889fb046e0ce6ab0895a8397024434880c51eba0ce434f8d250396172433285a909e650ac096811d07c5072e0e583ef07ee43fc13f91b500fe02cc0f6828f1fb60474016850384be51e21ccd2f10a71072e1b8812503d206bc8da81ca8673024434880c51eba0dc41d983bb2bb20dec1c581e91a4a0ce41af831909b60d44a15837f8c2a48b4977435f9bfe50949ae839886730fdc1af409181221804148c36f2741024680d85171dca392c04880ed86fe20a2048c00f06720a7c92792db09b6024479e8027066a0a445f14091801e031419c829f249e0fdc2819583038e483496d86b9068e5224789845d0b32031c05f847b02fa0e9485e828f01da0cd40488fe111a61be40a9864c8a0713bc1afc07f04fd0ce672585290a3a3b9434987d70f9e1e7436590ab155e50dc12393f91e0618241a98d8d27b2369a14bc1f128fe589a0e5c27506be05d20a5cac1159629dc54c8a890956100c3bd40bd86ee0c0c05e40c5818a5b640628691039613dc00381f10d720dc45fc8bf7225e2ff2095c7b31eda48cc52f81cd052d031606295810396031433a800f0256493c08587f7027504ae003812b07e2052c19c8555194648cca288f6c867319d434a87d70d96052c6688f6d2b46332a14bcc9d24a233220a5d6cb199903765da84131749031606281cb06ee180419c8006818b0a5c33a81cb000e0dc40f880dd018a052c29486930fa21cf4875810b2b32145c0d491b524ee140c72a89a68a07) (ReplayFast.packedGroup 6 0x99c99d95e921fe0b7caa1422f84be08bc13b4375ab8209ecb3495e88603550cb0d928085bf05249e6428184ce1a2c9b44253811a340a02ac09d047a01dc1f9812d00a9081e013832304be549a0e6c4f103c10186007806083831adcaef41bd8f0253da08bd1310769036e06d81c11e95036e0dc81bd1ef102a61b8820680c30184654855501b63344030c397022e0a540308253015207341404253872e045c14a90f90fae1b2c14080610f9e42ac2aa8843108a094c5bc406180c232942aa828181b6327403080db199a332c87c87d70d961f443d9866f262902a687c87cf21561f5c36587d10f6619bca2b929524425724112825301521ca208bc0db0502045ca76855515f90a065b994ed1605036e06d83031eba087a06dc0610b66180c10f86b92169031626d828080c3087c35b95df043e01844088301061a0dc435b869106fe036c1ba83b706f60fd485687e30c0a1574923864b25c6563c28c83951fbe0b7c08e818323ea144c915868f01890dfe5eb94ed161d0dd603080db0cde04ec7228b09160642bc2a7851907b60dfc58040db8b66018450090f90fa21e9c09d8e451612540c57e4061843e1adcaef80db043e1494186870b0f2a51b418080e1072a145c03082df187e1a4c3e8926106e9036e10f830d0e160dec292879528da1adc2d987e30aba0c041fa95df01c20e5406d922b00c20b7c096845d04f200ac12643758f4e1cf495a8c6927722de21a1d06f0b9e3fe2171c59d2851087e0078227043e046411082e30fa21e9c184d2b516f10b8e8538b56857f45ccb5d429789e60a0e02791c90265096e72b9466843f156410f8227844e046210fca1d0cde046411090f921621f442cf87a70e7a2de451885bd27020f6c1f0810b14e2493c29293e68233046404882ee83e7024408c8f9282d32eec9a68bd081db03b43994119801e406c0b48ca902d228ec2a98ca30232326a0b4c00f02d1063e18d81de82d31564526818f2036291c08cd0070a520a7a07ad24f197103be00793f48047008c04893fb00464fe40778023072e43e43e887d70f9e1b2c85580f51e062abc08c829502d2155c40c881704a650e20b4c29500462abc87c87cf21561f5c3658397116222cc129943682333c2c3d381690aae0a0c08c89f682d31e9c5908d9702334bac08c921081eb03bc0118f030ff643e43e887a7004603d4b5d814b02d2155c4fb94c3150105a659094c31b4d03d69e483cc81df003c9fa80238a5203bc01191b1012203d453f40ef81de14940b440ef83e603bca768b2b0ab22812077c0232362024407a80ee8417183ca1441f38122008c8d880f504b105a635c836f060639e4277827f0606453c03f82b1002e55820a5c30d22dd008e2948022822b003c12c402381220bbc011809103e6052c08a829506de07cc28b8525140230fc34a87d10e7a003c35c83dd02d25ae4875810b249e0f6c857821e82d31a540b487d90d9a1f3c85587d70d961f443d9873d001e0e5c228912f2442094c0e2946b0ff105a634a87cf0f221d143eb86cb0fa21e9c2ac959f25ce46ac4078a311526195c32c90e9027205a208ac09129da145c61f81150d2a1f443e787a70e7a1e4412d85250416280212dc92115ce4afc4fb420b8ab24b9c8d588f913de27e432b865902724ef40b4c6a709f9045657b8a05022a24ba0a5c091004607cc007839702960a545bc92ab107a149434990af14021f5c3e783e10d9642ac42182531769052e048802303e6149400785170296082c0488a0116da4aac34a87d10f4e156412d91ab25ce23ec50386570cb24ef409c816883e70a5c6f586930fa21e9c39e82bf25d20b8c29281f285c7268c61792bf15090afe4f08ac3257e319214bc00f2da107ce1f08a0081df43e43e880ef1d420962030c07f2a9e010c9274023861a008c2ff836f06123ad4b7780411789008e030830d0046029407790b317c50186186829700471fec011830d0d720d0c73081f30d46204437e957704fe408c15f82771fca3bb48d0837b05c6181403085e3053a3dec856852320ba449c825436b804a1852141c283090d0ba628e82e886a71ae4b45435180b61e7a033c11d00cd0d3e157955e8677003c8e1433588925592174c52f2d290b768fd8d6a810706e404142d3864652ba011c09105ba008c169838305d2003c19d42d3801e0dd2011c2dd069e0244011838305a60ba69fd948d0d261f443d3836b06a50b4e1c18605027e42b42ae837b05a64f3a011c2dd01224fec16e93f905ba5234007833500450b7604882dd0a4a003c53f948d0d261f443d3835108350b762928529291a1a4c3e8873d069e1814186800f01220e3417483c5027e157416e438da91a1a4c3e887a7001e0e3420dc41b1d420d4a20dcbb517c239d45d2438d8122003c1a7838d078b181409f855d291a1a4428b87ed24561a3c97c966b062a0414105910d0216493c72b8326871b0d3c302813f0aba0c3416ec0a524560b745f1438380fa118a1b5d48d0d261f44007836a86eb0e0c1ba80ee86a72d1c1a98b1a8707523434987d10e7a0d441744375a91a1a4c3e8836b9d424fd2011c69300461f44520892315ae407c576434f869e406a1a9ce7516550d460778a7f1c8a09621a7c34f061a0a5e14b80a501de447c5f1434f8a520d0e007809101e90cee9fd80ef066b39149fa42e993ae)) (q (ReplayFast.packedGroup 6 0x9b49a08072802b005413e41699dca1a543e8873d0f4e0dec31e8333256a05a49fb4109a6c2032206dc66108a9015624693d50b69005600a91a106ba0d5412f8033072e0154281810902de06141b8812d023a00b408d84f107aa09fc22683dd23a644dc915819b01b60cf42f8417fa9da2f5a0b7c10902db496c2288f188213005401980550a06181c8d0835d06aa0dec9a0810906e206a4ac78fdf09e609fc21e820d23fa15dc00041099caa0e5c078966b0b3609fc1108373068903c60bf861e80ab005412f837b268201548ff845101e21fec1af810387fe15dc116816e81e30f7413f4055802a0e941ae835504be00cc078810300aa4294004866b07d616c2081c25f04fe58e42cb40f1a19a07e4a6080e704fe113427583eb024d005600a827c80eb412c82e8f7b1e8a13e46584015806601d41b782631e6a0ec400a80f10342168415b40f1a19a4eb417b842522f1005603a83b1002a4b5413f823d09e60fac21e954321fe042484480f123fa15dc07540f1a8fa03ae81a90231d0e412c82e8eed1ef63ce416084890386587203ac01525aa097c2e8827e80e70464a024015aa7e0ec40a681030dee00540b3825f072e09fc126836f1e3206140d682a700bb0d1c81a900d1e7203c47d740338066099c03a805d061601fc00a8019029a43240d3405d80ea00cc326805d04ce03ac9e68f991eba53d4192807301c612bc87f813306d903ae35c8f110d16081c0a68015049a45ba03ac16d00661a2c32686b900ba3c4403a826701d60e8c8d781cd2192074c2e9859883a712848dc41cd829a040c8ab95f681d71ae4788868b040e099c1dd8f5d04ea09349028015009e05348c68e5508b623fa02ec03304ce05b432681f5074e53d2019c16d0c9a1ae41a381cd1e2201740208033061609cc03f8fc51dda005c00a80430516053479c8e6f0dbe3dea019c05d00661ae41c58503077603ac24b80e30df903aea7a8ff5204602d42b580e30846418482c88a122a10176019834704fa46bc23d8ff504f63a1c7e2805d0546032c8068085234a0b148b386eb036606c47bd953f1f5d00ce35c8f1107160e5c8d0821500660104138826f0a0603acaa4849681d73bb47e2900d075a408c7bd8fe5057a016c0d987bc806746842bf80eb072e09b47e28e871ef614f47f280cb006606cc0f140eb8d723c4410a91a104be0e2c1bd85031eba074c24b84c3014a03aa0e9c27f0a7a08849028f8903a50736326816d03ea0e9ca7a816d0c9a07d40e680411d7e01fc0238019084246841d3858f0b260a068118fe51dda0a7470f41cd82da46841ae8355074e19349a0858f0b2656fc13f905d08ee3dec825822109f22e646ac936f1abd05b6326816d05020ec417e830d0d720ed473c964f1f8a0eb40e6929904e21c541ba41cda06a0bf41cb8347039a0d8c13d8ff52a7e43647d7838720190eb623d84230c5a412c2459060839b085480682c7010a3a1c1368fe50066032c0da86630dce1c0432d815d039a3ce20b6c64d2c9e163c2c9816d05020eb20b6d0cb00fe42f400a816c875b193435c8e790caa46bc1d6847b206a41740e186630d030d8c13d8675a3360532331ce8700b24164067821504da40347f28085058e55cc01986d722da55d48258657a9f213ea32ac64d0d7239e491c964f072e40d481194f504fe417482c8e870582033410a804b0386120402c900d1f12021488d464da68214e231eccd519ba33947668ce88c6715dc1ff84010ade417a2f8ce85207e3f0c90385f08c3f15dc72a89a91d0a3f0c7d691491e6d138e27194b70a2a12642bc461b886e12ac364446788ce044230ac3f1026a170a0c3c1871f36061c7628f1489ab13541da461386de0e9c06cc0d927551836aa182b0899f180411f8e3721a258da24bc0c1097a133c9ad43c989860f220b6c16d25aa13ca1e8d273092e10841e885468c171ac49e14523897a397c06042198d724f0c10c407d8bfa181c29186b7061a01f472f805e8c0f1adc186838b00bd148e9e783710a4517de345884104ce169c72d407584ce1a2c186814b00ea499ca7a820700e609322fac68b0bea3c82025c04b27b917d6133969e8be7169ca2f82672b26127c2f982fd0c5517ce13385a70d16517c99e9593093e45bcb4783c70b8605dc79a45f1806a46022f6d6870269179e343869d0d3e4b847b885a704ce1dcc99e83c72d1d175e343851b040e121c2e8c24d28ce4fb22e7c6870a3658e41038597849a48142cb45b59bae382a1e6c68b079916b675286f9053a3c9a2c0d3ad1ac515f68ab95948aa7099c1b1951d2ada39ca299d3ad0841148e1868281279e0ec42ea90cd0c5e55da289c3d508c1140e34f86a307751406917833b04ed018e096806309e513f6a8e948a896b05dc250849b0a8e544c0a68f98895f07d41e444a7825a4fc4927804704fd031635c8f5d2bb60bf406280e0890f1a1c22ac6650cd256da10ec2670d16005403b83f32a4e09ec33493ec80eb0c34007868b0ff6099c0a59267043a01d422a42d78ad60b5a22ac24d0e4e00ac0d3439f873e389c22a8d8087b3086c1ec445189b61bda20dd24f0a720fcc1f584492c2200b21eec04f04990f369e680f72a4d0f1613d827f04c60c4c85d8d12871b1d94839438384a60dbc15982bb013a0104852844909e60684ab083b086ff023404482b685bf) (ReplayFast.packedGroup 6 0x1562eb80748067009c0008539090e01bc9e381fb00e601542788577098a00cc453856f22ae481a03ec687040e0f7403ac27522f613f2039c687063e0d8c1b492092206152202ac027000214e402a806f884602fc1c884fc80ab4f1c037400180024f1c29c4001800214e4343869d0d3e1a8403e8267098a098c12f802700aa01cc27884fb0c660c7c1e883ff052610041c88e89201e41347be905b206e410c01a80cf010a0b1c23f81bf0dcd01ce0c282670a721a1c34e86a1098a098c12f959501060f44927847708fa0e4403984a70222119ca5e840103fe3a2481290371eb23cea039c6a12b2a57549844055898a009c02a84f100e50156262807507a2015203ac4c500ea195c0374099914e18ca041c4c50aee00cc74193290ade10dc30d848e80df07ec2628577006601bc2b78e851e6e05747e1407d84e209bc172407583f615dc7e2856f1d0a3cdc0ae898680df15dc0fd91291cd654d484780c9135225d476e400184ce14e4343826304be009c262869d0d420004138826f008201bc02590cb025a13c40d5807f2a7e02d4a5e8423050101be29c868700de4eb4869804321fe0d9c8e6807e80df14e434384c500de493c27985770cd256fc453856f20b901be29c868729f2011c23e83f900fe4e943f294bd0ad60d64af880748003099c29c86870d3a1a84262826304be01bc03e83dd04fe42ec189857d016a52f4211800080fb1a1c34e86a10b9e0f12037c4c500de4eb4a0c807389f6091a037c267098a01bc92784fb0c6501be26294f900ab11dc123404baa723f6a019c577098a0a144d49056804f008c01380330a4a109c1cb834707e217dc3e4807d07fe00dc02a80ad1fea418480691a522ce44e439b86d3009609cc8118d1508964162025c27d1d0e1bec8f08eec806f083c3a64033804e008c32680330d7217f4725830d013e09f2019c64d004600cc2f980ad0096010494c8ebf1dda02d4071856b1f8a108c8308037114e1002025c0270066008c32684cf0be602b47fa8245068e09f474382a3201a469489c86d3018a029477686fb00964d6429981e08097170401b91f31f89009e011825f04ce009c137804b00ee02b49a0852507e24cd4852800929c6040c07c9532809709bc1388267015a19347ae8218804f008c013804b2e02109c133825f0b660e5c29283f10c9e01540568e87201a410413680352046033403786d50db61d8c39c83e905e60ef40798eec80ab4d04802404b80464d0429c84cf018a008c9a08267006614e42678215004e098c056826d009611ec1d680c10bfa490c26186fc80973a1c02c900d072e0d1c811915724b6033415e8f7b1f5e06e40418073221e14f2019c0230c9a133c06282190c99009e011802704ce097c1f8804b006602b2025c3f1249e1494133934100960c34081404b84be09fc019c2450011009e133825f00461934ac18421099e009c056824504da429400490ff22960d841ae83b10b1e3d7492f80ea804f008c32684cf018a008c133825f268200cc013835506ba09fc122914b001100ce18683ff08164182013c0230c9a133c10a82672b06108435c934107623ce413f804b0b26494c23b8ac907fe2c6473287a8804700542928032802b00cc00a8077004e536413390ff079a008a013c033002a008c0138303061a09c402a81d306c50156a9f816721a646d404c4027806600549a0807b0046009c0ee837b0716030413b805506e2029c35b92352bbe5b5c8da91ff2446181425084511b5a41747c490ad1669029e019801500f6008c02a811d004e09dc0ee915721920e2c0608397014e0a541179543081a112cab083ff00ce126422c81831fea41748118f7b0e2641643cc8350814f01540138033002a4d0406d82770442008c0ee838b06f6042c28092230cda029c22884b5033605a417a40a78aee36b434a810920b901ce81185431f121bb47764055804e00cc00a934104ee0884011925b08a215dca13805520b9009e019801500f6008c03b825f04c609bc852802706aa0d748d080c100e60dc408e8449005a046c22583d521a2031c0538383028e028428140c7a46a5b5c05084a10501029e0c2810b26820e5c1ff91b5018e029c2058169201a408c7a29120814f40948078eef1fce0af43ef407380f603049a090cd24b6140c22882910eea447c08c80a6804f09bc12f8f350762059c0138449070606540d0844b0886114410a85770251009e48383b0804701dcb29825f01b6591200ac033002a1a2c1339267040e0c0c13d821d049900560398015061a0c0c06d802700460ea40b686032169008e185830306c654fc0b3831f01ee008c1b8812d29bd008e9a094270266013c011402786160c0c013837103c60e9c340402786060e5c0a683a3074e09ec33a80f108a205f401385d0829b0c0c1b1814d09e6009ca33827a80e701cc00a826d04be0c341818033042a05bc0e681d38c0657b20e6c12d09e2047401682fd061646bc8ab840d0e0a019c8a2844c82df0c2c1819341288246bc92d96770046029e2bb822d0c42029a039c01504da0c2c181934102de0e8c1d381e300e505be00a8303042a09b418680332682109c0b791af03a611ec0e641e3835206bcac794fa839b0b9c0e641d388a205ec20d41cd8aee36b481a8e8720ba40347f28f39038610dc04282c7007a55d47f8416f802a)))) (q (q (q (ReplayFast.packedGroup 6 0x17f42c98651258e09b418682a305ce46142c78005038a061488c81a303320e4400d895b0a3e0b4cadb866d01ca4dec02e41318d6a17f42c98651061a0014003917f059504a62c9858f1d6e023c044808b20ba41648298faf0252150445740e5a0a604c467340058b2614d42fe821d0b8642f42c785310d6a19440729185276e14840fc945d06a646f49e188e502a221441c980d103ee126c23b818503324d7c002421d8d6a47ba0fcc5270a5207e210cc6770cfa37e2106c5a90b9107e60fc820d01ca07dc292801a841b0c340fcc6b503eb526c929844704fd078e062811883bb409c7ff8f911faa41bc9018e9883b754fcab8850483a742bc5bc41cd8c124c6a0dfc6650b7e13ca0ddc02b003209320dcc52d05d106c6afe845282ef1abc4724175801e04ca01dd585007611cc1c6416d801e009c0a8414f80920684368809321a903ee07d90f682871824840932282830ffc830413d8efa1e22090c6150035047e2f685c6818719e4304944c8157149c2624097801e2de2038c493018101b60aa842700da00cca7c84210cb600a40a7875080db05540a140658ce2207c888405982a616b408f402f802e04f2006c02f061a0c2c006842700b2229c18185df27d10166249805924721332006c30b061a003424980592472132a02cd1b30f2a05b2006c00d209600be24e92af235d0036017800d05fa0c341e193971d0e09c41398fe51fea01b4830402f82ee414a006c17703d205540c2830b05fa0e5c034802f039a01c436c871700ca076c0da81b1012e3ea4817808b0c8a42fc24e90550a164114006805906b63fba04bc15503d2073403886d90e2e0e5c0c28065015615fc0ed81b50da61d8489c876f005e0c0c04b840709ea15dc29d85550909025e2bf80690a1601641a3857b093a40b41ad911f1fda4694804406583d23f1202cd1db0b4900be03481e906060c2c0ba8121005e032c06180cf227a3b42017c1e900d205d40bb8155030a01c436a86e1005e01640cd8fbf1da64a2c7e04059805e05040aa80710daa1b84369817703d2061418182fd012e01940dd81b900b2074a0dccf9b25163aea02cc1dd00b206e490b82c9051e3ed49458ec6837707a47df409783d201a40ba812106060c2c89e402f82aa01c436c8717030a0e5c0ed8ead03623d2c0aa80710db21c5c0c283971d5a1b5437081e900d205d40bb819b1eea3ae4017809708d23dda0a0c15500e21b6438b86d50dc201a40f4817502ee06141cb81410376066c0df8ead036a3ac47bf928b1f0106fe7e781bf1eaa074e7ab928b1d4d050617e830b247207a425184a1093a11ec0aa80710db21c5c36a86e10da61d843b7806902ea01640bb8185072e076c0e9819b03ba05047e58fc91f9a3b2c90b83c3081211a430e845683bb3f5c76a802f25123f620a0c059059e050490b8ece83a70c2c0f48371076a01a40ba8121060644f42c441cd8196033c7e04177811e12648d7416f8a7615da0b6c0b9099505a62ef924e82cf17942508598829b1c1c7764129a0a611a477640bd8fea38dc46b8303047e02f41a4411b84423d92084c67b069a548487a4103862e0e049354101a52e35da07ec0fd22e503fe11f809081fb088404840f3802608c2058c69521f219c46bc406b8bfa445c230806b0162192c2fe80f1a22e484a058c5fd222e03ac078862901e602c4136845d093647d2058c06b0bfa02c43509237230a126c31740b181e608cc2fe911701e603c422e80b527321a9435b925527e209b42a280eb0c5201ac047802d2aa202c407e80ff249e0fc40808363000d040613981751caa11dc4c940f381d601ac44f809125f24edc27b940481e317f407980f10b8903ce2fe91170cca52a42a440f18bfa445c047845d09321524274968e81d701ac04785fd0d6a494c323849b235901ae2fe806a81b70844080406ba7363c4ca2440319d46390c76f803100d5033619993f48193119425c83c10f150316041868b0149029e0298242814b020c2d98691014a029c06280c909e604b4a6d802b29b203342798125025a099c0078627049a57a2066c26729b25802064c08309b65254063c5252b010316053808304ce02942f484eb0106099c0529593093e020c05282672b260f1c8d6949729b5029e0418267014a17a4ac98269001e16cc797814b072254c4053843d1f3d029e8fd85d909e60c5408586990fa24c7442540a5801e16cc33280a50f263cbc8e5884b29da20da052c6652a3613cc1ed859b26490266a8d84f281070184003407d9d023a142a08e6c80eb17f430a4073a61a47c4323406f8ad607fa02ad51f0fb9012e05991e280873c7c73881591ead00ce2118421016a561a005c99513be100c4db4001800214e434393c70016154c01983cd0cce4074b0c9455082e05da019c687040e121c27995c10bae11f4180400b800214e4013800b00aa012c02180328097010429c868700961a7202ac00b0a721a1c000802700aa434c02193ad2c3d015629c848709e6011c019c07f239a13f2005c027000214e40378687040e4f1c1a3803300aa13c403e812d023a00b4a9384d300e60c7c22c8363098a0ffc1c8857b239a229c17c87ed080207fc3d5819b1fee3a248268f7d04aa002c7774073898a026202ac687040e121c279805506ee56541b190c906d24cf4a3a910322f6377c91588a904e9) (ReplayFast.packedGroup 6 0x7fcaea80b30461090eac694c88477010426b807e827f0d5c26a406586c611dc1278c8d192a04fc0328d78846f57b438241cf860e1aea091c1cf024508c6af882b6845f02240468f89106d08b6059918a834b0abc0d241d1816602d426083112a8900ae21084230056074210ec5810839086686584f283f33cac20c41f79f620ac20f0c00f16f5077e103824c83bb136c92795ef0a99072e1978b78807710041ff90912132421423f91dd077e1dc43b183e5007600d481e41b79d421d643e08586831700c4293818a806300c402781a38a4a01b2018c1a30fae1b2c018896b02ca25a44b7959f12bd00c60188005031500c60c5896512da25a40db8031123906de0d187d10f4e3ad40b2950312bd00c6a768030834725bc87c896c8317013c0364189801e146c295800082cb263c0b2852725a103d62d380f482cb00c40b28c93031200149684189ac5a264c646899521f2167c041933329da1f5c110891f06ee17fc183824b0f2e18644c6416593260594646899521f2167c33786090fa21f5c85787b30d96062c4c24165ac5a264c2d9899521f21824a2b87d70f9e42b417386cb21560dec0a189890e1625c4a5680da825343e430494570fae155c856813f0582156436581290c6900ee214803a82c30ddc144402989b600a20acc671043104de21381e082233adc088402980520db206dcc8d17d2036c28d852f02b24f0c34f94150d424d04343860b026e058411f87f50f92142439982b30c660fdc0e58efc82c3146c6438c9300da31c457d8c9112ba5bf417695c7234d0566305931e81b73db464b8c9521f21f4439e80db01220884b1e833281b704dc64980ff02b2325c06d90f882b3324c1b886b90f2a325c2f98401262d036e3eb86cb192e31c457d82ed2956036c302945f191d04f62aa806c826f4f1c00d8005048d04a606a84810279048611b91530dea4e9a07ac6832d3e171a075c5fd024101d6ab7924e80db01b403a8cc701d603d203ac07500da020c07ac52b199d03ae0948075801e2dcc036852b199e01d40758cc701ea1f442f7873d065e0c6c32c806d0a56333c0078b7329da08ac07a87d10f661e9c43a8c9d0b6e0f7c23581df199503d687c8cd081d701b4056852b199e003c5b98e03266a33241108671271901d6056800f16e601b443d80eb198e14b403a960881d7042c03680ad0a56333c64e9581268e03aa056c0ad199e14ac03640ad999a02b463c80f5001e2dcc09b8cc72282024209bc06d0a3203d40078b7325ca08ac1128c9d02b2406c09289632b02136c08e812d00da109c43a887910f632ac33990a9221a1f443eb87d90fb6196418a831b0f4e1b2c366875f0b6e0ae486e83df08e2332436182490c6a18ec0b081650c2204dc3c14159801e2dcc0368519195619cc34a910d0fa219643d3873d06660884ac08091249e48c466340f5993a01b4085901b0aa232e407a82dd07b60fc4aff8cc8815b406c6668cd10cde05640db8189034642b40ca837b015a0ec20dbc51900d9068e87c87cf215632ac0c4813f28b659520c4c6091995056666890f90f9e1e44855866f00da14b44b18185072e0d1c28c8cab02b2114465c857728b6159430b87e31e6e49243868fac82b31464a9f958f09e63ce47bd844901ef056474340ad85ce460a036c06d199e03dc056812997e2003c07e8b72815b003c5b9806d199e03dc64580ad28be02443028c9d044204a4666940d235504a607b801b203502b607b8c8b199204a466685fd015a32ac16a8724815b03dc6648129199a01b466786710d261f4439e80ad0442003c5b98333193a17f40ce941500ae14744b18551022632e4a588a40825301b466786710d261f5c3658c8b193a0984668406d81ee322c43d806d27861a7c2f3851b05aa33243928caa80db003c0368b7281ef003c5b980f7199e01b407b8ccf191632749e392b7199903c628d800080db14bc03692d301e103de6638c8b193a0f84668866f215e332a075c2510ab233240628a4080db03ac28d852b195633245f88c8b080601b2078c51b2a32258c5f88cab027203c419b838f1f0903c618f8cd1066e58fc65c40eb8a5e258a036c13900d903960a88f6e81b7183c947409f996a25b409c8bfa80e7088408c404f8aaa257a018c00f1265002e33286e2800b001426d80eb0a8e15c43c986b5235a162c92940058a4e04a400d8341012208fc04f80910442003c294812901e200142fe86b5003606240d181b7291a00c408593ad009e04cc039851701ee4d6c1869247097a13c407295072ab61a4c0ee87d100161cf42598a65066610ac74e8bc28063068c0db809f0122003c00280311caa17f40df85c301b60cc2018c1a3036e0624094801b001e145c3478529291a0e5c04893bf013e088407880050bfa18c40df935b0b8612f48a5869318de1f4418692470e7a556c01841b7831217f4078800507924d6c25e8811248e18940604031806223ec9dc88fc834704a48c481890bfa027c9239013047642342914189801e04a400d81b6826355a42e2409f8a5204a407880050bfa1ad404f949b088e1662094c0f10d6a001425f859881e3145c35a858b0bfa062432340e5a1f21f4439e833304b1001635a85fd0b26191c07881f9048a17f4a0a81290b1e139c35a85fd0b2619440fc92c705464e9c186800f06f204a409881f90d6a)) (q (ReplayFast.packedGroup 6 0x145c03295fd0a3a1364279801901760f1c1f7805d07b6146c01d9567030a019c01e819706060ac48509390807b13147358397225239541428feb1d363e5401e863e817742f403f80d7035d026e26c84f300ca0f1c1f780190a32017404983db0a36145c28e803b0176026c94c8ebf2ab902ee28e80a18f5e0a3204dc4c508ee019a04ad6471c39019e6468c9314023614080839f225a3382032c51900ba1364279851b0a2e147401d830300ca0fe400d823f098a1804ab395fd0362024411d8197073e5694021c33f0085019602e830309b213cc04e93ef008e07da02ec51d0076559c28c95fd00ba00ec003851b1e56019428d85170a32250c00d86ba80cb00ec1c784d909e6061428c829507f202340238ee10dd2025202ec51b000e147428b84d909e6559c00c83ef078e01740d7951f2b161f7493f839303f2321202ec19700823954ad240538246087c0c940518a321312024d187057500ee28c851d00760124028868d09b2014c032805d024e05ac8fb84f30382019a02ec0530a3a00ec11080490a36014434684d925e24314093816b0b364e8c1e9851709e6017405090cb2a3e1f7423688891aa21ff4646405d80ca00ec02484d90d1a014428e90c500a605ac97893a3024e0f4c27295fd09ea017402096a70356076c0c14067826e1af2032c0530a3a00ec02480510d1a1364978816b001e545c279405d9f8a3a1c825905300ca4102029c03b047a1364028927d0d1a00ec862851d0092146cafe851707f213cc085805321ee431c05784c702ea45f4033947a80a71364028927d0a2e03e408e805c8077147428c84d9007613cc04d8052814f5584b64409b84ce5702046d1e509e501760e38f1880a700ec02480510d1a136414d92f080770124028868d09b213d402985ff25e201740468217013616c49d187e50a2e131409b803b08020ffc84a908508ca426204dc267011b014c2ff8051011a145c02e85eb2416258497892f904f20be431580b90aea546c78c408d80920144978800f2a2e04b4af4405d89b21a34028804925e20174044d1f7042e17742d8405d80a24bc428790c880a7014497880532192014402992f10a2e146c02e40658196081202ed5fd0d4a434403296c880a713c402e868d2bfa136402980ec80bb145cafe851b00a21a3426c812d0a1e142c02e808925e242dc046966104360ce415d82d926aa1aea046d5fd0476053c27a904b026e410474390530ac23f12044c0510d1a144a02ec12d02920124028868d09b259ac27085470fda4e8c980821b2cc10126b73805125e216ac30095fd09b208fc02e83f709e60124399405d80a24bc42d495fd0c0208fc0f283e30a2e052428e823b0a364cfc02e8065846e073a02ec601047e2f12029c01707b1014628d85190a3a019402e8325064657f40449265025a00b405380d900a202cc131807f04f9014602e808900ca04b419183252bfa499401680a701b20144af8808d013606ac15b81830bfe141c09b8052811b01740448065025a0c8c19295fd24ca00b405380d900a2145c333868d00fe0dac04682ad24ce09f41aa835907621aec05d841509c5023619183252bfa4994016836b01190366afe82a905f20c140d5836b250d029e0328089025a0c8c192805d2bfa4994016868d09b2036409f830305f20c141b580a6827f09fc020875d00fd03662ff830704762f12053c0890a2e017405380410d7642dc155827e814f57f4046cddf0355022618e80510a2e04ac78c406580a24cc2029c0d90d790146278832500a602241688051064600b41f5851d00824e9402e806503ba076c72a818a80cb0174afe8ddf03525812029c5172bfa014402e84f1035e0c8c19293a50cce1a34b5e8f1880a3017419283232bfa145c028805307e6013417d851b098a06bc08c817d073e061ca03405d80ba02340268064811b017428e851709b2029c34f93ef00ca011c0fb808d2ba9029e191805d2bfa029c03240d9a03a3ee4aeb8384811b006400983251cf20c0c16d860c80cb017428b801909b213cc09682411e31017628b80d90a3a562c06c805d0bfe0c8c046851d0a3252eca8f832500ca0e44315813f206a418482e84010d4e49fca12811109f504fe19183252b5a00b2032c05d0c020c8c06c808d0a3a547ca9c851b0a3217fca5d8325005a0e442bc939700ca47fc1758721079e229c64982df1cca4182032c3230aba1474192802d1ac6142c16f84770802019202ec0d900ba42dc099c51d03f5036602e80d9216e14742ea95f10c2639e206cc08d06460c94016805d063a57f426c851d01b2465c0be8133219a04fc6b1874f10150366181808d064614740f685192bfa0174192802d0cce1a3426c83b323ae0d541c5836b0182060c20a84e309e20d3c0d6408dabfa023428b82431c6e57f428b80b904864b04202851b004a0c7426c851907f213cc0858067811e0224181825308da088446088b925ca211a02ec5170d3e57f402e90ff06fe0ebc121405d8d3e57f428e823123e601742ea95f101b1017634f8231075647cc1cb851d2bfa061428c81ed00ce091c1b190d1056e422402e424786b253d2033c69f046247cc19180250756199c34695fd09b206848ff82b70fde434405f83630a1e142c92e845f00cd08c628e869f2bfa07ec12381a10461091e28e81fb0d3e57f4a3a90890463) (ReplayFast.packedGroup 6 0x16cc34590610bd220041378411081e10fc7439059090610f4aa39041042a117401a8f450eaa414a031c06703c602c43e790ab0fa21ecc0078063174a2de45cf93e12762157422785172456321c2b28b9a80c7018c03386b504520464aef8afa80cf0884031c06300cb1f4434c40638f4e4ad4648405f807614e202ed04103aa412a02dd4872a19014e472869f1ee1014611492c32771011654e85591b31008e007802280831acc788804500820c0c02888c3056101460b980df0a564a62020d3410d6601140b98e79060601042988907034a1cac13b4045a6824b4c359836f06063d7c2b6825d04f900e602987d10f0a1e9c01c805b00ba22ec0288045072e001c04380810a4a229473a83e11102156423c868b104612ac05288f080bb016c028805d2441016e441805100b601763e987b480b701440228397000e0174440805f00b648a4af388ee80bf0174440888510fa01440228397000e169ca4e8269008a0e5c0438085226a405c1c8806a80bb021c04285a30bf50116028869910d21f44022805d110a003c3fd887d0f661cbc0408085244220d48288b7880bb1f4444286b70bfa433c0288091106a1cbc040808504690116434805d0fa2017c022805100c2239c02880ff00bd01161b7805100c21ecc04380850bf223bc99f86b90089017e41a87d10e5e021404082a104420144030809110f901763e8805d0f66488444140238076008a02ec7d110fa220c3d98051010a2c5c91495e71101016e0288087010a4c1c87c40538d3201464458527007101164718555118900e6036855510e100de007817f001e391409d400b90220554005803700a21fec01c80450295014680984471e41011602282670d1606ec12681df21fe16bc9e685110cd500e60058037061a1adc0aa80390c92192c79a8fb72d5a1104a6b403980160c3401b86b70c4618947db865101c6030201bc00b061a1adc13f827d24ce09944088fb7248e19442f085db139a05548d090e7246a39541b893ad09da03ea005c7fb061a002c13f846304fa097c01b8013211a54bc1264037861a002c13e84631cbe00e41ad835d02aa00dc13f87fb0d6e009c028952f0c92192c0dd850301ce01c4aab967880a3002c2318155004e0c3413e8e5f00720d6c1ae862f2ba6127cb3c40398ff60c349e783b1045e1bf44639576806f1adc0e884631cbe1fec1868037248e423402f403784fa097c72f827f0bfa0934a33801301825b5cb33960a80170c3435b8155007201dc01b82770886112c328864b1e6a0b84ae9908d23420e54013868d04be0d540058514806f0c343fd8037007246d402d815504de01dc3fd830d0d6e014432890130c963cd40dd824d2ba6084c846807b00ee464c1fa849f167a009a028c05100f6110425d84bf1e4a556c99693ce80a30c3491a83b10dfa55dc25d955a80730c340aa8039253202cc05a80e32a8900e60aa80410ff600dc028830d0d6e0e5c0fa90231dda40347c482f30e6a1b847f28053168200e43f48add1632044c1f08f3909e2410202dcf89160d014e7f280390fd206140f94051861a05549e392d321f61fec342846300a205440298d4702aa00dc57f80411f11014e0208033006e016c0298f8915d1016e0208f8915e1014e02080371f121c945724051a5a64f1c2318811061a1adc0e8844b0ca24f6c79a83f5232500de10a80368093012401e8517026501267e2803d0076145c28e8052807b57f428e803d0092145ca3a803b017a00f4afe80490a32024c028868909b2018c279803b05190146028803b017a012426c8519007a57f40d6808d1ac6014428e806309e602ec28b81c1098a11dc35e405189b20124279803d05d6145c28d803b00b9012627895fd0a32147401e84d900c60124097811d0a3600ec028838f0f8a0fd40e0805b09921a7c30083031022019c344806514d60ab4193821704f1019e64288890a1a3ecc20f405189e2145cafe85190a3a00f426c8063009204bc08e851b007601440e0805b0d3e18042628c8506060edc0d08811111207dc2868fb321ed019601d84d90d1229ac1938f6b0436183202dc5190a2e0704278803d098a57f428e84d900c60124097811d0a3600ec408805b0cce197c9168c8511123ecc04490f72721016e01d881109e2146c28c85c3190a146428b81c109e200f426295fd0a3a13640318049025e047401d88890a1a3ecc01690f7042e4e42028c4f10a2e57f428c851d007a13640318049025e042c28d803b000e3cac8158e7b00a210bc2159031205a05848e7405182ca33fc6c28d6d183e040c5d14049a19601fc06b81aa807b146c01e812f03360474096808b0a3200ec26c80490d121c9c02d929f064e084410d96610c023214146851700a2229c181850700bb001c6d6405b8092022c01e812d023a1c9c344812f033600ec26c929f064e0844b064049809200f40ca819b025a147401d95670a320a541ff805d00a20194adc90611ef63bb48118fc520821b0482c805b03660b0c3e3406580a2012401e81950a3a00ecab3851900ce0192028c51700920142033c05d09f501961ff820302c90176278803c80930c1c01e85ff033657f402482b70ff600ec85b86af24de04b408e808b005a04bc0038f6b0dea3caca6984d0807b01743fd84d909e601941f780190a32017404985170a3a00ec050809b0a32))) (q (q (ReplayFast.packedGroup 6 0x331404b8073188e183c3a94077819201b201acb01008a00f40648397008a2c041bb947b01be025c0c4803480e30c5c1c0873e806b00d4a32803501b607646628563096e538201ac0c901be331406d8397012e37ec6e588d501c2310c1958317027243a429587e110be1d1c3a586cf0e9200e4112822b0ace15a439e87790fd61d6c87586ab073a0e6c087807728c20574038803507fa10ca070c09701920e5c0228b0106ee51ec0c480df8192036c2d980c7198a025c06f8aeb166e0c5c1c0927901c1037e06d85b3018e025c0358cc5008a039c18b8381007a14ac0a88039098a037c93c946481bf011401e80df1b9656a409c8f7681cf031c0e440e18a362cb206dc999012e155429389b8818f032404b80db018e4f1c70440c781b6031c04b806b28c6037e04b8e01166e04846fd40db81be00e4ad48631084e032e2629058818f031c06480cb01b6508206fc52b012d036e1768cc5052a025c1cb90230472179c16b90610c1e32f2064c527012d031e9e38097812e3312061cd2501d5025e06f86310196025c66186990fa21e9c64d9503018e00e204bc0db0186330c064809681b7037c02288db01d5030e0708e071986037c02280c50d321f443d380db1b3a383473a80c281c303fc66140df9986037c07f80e101ce003c5e340e79986331433780e10d321f5c36587d10f66039c0078bcb262a2ea2073c09701c3037c14a8cc30d321f443d9873d0f4e1f3c662866f01c223747098e0926de167c974822b07b6367c87e83df08d6063c32e40e1997e03746618cc518ee515c1788cbb01be330c66294570cde1a643e790ab24b21f5c36594992646070c24082950fa21ecc9b78225262a5724456801081bf33146608cc3197e515c6608b0105da31dc06ec04506e2036cb4884ef01c1036eabf806c81b322ac01140cb8196560206bc3e10185034e2558038808b3c5c02280d30a522422069c559008a3c5c2948998808b3c5c02280c38a4a00e2039cc4500d6312a022c0d30682011408a81131e2e15fc70280732719011678b85170186034c552800f1426011400182271539030e06980d715162a9454f8045068e100c78b857f1c0a1a5c3eb879d0fa21cf43d3800f1426030c54e859d25ce0b8c3c782cd0412095c362871e81873c5c0028aa3003a2a82022c00f1426030c02240d78a2e3c5a069c5271e2d032e66080051975032659c8e451c0d030e07e8a28808b087c02240bd9b9a01ac6e8407b99de33ac3048ce680c7003c01340399eda149c01c403f80b601b201ccc95001e3db401c8c8d0d321f443d3807b06122e945bc92e9007e1a643e887a70f9e42ac3eb86cb0f66145c64380bd00c6324a03dcc950072323434c87cf21561f5c36587d10f661e9c7b6936f0456325c113807b007a321c0318c93192202f697486092932030c0de407b80f600e664a8f6d007216cc07e80da80730014649800f107e2de405e8a0d00722e9205ec00f16f2001464980bd0d720dc40f884fe817b003c07f8ad116f200146498b8105da515c5d240b584b245cc0c840a9895a170a052c06127f5003600680a880ff0dc41da406b80d61abc00285fd0a360284a5e91d3218101ae28d852b014a17f403f830d00d501fe052830d278e45fc29780bd0bfa1abc9e3817701a202d4a0a80a505fe09ac187830d0242001402b807f0192190406581510e1e033c33f848c819f3a5c7c7815b1fa503269e380a502ee0c3c00285fd0d5e015c03f80d10d3a197c9a584f102a239540648164817b0294186830f02ee14bc05e40cba0e241b41a1848c817b1abc00285fd2a3e131c42840b58bfa505405282ff278e05dc13580b5017a56842e540bd8bfa1abc05280b502ee0c34002869d0cbe4d2c05e8537088a547c42840bd814a0c342fe86af016a1a74330830f000a02f42a481fd0332495205ec0a504e617f4a0a82ff278e05dc135830d024200141c780bc816b02d4052830d278e0e3a05ec3d7017903268478e55135102f61fd80bd0832190483d8343091a41e205ec56f20f102d605286af0d3a197c44f827326964f1c186852f09e240d438781511ca9029629585fd0d5e239432480052ad501ae0ce86af245601ac8bd939c814302e42bd409b866629140898966810b0fbc10640038d321f4439e8003010a024411087b90b4e560c0d340878cd20c5454b40858d321f4439e80910442000c19683150a4a49ec26e84df1a4a5a3a001c003001e021c5bd80850d321f5c36580a1014a02c45c0809b170502c6176945716f1029606e8b9481431fd4007808716f61a643eb86cb15a62b4404dd5e71191023656f8ad32b3e2b42044d0a329322e52043c00f0b4e00142fe806d033a04c40b88bb70aee4172042c00f010a17d45bd40858c62169c2f98025034d0206b7e8cf7174d019e0da848301a60e241dc806680f72bec0078c95191a325c7228b6a807300e4094407780721e0a038c03923a9019e01c86ee806b00e436140038b4e4ea434585a728be178c99e840f00064e64829803520b210f42d385c3293e410434f968f08ca23944604035884e169c2d9844108763a1ca4f9547208245540a6400380ce18149e58411081e178c21f8ff520b2109c2d98347087a110c8208e8708ba00d4067905301920f04232869907ce1f5c3b5876d0d96449436e80030c6d019e2d38091084e) (ReplayFast.packedGroup 6 0x153c01a805f00ea0c6448b405f801e2dec5bc814316fd0176013901a805b47ec01a802d004f00f400785290a2e009c3ca85170a52149401e800f002e002c0138039001e02bc05c80f30992087423b403d803e1494408801f001e1a4400a809107e2088411982450a3230fc34996bf0fa21f5c3e7800901861cf436590ab02160ccc0368b7b16f202045eb403b81fe00ecb488014807700ec00f801101fe290c2ab81a2807700f4b77806d007a03fc01d8303002232b466d934d06f622aca00403d81fe004443f803b00c500de1a386990fae1f6c365875f2956428c2c29471059e019a011cb6d0ab2282200bc69100610056b3e8011806e004426d805c802300442d9800f00ca046401e80970106005cb4880150a5a06e472b8022802f1a643e887a70022019408c8377006e017c00b809d025a4de491781af09e600e40e290bd25ce540c73a85550ca6026417382b10aa200d403082930b1e02fca34922a81331a643ed875f0fae1b2c1d087d51a7901866958e2126f61a2c0f382e7028d017e01b805f09e6042c03086990fa21cf43d3800f006e4b9ca8186590395017e03281190d321f443d380370b660f6c97482510b6e166c02f85290a5a04941fc8d630aaa4ea4710405f87b60044348809900be0fac34c87d10f4e00dc2db859b04a24ba42aa8dff02e2388204cc6990fa21e9c01b83db0b6e196400792e916f2004403281190e7a025c1bb85b30a4a395c23e832f0aa2042c01a83350222163c2b8955d0182098c0c04097806e47ec02e4065806e088434c87d10f4e16f41f080618072149409e40238606094c01181e91156029c788403799521a643e887b3006e328c304935729ee1574227922b0a7e00d2027d24f0069012604c866a806f0124008804f06ee00f401b85ff018a07046888d011a1243e43e790ab248634142b186a91a1500de008804f007a01242d988bf1a1a371c0309691006e0dec18180d8809f329408c82210d321f443d392b5002201243fd8d0a809332a41cb90f90fa21e9c2d98691002201240278ca3256a088408c8ca5018a32648ce94d500d9013e65190f90fa21e9c00892b5044204641bb8591194900de6c8934d1b5500460088b09001e004434c87d11d422de2008c01100c21a643e887a7256a08848d880650016025c01b811928da013c491409780ca004418686990fa21e9c95a82211eba0462032c0651616019458480650d321f5c36580970c6a182458740a98a8e00d204bc01100ca1a643e887b30f4e0e5c5878b09256a57248c8945680cb1a643e88ea100ca025c0078b790c122dfa04bc6990fa23a840f040658d321f4475081e10022003c34c87d70d9618dc31a80d50fa23a843d987a7072e2de423783088023004401b806529da02a204ac7ed0069004657c8065017a02a4587806526de089434c87cf21561f5c36587d10f662c2c4198b090cde515c9ab949924b2572417881c309020042032c00f00ca025c2aa809480cb02f403287a7018a02d406380d715f902d603280371d4202d2063d2e9168502f601b957c816b003c06280b5176a2f8406b8250816b2db4292866f00720f840e940a9801e1a645bd87d70d96149401c8acf16d2104c5b6409780da003c34c87d10f4e0464110809501ae16f204ac21f0232088434c87d10e7a1e9c2d985b924d219641968baf0d1658e412c40778286336a02ec551006900fe81f903b0a823e92016c54f00d9007e0168529003e025c13992991d7e11d4003402d812e02f4110800f2d7d007e05e80970442003cb5f803f017a003c00f8517007213ec02e84910439007e28b809700ee08cc122823f000e170440890a507de00b405e800f041e16fc01f93bf04421a4405a82eb07da0414335868f007202a400f85930bba11da00fc5a70b9a057c0a8801e807f02f42948095098a025c110800f20b20afc01f40bd80ee03fc0078007017a031c5bc86990fae1b2c064837d0c760b9c7ae8bd681931a643eb86cb012a003ca2b949926a20b9c644803e818f01dc07e8077012e001c1b882212216042c95e9583018e072418c968e818f0dc40f896a10d72566489e91e1283d02f604a8bf9012a003c5bd80fd00ed025e0488076812b001c03b85fd248e404c24a830d0d6e0014aa587c52ce101fe9f7833a80ef001c0308077006a592404b807700fe018487c8095006a1f3c3c885170aa2362c86f899c812b0184b5b407f80c2508403bc07700c259f203bc077012a018404b86b9012602941b881f100fe1f1405e810b02d206ba05ed3950e86597466d40a589b6046412d8296812f02547ad8096812b02f405280bd00c24fdc0e080bd00c2025401c80bd00c208040e68db3039a155470d40bdad22025e03b8061023208848b98f2880ef024c0308b74806b03740648035284501ce4538038808b0fbc1fb90fe806b003c01a80970a4e2eaa01ac0350a5e025a01ac045006a01cc06d807703b2331404b83170cf60e0403890f124f20884127851b1b9a14ac07a4045806a031ca708076806b036c03b81d9006a3314114807128e616cc1948045012e0e5c03b857f278614ac8ae80f080e700d406d807300ee07646628229017a01c46608097278e2fba05ec077006a06dc039c0db00ee0764662809700e60c5c1c092dd24f21d5c28d90ab195e4a8405e407381b6031c03b81d9006a)) (q (ReplayFast.packedGroup 6 0x1ec061801900120054294953f00620034001801f0136001c00e81ef0b1e06540cb80bd009e560c22e8335017e0a3c1898059004d007600c801d035e13c400180070012005400f80190102047a00ec0c30a5254fc01891b50336395200cc009000e000c00a80c3012a027c00e9399013a522400c80850d464aa40d591e9014652f42928072800f002400a8003005a560c0858221003e026c02283330e821b2c06380070052008c03c82ed01a618e2003c7410d96015c01e800701a618d2016c009002a00b4040801c805b000c00480152d1e007e0458064801315440144003818e01ec00f8089001202c400180270452007c016803700c2013201bc00d004e0c841bd802901220c549e04009803e004400786b50092000c061802d00be00a40228679010e189c2a88027002a08a43d1875b0f0e1ed43f3839d07361ab40e2855d0b3202f4252844f08f20a6490d8008803f000c00f8029008e008a00fc01f000600dc01d808701a600e43bb87a725d20022026c01f0006030c03a815907950126006805c808f021c0698096803f030c02f8047003e01d406380a4808f0034190838f008e14a403d4047818601dc072401f805a007c0018047044201ec01480090a4a021c7a3802301a63aaa023c029018e000c008801f0162061403d85510132019c3e1802301a601e431a401f801a004405883fb0006030c0138229005a017c00b80c7014a01d403d85290062007c34580c90052154406b807f011a196418a85bb24fa01243d683f9003a1d0cb178047009a54fc9d9815322f64f02046c2290119032633293a8803f003402e80c3003e01dc3f040c78a4a01ea058c00f008902b600a80c3032a07b404a809f22023b5a04cc0150f45003604c800d00d9018e276819500c602a203ec0b10e5a3cc201fc03f015a01f2062c07d016241247d38541208903060608e86803b027ca54801c8187145c036851b013315540144065811e027a031c0c3209d0036294800d0a4e3d74008400d8a4e018c17e8011247200341ca40638a2e0314032830b061a149c01886b90a4a1664264819f01720264a17806302da0fd415a8255240e1a9c01640658a4e0c341ff806520c1003635c800d0f2a3d748d7857300c503160f885270021030e82b85411f5503060589058817b00540544039886200e205ac429007102c62168038815b10bc01c40a7896200e2052c403007100d62a58034813f153401a409d88b200d2005c00f0015026e03580ea813302e40b340979d560022048c005000608a406b808da1ca0022008c0290ab20042044c0670ab200a2043c3e10071019e0338590810712a401c408182f600d203dc13d0051000e0018cd880f3000c03d40778006027a03ac00319c1019e001961480cb000c2054061800654f202fc003196901760018c8080af000c594404580062df201ec003169900ee0018e40806f000c6e4402d800633ba014c003194d009e0018b0c8047000c675401f80062fea00bc003111900460018a4a8013000c673400780062d345a48609169d000e0048119000e000c00b8005001e007c0048011004614a40014023814a29fa003c52500070044001800927f5000e00b8023000606fc9a54003800e1a643e8873d04421a441f885bf00520cb418a83991a4a0fc400385bf04421a643e8873d00520cb418a801725e2000ca7c8009003e4efc77680232536055418d8333007217f40ce83470466015c01390a52d1e05148dd8f7b005a3f14b4291091dd22ee403c8476805b063437987b08053002407740238d321f4439e82210012003c08580cc800f009c0034017804e001c004801105de002408c802904421a643e8873d0a2e149429480030072005c01194dd01360ccc19681130cb228f41058a4c8047002400780228053002480d401f8012004408c823f27f614940048119047e004453f801f0012046411e823f001e14a414f812b00520fe200fc009023208fc016401d8a9200d200dd5130069005626d80348013003c008801d00360c648fd84db0d321f3c85587d10f66005428b8b7519b633541528cd3006e002400f86990fa21cf4085812d065e0c5415c40378012007c13391fb09b6493c01b8667203a358c0d3403784ce009c15c93c122f6525a00ec01b063247ec004800f0d2203fc04880eb044208cc48b8075004e1a643eb86cb0072003c5bd8b79008a12ac044808c80370024348801d003600ea00ec0350022007446c8009003e03fc2a880270d321f5c3658893117e20e445e87f12956182401b401d806a00ec01e8091048a08cc8528009003e153c2a8806d003a19ac3458ca119464dac6544045804e003c5bd8b8315a602c45da401d8122088407f8009003e1a643e8873d004e003c02280870a2e2dec5bc801d170500f604880ff001e0a1c09a401d803e1a643eb86cb0f3a00e40018ca1003a0432004c52500120044b73967c8013002400885252cf900ee01a80110aa2327a004d1df001e009c00386990fae1b2c3e8873d0a32000c0488245046608841f8869101d61494004806d02160ccc2aa8b7b16f25a745c48fa115a500b600893fa804f00ec016802700ba003c008800b28da58d201dc02d007a009c34c87cf21561f5c3658011015a335403b8cd6805b009c02e802d0d321f3c85587d70d9600ec0078691012203ac110823300da) (q (ReplayFast.packedGroup 6 0x312001c06d0032001400180071f2e4162002c019000a2014004800f00010016004804d000a017400f400599a60024026800f040e002c00680010026008401280af016e02e407988cd261e4bdc0118004801b0024007809501160002005c009001e02840004009818600740a880190016000c00d84c500160054030869f0b4e170c0248027002213d400d80090ab6430c90a841701725a3c083803500d64172004c00b002a009c00884f5001209bc0064015803a002c013823f0006006c0168029001a08b400a40298016009c11f801109ea000c0158423005209f2016c01109ea006c013800b00063afc019929901c615ac3e294bd20b2007c042803100f1009e00580530032009ca0a85cb02f2007401c95c0804f007400c800b00a6004427a869f006e197c2e394f90036000c2629059003e0a142788041004e00c40164015807e3d7a008c02f0016000c00d8011009201842d380530d3e170c061801909e25a7c0428f7b1e7209bc07b4011803200ec0618caf002200542a7800f0016007400c80c3000630f45df89b3009e040a01dc00b0006006c00f403984d602cc0b140158016000c30781408023002c001801b1bba30d43078381206a01fc830400b803600e4042800f003a00e449980c3002a006c00589ad12a200ec4e1856300b5002e01e800f003a00e449980190186010c00d800b138a26ac4a7859d014a0144008892280170064061800b1f8a160c82e400ba4ea10d4825800b206900f602180c30032006c00e80570846019c01c803d008e41640258069008a0a12025c019003a006c023804300ae030c00c84230019011e00d8054807b007400c84f100aa01ca01cc01d0032030c00a8043003600e402b8077084600f401384f100e5009e82c80c30032007402b8423004e019c03e804500c6011c85e80812af5011e99486e90d4e3a22022c0c30032108c00e805d2a8a198418784f307b6058c060807a807b007400d801900a900e67e28f7b0a7a00e4aaa81571e7100b67b9802d1f7900e60618043003a006429e803320b2412c018c019016a3dec7e2904102ae3ff2016c1571e61005600c8031002a010c00d806d00ca05540ec802d09ea02947e28045209500b600d80190072030c016401f80da131400f9058805b01b40168df68073005400d806d00ca07640aa80390062011c02e804b1882379c2ce80511ef63f149ef95df00790196032801d018626da032c0390036006401884f5014a00744eb89590b3a014449780850023011c2ff80108073006401880150086006c0078b67007201b400781d900ca030c5e1406582aa13d405281391ee63d44022c057084500e600e89328063010c6714015802a00be0618044802b005400e8038802b0054018402d814e032a00ac043003604e427a802f005a153c00c8015014a01d47b940438032010a02dc317070243b4990811b0211010e038801b00ca131402d90590106029c0378c2f062e010c1c080c3010a49e46c8403f81d200fa02dc00f098a016c82c4071803601b2027c67b062e042c061804f1ef604e40ab804500e20e04110822321e1021600e8019098a0a1482c4081816a412a03fc3f5238d01ee81c81631cfd01e6824904d0d4e40b203bc7c5004501d68619273015101be00f806c80d7157c036400b80160f5a001c06b0005014e029800280ab002c02a40678016562a032c1770005018e005806e80c32394001405f8bce000a02ed0fb00050166005917a80af002ca8f404d8d0e000a025c685000501263418002808f1abc0014045801631d2021c00b1a190106005838e807f002c189403d801607ea01dc00b12f100e60058982806f1a74001403180163042017c00b1a7500b60058d2e8053002c3c6402780160d2a011c00b03fd007e0539524803b14bc001401b8a4e000a00cc52b0005005e9e380028023000c0bb80d12095002e00c80110016005c96d400b80060064297800b088e14ac29384c50872000a005c0032682000c00c84f1002214ac04985270036002c79c8aaf27ea044c52080a720b1006e00d8003003242f429780110a4e175496991a31ebd006e001852f0a560044061801925a653e42788527003648d418686fc80370a140eb801b003a0294443401dacfe271200dcf3f1dee06347e840198006004429580930a5e4d04969881d0cc2197c00b80190036140c1d885c309e61f14141802f03d5006e001881d0cc214ac297830b00362584279401b8006006c9a087088037000c00c8017103a197c33092d32682004429580930a5e1acc1da86a309e6170c017828302f1006600180110a5e149c8d180030a5e004429385d5103a198496993410a5608647af40178082000a008c0030d660dc49a081170006006400886b30d3a1984279852b0a4e030c86580ad02de005a00cc00306e21acc35293410a56149c00c864300963eda00cc0030a5602aa00bc003018614ac03990c3032a00fc03140118006149c295934125a614bc35995db02c6118c26280c329f20036060904a8013000c34188e52d3e506a003c0030a5601ac2624005814a159406740038022000c03d80170a4a0014011802901a6154400a85290062000c00389430a4a0ddc30080c3269e16342ca801b012a17b4a9f92bb2a8e13c405d8042800f003c02480110012001c0018015003e006404085ed26a6) (ReplayFast.packedGroup 2 0x360074004800304ce00049338059001201341b1836512b6596c84b40018032000c00e80c30012003c079805f0001000e061801d0032002400b84c520b2000c2d98009009a003c103800b0002003404580130042009404780f3261e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31355 : (runProg 6 (evenMask 217) (s31355,get4 s31355 0) p31355).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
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
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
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
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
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
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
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
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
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
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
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
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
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
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3930 := (m.poolC true [37] [2, 4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4005 := (m.poolC true [11, 37] [2] 0 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4077 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4109 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4193 := (m.poolC true [21, 26] [2] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4265 := (m.poolC true [25, 35] [2] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4277 := (m.poolC true [25, 42] [2] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4341 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4345 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4353 := (m.poolC true [26, 52] [2] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4449 := (m.poolC true [31, 50] [2] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4521 := (m.poolC true [37, 44] [2] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4525 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 55] [2] 0 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4637 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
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
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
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
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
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
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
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
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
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
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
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
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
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
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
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
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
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
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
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
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h28 h29 h30 h46 h52 h64 h79 h84 h92 h93 h102 h106 h108 h116 h117 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u122 := (R (R (R (R Z6562 u28 28) u52 52) u92 92) u116 116)
  have u125 := (R (R (R (R Z6564 u28 28) u52 52) u92 92) u116 116)
  have good : Claims4 f s31355 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4022,(R (R Z7625 u52 52) u116 116),(R u1 Z5 1)⟩,⟨(R u1 Z814 1),Z4934,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1771,(R Z5432 u102 102),Z1771,Z1771⟩,⟨(R u126 Z2816 126),Z5820,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4403 u29 29) u93 93),(R (R Z7810 u52 52) u116 116),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1023,(R Z5007 u102 102),Z1023,Z1023⟩,⟨(R u7 Z1986 7),(R (R Z5519 u29 29) u93 93),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z3034 57),(R (R Z6842 u28 28) u92 92),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u65 Z427 65),Z4738,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1217,(R (R Z5227 u29 29) u93 93),Z1217,Z1217⟩,⟨(R Z2214 u44 44),(R Z5599 u102 102),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3428,(R (R Z7043 u28 28) u92 92),Z3428,Z3428⟩⟩,⟨⟨(R Z650 u93 93),Z4836,(R Z650 u93 93),(R Z650 u93 93)⟩,⟨Z1560,Z5340,Z1560,Z1560⟩,⟨(R u46 Z2456 46),Z5705,(R u46 Z2456 46),(R u46 Z2456 46)⟩,⟨Z3665,Z7260,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4099,(R (R Z7694 u28 28) u92 92),(R u65 Z28 65)⟩,⟨Z864,Z4953,Z864,Z864⟩,⟨Z1815,(R Z5453 u127 127),Z1815,Z1815⟩,⟨Z2850,(R Z5843 u117 117),Z2850,Z2850⟩⟩,⟨⟨(R Z295 u102 102),Z4478,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5032 u117 117),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u71 Z2023 71),(R (R (R Z5537 u29 29) u93 93) u102 102),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 Z3203 126),(R (R Z6891 u28 28) u92 92),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z477,(R Z4773 u102 102),Z477,Z477⟩,⟨(R u121 Z1271 121),(R Z5261 u102 102),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u108 Z2274 108),Z5629,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3501,(R (R Z7080 u52 52) u116 116),Z3501,Z3501⟩⟩,⟨⟨Z689,(R (R Z4855 u102 102) u117 117),Z689,Z689⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5360,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2515 57),(R Z5730 u102 102),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3762,(R (R Z7351 u52 52) u116 116),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4266,(R (R (R (R Z7746 u28 28) u52 52) u92 92) u116 116),(R u65 Z62 65)⟩,⟨(R u84 Z904 84),(R (R Z4972 u29 29) u93 93),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1851,(R Z5480 u127 127),Z1851,Z1851⟩,⟨Z2914,(R Z5872 u127 127),Z2914,Z2914⟩⟩,⟨⟨(R (R u71 Z333 71) u79 79),(R Z4548 u102 102),(R (R u71 Z333 71) u79 79),(R (R u71 Z333 71) u79 79)⟩,⟨(R u7 Z1137 7),(R Z5050 u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2075,(R (R Z5563 u29 29) u93 93),Z2075,Z2075⟩,⟨Z3319,Z6923,Z3319,Z3319⟩⟩,⟨⟨Z518,Z4796,Z518,Z518⟩,⟨(R (R Z1338 u92 92) u122 122),Z5301,(R (R Z1338 u92 92) u122 122),(R (R Z1338 u92 92) u122 122)⟩,⟨Z2310,(R (R Z5649 u117 117) u127 127),Z2310,Z2310⟩,⟨Z3568,(R (R Z7156 u52 52) u116 116),Z3568,Z3568⟩⟩,⟨⟨(R u7 Z723 7),(R Z4882 u127 127),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u1 Z1666 1),Z5388,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2605,(R (R Z5748 u102 102) u117 117),Z2605,Z2605⟩,⟨Z3827,(R (R Z7448 u28 28) u92 92),Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4353 u117 117),(R (R (R (R Z7768 u28 28) u52 52) u92 92) u116 116),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z947 84),Z4989,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R (R Z1922 u102 102) u117 117),Z5500,(R (R Z1922 u102 102) u117 117),(R (R Z1922 u102 102) u117 117)⟩,⟨(R u121 Z2956 121),Z6748,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4648 u127 127),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u71 Z1174 71),(R (R Z5208 u29 29) u93 93),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2121 121),(R (R Z5579 u29 29) u93 93),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3373,(R (R Z6992 u28 28) u92 92),Z3373,Z3373⟩⟩,⟨⟨(R (R Z570 u28 28) u44 44),(R (R Z4817 u29 29) u93 93),(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,⟨Z1387,Z5322,Z1387,Z1387⟩,⟨Z2404,(R Z5679 u127 127),Z2404,Z2404⟩,⟨Z3620,(R (R Z7205 u28 28) u92 92),Z3620,Z3620⟩⟩,⟨⟨Z782,(R Z4898 u117 117),Z782,Z782⟩,⟨Z1724,(R Z5411 u127 127),Z1724,Z1724⟩,⟨Z2657,Z5802,Z2657,Z2657⟩,⟨Z3875,(R (R Z7522 u28 28) u92 92),Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4042,(R (R Z7645 u28 28) u92 92),(R u1 Z15 1)⟩,⟨(R u1 Z825 1),(R (R Z4938 u29 29) u93 93),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1788,Z5437,Z1788,Z1788⟩,⟨Z2827,Z5825,Z2827,Z2827⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4414 u29 29) u93 93),Z7824,(R u71 (R u65 Z221 65) 71)⟩,⟨Z1050,(R (R Z5011 u102 102) u127 127),Z1050,Z1050⟩,⟨(R u7 Z1995 7),(R (R Z5524 u29 29) u93 93),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z3058 121),(R (R Z6847 u28 28) u92 92),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z436,Z4743,Z436,Z436⟩,⟨Z1223,(R (R (R Z5231 u29 29) u93 93) u117 117),Z1223,Z1223⟩,⟨(R u108 Z2221 108),(R Z5603 u102 102),(R u108 Z2221 108),(R u108 Z2221 108)⟩,⟨Z3445,Z7050,Z3445,Z3445⟩⟩,⟨⟨Z654,Z4842,Z654,Z654⟩,⟨(R Z1579 u29 29),Z5345,(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨(R (R Z2479 u44 44) u64 64),(R Z5718 u102 102),(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,⟨Z3689,Z7267,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4111,(R (R Z7732 u52 52) u116 116),(R u65 Z32 65)⟩,⟨Z882,Z4958,Z882,Z882⟩,⟨Z1819,(R Z5458 u102 102),Z1819,Z1819⟩,⟨(R (R Z2873 u117 117) u127 127),(R Z5851 u127 127),(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩⟩,⟨⟨(R u7 Z303 7),(R Z4510 u127 127),(R u7 Z303 7),(R u7 Z303 7)⟩,⟨Z1114,Z5036,Z1114,Z1114⟩,⟨Z2041,(R (R (R (R Z5541 u29 29) u93 93) u102 102) u127 127),Z2041,Z2041⟩,⟨(R (R Z3232 u61 61) u64 64),Z6903,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u106 Z482 106),(R Z4780 u117 117),(R u106 Z482 106),(R u106 Z482 106)⟩,⟨Z1288,(R Z5266 u102 102),Z1288,Z1288⟩,⟨(R u108 (R u106 Z2281 106) 108),Z5633,(R u108 (R u106 Z2281 106) 108),(R u108 (R u106 Z2281 106) 108)⟩,⟨Z3519,(R (R Z7108 u28 28) u92 92),Z3519,Z3519⟩⟩,⟨⟨(R Z701 u110 110),Z4868,(R Z701 u110 110),(R Z701 u110 110)⟩,⟨Z1641,(R Z5365 u102 102),Z1641,Z1641⟩,⟨(R u121 Z2541 121),(R (R Z5734 u102 102) u117 117),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3778,(R (R Z7356 u28 28) u92 92),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4277,(R (R Z7751 u28 28) u92 92),(R u65 Z66 65)⟩,⟨Z908,(R (R Z4976 u29 29) u93 93),Z908,Z908⟩,⟨(R u108 Z1859 108),(R Z5484 u117 117),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R Z2926 u116 116),Z6717,(R Z2926 u116 116),(R Z2926 u116 116)⟩⟩,⟨⟨(R u7 Z338 7),Z4596,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u7 Z1145 7),Z5054,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2079 u102 102),(R (R Z5567 u29 29) u93 93),(R Z2079 u102 102),(R Z2079 u102 102)⟩,⟨Z3333,(R (R Z6936 u28 28) u92 92),Z3333,Z3333⟩⟩,⟨⟨Z535,Z4800,Z535,Z535⟩,⟨Z1358,(R Z5308 u117 117),Z1358,Z1358⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z5657 u102 102),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3575,Z7173,Z3575,Z3575⟩⟩,⟨⟨Z764,Z4886,Z764,Z764⟩,⟨(R u65 Z1692 65),(R Z5393 u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2611 u122 122),(R (R Z5752 u102 102) u127 127),(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3833,Z7454,Z3833,Z3833⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4371 u29 29) u93 93),(R (R Z7774 u52 52) u116 116),Z141⟩,⟨Z961,Z4994,Z961,Z961⟩,⟨Z1928,(R (R Z5505 u117 117) u127 127),Z1928,Z1928⟩,⟨(R u121 Z2963 121),(R (R Z6762 u52 52) u116 116),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z370 71),Z4683,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1191,Z5213,Z1191,Z1191⟩,⟨(R u121 Z2128 121),(R (R (R (R Z5583 u29 29) u93 93) u117 117) u127 127),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3384,(R (R Z6996 u28 28) u92 92),Z3384,Z3384⟩⟩,⟨⟨Z574,(R (R (R Z4822 u29 29) u93 93) u117 117),Z574,Z574⟩,⟨(R Z1391 u92 92),(R (R Z5327 u29 29) u93 93),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2420,Z5684,Z2420,Z2420⟩,⟨Z3635,(R (R Z7228 u28 28) u92 92),Z3635,Z3635⟩⟩,⟨⟨Z796,(R Z4902 u127 127),Z796,Z796⟩,⟨(R Z1736 u42 42),(R (R Z5419 u29 29) u93 93),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R Z2661 u116 116),Z5808,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3885,Z7531,Z3885,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4068 u29 29) u93 93),Z7652,(R u65 Z19 65)⟩,⟨(R u65 Z845 65),Z4943,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1797,(R Z5442 u127 127),Z1797,Z1797⟩,⟨Z2831,(R Z5831 u127 127),Z2831,Z2831⟩⟩,⟨⟨Z247,Z4422,(R (R Z7832 u52 52) u116 116),Z247⟩,⟨(R (R Z1074 u93 93) u117 117),Z5024,(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u71 Z2010 71),(R (R (R Z5528 u29 29) u93 93) u117 117),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3071,Z6853,Z3071,Z3071⟩⟩,⟨⟨Z446,(R Z4747 u117 117),Z446,Z446⟩,⟨Z1228,Z5235,Z1228,Z1228⟩,⟨Z2230,(R (R Z5607 u102 102) u127 127),Z2230,Z2230⟩,⟨Z3469,Z7059,Z3469,Z3469⟩⟩,⟨⟨(R u46 Z667 46),Z4846,(R u46 Z667 46),(R u46 Z667 46)⟩,⟨(R (R (R Z1603 u79 79) u93 93) u127 127),Z5349,(R (R (R Z1603 u79 79) u93 93) u127 127),(R (R (R Z1603 u79 79) u93 93) u127 127)⟩,⟨(R u108 Z2497 108),(R Z5722 u102 102),(R u108 Z2497 108),(R u108 Z2497 108)⟩,⟨Z3716,(R (R Z7276 u52 52) u116 116),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4196,(R (R Z7736 u28 28) u92 92),(R u1 Z37 1)⟩,⟨(R u84 Z892 84),(R Z4962 u117 117),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R (R Z1839 u44 44) u52 52),(R Z5462 u102 102),(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨Z2878,(R (R Z5859 u117 117) u127 127),Z2878,Z2878⟩⟩,⟨⟨(R u71 Z319 71),(R Z4525 u102 102),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1123,Z5040,Z1123,Z1123⟩,⟨Z2047,(R (R (R Z5555 u29 29) u93 93) u117 117),Z2047,Z2047⟩,⟨(R u126 Z3302 126),Z6908,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u106 Z486 106),Z4784,(R u106 Z486 106),(R u106 Z486 106)⟩,⟨(R (R Z1312 u28 28) u58 58),Z5280,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u108 Z2285 108),Z5638,(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨Z3534,(R (R Z7130 u28 28) u92 92),Z3534,Z3534⟩⟩,⟨⟨(R u7 Z707 7),(R Z4872 u117 117),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1653 u92 92),(R (R Z5369 u102 102) u117 117),(R Z1653 u92 92),(R Z1653 u92 92)⟩,⟨(R Z2556 u117 117),(R Z5738 u102 102),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3789,Z7367,Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4316 u29 29) u93 93),(R (R Z7756 u28 28) u92 92),(R u65 Z70 65)⟩,⟨Z928,(R Z4980 u102 102),Z928,Z928⟩,⟨Z1877,(R Z5490 u117 117),Z1877,Z1877⟩,⟨(R Z2930 u116 116),Z6732,(R Z2930 u116 116),(R Z2930 u116 116)⟩⟩,⟨⟨(R u7 Z342 7),Z4611,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1158 71),Z5196,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2083,(R (R (R Z5571 u29 29) u93 93) u127 127),Z2083,Z2083⟩,⟨Z3341,Z6941,Z3341,Z3341⟩⟩,⟨⟨(R Z544 u79 79),Z4807,(R Z544 u79 79),(R Z544 u79 79)⟩,⟨(R Z1365 u28 28),(R (R Z5313 u29 29) u93 93),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u62 (R u46 Z2356 46) 62),(R Z5661 u102 102),(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,⟨Z3610,(R (R Z7192 u28 28) u92 92),Z3610,Z3610⟩⟩,⟨⟨Z771,(R Z4890 u117 117),Z771,Z771⟩,⟨(R u65 Z1700 65),Z5397,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2634 u52 52),Z5793,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3859,Z7469,Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),(R (R (R Z4379 u29 29) u93 93) u102 102),Z7781,(R Z166 u20 20)⟩,⟨(R u84 Z1002 84),(R Z4998 u117 117),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u46 Z1935 46),(R (R Z5509 u29 29) u93 93),(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨(R u57 Z3020 57),Z6788,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4711 u117 117),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1202,Z5217,Z1202,Z1202⟩,⟨(R u108 (R u106 Z2177 106) 108),(R Z5587 u102 102),(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,⟨Z3412,Z7001,Z3412,Z3412⟩⟩,⟨⟨(R u108 Z587 108),Z4826,(R u108 Z587 108),(R u108 Z587 108)⟩,⟨(R u126 Z1542 126),(R (R Z5332 u29 29) u93 93),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2429,(R Z5697 u127 127),Z2429,Z2429⟩,⟨Z3644,(R (R Z7249 u28 28) u92 92),Z3644,Z3644⟩⟩,⟨⟨Z800,(R (R Z4923 u29 29) u93 93),Z800,Z800⟩,⟨(R u106 Z1752 106),(R (R Z5424 u29 29) u93 93),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2665,(R Z5812 u117 117),Z2665,Z2665⟩,⟨(R Z3930 u102 102),(R (R Z7592 u28 28) u92 92),(R Z3930 u102 102),(R Z3930 u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4079 u102 102),(R (R Z7687 u52 52) u116 116),(R u65 Z23 65)⟩,⟨(R u65 Z853 65),Z4947,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1805,Z5449,Z1805,Z1805⟩,⟨Z2836,(R Z5837 u127 127),Z2836,Z2836⟩⟩,⟨⟨Z270,(R Z4453 u117 117),(R (R Z7848 u52 52) u116 116),Z270⟩,⟨Z1079,(R Z5028 u127 127),Z1079,Z1079⟩,⟨(R u71 Z2018 71),(R (R (R Z5533 u29 29) u93 93) u102 102),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R (R Z6867 u52 52) u116 116),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R Z465 u42 42),Z4768,(R Z465 u42 42),(R Z465 u42 42)⟩,⟨(R u57 Z1244 57),Z5256,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u108 (R u106 Z2270 106) 108),Z5620,(R u108 (R u106 Z2270 106) 108),(R u108 (R u106 Z2270 106) 108)⟩,⟨Z3475,(R (R Z7066 u52 52) u116 116),Z3475,Z3475⟩⟩,⟨⟨Z681,(R Z4851 u102 102),Z681,Z681⟩,⟨Z1614,Z5354,Z1614,Z1614⟩,⟨(R Z2504 u110 110),(R Z5726 u102 102),(R Z2504 u110 110),(R Z2504 u110 110)⟩,⟨Z3750,Z7300,Z3750,Z3750⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4212 u102 102),(R (R Z7741 u28 28) u92 92),(R u1 Z41 1)⟩,⟨Z899,(R (R Z4967 u29 29) u93 93),Z899,Z899⟩,⟨(R (R Z1844 u44 44) u52 52),Z5476,(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨(R (R Z2902 u54 54) u64 64),(R Z5867 u127 127),(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4532 u102 102),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1127,Z5044,Z1127,Z1127⟩,⟨Z2053,(R (R Z5559 u29 29) u93 93),Z2053,Z2053⟩,⟨(R u126 Z3306 126),(R (R Z6915 u52 52) u116 116),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z503,Z4790,Z503,Z503⟩,⟨Z1322,(R Z5288 u117 117),Z1322,Z1322⟩,⟨(R u108 Z2293 108),(R Z5643 u117 117),(R u108 Z2293 108),(R u108 Z2293 108)⟩,⟨Z3550,(R (R (R (R Z7135 u28 28) u52 52) u92 92) u116 116),Z3550,Z3550⟩⟩,⟨⟨(R u7 Z716 7),Z4876,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1657 u92 92),Z5383,(R Z1657 u92 92),(R Z1657 u92 92)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R Z5743 u102 102) u117 117),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3809,(R (R Z7444 u28 28) u92 92),Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4341,(R (R (R (R Z7761 u28 28) u52 52) u92 92) u116 116),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z940 u20 20),Z4985,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1908,(R Z5495 u117 117),Z1908,Z1908⟩,⟨(R u57 Z2946 57),Z6742,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z362 71),Z4628,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u71 Z1167 71),Z5202,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 (R u106 Z2112 106) 121),(R (R Z5575 u29 29) u93 93),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨Z3355,(R (R Z6972 u28 28) u92 92),Z3355,Z3355⟩⟩,⟨⟨Z548,(R Z4812 u127 127),Z548,Z548⟩,⟨Z1381,Z5318,Z1381,Z1381⟩,⟨(R u62 (R u46 Z2368 46) 62),Z5674,(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,⟨Z3615,Z7199,Z3615,Z3615⟩⟩,⟨⟨Z777,(R Z4894 u117 117),Z777,Z777⟩,⟨Z1706,Z5403,Z1706,Z1706⟩,⟨Z2651,Z5797,Z2651,Z2651⟩,⟨Z3863,Z7482,Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u84 Z184 84),(R (R Z4395 u29 29) u93 93),(R (R Z7794 u52 52) u116 116),(R u84 Z184 84)⟩,⟨(R (R u84 Z1019 84) u116 116),(R Z5003 u102 102),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R Z1947 u54 54),(R (R Z5514 u29 29) u93 93),(R Z1947 u54 54),(R Z1947 u54 54)⟩,⟨(R u57 Z3030 57),Z6818,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u65 Z418 65),Z4734,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u84 Z1209 84),(R (R Z5222 u29 29) u93 93),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2207,Z5593,Z2207,Z2207⟩,⟨Z3422,(R (R Z7020 u52 52) u116 116),Z3422,Z3422⟩⟩,⟨⟨Z621,Z4832,Z621,Z621⟩,⟨(R Z1547 u93 93),(R (R (R Z5336 u29 29) u93 93) u117 117),(R Z1547 u93 93),(R Z1547 u93 93)⟩,⟨(R (R Z2451 u79 79) u127 127),(R Z5701 u127 127),(R (R Z2451 u79 79) u127 127),(R (R Z2451 u79 79) u127 127)⟩,⟨Z3656,(R (R Z7254 u28 28) u92 92),Z3656,Z3656⟩⟩,⟨⟨(R Z806 u79 79),Z4928,(R Z806 u79 79),(R Z806 u79 79)⟩,⟨(R Z1761 u102 102),(R (R Z5428 u29 29) u93 93),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z5816 u127 127),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨(R Z4005 u102 102),(R (R Z7603 u52 52) u116 116),(R Z4005 u102 102),(R Z4005 u102 102)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4024,(R (R Z7632 u52 52) u116 116),(R u1 Z6 1)⟩,⟨(R u1 Z817 1),Z4935,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1773,Z5434,Z1773,Z1773⟩,⟨(R (R Z2821 u102 102) u117 117),Z5821,(R (R Z2821 u102 102) u117 117),(R (R Z2821 u102 102) u117 117)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R Z4407 u29 29) u93 93) u117 117),(R (R Z7815 u52 52) u116 116),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1044 u29 29),(R (R Z5008 u102 102) u117 117),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R u7 Z1987 7),(R (R (R Z5520 u29 29) u93 93) u127 127),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z3046 121),(R (R Z6843 u28 28) u92 92),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u65 Z428 65),Z4739,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u84 Z1219 84),(R (R Z5228 u29 29) u93 93),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u108 Z2217 108),(R Z5600 u102 102),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3433,Z7046,Z3433,Z3433⟩⟩,⟨⟨(R (R Z651 u79 79) u93 93),(R Z4837 u127 127),(R (R Z651 u79 79) u93 93),(R (R Z651 u79 79) u93 93)⟩,⟨Z1563,(R Z5341 u102 102),Z1563,Z1563⟩,⟨(R u46 Z2458 46),(R Z5706 u127 127),(R u46 Z2458 46),(R u46 Z2458 46)⟩,⟨Z3670,Z7262,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4107 u117 117),(R (R (R (R Z7695 u28 28) u52 52) u92 92) u116 116),(R u65 Z29 65)⟩,⟨Z869,Z4954,Z869,Z869⟩,⟨Z1816,(R Z5455 u102 102),Z1816,Z1816⟩,⟨Z2857,(R Z5846 u127 127),Z2857,Z2857⟩⟩,⟨⟨(R Z296 u102 102),Z4486,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1103,Z5033,Z1103,Z1103⟩,⟨Z2024,(R (R (R (R Z5538 u29 29) u93 93) u102 102) u117 117),Z2024,Z2024⟩,⟨(R u126 Z3208 126),Z6892,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z478,Z4777,Z478,Z478⟩,⟨(R u121 Z1276 121),(R Z5263 u102 102),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u108 Z2275 108),Z5630,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨Z3503,Z7083,Z3503,Z3503⟩⟩,⟨⟨Z690,(R Z4856 u102 102),Z690,Z690⟩,⟨Z1634,Z5361,Z1634,Z1634⟩,⟨(R u57 Z2518 57),(R (R Z5731 u102 102) u127 127),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3763,(R (R Z7353 u28 28) u92 92),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4269 u102 102),(R (R Z7747 u28 28) u92 92),(R u65 Z63 65)⟩,⟨(R u84 Z905 84),(R (R Z4973 u29 29) u93 93),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u108 Z1853 108),Z5481,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z2920,Z6713,Z2920,Z2920⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4550 u102 102) u127 127),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1139 7),(R Z5051 u117 117),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2076,(R (R Z5564 u29 29) u93 93),Z2076,Z2076⟩,⟨Z3321,Z6925,Z3321,Z3321⟩⟩,⟨⟨Z519,Z4797,Z519,Z519⟩,⟨(R Z1339 u122 122),(R Z5303 u117 117),(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨Z2336,(R Z5654 u102 102),Z2336,Z2336⟩,⟨Z3570,(R (R Z7161 u52 52) u116 116),Z3570,Z3570⟩⟩,⟨⟨(R u7 Z725 7),Z4883,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u1 Z1672 1),(R Z5389 u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2607 u116 116) u122 122),(R (R (R Z5749 u102 102) u117 117) u127 127),(R (R Z2607 u116 116) u122 122),(R (R Z2607 u116 116) u122 122)⟩,⟨Z3828,(R (R Z7450 u28 28) u92 92),Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4355 u117 117),Z7769,(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z948 84),(R Z4990 u127 127),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R Z1923 u117 117),(R Z5502 u127 127),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u121 Z2957 121),Z6753,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4671 u127 127),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u71 Z1175 71),Z5209,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 Z2123 121),(R (R (R Z5580 u29 29) u93 93) u127 127),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3375,(R (R Z6993 u28 28) u92 92),Z3375,Z3375⟩⟩,⟨⟨(R (R Z571 u28 28) u44 44),(R (R Z4819 u29 29) u93 93),(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨(R Z1388 u92 92),Z5324,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2407,Z5680,Z2407,Z2407⟩,⟨Z3629,(R (R Z7213 u52 52) u116 116),Z3629,Z3629⟩⟩,⟨⟨Z783,(R Z4899 u117 117),Z783,Z783⟩,⟨Z1728,Z5415,Z1728,Z1728⟩,⟨Z2658,(R Z5803 u117 117),Z2658,Z2658⟩,⟨Z3880,(R (R Z7528 u28 28) u92 92),Z3880,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4046 u127 127),(R (R Z7649 u28 28) u92 92),(R u1 Z16 1)⟩,⟨(R u1 Z827 1),Z4939,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1791,Z5438,Z1791,Z1791⟩,⟨Z2828,(R Z5827 u127 127),Z2828,Z2828⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4415 u29 29) u93 93),(R (R Z7825 u52 52) u116 116),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1070 u93 93),Z5021,(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u7 Z1996 7),(R (R Z5525 u29 29) u93 93),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z3059 121),Z6848,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z440,Z4744,Z440,Z440⟩,⟨(R u84 Z1225 84),(R (R Z5232 u29 29) u93 93),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u108 Z2222 108),(R (R Z5604 u102 102) u117 117),(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨Z3446,(R (R Z7051 u52 52) u116 116),Z3446,Z3446⟩⟩,⟨⟨Z657,Z4843,Z657,Z657⟩,⟨Z1584,Z5346,Z1584,Z1584⟩,⟨(R u108 Z2485 108),(R Z5719 u102 102),(R u108 Z2485 108),(R u108 Z2485 108)⟩,⟨Z3690,(R (R Z7270 u52 52) u116 116),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4114,(R (R Z7733 u28 28) u92 92),(R u65 Z33 65)⟩,⟨Z884,Z4959,Z884,Z884⟩,⟨Z1822,(R Z5459 u102 102),Z1822,Z1822⟩,⟨(R (R Z2875 u117 117) u127 127),(R Z5852 u127 127),(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4518 u102 102),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1118,Z5037,Z1118,Z1118⟩,⟨Z2042,(R (R Z5552 u29 29) u93 93),Z2042,Z2042⟩,⟨(R (R Z3233 u61 61) u64 64),Z6905,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z483,Z4781,Z483,Z483⟩,⟨Z1296,(R (R Z5267 u102 102) u127 127),Z1296,Z1296⟩,⟨(R u108 (R u106 Z2282 106) 108),(R Z5634 u117 117),(R u108 (R u106 Z2282 106) 108),(R u108 (R u106 Z2282 106) 108)⟩,⟨Z3521,(R (R Z7118 u28 28) u92 92),Z3521,Z3521⟩⟩,⟨⟨(R Z702 u110 110),Z4869,(R Z702 u110 110),(R Z702 u110 110)⟩,⟨Z1642,(R Z5366 u102 102),Z1642,Z1642⟩,⟨(R u121 Z2542 121),(R Z5735 u102 102),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3780,(R (R Z7357 u28 28) u92 92),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4284,(R (R (R (R Z7752 u28 28) u52 52) u92 92) u116 116),(R u65 Z67 65)⟩,⟨Z910,(R (R Z4977 u29 29) u93 93),Z910,Z910⟩,⟨(R u108 Z1862 108),Z5485,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R Z2927 u116 116),Z6719,(R Z2927 u116 116),(R Z2927 u116 116)⟩⟩,⟨⟨(R u7 Z339 7),Z4599,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u7 Z1146 7),(R Z5055 u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2080 u102 102),(R (R (R Z5568 u29 29) u93 93) u117 117),(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨Z3335,Z6937,Z3335,Z3335⟩⟩,⟨⟨(R Z540 u79 79),Z4801,(R Z540 u79 79),(R Z540 u79 79)⟩,⟨(R Z1362 u28 28),(R (R Z5309 u117 117) u127 127),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z5658 u102 102),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3577,(R (R Z7178 u28 28) u92 92),Z3577,Z3577⟩⟩,⟨⟨Z765,Z4887,Z765,Z765⟩,⟨(R u65 Z1694 65),Z5394,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2612 u116 116) u122 122),Z5789,(R (R Z2612 u116 116) u122 122),(R (R Z2612 u116 116) u122 122)⟩,⟨Z3835,Z7455,Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z4372 u29 29) u93 93),Z7777,(R Z162 u20 20)⟩,⟨Z969,Z4995,Z969,Z969⟩,⟨(R u46 Z1929 46),Z5506,(R u46 Z1929 46),(R u46 Z1929 46)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z6764,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨Z386,Z4684,Z386,Z386⟩,⟨Z1196,Z5214,Z1196,Z1196⟩,⟨(R u108 (R u106 Z2164 106) 108),(R (R Z5584 u29 29) u93 93),(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,⟨Z3385,(R (R Z6998 u28 28) u92 92),Z3385,Z3385⟩⟩,⟨⟨(R u108 Z576 108),(R (R Z4823 u29 29) u93 93),(R u108 Z576 108),(R u108 Z576 108)⟩,⟨(R Z1392 u92 92),(R (R Z5328 u29 29) u93 93),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2423,(R Z5686 u127 127),Z2423,Z2423⟩,⟨Z3639,(R (R Z7238 u28 28) u92 92),Z3639,Z3639⟩⟩,⟨⟨Z797,(R Z4903 u127 127),Z797,Z797⟩,⟨(R u106 Z1740 106),(R (R (R Z5420 u29 29) u93 93) u102 102),(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨(R Z2662 u116 116),Z5809,(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3886,(R (R Z7559 u52 52) u116 116),Z3886,Z3886⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4069,(R (R Z7658 u52 52) u116 116),(R u65 Z20 65)⟩,⟨(R u65 Z847 65),Z4944,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1799,(R Z5443 u102 102),Z1799,Z1799⟩,⟨Z2832,(R Z5832 u117 117),Z2832,Z2832⟩⟩,⟨⟨Z267,(R Z4428 u102 102),(R (R Z7835 u52 52) u116 116),Z267⟩,⟨(R (R Z1075 u93 93) u117 117),(R Z5025 u117 117),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u71 Z2012 71),(R (R Z5529 u29 29) u93 93),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R (R Z6854 u52 52) u116 116),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z452,Z4748,Z452,Z452⟩,⟨Z1232,Z5244,Z1232,Z1232⟩,⟨Z2232,Z5617,Z2232,Z2232⟩,⟨Z3470,Z7061,Z3470,Z3470⟩⟩,⟨⟨(R u46 Z670 46),Z4847,(R u46 Z670 46),(R u46 Z670 46)⟩,⟨(R (R Z1604 u79 79) u127 127),Z5350,(R (R Z1604 u79 79) u127 127),(R (R Z1604 u79 79) u127 127)⟩,⟨(R u108 Z2498 108),(R Z5723 u102 102),(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨Z3722,Z7278,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4197 u29 29) u93 93),(R (R Z7738 u28 28) u92 92),(R u1 Z38 1)⟩,⟨(R u84 Z894 84),Z4963,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R Z1840 u44 44),(R (R Z5463 u102 102) u127 127),(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨Z2888,(R Z5864 u117 117),Z2888,Z2888⟩⟩,⟨⟨(R u71 Z321 71),(R Z4527 u102 102),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1124,(R Z5041 u127 127),Z1124,Z1124⟩,⟨Z2048,(R (R Z5556 u29 29) u93 93),Z2048,Z2048⟩,⟨(R u126 Z3303 126),Z6909,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z487,(R (R Z4785 u29 29) u93 93),Z487,Z487⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5281 u117 117),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u108 Z2286 108),(R Z5639 u117 117),(R u108 Z2286 108),(R u108 Z2286 108)⟩,⟨Z3545,(R (R Z7131 u28 28) u92 92),Z3545,Z3545⟩⟩,⟨⟨(R u7 Z710 7),Z4873,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1654 u92 92),(R Z5370 u102 102),(R Z1654 u92 92),(R Z1654 u92 92)⟩,⟨Z2560,(R (R Z5739 u102 102) u117 117),Z2560,Z2560⟩,⟨Z3803,(R (R Z7413 u28 28) u92 92),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4322,(R (R (R (R Z7757 u28 28) u52 52) u92 92) u116 116),(R u65 Z71 65)⟩,⟨Z932,Z4982,Z932,Z932⟩,⟨Z1879,Z5491,Z1879,Z1879⟩,⟨(R u57 Z2939 57),Z6733,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4620 u127 127),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u71 Z1161 71),(R Z5197 u102 102),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u57 Z2095 57),(R (R Z5572 u29 29) u93 93),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3351,(R (R Z6944 u52 52) u116 116),Z3351,Z3351⟩⟩,⟨⟨(R Z545 u79 79),Z4808,(R Z545 u79 79),(R Z545 u79 79)⟩,⟨(R Z1366 u28 28),Z5314,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u62 (R u46 Z2358 46) 62),(R (R Z5662 u102 102) u127 127),(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,⟨Z3611,Z7193,Z3611,Z3611⟩⟩,⟨⟨Z774,Z4891,Z774,Z774⟩,⟨(R u65 Z1701 65),Z5398,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2635 u52 52),Z5794,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3860,Z7471,Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u84 Z179 84),(R (R Z4392 u29 29) u93 93),(R (R Z7785 u52 52) u116 116),(R u84 Z179 84)⟩,⟨(R u84 Z1008 84),Z4999,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1937,(R (R (R Z5510 u29 29) u93 93) u102 102),Z1937,Z1937⟩,⟨(R u57 Z3021 57),Z6794,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u1 Z395 1),(R Z4716 u117 117),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R Z1203 u20 20),(R Z5218 u117 117),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),Z5589,(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,⟨Z3413,Z7006,Z3413,Z3413⟩⟩,⟨⟨(R u108 Z590 108),(R Z4827 u102 102),(R u108 Z590 108),(R u108 Z590 108)⟩,⟨(R u126 Z1544 126),(R (R Z5333 u29 29) u93 93),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2432,(R Z5698 u117 117),Z2432,Z2432⟩,⟨Z3647,(R (R Z7250 u28 28) u92 92),Z3647,Z3647⟩⟩,⟨⟨Z803,Z4924,Z803,Z803⟩,⟨(R u106 Z1753 106),(R (R Z5425 u29 29) u93 93),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨Z2735,(R (R Z5813 u117 117) u127 127),Z2735,Z2735⟩,⟨Z3984,(R (R Z7594 u28 28) u92 92),Z3984,Z3984⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4080 u102 102),(R (R Z7688 u28 28) u92 92),(R u65 Z25 65)⟩,⟨(R u65 Z854 65),Z4949,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1808,(R Z5450 u117 117),Z1808,Z1808⟩,⟨Z2837,(R Z5839 u117 117),Z2837,Z2837⟩⟩,⟨⟨Z287,(R Z4455 u117 117),Z287,Z287⟩,⟨Z1082,Z5029,Z1082,Z1082⟩,⟨(R u71 Z2019 71),(R (R (R Z5534 u29 29) u93 93) u102 102),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u108 Z3103 108),(R (R Z6876 u52 52) u116 116),(R u108 Z3103 108),(R u108 Z3103 108)⟩⟩,⟨⟨Z472,Z4769,Z472,Z472⟩,⟨(R u57 Z1245 57),(R Z5257 u127 127),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u108 (R u106 Z2271 106) 108),(R Z5621 u117 117),(R u108 (R u106 Z2271 106) 108),(R u108 (R u106 Z2271 106) 108)⟩,⟨Z3489,(R (R Z7072 u28 28) u92 92),Z3489,Z3489⟩⟩,⟨⟨Z683,(R Z4852 u102 102),Z683,Z683⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5355,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2507,(R Z5727 u102 102),Z2507,Z2507⟩,⟨Z3752,Z7302,Z3752,Z3752⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4220,(R (R Z7742 u28 28) u92 92),(R u1 Z42 1)⟩,⟨(R u84 Z901 84),(R (R (R Z4968 u29 29) u93 93) u102 102),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1845,(R Z5477 u117 117),Z1845,Z1845⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),(R Z5868 u127 127),(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4539 u102 102) u117 117),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1128,(R Z5046 u127 127),Z1128,Z1128⟩,⟨Z2062,(R (R Z5560 u29 29) u93 93),Z2062,Z2062⟩,⟨(R Z3315 u127 127),Z6917,(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨Z509,Z4792,Z509,Z509⟩,⟨Z1331,Z5290,Z1331,Z1331⟩,⟨Z2295,(R Z5646 u127 127),Z2295,Z2295⟩,⟨Z3563,(R (R Z7136 u28 28) u92 92),Z3563,Z3563⟩⟩,⟨⟨(R u7 Z719 7),(R Z4879 u117 117),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1658 u92 92),Z5384,(R Z1658 u92 92),(R Z1658 u92 92)⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z5744 u102 102),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3823,(R (R Z7445 u28 28) u92 92),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4345,(R (R Z7762 u28 28) u92 92),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z942 u20 20),Z4986,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R Z1919 u102 102),Z5496,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u57 Z2947 57),Z6743,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4636 u117 117),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1169 71),Z5203,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 (R u106 Z2115 106) 121),(R (R (R Z5576 u29 29) u93 93) u127 127),(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨Z3357,(R (R Z6980 u52 52) u116 116),Z3357,Z3357⟩⟩,⟨⟨Z551,(R (R Z4813 u29 29) u93 93),Z551,Z551⟩,⟨Z1384,Z5319,Z1384,Z1384⟩,⟨(R u46 (R Z2370 u42 42) 46),Z5675,(R u46 (R Z2370 u42 42) 46),(R u46 (R Z2370 u42 42) 46)⟩,⟨Z3616,(R (R Z7200 u52 52) u116 116),Z3616,Z3616⟩⟩,⟨⟨Z779,Z4895,Z779,Z779⟩,⟨Z1712,Z5405,Z1712,Z1712⟩,⟨Z2652,(R Z5798 u117 117),Z2652,Z2652⟩,⟨Z3864,(R (R Z7502 u28 28) u92 92),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u84 Z186 84),(R (R Z4396 u29 29) u93 93),(R (R Z7796 u52 52) u116 116),(R u84 Z186 84)⟩,⟨(R (R (R u84 Z1020 84) u92 92) u116 116),(R Z5004 u102 102),(R (R (R u84 Z1020 84) u92 92) u116 116),(R (R (R u84 Z1020 84) u92 92) u116 116)⟩,⟨Z1977,(R (R Z5515 u29 29) u93 93),Z1977,Z1977⟩,⟨(R u57 Z3031 57),(R (R Z6839 u28 28) u92 92),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u65 Z421 65),Z4735,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1212,(R (R Z5223 u29 29) u93 93),Z1212,Z1212⟩,⟨(R Z2210 u44 44),(R Z5594 u117 117),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3424,(R (R Z7036 u52 52) u116 116),Z3424,Z3424⟩⟩,⟨⟨Z632,Z4833,Z632,Z632⟩,⟨Z1553,(R (R Z5337 u29 29) u93 93),Z1553,Z1553⟩,⟨(R (R Z2452 u79 79) u127 127),(R Z5702 u117 117),(R (R Z2452 u79 79) u127 127),(R (R Z2452 u79 79) u127 127)⟩,⟨Z3658,(R (R (R (R Z7255 u28 28) u52 52) u92 92) u116 116),Z3658,Z3658⟩⟩,⟨⟨(R Z807 u79 79),Z4929,(R Z807 u79 79),(R Z807 u79 79)⟩,⟨Z1765,(R (R Z5429 u29 29) u93 93),Z1765,Z1765⟩,⟨(R (R Z2744 u54 54) u61 61),Z5817,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨(R Z4006 u102 102),(R (R Z7610 u52 52) u116 116),(R Z4006 u102 102),(R Z4006 u102 102)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4028,(R (R Z7633 u28 28) u92 92),(R u1 Z7 1)⟩,⟨(R u1 Z819 1),(R Z4936 u127 127),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1782,Z5435,Z1782,Z1782⟩,⟨Z2825,(R Z5822 u127 127),Z2825,Z2825⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4411 u29 29) u93 93),(R (R Z7817 u52 52) u116 116),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1046,(R Z5009 u102 102),Z1046,Z1046⟩,⟨(R u7 Z1990 7),(R (R (R Z5521 u29 29) u93 93) u102 102),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z3047 121),(R (R Z6845 u28 28) u92 92),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4740 u102 102),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u84 Z1220 84),(R (R Z5229 u29 29) u93 93),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u108 Z2219 108),(R Z5601 u102 102),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3437,Z7047,Z3437,Z3437⟩⟩,⟨⟨Z652,(R Z4838 u102 102),Z652,Z652⟩,⟨Z1571,Z5343,Z1571,Z1571⟩,⟨Z2463,(R Z5707 u127 127),Z2463,Z2463⟩,⟨Z3672,(R (R Z7263 u52 52) u116 116),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4108 u117 117),(R (R Z7696 u28 28) u92 92),(R u65 Z30 65)⟩,⟨Z873,(R Z4955 u102 102),Z873,Z873⟩,⟨Z1817,(R Z5456 u102 102),Z1817,Z1817⟩,⟨Z2858,(R Z5848 u117 117),Z2858,Z2858⟩⟩,⟨⟨(R Z297 u102 102),(R Z4499 u117 117),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1107,Z5034,Z1107,Z1107⟩,⟨Z2030,(R (R (R Z5539 u29 29) u93 93) u102 102),Z2030,Z2030⟩,⟨(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126),(R (R Z6899 u52 52) u116 116),(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126),(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126)⟩⟩,⟨⟨(R u106 Z479 106),Z4778,(R u106 Z479 106),(R u106 Z479 106)⟩,⟨(R u121 Z1277 121),(R (R Z5264 u102 102) u117 117),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u108 (R u106 Z2279 106) 108),(R Z5631 u127 127),(R u108 (R u106 Z2279 106) 108),(R u108 (R u106 Z2279 106) 108)⟩,⟨Z3505,Z7084,Z3505,Z3505⟩⟩,⟨⟨Z692,(R Z4857 u102 102),Z692,Z692⟩,⟨Z1635,(R Z5362 u127 127),Z1635,Z1635⟩,⟨(R u57 Z2524 57),(R Z5732 u102 102),(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3775,(R (R Z7354 u28 28) u92 92),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4271 u102 102),(R (R Z7748 u28 28) u92 92),(R u65 Z64 65)⟩,⟨(R u84 Z906 84),(R (R Z4974 u29 29) u93 93),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u108 Z1855 108),Z5482,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z2924,Z6715,Z2924,Z2924⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4551 u102 102) u127 127),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1141 7),(R Z5052 u117 117),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2077 u102 102),(R (R (R Z5565 u29 29) u93 93) u127 127),(R Z2077 u102 102),(R Z2077 u102 102)⟩,⟨Z3325,Z6927,Z3325,Z3325⟩⟩,⟨⟨Z522,(R Z4798 u127 127),Z522,Z522⟩,⟨(R (R Z1340 u92 92) u122 122),Z5305,(R (R Z1340 u92 92) u122 122),(R (R Z1340 u92 92) u122 122)⟩,⟨Z2339,(R Z5655 u102 102),Z2339,Z2339⟩,⟨Z3572,(R (R Z7165 u52 52) u116 116),Z3572,Z3572⟩⟩,⟨⟨Z758,Z4884,Z758,Z758⟩,⟨Z1680,Z5390,Z1680,Z1680⟩,⟨(R (R Z2608 u116 116) u122 122),(R Z5750 u102 102),(R (R Z2608 u116 116) u122 122),(R (R Z2608 u116 116) u122 122)⟩,⟨Z3829,(R (R (R (R Z7451 u28 28) u52 52) u92 92) u116 116),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4356 u117 117),Z7771,(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z950 84),(R Z4991 u102 102),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1925,(R Z5503 u117 117),Z1925,Z1925⟩,⟨(R u121 Z2961 121),(R (R Z6754 u28 28) u92 92),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4672 u127 127),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1177,Z5210,Z1177,Z1177⟩,⟨(R u121 Z2125 121),(R (R (R Z5581 u29 29) u93 93) u117 117),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3376,(R (R Z6994 u28 28) u92 92),Z3376,Z3376⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R (R Z4820 u29 29) u93 93),(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨(R Z1389 u92 92),Z5325,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2413,Z5682,Z2413,Z2413⟩,⟨Z3632,(R (R Z7217 u28 28) u92 92),Z3632,Z3632⟩⟩,⟨⟨Z784,(R (R Z4900 u117 117) u127 127),Z784,Z784⟩,⟨(R Z1734 u42 42),(R Z5417 u127 127),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2659,Z5804,Z2659,Z2659⟩,⟨Z3881,(R (R (R (R Z7529 u28 28) u52 52) u92 92) u116 116),Z3881,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4055,(R (R (R (R Z7650 u28 28) u52 52) u92 92) u116 116),(R u1 Z17 1)⟩,⟨(R u65 Z840 65),Z4940,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1792,(R Z5439 u117 117),Z1792,Z1792⟩,⟨Z2829,(R Z5828 u117 117),Z2829,Z2829⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4416 u29 29) u93 93),Z7826,(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1072 u117 117),Z5022,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u7 Z1997 7),(R (R Z5526 u29 29) u93 93),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z3060 121),Z6849,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z441,Z4745,Z441,Z441⟩,⟨(R u84 Z1226 84),(R (R Z5233 u29 29) u93 93),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u108 Z2223 108),(R Z5605 u102 102),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3447,Z7052,Z3447,Z3447⟩⟩,⟨⟨Z663,Z4844,Z663,Z663⟩,⟨(R (R Z1600 u79 79) u93 93),Z5347,(R (R Z1600 u79 79) u93 93),(R (R Z1600 u79 79) u93 93)⟩,⟨(R u108 Z2486 108),(R Z5720 u102 102),(R u108 Z2486 108),(R u108 Z2486 108)⟩,⟨Z3691,Z7273,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4116,(R (R Z7734 u28 28) u92 92),(R u65 Z34 65)⟩,⟨(R Z887 u20 20),Z4960,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1825,(R (R Z5460 u102 102) u117 117),Z1825,Z1825⟩,⟨(R Z2876 u127 127),(R Z5857 u117 117),(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4521 u102 102),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1119,(R Z5038 u117 117),Z1119,Z1119⟩,⟨Z2043,(R (R Z5553 u29 29) u93 93),Z2043,Z2043⟩,⟨(R (R Z3234 u61 61) u64 64),Z6906,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u106 Z484 106),Z4782,(R u106 Z484 106),(R u106 Z484 106)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5277,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u108 (R u106 Z2283 106) 108),Z5636,(R u108 (R u106 Z2283 106) 108),(R u108 (R u106 Z2283 106) 108)⟩,⟨Z3524,(R (R Z7126 u52 52) u116 116),Z3524,Z3524⟩⟩,⟨⟨(R Z703 u110 110),Z4870,(R Z703 u110 110),(R Z703 u110 110)⟩,⟨Z1646,(R Z5367 u102 102),Z1646,Z1646⟩,⟨(R u121 Z2547 121),(R Z5736 u102 102),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3783,(R (R Z7359 u28 28) u92 92),Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4313 u29 29) u93 93),(R (R Z7753 u28 28) u92 92),(R u65 Z68 65)⟩,⟨Z915,(R (R (R Z4978 u29 29) u93 93) u127 127),Z915,Z915⟩,⟨(R Z1867 u116 116),Z5488,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨Z2928,Z6720,Z2928,Z2928⟩⟩,⟨⟨(R u7 Z340 7),Z4600,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1148 7),Z5193,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2081,(R (R Z5569 u29 29) u93 93),Z2081,Z2081⟩,⟨Z3337,Z6939,Z3337,Z3337⟩⟩,⟨⟨(R Z541 u79 79),(R Z4802 u102 102),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R Z1363 u28 28),Z5310,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R Z2346 u110 110) u125 125),(R (R Z5659 u102 102) u117 117),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3579,Z7179,Z3579,Z3579⟩⟩,⟨⟨Z769,(R Z4888 u127 127),Z769,Z769⟩,⟨(R u65 Z1695 65),Z5395,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2613,Z5790,Z2613,Z2613⟩,⟨Z3854,Z7456,Z3854,Z3854⟩⟩⟩,⟨⟨⟨Z163,(R (R Z4374 u29 29) u93 93),Z7779,Z163⟩,⟨(R u84 Z997 84),Z4996,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1931,(R Z5507 u127 127),Z1931,Z1931⟩,⟨Z3018,(R (R Z6769 u28 28) u92 92),Z3018,Z3018⟩⟩,⟨⟨Z387,Z4688,Z387,Z387⟩,⟨Z1197,Z5215,Z1197,Z1197⟩,⟨(R u108 (R u106 Z2166 106) 108),(R (R (R Z5585 u29 29) u93 93) u127 127),(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,⟨Z3386,(R (R (R (R Z6999 u28 28) u52 52) u92 92) u116 116),Z3386,Z3386⟩⟩,⟨⟨(R u108 Z579 108),(R (R Z4824 u29 29) u93 93),(R u108 Z579 108),(R u108 Z579 108)⟩,⟨(R u126 Z1539 126),(R (R (R Z5329 u29 29) u93 93) u102 102),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2425,Z5691,Z2425,Z2425⟩,⟨Z3641,(R (R Z7246 u52 52) u116 116),Z3641,Z3641⟩⟩,⟨⟨Z798,Z4921,Z798,Z798⟩,⟨Z1741,(R (R Z5422 u29 29) u93 93),Z1741,Z1741⟩,⟨(R Z2663 u116 116),(R Z5810 u127 127),(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3895,(R (R Z7590 u28 28) u92 92),Z3895,Z3895⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4071,(R (R Z7671 u52 52) u116 116),(R u65 Z21 65)⟩,⟨(R u65 Z849 65),Z4945,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1802,Z5445,Z1802,Z1802⟩,⟨Z2833,(R (R Z5834 u117 117) u127 127),Z2833,Z2833⟩⟩,⟨⟨Z268,Z4447,(R (R Z7842 u52 52) u116 116),Z268⟩,⟨Z1076,Z5026,Z1076,Z1076⟩,⟨(R u71 Z2013 71),(R (R Z5530 u29 29) u93 93),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R Z6861 u52 52) u116 116),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z454,Z4749,Z454,Z454⟩,⟨Z1235,(R Z5247 u102 102),Z1235,Z1235⟩,⟨Z2241,Z5618,Z2241,Z2241⟩,⟨Z3471,Z7063,Z3471,Z3471⟩⟩,⟨⟨Z679,(R Z4848 u127 127),Z679,Z679⟩,⟨(R (R (R Z1605 u79 79) u93 93) u127 127),(R Z5351 u127 127),(R (R (R Z1605 u79 79) u93 93) u127 127),(R (R (R Z1605 u79 79) u93 93) u127 127)⟩,⟨(R u108 Z2499 108),(R (R Z5724 u102 102) u127 127),(R u108 Z2499 108),(R u108 Z2499 108)⟩,⟨Z3742,(R (R Z7285 u52 52) u116 116),Z3742,Z3742⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4199 u29 29) u93 93),(R (R (R (R Z7739 u28 28) u52 52) u92 92) u116 116),(R u1 Z39 1)⟩,⟨Z895,(R Z4965 u127 127),Z895,Z895⟩,⟨(R (R Z1842 u44 44) u52 52),Z5474,(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R Z5865 u117 117) u127 127),(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4528 u102 102),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1125,Z5042,Z1125,Z1125⟩,⟨Z2049,(R (R Z5557 u29 29) u93 93),Z2049,Z2049⟩,⟨(R u126 Z3304 126),Z6911,(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨Z497,Z4787,Z497,Z497⟩,⟨Z1319,(R Z5284 u127 127),Z1319,Z1319⟩,⟨(R u108 Z2287 108),Z5640,(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨Z3546,(R (R Z7132 u28 28) u92 92),Z3546,Z3546⟩⟩,⟨⟨(R u7 Z713 7),Z4874,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1655 u92 92),(R (R Z5372 u102 102) u127 127),(R Z1655 u92 92),(R Z1655 u92 92)⟩,⟨Z2570,(R Z5740 u102 102),Z2570,Z2570⟩,⟨Z3805,Z7429,Z3805,Z3805⟩⟩⟩,⟨⟨⟨Z87,Z4334,(R (R Z7758 u28 28) u92 92),Z87⟩,⟨Z935,Z4983,Z935,Z935⟩,⟨Z1893,(R Z5493 u127 127),Z1893,Z1893⟩,⟨(R u57 Z2941 57),(R (R Z6738 u28 28) u92 92),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z344 7),Z4621,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u71 Z1163 71),Z5199,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u57 Z2097 57),(R (R (R Z5573 u29 29) u93 93) u117 117),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3352,Z6945,Z3352,Z3352⟩⟩,⟨⟨Z546,(R Z4809 u117 117),Z546,Z546⟩,⟨Z1378,Z5315,Z1378,Z1378⟩,⟨(R u62 (R u46 Z2362 46) 62),Z5672,(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,⟨Z3613,Z7196,Z3613,Z3613⟩⟩,⟨⟨Z775,Z4892,Z775,Z775⟩,⟨(R u65 Z1703 65),Z5400,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2637 u52 52),(R Z5795 u127 127),(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3861,(R (R Z7472 u52 52) u116 116),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),(R (R Z4393 u29 29) u93 93),Z7788,(R u84 Z181 84)⟩,⟨(R (R u84 Z1017 84) u92 92),Z5000,(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,⟨(R u46 Z1939 46),(R (R Z5512 u29 29) u93 93),(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨(R u57 Z3022 57),Z6795,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u1 Z398 1),Z4724,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1205 u20 20),Z5219,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2189,Z5591,Z2189,Z2189⟩,⟨Z3415,(R (R Z7007 u52 52) u116 116),Z3415,Z3415⟩⟩,⟨⟨(R Z593 u92 92),Z4829,(R Z593 u92 92),(R Z593 u92 92)⟩,⟨(R u126 Z1545 126),(R (R Z5334 u29 29) u93 93),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2438,Z5699,Z2438,Z2438⟩,⟨Z3649,(R (R Z7251 u28 28) u92 92),Z3649,Z3649⟩⟩,⟨⟨Z804,Z4925,Z804,Z804⟩,⟨Z1754,(R (R Z5426 u29 29) u93 93),Z1754,Z1754⟩,⟨(R (R Z2740 u54 54) u61 61),Z5814,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨(R (R Z3994 u29 29) u93 93),(R (R (R (R Z7595 u28 28) u52 52) u92 92) u116 116),(R (R Z3994 u29 29) u93 93),(R (R Z3994 u29 29) u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4092,(R (R Z7690 u28 28) u92 92),(R u65 Z26 65)⟩,⟨(R u65 Z856 65),(R Z4951 u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1813,Z5451,Z1813,Z1813⟩,⟨Z2838,Z5840,Z2838,Z2838⟩⟩,⟨⟨Z290,Z4459,Z290,Z290⟩,⟨Z1088,Z5030,Z1088,Z1088⟩,⟨(R u71 Z2021 71),(R (R (R Z5535 u29 29) u93 93) u102 102),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R (R Z3119 u92 92) u116 116) u122 122),(R (R Z6881 u52 52) u116 116),(R (R (R Z3119 u92 92) u116 116) u122 122),(R (R (R Z3119 u92 92) u116 116) u122 122)⟩⟩,⟨⟨(R u106 Z473 106),(R (R Z4770 u29 29) u93 93),(R u106 Z473 106),(R u106 Z473 106)⟩,⟨(R u121 Z1265 121),(R Z5259 u102 102),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u108 (R u106 Z2272 106) 108),Z5622,(R u108 (R u106 Z2272 106) 108),(R u108 (R u106 Z2272 106) 108)⟩,⟨Z3498,Z7073,Z3498,Z3498⟩⟩,⟨⟨Z684,(R Z4853 u102 102),Z684,Z684⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5357,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2509 57),(R (R Z5728 u102 102) u117 117),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3754,(R (R Z7305 u52 52) u116 116),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4259 u29 29) u93 93),(R (R Z7743 u28 28) u92 92),(R u1 Z43 1)⟩,⟨(R u84 Z902 84),(R (R Z4970 u29 29) u93 93),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u108 Z1846 108),Z5478,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2908,(R Z5869 u117 117),Z2908,Z2908⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4540 u102 102) u117 117),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1132 7),(R Z5047 u117 117),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2064,(R (R Z5561 u29 29) u93 93),Z2064,Z2064⟩,⟨Z3317,Z6920,Z3317,Z3317⟩⟩,⟨⟨Z514,Z4793,Z514,Z514⟩,⟨(R (R Z1336 u92 92) u122 122),(R Z5291 u127 127),(R (R Z1336 u92 92) u122 122),(R (R Z1336 u92 92) u122 122)⟩,⟨(R u46 Z2296 46),(R Z5647 u117 117),(R u46 Z2296 46),(R u46 Z2296 46)⟩,⟨Z3564,Z7152,Z3564,Z3564⟩⟩,⟨⟨(R u7 Z720 7),Z4880,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1659,Z5385,Z1659,Z1659⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R Z5746 u102 102) u127 127),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3824,(R (R Z7446 u28 28) u92 92),Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4347,(R (R (R (R Z7766 u28 28) u52 52) u92 92) u116 116),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z944 84),(R Z4987 u117 117),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R (R Z1920 u102 102) u117 117),(R Z5498 u127 127),(R (R Z1920 u102 102) u117 117),(R (R Z1920 u102 102) u117 117)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6745,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u71 Z364 71),Z4637,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u71 Z1171 71),Z5206,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 (R u106 Z2117 106) 121),(R (R (R Z5577 u29 29) u93 93) u117 117),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨Z3359,(R (R Z6982 u28 28) u92 92),Z3359,Z3359⟩⟩,⟨⟨Z557,(R (R Z4814 u29 29) u93 93),Z557,Z557⟩,⟨Z1385,Z5320,Z1385,Z1385⟩,⟨Z2401,(R Z5676 u117 117),Z2401,Z2401⟩,⟨Z3617,Z7203,Z3617,Z3617⟩⟩,⟨⟨Z780,Z4896,Z780,Z780⟩,⟨Z1715,(R Z5407 u127 127),Z1715,Z1715⟩,⟨Z2655,Z5799,Z2655,Z2655⟩,⟨Z3866,(R (R Z7510 u52 52) u116 116),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u84 Z187 84),(R (R Z4399 u29 29) u93 93),(R (R Z7801 u52 52) u116 116),(R u84 Z187 84)⟩,⟨(R (R (R u84 Z1021 84) u92 92) u116 116),(R Z5005 u102 102),(R (R (R u84 Z1021 84) u92 92) u116 116),(R (R (R u84 Z1021 84) u92 92) u116 116)⟩,⟨(R u7 Z1981 7),(R (R Z5516 u29 29) u93 93),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z3032 57),(R (R Z6840 u28 28) u92 92),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u65 Z422 65),Z4736,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u84 Z1213 84),(R (R (R Z5224 u29 29) u93 93) u102 102),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R Z2212 u44 44),Z5595,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3425,Z7041,Z3425,Z3425⟩⟩,⟨⟨(R (R Z646 u79 79) u93 93),(R Z4834 u117 117),(R (R Z646 u79 79) u93 93),(R (R Z646 u79 79) u93 93)⟩,⟨Z1558,(R (R Z5338 u29 29) u93 93),Z1558,Z1558⟩,⟨(R (R Z2453 u79 79) u127 127),(R Z5703 u117 117),(R (R Z2453 u79 79) u127 127),(R (R Z2453 u79 79) u127 127)⟩,⟨Z3661,(R (R Z7256 u28 28) u92 92),Z3661,Z3661⟩⟩,⟨⟨(R Z808 u79 79),Z4932,(R Z808 u79 79),(R Z808 u79 79)⟩,⟨Z1767,(R (R (R Z5430 u29 29) u93 93) u127 127),Z1767,Z1767⟩,⟨(R u126 Z2809 126),Z5818,(R u126 Z2809 126),(R u126 Z2809 126)⟩,⟨Z4014,Z7613,Z4014,Z4014⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z4039,(R (R Z7641 u52 52) u116 116),(R u1 Z13 1)⟩,⟨(R u1 Z823 1),Z4937,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1787,Z5436,Z1787,Z1787⟩,⟨Z2826,(R Z5824 u117 117),Z2826,Z2826⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4412 u29 29) u93 93),(R (R Z7821 u52 52) u116 116),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1049 u29 29),(R Z5010 u102 102),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R u7 Z1993 7),(R (R Z5523 u29 29) u93 93),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z3048 121),(R (R (R (R Z6846 u28 28) u52 52) u92 92) u116 116),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u65 Z431 65),Z4742,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u84 Z1221 84),(R (R Z5230 u29 29) u93 93),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u108 Z2220 108),(R Z5602 u102 102),(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨Z3443,Z7048,Z3443,Z3443⟩⟩,⟨⟨Z653,Z4841,Z653,Z653⟩,⟨(R Z1574 u29 29),Z5344,(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨(R u46 Z2469 46),(R Z5717 u102 102),(R u46 Z2469 46),(R u46 Z2469 46)⟩,⟨Z3674,Z7266,Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4109,(R (R Z7716 u52 52) u116 116),(R u65 Z31 65)⟩,⟨Z881,Z4957,Z881,Z881⟩,⟨Z1818,(R Z5457 u102 102),Z1818,Z1818⟩,⟨(R (R Z2872 u117 117) u127 127),Z5850,(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩⟩,⟨⟨(R Z298 u102 102),Z4506,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1108,(R Z5035 u127 127),Z1108,Z1108⟩,⟨Z2036,(R (R (R Z5540 u29 29) u93 93) u102 102),Z2036,Z2036⟩,⟨Z3231,Z6902,Z3231,Z3231⟩⟩,⟨⟨Z480,Z4779,Z480,Z480⟩,⟨(R Z1282 u93 93),(R Z5265 u102 102),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R u108 (R u106 Z2280 106) 108),Z5632,(R u108 (R u106 Z2280 106) 108),(R u108 (R u106 Z2280 106) 108)⟩,⟨Z3517,Z7107,Z3517,Z3517⟩⟩,⟨⟨(R Z700 u110 110),(R (R Z4858 u102 102) u127 127),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨Z1640,(R Z5364 u102 102),Z1640,Z1640⟩,⟨(R u121 Z2535 121),(R Z5733 u102 102),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3776,(R (R Z7355 u28 28) u92 92),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4272 u102 102),(R (R Z7749 u28 28) u92 92),(R u65 Z65 65)⟩,⟨Z907,(R (R (R Z4975 u29 29) u93 93) u117 117),Z907,Z907⟩,⟨Z1857,Z5483,Z1857,Z1857⟩,⟨(R Z2925 u116 116),Z6716,(R Z2925 u116 116),(R Z2925 u116 116)⟩⟩,⟨⟨(R u7 Z337 7),Z4592,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1143 7),(R (R Z5053 u117 117) u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2078 u102 102),(R (R Z5566 u29 29) u93 93),(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨Z3326,Z6934,Z3326,Z3326⟩⟩,⟨⟨Z529,(R (R Z4799 u29 29) u93 93),Z529,Z529⟩,⟨Z1341,(R Z5306 u127 127),Z1341,Z1341⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z5656 u102 102),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3574,(R (R Z7170 u52 52) u116 116),Z3574,Z3574⟩⟩,⟨⟨Z759,(R Z4885 u117 117),Z759,Z759⟩,⟨(R u65 Z1689 65),Z5391,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2610 u116 116) u122 122),(R (R Z5751 u102 102) u127 127),(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩,⟨Z3830,(R (R Z7452 u28 28) u92 92),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4359,Z7773,(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z952 84),Z4993,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u46 Z1926 46),(R Z5504 u117 117),(R u46 Z1926 46),(R u46 Z1926 46)⟩,⟨(R u121 Z2962 121),Z6759,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4679 u117 117),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1182,(R Z5211 u102 102),Z1182,Z1182⟩,⟨(R u121 Z2126 121),(R (R (R Z5582 u29 29) u93 93) u117 117),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3382,(R (R Z6995 u28 28) u92 92),Z3382,Z3382⟩⟩,⟨⟨Z573,(R (R Z4821 u29 29) u93 93),Z573,Z573⟩,⟨(R Z1390 u92 92),(R Z5326 u127 127),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2418,(R Z5683 u117 117),Z2418,Z2418⟩,⟨Z3633,Z7227,Z3633,Z3633⟩⟩,⟨⟨Z795,Z4901,Z795,Z795⟩,⟨Z1735,(R (R Z5418 u29 29) u93 93),Z1735,Z1735⟩,⟨(R Z2660 u116 116),(R Z5806 u127 127),(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3883,(R (R Z7530 u28 28) u92 92),Z3883,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4064,(R (R Z7651 u28 28) u92 92),(R u1 Z18 1)⟩,⟨(R u65 Z843 65),(R Z4941 u102 102),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1794,Z5440,Z1794,Z1794⟩,⟨Z2830,Z5829,Z2830,Z2830⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R (R Z4420 u29 29) u93 93) u127 127),(R (R Z7830 u52 52) u116 116),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R Z1073 u93 93) u117 117),Z5023,(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R u71 Z2007 71),(R (R Z5527 u29 29) u93 93),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R Z3069 u127 127),Z6851,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨Z443,Z4746,Z443,Z443⟩,⟨(R u84 Z1227 84),(R (R (R Z5234 u29 29) u93 93) u127 127),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u108 Z2224 108),(R Z5606 u102 102),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3449,(R (R Z7058 u28 28) u92 92),Z3449,Z3449⟩⟩,⟨⟨(R u46 Z665 46),(R Z4845 u117 117),(R u46 Z665 46),(R u46 Z665 46)⟩,⟨(R (R (R Z1602 u79 79) u93 93) u127 127),(R Z5348 u117 117),(R (R (R Z1602 u79 79) u93 93) u127 127),(R (R (R Z1602 u79 79) u93 93) u127 127)⟩,⟨(R u108 Z2487 108),(R (R Z5721 u102 102) u117 117),(R u108 Z2487 108),(R u108 Z2487 108)⟩,⟨Z3696,Z7275,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4193,(R (R Z7735 u28 28) u92 92),(R u1 Z36 1)⟩,⟨(R u84 Z891 84),Z4961,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1831,(R Z5461 u102 102),Z1831,Z1831⟩,⟨(R (R Z2877 u117 117) u127 127),(R Z5858 u117 117),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4524 u102 102),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1121,Z5039,Z1121,Z1121⟩,⟨Z2044,(R (R Z5554 u29 29) u93 93),Z2044,Z2044⟩,⟨(R u126 Z3301 126),(R (R Z6907 u28 28) u92 92),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨(R u106 Z485 106),(R Z4783 u127 127),(R u106 Z485 106),(R u106 Z485 106)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5279,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u108 (R u106 Z2284 106) 108),(R Z5637 u127 127),(R u108 (R u106 Z2284 106) 108),(R u108 (R u106 Z2284 106) 108)⟩,⟨Z3528,(R (R Z7128 u28 28) u92 92),Z3528,Z3528⟩⟩,⟨⟨(R Z704 u110 110),Z4871,(R Z704 u110 110),(R Z704 u110 110)⟩,⟨Z1652,(R Z5368 u102 102),Z1652,Z1652⟩,⟨(R u121 Z2548 121),(R (R Z5737 u102 102) u127 127),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3784,(R (R (R (R Z7360 u28 28) u52 52) u92 92) u116 116),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4315 u29 29) u93 93),(R (R Z7754 u28 28) u92 92),(R u65 Z69 65)⟩,⟨Z917,Z4979,Z917,Z917⟩,⟨Z1871,Z5489,Z1871,Z1871⟩,⟨(R Z2929 u116 116),Z6731,(R Z2929 u116 116),(R Z2929 u116 116)⟩⟩,⟨⟨(R u7 Z341 7),Z4609,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u7 Z1149 7),(R (R Z5194 u29 29) u93 93),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2082 u102 102),(R (R Z5570 u29 29) u93 93),(R Z2082 u102 102),(R Z2082 u102 102)⟩,⟨Z3339,Z6940,Z3339,Z3339⟩⟩,⟨⟨Z543,Z4806,Z543,Z543⟩,⟨(R Z1364 u28 28),(R Z5312 u127 127),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u62 (R u46 Z2351 46) 62),(R Z5660 u102 102),(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3609,Z7185,Z3609,Z3609⟩⟩,⟨⟨Z770,Z4889,Z770,Z770⟩,⟨(R u65 Z1698 65),(R Z5396 u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2632,Z5791,Z2632,Z2632⟩,⟨Z3858,(R (R Z7459 u52 52) u116 116),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z4376 u29 29) u93 93),(R (R Z7780 u52 52) u116 116),(R Z164 u20 20)⟩,⟨(R u84 Z999 84),Z4997,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u46 Z1933 46),(R Z5508 u127 127),(R u46 Z1933 46),(R u46 Z1933 46)⟩,⟨(R u57 Z3019 57),(R (R Z6783 u28 28) u92 92),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4691 u127 127),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1198,Z5216,Z1198,Z1198⟩,⟨(R u106 Z2171 106),(R (R (R Z5586 u29 29) u93 93) u127 127),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z3388,(R (R Z7000 u28 28) u92 92),Z3388,Z3388⟩⟩,⟨⟨Z583,(R (R (R Z4825 u29 29) u93 93) u127 127),Z583,Z583⟩,⟨(R u126 Z1541 126),(R (R Z5331 u29 29) u93 93),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2426,(R Z5692 u127 127),Z2426,Z2426⟩,⟨Z3642,(R (R Z7248 u28 28) u92 92),Z3642,Z3642⟩⟩,⟨⟨Z799,Z4922,Z799,Z799⟩,⟨(R u106 Z1746 106),(R (R Z5423 u29 29) u93 93),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R Z2664 u116 116),(R Z5811 u117 117),(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3915,(R (R Z7591 u28 28) u92 92),Z3915,Z3915⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4077 u102 102),(R (R Z7676 u52 52) u116 116),(R u65 Z22 65)⟩,⟨(R u65 Z851 65),Z4946,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1803,Z5446,Z1803,Z1803⟩,⟨Z2834,(R Z5836 u127 127),Z2834,Z2834⟩⟩,⟨⟨Z269,Z4449,(R (R Z7846 u52 52) u116 116),Z269⟩,⟨Z1077,Z5027,Z1077,Z1077⟩,⟨(R u71 Z2016 71),(R (R (R Z5531 u29 29) u93 93) u127 127),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z6866,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R Z462 u42 42),(R Z4750 u127 127),(R Z462 u42 42),(R Z462 u42 42)⟩,⟨(R u57 Z1239 57),Z5249,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u108 (R u106 Z2269 106) 108),Z5619,(R u108 (R u106 Z2269 106) 108),(R u108 (R u106 Z2269 106) 108)⟩,⟨Z3472,Z7065,Z3472,Z3472⟩⟩,⟨⟨Z680,(R Z4850 u102 102),Z680,Z680⟩,⟨Z1606,(R Z5352 u102 102),Z1606,Z1606⟩,⟨Z2500,(R Z5725 u102 102),Z2500,Z2500⟩,⟨Z3743,Z7298,Z3743,Z3743⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4200 u29 29) u93 93),(R (R Z7740 u28 28) u92 92),(R u1 Z40 1)⟩,⟨Z897,(R (R Z4966 u29 29) u93 93),Z897,Z897⟩,⟨(R (R Z1843 u44 44) u52 52),Z5475,(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z5866,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4531 u102 102),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1126,(R Z5043 u117 117),Z1126,Z1126⟩,⟨Z2052,(R (R (R Z5558 u29 29) u93 93) u127 127),Z2052,Z2052⟩,⟨(R u126 Z3305 126),Z6912,(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨Z500,(R Z4788 u102 102),Z500,Z500⟩,⟨Z1320,Z5285,Z1320,Z1320⟩,⟨(R u108 Z2288 108),(R Z5642 u127 127),(R u108 Z2288 108),(R u108 Z2288 108)⟩,⟨Z3547,(R (R Z7134 u28 28) u92 92),Z3547,Z3547⟩⟩,⟨⟨(R u7 Z714 7),(R Z4875 u127 127),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1656,Z5382,Z1656,Z1656⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R Z5742 u102 102) u127 127),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3806,(R (R Z7442 u52 52) u116 116),Z3806,Z3806⟩⟩⟩,⟨⟨⟨Z88,Z4335,(R (R Z7760 u28 28) u92 92),Z88⟩,⟨(R Z938 u20 20),Z4984,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1894,Z5494,Z1894,Z1894⟩,⟨(R u57 Z2945 57),Z6741,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z361 71),Z4624,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u71 Z1165 71),Z5201,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u57 Z2099 57),(R (R Z5574 u29 29) u93 93),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3353,(R (R Z6957 u52 52) u116 116),Z3353,Z3353⟩⟩,⟨⟨Z547,Z4810,Z547,Z547⟩,⟨Z1379,(R Z5316 u102 102),Z1379,Z1379⟩,⟨(R u62 (R u46 Z2364 46) 62),Z5673,(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨Z3614,Z7197,Z3614,Z3614⟩⟩,⟨⟨Z776,(R Z4893 u127 127),Z776,Z776⟩,⟨(R u65 Z1704 65),(R Z5402 u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2638 u52 52),Z5796,(R Z2638 u52 52),(R Z2638 u52 52)⟩,⟨Z3862,Z7478,Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),(R (R Z4394 u29 29) u93 93),(R (R Z7789 u52 52) u116 116),(R u84 Z183 84)⟩,⟨(R (R (R u84 Z1018 84) u92 92) u116 116),(R Z5001 u127 127),(R (R (R u84 Z1018 84) u92 92) u116 116),(R (R (R u84 Z1018 84) u92 92) u116 116)⟩,⟨(R u46 Z1942 46),(R (R Z5513 u29 29) u93 93),(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨(R u57 Z3029 57),(R (R Z6808 u28 28) u92 92),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4732 u127 127),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1207 u20 20),(R Z5221 u127 127),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2204,Z5592,Z2204,Z2204⟩,⟨Z3417,Z7017,Z3417,Z3417⟩⟩,⟨⟨(R Z620 u29 29),Z4831,(R Z620 u29 29),(R Z620 u29 29)⟩,⟨(R u126 Z1546 126),(R (R Z5335 u29 29) u93 93),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R (R Z2450 u79 79) u127 127),Z5700,(R (R Z2450 u79 79) u127 127),(R (R Z2450 u79 79) u127 127)⟩,⟨Z3653,(R (R Z7252 u28 28) u92 92),Z3653,Z3653⟩⟩,⟨⟨(R Z805 u79 79),(R Z4926 u102 102),(R Z805 u79 79),(R Z805 u79 79)⟩,⟨(R u106 Z1758 106),(R (R (R Z5427 u29 29) u93 93) u117 117),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z5815 u127 127),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z4002,(R (R Z7596 u28 28) u92 92),Z4002,Z4002⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4098,(R (R Z7692 u28 28) u92 92),(R u65 Z27 65)⟩,⟨Z859,(R (R Z4952 u29 29) u93 93),Z859,Z859⟩,⟨Z1814,Z5452,Z1814,Z1814⟩,⟨Z2840,(R Z5842 u127 127),Z2840,Z2840⟩⟩,⟨⟨Z294,(R Z4470 u102 102),Z294,Z294⟩,⟨(R (R Z1100 u30 30) u54 54),Z5031,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u71 Z2022 71),(R (R (R Z5536 u29 29) u93 93) u102 102),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u126 Z3201 126),(R (R Z6883 u52 52) u116 116),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u106 Z476 106),Z4772,(R u106 Z476 106),(R u106 Z476 106)⟩,⟨(R u121 Z1270 121),(R Z5260 u102 102),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u108 Z2273 108),Z5625,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨Z3500,Z7077,Z3500,Z3500⟩⟩,⟨⟨Z686,(R Z4854 u102 102),Z686,Z686⟩,⟨(R (R Z1630 u30 30) u64 64),Z5358,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R u57 Z2512 57),(R Z5729 u102 102),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3756,(R (R Z7341 u52 52) u116 116),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4265,(R (R Z7745 u28 28) u92 92),(R u1 Z45 1)⟩,⟨(R u84 Z903 84),(R (R Z4971 u29 29) u93 93),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u108 Z1849 108),Z5479,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨Z2913,(R (R Z5871 u117 117) u127 127),Z2913,Z2913⟩⟩,⟨⟨(R u71 Z332 71),(R Z4544 u102 102),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1135 7),Z5048,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2073,(R (R (R Z5562 u29 29) u93 93) u117 117),Z2073,Z2073⟩,⟨Z3318,(R (R Z6922 u28 28) u92 92),Z3318,Z3318⟩⟩,⟨⟨Z515,Z4794,Z515,Z515⟩,⟨(R (R Z1337 u92 92) u122 122),(R Z5297 u127 127),(R (R Z1337 u92 92) u122 122),(R (R Z1337 u92 92) u122 122)⟩,⟨(R u46 Z2297 46),(R Z5648 u117 117),(R u46 Z2297 46),(R u46 Z2297 46)⟩,⟨Z3566,Z7153,Z3566,Z3566⟩⟩,⟨⟨(R u7 Z722 7),Z4881,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u1 Z1663 1),Z5387,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2596,(R (R Z5747 u102 102) u117 117),Z2596,Z2596⟩,⟨Z3826,(R (R Z7447 u28 28) u92 92),Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4350,(R (R Z7767 u28 28) u92 92),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z945 84),Z4988,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R (R Z1921 u102 102) u117 117),(R Z5499 u117 117),(R (R Z1921 u102 102) u117 117),(R (R Z1921 u102 102) u117 117)⟩,⟨(R u121 Z2955 121),(R (R Z6746 u52 52) u116 116),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z365 71),Z4644,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u71 Z1172 71),(R Z5207 u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 (R u106 Z2119 106) 121),(R (R Z5578 u29 29) u93 93),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨Z3372,(R (R Z6990 u52 52) u116 116),Z3372,Z3372⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R (R (R Z4815 u29 29) u93 93) u102 102),(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨Z1386,Z5321,Z1386,Z1386⟩,⟨Z2402,Z5678,Z2402,Z2402⟩,⟨Z3619,Z7204,Z3619,Z3619⟩⟩,⟨⟨Z781,(R Z4897 u127 127),Z781,Z781⟩,⟨Z1718,Z5409,Z1718,Z1718⟩,⟨Z2656,Z5800,Z2656,Z2656⟩,⟨Z3868,(R (R Z7520 u52 52) u116 116),Z3868,Z3868⟩⟩⟩,⟨⟨⟨Z189,(R (R Z4400 u29 29) u93 93),(R (R Z7806 u52 52) u116 116),Z189⟩,⟨(R (R (R u84 Z1022 84) u92 92) u116 116),(R Z5006 u102 102),(R (R (R u84 Z1022 84) u92 92) u116 116),(R (R (R u84 Z1022 84) u92 92) u116 116)⟩,⟨(R u7 Z1984 7),(R (R (R Z5517 u29 29) u93 93) u117 117),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z3033 57),(R (R Z6841 u28 28) u92 92),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4737 u29 29) u93 93),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u84 Z1215 84),(R (R Z5226 u29 29) u93 93),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R Z2213 u44 44),Z5596,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3427,Z7042,Z3427,Z3427⟩⟩,⟨⟨(R (R Z649 u79 79) u93 93),Z4835,(R (R Z649 u79 79) u93 93),(R (R Z649 u79 79) u93 93)⟩,⟨Z1559,(R (R (R Z5339 u29 29) u93 93) u127 127),Z1559,Z1559⟩,⟨Z2454,(R (R Z5704 u117 117) u127 127),Z2454,Z2454⟩,⟨Z3663,Z7259,Z3663,Z3663⟩⟩,⟨⟨(R Z809 u79 79),(R Z4933 u117 117),(R Z809 u79 79),(R Z809 u79 79)⟩,⟨Z1770,Z5431,Z1770,Z1770⟩,⟨(R u126 Z2813 126),(R Z5819 u117 117),(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨Z4020,(R (R Z7616 u52 52) u116 116),Z4020,Z4020⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31355 ok31355)
