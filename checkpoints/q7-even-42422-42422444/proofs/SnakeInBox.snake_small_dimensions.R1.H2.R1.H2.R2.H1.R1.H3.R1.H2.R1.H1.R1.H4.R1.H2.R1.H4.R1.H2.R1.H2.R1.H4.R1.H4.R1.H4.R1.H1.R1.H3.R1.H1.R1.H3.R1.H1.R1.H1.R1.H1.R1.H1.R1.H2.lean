import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s31670 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1026906486276390940) (lf 765703198936973348) (lf 155653)) (node (lf 10920940896786177097736) (lf 774704906270769180) (lf 10920940896786177097736) (lf 10920940896786177097736)) (node (lf 1062962225558880396) (lf 981902374967394390) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 2056371) (lf 693629111553441800) (lf 2056371) (lf 2056371))) (node (node (lf 614411) (lf 918844284475113544) (lf 999890383721447462) (lf 614411)) (node (lf 12148170899) (lf 981879283881033772) (lf 12148170899) (lf 12148170899)) (node (lf 52232641470535) (lf 1103483073171226636) (lf 52232641470535) (lf 52232641470535)) (node (lf 3211529) (lf 8191237149027105013768) (lf 3211529) (lf 3211529))) (node (node (lf 7748434236364146507923) (lf 116558702215196) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 34638576148527) (lf 954863185017077814) (lf 34638576148527) (lf 34638576148527)) (node (lf 122610245099679) (lf 16844980256) (lf 122610245099679) (lf 122610245099679)) (node (lf 3473723) (lf 7969759128750899150860) (lf 3473723) (lf 3473723))) (node (node (lf 2214846487) (lf 126456722931776) (lf 2214846487) (lf 2214846487)) (node (lf 98531217785703672605851654) (lf 8412697187890150195264) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 61030076604459) (lf 138001460543550) (lf 61030076604459) (lf 61030076604459)) (node (lf 3457387) (lf 855765300040679444) (lf 3457387) (lf 3457387)))) (node (node (node (lf 1597573) (lf 94567328989228) (lf 855780690384781348) (lf 1597573)) (node (lf 26941055131661) (lf 864776897476165660) (lf 26941055131661) (lf 26941055131661)) (node (lf 16040714443) (lf 8855473108646722584676) (lf 16040714443) (lf 16040714443)) (node (lf 8523800631) (lf 792708304429416456) (lf 8523800631) (lf 8523800631))) (node (node (lf 112711552966797) (lf 1117004867103031372) (lf 7231979461982978293816) (lf 112711552966797)) (node (lf 34638441930775) (lf 1080962874132086836) (lf 34638441930775) (lf 34638441930775)) (node (lf 12691900403601495457864) (lf 1130511268542185492) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 3178773) (lf 666609712812425228) (lf 3178773) (lf 3178773))) (node (node (lf 954862087049461892) (lf 119858310889516) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 4362592305) (lf 9150666024534118629430) (lf 4362592305) (lf 4362592305)) (node (lf 15504007331) (lf 138003608223780) (lf 15504007331) (lf 15504007331)) (node (lf 3342663) (lf 693635708891643924) (lf 3342663) (lf 3342663))) (node (node (lf 10625612834976808796176) (lf 117661435084876) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 44535120437257) (lf 105561572851776) (lf 44535120437257) (lf 44535120437257)) (node (lf 62129856897103) (lf 16442523718) (lf 62129856897103) (lf 62129856897103)) (node (lf 3506553) (lf 999880488116797460) (lf 3506553) (lf 3506553)))) (node (node (node (lf 4630585349) (lf 98964502642699) (lf 122052770775076) (lf 4630585349)) (node (lf 4228259887) (lf 1035913683316555804) (lf 4228259887) (lf 4228259887)) (node (lf 14295916739) (lf 1130480481410842632) (lf 14295916739) (lf 14295916739)) (node (lf 136905708437688) (lf 7453232278088559411208) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 1695879) (lf 1117012562409111563) (lf 104460584615998) (lf 1695879)) (node (lf 7010591510958326464662) (lf 981883681927544884) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1558297154224275530) (lf 137998776188950) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3277089) (lf 693631310845132812) (lf 3277089) (lf 3277089))) (node (node (lf 32437673631771) (lf 131953475846196) (lf 32437673631771) (lf 32437673631771)) (node (lf 14161633475) (lf 109959619084346) (lf 14161633475) (lf 14161633475)) (node (lf 61029942616135) (lf 1130500274902138922) (lf 61029942616135) (lf 61029942616135)) (node (lf 3424597) (lf 81368558338068) (lf 3424597) (lf 3424597))) (node (node (lf 6778363941) (lf 125358687682646) (lf 6778363941) (lf 6778363941)) (node (lf 1663051) (lf 1080973869248757832) (lf 1663051) (lf 1663051)) (node (lf 1974385) (lf 5534653800828964536328) (lf 1974385) (lf 1974385)) (node (lf 13422878792) (lf 909809595080851478) (lf 13422878792) (lf 13422878792)))) (node (node (node (lf 581639) (lf 9329000506) (lf 7969822193439333613606) (lf 581639)) (node (lf 91882494649641645491191824) (lf 819749698637578284) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 1531272257522401300) (lf 137997836664840) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 1040449) (lf 792708308187611144) (lf 1040449) (lf 1040449))) (node (node (lf 11879456905) (lf 9329164394) (lf 118754235842640) (lf 11879456905)) (node (lf 136902151184567) (lf 100062672142390) (lf 136902151184567) (lf 136902151184567)) (node (lf 1810637) (lf 137999044624410) (lf 1810637) (lf 1810637)) (node (lf 3506477) (lf 76971182915596) (lf 3506477) (lf 3506477))) (node (node (lf 981870491076804746) (lf 12885426234) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 125907840344261) (lf 1080990361923141690) (lf 125907840344261) (lf 125907840344261)) (node (lf 66527500755045) (lf 134701986414640) (lf 66527500755045) (lf 66527500755045)) (node (lf 3277151) (lf 81370840072212) (lf 3277151) (lf 3277151))) (node (node (lf 3288653833) (lf 131956831289446) (lf 3288653833) (lf 3288653833)) (node (lf 1679437) (lf 1117004866230616140) (lf 1679437) (lf 1679437)) (node (lf 974899) (lf 7231790284410349322248) (lf 974899) (lf 974899)) (node (lf 16107233392) (lf 7453232287984164061210) (lf 16107233392) (lf 16107233392))))) (node (node (node (node (lf 548871) (lf 1116978477548142603) (lf 909818389160312868) (lf 548871)) (node (lf 58827831877675) (lf 819740897981153308) (lf 58827831877675) (lf 58827831877675)) (node (lf 1695823) (lf 9150666042126304673878) (lf 1695823) (lf 1695823)) (node (lf 9224480056518695862450) (lf 7231817306008113594376) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1663115) (lf 1080973869248479243) (lf 7969786166841337839658) (lf 1663115)) (node (lf 1387139475112869924) (lf 1035922479409578028) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 135804653084887) (lf 1130514566540247052) (lf 135804653084887) (lf 135804653084887)) (node (lf 3178765) (lf 972852292208869384) (lf 3178765) (lf 3178765))) (node (node (lf 10182981046450943836164) (lf 126454307012636) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 96114251527134608856825886) (lf 963870384271835190) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 14899970264) (lf 138004682096672) (lf 14899970264) (lf 14899970264)) (node (lf 3350935) (lf 792710507210866700) (lf 3350935) (lf 3350935))) (node (node (lf 4228112411) (lf 12885934144) (lf 4228112411) (lf 4228112411)) (node (lf 44535120453701) (lf 9150566950839874437184) (lf 44535120453701) (lf 44535120453701)) (node (lf 1630361895557480490) (lf 134702925938750) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3309935) (lf 7969876226739257507860) (lf 3309935) (lf 3309935)))) (node (node (node (lf 1597575) (lf 94566456066059) (lf 96764002959396) (lf 1597575)) (node (lf 11068262641749675245580) (lf 9150485866255372320796) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 12396576851988690042896) (lf 9150666049822886068324) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 16712130791) (lf 74771488604168) (lf 16712130791) (lf 16712130791))) (node (node (lf 7527046286980976582794) (lf 1117009265149542484) (lf 882806687403638840) (lf 7527046286980976582794)) (node (lf 93696104730989123407855638) (lf 8486367063997741006900) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 119311441764553) (lf 137998642249748) (lf 119311441764553) (lf 119311441764553)) (node (lf 3326229) (lf 6493920523659648335884) (lf 3326229) (lf 3326229))) (node (node (lf 10256632915856606773254) (lf 136350985551916) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 106115691389105) (lf 954868679756480570) (lf 106115691389105) (lf 106115691389105)) (node (lf 1603338648727339076) (lf 1130496976098770982) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3195211) (lf 7231817312605183361044) (lf 3195211) (lf 3195211))) (node (node (lf 1297071879269613584) (lf 131955086458956) (lf 1297071879269613584) (lf 1297071879269613584)) (node (lf 48933703852041) (lf 9150503904843137646664) (lf 48933703852041) (lf 48933703852041)) (node (lf 69826438324327) (lf 1130525565817438282) (lf 69826438324327) (lf 69826438324327)) (node (lf 3416479) (lf 8191048005539336503318) (lf 3416479) (lf 3416479)))) (node (node (node (lf 2483200005) (lf 981884783653765174) (lf 7453250308979743342630) (lf 2483200005)) (node (lf 7449468971) (lf 1116978477548781596) (lf 7449468971) (lf 7449468971)) (node (lf 14430134419) (lf 137997836353544) (lf 14430134419) (lf 14430134419)) (node (lf 2056429) (lf 8781397851398063046664) (lf 2056429) (lf 2056429))) (node (node (lf 1140957193) (lf 1117018059967332363) (lf 107759119417412) (lf 1140957193)) (node (lf 9076653869361651826838) (lf 1035926877456089140) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 122610245066907) (lf 134700241584150) (lf 122610245066907) (lf 122610245066907)) (node (lf 3260711) (lf 7231817308207136849932) (lf 3260711) (lf 3260711))) (node (node (lf 50031738740763) (lf 105565330604086) (lf 50031738740763) (lf 50031738740763)) (node (lf 55530505183301) (lf 112158642372666) (lf 55530505183301) (lf 55530505183301)) (node (lf 65428391780423) (lf 138000118366250) (lf 65428391780423) (lf 65428391780423)) (node (lf 3490135) (lf 999880487445200916) (lf 3490135) (lf 3490135))) (node (node (lf 6912663591) (lf 136353804124246) (lf 6912663591) (lf 6912663591)) (node (lf 58829979607107) (lf 1080973870188331080) (lf 58829979607107) (lf 58829979607107)) (node (lf 7584210993) (lf 7010393326728413020168) (lf 7584210993) (lf 7584210993)) (node (lf 14228185172) (lf 855768595756744730) (lf 14228185172) (lf 14228185172)))) (node (node (node (lf 1122313) (lf 900825487650652224) (lf 855775193363628070) (lf 1122313)) (node (lf 132504104607889) (lf 8412580083304722071596) (lf 132504104607889) (lf 132504104607889)) (node (lf 121510599237829) (lf 1130525561388253192) (lf 121510599237829) (lf 121510599237829)) (node (lf 3162371) (lf 828737103596027912) (lf 3162371) (lf 3162371))) (node (node (lf 1812111379) (lf 131949851967499) (lf 1812111379) (lf 1812111379)) (node (lf 136351858475188) (lf 7822284278442500816950) (lf 136351858475188) (lf 136351858475188)) (node (lf 14832738461) (lf 137999044902938) (lf 14832738461) (lf 14832738461)) (node (lf 3391797) (lf 765688905285795852) (lf 3391797) (lf 3391797))) (node (node (lf 18143888236557) (lf 15301640250) (lf 18143888236557) (lf 18143888236557)) (node (lf 125908377247941) (lf 136347495776314) (lf 125908377247941) (lf 125908377247941)) (node (lf 7584161895) (lf 1130507972423172152) (lf 7584161895) (lf 7584161895)) (node (lf 3391845) (lf 6494019607249497178132) (lf 3391845) (lf 3391845))) (node (node (lf 7046750217) (lf 16643981418) (lf 7046750217) (lf 7046750217)) (node (lf 44535388872717) (lf 9150621005030519259220) (lf 44535388872717) (lf 44535388872717)) (node (lf 1666396739890462770) (lf 7969660047360073564168) (lf 1666396739890462770) (lf 1666396739890462770)) (node (lf 16644137080) (lf 765696606027989018) (lf 16644137080) (lf 16644137080))))) (node (node (node (node (lf 286739) (lf 94561892663303) (lf 1071947978161569828) (lf 286739)) (node (lf 90068884478223274941366282) (lf 819740902544556060) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 7449747535) (lf 8855473103149164445786) (lf 7449747535) (lf 7449747535)) (node (lf 2007221) (lf 8191047997842755108872) (lf 2007221) (lf 2007221))) (node (node (lf 80999653353768227677749252) (lf 109960223506504) (lf 909820590197129258) (lf 80999653353768227677749252)) (node (lf 1387139475112755220) (lf 1080958476085968940) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 9076798002144061571222) (lf 1130488178797658132) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3293453) (lf 972852292208951304) (lf 3293453) (lf 3293453))) (node (node (lf 117110136283283) (lf 10470015004) (lf 117110136283283) (lf 117110136283283)) (node (lf 105565935550622) (lf 8855464076158700388406) (lf 105565935550622) (lf 105565935550622)) (node (lf 1859683) (lf 138000520839204) (lf 1859683) (lf 1859683)) (node (lf 3227973) (lf 828739304229896204) (lf 3227973) (lf 3227973))) (node (node (lf 6375858207) (lf 119860189937736) (lf 6375858207) (lf 6375858207)) (node (lf 48933703852103) (lf 8855464081656258527296) (lf 48933703852103) (lf 48933703852103)) (node (lf 15906676941) (lf 138001863196740) (lf 15906676941) (lf 15906676941)) (node (lf 3424627) (lf 909808493958610964) (lf 3424627) (lf 3424627)))) (node (node (node (lf 1335443) (lf 918833289358835764) (lf 104458302767140) (lf 1335443)) (node (lf 130304007577741) (lf 9150503880653881835548) (lf 130304007577741) (lf 130304007577741)) (node (lf 12396716465226405969936) (lf 1117019159479009382) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 16577781943) (lf 999873890375467016) (lf 16577781943) (lf 16577781943))) (node (node (lf 81605370723245044590002182) (lf 1117010364392734806) (lf 101162049732664) (lf 81605370723245044590002182)) (node (lf 105015777091751) (lf 900818889976905780) (lf 105015777091751) (lf 105015777091751)) (node (lf 136903762043081) (lf 137998775910422) (lf 136903762043081) (lf 136903762043081)) (node (lf 3326231) (lf 666609715362562060) (lf 3326231) (lf 3326231))) (node (node (lf 118209782145171) (lf 105565196386356) (lf 118209782145171) (lf 118209782145171)) (node (lf 12953518256) (lf 105560230330426) (lf 12953518256) (lf 12953518256)) (node (lf 1603338648727093284) (lf 1130507971215212582) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3457357) (lf 7969687075554907602964) (lf 3457357) (lf 3457357))) (node (node (lf 11476983971) (lf 119860995244116) (lf 11476983971) (lf 11476983971)) (node (lf 99135754527523827993837576) (lf 981894678385999944) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 110621361578709332567638062) (lf 16845176912) (lf 110621361578709332567638062) (lf 110621361578709332567638062)) (node (lf 10470088732) (lf 82470351699990) (lf 10470088732) (lf 10470088732)))) (node (node (node (lf 13221568645) (lf 105562444922938) (lf 6789194543922755797030) (lf 13221568645)) (node (lf 1450033) (lf 1116978477951549468) (lf 1450033) (lf 1450033)) (node (lf 1744981) (lf 1130496974085505032) (lf 1744981) (lf 1744981)) (node (lf 1941725) (lf 765686708141637640) (lf 1941725) (lf 1941725))) (node (node (lf 2214731785) (lf 126453166194790) (lf 111057654333510) (lf 2214731785)) (node (lf 4362543159) (lf 1080962875072053300) (lf 4362543159) (lf 4362543159)) (node (lf 9224371956933029609626) (lf 137999044345882) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3522857) (lf 7969687071156861091852) (lf 3522857) (lf 3522857))) (node (node (lf 85232590957989897477251082) (lf 117659958689846) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 97926681079912863791333380) (lf 117656200593466) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 108203214755541699262988326) (lf 138000118644778) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3391835) (lf 765693303332306964) (lf 3391835) (lf 3391835))) (node (node (lf 126455045701766) (lf 14630600794) (lf 126455045701766) (lf 126455045701766)) (node (lf 99740291233317385788735498) (lf 8486466156383682871372) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 132507192107185) (lf 8190984947447971807240) (lf 132507192107185) (lf 132507192107185)) (node (lf 14630469643) (lf 84667764310042) (lf 14630469643) (lf 14630469643)))) (node (node (node (lf 900799099506311300) (lf 1026926277485690944) (lf 882796791127900198) (lf 900799099506311300)) (node (lf 131954281685136) (lf 9150485875051465343020) (lf 131954281685136) (lf 131954281685136)) (node (lf 9003002018649834406036) (lf 1130484879725854732) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3227907) (lf 7453340364479616499720) (lf 3227907) (lf 3227907))) (node (node (lf 10134659219) (lf 136348771008632) (lf 10134659219) (lf 10134659219)) (node (lf 34638576050203) (lf 864791191127326774) (lf 34638576050203) (lf 34638576050203)) (node (lf 12913148743045081579550) (lf 138000118136864) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3522869) (lf 909804095509135372) (lf 3522869) (lf 3522869))) (node (node (lf 86322065875085) (lf 16643981370) (lf 86322065875085) (lf 86322065875085)) (node (lf 8412670172896167502018) (lf 136347898544186) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 62129454227529) (lf 1130514569493037112) (lf 62129454227529) (lf 62129454227529)) (node (lf 3539301) (lf 7453277320681902964756) (lf 3539301) (lf 3539301))) (node (node (lf 3825508361) (lf 16644030584) (lf 3825508361) (lf 3825508361)) (node (lf 1495239061920055308) (lf 116556689129556) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 2007251) (lf 6272568599774962565128) (lf 2007251) (lf 2007251)) (node (lf 774704907143184412) (lf 999883786651680794) (lf 774704907143184412) (lf 774704907143184412))))) (node (node (node (node (lf 1106053) (lf 981879286095626284) (lf 972870983906312228) (lf 1106053)) (node (lf 94569476931722) (lf 85769020981276) (lf 94569476931722) (lf 94569476931722)) (node (lf 6375989319) (lf 1117012562409242714) (lf 6375989319) (lf 6375989319)) (node (lf 8121147479) (lf 972852292208558088) (lf 8121147479) (lf 8121147479))) (node (node (lf 95118293082253) (lf 112157300195339) (lf 96764003139632) (lf 95118293082253)) (node (lf 134152566751380) (lf 1116987274044571692) (lf 134152566751380) (lf 134152566751380)) (node (lf 48934106603593) (lf 1130494775867523092) (lf 48934106603593) (lf 48934106603593)) (node (lf 3244303) (lf 999873891047030792) (lf 3244303) (lf 3244303))) (node (node (lf 117110136283269) (lf 109962706092076) (lf 117110136283269) (lf 117110136283269)) (node (lf 12819284126) (lf 9150620988537844842550) (lf 12819284126) (lf 12819284126)) (node (lf 15504023779) (lf 138001863180324) (lf 15504023779) (lf 15504023779)) (node (lf 3211591) (lf 999876090070286348) (lf 3211591) (lf 3211591))) (node (node (lf 12819095703) (lf 131954818023496) (lf 12819095703) (lf 12819095703)) (node (lf 48933166964745) (lf 8855473088855513284672) (lf 48933166964745) (lf 48933166964745)) (node (lf 62129856929895) (lf 16442327110) (lf 62129856929895) (lf 62129856929895)) (node (lf 3252619) (lf 999880487445594132) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1089541) (lf 98965375500340) (lf 5369282596) (lf 1089541)) (node (lf 129753983303820) (lf 8486484144393913319452) (lf 129753983303820) (lf 129753983303820)) (node (lf 6107619411) (lf 1117024657037197418) (lf 6107619411) (lf 6107619411)) (node (lf 8121032793) (lf 6494001586253917896712) (lf 8121032793) (lf 8121032793))) (node (node (lf 1695889) (lf 1035947770391609434) (lf 882809985938522174) (lf 1695889)) (node (lf 135802102669479) (lf 9150539922645040398388) (lf 135802102669479) (lf 135802102669479)) (node (lf 16711885001) (lf 1103483073842315286) (lf 16711885001) (lf 16711885001)) (node (lf 3490077) (lf 8191020978444014092300) (lf 3490077) (lf 3490077))) (node (node (lf 963870385950048390) (lf 117659824472116) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 5033746499) (lf 981894675969933370) (lf 5033746499) (lf 5033746499)) (node (lf 134155788370116) (lf 1130525563401519142) (lf 134155788370116) (lf 134155788370116)) (node (lf 3244369) (lf 747678904554356756) (lf 3244369) (lf 3244369))) (node (node (lf 15235113123) (lf 131955623329876) (lf 15235113123) (lf 15235113123)) (node (lf 13490487432) (lf 1035937872572366920) (lf 13490487432) (lf 13490487432)) (node (lf 131957436235982) (lf 1130534363252768862) (lf 131957436235982) (lf 131957436235982)) (node (lf 12080734260) (lf 747680008495218710) (lf 12080734260) (lf 12080734260)))) (node (node (node (lf 1105927) (lf 125351036928007) (lf 7231952430489609371686) (lf 1105927)) (node (lf 7583703085) (lf 9150395803058917769260) (lf 7583703085) (lf 7583703085)) (node (lf 1531272257522516036) (lf 1130504670667014152) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 69826438225983) (lf 6789194527430081380360) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 5436088337) (lf 131948912394251) (lf 118754235842630) (lf 5436088337)) (node (lf 8120639541) (lf 954863182198292534) (lf 8120639541) (lf 8120639541)) (node (lf 14832853205) (lf 1130504671874973722) (lf 14832853205) (lf 14832853205)) (node (lf 3326251) (lf 855760899175350284) (lf 3326251) (lf 3326251))) (node (node (lf 120407060603027) (lf 12214681654) (lf 120407060603027) (lf 120407060603027)) (node (lf 125907571876035) (lf 1117012562409111610) (lf 125907571876035) (lf 125907571876035)) (node (lf 135255434215590) (lf 138000521019440) (lf 135255434215590) (lf 135255434215590)) (node (lf 3539291) (lf 81368558370836) (lf 3539291) (lf 3539291))) (node (node (lf 3825524773) (lf 131956697071716) (lf 3825524773) (lf 3825524773)) (node (lf 927853687049044106) (lf 8855464088253328293964) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 16175186096) (lf 666607513789169672) (lf 16175186096) (lf 16175186096)) (node (lf 15435874315) (lf 6272640667264605274138) (lf 15435874315) (lf 15435874315)))) (node (node (node (lf 1138699) (lf 1116998269764829248) (lf 999890383050162214) (lf 1138699)) (node (lf 3557187619) (lf 8855392013067104190508) (lf 3557187619) (lf 3557187619)) (node (lf 1761367) (lf 137998104821772) (lf 1761367) (lf 1761367)) (node (lf 3350935) (lf 882780298453483528) (lf 3350935) (lf 3350935))) (node (node (lf 10403111059) (lf 10469457948) (lf 10403111059) (lf 10403111059)) (node (lf 1564735) (lf 9150503894947532996662) (lf 1564735) (lf 1564735)) (node (lf 14967070927) (lf 138001460477984) (lf 14967070927) (lf 14967070927)) (node (lf 3522871) (lf 6789149493632830849036) (lf 3522871) (lf 3522871))) (node (node (lf 990878240020267148) (lf 116561118134336) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 8412670172895966150788) (lf 9150503900445091135552) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7047258185) (lf 134702523285560) (lf 7047258185) (lf 7047258185)) (node (lf 3539303) (lf 8191183112428646236180) (lf 3539303) (lf 3539303))) (node (node (lf 7046897713) (lf 8043555121041219354652) (lf 7046897713) (lf 7046897713)) (node (lf 121509793800333) (lf 8412697199984778100822) (lf 121509793800333) (lf 121509793800333)) (node (lf 2023635) (lf 675614716265152520) (lf 2023635) (lf 2023635)) (node (lf 864776899690758172) (lf 5369282592) (lf 864776899690758172) (lf 864776899690758172)))))) (node (node (node (node (node (lf 286725) (lf 1035913685531148316) (lf 792724797103849508) (lf 286725)) (node (lf 10920940896786848202760) (lf 8412526031313100505116) (lf 10920940896786848202760) (lf 10920940896786848202760)) (node (lf 1062970472097464460) (lf 1035945569153761366) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 1859795) (lf 693629111821877256) (lf 1859795) (lf 1859795))) (node (node (lf 1155211) (lf 981894679258415176) (lf 1071947978162110502) (lf 1155211)) (node (lf 12282388643) (lf 9150566939844758159404) (lf 12282388643) (lf 12282388643)) (node (lf 52232641372183) (lf 1130507969470382092) (lf 52232641372183) (lf 52232641372183)) (node (lf 3227913) (lf 882780300735184904) (lf 3227913) (lf 3227913))) (node (node (lf 1220629) (lf 117658213859356) (lf 1220629) (lf 1220629)) (node (lf 69823216705591) (lf 8043744286519220420662) (lf 69823216705591) (lf 69823216705591)) (node (lf 1004422578034032798) (lf 138003608223776) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3506491) (lf 765688909446594572) (lf 3506491) (lf 3506491))) (node (node (lf 4228128799) (lf 12885770304) (lf 4228128799) (lf 4228128799)) (node (lf 98531217821735768226848774) (lf 8486484164185122619456) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1630363545429098570) (lf 1130514569895690302) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3506539) (lf 882786895523250196) (lf 3506539) (lf 3506539)))) (node (node (node (lf 1138823) (lf 1080958476085461003) (lf 96761721258020) (lf 1138823)) (node (lf 24741897609229) (lf 9150449837458353291292) (lf 24741897609229) (lf 24741897609229)) (node (lf 16040845519) (lf 9150621013826612281444) (lf 16040845519) (lf 16040845519)) (node (lf 7986798679) (lf 828737101985251336) (lf 7986798679) (lf 7986798679))) (node (node (lf 6346382602072256233604) (lf 112158642372619) (lf 855785088968278072) (lf 6346382602072256233604)) (node (lf 31339772698647) (lf 1116991671687921716) (lf 31339772698647) (lf 31339772698647)) (node (lf 1549287205854937160) (lf 137998641971220) (lf 1549287205854937160) (lf 1549287205854937160)) (node (lf 3195157) (lf 666609713080860684) (lf 3195157) (lf 3195157))) (node (node (lf 7822230220957683957892) (lf 125355869110316) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 4362592289) (lf 1080963974583681078) (lf 4362592289) (lf 4362592289)) (node (lf 1035953273856082082) (lf 16442523684) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3408201) (lf 6125012668180596998164) (lf 3408201) (lf 3408201))) (node (node (lf 1297054836638056464) (lf 119860458373196) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 48933166948361) (lf 9150666030031676768320) (lf 48933166948361) (lf 48933166948361)) (node (lf 62129856897071) (lf 16845176902) (lf 62129856897071) (lf 62129856897071)) (node (lf 3539321) (lf 693636808134836246) (lf 3539321) (lf 3539321)))) (node (node (node (lf 1409392645) (lf 98965375664180) (lf 130849266532388) (lf 1409392645)) (node (lf 7449485359) (lf 9150620974244193681436) (lf 7449485359) (lf 7449485359)) (node (lf 14295916691) (lf 1130484879457419272) (lf 14295916691) (lf 14295916691)) (node (lf 1121531563521802424) (lf 7969741112153366380552) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 1695903) (lf 1117012563684425818) (lf 8781623061066245931070) (lf 1695903)) (node (lf 9076653869361651925158) (lf 9150566944242804670516) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1558297154224275482) (lf 1130514567211335702) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3293473) (lf 6125012663782550487052) (lf 3293473) (lf 3293473))) (node (node (lf 32437539397651) (lf 136351522422836) (lf 32437539397651) (lf 32437539397651)) (node (lf 15235375299) (lf 1035940071326974010) (lf 15235375299) (lf 15235375299)) (node (lf 61029942616103) (lf 1130504672948715562) (lf 61029942616103) (lf 61029942616103)) (node (lf 3473749) (lf 909808493555613716) (lf 3473749) (lf 3473749))) (node (node (lf 6778429477) (lf 126458199326806) (lf 6778429477) (lf 6778429477)) (node (lf 50032947060803) (lf 1117002666804592712) (lf 50032947060803) (lf 50032947060803)) (node (lf 62129856913489) (lf 5682227753418909384712) (lf 62129856913489) (lf 62129856913489)) (node (lf 13422911560) (lf 84664811520026) (lf 13422911560) (lf 13422911560)))) (node (node (node (lf 1122439) (lf 136347495383051) (lf 8191183122324250886182) (lf 1122439)) (node (lf 106114751766673) (lf 864785690750566444) (lf 106114751766673) (lf 106114751766673)) (node (lf 119311307530437) (lf 1130514566271811592) (lf 119311307530437) (lf 119311307530437)) (node (lf 991345) (lf 7231952413996934955016) (lf 991345) (lf 991345))) (node (node (lf 96766755176584) (lf 1117024657037197323) (lf 130849266532432) (lf 96766755176584)) (node (lf 136902151184565) (lf 1116992771199549494) (lf 136902151184565) (lf 136902151184565)) (node (lf 1810589) (lf 1130514567479771162) (lf 1810589) (lf 1810589)) (node (lf 3522861) (lf 972854491231813644) (lf 3522861) (lf 3522861))) (node (node (lf 981871590588432522) (lf 13422362682) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 125908377215173) (lf 1117019159478976570) (lf 125908377215173) (lf 125908377215173)) (node (lf 57731273498697) (lf 138000521297968) (lf 57731273498697) (lf 57731273498697)) (node (lf 3318163) (lf 6789149498030877360148) (lf 3318163) (lf 3318163))) (node (node (lf 7046832167) (lf 136354877866086) (lf 7046832167) (lf 7046832167)) (node (lf 44535388921925) (lf 8043744303011894837332) (lf 44535388921925) (lf 44535388921925)) (node (lf 811091) (lf 666607516339306504) (lf 811091) (lf 811091)) (node (lf 16107266160) (lf 747682205907861530) (lf 16107266160) (lf 16107266160))))) (node (node (node (node (lf 155659) (lf 1116978478823964700) (lf 972868784883023908) (lf 155659)) (node (lf 58827831894059) (lf 7084369465202851627036) (lf 58827831894059) (lf 58827831894059)) (node (lf 5436465227) (lf 1080981566769725526) (lf 5436465227) (lf 5436465227)) (node (lf 2040053) (lf 693629114103578632) (lf 2040053) (lf 2040053))) (node (node (lf 1155085) (lf 1080973871060746312) (lf 792726999885283370) (lf 1155085)) (node (lf 1387139475112869908) (lf 8855473077860397006892) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 122610110881943) (lf 137998105182220) (lf 122610110881943) (lf 122610110881943)) (node (lf 3195149) (lf 74773770584072) (lf 3195149) (lf 3195149))) (node (node (lf 10182981059645553156100) (lf 10469851164) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 96114251527134608588390430) (lf 8412697182392592056374) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 1818844) (lf 137999849668644) (lf 1818844) (lf 1818844)) (node (lf 3547567) (lf 8781442889593360089100) (lf 3547567) (lf 3547567))) (node (node (lf 6375596059) (lf 112163608428616) (lf 6375596059) (lf 6375596059)) (node (lf 48933166964805) (lf 981890280339488832) (lf 48933166964805) (lf 48933166964805)) (node (lf 16175177957) (lf 138001460822078) (lf 16175177957) (lf 16175177957)) (node (lf 3482023) (lf 81369229738004) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1204363) (lf 94567329153068) (lf 101159767834660) (lf 1204363)) (node (lf 1351106279510458380) (lf 900805695837372444) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 101553901283135817486237712) (lf 1080989263351119972) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 16712130775) (lf 909801896485879816) (lf 16712130775) (lf 16712130775))) (node (node (lf 7527046286980775231620) (lf 981902375571374166) (lf 101160439038008) (lf 7527046286980775231620)) (node (lf 93696104703966975552176150) (lf 864790091615698996) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 136903762043093) (lf 1130534358286712852) (lf 136903762043093) (lf 136903762043093)) (node (lf 3162391) (lf 6789068428839538032652) (lf 3162391) (lf 3162391))) (node (node (lf 10256777031044682629126) (lf 11543756844) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 12953567416) (lf 963875879145439290) (lf 12953567416) (lf 12953567416)) (node (lf 1603338648727339044) (lf 1130500274633703462) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3244363) (lf 693635711173345300) (lf 3244363) (lf 3244363))) (node (node (lf 1335331) (lf 136353133035596) (lf 1335331) (lf 1335331)) (node (lf 57729796874249) (lf 954873080621727816) (lf 57729796874249) (lf 57729796874249)) (node (lf 69826438324303) (lf 138002266128458) (lf 69826438324303) (lf 69826438324303)) (node (lf 3383707) (lf 82470351667222) (lf 3383707) (lf 3383707)))) (node (node (node (lf 4630683653) (lf 1035927979182309430) (lf 8191120071929467584550) (lf 4630683653)) (node (lf 4228243495) (lf 85770363551772) (lf 4228243495) (lf 4228243495)) (node (lf 14698569923) (lf 134699301502984) (lf 14698569923) (lf 14698569923)) (node (lf 2056413) (lf 6494019600652427411464) (lf 2056413) (lf 2056413))) (node (node (lf 2214731789) (lf 1117018061242564708) (lf 972885277557784644) (lf 2214731789)) (node (lf 9076653868811560468630) (lf 1035926878798266420) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 122610245001371) (lf 137998776467478) (lf 122610245001371) (lf 122610245001371)) (node (lf 3309863) (lf 693631313126834188) (lf 3309863) (lf 3309863))) (node (node (lf 50031738707987) (lf 109963377180726) (lf 50031738707987) (lf 50031738707987)) (node (lf 55531042054213) (lf 1080980466318344250) (lf 55531042054213) (lf 55531042054213)) (node (lf 61029808136231) (lf 1130514568553513002) (lf 61029808136231) (lf 61029808136231)) (node (lf 3178841) (lf 81370840039444) (lf 3178841) (lf 3178841))) (node (node (lf 88859811120685952352403462) (lf 14362329174) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 99739700883462732043010058) (lf 1117002667207360584) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 62129856716849) (lf 630578719320277000) (lf 62129856716849) (lf 62129856716849)) (node (lf 14227767307) (lf 882790193923620890) (lf 14227767307) (lf 14227767307)))) (node (node (node (lf 9740205138888510980100) (lf 918839886428602432) (lf 7453340380972290916390) (lf 9740205138888510980100)) (node (lf 105564995944592) (lf 9150449846254446313516) (lf 105564995944592) (lf 105564995944592)) (node (lf 119311307415701) (lf 134699302060040) (lf 119311307415701) (lf 119311307415701)) (node (lf 3187075) (lf 828737105206640648) (lf 3187075) (lf 3187075))) (node (node (lf 3422724115) (lf 131950724497520) (lf 3422724115) (lf 3422724115)) (node (lf 136352328261814) (lf 7896071254737473241142) (lf 136352328261814) (lf 136352328261814)) (node (lf 1826911) (lf 1130534358689366042) (lf 1826911) (lf 1826911)) (node (lf 3424565) (lf 792710503452672012) (lf 3424565) (lf 3424565))) (node (node (lf 15944730714125) (lf 15435874362) (lf 15944730714125) (lf 15944730714125)) (node (lf 117111747289221) (lf 8456585274) (lf 117111747289221) (lf 117111747289221)) (node (lf 8121032807) (lf 1103489673193881656) (lf 8121032807) (lf 8121032807)) (node (lf 3424613) (lf 765693305211404308) (lf 3424613) (lf 3424613))) (node (node (lf 3825606693) (lf 1032298) (lf 3825606693) (lf 3825606693)) (node (lf 1495239061920104516) (lf 1035944470984310868) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 2023669) (lf 8191020976244990836744) (lf 2023669) (lf 2023669)) (node (lf 1106046) (lf 8191210137324945391642) (lf 1106046) (lf 1106046))))) (node (node (node (node (lf 548883) (lf 94567328596012) (lf 792726996127137828) (lf 548883)) (node (lf 90068884532267570048622602) (lf 864776894657544220) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 5302214727) (lf 9150621008329054142554) (lf 5302214727) (lf 5302214727)) (node (lf 2023543) (lf 765686706262507528) (lf 2023543) (lf 2023543))) (node (node (lf 81000833945388945089052676) (lf 981896878281670732) (lf 972870984980430890) (lf 81000833945388945089052676)) (node (lf 101716973740181) (lf 94566456573996) (lf 101716973740181) (lf 101716973740181)) (node (lf 1108004270019068054) (lf 137998641659924) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 3326221) (lf 999873890375827464) (lf 3326221) (lf 3326221))) (node (node (lf 99516339626117) (lf 98967589650476) (lf 99516339626117) (lf 99516339626117)) (node (lf 12886466742) (lf 1026920779055136822) (lf 12886466742) (lf 12886466742)) (node (lf 6913040483) (lf 134702522892324) (lf 6913040483) (lf 6913040483)) (node (lf 3260741) (lf 76972793839628) (lf 3260741) (lf 3260741))) (node (node (lf 10671579287) (lf 125357748158536) (lf 10671579287) (lf 10671579287)) (node (lf 57729796874311) (lf 9150611986836148224064) (lf 57729796874311) (lf 57729796874311)) (node (lf 15906676909) (lf 138001863278660) (lf 15906676909) (lf 15906676909)) (node (lf 3473779) (lf 8191264177221939052564) (lf 3473779) (lf 3473779)))) (node (node (node (lf 1597587) (lf 981883684142137396) (lf 107756837699620) (lf 1597587)) (node (lf 96768634470540) (lf 954848891365916700) (lf 96768634470540) (lf 96768634470540)) (node (lf 1728595) (lf 9150666050922397696102) (lf 1728595) (lf 1728595)) (node (lf 16577650871) (lf 74773770305544) (lf 16577650871) (lf 16577650871))) (node (node (lf 1187979) (lf 1117010363385823243) (lf 8781623057767711047736) (lf 1187979)) (node (lf 105015777091735) (lf 9150503893848021368884) (lf 105015777091735) (lf 105015777091735)) (node (lf 14564368585) (lf 1130494776001740822) (lf 14564368585) (lf 14564368585)) (node (lf 3162395) (lf 7453151215494289850380) (lf 3162395) (lf 3162395))) (node (node (lf 118209782210711) (lf 109963242962996) (lf 118209782210711) (lf 118209782210711)) (node (lf 1597507) (lf 1080969471201902650) (lf 1597507) (lf 1597507)) (node (lf 130307497681093) (lf 137999849930790) (lf 130307497681093) (lf 130307497681093)) (node (lf 3490125) (lf 693635713455046676) (lf 3490125) (lf 3490125))) (node (node (lf 12013854883) (lf 125358553464916) (lf 12013854883) (lf 12013854883)) (node (lf 119310502109321) (lf 8486529204579442917448) (lf 119310502109321) (lf 119310502109321)) (node (lf 110621361578709332299202606) (lf 138004682096720) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (node (lf 10469212171) (lf 6789149499130388987926) (lf 10469212171) (lf 10469212171)))) (node (node (node (lf 10000375941) (lf 109960491499578) (lf 7969786164642314584102) (lf 10000375941)) (node (lf 4362477615) (lf 6715425585324827770924) (lf 4362477615) (lf 4362477615)) (node (lf 48933972369477) (lf 1103478674856214536) (lf 48933972369477) (lf 48933972369477)) (node (lf 137455329968348) (lf 7453250292487068925960) (lf 137455329968348) (lf 137455329968348))) (node (node (lf 3288473609) (lf 1080990363735162982) (lf 1071967769371164742) (lf 3288473609)) (node (lf 8120639543) (lf 1116991672091082804) (lf 8120639543) (lf 8120639543)) (node (lf 9224362949183415074970) (lf 1130494776270176282) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3162411) (lf 76968230125580) (lf 3162411) (lf 3162411))) (node (node (lf 85232590957989897410068490) (lf 119858981978166) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 97926681115943860034904068) (lf 1035947767908483130) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 135255904018658) (lf 1130534359763107882) (lf 135255904018658) (lf 135255904018658)) (node (lf 3440987) (lf 792714901499183124) (lf 3440987) (lf 3440987))) (node (node (lf 1035927981061849222) (lf 131956025983066) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 113813212455107) (lf 9150548943038434689100) (lf 113813212455107) (lf 113813212455107)) (node (lf 16175186156) (lf 630578721601978376) (lf 16175186156) (lf 16175186156)) (node (lf 14630871130) (lf 972862187813208090) (lf 14630871130) (lf 14630871130)))) (node (node (node (lf 109960357789828) (lf 1035933476472012864) (lf 882796791798988838) (lf 109960357789828)) (node (lf 1466419) (lf 8412634126500250615852) (lf 1466419) (lf 1466419)) (node (lf 9002984002601856041108) (lf 1130485979237498892) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3252619) (lf 855758701360300040) (lf 3252619) (lf 3252619))) (node (node (lf 10403094675) (lf 94568469331996) (lf 10403094675) (lf 10403094675)) (node (lf 1414164371814629418) (lf 9150449851752004452406) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 12913288357382577569822) (lf 138000520839200) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3359031) (lf 972854491231846412) (lf 3359031) (lf 3359031))) (node (node (lf 86321998758028) (lf 1032250) (lf 86321998758028) (lf 86321998758028)) (node (lf 7822338331541218279556) (lf 9150485886046581620800) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7584161893) (lf 134702523088952) (lf 7584161893) (lf 7584161893)) (node (lf 3359079) (lf 828743699994705940) (lf 3359079) (lf 3359079))) (node (node (lf 7046897701) (lf 6641602571436743295004) (lf 7046897701) (lf 7046897701)) (node (lf 112713566560397) (lf 9150666041026793046100) (lf 112713566560397) (lf 112713566560397)) (node (lf 2007219) (lf 7231799291609604079624) (lf 2007219) (lf 2007219)) (node (lf 810733704162213916) (lf 93461307228192) (lf 810733704162213916) (lf 810733704162213916))))) (node (node (node (node (lf 1138821) (lf 1026915279751708683) (lf 93465468026916) (lf 1138821)) (node (lf 11476942986) (lf 85770363158556) (lf 11476942986) (lf 11476942986)) (node (lf 7449731143) (lf 119855224012890) (lf 7449731143) (lf 7449731143)) (node (lf 8121147447) (lf 74773770272776) (lf 8121147447) (lf 8121147447))) (node (node (lf 112710479126669) (lf 112159515033676) (lf 8781560002974881234992) (lf 112710479126669)) (node (lf 134152768102548) (lf 8412535051706494795828) (lf 134152768102548) (lf 134152768102548)) (node (lf 66526426882133) (lf 1130496974890811412) (lf 66526426882133) (lf 66526426882133)) (node (lf 3260687) (lf 1071931485487693832) (lf 3260687) (lf 3260687))) (node (node (lf 810733704834072708) (lf 112161729380396) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1581121) (lf 1035927978309894198) (lf 1581121) (lf 1581121)) (node (lf 15369789635) (lf 16844898340) (lf 15369789635) (lf 15369789635)) (node (lf 3227975) (lf 5682272796012252938260) (lf 3227975) (lf 3227975))) (node (node (lf 14966579351) (lf 136352864600136) (lf 14966579351) (lf 14966579351)) (node (lf 57729259986953) (lf 1035933475868033088) (lf 57729259986953) (lf 57729259986953)) (node (lf 69826572574827) (lf 16844980294) (lf 69826572574827) (lf 69826572574827)) (node (lf 3408249) (lf 81370840432660) (lf 3408249) (lf 3408249)))) (node (node (node (lf 872488965) (lf 1080962874132037643) (lf 122052099489828) (lf 872488965)) (node (lf 129754184654988) (lf 981870487788011548) (lf 129754184654988) (lf 129754184654988)) (node (lf 5839151123) (lf 131949851967594) (lf 5839151123) (lf 5839151123)) (node (lf 13872496543862660726840) (lf 6789149491433807593480) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 1302667) (lf 119856096428122) (lf 882809987549134910) (lf 1302667)) (node (lf 105015642841239) (lf 954862085505450036) (lf 105015642841239) (lf 105015642841239)) (node (lf 1117012018962530504) (lf 1130504671606538262) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 3178785) (lf 666609717644263436) (lf 3178785) (lf 3178785))) (node (node (lf 963870386419851398) (lf 125356405981236) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 13624713411) (lf 1026930672914726970) (lf 13624713411) (lf 13624713411)) (node (lf 1099008066820260036) (lf 134701315325990) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3342673) (lf 765693303332274196) (lf 3342673) (lf 3342673))) (node (node (lf 1017911383730471075) (lf 136353669906516) (lf 1017911383730471075) (lf 1017911383730471075)) (node (lf 118760746287240) (lf 8855473093253559795784) (lf 118760746287240) (lf 118760746287240)) (node (lf 16108085454) (lf 134706147213416) (lf 16108085454) (lf 16108085454)) (node (lf 12214951990) (lf 855766397270605846) (lf 12214951990) (lf 12214951990)))) (node (node (node (lf 73735) (lf 125353654517818) (lf 828753595599355942) (lf 73735)) (node (lf 4362477585) (lf 810742499382820908) (lf 4362477585) (lf 4362477585)) (node (lf 1531272257522515988) (lf 1130507969201946632) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 14093884494345342271550) (lf 7010555456314998652936) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 5436219409) (lf 136347495776267) (lf 130849266532422) (lf 5436219409)) (node (lf 8120705081) (lf 963870381587251254) (lf 8120705081) (lf 8120705081)) (node (lf 14832853197) (lf 1130507970409906202) (lf 14832853197) (lf 14832853197)) (node (lf 3375405) (lf 882782497342226444) (lf 3375405) (lf 3375405))) (node (node (lf 711654513434574986) (lf 131953610063926) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 117111747289283) (lf 119855223881786) (lf 117111747289283) (lf 117111747289283)) (node (lf 135255904018598) (lf 1130514568956166192) (lf 135255904018598) (lf 135255904018598)) (node (lf 3162463) (lf 909808493555646484) (lf 3162463) (lf 3162463))) (node (node (lf 2617548809) (lf 136354743648356) (lf 2617548809) (lf 2617548809)) (node (lf 981897982156300426) (lf 9150621000632472748108) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 16175169712) (lf 666607514057605128) (lf 16175169712) (lf 16175169712)) (node (lf 15436177510) (lf 6789149501329412243482) (lf 15436177510) (lf 15436177510)))) (node (node (node (lf 106507) (lf 1116998270033264704) (lf 91266445000742) (lf 106507)) (node (lf 3959873587) (lf 954857687458938924) (lf 3959873587) (lf 3959873587)) (node (lf 52232775721031) (lf 1130494775330652172) (lf 52232775721031) (lf 52232775721031)) (node (lf 3514795) (lf 7453367386077380771848) (lf 3514795) (lf 3514795))) (node (node (lf 12013723795) (lf 105563585773596) (lf 12013723795) (lf 12013723795)) (node (lf 35738356244535) (lf 918834387998048310) (lf 35738356244535) (lf 35738356244535)) (node (lf 14967070879) (lf 138001863180320) (lf 14967070879) (lf 14967070879)) (node (lf 3359035) (lf 7010510422517748121612) (lf 3359035) (lf 3359035))) (node (node (lf 120956816359564) (lf 117660629778496) (lf 120956816359564) (lf 120956816359564)) (node (lf 8412670172896167501956) (lf 954868682575216704) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 8121098345) (lf 138001058168888) (lf 8121098345) (lf 8121098345)) (node (lf 3359083) (lf 828743702276407316) (lf 3359083) (lf 3359083))) (node (node (lf 7046832137) (lf 8412490002516081475612) (lf 7046832137) (lf 7046832137)) (node (lf 130305886822541) (lf 8486484176279750525014) (lf 130305886822541) (lf 130305886822541)) (node (lf 2023603) (lf 7969669054559328321544) (lf 2023603) (lf 2023603)) (node (lf 900805696709787676) (lf 6979895328) (lf 900805696709787676) (lf 900805696709787676)))))) (node (node (node (node (node (lf 548869) (lf 85769020735495) (lf 828753594659684388) (lf 548869)) (node (lf 1400875) (lf 8486313007608072929308) (lf 1400875) (lf 1400875)) (node (lf 8707854107422429315212) (lf 9150621006130030886998) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1859763) (lf 6125012661583527231496) (lf 1859763) (lf 1859763))) (node (node (lf 1269899) (lf 1026930675532202056) (lf 7010555475006696325162) (lf 1269899)) (node (lf 12282388627) (lf 8855464070661142249516) (lf 12282388627) (lf 12282388627)) (node (lf 103367511432038939215151126) (lf 1130511268005314572) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3260681) (lf 909801896486158344) (lf 3260681) (lf 3260681))) (node (node (lf 46732801187861) (lf 119857237147676) (lf 46732801187861) (lf 46732801187861)) (node (lf 69823216705583) (lf 8486466144289054965814) (lf 69823216705583) (lf 69823216705583)) (node (lf 14967087321) (lf 16442523680) (lf 14967087321) (lf 14967087321)) (node (lf 3522875) (lf 7010555458514021908492) (lf 3522875) (lf 3522875))) (node (node (lf 6375612447) (lf 131954281152576) (lf 6375612447) (lf 6375612447)) (node (lf 98531217821735768159698950) (lf 981890278997311552) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1630363545429098538) (lf 138001460625470) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3539307) (lf 7453367392674450538516) (lf 3539307) (lf 3539307)))) (node (node (node (lf 1204359) (lf 1116987273641295883) (lf 909823886718533668) (lf 1204359)) (node (lf 26941055082509) (lf 864776898818342940) (lf 26941055082509) (lf 26941055082509)) (node (lf 130856783569098) (lf 1117018059967381604) (lf 130856783569098) (lf 130856783569098)) (node (lf 7986798647) (lf 855758700152127496) (lf 7986798647) (lf 7986798647))) (node (node (lf 7526974222789667537028) (lf 1080980466318344203) (lf 7969849224932702535736) (lf 7526974222789667537028)) (node (lf 34638307581975) (lf 98964502691892) (lf 34638307581975) (lf 34638307581975)) (node (lf 1549304248486510664) (lf 1130514567077117972) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 3227925) (lf 6124985642184786214924) (lf 3227925) (lf 3227925))) (node (node (lf 954862087519248516) (lf 126455380754476) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 35737953509409) (lf 1116992771602710582) (lf 35737953509409) (lf 35737953509409)) (node (lf 1876069) (lf 16845176868) (lf 1876069) (lf 1876069)) (node (lf 3457353) (lf 6272586620770541846548) (lf 3457353) (lf 3457353))) (node (node (lf 10625612834976808796176) (lf 125358016593996) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 57729259970569) (lf 1080969472141819968) (lf 57729259970569) (lf 57729259970569)) (node (lf 69826572574799) (lf 138004682096710) (lf 69826572574799) (lf 69826572574799)) (node (lf 3187075) (lf 6125012669280108625942) (lf 3187075) (lf 3187075)))) (node (node (node (lf 2483134469) (lf 100064886734902) (lf 6789167522324991524902) (lf 2483134469)) (node (lf 3154468903) (lf 1035913684658733084) (lf 3154468903) (lf 3154468903)) (node (lf 14698602707) (lf 1130485978969063432) (lf 14698602707) (lf 14698602707)) (node (lf 136905573990584) (lf 8191102041038283653128) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 927828394321723526) (lf 125351439925259) (lf 107757508804676) (lf 927828394321723526)) (node (lf 9076653869361651925142) (lf 981883683269722164) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1558297154224209946) (lf 137998776270870) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3326241) (lf 6272586616372495335436) (lf 3326241) (lf 3326241))) (node (node (lf 50029725442067) (lf 12080627764) (lf 50029725442067) (lf 50029725442067)) (node (lf 1613893) (lf 112157300195386) (lf 1613893) (lf 1613893)) (node (lf 57731273252903) (lf 1130507971483648042) (lf 57731273252903) (lf 57731273252903)) (node (lf 3490133) (lf 81369229426708) (lf 3490133) (lf 3490133))) (node (node (lf 55528894341157) (lf 14362165334) (lf 55528894341157) (lf 55528894341157)) (node (lf 58829979623499) (lf 109959619362888) (lf 58829979623499) (lf 58829979623499)) (node (lf 62129856913457) (lf 630578716770140168) (lf 62129856913457) (lf 62129856913457)) (node (lf 13691314252) (lf 747682203089240090) (lf 13691314252) (lf 13691314252)))) (node (node (node (lf 1237127) (lf 136348770959418) (lf 828753597881057318) (lf 1237127)) (node (lf 132504104607917) (lf 7896071249239915102252) (lf 132504104607917) (lf 132504104607917)) (node (lf 121510330785989) (lf 137997836746760) (lf 121510330785989) (lf 121510330785989)) (node (lf 991297) (lf 828737102924939272) (lf 991297) (lf 991297))) (node (node (lf 1204243) (lf 1117024658312331376) (lf 1071975465952804952) (lf 1204243)) (node (lf 105565532897460) (lf 100064014319670) (lf 105565532897460) (lf 105565532897460)) (node (lf 14832804045) (lf 137999044706330) (lf 14832804045) (lf 14832804045)) (node (lf 3309873) (lf 76972793528332) (lf 3309873) (lf 3309873))) (node (node (lf 1286173) (lf 14227767354) (lf 1286173) (lf 1286173)) (node (lf 117111478853765) (lf 126452293746746) (lf 117111478853765) (lf 117111478853765)) (node (lf 7047274597) (lf 1130534360165761072) (lf 7047274597) (lf 7047274597)) (node (lf 3514795) (lf 747678908983590932) (lf 3514795) (lf 3514795))) (node (node (lf 3825524745) (lf 15436071014) (lf 3825524745) (lf 3825524745)) (node (lf 44535388921869) (lf 9150566961834990714964) (lf 44535388921869) (lf 44535388921869)) (node (lf 811059) (lf 7453151213295266594824) (lf 811059) (lf 811059)) (node (lf 16643981319) (lf 8191102050933888303130) (lf 16643981319) (lf 16643981319))))) (node (node (node (node (lf 286731) (lf 85771236130844) (lf 999890383049900068) (lf 286731)) (node (lf 58827831861283) (lf 7527091322972686172188) (lf 58827831861283) (lf 58827831861283)) (node (lf 5436465223) (lf 8486529214475047567450) (lf 5436465223) (lf 5436465223)) (node (lf 2007269) (lf 7453178234893030866952) (lf 2007269) (lf 2007269))) (node (node (lf 24740957888517) (lf 1117002667811340360) (lf 828755796904312874) (lf 24740957888517)) (node (lf 11363446580124630417428) (lf 9150620983040286703660) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 122609976631447) (lf 1130525561656688652) (lf 122609976631447) (lf 122609976631447)) (node (lf 3244301) (lf 1071931485487415304) (lf 3244301) (lf 3244301))) (node (node (lf 99516339626131) (lf 131951865233436) (lf 99516339626131) (lf 99516339626131)) (node (lf 96114251522628260181950494) (lf 8486484158687564480566) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 1818840) (lf 138000118136868) (lf 1818840) (lf 1818840)) (node (lf 3178821) (lf 7010591487311040937996) (lf 3178821) (lf 3178821))) (node (node (lf 4228112407) (lf 116561655005256) (lf 4228112407) (lf 4228112407)) (node (lf 57729259987013) (lf 8486529200181396406336) (lf 57729259987013) (lf 57729259987013)) (node (lf 16175177933) (lf 1130534361105285182) (lf 16175177933) (lf 16175177933)) (node (lf 3359091) (lf 972858889278636052) (lf 3359091) (lf 3359091)))) (node (node (node (lf 1335435) (lf 864790093830291508) (lf 101162049536036) (lf 1335435)) (node (lf 1351104630041640972) (lf 8486421093999130017820) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 12396716465226540220432) (lf 1117018060370149476) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 16712130743) (lf 74772159692808) (lf 16712130743) (lf 16712130743))) (node (node (lf 647185) (lf 981902375839809622) (lf 101162049650744) (lf 647185)) (node (lf 105015777091763) (lf 864790092957876276) (lf 105015777091763) (lf 105015777091763)) (node (lf 14564384969) (lf 1130488178931875862) (lf 14564384969) (lf 14564384969)) (node (lf 3227927) (lf 7010429357724455305228) (lf 3227927) (lf 3227927))) (node (node (lf 10256777044239291965446) (lf 100067638165556) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 12953567408) (lf 981890277923356730) (lf 12953567408) (lf 12953567408)) (node (lf 13134550210374361710628) (lf 1103483074916057126) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3260747) (lf 7453178241490100633620) (lf 3260747) (lf 3260747))) (node (node (lf 2885984291) (lf 13691240524) (lf 2885984291) (lf 2885984291)) (node (lf 57730333745161) (lf 981894677043822664) (lf 57730333745161) (lf 57730333745161)) (node (lf 69826438324271) (lf 1130534361910591562) (lf 69826438324271) (lf 69826438324271)) (node (lf 3539327) (lf 765694402843934742) (lf 3539327) (lf 3539327)))) (node (node (node (lf 9463472261) (lf 100064887128118) (lf 765703203097755686) (lf 9463472261)) (node (lf 7449468967) (lf 9150666010240467468316) (lf 7449468967) (lf 7449468967)) (node (lf 14698569875) (lf 137997836386312) (lf 14698569875) (lf 14698569875)) (node (lf 2007277) (lf 7010528434717234380808) (lf 2007277) (lf 2007277))) (node (node (lf 3288473613) (lf 125352782102539) (lf 107759119499332) (lf 3288473613)) (node (lf 1515577) (lf 1116991671688314932) (lf 1515577) (lf 1515577)) (node (lf 9224371956933029675210) (lf 1130534358420930582) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3408169) (lf 7453178237092054122508) (lf 3408169) (lf 3408169))) (node (node (lf 85231410240267290920763402) (lf 112162400469046) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 55531042086981) (lf 116556688949306) (lf 55531042086981) (lf 55531042086981)) (node (lf 108203214782563847118798918) (lf 138000118448170) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3227993) (lf 1071938082556870676) (lf 3227993) (lf 3227993))) (node (node (lf 127005875298467) (lf 125358956118106) (lf 127005875298467) (lf 127005875298467)) (node (lf 99740291179273090748661770) (lf 9150539935839179931724) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 62129454063665) (lf 7453115184498247565320) (lf 62129454063665) (lf 62129454063665)) (node (lf 14228217940) (lf 84667093221402) (lf 14228217940) (lf 14228217940)))) (node (node (node (lf 79174032212100) (lf 963875882433953856) (lf 8191210143922015158310) (lf 79174032212100)) (node (lf 131954281685164) (lf 864785694911365164) (lf 131954281685164) (lf 131954281685164)) (node (lf 121510330671253) (lf 137997836943368) (lf 121510330671253) (lf 121510330671253)) (node (lf 3195139) (lf 7231979435594699227144) (lf 3195139) (lf 3195139))) (node (node (lf 5570207763) (lf 136348502573176) (lf 5570207763) (lf 5570207763)) (node (lf 136352328261812) (lf 8043645207327418089526) (lf 136352328261812) (lf 136352328261812)) (node (lf 69825364451415) (lf 16844619808) (lf 69825364451415) (lf 69825364451415)) (node (lf 3473717) (lf 855760899175383052) (lf 3473717) (lf 3473717))) (node (node (lf 18143888187405) (lf 868410) (lf 18143888187405) (lf 18143888187405)) (node (lf 125907840311429) (lf 1117024657037197370) (lf 125907840311429) (lf 125907840311429)) (node (lf 7047274569) (lf 134702523007032) (lf 7047274569) (lf 7047274569)) (node (lf 3457381) (lf 7453250299084138692628) (lf 3457381) (lf 3457381))) (node (node (lf 3288637449) (lf 136355548954736) (lf 3288637449) (lf 3288637449)) (node (lf 1495239061920104460) (lf 1080980466318524500) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 2056437) (lf 666607518621007880) (lf 2056437) (lf 2056437)) (node (lf 1032203) (lf 882790194058133530) (lf 1032203) (lf 1032203))))) (node (node (node (node (lf 548899) (lf 864785695783780396) (lf 855777391849848868) (lf 548899)) (node (lf 90068884532267569981440010) (lf 918820090991296540) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 6375989323) (lf 1035947769519194202) (lf 6375989323) (lf 6375989323)) (node (lf 8523817079) (lf 74771488571400) (lf 8523817079) (lf 8523817079))) (node (node (lf 81000834017446539126980612) (lf 1026932871938015243) (lf 7010591507102250238000) (lf 81000834017446539126980612)) (node (lf 134152768102578) (lf 9150666019036560490540) (lf 134152768102578) (lf 134152768102578)) (node (lf 1108007568553951382) (lf 134700106809364) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3162383) (lf 74773770665992) (lf 3162383) (lf 3162383))) (node (node (lf 117108525670533) (lf 11543199788) (lf 117108525670533) (lf 117108525670533)) (node (lf 12886466718) (lf 1035927976967716918) (lf 12886466718) (lf 12886466718)) (node (lf 7181475939) (lf 138001057775652) (lf 7181475939) (lf 7181475939)) (node (lf 3342661) (lf 909804097522712588) (lf 3342661) (lf 3342661))) (node (node (lf 12819095707) (lf 126457259802696) (lf 12819095707) (lf 12819095707)) (node (lf 44535120453641) (lf 1026926276613275712) (lf 44535120453641) (lf 44535120453641)) (node (lf 15906480301) (lf 1130534361507938372) (lf 15906480301) (lf 15906480301)) (node (lf 3506547) (lf 909808495569223700) (lf 3506547) (lf 3506547)))) (node (node (node (lf 1597603) (lf 1026919677798285323) (lf 107757508788260) (lf 1597603)) (node (lf 129754184655018) (lf 8043744272225569259548) (lf 129754184655018) (lf 129754184655018)) (node (lf 5839167571) (lf 1080990362862747750) (lf 5839167571) (lf 5839167571)) (node (lf 1117028512710705334) (lf 1071931485487136776) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 1187975) (lf 1117010364661170262) (lf 1071957873766760504) (lf 1187975)) (node (lf 135802505339063) (lf 918833288486420532) (lf 135802505339063) (lf 135802505339063)) (node (lf 16711885013) (lf 1130496975025029142) (lf 16711885013) (lf 16711885013)) (node (lf 3195163) (lf 666609716033650700) (lf 3195163) (lf 3195163))) (node (node (lf 819742003734659206) (lf 112162266251316) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 4765294659) (lf 1116998268757737530) (lf 4765294659) (lf 4765294659)) (node (lf 1099008066820260036) (lf 1130514568285077542) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3178833) (lf 8781343814799604269076) (lf 3178833) (lf 3178833))) (node (node (lf 15235080355) (lf 126458065109076) (lf 15235080355) (lf 15235080355)) (node (lf 14497161412) (lf 8855464086054305038408) (lf 14497161412) (lf 14497161412)) (node (lf 132507192058063) (lf 134704670769240) (lf 132507192058063) (lf 132507192058063)) (node (lf 10470121500) (lf 7010510428015306260502) (lf 10470121500) (lf 10470121500)))) (node (node (node (lf 13221601413) (lf 112159514787898) (lf 792724800862027814) (lf 13221601413)) (node (lf 62126769446959) (lf 7084360466799689891884) (lf 62126769446959) (lf 62126769446959)) (node (lf 46734814781461) (lf 1130500272620437512) (lf 46734814781461) (lf 46734814781461)) (node (lf 8523735103) (lf 8191120055436793167880) (lf 8523735103) (lf 8523735103))) (node (node (lf 5435957257) (lf 1117019160754192486) (lf 118753162035270) (lf 5435957257)) (node (lf 4362543157) (lf 900819985864540214) (lf 4362543157) (lf 4362543157)) (node (lf 9224371956382669815962) (lf 1130496975293464602) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3195179) (lf 747674506507845644) (lf 3195179) (lf 3195179))) (node (node (lf 87421711769747) (lf 125356540198966) (lf 87421711769747) (lf 87421711769747)) (node (lf 112713432342723) (lf 119853881704506) (lf 112713432342723) (lf 112713432342723)) (node (lf 1108016365720846502) (lf 1130504673351368752) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3473755) (lf 828743699055018004) (lf 3473755) (lf 3473755))) (node (node (lf 126456052375686) (lf 136354072559706) (lf 126456052375686) (lf 126456052375686)) (node (lf 981897982156300482) (lf 963882478899740748) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 132507124990128) (lf 5534689829625983565832) (lf 132507124990128) (lf 132507124990128)) (node (lf 15301959780) (lf 765696601867190298) (lf 15301959780) (lf 15301959780)))) (node (node (node (lf 109960827576454) (lf 1035933476740448320) (lf 909818389160575014) (lf 109960827576454)) (node (lf 3691421747) (lf 9150503889449974857772) (lf 3691421747) (lf 3691421747)) (node (lf 9003002017000365523092) (lf 1130488178260787212) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3285391) (lf 855758702970912776) (lf 3285391) (lf 3285391))) (node (node (lf 12013707411) (lf 98966515908636) (lf 12013707411) (lf 12013707411)) (node (lf 1414164371814629402) (lf 900819989488533558) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 105785658223678075989245982) (lf 134702522892320) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3408183) (lf 76972793561100) (lf 3408183) (lf 3408183))) (node (node (lf 120956816408724) (lf 109964048269376) (lf 120956816408724) (lf 120956816408724)) (node (lf 8412634141899923931268) (lf 900825487046672448) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 66527500738633) (lf 138001057972280) (lf 66527500738633) (lf 66527500738633)) (node (lf 3408231) (lf 7453313349478921994260) (lf 3408231) (lf 3408231))) (node (node (lf 7046733833) (lf 6715389547731715719196) (lf 7046733833) (lf 7046733833)) (node (lf 121509793849485) (lf 1080980467258097748) (lf 121509793849485) (lf 121509793849485)) (node (lf 2056439) (lf 675614715594063880) (lf 2056439) (lf 2056439)) (node (lf 819740903416971292) (lf 828753594659684384) (lf 819740903416971292) (lf 819740903416971292))))) (node (node (node (node (lf 1204357) (lf 1026915282369413164) (lf 1071950177184858148) (lf 1204357)) (node (lf 1417261) (lf 8043645193033766928412) (lf 1417261) (lf 1417261)) (node (lf 7449862223) (lf 9150666044325327929434) (lf 7449862223) (lf 7449862223)) (node (lf 8523800679) (lf 747672307484622856) (lf 8523800679) (lf 8523800679))) (node (node (lf 95118293049477) (lf 1080976068271767563) (lf 1071953475720052784) (lf 95118293049477)) (node (lf 1499191) (lf 8855256909476329340980) (lf 1499191) (lf 1499191)) (node (lf 66526426882121) (lf 1103483073708097556) (lf 66526426882121) (lf 66526426882121)) (node (lf 3293455) (lf 5534689831825006821388) (lf 3293455) (lf 3293455))) (node (node (lf 954848892909928580) (lf 116559775957036) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 35738356228145) (lf 1116992771199942710) (lf 35738356228145) (lf 35738356228145)) (node (lf 15369789603) (lf 138002265882660) (lf 15369789603) (lf 15369789603)) (node (lf 3260743) (lf 675621310382129172) (lf 3260743) (lf 3260743))) (node (node (lf 14966841503) (lf 13422805064) (lf 14966841503) (lf 14966841503)) (node (lf 48933703852101) (lf 1080969471202246720) (lf 48933703852101) (lf 48933703852101)) (node (lf 62129856929871) (lf 134704670638150) (lf 62129856929871) (lf 62129856929871)) (node (lf 3449251) (lf 972858890352525332) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1409359877) (lf 1116991671687872523) (lf 6979895332) (lf 1409359877)) (node (lf 3288719403) (lf 9150566931048665137180) (lf 3288719403) (lf 3288719403)) (node (lf 14430150867) (lf 136347898544234) (lf 14430150867) (lf 14430150867)) (node (lf 136905775325369) (lf 7010510420318724866056) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1695883) (lf 1080983764853276683) (lf 104458973921342) (lf 1695883)) (node (lf 105015642742935) (lf 963869283418030132) (lf 105015642742935) (lf 105015642742935)) (node (lf 1794139) (lf 1130507970141470742) (lf 1794139) (lf 1794139)) (node (lf 3211553) (lf 8781316788803793485836) (lf 3211553) (lf 3211553))) (node (node (lf 7896026205551422750854) (lf 126455917625396) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 14161584323) (lf 1035937872303685690) (lf 14161584323) (lf 14161584323)) (node (lf 134156258156740) (lf 137999850209318) (lf 134156258156740) (lf 134156258156740)) (node (lf 3375445) (lf 855765297221861396) (lf 3375445) (lf 3375445))) (node (node (lf 55528894275619) (lf 14228111444) (lf 55528894275619) (lf 55528894275619)) (node (lf 14497161352) (lf 9150620998433449492552) (lf 14497161352) (lf 14497161352)) (node (lf 131957436235982) (lf 138004682096744) (lf 131957436235982) (lf 131957436235982)) (node (lf 1138746) (lf 8191210135125922136086) (lf 1138746) (lf 1138746)))) (node (node (node (lf 188423) (lf 126452897726522) (lf 7453313359374526644262) (lf 188423)) (node (lf 7583834161) (lf 8412535047308448284716) (lf 7583834161) (lf 7583834161)) (node (lf 12544182333624451366932) (lf 1130511267736879112) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 1040505) (lf 792708305905909768) (lf 1040505) (lf 1040505))) (node (node (lf 9731940489) (lf 136348770959466) (lf 999910174930747466) (lf 9731940489)) (node (lf 106115288719541) (lf 981884780365168694) (lf 106115288719541) (lf 106115288719541)) (node (lf 14832853149) (lf 1130511268944838682) (lf 14832853149) (lf 14832853149)) (node (lf 3440941) (lf 76970511826956) (lf 3440941) (lf 3440941))) (node (node (lf 8043492070650799079562) (lf 136351656640566) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 125908377182403) (lf 125352782102586) (lf 125908377182403) (lf 125908377182403)) (node (lf 1108016365720846502) (lf 138000521101360) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3211615) (lf 81369229459476) (lf 3211615) (lf 3211615))) (node (node (lf 7046750245) (lf 15301853284) (lf 7046750245) (lf 7046750245)) (node (lf 981896882577490058) (lf 112158642618444) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 974947) (lf 6124985639985762959368) (lf 974947) (lf 974947)) (node (lf 868363) (lf 7010510430214329516058) (lf 868363) (lf 868363)))) (node (node (node (lf 221195) (lf 105562176995392) (lf 909818391173873702) (lf 221195)) (node (lf 12282405043) (lf 9150548925446248644652) (lf 12282405043) (lf 12282405043)) (node (lf 52232775720983) (lf 1130496974353940492) (lf 52232775720983) (lf 52232775720983)) (node (lf 3547567) (lf 882780299124572168) (lf 3547567) (lf 3547567))) (node (node (lf 12013756563) (lf 109961632350236) (lf 12013756563) (lf 12013756563)) (node (lf 69823350956091) (lf 8855392018564662329398) (lf 69823350956091) (lf 69823350956091)) (node (lf 14967038159) (lf 16844898336) (lf 14967038159) (lf 14967038159)) (node (lf 3391803) (lf 7010528436916257636364) (lf 3391803) (lf 3391803))) (node (node (lf 1302559) (lf 119859653066816) (lf 1302559) (lf 1302559)) (node (lf 56630687899719) (lf 9150548936441364922432) (lf 56630687899719) (lf 56630687899719)) (node (lf 7584161865) (lf 1130534360702631992) (lf 7584161865) (lf 7584161865)) (node (lf 3391851) (lf 855765297758978068) (lf 3391851) (lf 3391851))) (node (node (lf 7046897673) (lf 8855211860285916020764) (lf 7046897673) (lf 7046897673)) (node (lf 1062970472097464516) (lf 981902373625217110) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 2056419) (lf 8191029983444245594120) (lf 2056419) (lf 2056419)) (node (lf 918820095219302428) (lf 111057654333472) (lf 918820095219302428) (lf 918820095219302428)))))) (node (node (node (node (node (lf 155655) (lf 85771235967004) (lf 91264163037220) (lf 155655)) (node (lf 58827026571307) (lf 810733703289798684) (lf 58827026571307) (lf 58827026571307)) (node (lf 1062970472097415308) (lf 1035945570495938646) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 1728691) (lf 6272586614173472079880) (lf 1728691) (lf 1728691))) (node (node (lf 1400971) (lf 1035937874786959432) (lf 7453277332776530870314) (lf 1400971)) (node (lf 1482805) (lf 1026915281496997932) (lf 1482805) (lf 1482805)) (node (lf 122610110882003) (lf 137998105100300) (lf 122610110882003) (lf 122610110882003)) (node (lf 3326217) (lf 74772159971336) (lf 3326217) (lf 3326217))) (node (node (lf 10182836931262867980292) (lf 125354795368476) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 96111964126363120197550110) (lf 9150548930943806783542) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 14899970264) (lf 16845176864) (lf 14899970264) (lf 14899970264)) (node (lf 3277119) (lf 7969786150348663422988) (lf 3277119) (lf 3277119))) (node (node (lf 2080595991) (lf 136352327729216) (lf 2080595991) (lf 2080595991)) (node (lf 1646665) (lf 8855419045659984740416) (lf 1646665) (lf 1646665)) (node (lf 1630363545428901930) (lf 1130525565012131902) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 3285391) (lf 882786896194338836) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1335431) (lf 1116987274916986924) (lf 972874282441244708) (lf 1335431)) (node (lf 1351106279510458404) (lf 8486403079600620503068) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 62127843418185) (lf 125352782151780) (lf 62127843418185) (lf 62127843418185)) (node (lf 7986667575) (lf 882780298319003656) (lf 7986667575) (lf 7986667575))) (node (node (lf 7527046280383705464964) (lf 1117009263874179083) (lf 882806686732550200) (lf 7527046280383705464964)) (node (lf 93696104730989123407855654) (lf 8412580087702768582708) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14564384981) (lf 134700107366420) (lf 14564384981) (lf 14564384981)) (node (lf 3277077) (lf 6272559594774731063308) (lf 3277077) (lf 3277077))) (node (node (lf 1237015) (lf 131952938975276) (lf 1237015) (lf 1237015)) (node (lf 4362477601) (lf 900825483422728250) (lf 4362477601) (lf 4362477601)) (node (lf 57731139018789) (lf 138004682096676) (lf 57731139018789) (lf 57731139018789)) (node (lf 3162443) (lf 7010456383720266088468) (lf 3162443) (lf 3162443))) (node (node (lf 1297071879269629968) (lf 126457528238156) (lf 1297071879269629968) (lf 1297071879269629968)) (node (lf 57730333810761) (lf 1116998269160849472) (lf 57730333810761) (lf 57730333810761)) (node (lf 69826572574767) (lf 138002265931850) (lf 69826572574767) (lf 69826572574767)) (node (lf 3219847) (lf 7010456384819777716246) (lf 3219847) (lf 3219847)))) (node (node (node (lf 4630618117) (lf 864791193073483830) (lf 7010528451209908797478) (lf 4630618117)) (node (lf 4228243499) (lf 1080949679992946716) (lf 4228243499) (lf 4228243499)) (node (lf 14430134467) (lf 1130488177992351752) (lf 14430134467) (lf 14430134467)) (node (lf 2056411) (lf 747672311913824264) (lf 2056411) (lf 2056411))) (node (node (lf 1187857) (lf 1080989262411497483) (lf 972885277557702724) (lf 1187857)) (node (lf 9076626847213796245654) (lf 1026919679543509044) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1558295504352788506) (lf 1130525562327777302) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3227943) (lf 7010456379322219577356) (lf 3227943) (lf 3227943))) (node (node (lf 50031738724379) (lf 12214288438) (lf 50031738724379) (lf 50031738724379)) (node (lf 46734412161093) (lf 1117004865827602490) (lf 46734412161093) (lf 46734412161093)) (node (lf 61029808365639) (lf 1130511270018580522) (lf 61029808365639) (lf 61029808365639)) (node (lf 3539285) (lf 972858889278324756) (lf 3539285) (lf 3539285))) (node (node (lf 1368103) (lf 131955757547606) (lf 1368103) (lf 1368103)) (node (lf 58829979639883) (lf 9150666034429723279432) (lf 58829979639883) (lf 58829979639883)) (node (lf 7584211025) (lf 6272523563778688778248) (lf 7584211025) (lf 7584211025)) (node (lf 13691347020) (lf 765696601867157530) (lf 13691347020) (lf 13691347020)))) (node (node (node (lf 1368199) (lf 9329164346) (lf 8781478932684030279718) (lf 1368199)) (node (lf 132503030833297) (lf 8043645201829859950636) (lf 132503030833297) (lf 132503030833297)) (node (lf 117112149942421) (lf 1130522262853320712) (lf 117112149942421) (lf 117112149942421)) (node (lf 925761) (lf 7453313342881852227592) (lf 925761) (lf 925761))) (node (node (lf 1543675923) (lf 131950456062064) (lf 1543675923) (lf 1543675923)) (node (lf 1116998273120780468) (lf 7379562420672666271798) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 14832803997) (lf 1130525562596212762) (lf 14832803997) (lf 14832803997)) (node (lf 3375413) (lf 747674506507878412) (lf 3375413) (lf 3375413))) (node (node (lf 18143888236565) (lf 14362001466) (lf 18143888236565) (lf 18143888236565)) (node (lf 125907571875973) (lf 131948912394298) (lf 125907571875973) (lf 125907571875973)) (node (lf 62129454243913) (lf 1103486374658949176) (lf 62129454243913) (lf 62129454243913)) (node (lf 3375461) (lf 8781397857995132813332) (lf 3375461) (lf 3375461))) (node (node (lf 7046897703) (lf 16107044970) (lf 7046897703) (lf 7046897703)) (node (lf 42336231399437) (lf 1026937271729553492) (lf 42336231399437) (lf 42336231399437)) (node (lf 679987) (lf 666607517010395144) (lf 679987) (lf 679987)) (node (lf 16644104312) (lf 6494019610548032061466) (lf 16644104312) (lf 16644104312))))) (node (node (node (node (lf 548875) (lf 810742494416699403) (lf 91266444738596) (lf 548875)) (node (lf 90067113590792198824411146) (lf 8486322014807327686684) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 6376005711) (lf 1035947768177016922) (lf 6376005711) (lf 6376005711)) (node (lf 2007253) (lf 693629114774667272) (lf 2007253) (lf 2007253))) (node (node (lf 42334217805837) (lf 1117002668079775816) (lf 93465468256298) (lf 42334217805837)) (node (lf 1387137825643986964) (lf 1035922480751755308) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1108007568621101266) (lf 1130534357749841932) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 3260685) (lf 8191264170624869285896) (lf 3260685) (lf 3260685))) (node (node (lf 117108525670547) (lf 136349911810076) (lf 117108525670547) (lf 117108525670547)) (node (lf 106115691372703) (lf 981884782781349942) (lf 106115691372703) (lf 106115691372703)) (node (lf 1802456) (lf 134701985955876) (lf 1802456) (lf 1802456)) (node (lf 3195205) (lf 8191183108030599725068) (lf 3195205) (lf 3195205))) (node (node (lf 6375596055) (lf 117661166649416) (lf 6375596055) (lf 6375596055)) (node (lf 40136939708425) (lf 1026926275271098432) (lf 40136939708425) (lf 40136939708425)) (node (lf 16175177901) (lf 134703328313412) (lf 16175177901) (lf 16175177901)) (node (lf 3391859) (lf 81370840350740) (lf 3391859) (lf 3391859)))) (node (node (node (lf 1597579) (lf 918833285130780683) (lf 882809985133166628) (lf 1597579)) (node (lf 97318390292621) (lf 918820093004709916) (lf 97318390292621) (lf 97318390292621)) (node (lf 12396716465226540187664) (lf 1080990361923174502) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 16577781975) (lf 972852292208590856) (lf 16577781975) (lf 16577781975))) (node (node (lf 647199) (lf 1035945568885194763) (lf 1071957873766481976) (lf 647199)) (node (lf 101717107957911) (lf 9150485879449511854132) (lf 101717107957911) (lf 101717107957911)) (node (lf 16711885015) (lf 137998775877654) (lf 16711885015) (lf 16711885015)) (node (lf 3277079) (lf 7231790286609372577804) (lf 3277079) (lf 3277079))) (node (node (lf 84023517546408279781031942) (lf 12080070708) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 106115624272048) (lf 1035933474257109050) (lf 106115624272048) (lf 106115624272048)) (node (lf 1603336999258325028) (lf 1130504672680280102) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3375437) (lf 693635711844433940) (lf 3375437) (lf 3375437))) (node (node (lf 2886000675) (lf 117661971955796) (lf 2886000675) (lf 2886000675)) (node (lf 99135754527527676485877828) (lf 9150566955237920948296) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 69826438291535) (lf 138003608223824) (lf 69826438291535) (lf 69826438291535)) (node (lf 9328607239) (lf 792716001010810902) (lf 9328607239) (lf 9328607239)))) (node (node (node (lf 10000343173) (lf 1116992771199516683) (lf 8781415882289246978086) (lf 10000343173)) (node (lf 7449600047) (lf 1080949680932519964) (lf 7449600047) (lf 7449600047)) (node (lf 8043744303020015894674) (lf 1130494775062216712) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2007261) (lf 7231889363602151653384) (lf 2007261) (lf 2007261))) (node (node (lf 5435957261) (lf 125353654730852) (lf 999906876395864132) (lf 5435957261)) (node (lf 3825655861) (lf 9150666023434607001652) (lf 3825655861) (lf 3825655861)) (node (lf 9224371956933029675162) (lf 137999044313114) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3457321) (lf 693631313797922828) (lf 3457321) (lf 3457321))) (node (node (lf 85232590831888008332066826) (lf 116560447045686) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 97926090784102505085681668) (lf 981902372551442490) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 108203214782563847118798886) (lf 1130525563669954602) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3359067) (lf 747678904554389524) (lf 3359067) (lf 3359067))) (node (node (lf 100066766635142) (lf 126458467762266) (lf 100066766635142) (lf 100066766635142)) (node (lf 99740291233317385855918090) (lf 954875279644983372) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 7583965233) (lf 7969624018563054534664) (lf 7583965233) (lf 7583965233)) (node (lf 14362402902) (lf 909811792090497050) (lf 14362402902) (lf 14362402902)))) (node (node (node (lf 900799099506311300) (lf 981890281211904064) (lf 855775195645329446) (lf 900799099506311300)) (node (lf 131953275011216) (lf 8486403088396713525292) (lf 131953275011216) (lf 131953275011216)) (node (lf 9003002018649834406084) (lf 1130534357481406472) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3219847) (lf 855758700689211400) (lf 3219847) (lf 3219847))) (node (node (lf 1812127763) (lf 136347898544139) (lf 1812127763) (lf 1812127763)) (node (lf 34638576115739) (lf 8486367065097252634678) (lf 34638576115739) (lf 34638576115739)) (node (lf 12913288357382577635406) (lf 137999849668640) (lf 12913288357382577635406) (lf 12913288357382577635406)) (node (lf 3506485) (lf 882782497342259212) (lf 3506485) (lf 3506485))) (node (node (lf 1279038238836817932) (lf 16107044922) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 125908377182341) (lf 131949851967546) (lf 125908377182341) (lf 125908377182341)) (node (lf 66528037642341) (lf 138001057890360) (lf 66528037642341) (lf 66528037642341)) (node (lf 3506533) (lf 765693307493105684) (lf 3506533) (lf 3506533))) (node (node (lf 7046832165) (lf 16107159664) (lf 7046832165) (lf 7046832165)) (node (lf 1495237412451287052) (lf 1117009263874359380) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 2007267) (lf 5682272789415183171592) (lf 2007267) (lf 2007267)) (node (lf 1138814) (lf 84667764621338) (lf 1138814) (lf 1138814))))) (node (node (node (node (lf 77978150488493595035746308) (lf 918828887084204043) (lf 909820588183601188) (lf 77978150488493595035746308)) (node (lf 11544125578) (lf 981870486714007580) (lf 11544125578) (lf 11544125578)) (node (lf 7449731147) (lf 1080983764853407834) (lf 7449731147) (lf 7449731147)) (node (lf 8121147495) (lf 909801896485847048) (lf 8121147495) (lf 8121147495))) (node (node (lf 86321394720901) (lf 1026932874555457612) (lf 96762392526896) (lf 86321394720901)) (node (lf 1098979476296319124) (lf 1080958477025542188) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1777753) (lf 137998641692692) (lf 1777753) (lf 1777753)) (node (lf 3211535) (lf 972852293282758664) (lf 3211535) (lf 3211535))) (node (node (lf 117110136348821) (lf 105564659515436) (lf 117110136348821) (lf 117110136348821)) (node (lf 105565935550622) (lf 8855473083357955145782) (lf 105565935550622) (lf 105565935550622)) (node (lf 7181492323) (lf 138001460477988) (lf 7181492323) (lf 7181492323)) (node (lf 3162439) (lf 972854492306014220) (lf 3162439) (lf 3162439))) (node (node (lf 14966579355) (lf 13422641224) (lf 14966579355) (lf 14966579355)) (node (lf 57730333745223) (lf 1035933474525855808) (lf 57730333745223) (lf 57730333745223)) (node (lf 1957999) (lf 138002265882694) (lf 1957999) (lf 1957999)) (node (lf 3539315) (lf 8781559987581718446100) (lf 3539315) (lf 3539315)))) (node (node (node (lf 7158066364012550996100) (lf 98963160465419) (lf 107759119400996) (lf 7158066364012550996100)) (node (lf 1062946280693907596) (lf 9150548916650155622428) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 6107603027) (lf 1117019159881777254) (lf 6107603027) (lf 6107603027)) (node (lf 2039929) (lf 6272640657369000624136) (lf 2039929) (lf 2039929))) (node (node (lf 1302673) (lf 1035947770123173978) (lf 882809985267433534) (lf 1302673)) (node (lf 101717107859607) (lf 8412670159695316156468) (lf 101717107859607) (lf 101717107859607)) (node (lf 136903762026697) (lf 1130500273559961622) (lf 136903762026697) (lf 136903762026697)) (node (lf 3277083) (lf 7969660049559096819724) (lf 3277083) (lf 3277083))) (node (node (lf 963857191810515078) (lf 116560312827956) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 5033730115) (lf 105561572507706) (lf 5033730115) (lf 5033730115)) (node (lf 134156258156770) (lf 137999850012710) (lf 134156258156770) (lf 134156258156770)) (node (lf 3211601) (lf 81366276636692) (lf 3211601) (lf 3211601))) (node (node (lf 12013887651) (lf 14227947604) (lf 12013887651) (lf 12013887651)) (node (lf 118760746287240) (lf 9150611991234194735176) (lf 118760746287240) (lf 118760746287240)) (node (lf 16108085478) (lf 138003608305758) (lf 16108085478) (lf 16108085478)) (node (lf 11543863340) (lf 747680006213517334) (lf 11543863340) (lf 11543863340)))) (node (node (node (lf 13221666949) (lf 119856096297018) (lf 7010591501604692099110) (lf 13221666949)) (node (lf 4362477613) (lf 8855247897879028072492) (lf 4362477613) (lf 4362477613)) (node (lf 48933972254741) (lf 1103483072902791176) (lf 48933972254741) (lf 48933972254741)) (node (lf 8523604031) (lf 8781415865796572561416) (lf 8523604031) (lf 8523604031))) (node (node (lf 3288604689) (lf 126453166358630) (lf 6979977286) (lf 3288604689)) (node (lf 66524816023605) (lf 918834384642457654) (lf 66524816023605) (lf 66524816023605)) (node (lf 1810651) (lf 1130500273828397082) (lf 1810651) (lf 1810651)) (node (lf 3309867) (lf 765688905285763084) (lf 3309867) (lf 3309867))) (node (node (lf 120407194837147) (lf 126456051843126) (lf 120407194837147) (lf 120407194837147)) (node (lf 117111478853827) (lf 1080983764853276730) (lf 117111478853827) (lf 117111478853827)) (node (lf 130857387704486) (lf 1130507971886301232) (lf 130857387704486) (lf 130857387704486)) (node (lf 3490139) (lf 882786895388770324) (lf 3490139) (lf 3490139))) (node (node (lf 3288653861) (lf 14630764634) (lf 3288653861) (lf 3288653861)) (node (lf 8043708269824413548682) (lf 9150566957436944203852) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 132507124990128) (lf 5682263782215928414216) (lf 132507124990128) (lf 132507124990128)) (node (lf 15436144742) (lf 792718200034066458) (lf 15436144742) (lf 15436144742)))) (node (node (node (lf 109960827576452) (lf 105562445267008) (lf 91264834388006) (lf 109960827576452)) (node (lf 3959857203) (lf 8412670155297269645356) (lf 3959857203) (lf 3959857203)) (node (lf 9003002018649834291348) (lf 137998104789004) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3318163) (lf 8781505937789120135176) (lf 3318163) (lf 3318163))) (node (node (lf 14161191059) (lf 100066027552796) (lf 14161191059) (lf 14161191059)) (node (lf 1414162721943142426) (lf 8855355989767643299894) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 14967070935) (lf 138001057775648) (lf 14967070935) (lf 14967070935)) (node (lf 3424567) (lf 6494001588452941152268) (lf 3424567) (lf 3424567))) (node (node (lf 120956816408716) (lf 112163071557696) (lf 120956816408716) (lf 120956816408716)) (node (lf 8412670170696942895236) (lf 8412634137495366893632) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 8121032805) (lf 1130525564609478712) (lf 8121032805) (lf 8121032805)) (node (lf 3457383) (lf 828743700665794580) (lf 3457383) (lf 3457383))) (node (node (lf 3825606665) (lf 7084324429206577840156) (lf 3825606665) (lf 3825606665)) (node (lf 130305886871693) (lf 1117009264277127252) (lf 130305886871693) (lf 130305886871693)) (node (lf 2023651) (lf 7453160220494521352200) (lf 2023651) (lf 2023651)) (node (lf 85771235573788) (lf 101162049536032) (lf 85771235573788) (lf 85771235573788))))) (node (node (node (node (lf 1335429) (lf 94565113888779) (lf 828759092217905188) (lf 1335429)) (node (lf 26941055131685) (lf 8486367050803601473564) (lf 26941055131685) (lf 26941055131685)) (node (lf 14966972619) (lf 1080983765792981082) (lf 14966972619) (lf 14966972619)) (node (lf 8523800663) (lf 765686706262540296) (lf 8523800663) (lf 8523800663))) (node (node (lf 112711552835717) (lf 1117004865827602443) (lf 1071953475720249392) (lf 112711552835717)) (node (lf 34638441930791) (lf 819754096684089396) (lf 34638441930791) (lf 34638441930791)) (node (lf 66526426865737) (lf 1130507970007253012) (lf 66526426865737) (lf 66526426865737)) (node (lf 3326223) (lf 5682263784414951669772) (lf 3326223) (lf 3326223))) (node (node (lf 954862087519248530) (lf 117659287601196) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 35738356162593) (lf 100064014712886) (lf 35738356162593) (lf 35738356162593)) (node (lf 15504007363) (lf 16844980260) (lf 15504007363) (lf 15504007363)) (node (lf 3293511) (lf 675621314945531924) (lf 3293511) (lf 3293511))) (node (node (lf 999903581552459926) (lf 116561923440716) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 57729796874309) (lf 1116998268758081600) (lf 57729796874309) (lf 57729796874309)) (node (lf 69826572574823) (lf 138003608223814) (lf 69826572574823) (lf 69826572574823)) (node (lf 3473785) (lf 8781623037976501747732) (lf 3473785) (lf 3473785)))) (node (node (node (lf 2483101701) (lf 1116991672963498036) (lf 118754235842596) (lf 2483101701)) (node (lf 3288719399) (lf 981870489130188828) (lf 3288719399) (lf 3288719399)) (node (lf 14698586323) (lf 1117024657439916144) (lf 14698586323) (lf 14698586323)) (node (lf 136905708437720) (lf 747672309632122888) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 1302663) (lf 1080983766665396314) (lf 104460584534078) (lf 1302663)) (node (lf 135802505322647) (lf 963869284760207412) (lf 135802505322647) (lf 135802505322647)) (node (lf 52232909840411) (lf 1130511268676403222) (lf 52232909840411) (lf 52232909840411)) (node (lf 3244321) (lf 5682272791614206427148) (lf 3244321) (lf 3244321))) (node (node (lf 1269787) (lf 12080463924) (lf 1269787) (lf 1269787)) (node (lf 15235326147) (lf 109958276907066) (lf 15235326147) (lf 15235326147)) (node (lf 1892455) (lf 1130534359494672422) (lf 1892455) (lf 1892455)) (node (lf 3391829) (lf 882786895388737556) (lf 3391829) (lf 3391829))) (node (node (lf 3557138469) (lf 119861129461846) (lf 3557138469) (lf 3557138469)) (node (lf 118760746287240) (lf 1035937873914544200) (lf 118760746287240) (lf 118760746287240)) (node (lf 16040902862) (lf 5460866824533992112136) (lf 16040902862) (lf 16040902862)) (node (lf 12885426187) (lf 82470351978518) (lf 12885426187) (lf 12885426187)))) (node (node (node (lf 319495) (lf 126453166161978) (lf 828753596270444582) (lf 319495)) (node (lf 7583703057) (lf 8855256905078282829868) (lf 7583703057) (lf 7583703057)) (node (lf 1531270608053633044) (lf 134699301781512) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 1040497) (lf 7969786148149640167432) (lf 1040497) (lf 1040497))) (node (node (lf 11879456909) (lf 8456585227) (lf 1071967769371410506) (lf 11879456909)) (node (lf 136901614297269) (lf 1035927976698921014) (lf 136901614297269) (lf 136901614297269)) (node (lf 1810645) (lf 134700509741082) (lf 1810645) (lf 1810645)) (node (lf 3457325) (lf 909804095509102604) (lf 3457325) (lf 3457325))) (node (node (lf 981871590655615114) (lf 12214845494) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 117111747322053) (lf 126450951569466) (lf 117111747322053) (lf 117111747322053)) (node (lf 62129454243941) (lf 1130525564072607792) (lf 62129454243941) (lf 62129454243941)) (node (lf 3244383) (lf 972858889278357524) (lf 3244383) (lf 3244383))) (node (node (lf 3825606695) (lf 15435907174) (lf 3825606695) (lf 3825606695)) (node (lf 981897982089117834) (lf 9150666036628746534988) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 974931) (lf 6789068426640514777096) (lf 974931) (lf 974931)) (node (lf 1138794) (lf 747682205236772890) (lf 1138794) (lf 1138794)))) (node (node (node (lf 352267) (lf 105561572507659) (lf 8781559997477323096102) (lf 352267)) (node (lf 12148170915) (lf 963864886713696300) (lf 12148170915) (lf 12148170915)) (node (lf 48934106488855) (lf 1130500272888872972) (lf 48934106488855) (lf 48934106488855)) (node (lf 3178761) (lf 7969876220142187741192) (lf 3178761) (lf 3178761))) (node (node (lf 14161240211) (lf 112160655638556) (lf 14161240211) (lf 14161240211)) (node (lf 69823350956087) (lf 9150539923744552026166) (lf 69823350956087) (lf 69823350956087)) (node (lf 14967038111) (lf 138002265882656) (lf 14967038111) (lf 14967038111)) (node (lf 3440955) (lf 7453250294686092181516) (lf 3440955) (lf 3440955))) (node (node (lf 2214846491) (lf 125357211287616) (lf 2214846491) (lf 2214846491)) (node (lf 98530627489893313900199942) (lf 963875881829974080) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 8121032777) (lf 1130511271360757822) (lf 8121032777) (lf 8121032777)) (node (lf 3441003) (lf 7453340371076686266388) (lf 3441003) (lf 3441003))) (node (node (lf 10920940896786848202788) (lf 9150359765465805717532) (lf 10920940896786848202788) (lf 10920940896786848202788)) (node (lf 990904631520952460) (lf 8855419057754612645974) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 2056403) (lf 675614717875765256) (lf 2056403) (lf 2056403)) (node (lf 981870490002604060) (lf 122052770775072) (lf 981870490002604060) (lf 981870490002604060)))))))
set_option maxRecDepth 524288 in
private def p31670 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x13c0bc51d5882e106c6cb51d38e4219e605886790d3d474634c80b0a39f02c41c08699239b1e6438d51cb80be018469951c984122d828dac33909060e128b0d147152300c410d4a8b883635624fcc581067212fc1e849f7810a4582337ca8b152216a454b40098012467c8b88d7d0cde27dc4fc8c7c9aab1ab40944a8181ca03bc8be8cd493f33504066807b04860cc46788313062a0af40be819d032a32d46a789f919a927de6be80090cde467c325807f04922a041988313062a0a7415e817d033a06540bb91b50442472c20e8d55019a08848e48caf195a0c944fb51cb9a06339c8df89f782d227da8e4c05d049201fc05886990ce61ab409491c901de339a8e4c05d025204b4077848319c146d663b8c73191a31d406b805d083a46c607791b8a35f00040944c7f81b610448da46e58dca02c2540cd7d001219bc5408c7e99e7013c0364a81849201fc1988cf306260c5406582bd02fa06740ca8cb71abe335c4fcc41d02d246ba337d19f22e2019c32586470562454c18c81cf0176030c0be819d032a007c01a81ab02ee0f7c8d8866f19e6335c63f8d111a82357c6ad8169097e088c4fc466f80ba4724540866f043e088463c4a8180ba2a0468e51c98c9605dc3238c7d1a1a33546788d4b1a9e08940b484bf13f146c60cc80bb22e246c465a51c7a37602c28dcd1b9016147163cc86ac97332e945ce85a91731470e8de81d0a38333f41928d6ea37f340c1928d76a37b17f42fa85529aab090c65d8cf719b2017407780d7025235548ddc6ad0f321a628dcc69b236f445409451b58162172c372c69d04c219de33b86e4a367061c0c58cc6a34701f403f8cd49a2b036c0698c64801300248d141eb8f4a1aaa004c0090c92020c8d6823500ce35f405b817d033a06640ca8d1500fe09248d981cf056245ac0f551b39a2232c46688ced1a42035c20e91af010605940b380a300a6325a8d7c05d23054696058915fa2be19fa8c9c483025d355665d8d7700ba10740584d15832a06640ce817d1a82335465a8d4f19e2090c03e80ef00ba107406b80b10d3219cc3568d15066246941894d1580ce0ac40e740098c92020c8d682351afa191c00f8031006a45f468a80b7018605f40ce80a701460f7c1f08165001206648d74009806245f40d5801f0c9246b411a806700fe09248d9805d00122a0466b8d5f1ab603bc20e84bf0b020f3c8c9814e8d6f1e1c35b4a8183da087c337806d18c519be124807f0c8e105c2c08a8104221b5433786970162035c66784bf1a0500266888cd119da348468e80ef01ae002268ac06706320ac48a7806d03d6344468a81f7189907ae0f58c5503e235520f5c1ed03d631628d9c649235a08d48d8831905620af465d8cb703d632c28d8c03122fa00d432380c3033a06641ef8cb7196232b46618cc7043e160425f8a80a35f46bc65a514f816e453a8d7ccf11a8233546a78d4b01ae090c03e80ef0013107425f8008a35b06c410d51ab86520ac418951a986360a7418951a7839e469614e8128a3470c6418a82b1066146068c086aaa3431e9c35a519f8c9208ea8cec1e11a7d466e2e68dbca3331e9438b519781621a5433587350851465635a86758f4e1a5a004c14f0d6a1adc33786750d2e1cb405880090795464e35b87870e5946460a691810d65463e18a80c5063610240d080b1231b457c35d518b8c8e4626042815ea2bb45740b48083191d461e30085f500ca019c1639156a30b02dc135518381621a548c0c66b0d76068a8bfc0dd00d945f60ca9146a2f71abc3c386c8a2f31aac3d2867ea2eb1af4351c7a70d4535f68ba8d7d065235948b78d2703ae34fc8bbc2b1063135f66be8d2703e636f28bad16f062945ce3d5878ca2e3021c10b511181124442365c6770d9545be325916d833a142a8b5c04d00d91df63d4877ca2d30acc09a51678d9602c433b869ca2c3191c8b05165876645428b1c08522c303e40b1515f8f4a1a528aec16502ce05a46558c8f22b7014c0515159883236928abc0bf063145560f68d26a2a702dc18c515180c601ca8a7c3310629453632f8a94a297038413751498c9617fc2f6836308dd451e323913f810a058a37cc60f06be1394237467d8cfa1be23d0d13f0df506d630784ab0c8506ce0d981b50c1112de30584b70c7d19ee33d87a0a28b1e6c374c7a90dd1450e308827d052d4506316860b05c2190a379c7ab0de544fe3d586e6a27b10dc22d47918f2217a289dc2e106311d063ce8740a273182c32047038eae1d9438151378e7a1d3e3d5874ea26b182c31f5133a2561822375c79d0dd544c6196912f84d20312896c439098544ae01880330a4544a6274809b02ed449e2fb85ef096a18fa892c499224710d422c5121803a00cc1b9511f80c60384036511d81e2046a88dd11b1d220e4c744511ba2323a541cb8e86a2330e9c1c88e8aa22f1c7488ac7870d5d444e05e80c1006d444620f83dea21f174c886c4230189113e07b844ea21713842015109881610b2883c06300d91d6e3d2875aa20b03c408e510389c2101a322c4b90c8944063058644a1ff10a487ec71721f71e9439a50f98c96143a87bcc63097e31a287ac4e90ca51da63d487688be317fc2f8859521e7138432950f1878a131a877c0ff02b943b630185f9039e1562875c441088600da874c4390981439e0e482d103fd) (ReplayFast.packedGroup 6 0x46b2912c05b19de31ec06881a10076489436052278cba30aa64bc03d192d489603587870d09488e341868ca42b03bc094515f85e2083a8adc19506292b2603f820e8b6b16d437dc6490ba5057e042864b0c8e09ac05b80df02be451c079817a8c830aa48af86fb0c811bf63d486fc92db016c0688181034204a48e286be8c8317d42f689eb0cba190236bc2a90dae335c5648c4703ee078466c8cd30562336c196896c95931b5c66b8ac9192219248ad8ce519d6175c2e589e68daf2b2464886d72327018c90a46d7988e1b5c91183292325488e36b82a90c0217d491186fb0589488e61282a9056e464a910c73b0e121a4a36bc2a90dae464c1588c24a32733640fe8ce88daf25b466d46918dae1d8c3484ac99592457e4f58661130519e633c873a984b334c0f48ce892db27ac4b682fd13052b261548ac90df70b8437d4b8f927e26dc082890a95930aa40818ac90bda17d466c893f05b2190632089e8959317b430082dd052d1b3e3c586ce958302c48af806a957b0074026895982f60582154c96d0552256418189ea955702dc05f8cf28f5b192c285467b8cf61d123a8c32906250aa64b682a912b11bee8c989ea8def19cc69542a9a44617b430082a9052a0a6437b86fb23d20ca46688cd703de33a237dc6010bda0a643238cdb1a2e02140798161228e044c05f80b700da316c0fa8d8a8def0bac17189828553488c2f685fd0c921bdc15483131556345c0e18537171d1bde167893e8cb71ea43a842a993d6188413d85ed0bfa192432e82a905ea1bec37f87ab0f3a1b9c37b8289054e070c0ee81d70cb614dc612465b8bda17d43208d8b0652358a154c9eb0cba2b34310827b0bfa17d417a86ff0e0a1e7438586f70f5a0aa41538127038e072455e8ac90cb6165c2aa4abd8c8e2b042fa85ff09d613b49108abca44719844f55221895e124290fc69d0161487666d89f71979486e65d89f719b11cfe3d4873ea43309dc145521784ee0bd290ac0e119e548461ef8d82963f086c6a24af196622bc417d830317412bc658f82fd15e147ce32485d6a3e3198c61d51c184ee0a228dfc085042d464e32e89e8a2c3065418c50f78cca30f24fbc19313ed2a0e042864715052a3e0428647007600f46418c9f150703cc0b8816094fb09ec18182f494cb33542c08ce2864b43dc623425384a60c5454782510661096e54184ed14f9094e547917104a217d42ff817d032a06640ce91a306620c4c24a829d14ca47048df841904a6096c1928cbb19b2120c8abc0ef24010c960fc83251a0d29963238a6d14ce29942768d7703f236da64cc23d047e34a2540c05d1a9e3524540818f23252a3e1288a8f0ce6485464c9157056248448adc04f23e5455e54782510ce648548b086d322e2468c8ab831306320c6c061819d0b7617048ad8cb31a5247c469c805d047a1b9420c8d32a2b709440e7801f23e6456c63681ed1a49326632581751932019c15891530632073c05d801f014631c44794c998c9605d46778cd31932059c479521584a219cc0ca917d0632007415891f32423313c903c1ed1a15477606e91dca3ff192c8fbc4230a1547a6079917ca2b707bc0fd8c4c992702dc05d915a98e3324c8f48c7102ce31d28f4c16d02d23242649cc93199e05ac63b4a8fa4122a3c12891f3003a45f40eb91e8a3e7018c324806d017247ae2ed85baa3d32454323892123ae33440a388f2a2d301940cc91689a3316dc2df85c108121b92547c66b241234640be914701e60074042864702be018c3258a8ea36f33fc0c08cc29a33018c0be8d19003a45a43694d1980c61b4c159915300d92a3e8bf817a8da747ac656817f195d1b260be8cf102fe060466a89f7196919ae128866a8b5f46dc02f869b0d9202c42d781ca8cdf1e94369466b9afa19cc02f824323fe035c90892150cde020405886950cd61a245478039009a01448cf917123d2075c63c8d1907ce02528f4d20723d231f2547c0090bea17f49088d7d0ce61574031864900da03748cf85d722e2078c8fa91f7151e3542337d21100c619cc0048d7d0c96192432385fd0bea15742eb866f23e602241ef83db00420cec8bf8406a3e7078c6d5466f80c6192c3248647017202f40368021009a01448cf840707ba47d48f9866ea42b1044909c41b1b3548469048672a3ff47fc339520f835e152c0e5520d8f321b1a905c129196947ce8f98d1ca413075c0f08c4ca40f08941108d0ca3ff075c67646838f321a0a339c67322c3066415983188ce700248b091f1196619cc0c08ceea2c301e403e807f19a634a40ca9160a3e3031c0698c4f00c647fa339c009196601746be9203048602c434a86990cd619cc35d86ad19de47c402e8129053a0c4c18d81a6a40b160469a5203883634ca900c05d016246ec09751ff81a60334627916b18f547c607280ef23e147f632384790906140c69c51fb81b602c28fcc7ab0df547de2e585c51b6147d62a1854b1b452a3e547866ea3e7087410f91711a9547c68be8cd2a3df030c18c51ed973e19745d051eb8302061c66751e9843e31e28f3cd350a96365a8f2c7a70d15472629591738bd245cc3b34c2f8f4e1b52547d1c9185d2a262cd8c148cdf2a24547859b0cdd478e0bf816923c302c404991df8d2a1e9434451dd8106013405151db96ca166c5af51d980ca01bc8ebc64b009a)) (q (ReplayFast.packedGroup 6 0x49040a9801101d2083c650821d00aa028a642ccf102ce326a191c00302ca49146929229234645b40be805b0a6a493c05886970f4e1b5435a80b701760c8c17881532522004c0088c85041e0874051928f072a322a191c165248a349491491a322da05f402d8535249e02c434a87a50e6a02dc05d8d4d19e20e540b48c7d00a64a52001c165248a349491491a322da05f402d8535249e02c434b87a70daa051c9488323000600fc64b8d0d18f249841074323a48a349491491a322da05f402d8535249e02c434a87a50cfe0c8c6809297872a01aa94ac0a507c210a2191d2451a4a48a48d1916d02fa016c29a924f01621a543d286bb0646069a949c05b02554a460b48cf119da06b4111820e990b34949148535249e45b41909245234605f405b80bf00ae014c63e924119094a3e9228d252452468c8b6817d00b614d492780b10d361e1c38386990f321c6c19080b7017e0e0429f830783aa09ac14e831b060d490602d80b10d361e1c38386990f321c6c34b87a70daa0e3c19a83810a7e07440ea81ab053a083c9208306a51b007c0e8528b8906330a944cd2524524914943c64114ca33aa1e8c58107a14a169228d25245233540be805b033632d490a919105f60682927c247249d4a0e34c87990e360ccc01a805b071e491c1c0523b853a073a8b6c5351677106c2068db28a6b34949149245018602ec03485ed0c8e17f4324916d0832104c2068daf1a9a33946d88da7033a0e6c1ef8d8506760bc41dc85351b262cec2938d1ea2db030c2dd85c10b7e14fc69292452452468c0be80bb00b6191c8b692831aa236c41238395016248ec34c842b0f320f8438d83db07020ce46d5528380b602ec061817d1a4a48a492291a30b7e14fc8b6839b247616ec2e0842f03ea347a91dc6470e721cec3cc87090e361a7c1c080b106660ce412383df1a9548468d18cd519ca091c87d516da48a192c908916d19b5484606185bf0a7e05f49088d8b1b6206640ce8395199648ec6db5211a4224a0c67c525ba4b60e0a941c3211a4a46ac0fe8cf6a46b1ea468152118736030c2dd85c10b7e14fc02d921109d6067493f8d85246a4a061c0925b8e2e49563d2924b8e6a10ba91ac005002a496a908c3211a4a48446c391ab03fa35da908c39b018616ec2e085bf0a7e05f402d9211033248d491dc0ef1741484606180bb0c8e361421787390f321c6c1c083330672484291ac3211a4a49140cf91ab03fa32ea6b1c6830e712e8602d923486433494922817d0186016c1908cd71742355c0cc819d001232dc6af85bf01de14fc6b18d590736106491ac4830256445c1c14ba18642030c3248ba1151647ac6b24ba186422e846ac4d558b0219545b54cfb848e0bc4009801502a60f2410a4ba1a48a349491491a306423504123817d00b602c434c87990e36030c05d86471ac60e6c5d0838106660ce491a4ba1818614fc2a092548643030c190859da4f216ea190c59d1a4a002467c83211a4a48a400492770b3a49148d1817d00b6342493480b10d32333c678832d0f320bc459b8b310e3616045d043219a4a1674004832119f12e8693480c30176016c32385a919fe0f7c67e833306760e041c78cfa973b198460d4af189064802372cd252452351492291a3018602ec02d8647007e06b400b821106661604908459d9a4a030c93c85bb00121b942ce831f1b1a17146c5459da4f2349406185bb00120cb43728259245249dc9228649250216746758d53046a49ea2d2c7991aa9167669280c3017e02ec32381ed0b3a073c9258af1006a160491d459da48a349491491a302fa016c2ce80b10d361e1c38386950f4a1aec323829d06160c1c2cd86d7170a051c0d0459d8b3a16945d046e59a4a030c93c85bb00120cb491492450c8e1b9412b8ba5170e2ccc5ce82091aa633546a286590296051c1818d4f033625b465a46e59a4a48a406192790b76002493b832d248a05f402d928323461b945d28b33173a16ac91b8d8ca5070c7c940c1ed1a2d47568ea8da5082636b293fcd87033632f293ec695016149ee18f82f114c549e632485daa4ef49441208d44a4eb0eac2175273872a10ba938d271049a093c69852719a7e092c6c6526f8c8e35146a58659097e3052936c5fd0bea15745af526b817606ac0d7821b196949a620d8cfc8f53067467c478f8f521e3c2f45267835e0bc410e820ea487191c92182fb05fe2d6a932c64715da2e2c1818b2ca4c7485435587a50d76069a930c21d1925497e1788306a4bb481c695519181de01f48c8525ba48a336c077807d01a2030c05d805b0c8e01ac33f87a50cd2005c19983df1b060ce46c04b1f817606ac0d78b1e9a4b349468581f51a7949662ac85bea4af14fc2df4d2583b607a469252558b7e3592929c7870d82068a928c247047a355a927c24f1aa5493606880d51a01492e9148d0ca493346c0fa8da2a48f14fc0e85159883a4562922c1970f59490e3238b0f05fa2b728c6c0b1231a069a920c31b043a09aa91fcd57054a32da33ac017016219d4336523d85661d4291bd23719d548ee1ef8d1ca47301940cd848b026d48de1788d52a46b0f7c6ad47118f321c42919c0f122d11c863848720a463020c1178216a45f197451551dfa3be02c2916c6970161465617880b1232a053287dc0b1085e43ec34a522b9a820bc46ab5229810e) (ReplayFast.packedGroup 6 0x354c04391ad258f34fc0ed8d26a4af108c95c92290b76352496285c124ae354438b839b0f4a1cd42178d4ca58b4b046cb92c38816366a960c413081a369a95fc241049634aa95dc4230b39495e32380030846140c23c805b1a420ce492b8384a573108c94fc5fd0bea496290ac0ef054a4802184cdb90492106c03e800300b602c434c87990d5a0c2469c8319053a0af442ed215198d0c2694f92bc802b4ae403e818905e200541848d5e861b19242e585d716de16a45b3430983f636da00ad2bb1b72367c20d824900b602c434a87a50d321e6438d86c710ba019c34d87870e0e1a5c3d386d50e6a36bc00a92850a7e07440ea81ab053a08542d4830c802b09240448647066600541ef83dd042a02e41f083090b3610aa42ecdb90492367c20d800300b617f42fa8d390aba06bc2a581cb10ba0e0c14e82a508f204ec66352bd83c2357a95dcd9f072a36ba95cc0d11a054ade2a08b5ea56b34e46dc85fd0bea367c959c55d2563152c5af529f80060c5419481e51aed0f0e94d8091078605160a280168b634a7c2e585b1255f0e5494e8599085d4a761ca80890c8e4a72956c0b10d2a1e9439a83950b8e10ba94ed29d25094aae2a58d36a55334cc953c5411a794a960018d31062a0c6c0d08ceea5470a7418c52a18676037c203529f80b60e54044864709da0dfc94ec42906660f841ee52918b36167c8ed8147148136366be8d8ca2b3034c06a8d5c8a9334fc0f08d6485df48a46a6915900fa062c02d924f01621a6c3c387071aa6196432482ef0612175c9488d40861348a49278309063619242e9827085df48a46a6839522b201f40c5805b249e02c434e87630f121a6c3c387070d2a1e9439a8d530cb21924177929d0a7e151c2a485e90f261e2c3c0929f0bae35042e5858918754a7e03380890c8e07540e8829d006a0c2c1ee831b07c209c42e0842aa53b171c2d9529b8076025294cc5411b554a566d685fd0bea15748f38b64a523172c5b7528f83ca07846b883291ab54a0e205805b06724a0a944c5bf0a7e102c06a807d00b6091c05886970d321e9c3cc86b50daa1c6c67d8d9f250b016c941c395070149ee0bf8d02a4eb1cd42155249a25e0ca48c35247991208dc110927aa48b103c06a9272a3530dfc8c8c479026d45b602d81ab002a06bc1c092471a6935fe10f8252974335246a68cb508320e545d04d55810e086c01a864708420f7a690cd4b010e46b465fcd351943076c68e4003a49a000a64fc2f102a5325e6848d8d22ba0bc410e81530022083a4fcc69f01611ea61788d548dcb331c25f8cc28ce319c41238d808ce348a46a445ad9b4a10446cd45358f3219c2190d24f2351000e0019248833f07f46b7414b8b7617046d192751b35000e9228d252452468c0be805b0a6a45b40018ceb19aa325c12480b08007000c29a8d252452191c0a5832116aa067c0ce8d451b1a34842c08d82833f191c0a5832116aa2d6c4fc8535248a17f42fa819f1afa16a42a98b528643052c4fc800302fa0c842d6819d0f52464465e45ad93f245b429a92451a4a48a48d1817d00b6067c6be85ad016209246bf80ef196916b61908c9f01de32fa190c9f922da14d40a286e5033a35fc190414b994227e4001916d0a6a49146929229234605f402d814b250a02c494186470bea17fc24a819f0b5a35f2942c9f9248a349491491a302fa016c34a86970f4a1e9c33f86b5029e0004077806b0736332a0a5cca113f2000c8b68535248a349491491a302fa016c0a58c9f016235fc941c19d235335141248d8c9aff3494914924502fa030c05d805b0c8e067c6be8249196a353c24184bf2526352c35783df0f0e0ccc19d871d06fe0e3c6a34c9f800605f434a87a50d76327c0d187a8993f1a643cc86ad0d2a1e9435d89f9000649140be805b033e327c65f81a12352485265fc9f922da349406180bf0176191c66384bf19860f7c941833b197d27e6001916d0a6a49146929229234605f402d8127033249fc6a28d8d049202c434b87a70e5234844fc8d829a4349146929229234645b40be805b000614d46c68d45049202c406180bf0176191c1ef9283067635fa650c14702861b940ce85350dca35f40cc8d252452191c2fa85ff092a0c842d6c249196a353c2418bfd0b5a3002190c6e503320c8469291ab22da491491491a302fa016c05886990f321ab46509293090632ee6bb81f11a41328665d81f11961327e0be805b246a32bc649c48302551b960b2800322da14d49228d252452468c0be805b1a8a363467c824902ce05a40588c9f19061a5c64987a71a2e087433686d50dc9000e8b68535248a349491491a302fa016c92780b10006325e8b685351a4a491406180bf0176191c94483df25060cec66e4003a48a349491491a322da05f402d8535249e02c434d87870ec21a643cc86ad0d2a1e9435d80031942354c6788c97250a353c930c65909e5328600192451a4a48a48d1916d02fa016c29a924f01621a5c3d386d50d6a0bc40a680130022083c10e928f07360e546d84c97800649146929229234645b40be805b0a6a493c05886990f321ab434a87a50e6a1aec06180bb0c8e35346788395250a353c25f8d4b08520c8e1f083da800749146929229234645b40be805b0a6a493c05886970f4e1b5435a8321016e02fc05d816500060c8c6388c8505e2))) (q (q (ReplayFast.packedGroup 6 0x86a8edc41b23b6496a1eac41b0c8e1a5434c87a50f321cd438d842906fe0e0c1f0833307aa479a68ec3950b5a051494f8d8d083617d42fe855d0c8e1eb4001850308f201f402d833906fe1c5c38d87a50f321aec39a8699085e10a41e28d1d0292051c05892a5849a4a9268ec5c116d6167c5a441458b5a1eb421181451b023474956cd5900124a9e0f08d329a3b000c2d687ad028a360418c829d08463634204807d00b633f40bf92a724520af46a48d1d19814a9e0a285ad1b022d9e0018315065235bc0f28d32828b16b43d68423028a36145b38d5d001246c60f08d3696cf000c2d687ad028a361418c829d08463634204807d00b634040bf8b6724520af46a68cc51a3b09248d84b67828a16b46c28b6180060c541948d7503ca34da0a2c5ad0f5a108c6c6841f081201f402d8649072a05141248d1d0bae2d840048d831aae16042e58b67029243ea5b0c7ad0846192468e8b60a5472d245b5859f16cd46f634c87990e361a543d28735072a4a0c2a58d2b1ae3172c2174d1d8b5a1eb42118d8d028a092420f840900fa04fc001805b1a3a35c46c18319057a0a7436991b1198535c66b885ad0f5a108c6c681450c9216045b591bd16be167c2e98b669ae3102403e85ad0f5a108c6c681450492016c0a492ac9a3b16b43d68145083e000c68e92a31a6a360c18a81e5065235c2951c7ad084617d42fe855d0b5a36342c08b5f0a964a9a68ec5ad0f5a108c6c681450492107c204807d0006016c0a4814701621a5434c87a50f321aec38d86c7254a06bc2a5928303964a8c6c141458f5a108c2d681451a3a48a40048d449a3b1eb42118649028a2d862eb85ad1b1a107c20485fd0bea15745a281491692152c1868d2a9693476c5b04b458d5634725a1c1e11a691aae121824d1a551a2e6a081e11a51051620480b9017a16b4001805b028a48a46a28319062a0a7415e831b19e21b2465a80ef12da04a40b28169190a1aac63e80530f4a029439a83e1167505162d687ad0846363420f8409017a01f4001805b0bfa17d42ae868b168a2d0c0a292311a52093496686c923a505160a2817f18ed2d0e325864901160f942018b42968b352c8f38d83042e476c18a826516c12d0e5a28b490b522d0a345c5ad0f5a108c6c684090172030405e807d0006016c0a4814725aa1a2c0a292311a8a34a4126918f19e105162d687ad0846363420f840918fa051463d52d58b5a1eb42118d8d083e10246a58d35028b09340a2468b80760f94049868b0f4e1cdc59d52d38b022b822d6d24d0b594ace03380c4997f369c6d98581197d4a66678923118ed32fe2fe85f5256634da2d6c7ad000632fc20f85ad25324b046cd91eb8c9210448f58da4a53316b43d68003197e107c324841b081a36cc96091ea8b5b191c3d68003197e107c281847901120f7c19d833307b60f842d68247031201f402d80b10d2a1a643d287990e6a1c6c94c8d911b364b2e1d08428a583022432383df067600a41ed8649018a037c881529980b62cec1bf838f1b2532fe65f92c11b2e32fc96092c2a51b0c7c5984cbf8b5a32fc94687a91b2d4a3665f85ad048e01f40c4805b01621a543d287350f5a33ec0a58da4a42b062403e9214a4e70a944224cfb8846369265fc5ad048e01f40c4805b01621a643cc871b0f5a000c3238cfb0f5232fc281847922da4a641c1516d872a369a65fc5ad048e01f40c4805b01621a5c3d386d519f61ea465f80670b2e1a643cc871b05e219246d3839522da083c10e92731ab6175c2e5865516dd49ce1ca807d0312016c05886950f4a1cd405c826f24b317042174cbf99f616b43d48cbe99f716b4123807d0312016c05886950f4a1cd43d6925919f636b421185bb0b8249cc6d34cfb80ce16b4123807d0312016c05886990f321c6c34b87a70daa1ad434a87a50e6a0bc43d680030c8e33ec92e839525062cec1bf853f07c20f141f28479251a21841098503043a02e421180a7191d49663d685fd0bea4b2c6d6842324b14b2e2d6824700fa062402d80b10d321e6438d86970f4e1b5435a86950f4a1cd417887ad19f64974001805b0c8e0e5459d837f078a11e410a8503035e108c69f525d8006016c32392570a0611e41c2853f0b7e36ca92bc4231b652cee1ca84288b5b1eb492b925d2596355459d85aca59735242068d4ca4bb191c20f808907be00d410d8647083e02241ef833b06660f6c1f08d491a8e4b4c1c787170f4a1cd42148d4ca4af1eb492b91d52596093c0c487ad00fa016c05886950d321a6c3d287990f0e1cd438d870724ba48a46a58d49259f48a419c92d3259e35346a085cb24e54b4e001805b0c8e140c23c837f072a3532967d22900ce093c05c8d4d072a4a0c29f81d5085e0a742e0859f04e20c6c185525da596093c0c492cf028a4974968cd3303c2356292ec24f0312347668e8d3503c2356a68ec07d24ba31e602d80b10d321e6438d854b25060f0e0f08d5c828b021c03e805b016248c410b821b043a06ac0a28d970d2e1e9c33686950f4a1a2403e805b1a36321c01f83c2828b01f402d80b10d2e1e9c33686950f4a1a2463c803f03b634d463d8339028931e634b87a70cda1a543d2868900fa016c68e8c79067200ec0a2c14501214b3e127807d0312016c05886990f321c6c6a58d291a924b362a592831a994b2e3d692572593) (ReplayFast.packedGroup 6 0x1e9c35d872907a2069c67f43d186720f426a1c37f00260ce40978cc29a1b0f3c8d592291a8607c46864d698612353a690c4eb0f590bbe1778d81079e48a48ff82ef028a191c3248da51a920bc45aa8b5b0b36174c5ab42ef879e000c177830783124b6a177c3cf245247fc190814500fa016c05882ef0d2e1e9c39483071b0e363420f8d8306724b92183c3cf245247fc190807d00b602c434d87870e0e1a643cc871b0d2e1e9c36a86b505de02e4033814519ee0bc40a9801300224a14107853f043a0c1a67bd2291a9e107c240c69b0f0e1c1c34c87990e361a543d2873524524b249678d4a85df0e548ff83cf028a01f4001805b01621a643cc871b05de36342408cf71ad207c468b448189d6191c2fa85ff092a32f42418bfd070616a460042ef80fa016c05886970f4e1ad42758425072a02e405e83cf00ce051432382ef05e22d6c9208b3902a2054c32c8d9502ca0394074833b19560f7402b835f02390bbe34d87870ec20f041e781452592499c24082ee99ef019c15b81cf03aa00c429f813d08f20e0a5b3cd811a9246446cf4b618312062c6c34b3f8d2a0c343d2853f0e6a3482186c6990f321c6c34b87a70d6a4a0c942830d1b050f3e00183cf16c2102459f929f242635f259fc409081a2cfc9744b6196c20f3c001864b167e142a5b0cb6716c20f3a5b3ccf716ce0f3a67bc3cf00060c541948d7b02fe33bc0f28cf69af747fc1ca83cf1afa000c18a831b1af633bc3d6841f1a6a0ce493d82491a5248c463d8169244949ee1e78cef00060c5419491ff1afa02e405e9187028a01f402d80b1231e1a5c0b487a718f61ca491883d11a5135ee00183cf062a0ca40f481e51af522e60c5927a916f363469886470bfa17d42a5855d116e22e406252599b36106c6d9525584ca085a1e7c3cf1a6e076c68f519185e2195c5ad44118a8a36c21e7c3cf08121034208929f1b490f3e1e78d310f5a051400186472322140c94f84791b1a360432385fd0bea0e5459d854b0aba1c5c60a9255181d492e2cd924aa323051403e8423083e36046c68d830a960ce494192e51b231c64650c7a70e510f3e3d683cf081a104495c8da4879f1eb41e792b924e2191c001850308f24ae403e818900b602c434c87990e362cec9718d32990f02241ed4b3b80b60e5492c43cf83121eb40a2807d00b6108c20f927101621a5434b87a50f4e1cd439483cf1a6634d469f833925c22cea1e7c07d0312016c05886970f4e1ca436a86950f4a1a2420f80bd028a32841ca8cfb1b2e36441e783cb0b0200146434ca18bea108c2fe855d083e0304971807d0312016c05886990f321c6c34b87a70d6a0514001864719420bc40a98b5301ca004c077854b06fe46446664ca180fa062402d80b10d321e6438d92c90a964a0c65052e9881e367a973c087042e099c06252e587a20f2c6a283e52462320a933c65909e9321e6a49231042e321c10e80949b23092c05c80bd00fa0f841f183e51b22321c91880551a92499c05352e383b6346a970c3d107ca4b7e694923118f54b7669f92d58a8a36f292cc37f07060ccc19c92ab23ce36b292ac59b24a9455e64192311a8936de29f8d21a4b216da68ecd1d0a8a34e42418cb29a3b36dc2418cca990b030409b869f831202f403e803101ca03c410d8153029e0bc4642430d8312051403e80130672054c1788d20828b49340a2830d1b3516b63f7865d0fd105162d681450f5a191c0018503061a34740cf8d8d082248a423c807d0d3e0c6414e82bd25b6368e6a48cc10492455a0cfc0030c9216ec6c083150bb6368c194819e9a3b0c343d68003028a1a7c9688b3f8c8e140c32586010bea0c5418c850f0652122c163469f861a16b46c043cd816246ec095430d828a16b41e6830d1a3a16740048d8487ab0ccc19c92ab1b4d0c361e686470f5a000c0a2850308f216b403e805b081a0e541ea922924b636340048d451aae09242e5842f0e721cec3cc87090e361a7c1c180b102920c321e6c6470f5a000c0a285030b5a01f402d8d1d25822cfc96a8d8d23aa4b6412492db0162369c2c083cca5b704fc0bf86d319f2364e15e8318879b0ce4033847900b6192c34b86990f4e1e64394871b079a0dfc1c283e1070e0e3c29f81d1003e00d42878d93094e0dca96cd2291a994b56001864b0b7636142878db1062a12b41cd87c324912cfe68e80030c8e1eb40a292c12452140c23c85ad00fa016c206839524b6363459f8d831a960c641248cff053a0af40bf915719852cfe2d6805b028a1eb432380030a0611e468e839524b63634206807d0c960ce41bf87170e361e943cc87350d3210bc21483e5078a4b540588149167e4b5e256850ea5ab48a412485a718fa2384966c0df2565496e20685bb0b7e17048edc53f24b534760a285ad0f5a01f402d929f1b1a106c1ea91db1a3a1c6c3cc8699016205fc6804d1d8836191c001850308f2016c68e833306724aac8f3916d07054aae32392a581120f7a8edc24d1a6d347620d86470006140c23c805b25560e121eac5ad028a4a7c6c6841b0c8e1eb4001850308f201f402d83951a3a0f548ed854b259a0924058817f19dd476e02d81450f5a191c001850308f216b494f8d8d072a34741ea841b0bea17f42ae807d0706476c38b8149028e1e9405886bb25494b3632391e70a9602241ef8d29006a)) (q (ReplayFast.packedGroup 6 0x3bc0c38af08def078419146ab86460c1c6a68087235a46c21e8d243065a49920a2c3070d5601f402d8323002a0f44914927701621a5c3d386d50d6a4b646c28307028a01f417881530022083c10f8d1e8d63481469f46ab831205fc67c43d186460c1c8d84323860e00546ae4307802a0c1c204840d23d50c360fb81e10dee34ba183c307002a0c3495683d1060e0c8c6c09229002a192418685d7060e05143238da51a92172c1788b568d17191c2e58659183d0f4600a83071ab10c36183801500060f4418c8d59061a0ac40fb8d6e87a30c1c00a81450c8e0c8c914859d08462d9a191c307061b4a9c00a8d58860f00540a286470bfa17d4324830d0bae0c1c0048d7d0aba21743398d2b0a962a246074307802a192418685d7060e0e540a2800300b6191c35892290d160c8c0c48b611b1a140c2e5885d08f2476a191c30d0d6248a41908145002a19242eb868b060e0e5403e805b0c8e02c434a86970f4a1e9c39a87290d5636346a285cb07a222fc21583231b051aae18686b124520c8403e805b01621a5c3d386d50d6a1a543d28735028a005432485d70d160e5454082f10d552a066b88d528d630054324830d0bae0c1c0a2807d00b617f42fa92710aba1ac405881891b1a21746ab46b18bea17f42ae86490bae000c32386990f321c6c59d84790a061ac48ce885d8b9619ca358c5f50bfa15743238d571a5635946af83d58cb2152c60a430d802a1674183c015028a191c324830724520c3400485d70d160f540c48b611b1a351420f85cb1b06160460b43d5828a00541839229061a002432485d70d160c841ca807d00b602c434a86970d321e943d387990e6a1ad436a871b07aa1aac1788d711b191aae0a2807d0c8e054c5ab801104b2083a345c647245635945aa8b5b0b362d5a1eac6490bae191c6a28d411aa6172c60f8c170cb216a46a79283083e352a186c3070006108c1868b611b2646ca186c42108460c1c9148395002a0514001805b0c8e17d42ff830d06320a7415882bd092a0f54345823d09022ff41058b4e8d170e5400a807d00b602c434c87990e361ab46a184810d1607dc6bb468b90ba4a2a240cd5f090632da1eacd4f1a9632d419c8a8109061ac4390837e861b108400a807d00b619241ea925106190f5621083072452005403e805b0c9235146a08241061b02c4186853f0bb616da183c015028a17f42fa8649060e175c2ae84810312363433985cb07a919ce3238c1f182e16a46084481802a0c1c2a4807d0006016c05884810d321e64363868b063235f414e920f1a5619cc0fb8d2e8d17005418385490902081403e805b016217d42fe855d0c92175c0a2868b0d56078469c8d311a7e107c17891bd23ce2d22355c5f50bfa15743238d2b245635942a58b528d1700540a2868b03c234c40cf8d3e8d17355c0cf8d648a9349c43558d7c8903005405e83070d16086c01a807d00b602c434a87a50e6a0f542408b45233912061ca864707ba0f8421585cb0a910c1e00a8423060e062c95e8d38860f00542408205060e2ce664c82451a550c1e0018307062a108442e928f1a69217603e805b0ce302c434c87990e361a543d28735072a36dc9414481860e005403e84810ce208fc9034671802a0f52240c0bd00060c5418d868b042e0874210805b01621a643cc871b07aa346429f81e1250634d21eacd2b03b63442183c421002a0c1c69883cf83c2355a183c395002a01f402d92bf167e02c200ac003002a052c6cd82ef8296102420992c11b4d052e204840d08164b046cb4015879e000c18380150296366a0cfc64705e219645ad401582960f3c00a91ab1aea07f46d8401582960f3c914814500fa000c02d819f07aa0c8405886970d321e9c3cc87290e3636141778c9f002a4b04240916d06720f4492e42ef80fa016c1e792290296067c1ea83210162051432382ef05e22d6c32c8db287ab016c2df8d4d0a7e36141ea8db1048e0e6c8e7419f82960f3c914807d00b6067c18483210162361434b87a70e52052c18483cf2452051403e8cf7002a107c92b83d11b4d0c262118dae833f052c1e79229028a067a177c69b0f0e1d840a292612591067e3238d85232235320a5c3cf00060c1c17783cf245201f4001864702960be418c829d057a0c24690819f1afa19c428184791b4519c603e805b1a9e217412491c68613052c1e7800306320af4177814500fa016c32385f50bfe0e546868d210ce235f418482490a0602c42498695095a1e945d6924b176119c68d58d7b1975052e17783cf00fa016c59c867101621a543d287350296360491481450006191c6d292c11a920bc45aa8d958b02365a59cc2ef079e48a40a2807d0006016c1ca8d2116720c8405886970f4e1ca464f8d451b1a0f449608d82993f1a643cc871b0d2e1e9c39486b5079e48a40a2807d0006016c32380150a0611e4960837f0902004c64f4015828a01f46dc8d4f002a0f446d44b39872a0f3c9148d7b1672361a6bdc3950006016c323850308f2496a59cc14500d2191c6a7928905e22ce46d44d6987ca224a59cc85716720f6c1ef835507710bbe1e7800305de0be418a831925b60c6c14e82bd1ad235ea42ec05b10b935ee02d8cc124c633f26b4c2ef079e000c18a831b05f24b6c914814500fa016c8ff8d7d1a4235a420f8d0d049202c434a86970f4a) (ReplayFast.packedGroup 6 0x27dc32c8cc5092a120c60343058812030405e814b002a000c02d864701aa0c1459f8a89152248a492788bf13ee058c01880e51a92330403f80b10b4b073c34c829d0b492a4600a8305167e2a240a5927115212cfe05e80150c8233ec20f8d95167d2a4606a8409017a000c02d8647117e27dc0b1803101ca086c6a48d33198201fc15291b89503102400a864100b6299403f80b10d321e643568a810b0234d45a78cc29503016c6668b4f1a7d299620480bd00b62a446948cb501020a9405891bb241522fe00a8ce0860b030405e814b002a1904001864714ca27dc0b1803101e6086c92785af03a214fc182841f16b610961ca80d5081202f402d88bf1522329403f803d15810c160a58a650b5e030432380bd0006058c01881d10a7e109400a8a89017a191c0018a6502c600c410d924f01aa102402d8305017a191c0018a6502c600c410d8015151227dc0728ba11a9d16be05e86470006058c018821b01ca27dc00a86410c0217d41658a81083e16bc5adc18d199a330c358c581196916be92780d508120054320805b0b5e2d2403f80b10d321e6435686b100b6152c6668b4f854a04a22d7c5f50bfa157406a8409017a016c45f8dad1a6a2a4466181af00fe16ba540c9f70c0217d416580bd0c8e000c0b180310436039401980d508120054544842507ba0f845408015151217d42fe855d249e016c6dc8d4f1a72331c03f854b035e16be15285af16352a06927839501aa016c5408b4900fe465a5a4cd530a9634a2540c5f50bfa157492780d500b62a04182c07f06092a066a98d29196a19641528b1a94cb035420480150c82016c675824f0dee48a48d18a65083e2a2405886950d321e943cc87350e364aba37bc01518490c1605886950d321e943cc87350e364a720a5c0150006192c323924d0296336c6c280852316058c01280f31502005490e8cdb151e016c20484210846360c6c38d8106722d220a5c0150006192c323830516ce0c140a58015169e1bdc94f85bb002a000c03392b3225e3384133815e8def16ec926840d072a4a7c6bd86f6969f192c3238649010a020c0448c75080635a467146f7802a2a2491480670b824934001805b256644bc133815f24210c160a5924d002a000c32385f50bfe02f4204842108462a245ad86f719ca0c246d389f702c60204662849501ca120c6008b4f060a2eb25adc01508462a2420480c1017a4934001805b0c8e2cfc670807f048e27dc0b180b11982039434c87990d5a04a45ad82a51a651bde00a84231512108420480bd0296493400186470bea17fc37b8a9119c636a403f824713ee058c661849501ca120c6008b4f175b0c0c90046f78dee48a400a84231512102406080bd249a000c02d864716ae27dc0b1803101ca074429f9283117e1c7412387871a9e32d43578c9296af005467481f519a11bde00a84231512108420480bd249a000c3238b571a6a2a446718da9049601fc37b4b57802a108c5448409017a000c3238b5713ee058c018821b175a091c5d8c24b1a512eb619c8081072a493402d88bf01621a643cc871b1a3a0dfa5abc01508462a24204924d19a6092c45f83c98a8a33a20a5d24d002a000c32586470296336c6c280852316058c01280f31502005490e8cdb151e190402d84090842108c6c18d8716ae36020a5d24d002a000c32586470792052c5b3cce5167702148c58163004a03cc540cb670189052e92683c9002a000c325864702962a0467080852316058c95980f316cd2a0692683c9253d10461e29108829749341e485bb0b82052c123807f002a016c323840d072a35ec54480b115021a543d28735248a10ac6738da907c202141ed43c9802a108c54484210812030405e814b048e01fc001805b0c8e02c434c87990d5a0f245ad8b3b19ca0c244fb8163082233125adc0150006016c3238ce113ee058c660803101ca469a59dc0150006016c3238a8119c636a44fb8163198610460728c928793052c03f8247002a108c544840900b602c434b87a70cda108405e83c915e234dc2088da6879301fc00a86410006016c3238ce11a66365c0b181af079203940798017007a328a578c01508462a242108409017a000c3238a8119c636a469a86f793ee058c66180e5054a2bc20a5c0150006192c32386f7167648a46a68cd5029602148c5816301e62d6c9598b6781be05ea5adc01519aa27dc65a8647010a000c0b180f3193600f4320805b0842108c5488d4f167e2d5e1e48b49872a120c035837f168b466433f4a8b802a000c3238cdb1a8a02145454b3ba53e1bdc00a80bd0842108c59d8b3f15222a2412584118102102400a805b01621a643cc871b15023394184841113ee46d46624b3f802a000c3238ce11516352259dc0150006191c6698a8b1a512a4600a80030c8e338c6a58a8b9522058a540c0150c820f145404a89831a064466389f719cd2a06040839500b622fc058853f0d2a16dc3d285c124e922fe02d808123a64a0a00ad24d002921766988d8d0c8e17f42fa855d1b02152c60746f78192034494c4145a3421c6200ac01502891aae18f8b2c8647490c93243079aa6021c8d6919c828b05141839258861b2a2c6b24015828a0054204859c828b005419181450d56002418646ab828a0054183800306320c8c355823d0dee0a7403e8d37057a16746628d9b0612)))) (q (q (q (ReplayFast.packedGroup 6 0xc5491483210662191c10380850006058c072918b02ca034c18c829d062a0c6c3258b3b16ce09248fb8d7c840f034c0018315002a19045488cd5047a082c1038cd723fe16ec924826510250c86069830700060c64158831506420cc41e3c647010a000c0b180e50062462c0b280d306320af414e8315063648a4033805b16762d9c05c840900fe463c05883c7195d0c861839229002a338c8d1800301a60c5418d801500b6333c672840b23190c1e06986010bea0c1c19089f722b20f3e8ad916106520b1a190c0d1002a333a183c0d30006191c30085f5060e0c5418c831b053a1bdc04289f72316058c163816500620394194821b16722d9a183c0030c8e1bdc04281630062086c183814b01a6005432083211afa0f6c0f0920286430c1c204814b0b390c1e37b83058c8e0214001816301ca00c48c5816513ee034c02d83150632086c18d829d16ce01fc05886950d321e943cc86bb0d5a06840948cae8297034c00a80030c0217d418a831906520b1c09389f72436079466940d3802a000c02d86470296034c66d8d57243a02144fb816322b200c401980e5060a360c1ef83dd1b021024210841f07c22a2c10d83211b1a361c03f818f0b4a02c2182c01501a6487466d8647010a000c0b180e5004a00c40a5915901020c146989229084a0f0c183805b078e02c21e1c4131b010c1e0c08cf8860b052c1e780d382960054182830700ce48a4212830d01a6060c33889f7199d034e3238089002a000c02d83c31b4a35646708d4901a6058c03f803307be0f7420483e10162366c34a85cb0f4a1cd421643c38c8e022400183d10786058c01983df083e1eb22d2c05b0d2a1a643d287990e6a1ab42d28cc5192636ba2d2c3950b9610aa1e1c0150006016c3238cd7195a468c67580d3083602c434a86990d3a1e943cc87630e6a1c6c3c483c325560ccc19d8cdd071e0dfc23c84830a06339a1e8c0150006016c4fb8cd7234633ac069841b01621a5434c869d0f4a1e643b187350e361e241e192ab00660ccc19d8cdd071e46a21e1c01519d6106c66b80d30c92107c67285d719ce16c4345430d88421672183c14b25a2052c182830d0c8e022400186010bea17fc18389f702c60b2c01983df0b5e107c6628d371b6636bc24a82a50cb2120c5844307802a0c1a186c015000610849558033228e0c1e66b81e119a50c1600a8641060a0c1c9148a9113ee2d6c182830724522a4432380850006058c0728031029645644fb80150c820f6c92783c300b60c346d28cc31a9601fc1e880b10b560cb4934831f13110f4603383c780b61692186c305060e48a45488647010a000c0b180e50062052c8ac89f7002a19041ed924f00b6020418680b1082e0f1c1968d09063e25f2186c0150c8248a4033805b0d321e6435691550b0248ec9054307878622fc4fb867102960f0c1838b431ab10c1e182927102960f0c45f83d1040a1abc1868417060d1abe0408647010a000c0b180e522b227dc02d80b10d321e6435686af03c2481a357c05b196e2d3c69543d18d5e4b1a1e1c3050296005432083c324522a444fb915907b62d6c5488647010a000c0b180f3249e475402d83d11a96329403f803d01621a543d2867f22da01aa1e8d24f00b6020405886950f4a1aec33f80150c82191c042800302c603cc8c5816507a2160468486b1863e0682240c6b119990f6e6ad8d410b0235921e1c305029649c41e189f70ce2052c18292710786191c042800302c6039401886010bea27dc165915923aa17fc53283db0a06124c2568b3f072a45b46d98d37010231e21edc30524e2052c1e1808513ee4564323800302c600c40728a6523aa016c45780b10d321e6435683db060a052c93883c313ee191c042800302c603948ac91d503c21202457c5ff0bea12542fe855d010236b46618da923ce120c45744819ab648fc65b848101024802532c21b15010f0e8ea801519d6338c66983c30102005466b80d318f10c16182814b0b3919c60c68183195d0f6e65991fd02550f0e0c18cce860b052c00a800300b6191c05e80c10812108c9268a89060a27dc0b1803101ca086c21283c31ab2365c660808101621a643cc86ad03c204a491d8d328787052c05e864700060c140b1803104361094079801508462a2406083c303a214fc1ed4425a4a249dc6a043db884a36c40fd8d5c87a3493402d8c9b1a9a00f494b43c382960f441e18d3687a3052c95f801508462a2492680bd0c8e000c18281630062086c4fb80e514ca01fc30085f505962bc41e84305802a108c544924d0812016c66b8ce319ca338412080810ce1052e00a86410006016c323814b060a336c90e8d8d010a058c547803307b601fc12485811b060f7c6c08409083e49346c28d87072a063c56043db95160c160a580030c96191c3248305174248a459d8a9101120f6c1ef92a125651abe32380850006058c07289f7002a190402d8081082e16046948cb5054a04a435787870d3602c40688cf097430c140018b3b0ded2cfe4a5899d0606258a59dc64b0c8e2cea548c015250d0c161828a910182052c59f8647017a000c0b1803123852d9e65a896d19e12cfe00a8ce495230c1459f8a911b352cfe05e80150c82000c3239257083e33946d381630b0200c410d8d4c952317d40a585fd0aba0c1400a85ff1b66339469b8daf0a96) (ReplayFast.packedGroup 6 0x66c6d48659252a305417881471a9629149188176802b0024061929f0bea17f42ae91cb00fa02ec3258601002a0b2c10380d3040a48c410b821b02ee08740d58149060e34cc6598cef25be342c19c80ef02d20114065801707a20242183c2a519620774665414982924aa48fa81498c8e2b7c5868147141d034e2fa85fd0aba034c0a48d331a5234f41788581256d081e2fa85fd0aba192c3238d3f199a36941528dbd0a8a2b7c5869237028e48c40bb8a0e82a30b2c66182a515be2c5458d82f105fa166c6a58aef24aa2c5a0a4c2a506460bc465a40d381a60bc496940158012030c94f80bb03360c1c0a883d5040e353a004c00900060f6c62340098012000c1ed8c5a801301f400a8009010e085c10e923103120f6c001814918c50f6e004808707ab0f5410d4149800631bc20b8c4f00be05221eac0e1041d0c1e2fa85fd0aba000c3238c4f18de318419283d518d1005600480870436000c18380b9002a083c623401580120c1c05c80870436000c00a820f18b50c1e043821b004e4b9c2dd401580fa00540048087042e087491891cb258a0c1c94f80b9010e083c10d43d18a6a1a32183c0030292318a107c027033f007c03641498006313c6328c4d1882092c02283e5019e477c04a40098bfa17d40048015250e06246c18d311a8a36342c0855d1b0221742a5814916bd005600a8cdb25722a2200ad2b916c100260cf8015250e17d400185fd0aba002462d8d831a6236046c6806301c2152c2c0820f10b900262fa80150bfa15740cf92870c02002416582f1060e34d46618dad23ce0a9456f4307833e005494386010bea002416583068793282417f8a1286470a946608ccd09024ac2183c2f1060e0c8c1e3c7a91a7d0c8e1528cc1199a12042a5926c860f17d42fe855d15c22b7c2c08d3f25aa36920cfc0150c0217d400482cb1a8a34a465a82a501a7354c2fe85f51a9215745a486551635005695c87ac8013034c0049287002a17d42fe855d060e0384032819f1b0634c46c08d8d116e152c2c0820f96be051c52091d700d9067e325864705e2083c6d692950cb2067c6d4420f8c96191c0a8819f8a06122c287415185e205442c08b6b0cb24ad20a8c5f50bfa15746d28db9097e067a00ac0d3001200546c18dad05e2195494a40158bea00242fe91a301a60c1c2ae91cb081202e400a81511a6236041868d8d0672152c05885810d3221745af8799028e1c6c5208381070e47620a8d1cb081202e432382f10612083c5aa85811a12036405886970f4e1ad436a8c9702a10c2665f8d9a841f0bc48e587a9081202e40328d3f1a1206bc06c80b10d2e1e9c35a86d5041e085410e83c522ba053400080e923c632ac647805322fd067e32382f1033e4b745a94307800617f42fa8c4f18b6318c63782f10b0215749588c60801300541838ce5199e0364004929e860f4a7c0698015084600241868321060e340c06c83088643369c06c8cfe861b361406c8cf8860f12fc3239190860b000c62480d918c9081e6a985fd0bea35242ae8b4924dd034e06991a3040d0bbe8b58c7c840f33c46a58d53082e34a402f8015040e02c406c8d4c840f354c20b8d2900be000c62880e10d321e6438d8d4906722d246a68381070e0e246a3807780a201da069c065253e352c6a6840b1a52017c0018c51002a468c21180d30162033c63e814b809a45fa069cd4b1a920ce466a8d4f097e102c0018c5123461a5c3d3872907960f8c1f28d4718fa01448bf4015802a091c1228d30802b2ec46a24009a396108c20480b9234602c434a86970d321a6c3d287a70f321e1c39a86b50d8e1c1c004801502960a7406986d719b6338c6728323078a10b42e0827081a710248e580b10d2e1e9c36a86b50d2a1e9439a8423017209c413585c1043a034c1788d851b02362c1c9842e829710248e580b10d321e64363814b19a633840d783c90395052e20491cb01621a643cc86c70d2e1e9c36a86b52396108c05c826b043a034c1788d311b02362c0d785450395034e1078011035e054c69a84bf1a71005621180b900ca000c00a829d01a6052c62340d38172019400180d318b6052e036801d0269034e05c8065000604d400e869f00da0c9200ac31b2396102405c806501a6497c6698ce5002a3382069d1cb081202e40328d311b0a360400ac003035e072c29f85450b6e17042178c6d070e01d2004c69b0f0e1d8434b87a70d6a10246a28d4b19aa353c25f84f108f23212001c00301a6052c692831506320c6c14e82bd002a00243698207083e2cea004c0151a4a0024069401581a63494001831905620c541988b5701a634940018319057a0a7418a831b24522cec00a8207084635f211ec7870d4d00560a580150c821b242c091b6840f191c042800302c603948c5816513ee052c103896d031e340a103ccaf030a331a0a5c0d3040e49340a5823d00130c34004423d81a6081c926814b00060c6415e829d062a0c6c91480890c8e08f48c58163078e2cec0b280e508422d9c1248d7c847b000c10380d3249a052c18c82bd053a0c5491480670112005402d8ce1234633546568ce505de0e5411e80b1049233ac8ff912f0b7508f602d86950d321e943cc867f0d5a46bc035414b840e0224001864702961bdc0b1803307be102421085490609081e92680d3060e000c18c82bd0562)) (q (ReplayFast.packedGroup 6 0xaa40e7801f0062451c05b806d00e648a4004800318c63144103858118dd03960398067001203940a8c0e102a1057e019837881cb01cc004800318c6081c6378003245231442c08417048e27dc622805d1892060c040830501621a5c3d386d501ca057c10e8211035a3132072c69b0f0e1c1c34b87a70cda091c00189f7188a0174624818301020a74042864706360c2c32c8c69032e058c63080e501e6313419c8c43035a012400b4207800631240c180812452019c0428647060e14fc2df81d1018600c40b14073801201cc001820718b50bbe33381a6842b013c042864b0c8e2af2109c17b231501ce0048073040f03840318151810a192c323806d22d60074027895881a7017402f8cb280e727dc0428003189e318c6248c450496060c15280158102017c0018c65060a102c05886990f321b1c00a81cb035606bc10d8c50802b000c636854518c1002600a8ce3001248a49438ce10672104c66d8cd5048e468c6728ce90726333c030818301b202c434a86990f4a1e6439a871b1b6e0e0200ac0731b0600249148d45002a05446c6858119f2000c62d80670296034a039c015065a002491480030c9201cc6318d5b19fe352c191831f05e2013406e8b3716620f4495d82151b5901ce0048015065a081c914821306120bc417787ad00ce01b43258647016e02e4281850f095a01ca184c6490bae35046a98cf11a9a0c7c2e5865517490bbe32586470c92013c02691d700a231c42028a1714320f1450a4213802a0542103d2290006315410392bb07b5005617780090426000c00a8c5a85df0bbc0018c630012084c00a42ef8012084c17780158c92174c00a42efa452000c63787a918a1084e3d684230b7616fc2e0853f0426360c1e18d85061a36046c5806106720e4c940421380121eb421185bb0b8248a48d181890426352c6d383211b2e36ac1238061081a0e4c87d4213831200243d684230b7e14fc2dd85c12452468c18380e107aa0c24135821d05de091c178832704260f1c6808cfd1a0e0ce41c983810e3233b43d381ad0daa457a1e3c247043a0f5407085bf0a7e019c06c85351b36347c0268339035a01c48af83870db21c841c04213848e08741ea818901621a5c3d386d522be06b41098d1e864f108c02e80610f5e33040cd92b284270bc412383d50312170405886950d2e1e943d387350d6a1b54109915f002210440a942ef87aa48a40338cf105de3532184c00907aa48a48d187ad084616ec2df853f03120c1c2e080670bda17f4324831b04ca14dc18482f1078e0c9c1ef85351a02033c63b453581b2032c64543df81c245aa1eac41325850f1e03088591022070468d4327848e03840c4806701621a6c3c3870724be0a740cf81ce86130384914806719e2353496282ef9aa2352406c839300c20ce41c087170f4a1cd421583e505dd0c1e0018c51060a31946308c6d048e102c0308339042f0e4c8e7401581c248a4033864904de45ac11c4009802a002466b8cd303c633a200ac01500120cb467c81511b1a355c2fe85f50c9217542aa8d8b0b8a0c9c5cc4151a5761eb200ac009002a4afc0c4807d02a234d46ad8dad19fe0c7c10b8d5b19fe0c7c6d6832d0c92352c1788b31166e08562cd85d716650546004832d002a054418382150612000c0a48c4886134afc18f83091a7e17f42fa86490bae34dc2ae83de86130c7c0c4807d0612085e02f8087042e087463f81d71a3d0c260eb8d26860f0c1c10ac0870c9208ec10b415180120cb400a92bf031201f42fe85f50c920f542eb91cb0aba14d4178830902a21a5c3d386d5042a06bc1e34215842a1604684831f23362cca29acd5319e2353418f83df8b962e621edc00318de3144624858105e24a321eacd410f52359200ac009002a0f54061859c87ab19240438217043608ec01380030f5a108c06280dd00df31540019209189d005600a80c30b76002493c4015801200546a582f10006318c6ad864b0c8e0cb467f831f0646037402683d10846140c287806300dd0f463238b2d166e000c63180630c9636a42768b2b00de1422191cd4b1ab6192492343078006052462a42078006191c6288c5518920c9417886aa82a3102c8fd4149809a018c8bf401580120524031864b0c8e005406e804d0f5a108c281850f00df12b403740158c96191c30085f50f5a108c281850f09160b2c00a4149a57e062403e8003189e31946288c5500be036c20580b10d361e1c38381890006192c3238c490f5a0c7c211850324be143c152848b188900260048ce919a6077466840d39b0a360c32586491906100c0bb83e502d228ba00ac64b0c92100c0bb814905e200540a882a51a6e33bc0698c7a82a332bc66280d318e505266a68cf11a5231f465a83e502d20a9450640d382d20f9450a40158c8e2b8456e83c515ad002603e800902fa030c8e5929f23aa49c400a8d831a6236346c08b1f0672152c0698cbd01de05242c091571a2e011400b866d0f4e1a5c38c80b1236a032c91a41498bea34c4061929f1b1a36042a5800318b617f42ae864b10ba2d7c0a38a41155605d2069cd3101864a7c6c68d810a9617d42fe855d0c96191c093927f19f212fc42e85811a8a455c918816902ee28e200ac5f50012030c94f85fd0aba02ec30080151a6a36b48f3815101864a7c6d691e70bea17f42ae864b0c8e) (ReplayFast.packedGroup 6 0x45c14c416f820a05ba45cc699045922de132832c915f190c3aa485d84ca175a42cc27705ed2046040807f0a2a1622402c11708e11ebe21b84c68f5b020420b86a68f57015405247a9990e4a9419d91028f4f1ea40c387a68f531ea47d3818f1fd51ea60c6818903223ea23d3c18b03123ef23d2d1e50e311e760b680908f33138c0bd479780820e3c1c08761968a01aa024c0490ec11e563ca8e1701923b7a3cac0d1019637323c9c04d01491e462ca840488231324208478d817216ea3c5c0fd02b51e260c682a502511e1e067804707d202523c0c32906291dee27386528eef01fc12391948ee713841fe476d867a0dca3b5c1210ecb139c0bb476384fa0a523b0c1bf020d1d5e20786a68e9b00ac09a4749a446024a3a2c19b02691cee00e91068e6b006c883473384924742398c58f04711ca60ce910c8e4f12a421e86f88e4b0cd41bf472188f204da38dc33d06ed1c5e15f82bb0c111c56352868c8e1f05a40d1470b84ee0bca384c3e901251c1e05b83148e0b00d41ba46f78c16194a378c45702111b9614e92008dc7139432946df850e0a7417246d98a8a1b5619a83808d171a2c29d468f8122494c347433d867e0cf430442c9809e441a161c1370c660b0a160c2c10bf60b22369c07f22bd1b4606a92ca8d93103c21746c784964852360c415236903960c080e48d73060494946b580f64a6a192c00306491ace1d491188c8b182c322406b80b601aa04ac07b0129084603f8210829f01f40a7415380fa054a1c0c0610701024603d809086ff01841bf438580c20e121c1c0610705072e02f81ca825f0174097412b80ba04aa096c05d025904a602e8128879702041e5409380f6024a058c60b01611abe3ce87908d5b1e743b546ab8f321d32352c7990d491a9e3d2927c802f1e9400b469f8f4a1c9a34ec70b0e091a6e38586f08d331c2c37146978e161b4234ac7650ead1a2e3b287488ce71d943a246718eca1cca336c7650d7119a63c587808caf1e2c3bb46438f161cc2320c78b0e4918fe3c5876c8a6f1eac29b45ed8f561dea2f4c7ab0ee51716384873a8b631c2438a45af8ec61e222d5c7870ec116963c386c08b3b1e9c387453d8f2e17a229dc7950bd114e63c985e88a6f1e342f440178cd2005a0a6c17f029906d631581b487af02241eb40ab810602aa053c083014d14d630685368533184414c41cf80ce073a1ecc08907b10f7604483dc83a7019c0e941d180ce07420eac06703a90866043821888e3183c23844cf8c8e133a268c64709a1134e32384d2899b191c266413580ca04d209dc065027504f6032813c80eb018c03a40a581060292051c083014502a604180a88273019409c413780ca04da26ac60d0a7912c630685388903183429d44778c1e11da239c60f08e511be307846e88eb183c23a407180c601c214bc611052d0a6e308829a852b184414a44258c16190a208c08521dd0576042815c82b702140ad4161810a05821efc64709a900561e080148437021c10d43db8c5244d21eac00318dd0f460018c68879f000c63343c7800631921e1c00318c50c9e0018c608647000c62e43218006316218fc00318a90c360018c508617000c627430980063132183c003189108560018c448427000c6214207800631020d0c003188d067e0018c5a82c7000c636414d80fa03a40b3814c82a31bb40a5c78b0dbd034e2ca8234816312c4315863e80df01bc0b481671d6501be76f816b1e85005600486010bea00544fb83ce80db052c36b4015802a00248b78318802b002400a918700da03840378087033e086a037c06d01c200242fa8601002a0b1c0cc91870c9617f4058817700de034c95c855d1afa33cc638880702a1052e323814b2546051c5259291148d054636b864b02ee0384323864919e631c451d8a4b2522443c52340d38c9605dc070918719e6034c63888068297306c339859f181d034e36b88b90c9605dc0708199230e02043238cf318e228ec40284bf1a72340c6a78c8d048a032c8c740b18012461c0a5406f801217d432586470bfa19240bb87ad257215746be92870b0234a46788c7d1a9205a42a58a39078a100c516406d802a000c62c8c4f03b2313200ac29d00de00241948315033a02dc05f80bb247a1b4c0408015246245c410d821d003e01b40018c4718920c946268c4101de01140b480cb0122053c34480738f4a1aca00ac00906520c5405b923d0da602ec00a826b017e45ac3248238802b000c6278c51048a0052037c00906520c540ce80c3247a1b4c0698647196632b4657926b198e1b9420a807300de2e745c24073801248f41948315033a32b43728caf0c96191c918817718e605a450e8661147d01be0408cb5090209142df8cc50a7e03648b381ca8013002400182070012000c0b1807300de48a4212832d0012054404089f70006315468a8c45189201740c6831f0426310c07380b1032e31a420a918c8163000c4fb8c4500ba0204323918b02ca068435f86c10f321e1c356869b025602c423c8409082a140c63442138006314462a8649150603cc6208237228e08840cb8a6d0cae31a2103c15118b5058e0a88c6280df0024039806f02a3054410a80630c9601b48bf80b7042505460798aab228d01be001806e81cb039c094407380e6019c004800301ca054462d40e580e6019c004813f01ca))) (q (q (ReplayFast.packedGroup 6 0xeac7c74d039a060e5469ac39b1f35340e0318d031bcd19ee33d863a9a671c748e6911523a2002c0954d31871a39f2695c5190a6934a630185f7092533a66748e469a4f009400c8121023a349630890f48fd71f9c2adc65d0fd5155e2ad85f70aad1c560b687149a4334847e6816b1db934860b681671d95347e2ca80a1080d347601480190b1a162c1ba4d1b9b220f2a684c0c10052342268cc3390795345e0e191c09a2334346ec8dbf02d2375a686cd0d1b8a05ac7004d0d82da059c6e14d0b838a14c238ac0930e2a0422684c58d07b1341e0318e65072639aa681c0631bda0e4c6f14d0187563fea67fc58b090133f6289852899f709941984cf989b62e1267bccf7072a0e847c14cf780c6378c1c48de099e718b4170913899e3164c3294797866a1e5a677c1d703b6397a676c5bb0ab504be0e5917b025d33a60eb8e60999b33341bb4ce78a8a3772672c067073607a483b4cdd83c6388266dcc1b24311f5e3eb87c106fa1f3a66bc1e103b6407a668c593148e0a52667c59309a933360338ccb8a321562663c0631cca076c8154cc5a20e007c0e74cc38d0a1c741ca837f000a01aa660c6030c0e06ea65fc4dd02f532f619a838b06fd32960268ca4997701448b24cb7817216fa65ac3f319670cec1eb4cb181d205ac0a744c9899244fa657c1b3039d054e25f8152995b061c077812e99570d0c3044245848a072a652c0dd00e1328e0bb879901e644fa64fc6690ea9326e2f686e6993324ec48381051365325e7ac8f5f08fe3c72649c06703a200b40624c8f887a18cc3044c8d809e4542645c34b186b145429445df8bbe178461a4c8589c6142a641c445092931fe2db8d7c98f705dc0ba8053014d31e6338876e98ef0a04088829898eb166428b858298e70d641b3803682bf00740af4c7180aa02aa637c56911a9292e28a852b14961dc2636c083010e31a62c9823898cf07042984c658c5244e2631c02d039d1096257842498c31eec05d8c5d86320caa627c4e1189d316e1a6853b8a7623ae3398458905719cc29d47f58b16194a3ddc7bb0fd21fd4475865d1055313e2c68c4e91d7198c11b865d11d53166259846e988b14ac621c63f0dd908de041808704ca08da5afc27505151fd63dd87e90fea2d7a608c62f09252d7e32e88668b67137c2538a2c8b5f16cc2d7921e901b3cdc0b48ea28feb1d34620880d0fea00b40e7808720022d7c80981e320352d7e04280871faa00b40e7832918891fd601681cf010e2d7c39a87f51c6e07d482647f58106021c0ed8c591be2371c1948e4d1c260a940b487f48e6b02cc39a4b5f810e02147ec81dd1fd12036406874d188200b40e7820918b60ca45af4b9d9d7e3b0c1528ec696bf21344038b9d16be137c6214b5f810602146088b5e98b702ec6264b9d89ae2e7262cc1db03ae392a62ac223043e3c12624c25105f20cb2622cc4518921fd2628ceed04424082627c0890106100a623c1c1174b1454295480d8f761fa46208c47101a2eb41048ba4989b0c641964ba581760c645d28b5e975b021c5d68c4d02d205ac79d4c4d975a020c0438ea702ce3b5a624c083010e3ba40b48ff2988f310c3de80bd0176143c28584a70a052e765ce88068f770b8c3b587ba988b40547d682a52001305e2b9852a8fdf145410485848f9b18ac89a47bd8112021426c8c168f771ef43dd47b98f6a1ee408287cc8f7b1ed43de802b00360b8c08d80bb06321fbc1818b5e988700ac00d811c9883138c041808502ed30d622d8c258516306e34d87468ed7020c015801b010a1dac0b94c17887e134a60ac65102ed304660882a51e363e8c0b68ebe8e9b02ec3a64c11810602147e28f2302da3b0a11bc58f046d303e10482f70b0a19a43804bfd8c7e14a25d8c1c115c12eb60418087010a3b147e3816d1e492e96426830311c12e86059826e973b051c45d4b5f810602145adcb5f16b63cf40b58ed897331bf437a480d8cba20325afcb5f1f912e1630886528d6b01ac91186b496cf19ec22d44258c5610925b0c16d02ce3b3a5afcf2702da3b1a5adc16702d23ab25abc16b1dc52d560d881d096a7015405341b7836e06e43044b4f8a960e0a0fbc0df045e029a0efc1df1cc2079482a41df83f2077c0fb8e46969319743318c34968b198c32e8bc896872cfc5a1865f0cc22e8a5a1cc3f0cce2e9a59fc6630cba19945d2480589c6129c21e8804967714542974b3987ca0f8c75747618ec20dfa59bc62b095e44d2599c03b07ca024a598c4bf07951bc602586f0965b039c0778e9e81fb03f489f43cd80ba0f32564c1ad04462b2258fc41b0a820e0258bc19301f204f258ac4a7095a0dca586c23101be029a578c4e9014205ea570c5130a552b762f4876695af144c8e44ac189be194a55ec4df08dd2a463169138951f1114267412581e6056a08fc125003a047a37cc43f0df12a2e27c83d8951310fc2374a838d5a1dfa540c58b0bb50dee28e853486e30dc4010837a94db01541f9833b06e5299689a85f70a69292e34d8288948f18142404a4589ee1422520c7550c860fba51fc4d9087e11c251dc73f0ed214a42f18458947310fc23a4a2f86c611da516c43d08e128762f686da94330da42404a178f42486250ac59b0b0d283628e80368e8301f404087af086e1d4c3a0845a94130d442ce873692b3147428d8036917f) (ReplayFast.packedGroup 6 0x1fc40d85930b16164444c889d102e208c50a88a2904701ec03f881f8f0a1a6441a481b903e01ec03f88950b2a163440d88c7118a208c41ac2590455208e040807f0db617b450a88cc903f01ec03f881f106a20dc2c688d9104620ee40881c511721e1241bc83500f601fc40b81c5113208b450e8810906b163c2ca889c903f20d440f8595106e226241ac07b00fe071411686dd0db61bac2f68811106a179428982890fb2198c1668c6511b520d603f807b038a08b441a86dc903f207c41bc8110a2a1dfc41ac6ad105f070c60b480f901e34e441d45cf8b9e0fb2254c4a908dd203e41b858b106a20443c18671010201ec2c6882f07de163c407807f0f0a1a6469e8527045934f62c7880f0b1620d441b88110efe1ab46234d398cbe21025d8c56517611b362b281c10403080457087690d9934d63028558848b45e403541af835e09125abc34d16751ec63d88b571fa5347626f84709a13188c30c861f186d341e1ca86a0977f2ee45df859917892ee62cf859b1771340e31885190aa533de67b911a9a03038413846b399ee3a543598e9699ef357c69c4be98afa15ec5db44c997d20d345ed40ff81fe1322672c06301ba44323c9c0dd0f25337e02791049407135c21f84ce93f7148401b49f3940627cc0e189fa940706fc0e08a02999b09ac2c78270998f138c6a342af81e20abc09a4c5f8482036c2e690fa8faf0154051478989d205ea02cc0590fae0e3c1ca839b0f1243324b6c4e508e91f5e3c4805900c6340a3e2c43708b11e263e2878900b20e1c01480190fd618f425784b5199a1f5a473c4cb02b91f3e1c790cc8f8b353402c47b182da059c768478980c61e246838e688f1335bc02c46df831e120c09546a19a6a0e841d290d6816b138c32940598f8a01646808ff880b301643e28067016a41dc0f09096816b1f1403383ab2132078483d405980ce0164663905a80b3317c3e283ab11ce1f3c068803d00b2337c0738181016a0ca40d186bf0d4a471408386df01c902d63e28c5f075633943e78cdf01ce239c01e80b508a2042435081eb0f12076c81840b5870e1f3c3e288e718be0e841d587b119ca337c073896d0636040c05a8029003243241b98af104d53396033907a99bf01947df496d9aa625b262fc7c519ca435a3d8c7b111cf1f3c05f802502ca059c473815b1fdd239e3e781650f8a0e841d588e702da3c4c3e28c5f016a006405280a30b2a02fc012815d09b6018c19383f31ab2194a62fc0b5003202940518595017e00940ae84db00c60c9c1c383fd1a7a194a473c16702ca018c19380b50032337c6908fed014a0fe41fd86528fc305b406580928f93139c51647c580c63a1c3e286b31d111f163e484df096a018c7438c5f064e0e1c32988e70f8a109c3f08d1d1a1239e41f18e8491cf1f9c2c688e68f93018c62f8327070e1f242708cf71a8a194a3e4c7c9070e018c01480190f8a0dcc1a38e788e2b010c06587149a63180c23a4cf780c6340c67b8e789a07349c74183891d2933de743839f1d1522c61cf8e868f9f1f3c4588cf71a0613ac2854cf7804a006426f84e3023a33da693c3931a6133de0318cf71bcd22ae27580c1017e01940318029004a17fc2fa8647042a4aac8a3849509060c9445548b19a4e0e941d088b121ad34de11280949a6b35248624d278f9e22c4033907103d21f3c86488b18f9e0e3c1ca8d4e8f9f3544681838700ca00a400c8d371a4e0dcc23588b107363c7c2418b150f9d22c60318387005200641b9846b00ca37546f68483162a12d42bf88b09a4f35441c38029003234d42358d5b06ee14d42fe8d269a6b34dc6ba8d3500c6379a6bacd3700c60e546a0c3931bd919e633c842c9a6f018c6a08d371f15350603183271aa20e1c2358d409ae31d1c34d829091cf197433188e69adf0e541cd90b09aa335441c38029004a006427084e309be0dcc6b8811d1add35c60128019023a018c6b88de307463e0a6b8c399071637826b7c0631bd23e341c78f889aa335446814d4d80c6357c6a64d599b320e846c74d5189d61422681cd031aa2357c6ac4d698522359662185309abf0e641cd839521c135666818d391aa1354e15290be9aa3340c031911b1d16018c6a6d11b1d2e018c88d83911d29351e2c786529a87018c6a9831e9a7b00a400c860f0c1a0dda693c46b1a4d340e6a18d03070e018c01480191a8e35341e88e93071234f47404d4d9a06350c6a38d4d070e14146a883891ab1349e6ad8d269abb35fc1864d5980c635647418d5b88d635126acc06302c635626abc025003218446ab4d5980c631ac3294d578c1e04826a9c0c100ce018c01492ab002b00541e14d519a06350c6a38d4d00c63a526a6c38700c600a400c8393071a39f41e38d3c9a8f350c681838700c600a400c83271d0e351c1cf8d3d1cf1351e6a180631d15350e6a1838f0742019c83b81db2071350e6818d430a0a351c2358d4d218a353e1cd90cc9a9b0e546a4c3ab2191351e001838700ce009400c81210c22194c6a28d47072a41c40ed90329a8f019c83981db20693516014801906ee16441b94d3d88d634f26a1c0671a8641e40ed903a9a870e1c1cd8d4308d6433a6a1d0cf0006350601480191a7934fe306859121e934f61bb83730b22349a69ccd3907520eac86c4d39a1aa0eb486b4d039a063e2c0318d379bc6)) (q (ReplayFast.packedGroup 6 0x26164c286670cc227ba4c2c9850cbe26223d4d07713750f4e88587a907a64442843c49f135d41ee48e849b123d41e64cc865f133941de4cd8499139141ce24b9016a0e31974495504d89c6129c2874d659aca0a2281dc2cf12b91d162498745091d40c632e8665131140ae30a861b16453fe61028ff8a02f138c2874a8b9516134a7fcc3c10b113fce27185088b0714542c1488d80b222327f7c65d13d53fb631b88bc9fd71e6c31d4fe98cc63f9e32e89ee876b12b41da4fd58bf644d25e5cbcb0cbe2f1a5b9cbcb0cc22dca7e9c4e325ad3f363168d5a9f9327c47e3c65f13d93efe32f8c1c9f7b187c3108b069f5b18a46ad4fa98ac627827d3c4e31f4712e42874f8d8172140a5c5c65f13ad2e1e5c386610cce307a5c3cb8b0cbe2e1a7c4c05910d13e0e2f38da29e4f3c9c1444bc1838a2f0459d4d379d2634da4fdd12f0661147e28f89fa9ebf16341af83fc9e9b0d6c23a4f438b8a1b1279ec2d5174d3cee91084288eff1dfc76f4f35838a3c72793cc43167520ae415845e9e4b0d2c29d4f1d8386296a771c4e91dc53c6e1a58bce9e0b18b4774c2df227136ae16a8daa9dc7163437b4edf8a2a161276cc22d0d321dc276bc1c514953b460e486cc9d9f145c31285991d9707242a74ec7803e00c40904c9f993e160a1f5c3c507d53afe0e28d5e94cf0704533453199c214c2753c17502ee3a5e02981209d27107c6434e61888e1822351c6a30e31397e08982989aff09d40df8d7e9c970d9c2584e21883e0f62709c3472249350e28c8d429c0318bc2ac4de98a3212c26f0c58b1a5537662c584d49b8b190c3a14dbd886e43c26dcc01f006a0dca3e0c0590f8136de4ce865d133536ce30a861b0c2e2c6a6d8c5170b3216126d7c0df04dd2ab616d8aac82f3021404181789b5b14740dd4dab859e25226d4c0b904dd34de6438d370929369e4e283c513413696084917503451fd630687f4851710cc2f3828b08e9368e0df82889b3f0cec1ee4d9b80a6028a6cccc4315c1365e26f850a9b2b00cc010811a9b27015c1ba4d918c5e18226c7c4210bb135462c58d509b1b162c2e94d8b8b16361e6a883dc90bb163c42e4d858b2e09442eb4d838c7e2ec2475c34b191623ac3b74d4f869a353a6c0c5fb227135fe16782889afb30b43308b9294770d3451d4d7b89c2141a6bbc1350929309661284609a9f04146a78b3a9aeb15940e4900e8a9b145c2d4854c9adf17942c14a0d89aa14d41b68a0c9abf09d41444c7987de31e42974d5b897244d26acc6eb051232ae166913886830d046554d558cba2fc255dc65d1575354e219845a9aa30d0c19d84809783310c1474a23944619945e04d4f8ede1dc434d8673051e179c22f4a2394a219845114d4d96f219845f04d499e6a3d340b48ebc9a8f070c5704d45869a448a6a1c62f0aa534f61da8051077934e621085be8e8304143a045cf811200dc08d85ce8eff1dfc3568c3497ef1c0c17b4bf397ee197c32e8bf297ef2fd43318bf69a6f030c09a4d27a3da198487b48998cca226268fc0310435334e0618cd299ef00cc01081208517040c1454ceb89c21bda672c4e10a153386339876e837306e429a4cd7828e1eba669c21b006a4a92661c6030bee123a647c19301f2057262cc79b0dd21cfc14585e708b5315628c85c89777166c2d48bba98a30414488444f889e182260bc4490c111ace67b86b2978319745124bb9820a23ea5a7c5eb0ca52b3e13285da91b310842eb47a190b21e848e0454d86fa1532463c34b224923165dc8bc08d5f1bfc13d86ae917b22f432f865d187122f68f88c3c917319743318ad0914b229432f866315a522ae6b88460914b2b4432e8ace9147250c44ec65d1289226632e8aac912b138c651468f81961a3a3bbc1890eed222606a8cc2906f3154628483581063392414c0451a6d208e0f28cd690370e6c69341538316054a40bc60f191d203e20d8b4e8e13033c384479d80861e723f0c58d0bb51b4e12386d28d93036436446c180c21b023eec4df18b11b960cb88e68abb010c3f043d189d2347a072c05d01c9030606f914e805301f40408ce319c201fc66a922919a6355467585fd0bea1572013c64702c200cc8c480c3254a06540044025804e086c01280bf228e468c0328063042a068407783270052191c06092a50786104c6a18067061608fc45583d10a0611e40c380091a2a1b9418c40ff832e03fa208c19708211b8664383d9087e173e19d847487db0fb4328850a8b8f01f403f885887db1f7440783ed0b9e1b84040807f00f63bfc40b83e1202e171c5869091009a07d472945c780fe020480b807b1dfe205c27585c707c2421c41180dd1035208e03d807f01023bfc053804d103707b472946e1901e0fb440b84eb0b8e45c22e7c80f07da205c27585c707c201f403d807f083e0f6464380350042132c10c8ec51faa029c58680dd1fce07b4703455d8a9615743ec45c98c52154a2e3c65100fa020403d85930b1e231c40887830ce21a541f784c5068a0d341a488bd114a222421f8c5887db203c1f6865f11bd161e0e2822c87db205c1f6808100fe161c4088a151052164c4664587902e0fb43bf86ad0cbe20a42c988cd0a2a20ba1f6c08100f601fc1f685870f0a1e0c34c86710b9e08aa1f6c07b00fe0fb42e4822a87db020403d86e10ce2171c1f648178102) (q (ReplayFast.packedGroup 6 0x12cc25a8d411453022c3cc922f14513c7e7d08f1ea43b243c32e89109f433e842418f8e8823137c208521b836e0862208c509082211c290ac3750066046a909c0270341481e32e899c9bcf0b8c8804dd7807601aa538d20909be183c28784b3096a11ac90392151bae2f2c2c7858d14e2023c5d44dd78c1e137c904850f096611ac90a850b02da05a40b28dd7032e379c2c98595241d379e90484df0a1e11ac30784b5240e4854909858d1f9135066f18d411bcd48560b682130ca5484e4d59211811e24a2903d20902da137c287846b0426183c329865d240d483e0ad9205803a4812903c66313de163c2c692069baf3cac79783951bad0bd613d82f4a417066c09d520989be014428784b322a1481e495808f1359428e07390a2a40b00cc1ba5165921e198c48650a3830205b402182a3a2ca069a150c2a120b60a9485142a185460a8483452038b621a4a8ffc0d9034506c60d881cea3fb03c45558134a2f303e48bc51fb809e04828fbc1f51bb947d61c8842886870d0c26984cf096247c619d8e20a3db163c11a450789f2141a8f5c10516bd479e205842a9b03360414a5143822e450a1a1c603099e134c1a18e20a0f7107c1eb475da0f624a20a7c4f1029e46843ae51e3861e0cba8efc4490925476e16e9142a3930b743b14cf98cd24722381c64719f1130e38184c2a3b3152c2a190aca34706cc0e94d15807a03a40b380d1029e468c035447d831e11f468a4cbd883232f28ebc40d08fe32f28eac41306720dfa8e7c0f90dc91c8e19a838b08ae0d3a122c73f0e45039606880e5007a0912242c71d222a04aa21dc0e7087612128e5c27b05f60a9a8e4cedf040a08d28e3c19d0631470e0db821a8f2302843c851b989c23e8a7afc4e51ebd28662c88a18906b067441a4829819a20a23cec0cb0f392a3e26b8a8e82b313740ac4d338b260dea544c4d91511222602e91b88803017469943ff880219441ff47618302345235cc3a1008201aa000c889072a445435c801300021d828dec263018946ee02b9121023946de02b8372a36b16fc2e951b380aa015c0b951b1818616ea202c083011210128d7c131092546b609882c6982f396460b51a981ba029a2a4c54909a9469e330887aa3474684340519d886e117a8cdc2fd128d465e0ce8314a32b18c42ac4b3586de2cd2221c43f088644fa8c8c3dd0011463e02b8120964b2c945d341b9847206e48c64e618a3a45b2684c6331cc1301e6848c06a31b086c11c518b85a6252280ac17b02ee043480a42278412089a547c4f7151d42368168f110446423264dc20922b2326c2c25165a2ea0422129c31f04a6081a844c2ed203d421634d87a30c7540661ae844108e9405604280369dfb32dc2ec4837906e421477e822520293c1e89f81769e0302248b24ef39de642247838223204d3bce779821f044a3c02779cef3044240628c3c31f0012357418450d9816609aa0acc15921b135466a883d8a2ff0824179517b80a245428bcc193026d45be65b826aa2db162c29a40998132162c271916c84a745c4129822106191c260238708a2db183432985fd004a12028b5c65d22bd459e0ca913e804b00940bb817b010a457407991e900ae00248b2c33b006d457e16c89449a2b039c0954ad384ca08ea060c601053102665698ca50b16183404c84e70ca617f43238481143201546c5800901820c242738329063e3574192915d02ea2d56235850e818333ec06080a681332b4c2c58099059a2d542748cfb0662037c5a984d496ab162c536c60d0ca61b0e2fe853481332b4c2c5809909d2376433bc0550a930dcc28d8534864b0994130c21b046902662c58d2b0636329404185c102ca183432985fd004a0c84184848114da0024194831f060e34548af8175034248cc0bf821501de069435e86c3234219dc0a783251aba087404c823504c21ca45aa85489abb45c46ae515f94da00248be915d2242028410c8d5c84231604108515d806a00c4323913f22fa030c8abd2ab0011444e30184d29f1b02dc7c64b71a2ae2a62592cb7105f62c92161c2c305812b4e569858b0c1a02d42fe8480a1df137422681591516137487784cf07b20564889415782ae133a579c6311cb21822446c88d15e5456e17e8ad4904700f403541d783ae388c4119004a2b306fc8e04acd954608245665157987a08245b84ad395a62a0406f826aa2ab0e4c1d58e64982f18cc60b514f8a6a181428d851d0532448e0868036a2370bac14a511984fe0a0401b4b3586ba2cd272cc28322312ba665b85d685af0b5c32e8ae883af075c72c5119850a00da6ffcdff09063a2a59ac11722152bce59a830315e52b4e02a80a115a5443e14d829904fa0baa885cc77053209fc01b41d783da075c71d4f3d822e0a6a569c58b0c1a14d42fe851b0ef60dca556c63308920a1430442d793120b5c79e8ad285af0b5c5564adb85fa0bfc56d510585f625ca72cd05110463962594c05706e6048413e833c95d3250c16a898695c7261c168895c91232ca41818ae8911b0bfc17e8ae280b3223402c865d1121077e0ef81fd03f2079c71c50f789c61bda07ac0f501ee18227dec6151f791e462748790a1df137426650e1818a026444a50d9889a133a603c617180d433e32e8b6ea13326f44ce84991395425e4bc8975093225ea848c9bd0cbe26e283bc65f13e1) (ReplayFast.packedGroup 6 0x223a1cbc8cb07760e5a1c2c43d094e124a0d7c0ef0a7e382c05d8083005e006c0d78479091a122c1c281451196230c1ef83bb072e11442378375070e12146e78e1902160c52242c08901060214250874b0d56466435f838323aa02bc0568e0d1b9a1c3c70b43bb989e23942b883bd111d0e5e45488cb1c1600bc00d837911420eec1a6888f072e39fa1efc4e109be397446e4385810a2a3a0d7c0bd017602240158085027a140c15e84d7222646520a9c0ef0112021c04281531c0e394c6f88e55097e0e120a9c15301de02ec01581af026a022415982bd1cce079c72041af81de06bc1c2c0bb005604d404480850c620acc15e91950c060f7c89c88c2835f14fc70580bb005602141c2871f0d9606bc09a43858672104c29f80bb00560e120d7c29d057a06bc70284bf1c890e16390838482a714fc7058089010600bc00d80851bde37046fe8df7097e10640c5833902a60f2c395872d239a1adc1c28381196211ec1c3838d1baa37ec6f9821788d60dda0a9cdfd011237dc0428def097e054c92888c282a718a40448df701063704017801b07c20f9c6f98375096e0de2077c53f1c1602240418079010e021492a882d0e9a37240a987a701de37046f88dfd1bee091c20c83391bf20184067821687ff47341c041539b9205143de8153090a021c0448e530106371c017801b1f5a0ddc1ff8e4e890b05143de8089010600bc00d808505e2370c7068fad06ee38241ffc3ff103622020a9c1450f7a00bc00d8fad06ee206c4294145817a02ec59b850281df18a4416874d1b9214fc0418087010a03bc6e88e111caa0bc412381450e3230bc5648e30828b02247478339082600bc00d8381070e0e340a98e8081df18a429f8089005e006c04380850832120c0778e0d1ca60bc41238145070a0e0c19a83871cf6054e76d8376828b02240438e530106373438c8c2f159238aa077c53f010602143608719234205142428dc305e203bc0a941458d821c742d59115090610640c68087010a381c07784bf195a051418184f4890b14fc36091cd083206340308079010a091c24291d1019e383a6e4c0891ce2020c6e48629005e006c7d68edb06ee206c73683ff11030f9c4404485830e03bc24184850d8120b6314913919e60b7c70f8e5b105a216c2bc8fad10a520b6043808505fa21c4701882c9cb7021c04288cf10ce210c701c1c31c05387e04380831c4a02cc0f78e5b199a09aa701ce0305e2387a929d2531195495646592530af2493c4474145810e02147038df11caa1b040a28152a4a715cc472525181120214268c4d709a1397645488cb011200bc00d88a106f20d341e28e7a9c17494c7058e5ca2ef02ec8bb4e5d91ba021c72880891d0a160474688cb017a16ec627924f1142494444783491cf1382e3149139010602cc0438e0b19e638a472e8233199b333411c4e5da1b207bc72e4e0b8f7600b40e78e3f010a382c0438e51017600ac09a83111bea39bc1789272a4a700b40e88e3f03ba38a2928c02f003622841bc83c50f7a230a927c02f0036313c1de91450771493674685431c7d31560438e5101123a14746858111ba31544684a0d8b222832925c5fb052949262c884809a6313941b48d311431491e2c9836f09012ac632e8ab0a48b08bc8ee52438cc227c255cd243157129162568a4491ef24b44a7810511ed490e1a68ab28ef31794144467d8cfa1de2920c2ed1af148fe3308986a47b250432f8944a47747942ae5237a3321c3235cc0d50d7148d64a181c513b548c6327850e8e47012c391522f84ee48ae10482f69d971894765477b8c1e1dea912c1c3059e09d45254705803e1c12911c0530155487e1588caea41300d40e751cb8b2634aa8d4c5930a69305e60b8036a0ab072413d82a699d341546748e32a0ab41540f081db2051415680781ed20a9443e88782eca28b0de42598374a1bf192411a9186a1a7183c32384d90ca5369607381811b49428e02691a8a0ff455c19d8008a0fb16cc26f84a720eb015c2374fcb860609ec1794fa1884616ea7a3c59109a93d0607980f7099d3cfe2738474895310f42544b9b82da059c7614aef97362cbc1818aee9e73060c06c89f89e6318940e491ca83bf077c0eb4f2989ca11da791c3490a513b6e25a91348a973b2483e90d10a96437a764cec920ea150483f4ec98a8a150c8694da39b4605ac0b38eda9b473b240b68fca984330847584a9b95363a92631ceb71e6205a47a34c299e5205a479f4c219e8205a47954a9b9e4605a479c4a5d984230a2529ca53153606fc52e4a53838607045294c218ad615dc2bd8c209853318c61485691845318e2b2857318652d562bc8c2894e3318c062403f807e01aa514c1d503a20ae40d949fd8cc627f235ec65d13b90a8e07a811a8217137c5aa810a8353107c2658cb28217032c9048a7101161e64514804308a20c6c8518da3054616cc48181a9121e1afc35e86a523ca0424085809101d610442598d4111f9104626f850e854716cc18d84df08a212d48a085090822482c6f7817f01d20a8a6d1c4510636032c514804301161e642d98a7109be240c0d486bf0d7a1a0c35291e51bae0424085809101d6350448784b50a1d350624e86190afe0b6431d91451b4528a653884df0a1e12cc25a8a291a82022c3cc890f0afe3e6c1ca8f8e9a83137c9048a710a1e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x21c22bac0790aee207227ac2090d41134662784a10056006c268406f989e1284015801b00de134608d84f480df01bc2c58c4f18da15d435a87fd100e0f14043808918da1fc440387f70412352c2c584d08d6b022404286b51236208440983c5028e338c26846b58112020c35a86c1011e1b5c43083c51912134236bc085028e082436b84d08d832154104889a8d6b021c04286a110aa051c66a84d08d4302240418087010a023c77f8ec5078a051c43045758106021c3ff88931032023c3968c7d09a3137c5c2406f989e006c015811d0f6a134403744f590661fcc4188839078a01ba25fc7b118c51286106828700f20224015801b09421ef425f8165023601bc268858d080a3d7c3ea85750f8513463e987c7078a1f7a037c0890106021403784f51f9e05b476644bf894201e4041808509a21a840b984bf0afe1fea350c4a1050e020c015801b010a1d9408d44d18942020c042876509a119d6259850e89a319d403c44a1850e01e4041802b00360214090817309a2128433ac5771001128603c8639010a0a1c041801b005604840b987b918c613441068287003600ac0908083010a05cc3dc84f5005e313c8a286751672128233ac083010a3d1479781691d69134603c856b09a113d60448083010a01bc79644d1850e020c042801b005604840b987b9041a02cc88384d10106021427a8a9b03ba07a46ed44f5805a37840e844d19bc2200a202c4e506d21012254c363095113063348d6e897f137c2598a2e894301e42bb8896890b020c0438730877712cc68e420d80f215ec3f1420b8f7a008c041802f0056006c016811d0242137480a4187878a327c2604151844608847a941458b2a43d20a0c58b236903be1cd86a080f303bc0598083010e05041058079199a054203cc145041602cc13581fd03ea07ec02d8089010601e4043802d010a083480f90251fae408c775901303a20adc158841306720e6c064853f1f5e40841c08187048e474a1cbc80d1e410e167698fc302d63cda106c0b304d6054a0a2c20b004602240168085041a05141c2839721da0f6c28284d2870b14fc2b2856d0ad2051424280bd0b7e356c4428d8d11150836044808509a2082c01180bb017a02cc53881e9041a0c5c0448087010a0e147ec9049208e12fc42b886f05f621221c2c20b004602ec05e80b314e207a4106874d010a0c5c3d3805b0112020c03c83851fc23f7c7618fa51fba10541cd80c90906091c8e991d4870b1d3410580bb062e07a401180bd016629c4044838520d63ed483484bf09060e6c44180b11159083605d8317010e0214825906d070a3f92105ccf318c1054e0f481fb03ea400a0a8c083010e08ca0a0cc4110ca237407781fd03ea07ec0f4802d028207440e781511a06165c1dd8153104e082411386dd0db61bac8fc85ed2382161441f85e505ba06be17982f90655054e05e82370b750546077806924a9050e8ac8151044d0506405900702860504043900082870224804414181de054c05d8083010a0e6c0a08ef71d860bc43c08efa82830ce4209820d0412082c02d8079019200ec0a086b5010a0f947f141418282050c33a415380b602240418079010e021482e8ef91fb6416c82280c9007605040a184130672082c106867481df03bc25081af02a6162c3954153894200b40e88153010600ac00d80850d8218b439a8d5b1db644e416f81210fb605cc39084f48fb7234c2be88868e5b215c10488ba8e5702f42df85d48d97151474641af8942054c0d7862d0e6a3ba43b587db003600ac08d802d03a21c846ad84f4835f03bc0a984a10d9606bc0598c6d04d51c8604180851a1a339c35b471f82d63b520d7c4a111aa237401681d10166006c043823710ca209c1049107035d1b2e059827119e61b02250c0ef02a6340c6f080bd0b75054e0778153017a02ec01180b314e2332c31484a0835f39442a28e3682a703bc39a80bd02a616fc0d78c548d8331bc47246b79a4230820d7c0bd0b7e00b40e9924d0a8a06ba27ac8030ada1fea1ddc3bb10f512de2fd8d34894323c463091a6891b3a8c2938eae890b022404285f909ae134a1cbc39711ad03be39a80ee8777198447840ef877603bc05d848511aa235c42f8cf3062a21d417e802d03a238f40ee8e24890b0eec0778e0b0a8a159405d802d1196233c42d8cf3062a21c417e81d11c790f7e66e8e1c877703bc0a98e0a872f198443a41af817a16fc0d7438585e2214442282ff10cd06be01681d30112390404383851c9215044684153805a074c05d831902a6213446888e110c215141818e3c82a71d3401681d3017a021c2df8153035e0e142a2884b11ae0c0c42f43859c6e160472441af9c9a160473b4153805a074c0448e711bee390476482a5109503be05d80ef02a618c418c415382a60e140779177035d0e1605e8cec82a70eec1c28153024e03bc70580bb072e180c24a831907be33cc18a43df8112230c46e88b509063a3c1e28c4f11410e5e2ac80ef22ee0e5a1ddc0ef0112021426b84d30bf2180c2ac9177035e0e5e9279139119615e444741afa272494a0a9c53f1c160224041802f003602140a981af1b8237dc1c284bd0f7a135c26985f90c06154c1cb8df306ee493c7d043978672104c1c683e71a360e021c2c1af1c1602f405d802f0036140c0a2862f070a0e5c25683771036) (ReplayFast.packedGroup 6 0x40423f9d00d03d238c233dc58f159d00be3138577093600bc169867a8fe3446414c47c78962181414c4529869a14a21b5c36b12d91d5e28c8e4a8a5b310c29647258386292a36cc33b25491ad62c785da836706cc7848ef5043e3c0a2d5c60d19e112363ef83a11d11106e0828cdb08c10ffe1ae836f08da442a15ec281021a0a62126c35f1e5108862c98480841f08247e5417d81ae05f20f1c6b50f8e0bfc1818960836706cc8458223205106ce1128221203506c606c87568017002c75d412f836208e2005c00b057900360d981d08017078c29f820f00160034754400b9d6a083c0f1853f1d6204bc75e8ebb0036018c005840d07260314210824d1d661ce419c83fe841f3aec07085aa83c73aec00d820f1d4a078c05c848c83c73ac475d820f1d4a15140978ebd00363a84031800b0836078c75487251d6a0314759840d0726108c19c8eb9070243f436441e39d4a078c75d441b9d623aec1078ea50a8a00344018ea8801b3ac40978ebd1d76006c00587251d6a3acc006840d07260ce41c091cd0e7210a459c82a580a2441a107c1d1003e3a8c8838ebb01c207bc754412f9d7604bc2a08eb0825f04bc75a417d84864742097cebb0fe23aa4105817d1d6e3ac475d87f11d520e4c2e1800d1d420ecc75786d5025e473475c8739054a1fda0bec20f0fb23ac475d83930b86003420d806100361e9c39c85c5239a0e041c1833908f611fc7598eb91d3a1b6420f817d13f1083e7588ebb0fe23aa407083930b86003420d85970036002c2ab92b30fe61fe475783b31d6e1e9c39c91cd07020e0c19c847b041e3aca3fcceb10b2e155c3f98ebb0036002c3f88ea901c24acc1c985c3001a3a8436a812f239a3ae439c841f0fef1d3475947f39d761fc43fe472588421fea36ccea1030a05fc75c87f91d3d1b5620683890da9093620687f30499167625e8f8c89e3197c279448d8016078c0f48ea90ff636fa200c185100104be758812f0a823aea097ceb1066a10341c38381239a1ce409786c8854b022420f800b0ff60ee2126c0db1d7509262058428847f03440354211849208420e5c40106fd05f600582430ff63aa2005c00b1d61049e33386c8801b0364750400b801a3a940058dbf03d23aea005c00b024d017e1c4872480173ad4206800b1d3a064c74f807d02fa0034752805f1d4203640cc8ead049647448e6819b1d72030c1c388010b82072c75b847b0706203c29f85bd1d79002e75a840d001a3a940be8ea101b2002c2418eb9033a065c7568e9f165a092c15284f083970e1c1d98ebb0db23aba005ceb51d420364206800d1d4a017c0be80b7000236fc0058ead032a3a7c03e81cb047e47448e68383070e01d211fc1cb1d6a3a8420680d9001a3a94061824d047e3af4754859d070e0e0c8e68739091a10ba2ceceb51d42103406c8001041636fa0e5c00d0fee3a92005ceb51d42103406c800d1d4a092c3fb800a824f02dc03a400d816e167466281271d3a0adc755800d1d45049e0e581270b39072e05b81cf003e441c2ce4127824e3aec0e585ab8fe23aa22cecebb057b0af46df44f180fa2222246c5c10b750af60fa8ea2827b066409e420f883e3ae20e5c0e1220e3a7475082bd1d76008401c8051091a3abc75d8eb5073e0384758840d066a083c38c871d0b3a16ac1a883e10e6238841ee8eb9097a120c278412f8b863aea006c1f31d75002e0c6805d054a002c8e89201241a00440e5400b8016003409742bd8302060c74e82bd1d59200e2e68eb49003103c87d47ff8ca2143a3fec20b1d511fee03180e101891fe63cc91ce841f0e0429f8545041e3a923f9c3891d5e01443f947f78a8a3aea107c20f03a1036e06d85cd085d1fce1c391508bab16342ea47f183de3a8a3f1ca17242d1f7e3ef8e7f072a432a3efc389071e3a423edcaef16ca0bec58d47d395de0bfc17e8ade8f8f1ad488289888d6b1ad44af47c3911a2c923dcc0b7220d128625089bc8f6b247447981051225055e26e8156830f10e40c347b196723e1a398c7311f220f9c75a473187d20f8c75947218e62099436b82650e62099c2c78721003e01348c644c98992308a3d3c40d072210ba3c0c60b0c220bb416b8c808ecb182c30882ed05ae344a091c05702451d361f191e68e6b020c11c473184ca184430582d705da344c0fa8d788e5b182c30882ed05ae3272395c0d5075210bc6b1806a8e43441c36b46eba44210aa36bc60b0c220bb416b8c56879b0f3420086c180260dfa0fec1fd205a41940ed8e6a83fb07f40f481dd1c4507f680281f51c7507c60f8900f03fa38720f8c1f103e6391a35ad19b12911286628894487bf07740f48e3482a733a4250815307bd1a8684c8661212d15d617f915a89eb2c045a682fb16f513465a88b0905f62dfa250cce903de07d40ee8e38880b267411bc66112e908361ca83891d05082e070807482f3007c01a837680f3015c078812080df045c2738178805f10d424d845a8037006c10640238b22101200dc06f0036020c0168023005e01e4271901480f31dac037c06f094201e432e884280df01e4037820b0cca13443fc8237175913468ed8c60846f214411b8c6d10ee082440a423790a208dc2ba820910ed01be03c8c4f00de134433282370aea1a8427a87f88d43472463044f590ee21bc43584f510a108de03c82370aee)) (q (ReplayFast.packedGroup 6 0x28ec7f546f78b2a1bda567c4970a1d1b4e3698ba4945b165405082388da728b43b846918b22440a048c58d220501160228223035a024434886d29593018c0899122951f03c409b4a39866a0d3a465c59110db13845c2485b90da0a623f5c117117e181c79f47e7822e22fc30384708ab716345c240bf823a0a62032c4b92281018e2ad8063059a019405f8c5d00ca33cc3f347c18696144c42d40638fd61f0425c806291770b8c322487d8aca33f243cc4d91471019e76d84b50bf23472032c067059a1f040318067059a1f0403284b9119521ce206837e90db181c23a486989ee320a031c0630779211e050859504750a860c281a280cf019c0318084853f163c5c2406580ca197443e4065917602fc033806510f22a3c7c48869084a21b456486290c5a0c5c439884706fa0a847dd829f1f6d2b2645d913910f12a3e43c8645117722ec43e4a5183da390a45dc2cd14a23e2403184b9117529c626f867494a3197443c47cf8f9e308c2bc8bbc8f9f15b42b28bb6841b083474a87cf21ad293e30285fb0c02181c6578558841b341c1068e8a948f15948734a37a26a0e5e2fb84b0870b0e141cb4a2f945e05ac0b48f44945f002c0b38ee0870b0e140b681671d8128b634c82268ae715cc2bb8be90afe2ed22b9c57316aa2f1a2b9c57317d10f36047800a83970ddc1b985911a55025604a842c801f0f3400781ca945701ec0408ecc944b294451e84ed146d0c5605d8314889b18cc2498d290bfe181c226425d84ae097454a46158c32185204ad221012911de25984df08ed11366848c16889711342258036943716548814a179f1a1432506cb910aee2e8a505c4230a050fe61fc87aa93f312744e3497588d6047a48dcdff1d3123c624d89b88f4b10841ec478780be1e943c348a1810e44321e4c3c91142286a371c60f0dc5063e0c2818f1f5523b60e08f1c91cb2434082894091c3253c4ae849b12a105460a8800a90a321440b948dd82e605ec26e916690a332fc425484d90a2213246bc0d101923b72201c4e10bb6100c06f87d691ab164c26a8d3318e522a60cb841f228e00cc95547d788061f5c1fe43af838622a42b28d98848b12648928245075d234e2108cb291a3158c2898f2291530b5468b488d91522e6444648cf8aea2d02465c6610cca23b2461ca33093e28aa080c1310201130e0a3843705eb130c17a48bb877a3e221e4c3c91143228445d8a248247448409148bb8606282a45ac43d15791f8e66d913c85f30be43f148ad9376243c082894291530bec17a48a185fa0bec50847258f1644cc0ad424b84ee1c9209ec13d12fd091e12582472089226e60d828e912f13dc285413d85aa24ea07dc0fb0279224e41984d28c2b186c30a8b08891b05fc24645018c3a1402447c17f1a291e9e06c87a6841b0e4c106488d85a23cc2283c4d70a0d1c3e018870e911712cc80b48898826346202fc40d00bd221e2ca8702910b13947a64253a33e094a441c08325991dce2c68772910303246eb487b84ca47b243bc47b197916be31b85ae90eb163c5694871887a41f2425c19322c51f7e2fa85fd0ab216da3d4d12116510c962c783248e1f00748774659850e3cd22d7c615180d12ae42587a8891b032c3874391899644420c8c1910cb216ba0dac1b50fbe0e641c8838b1cf906d60da848d07460e74743448da18a0ea473c41b5891a431a09ac4ab026a06d2437c62520a921ae1bd81d090cf09a454045538a323e842a94865839a06ea42dc85b118d1dee2ca877a90c30d3442d8d4490bf183c560485b97fa1d0a42bc4e10a1d123624690d490ab04142304853983e051c527485190a230cc2d48c3890a3166c2cf8c30909b30dc61f85991879140628b85a90a9d055e28081569097212c24e90869097263424d898e842f015c10b48458a323642421c49301e21d1240bc5691d9d048602b846b224204823c7c00d058d14a61718d80891f12d488042af8a2614a209ac43d145a11bc02b837500660cfc19d848f0926066c8b48135055e002440b477984f61e3a28fc40d085507c6023834f2406024a0ecc1c50ed21ba43bc852a810b07c40ec405985a224c200cc423033a138c0bb8085232e05ec0798019108a0164308860f1f4244bc8fd80e280b3067418c8019108a06742718177232e05ec07991e9010a108c07f85d10ca618c428f8609055a27ec7d0401989c605dc8cb817b033a00646798318803347a427184231aae006419888430b750066271801901e60674166805906320b7433a81208ba3108c2df451f8a3e1e3402785d101c5199e4ba8667133100062068000909306040d1484598821ca2421c5d10ca520fe245920a907309dc6b2436186c23d1a36cc41f0db120ce0ad8161032e1332418c05719ee0dda416c94b05a225d2410c01f0062047240ec031006a36e450683769033044c086851e8e97015c38d44a3921226d4082893c815f041445540ad89461d2c35591990d7e0dfc05780ad0345205617d830316e9204e8ff91750de1203e20a8b30901b05dc0298174901713f4286467da0aa19f476548078b1e434a401c0f302b9200602980a487ff19441ff8a47053107f656d8aea83e307f40f381f083b307f40f881e503b238ca3fec4fb02ad14b60e1852d05211fe64ac84b08fef163487943df87be420c82181db1d350f7e1ef8e4903ea) (ReplayFast.packedGroup 6 0x3646331865d152d2d2e308810305262d2a6bbce291c5a0e247134bbb977e2eea106c0d1034d03be077820c9adf015c14d47bb85ba1eea6b2c39521c5357e70d810b1ba5160686d90d10b02423a42dcc8d22f6216a6abc3c706460e241934d539e22042c7fb429788d60d6c14b4b5585ba1eec5aa4d4b991a0a6a239c60708e5336e66d8e6b21620e548564d398a5241dc69c4d3d8cbe2dc269cc52913d934d632f89dc9a43197c4e54bc98cbe26f25ddcbbb1791347628a8f2493cf22f417189e7092e44024f3c2e318ca12e44f385b72166277c2cf89ea978b42bc8338545216914c61a58531118d23164628bc49a370cc41958cb1063109162138347048934661718c649a2b44446724a0387a635ea269c43f14060cec269431d863a089a686c3690fd5178e2f1845e8e6b021c39a4cd18a2e16a476548a18a2e2282606c1c918192a2e80c885b06de2d521b2cc6d19a20a541ac836716c90a5e1b28296940710fc5458a029a13137c254445388a630d2683c1c31abd340e14485e10c7533fe6528c8d02f5338e1ae8b6497732ee44bc4cbd8c8e135c14f4a558386070452a48e591ca26e25bdc5fb19c5210e317843d094e210a40ecc6d0b2614d4302881c943303646d2481d9cbe2dea3e7c6110169008e50c8023197a34c21b2c60706c915fe2bf87ce805b00b440e4cfd81b233fa59ac0d919f90006068800094572cd43f547e789ce1f9a387c0330e1d00963258024857701f451540fb857603ea33ec64b009a013c0bd418b8c4a19f209ac62b0269053e0c5814e903b007c40e41b1830a06c24dac9b513c533fe20691f499fb06140d24791945a3fe43c84b3580de2cd2678c5910a6933b604f8057080d33a685f8e75071e42ea1ddc60705260eea5d9cc8307b2030c0928bb299cf015c1bc4cbf86960d244cf4c1f81863222233c609067a119c8db435786ae1f725fac49f13792bf632e8a0c893b12744e54a7994f22bf2442c6d909290eee442836584fe04441b58b6486af0d941ab8111165a0eea5f6c4e30f3203cc0bb4b4b9aa6182253ccbed17ea29e41078b4a82af13dc0ab4b2985a6256a544c035165128fe1b18cbe8df312cc54486f90a0e28fc1ab83d8981f302c21c8c1e91e323c44e34b9b84ea1522582c3631bb11f6e1af84068fa71f4c3ed4a4f8be6293a54dc517181d1c7e54d8b9b0e3e3f122ecc61716091746302827f0502111659c8cfe82b317442ec40bf8066008405f415782ae11140ac8d768e8b00cc223874499c7181c140874499bb0a5414d811316c92b265648298999702dc05c831917311076169895e832310740c84bb784fe2eda612c62f19952c1630c861b16092a866e283ee813b164c04e4549820a309204ec847047602742a44a3f990628fa371c5950dc522c632e8b2290a7214c5b7481b927e295c550820f15a103be077881b116239e266dd1551cd20e6c8554843908616ca381c5910e0533568d88318999b01543cc4cc5823e002a449c4d7112503d607a811c822b00dc4ac8d08821f043c08a87f895e70d74579444b889613322bdcb39096115ae2b5857b1fcd154e69586510aa6142a619c4b109aa180c6194cbf803612c43e38cbd8a3614740884cb1816e09ba656c2d912812bce28c836f15e531be25683bc84d709ac6f08cb68ad731bc6f0865d0ad6279227dc4d709f6142a129c2530011315631991ae858f1814163486ba2f61352163c5f710d60b1a162c13705890efe63890a3077d26d64da849b1385100e62a858d1a72100a556d12b1559327e26b8652993b00740534bb39406107c6414157888a055a2bfc5770afe2eca644c879241e280a641c43f09b2320644980f309a531be32e8c6e98fb1ca42ec4c7385b224ea637c57713b9318e3078647087e1822129c01504a52bce3078b2d15e531761de8d3d220d044608c811098af1c848c24c558b1a174a628d07508e1140e2818c84941b272c24d89bc8adf30f42b78665141930fe0798160889b04c42264111822200da5c8c6630cca2e4261ec663244d30de27c8c84839b07348ca489b886a041444d845a986719442374c23a40e2dca284c4df0a1122d625388b48a13129c2844bcb8b1a1c0a593c32b15df0c64573c19d1909233e05084e902ed20562708aee8aeb2d145e542fb85f62b9c17d8815164d0bee46782fb0aea2bd25fbc27b04122fda569c2890dda19a4569885c9843145437f87010d5a052c334852f0b0e0f9c2c44bb38ad62eca5fbc3c50872051c5fb84c698370b4c4a54c178ece17b476f4c0782f601545864bfd84ee3b5a5f4c2e906612f1e06f8270977b32943cc4195832a05d258dcb1b11f92ede4108298976b12ec6da4bad81be02a2523c1c11762095c3b88697148d22862cb8eca80c7018c450444d80c61132225c0630895235603188d48ff3018c3fc47f180c61fc240ec06310392066031881887ff018c1ff4b9980c644c2579c06315e52566031895896ff018c8de4b7b80c6453a5bac0631e012d960319118966b018c59a4b5580c6442a5a8c0631cb12d0603190e093f7018c4fd45cf80c6173a59cc06318e51ca603187289663018c89740c580c6031201bc063006d2cb603190ea9653018c8764b258efa1dd258dc10512652c261a6898a95df16545c24aeb84f645ca56fc0a901be175a3bcc5150ef12b4e2cb85829477))) (q (q (ReplayFast.packedGroup 6 0x2a321a0cbb30682320a402cda31852002a3fac95d12e209ec3fa47f98a5e2cec2898c308feb25744d589e3139226ec3128513086a316a3f5cc3917be2c846048a95149a30745fb8b6c88cf0a4c23347e7811e051c5ce47b182a23d42029c053023919ae07b84d70cd5113e291844e8f172f0c5d483c5175d1e26050835514351cc647889ec8e0b11ac38243a599d20e94736839b216d0e961d2838d1cdd1c964c68b0913251c166cc8dbe8cd73d047108c8082330464335470386de338a370cd9f23e2307c37045718ae23ea22bfc9e30b3e27c2268c2fb118a430a261c4d1098642dc1cf90bc89a342fc2bf90c083fb13440fe830315b62caa36cce7521820e5485f44f594461984535808f16f10bf627a889105fa0bfc56c46c78abe27b2335cb2d06ad15fe1c490ba89870e4c1c690b8896f191c64f4489a486261a243c90f1b8227544ae89bb098625c21ffc34d1375008e0118d4b00ea0b7405b80e1189908ce6468298842b470c11941738b322a6a011d1c9004633ba0abc64b0c8e1924004907f168903f686d8d651d3501be1c79038804701bc23c82dd05c61eec01180fd0c92191c0ab817321f20cfc1948009033e0c9c64283c7060a20fc27f84fd07a622a4206821511060684363830a867f0c1c0ca832d063e3354335419582fe06040d089f7042905ce6658ce51b6e13fc27e8d57166241fc39491f282b315cc0b1415781fa191c2fa85ff00460b8c16e806f067e00241948307063e20140ab8cd50cd6405c6428181107e08520abc0991b6e0dc46ab40fd81fa232c436802300de2014308878b07f6055c642878909120a4c3a5415789d2143a07ec06f0f76008c0ab82dd202e32142718487091213fc07e8611021a044c14989590c11055e0ab80230c221e2c27d83710ca6045c603415780460b74037815709c60cb4573815901fb03f40ba41598c2201bc40284e302260a4c3b6850f091232120abc02305ba01bc0ac84e3065a05d40ca80fd853217ec0ab80fc82b3008c1ff87bb021a056205fc0fd02e5008e1718023065202fc00486470c9636dc6ab86d90a150cfe69b803307b902fe19f88cb0afe184419f878b05ba01bc27087f710da129c28583fb017e00b4243848909fe0a640e784b70e4a16dc1bb83df1212242c2d489108aff215c19f44bf93b20d2c4dc433f94a20ffc3c58469067e118e14c83bb8c0a46a219fc78b18e2294423483ff0f760b8c16e806f08c60cfc14c8bb7224218140e785350ca2225c0b083ba88d311ac8dd4463a2da1fd4302851b08d246dc14c43ff80de29443c584a706e10eee1bb9164870b13fc27e8b3086ef0e14688436d82d2011218cc7290bad0a5e39887b11f09008e0378319052e232c2c880230e0617fc2fa85fd0c022edc240829906da0474078888506eb086c86f429785ba01bc1ba85b3052d0dd618c82dd00de0dd42538bb7237637a414d437580de0c64196923306b734a46d24297976e0a5a18cc319176e0b7414b431980de129c42b806f116a0b744218318867f0ffc54543198e0a0a6e0e9815281ff472418c406f80de0c94646915100ea329400e80e111ba0cb2037c32500de03fc14d82e306560cc462091c919ba00d410d8a2d22c244a4137429b81fe0b8c14d80ff19e60c9408980ff05c60cac19882950c0243dc5869161182903fe231832501fe138c19584bb022e450c8b0817481ff118c19284bb067e3434192846309760cfc08b84e702ea1e6403786110ae6058c05a83fb12da03fc285433f864a118c25d811709ce1eec545832508c612ec08b879905ba01bc308857302c602d43f580550e0a2c3414bc1cf02a5056608987f880df0c9425f83bb00de0b8c0ac858b227217d487b4159897e0c941dd806f05c635bc632815906e20ddc1988ee3006a0cec00a91c903a505661718f3c80df0c9425d81170f3201540ac811700de0d6c5aa829682b3139c04c81170f3201541ba833f23b61c140e788bf0c0217ec0ac885e8777379c1dd44fb89ce13a41b843bb864a0eec3f38325013212fc2558371079e156a25fc46307760c9425f82e318820cac8e4850b033a47bc4fd44bf864a1fac25d41598a162c342ac815888c7405c19243bb89c60c9625f832509be216a192cdc31a722eec3dd82e305ba12fc63b84df1b8a11ac2318299151609fc1dd8325149e074c2bf88330676367c71084fb191120ce63884df1066357c1c2921c9b8b104425f4dc397761e2e171878a94a30b8c5284385870a076c38f4d399fd234e25ddcd4b177533be14a86010bf6181c0428611195d306e6778e3a97c3306c4cd4bd397a62f842768bd684b7096c54c4dc19392275427689f09777472414a827f1776074c0424bbb852a09fc8e486050bf6073c2ac4b298cc62ca2462cbbb1189150e6e085430a8a42ba6e0d05b0a82419a365c6cb1c7e15047244cefa0b627f61ca905e8f1703bc6db44bf93fa33bc6528875176e352c646807505c60a6405b8269097612ac3c58219097e3bcc4794cef8a5212ec528c6b31b6d07865288cef1c5e07848134a51a0a6294480540bf8526015c05f83769b7f015c1bb46cb8a861b2a6dac37101dd2d162038c8693fb2d146528d390c6e12ac25d8c8d22a201d45db801d016e038410d815b097e08cc77989fc9b4b1ffc29a4b459a7218dc25d86b31689366601980210239) (ReplayFast.packedGroup 6 0x6fc0478ee6876b038411d41d785d2075a1b1c61b210a35fa0fec1fd06c612cc61941fd89be07f41abc5930d8616aa0fec1fd01ea0c9616982a385b224b20fec66301ea15ac3068637064a082c1ab85191bc240ac1748321076a1a6c3d1863b03fa21c42d9862f05450ed649389411afe256a1abc63701ea075417480848683354c6ec4325a06203d431b8be885b7164c11d42739b2a2eca0fec9f913310256067809483c307f417d837d0fa503d607a881d03c20eec07a41e181ea0a647f49031004621d44338361100103de0118b4281eb03d40f08de1076903d60f08de901ea07846f080f7145615ac818802306b2293c66e8299059a040c1a08273092e0ef2139c34518de18dc30a863b0f361cfc2308bf283c30c946ec863703c247245a141e181ee03d41398cf120e60782139c6050a36147456441e1864a03dc2b584810ca2078413990310c6e36cc68d82cd052618ec0ba879b027e1bf4331865d1b2222f49158b6e83c30c9424080f72062008c31b8db3145615ac30682951cbe0a6416683410c761e6c37e873f05b607841db83570c690ede07b83251456120414a82991b6615ac166863b0f361cfc37e82db0c922d2a0f0c10d0ca2192481880230c6e2d2c2fc8635095a07847f98b0d09fe3c1a0f0c4ad145207821abc65114890c9607b832504fa472472f8299021a0edc04c916d1cc2111486c8356876f0c941dad1c9167d0d5e4418958864b03dc07a903100460d9c1ac8b65053204344ac916d01ee41cc07b80f52062008c1b3835916ca0a640818cdd059a36cc1a28a2b0ad618ec3cd86fd0e7e118416dc66314f1094e32e812481ef03dc8e4903082bf02a465b8ade824b2fd44ce411985b6262207bc0f50c6e00bc8188361004503d66309030805f197420e802f01ea197407b89ad20621af4011865d12be12b45db865d023218bc5bd83b50e8a1fe208cc1d313ca244449581c90382023c3668ee700d231c41db40f78a2e40c207ad031005e03dc07a80231fd2162c8da84ad101503d601186110c5e14646958a4f0eae192407a829881ef3424011402f805e09cc092815f01ee04644b882531f7a276c4dd89c9086a0d5c39e832486af14dc28a89e8864b26ac2438d4509ae2b3a129cfbd0606276c5838af915fe238421a834d0a76145458e4119805e09fc303811906ae008a08cc0f702be0494017827f0c0e094c27a8661064a2e4c1ab883e81ef049408c802f050209fc30280f706260bac57184330f86174425d84ab21490466092802f0c0a1c0c240858b023210ca192c3130f863bb4638902e82bf27c4092c12502be0d0c32e86bd0c2a28342bb832513790d0e32e841c864b28ec4d6415f805e40c4011860704fe0d5a092c02f20620466302828104fe03de2bd8022805f0464192802f05320494011829501ee057c1a083b881ef0b3407880f3003a02ac019803101ee37841a081d30cd6054c19487e682e71fcc0fa81dd1c8903de4f880f701e605cc69586510686197c3f54173806619ac0b9412595c60bac18987c313e2007405584f51e1900be19281190532040c07980f722360a541668125005d0d0655591931899049616681030c2a15ac0928de11a5619441a183410cba198c60741258ad60b3401181030c2a04942c588671bb20d141ff863b0f361e7c39f865708c215ac32e8beb16022fc445085d287ff125c62e4125859a0494267432598ee046608c82990cb6113c08e804f00ae0c941ff83b900450ffe18982eb0f862b8c6be90a107fe26aa192cde10eae0c94219444f8cb60a6408c8103023a446c01182950eae0b34017c65d0c2a28344de802f15f6113c589402f93ba15dc0178a3b17a9113e2bb8a3a88670c4c175826d04b21f0c571909484a7094c330885b14d5094e61681c11531046630886350232191c14c810304a6113c14a8bb71b320b34291860908661dd42ec89db0e6226d43ae88e10a2625c457584c88eeb19742b58615141a18ec3cd873f08b62d345f38bf10ef22c02227c63502320a64129911b00460a545db811d059a2ce40278dd9176e08640e98023024a279c42685b712e2113c5b882092299113e827901d03b6395a092cd99020618542b584d7024a10cc1a0c65d17e628345b3863a84a7191c308834082330a6491186350c22046432d8bb7023a36640e9804f089e0f74129465ba236145e53880228233446c0118295059a04645db8b391bb205ce011865b13ce05cc3f54119a2360a54166802322e20a645828a3f023236b40e380231fd2279c39887eb109a20cc28b854f0eea1df469e8db0910702ec05980bd1926441c0a9487d968e0f145ac41bb8c1206ec596486d93aa0f144d5425d85b6462a12cc25d1746097412c485b83822e4a421cc171749205e44580228ff3339c14c46f58dea1da443e425984b229aa3facc75164a205a398c731160e188c58c47318c4a189c60244cf859a133a32dcb29099d13260e087f917621322222c959088917663fa89da82e7243c4f1897112ba27540b98928899f133c3318730899f15ac2ec863b0f36196c33184cf1fda274c1e289a88fcf26ac487897112ba27543f38928899f26e44e9896f19ae2432227cd991042113a0b9c27b028e05ca092cc8107b238840618125099d1b863709205112520fe6a6834916e520ce5b18a43180a304c58c8bdb17ee)) (q (ReplayFast.packedGroup 6 0x197409281fd0cb215ac49581d90f36094c3b8869b076d094e2b5852b0bba18ec24b841083fb19740af91c9128904964d68253128a19642b5892b03b21e6c0fe87710d360a242f0863b024a3f4c5064253928a26b42b5865904a60984376863f03f90986250829083fb319c62381fc84a729ec500834d020a35a211ccc71244602a443c82ac82bf15ac0af42358386295a0b0cc431a15057e0b0815e83af197403c89dc82bf01e432e815f03ae277449581c100463f4c30a8a0d0c761e6c3b48ba518ce2f740fec34d17e1075e0af80790cba18dc0eb88ed03f9075e5638b1305462a1a0afc63702be00be630802e8373023c77a415f8cba01e431b82e9023e2774476815e836f0d341a48baa82c3145c03c865d0c6e0ba44ee88ed2059057e2508f5482472eb477e80a8821f2dd4225409d82621e3a03cd03102be01e43188de10aa501e604e807911160582078c0c50246321427c810e80f305841b18161013a057c07a8079036e0ca43b58fe90b16219c6ec8e6104c22d4c59c80f110a106de5408fe880f305840af80f51fd245b44338dd91cc2074430285f716a60b2c03c885082c302740b08fe9092e0ffa0b0c09d14e2058407a81d704ca06da0b0c1d7013a057c07a860d175a08d408f8161061e06e42c58de11bb2398425b83b303a219748c4837682c306e404e8235095a075c5d6815f1bc245b46ec8e610c0a17dc1d981d1059645e40b0423583ae2eb407a856b22e20ac20ebca81037303d40dbc56b037102760db84df159e02720ddc49d133906de129809c821f459c64e8894813b043c04e84e706ae043c04c809d09ce143c25382348247138c63d409d813a18dc08784e30a1e321453684bb09ee13fc44a8b0d003a44fc406410f813a057c0918519021e098c11087ab00ee075c2c98239010e146411086310c1a491c1ae8b51231a48a46318d87002a06dc2328652821f075c0af81230a3202748b8810f1bc203d45d0820b037622d425383cf15e5075e2b580f5024637840dcd16b05a5048e04e81230b26098c26a87ab0371048e0918fe88217042c2404123813a048c0eb80f5175a15ac32e915f0681075e19482b28247048c2c982c70371048e04e812322e22eb40eb8d9101ea15ac8b5908c8563047c849903f1e2e3e7411187b4824718dc091815f096217dc04e83290bfa18343018a290c0a0b2c26a86510a1e142c24584ba83af048c6ec416181ea047c1dc412383ae048c04e917101ea2eb42b58637114a364416c908c824744846dc80f502460274134807702c1075e8908db901ea048c04e856b0c6e0b348bd81d702c32eb4306858b096e05840e883b8855b137c285850f094e3e32141c27310f108d607a81bb8c6e197433188a51b2215d46058b6f04ee350204ec09d1bc23fa2087c28310c9027604e8235021e164c2738a6c821f08d404e815f09ce0cc4620832d055a0ad4158917114da06ec2588603021e3cfa0ddc6490c1a0dbc29981ba846b08d4198856b059a03d40af809d023616bc31d879b0dfa0eec31b82b920e2198c32e88bd114a2dbc429922e8573057c04e84df14da03d413987bd087e406423a853322f60dbc5a88c630572054a1ddc58b013a137c30683bb15d201d48c386528777162c46c8d508567162c42f90d31b0e002208dc5b310e210f42538c55023508d62c982b304690b1e33b84d4856734cc10d4261858e14d204ec15f0c6e0984198832d056a0acc04e83bb10d212ec80b43bb82be0cc419682b1061e2254851815284c3057c13083bb096217dc30686490b26180c90d858b08664774227c32d06620ac40a944338ad610ca1ddc4d504c3057c07a860d224209842718331065a3a9c15682b5231e45f4666876c84c336e41dd859304c10eee1dd8c711b7215ac10c8433836636421ddc58b1b722ba403b81d102a50ee632e837786ee24421dbc94522b225ca169c63703af198c4528bf311ca11620afc0f502be075c1dc415f82be075c33188b082bf0b4c839815e85a7057c271860d076e164c1698652876f15ac07a81d70c3618ec0af84e30f36198c37e881b0dfa1ba45af810302ea04fc8678a7d10b230ec1048a9686c7164c30680b505a717f48d442a3a0e60d8a0fec2e92059075e0af858b0c1a02d42fe916c82bf075c0af80f50545075e169815f83fa0eec0af865d1601057e8188fe902be21d43c982651bc239840e980f503ad057e0fe8fe90b16378473081d3077610cc32e815f179e28cc53d83b717d510ce07a81fd07762aea0ebc63703ad0eee219849f092e0eec7f490310cba0ffc57a44339fd2378473081d3206203d431b844f086511160828458886710cc1dd8fe91bc215ac22283451bb111662ef8c590c751116222879b0c76178430b8549141d1116374873f10aa11647c189f488670eec07a865d153d0eee1dd8fe9088a03d46f08a050392186c818856b127e10cc31d879f0cae1404503444581ea40c47f483bb1cc237840e9858b0c6e1114227c26510ea1e4c0eb44458c6e057c32e8ab514b62b2c04781c905d23be2219c0f5092e127c1ff8ab087773fa40fe856b0776197430d863b0f361ba48f58910877740c424b83bb07fe197446143ff90ce31721ddc49b092e09d430d91eb0dce19746f0858b22da174c2888537086e46d42118507198630021dcc66305b20b4c54e43b78392) (q (ReplayFast.packedGroup 6 0xbac25a823904410b160a483b500e90886011822105d50b0e2398298847308e464681b51042074c646829b8b6e23141ef423980460bac55e810b8bf23b6a080c10b0b161f3c0858101053604cc23182388537008c175810b0b16299211cc0230471042e080917b0046042c40e8d3f145609b46dc829a855b184423342219faa0a62085c101021604cc23181010216008c17584b5004609b48bd802d053504ce308811b08d1042e085810122f6008c175806702661acc18985b709a104ce01186a08217040401182eb021646ec2c88a64821711b428741018266042c0118101044208e66c6916f1501088607780230ccd04f65ad88fc8267323401182eb0c2204cc31e84d5096237642c9860304da468c0a94133804628dc175411b8b2243ca08cc14902f5042e14c860504410406646917b0f8d038e4ce89e506fa272a05ec0d106d902ee91a89288133416c20c906280cb019405e82cd013204040718c6d21b202ec31882c51a862a042dd40bb84fa019405e80bb016600ac1668c93062a0b0a071c0e30203019467985ac8133019408c87d480db184425b406587a6038c04c806d00ca0b3467d916b1f9101b6036809902320b3454891cb020101b604c82cd027a18342c98239084a0b5c25b811b1a6621ac67d81d1021604cc078809d006e44fc223806d09c63a9a036c11b0c660cac03686530e2e125428284928473026409e85930c1a0b344358a9105ae33ec15684bb202e0b3454884ab097608e42db83410ad64392156cac1047216dc1ea413d823204f4679810084c3201435b8389145e3f445178b611e5d08e64268cad05b2167c8af409d8c1a180c2fe851b0139081e13088ac821734cc2c984d500aa463204ec63316a2027401b410198e6276a078c633089502668b5809901c70b3454882d681330b340718433065633cc1e6809902020d8443380f0813327c404c8fc681c7038c1e68de10201038e16680e3023604040858cf3015202dc05c89fa8217339427f84fd13f504066798fc881fb0a1408040e399e60b341e680e31f9203f41988269015103f61b083ba81c70f3430682cd09be03f42c58a7101c609a410582ad0472194c2fe83070216081a156c3690d22366c69840e394e2162c26f832f07fe08e418c80e3055a143c6468cbb10f10c6618c850a87ff478c2c584df15d2101a07eccf3059a0cac1878a7113da266c2be83ff1b5216f43fd857f01f90ffe1668330879b0f3408c813c879b046467989da868312ec45684ab023e0d02054c0a912510d0642685b71f3d02a64d5811f115a02a41e6890e84270ffc184406d823e084c63f84a111ca166c0364225859a0a5208cc3d3023107e60cd850a83e719ec7e441af8b6e213484f4119844a046416682d708b206bc1a08cfb0af207cc0fc8a59155e24fc5668aa30a2a089c36e86db0d5a17b459d8589068a0f04538877315710d0611282d708b20b3467d81af0232089452c81c105ae0b345518341127d06be22c822505ae0464166845f19f6070c0fc892913d225c4104822704ee1b6c8fc81ae88bf116411282d7059a33ec11282d702320b340e1892913d225c41a0c3410661116608c82251f91107633089308583107449f4235838208d2112c62d195505460058151044a3da2099c30f02660b02229c1c10386244a225c2852359111625a914088670c3c195411b894e405c08d44318c46158c6458add0a99107621a849911d510468199035072a35da0dbc1b71e35101e2c680c51b1e1f5a1a0c2510da504661a0811884c70824131922e87a70b343b143cf8942197c47241018892040216cc2d912790b1613e802b01760c54162435f818616fa182c1a5206107f605084e915e20f3c0bb41a586860d7c0fe81651fd232140928195804617041c3861106360f842c68bcb0fee0f4c0a483c7060e0c140ca81a51e8610c2200c0a10b2a2054012910287ff357418f43cf81e6463a1dcd18f080d0ede2fa8b4e86bf07f431b82e9164d08160cb8c8483fb197420e90310ad607f4102428b86be0ee2102c205005e0a2c7f4437789c219d2145c0230c2216345e587f70516024450183b302c50a2e8ee8162840b00bc1e7860f1fde197431b83ff0b2a2b0425b8411080209d41bb861b0c1e165456084e50a2a09941db91f310f61bb429c8597040a0a2c1a2877e8803183c2ca8ac1004e12dc5728a1108022c3a208c0270c6e281c5528ac50803051c1748cd887ff0ffc7f7865d244a29845fe8ae487ff00bc7f7865d0c6e296c452858d154a082447686d31b0a210a1e7c3cf113a3fbc32e922516010f3e44e8fef0cba0f3c9128a10879f19744af82750c3614548f584450dda1b9c31f84530a6d0eee25d8856877317c43ee43b78b2a075e13281d686ef198c31b8b23244a22f20c3c4ed030d046632e811886df0d3422f435d828e484a1abc1c1045900be818802f024a0d068e4916a85a726944d9834713250b1e65f8724805f04940178b28857307140dc402f805e0494159c2cd19f500be09283250c6e00ba158c47118a2485423742a389b2134a144c2cf1a0d0a0e13e8b7a80db009c0364191849e0642139c0d90801098e0e28c2084c31974250425389be10fc37c82730dc20a0a092c12503fb19ec7f441d790ba165c67c410d806604343f841bba2a60cb20afca71037504960af91c903ae) (ReplayFast.packedGroup 6 0x90e00282c90109077e1f083f303bd07c6064888103e21a1483185a5054104ae0c0884908fe04ac35d4241910203243a4412ba33207ac1bf8013025507c606c803b11021a0434291e50b4a024c599848d07c2117a01fc0d90e721a0c01f900482fb00140be824120ce1ca482b41e18b1636342118c65236906a64d289ab0ac2269a0ccc5610d8d04ee6d389be81f7033c375809281bb0fa40f840c7800a1cec65d90591fb63d8c074816702fe01f491c906301ba0e1c82f906520b6026406c8061018e3be402680fb026e066482b8c5f0eee4144822924503ee13a428540fb870e059c23c805f0e3a47342d28739024e2cd206ec075000b00140f08ef881b73cec04940c787d23cec38440478306060482b80fb1f6500167fa80051c7600ec06d840720be08fc34086850d0e47942d285c5091a3f6c0239059018e0f841f281a8818f101c82f80c7016e157404984291ec6102c1ef4047800a38ec01d8407047e1a1c2e2868123ca417c06d80b707d21c2409e855d0865001682d80dd1df204ec83080db20be011c82c800507c20f948f8905c800b417c2068ff501ba3be409d906101b6101c05b8cfd0e721cdc8e68ca123ca15747b18243000a0dfc23c847f07a9090e06e8ef91fea15747b180c7016e024c139816502d212f44018fda808f3fd406e8ef9080e417c06383e9008e33f439c8737239a1c448f291d714721c8c0498fb308a23d8c0b28cde8277036c82f80c720b6078477c824301c241447fa846120b20fa402390650b9a04ec39c8737239a32848f2805f04e611e42ce44619976090a22cc47900bd090e06d905b03c23fd477c8e3b20be103420380c708b21afc39c824320b210a424683e107ca117e7ed81a983524172139c0c7016e157404988890865090e20683e90851078606e80df1c7641440fd906483bf092482e40dba0c6416c0ef8ef91fea078482f840f080e090c71d80e120a2036c39c8737239a32848f2827320ba0ce41f291d5101e0f2c2418fdb097a212c7d94273a0be09cc414900484e70f841f487a506764162121c18520be103c20380c70172116439c875f085210bc1f083e507d2417482c8cb3097a13c20f0d05f081e101c0639067048641440708e3b03c241741f2845f08510786833824320a2038471d8ff500c2101c82f827303c21b2422fc4590e71078612190511fea06140708e3b20be103c20380c70172168c2d381e120b2116439c875f085213cc1f084bd196511662038683110109ce7fa906700f6417c20382730897170c832424380f6018482f84070486172c1398ff4888f1e9483341df81be03740ef40db880e417c06d9064874f0e9c83244339ec60f7e1ef905c883305b48c08760880f0e1c82f8c1b20b60e248bd905887ff0eb483243df82ca05a47ed80f311cd0f565478fb287a70dec0e743c988020f221e6cca9194e194a1e4c0a10b2a13843ed81fd14350eee7b08ded03b63d921d2c5930c1a02840a285fd004a12021baccd3228d0db629783698ce6178a1a0c2dd19f50c66032895106320b44011897a865f2c6c4c6431d956606fc53a4319859e24e217dc46b231d0bc632f894082a305443d842a980fe1cca00cc7290106006200ac021006a055c15481cf05e200541ba42f1804200cc01a8b751aad0aa60108157006a0aa44cc85fd0bea073c3ef83d50aaa2efa154c02102ae17d4154832122722f82154c02102ae00d40e7830b05520cbc18c42a98042055c01a831d039e0c2c2fe85f524f21d4410d819f061a0c9c17d82f10ab2151413282a9041229ba197c5fd0bea071c2ac431d8042055c0b1431995aa072459e4157994a01c405c915302ad0c46188802312660c56167806512950c46032882c822b183408a425785be00b20a1c257037e050a183c05912590b96172862d05d90b664f8830312e10b0e1f1874d066e282212ec06504ba2b8a14dc17b02ee03cc8fd429394aa2a9c0df8a6884e329dc0df8ab68237183408d4261838a09dc1048b3b1e4e1d9c3b891f90d320c74179424d8966093211cc929041225c2119c5650a2615420f0c3e921fe1b5209ec40b07c61b4209dc3890a3d04ce0f591990906106436086de823304e409d801d0f71045e4e5865f138d044e05b8270805b008c175802d0c52044c2fe8313001217242ac842124124aaa089c02d149e0a6401182eb005a0a4c0998c8d0226045c3088629027a07843048a89039604620f0c6110c0632ba09ec0230ab2206409e8152826700b40f081330e0a323408c4133826637a20f0c02305d60f6c016c023005a18041198313033e0784193413d816643642428270823303bc08c410187560e4c737402d805a008c1758101191a45ec25a82c28203008c175802d096a08e2016c02d027a046401681010c221fdc6da42398d66046209ec20b1dfa01d208cc023080900b601681010232008c175907922f604f427d86110ca613ec033837107f605ea09ec6110526045c09e874a823300b405f80ef20f102fe646814900ea046414c80b709ba02fa09ec63d0d6500b60809079027a45ec011823904c20dc401681d302a6205413642618046019c1754239a2f6088638286b2827b088401182390536052403a9151016e0074188815b027a130c13083c8827b0bec09e429ba0f2008c18981e3074908e6646882103a603bc14d42218046))))) (q (q (q (ReplayFast.packedGroup 6 0xf8c82f404d8026417419b82431ec6012c1a7870d0e261a7c11e83cb021212f40b28167191e3f6a023c3e70e290046009905d0102005c830803d20ae060c12780411c76090c7b18011006e3be406583e7247648b2008c01720c200f482b80110087036482f4011802641740408183049e010471d833704863d8c22b804b23a248b43d686a50e2230bc35d834f07c20f9c77c804d0f26428c0b2821d01ae1bc4828801103ee0844822404180b60e8c06891a5008100f600b906120c6004c82e82431ec6001482f80cf01b23be4041872920ce010c71d803d027a0ea411f872b20b219fc34385cb00aa19bc2e2905103be029c0fb821d208a40140d682108087005c830905f000a418c0678ef901061ca4833803720b6004c82e833920ca170c58f91cd0e721e9a01bc3871949005e00b905b006e024c82c4037802e416c65d89fd1c75005e1218f6320c6022471d803d01a201ac34385c50cfe01cc0f5868300ee004c82e905b08260184040905f019e3be402a80171f66039c0c081290d4e02640cb819d1fb6415c180814c802f418c03b80cf1df20154041905f0086017c4c7905b00264174209833904863d8c0448e3b007a0344035867f23320e0431186870b8a1a0c0308497010200146968d2f033602640bf804703063f6c82b80f9162e1ca415f9067067a151c01b81ab002e03ac076868b08750266041801320ba104c19c91990702018404080050d4e05f406290510846419c15485a3208a0264215408980ee010c1ef4085994a38ea03bd0590086004c82e905b0826090c7b1905f01b20f8c09e84291c761cdc8f2855d194a3be202fd05b002641741218f6308f2122c8ea80891f65010e1218f63007e416402583870026417482d8339082612e482f80d907c610a439c91cd0e22419436a83510a7e14940cc8773035100fe1d980848027090c7b18ff5007e004c77c403f807e0fdc1fa8d2d1a5e194a01fcff500ee41641218f63000a417c06c80430186102420f842120b6418c02f9067071206140d1816502ce1e4c0528fdb1c76007435c8797007e057433f86c9097a1d6c2cf84f28113445c3b0404381aa010c12180891c761e4c282817509963a4a044d05f00ee416435c86850b4a03547fa80d90112001415080c481ab3fd482f80d900ee4164831818500be068c0d381650f2638ec1d0803f024d017e82d86bb01aa01dc82c86bf0d061ae471d91cd20c63fd4021824300be0dfc09980c7818e3eca06ac07701ba4162056c793198e428a04cc3e103ed024e1c6906480ef090c7b1807701b63be203bc04300aa00141f980a516a60cec69784e30b564512021c0fb1df2010c026809320c641841218f63000a416c23d8077014a0f841f9905f20b2017c91b872280ef024c831906120b611ec04c82431ec601dc7ed80e901f63be40b283d520b20de41f9814f097a419446985430aae270a021c09320c60f04021905e8127024c07d8ef904863d8c83083f320b2115c025905f073a0f8403b8fdb01d2401405686f10d5216c4832852706a502b61218f6302ce3fd2049c2431ec647c482c841f00ee3f6c07d8ef920c2024c010804d07ae38ec25e83a3111e3fd2049d1f120b203ec77c8005014a05947fa82431ec6418403b8fdb01d205fc409905e80ef01dc831809302ca1b9401983908127417c83080fb1df201dc831841f099632d482c82431ec6115c02580931f6628647fa409380ee418c265884a80ef417c07d8ef920c20f041218f6301263fd40c280ad01b2068c35f86c5238a171423e8fb30326035482c83f3074e1b2403b83d881ab03640c281a30d8a171404483c1000a0e7436480770189024e07d8ef90782417c0219061081e05943c983e107e641641ce80d508521ce48e6809281ab417c06c8ff4808738ec06a8042815b090c7b183330676416482d8457071611ec05640fb84863d8c06dc0131fe9033e1218f63002705b40094043a0c241741218f631c7600f482f83a9081e01ac395867f233201dc0219059012721dc82d4077a0ba10841394043a0c2417c71d83a9081e090c7b1803d00d61a1c2e2842907c232cc25e8e3b20c2417c1d482431ec600f4035867f0eb6103c395905b08f6197c277401380860f8482d801301f6418403b833b012611ec71090628127417c03b80130676010c1f090650126170c2234093a0be416c20680fb20c20e9c067842f0e721aac31c84a48087417c82d840d01f641841d380cf04863d8c02180da80ef03ec830801320be090c7b18043000a41741f281071c76024c1c380768127090c7b1804320be41741f280cf01261a4c2e28248820f0ea412040fb81f638ec60d8ff520be07c400940fb9976004e82f9059002603761c4905a8027417c82c87090d1a1a948e682431ec6010c009845501ba041c82d87090d1a1c448e6868907d201ec03080fb066a017c36a8351002e188c0de855f04f22b5a06ec2431ec6039c0748fb31fb645e422c905a80271c2434686a5019e010c06e8013021103ee20683e9071203ea1bcc40707e600143d582430f9201541f9833b06f234b4697800507e62d4c2c980b50f55101e1f9805506762c521efc00500ed035e06b86b087ab21dc35186f086ff11e424191791f650a861218f630336065c7d98ff51fb6059c424413d8d72358c09e4041808208fa139c44b20cd) (ReplayFast.packedGroup 6 0x1914880848f227218a44af89511296125c4a785f70c26255c1be803f224a197c3a1895b0c82195c8b689550ac6144c1d881e50aa100fe1a2834b068e2554924894c8063011c01f82cd0062243c59b8645091e44e43148911120623f44808909009a241c218890a809b00fc0238031121e0b3489c804d00ba18a4488865f08062432026c03f00620b34023890f0c8a23f489c862912122cdc48185f7091e240448888ff1c261d0c32f863f121a23448b6890680630b340268059166e191424791390c5217dc018898b134e26b44d0899f00be197c8b689a880bf26942b187c08063016416691390bea138437b8059059a44e42fb9101092e18a42478b37007e017c018827500c2100c49389b9138e226c0e28cf113b1018602c805f007e00c4166848f023e44e43148645166e3484030865f13c901865e4831106fa159c0828f8e8063251401882f080bf016416691390c52191401f80230806261202cc04d008e0b344d584e10086016414a86010cbe156c4f6404d809a017c02382cd04ba33ec4f6865f00b1017e02683e1059a1914247805d06e2017c67d84050b1e0b3432285db041603ba02fc04d00ba0b3489c8629091e191459b83e10622045c1b8805f13c2276425f837d0ae2432202fc3e1084e34d465f85712199017616691390bee46a2026c047059a01344948b370c8a123c89c86291256247c48c891d0bee249470987430cbe18fc49388d122da248a026c08f00b2197c02e80590cc2197c1f08047007e0b34167805f04ba250c112827f009a01845d6833080c33bd40f38ee680bf0f8401f8065059a2cdc32291390c520c640308023130220b402f898480c30f8449e89331282017e1be856d02463c4a02ec2cd059e070402e91390bee492c49d916d1281017602382cd04ba250c3f48023052a276c302827f050215ea02cc04705a20b3c4f882cd0c8a25140118988809f22b4662404d80ca073a023c065068500fe023803f04b900460328010808f01941668b2680870194192903b12850106652829a807f019457782cd065600fc322806503c620b436c8101217a0e6c739403f859a191464682cd0c8a2ef201bc945053a1f8401b85f5125e356c89c830304161d440cf40378c161fda018c065125a01640328031064a250a018c4e100ca0b3463282b3006224ec0f0850a806324b449e81d508a635d200bc27d053100466d58306800f001c33180108027248c0df893a8023001c5c882ed05ae004411a902c802315bc003c26d04b202ec16b9088800b31bc058836100f200c40028087010631a400d8083010e2e840d98826800b00140098367076602c4306801105d2005c3ff80068023052400982a501c20b6c1ac836101720f641d9803100f202c43c68d43002209648e48283053247f41ad4011909a278c0d78f0b213a426c1f2801080270014058860d096237a430185fd0c0a17dc28e8013221e0bac02782c9022a04c451487070595004e26a865109520d8466790a3016201e46f484b10a3a00140188013220e0b2400e87c705d205ec456826f065a086c187815102b616dc4268d4913fd004e28e851b00f202dc05c80e104320f6419680ff21460a6c08f88ad052e054453a4005806202c400280370962333c302829505ae004c01e82d6806f00140588036807b09bc198403784ba0a94009c0e1066100160028013096237a428e81d0802700141b383b30ffe14d4695837b013a074a002c14900620d8403c80b1184a00140099107054a135432884a9009e1f1c3cc88ad1eaa07747bd401393c602e42dc8012806337641b3910701c22a0200bc02b00621132009c00523b22f12008c56917bd001e26a853506ce0a940598958800b3fd40028007030a417c06780d91df200dc82c801107c21eac0b281a3002e1afa008c0cf1df20044009805b0109004e003905f01b2004c82e8415030a020401e81b10cf21aec177403d807a3ecc01f80178022033c77c905b002e329460d40178026417419c8683239a417c06c82431ec621cc00b88231c7500fe0678ef9006e416402a8083000e417c06c818509d6004c82e82431ec6001435f87390346069c884816502ce095405183f91fb6414411780f9191e043c66084cc807b001c82f80d9030a00fc01e91c50d7e0bba01ec2431ec6039c01e8006807f090c7b180e7000e417c06c801320ba10542168739238a00f636f905a806f00440678ef920be004c82e813d0109004682d8387019e3be4003905f01b20614009905d000a0ce401b9059007e418423d88730e3a47342d28010806f004c82e8339000e417c06c841507c604f42148e3b0e72005c8e6887280231ce400881a2802f001c121847b06fe120c0639060800f004c82e80070816417a003c01720c2001c1ff8e3b019e00dc77c400784863d8c831800720ce001401e90570086011c020824700c6065c7ed816703363ecc00b90610256416a023c06120b50106831800720ce108c01e905704863d8c00280cf1df2020c02081671fb6065c06240418306004c82e80812305001e00380cf1df1001e00b9061000e0ffc01b8e3a800f001c82c803d20ae093c82d806120be060c009905d0102001406c8f3923061714008c16503be1eaa003c03d20ae093c0c1801720c2004c82e808104863d8c22b80411c76004402e80071f66011c77c8037009a)) (q (ReplayFast.packedGroup 6 0x1440e1896515c214c43b889670d36109414482e1128d028e04e89691a323eb401b805100b62cdc0e189650af214c44b3405180a225a404ec00b12de197c4b9405180a202564b8865d12e5014601b89730cc2258425a844507b6251c4b585130512070c2b28c448023016c0088b37123e0144492856306fa070c81e4051802200c4143805b0c523b6c48e834b08a615e441c891480230a1c02882cd19f60042028c60b013a137c25a8051198e17fc237917b03860c22028c4df0a4a014425a8287012902763058525050e027466384e30146029605083d1106205ea051c52500b632fc1b88cff0645027602d85790386027413b8a4b136e070c1a58838813b259447c834b01330414042c1c3052214b41b486ee80b7265c83c80850b2e016c2c785d280b7016c48c80851b6e07044ce85a9132a18a4202802319e600dc4a582751ab21bfc1078962810b267411b89631b6e182c04c858f096e002c4c98023006e070c18a827715a63c9c1e08085068a1dca04cc00b1326145448c8405004600dc18a8c9b12c5025608582b080c7018c632404980620122049c64706e9023e16a8142805700ac086408d8a420732035c33f0661018e16f8fad166e00b2030c647002a464202dc00b1325015621e85b3094e21c47f9911d0921014e2bc85308097071428a8277041247043d08f270dda1b9c025814b0cd247e42c382270b0a162438580cd02d60f9c127841703124782024c277038a470437686e70cd247e43f7865522fd01162ca884700a608ea01dcd7108b900e6148828f00ca09d44ae4037a47a251401c889d128600dc4968cf3083900e60248937128a24d4451800b1276011449e803b127200e402a8933097219ec80b801312260efc47a8565037101564638ce111a1012602a893514e2012202ac89d1286014625a8856809324cc4a283e10016137c49d8045113a24f44a1861d0a2623442b181350ece24e401c85e906fa11142a881c91259011644e894307b6011425a8936808b24ec44e894307b618a42578d5b127224cc2bc82c0807724ec44e8943016224cc46887670bd2158c2578661126245044968cd1127d00e620e8944801718342c584b722da018c6ec8d9f00c22cdc028803b0c1a17f430285f70a36147428c91270eda44e48db912100aa095c02d8039026e45e48b481392366086c15b835f00921adc035808d0016378c7ac8f2b1efa3dac46b8044811b0cbc2b684a280d716045c7806a80930124035832f09460df409d406b801637b47a58f611e663e0405e8f6e809301242a284a3012602646ed40498e3e01242518a2707363772024c5410d963d9c1cd832e8073016c6ec8061224e018c30685fd0c0a00ec2fb876d00aa00e428d91b70a322cdc28e805100d60124046808f012637ac6ea8483013a151404a409d98062fec1e28bd08133077404ac1d11bb9024e0fa81e903a23d3a047cde3010a0eac7c5408d80c601ac0288061166e147428c8dd9007617dc28d9127236e18342fe86050eda00e402a805b009204ec042808d011e0df44ef89cf078a269a047cdcb1c2a37d4714816d03021a3c10e822304323942046c39b03ea07a40e89006810b26444cb83c51315012609d891b1e3e012406880c91dc90126024904103b607448404049831e021424180e71e263fec81e816d03461a3c35f86a5009102167d881db03a23ee202dc061166e00ec2fb913904ae376489380630c1a17f4302876d00aa448428d91b70a3214746cf805100d617043ca805b011a3e5486e8ffd21a23c547e0818f0109016e02a8795166e04dc8bc9169027246cc15d82b706be152c2518f931bca3dfc7cb805b0321023604681e903ea0744804408d8f2a385c7478de51d0a37346fb8185010b120c20c407792f219844de406180a200ec0318077011a1e2c077806300ee01ac642808d010a018428584df115a143424b8031068a024c0478ab317ae2f343f1887c812722b449f8c1917de1f8c5b4408f878a2b0c5f2841b16b1023603180610b16174c0358c8500ee142c26f850d092e165c01d8031115a266c4f489ab13aa243c4a189bb227a0d1c3a184c10a91022628489c8810b292451e83c5146101e643689e880ef018c03c406180c200ec039c0232061018601d80230911014601d806b00c6162c29a8dd90a3601446cb83728077018c0358a81006201846428a710a1a12e401d8bad00f201cc02f8f0e80e7018c035850d097201e42568dc08077099c03c8365023e08742e088ad1ef23ddc7bd840f0036235400e8033014a441c1ee804f1bbe3dd401d83e501290186035858b0a1a12b425c85d30b2e018c039867b05da03d48d48511248601845d340738b162a042e9826b00c601e4031806b070e29c45408c850062162c2868497097212b403b87bb0ba20b741e98269175a0a641648c3f00e637040b98f1880e701cc0b9890f1fe205a47ff4077975a14942e0811f1b16081c005807900e63d247cc8f9301960f945598a75063a28c45e6808d058622aa039ca2504b6023c5e9406b9b1a01ac5058de106bd01ae6f084fd0281018e672858b1b1a108c69585be80c32e7c5c48b7d030e2de202fc9ab2422243a02ec60d108901664768a87037e2b1a009c4530025013633089dc808f187c21a882a807f008c26f84b322922e12018c065059a011c018895d166e) (ReplayFast.packedGroup 6 0x1c3c74b81c31ddd00a64d589d500f22a848ce402793d2276c28a84e3001a26ac3cc8175011604fc013803913760d3402489d500f200a2024c05113e20124025c4f7190901264dd8025006e09dc27189c9086a187c567853a8073138c0ba813f0f32022c00689ab209a01ec4e48039100e3f2201cc9e91356275403c843907de22bc8784029869a29046de402789c605d409f89e913b600344d58025006e24a41318050801b00a4921898713d2009401b87e5001a009c494807d13b601b401280372486261c0068027125227a405d803900a208e437686e704ee052c8fc822718920bca013c4e1108e16541d280a107922bc4132820b17da05643bd83b8801b0144006892913e2009c4ed800b1f8d009e4f48025009200da006c04b09c2009401b8595001a047c0138647096e16ac02e4027921e009401b89d5028e009c2d5865300bb276c0e18c94804f009c648400d8b2a012c487828b0dc6434c01389d5028e32440d0805d0019012e48789e9004a00dc3f28103115a34c412689db00a2012c49485950be21b8c869836b13aa00341ae407b868a0d2423b899a809700a4025406d80a2012e018804a80ab15946a3402593e248fc01289ab00fa276c0f9892900da01ec0e089bb00be27a449482391db22d5a012c9f11f8e008c02889f1179627541b089db0102015401289bb086e27a48e485150472257431086af1f9502060118bcb13aa243c04880810e4e26ec21b8051028e0b6417a84eb095a35ea048cbcb13aa0144487814713e227246e0912d0eb21a7453e8081a392257203fcfc913e2198433d898680fb002c7e44025814218443fb8025012101ee0118929135607044f4806d09c626ec5ab876f0ce63f4c4e48acf1a8901b64f886610a2e261a02ac9f1102e48fa01fc3fb182a05ec07982fa805300a4332802900fe01b4014856b007e015432e88de807f01fc014803f00f600fc014865d239201f40e1884080ff002c03f407d80fe002c03e407f8052197433188e880fb01b4014407b834a01b632e88cc80ab2e945418810807f00a432e887e805300fc01487be807f19843f64029807e003c25c84b5004601b42718041010201fc02a8029061a0f0c68f809280db00fc00784b9004601b401b800f0972008c24b860b07da12dc3d987410fa101b601f800f096a1f2a02ac3ed21ed00fe06b88c90c1a01ec03e8081096e230406c869500da131c26288a7087213ac26f803f11660edc02a40d981ae232400588e311b6020403f878301c1035e46d88110f0a1a7406b886280f7194432488db010201ec03f88ef01b223242d5800b104a238c40f8a1481b323bc46d88110f0a1a6406c88250b1e037206cc07b00fe0d5a06bc07d00fe171c17b883d04f64724427406d81ae202403e808100f619b434a816f0f5e20f403688c081af236c06c883d01ae232440887850d3a171c43140d78016035c47140d981b60364271808100f6184440b840111de229c44f88db01ce1cbc1f7834d190a23240ce85ab057a451c01440db91de037446d882501b620f430888ef102e229c073876702ca002c4648c8503822d5c0ca889e81cf01f4040807f0e9e17b43d78a151022230447188c90b1612da06dc07b00fe06fc06d86db0459036e06d88c90016238c040807f0bda038650a88ee81b701ec03f883a81b30cb412880d9104a236c47780db1192002c06ec65f11c5036e03d807f0382204450e822881b30cac06c883d05ba213c40b88a711de020403d807f116e1004471889f11b628543fa87830fb219c48e583ef069a232206cc863065a094403d807f0b8e1c040a580d90456209206cc5c70e0219a403f88ef010222dc4718a1511b5035e32f88ee819f15ac032863b1a06177462240c5806e4864028407196fe0cc2037c4111aee0e84037405d89ca33b2006cca5076a01c2002c4ad246204c42248c11001a03f4013800515590036098863323be12b409880330c66003410b91de801b00748a88449050a18cc032860d018a03c4190805d001903160988633018a25d48ef40c585be002c07b400f818a003c8bd86b300b5003e062800f08f2016c0da850f00ea135c50b40c58a1e19445329141001e11e488083bd0232052403482e309be138c08f84d71f5a215c166850d1f1a0a94883802120f6033c08f8037018a070c64c829681ab07748fb40cf992e23dc2518c9903920342066c83900a1032e08f80c982920a6a033c1611d7d003e1ed80cf019a032c0648067202e440417182cd2282003a068c5650401003e1c380371206270c4d089c1001e159443a82b9123d033e00580c9022d03368dc80668197019c0a483bc801f270c4e08565006e25444e189c1001e271a064c0b100cd031e0e181bf14e5031601b81c31349019e3e69101059a0b8c01b914112a2019c5af86ed0cae270c4c7856d139633444e24067a202405c481810305c600dc0828067135d030e0e1834d051a1bb4377863f06d902f667f86510589003e0e482750c4a144c0e1882f0ece1dc437985e90d2e0a9c155854f046607fc0c6824f0b42097c00740b3861619f40ab4015802a455a051d1c9157d027632e815f15f902560d286bc80a3025402889610cc225ca028c09d12d225cc32f896f014625ac02884b91f9a19ec1de8947006224540348ed080a302744b480a312d6159402d8023006e))) (q (q (ReplayFast.packedGroup 6 0x1c0068033006e2e2c00784af096a008402d849700722c0c51a8be317fe09d4018800b0a920d2c5fc40399716003c0108497007224144a989d304ea002c44d89cd038a004201cc00f096a26c2019c04f0a5201240278fad0086275c01c805700a6013c024803100662bb45c18a670392034403484b90779015e782804e80a7013c02484b9001e2e1c027804909721ad41338c5c809f001c00640498046011602289d68087001c4eb800b1f7e010c00588bb170d010e0058023170d00e63308b80800f19744eb40018002040c01c860b0c1e1844456800702921e62000c0070c9e183c30880cb0c9a0004021823b00721834305861100c100e630786110072197402484a08073193c3268049007215ac1e640498c1e001c32786110191010e0a480068073183c308811e800f001c6358039000e07b46914039800e00046b040078002001c62981f51a1d001e0fd81ef1895000600080070c1a182c308820b18d615cc2b587210176312a000c00700b60004305860f007236841cc8bb48073183c003805b0002182c1d6839b09763672003c0530c1618440218039000e014c305861100860e1c17682e9065215ac00c8d050f361e7c37486cf0092015c06240498c1618441748001056e04dc69d801d223e348c0ed8c6a800f183c029860b0c220e1c327864d000e012417483290ad60064682879f0d9e013c08f83cd03f2015e305861105d20a7402182510bd617cc66482cb01ca071c101404f8c16184417480190f3e1b3c3cd86e90ad6341414e80070652010c128864f0bd617cc307804f1d4e064c66482cb038e03140728202809f182c308856b000e010c306812502aa233c02740498c16184402180398ad635e2000c06f000217ac02e85ef0ab1000601c81c7053a000418d847904a2182c02b8329056e01246c48d051992060c006812d003247143cf86bf0d9e083410140498c16012202bc60b009235e201cc00100ae183401c805280af182c30882e90c1a1844390860b00ad000600080590e42193402e85ef178e04bc7004059800e184430582e705ae1834689829314a60c5c02c82ff1acd001e62b81128003017c032805d0c1a182c3088007178e340410e806d00ca14fc23c860b0c1e18441c382ed0dae1e0467a8d731ada10343c38001070635ac65c8719026247948c7879d0e5901b62b9924080bb0174306860b14ba01b402e860b0b6e21346dd406f8c161844021406d80ba15ac2db8dbb16921834308806d0b5216646158ad1060a00643cd876900a901b630588bc80c302ec64a405f8e42183430880130ec90176305800d0ad6348c390860d0c2200aa02bcd13005602ea029c60b0019013e0098d2280970c843a88060808b19844be402b8cba016200cd0311fd219ec005802b0ad6019432e8045094e12b4004812500b2313c0258c8509ee13f427f8385112a2e642ea809b0031012e08f84a11ec1011642b9017005d00ae04e804500ca15ac015865d0c7618641a08abf0386033a022c0650ad600ac32e809d0c76186453f80a3038a033a015c00b0d79002600480231e0a308a004c02b001203ba015c76305be008c025401b991a0302004c05305be45ec13e8611009e18c4046800902c60cf400d82990046015c0e58111010e020c86c81b30f6d006e308833d0046472c887874b1b26044400bc5950e690026027805305be45ec011801b002e472c887822105be008c887805723960234318827d0c2222fc01588190e360dc45ba9195001246ac02240178036013c318805305be45ec13e80230c22005c45f8e5f221e072c40c833b067a465400491ab0425005e2b5804f0c62014c16f917b0046005c02e857304da09646958519063e1644156405d809e45ec6f08220809f09f402e804f08d60a62027c05d00a60b7c8bd827d009e058c14c82df097618cc13e86110e96046c3d4405da2f61aca029d17b00ca336a027c56b0ada278a025cc8d221d01262b5800c808f0d340e18031018617942f3852f19c20dba01cc1a5187900d60e18052806719844eb402984ea2f02012c0b91681008625c800e803f12d4007400d804a0034013802900f201fc494805f004222b408f80a9009e02e405580df190e007c7b88f5b0432087c7b6402180fa009400680270052137c010807f00be01e44d589e913b602ec28a8c791de2488c03d402187ba00d401980210882173a014c025006e41dc4f6800b13b6070c83b89ed0016276c0128037004e243c00689ab13d2353c12989ba804f01f400689ab13b600a4013834914e2266a013c029004e040c4ed9243130e00344d589e9004a00dc3f48039087e30dc3fe8047027e0144131892916fe01c419682cd05f1011e01c89f1005210fc271800d004a05dc15187dd00b63294037865f0176201c4f640398052138c00689ab13aa01e401c817701160fbc397904d0e9e27246e090e88073003403c89d50052009c4ed9243130e26ac4f48025027e05c401c87530eaa1ab43218669167630d41f585830176170c43a89ec8073003403c89d5135627a487884c5087213ac0444029804e040c4ed84e3001a26ac4f489bb069a00a40458177027e00e44ea919d226e36f201cc9db001a26ac4dd834d004a009c08189e90a2a00dc4f8805104ee011c02589c88053009c006802519ee339c4ed89ab13760d3408180370052) (ReplayFast.packedGroup 6 0xe402c801f000200c408f8006807b2bdc0238b1080730054198805f2296015c00f803900fa0dc4018803c80fb001402f83310072015c6d78059001e01f4090879880fb00141cb913880730014010803880bf001402b805f09d201f4771405f8062002c00f805706e20cc4105803c80b7016c7c780611f15016e02f805b1f3500e600284e900b201f401c8cea810700142c6807519d5020602c803680ff016400f8ec680f30eec006c0d500190126024806511ca002c64c4075800a003c25c800519e601fc10581bb00e901ae035807880ff021c0b1407d806233fc19040799cca01ac85680792155008e011831280d3016400e81e280b314a4002401d9e0a001200dcd81000900266a58005194a00240118313005a02fc646915100ea006c105862b003a02dc0ad82990c0e01a402c81e316b620dc479407b966e0012036d1010009017676d8004807f1bd401f403d80ba00f2035c06b00e60204734406b810639aa02ec05d1cc601f4853405d80b601ec732404f80620a4201ed0a91cd201fc855402b80560b4a003cf7b1ee602047bb400180ae00f433d803d0016000400f800700ba0dc40118013193201940159036807b007c0118001079d001e000801f000e013c0118207007a082c03a8331065a02dc89d4007800e015e0108004800f002c003864b0002007c011820700ae003c25780750b3a142a02bc023193201940b1404f8002007c08180210182081a01ec02311ca01240b1400189c6142c08187990002037c1968331000a0b848e340018206000403680050f32138c0108cff0062013c190803c809f0084271804f19fe3104394832905c218f4035815303aa015c30185c880db000400a826f0659013e00780048003040c3cc8c8500020cb4620804f012e31f2027c1030f3200542718175190a0004198832d009e0174053915305c20012027c649237e22a486f88350bad00062718175032e310459884230df6405c13480150f3201740008b5300da001201ec331009e037c118803c803f007c0024087864e02041e340858cc22792041c07d2161016e1c4805a81030e4c02d407f871e016a03ec39500b501ee1d0805a80f30eac02d40738736016a038c56d00b501962bc805a80c30e7c02d405f871a016a024c57d00b5001e3238006808300c4125403f806221ba017c031031500ae29282c6804b2aa45c68b2f04962e5a006cddb03d23d3a002c005001900660188051238200da002c00500163fa2002c0050d79005e6138a8716ba2e540478ac6800b00140328304800b0c14002802b002e00540174017967e00ac002856b002e09f414c8763005e12142c787cf197a058c0248aab0049005e0158005005e005c2c7863700be0bb419081490cfa447c11d4017824a001618280190f361ba40028d17000a070c182856b00321e6c3b48ba50cba2daa002c30500321e6c3be802b0c6e00fc039827d06ee00141aa80170f1236648ed8d26802f145414c87911b310016182803f00e60ddc01580190f361df43b4856b000a145461a83450f222edc00b821b0b2a46348e48bc701a5005e01f8305005615ac00c879b0ed2001461a83450ee6221c68a40058c6e00ac01f8005197a22f2002c03f00e6138401583770c6e0c1400b804100c2027c2ca80051a2a0ff2002c00700e600643cd873f068a001404e87c51aa9018601f802b00e60ddc31b8305002e01045db85952319010666e82dd1a4d005e00b802a800b001408e87f0807f0c1400c879f0056165449f889903ae22e2015c65d00562a4c81881a5239240c40d2802b0ad6019400c879b03b224fa015d031034a00643cd87690ad614945d291c9005500e6007805b0ca2192400f8039008203ba013c34700b500561b18027004200540188078804f009c2718cff00b6005400f8db4804f138c67f80230062009c01f82e9089e009c2718cff04ca08c40ac8060807f138c19883210462013a013c4e302ee081403d8071007e007c013407189c62fb40bb91471882328c2218c3700e22dfc19682b500d101ee00a84e319fe36d402d4079824a009a037c59509c2013a01ac06f006a002c4f740358972016c25789dd006a272a037c4b900b601bc1a389ac80df00c425c805b095e12d424b89ad139615f42138e13048a1d0c071864307e2022c03781030f321282037c085115627740df91cb125501b625c80ef00b5000600080ac80d3000410a4061800202d202fc001198d017600087f680b3000490d40578002487a029c0010289013e00086528097070c13840498c6e0b24092910e808b136c0034043836e016a01fc095206100e6000803f016900560008595028a0284467915d2319001e022801507c2013c00784970086008c003804900b6138c25784b5008200c44a98037136226fc13a86271c2610d43a3869b1afe24844e88d1d139a002c2d5804b00d500564d18039009e001c0218049002a003c257805900ae014a02cc00f096a138c01180a480af47bc573850280a70cb46588da90a05005600784b50046138c0208d3f074a01ac68d83291b52005201cc0430062013c003804909d23b8c67f832102c6014c2da80150ea200e4109405380160124021805b000e07542bc80b3181a2c2a024c04f19e60112021c04f1f4e001a016c009005900e61328846800f001c02240338696016a003c04f19e6)) (q (ReplayFast.packedGroup 5 0x414330804a80ab00dc02a803703861dc4027c69b009d00be2b28513005d01760039090804b001c02f80bd02c63a0c0298024801b0034003c05d14e2001a007c651001d00c60ea906e804f19842d48048802f00c400b4007804e001a000c0310001016e0188098805b00c441c4023803a008a00dc00b00f9005e0e280cc800f00c40368017003600b400384a1006e19840414007803601b400b802d023e01dc003402d89c601b403b8cff006201b403b806a804f01cc0168086804b00cc013805a8003000401240059f4e0012031c063000900460088004810f0004172408380022ee2040c00103c501fe00082fc80fb00044c240799ab6001203bc4b9000901d689a800480e718ac002406f8c520012033c001143d0186000897a80bf00044bc405b80022dda02cc00112ed015e000897e8097000447d40498002260a023c001131100f60008a20807700044c040398002252201ac001122d00ae0008a128053000453140219f5a001200fc0b10009005e25a8004802b0f6c00240138002005c4c480371256014413089ea801f3e8c002400d80ee000600280210002003433d804a801b000433d800500720034000859310d6016400f8013006a239408f82e11a56075403c400d800a003401a8039059a02040078497002a00a413a8549004e00cc5ec4029800a016400f8013006a00e447282e1007a020200ac00100ea01ba006c013006a2432000c013006a0004005800d00962434002803500720b841668081001e125c2a480af04ea06fc52f400d80b2007c00980350002002c472811f00b5000601a8081001a00040e18047037e009c5428083018d00060068059003e004c08f8001009201847ae400180b2007c009811f00023d82006c00500b200e400f8013023e0b8400782cd010200540148cbb02f200347b088f71932019c3da400d800a00e402c801f0026047c1708049039e0032014c059003e004c08f8f57009240da00ac005002600e417082cd0102003c24b805914a6011c5cd89f2802700140008029002a00840078039166e00d417082cd0102125c009895b124e27bc4e3827516be06fc31084350d3600ec29e8345004e00cc28889a924922762009c0050072138c0108cff002a000403a82e100b2007c0058ee306e2004c0158f57206e389c03f807303d2073c8034029800a005401c8075004200041708081003e012c0058ee30056253c4d989b700522472025c035003e26e201ac035003e2f22023c08100b2007c0254035800a003c03a808100b2197c01a806f0002197c49580050072197c00782cd0102125c0df82910dde19cc22d8435166e272a01cc0050042) (q (ReplayFast.packedGroup 4 0x74040800b0cc227742c680030046002400e819f1a4a0144488895f148e22344958147008a0a7a003c027005d0016042800500ba002c001801d004a198400a80190022001c01f4005810a01f4001801d0102002c00f8003004601c400280332175001603880030046007400281c900610016001801d12a9000e00d800300260874002807c8027000433080170066004a00bc0370052005400b806500820042014c6610001001e0038042804b001c03f401f800e0dc200cc0071601005e0038bf0802b001c5f34011800e2d32002c011006d000e0268001800e00dc02f8057038600040378075092e000c002803300ca016c01e804100550016003805f003e0184041843508b6013c3a34003800200840038057006e070c02f803300ca000c01680170051000e003805700ca005402981fd00060092000c057002a00640068057000a01940004019806a01dc42b4015802a0034010803a802b003400c8497002a00ea00cc01900ad00d6003805f0066003401b806700ca016a00cc059003214540244019800e017c03d806100ca2182006c00d003201f400589dc8033198400d8057001b003400c8037008e0ebc0284019809600dc0e180190cc21bb46c180348097012c02a810315e200dc0e185650032198437680590c7e0aba025c03700aa) (ReplayFast.packedGroup 2 0x3e80050006006c000400380060084042800d00fa0016001800f00f2176c2fd800523260a62002c00300ee0ef4001c00500fa000c00e800b0012004402b803b00a2011c0038038802301a40014005800a00260318002800b0014042807d0006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31670 : (runProg 6 (evenMask 217) (s31670,get4 s31670 0) p31670).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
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
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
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
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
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
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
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
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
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
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2886 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2887 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2898 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3918 := (m.poolC true [28] [2, 4] 0 1 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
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
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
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
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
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
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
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
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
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
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h12 h20 h64 h76 h80 h82 h84 h87 h93 h94 h99 h104 h112 h116 h117 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u48 := (R u112 Z2454 112)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s31670 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4100,(R Z7489 u82 82),(R u1 Z5 1)⟩,⟨(R u20 Z994 20),(R Z4936 u127 127),(R u20 Z994 20),(R u20 Z994 20)⟩,⟨(R Z1973 u104 104),(R Z5795 u127 127),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u121 Z2960 121),(R Z6764 u80 80),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4472,(R Z7630 u116 116),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u121 Z1271 121),(R Z5288 u117 117),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2200,Z6062,Z2200,Z2200⟩,⟨Z3352,Z6860,Z3352,Z3352⟩⟩,⟨⟨Z436,(R (R Z4741 u12 12) u76 76),Z436,Z436⟩,⟨Z1564,(R Z5472 u127 127),Z1564,Z1564⟩,⟨Z2440,(R (R Z6332 u80 80) u104 104),Z2440,Z2440⟩,⟨Z3594,Z6978,Z3594,Z3594⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4833 u12 12) u76 76),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1788,Z5626,Z1788,Z1788⟩,⟨Z2735,(R Z6576 u99 99),Z2735,Z2735⟩,⟨Z3806,(R Z7143 u116 116),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z4240 u117 117),(R Z7513 u82 82),(R u65 Z23 65)⟩,⟨Z1079,(R Z4987 u117 117),Z1079,Z1079⟩,⟨(R u71 Z2019 71),Z5854,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z3031 57),(R Z6795 u82 82),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z293,Z4548,Z7733,Z293⟩,⟨Z1347,(R Z5337 u93 93),Z1347,Z1347⟩,⟨(R Z2263 u48 48),Z6140,(R Z2263 u48 48),(R Z2263 u48 48)⟩,⟨Z3412,(R Z6886 u80 80),Z3412,Z3412⟩⟩,⟨⟨(R Z490 u76 76),(R (R Z4776 u12 12) u76 76),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R u64 Z1615 64),Z5506,(R u64 Z1615 64),(R u64 Z1615 64)⟩,⟨(R u121 Z2548 121),(R Z6392 u82 82),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3651,(R Z7054 u82 82),Z3651,Z3651⟩⟩,⟨⟨(R Z779 u12 12),(R (R Z4850 u12 12) u76 76),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1831,(R (R Z5649 u117 117) u127 127),Z1831,Z1831⟩,⟨Z2831,(R (R Z6646 u99 99) u116 116),Z2831,Z2831⟩,⟨Z3863,(R Z7170 u116 116),Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4311 u127 127),(R (R Z7564 u82 82) u116 116),(R u1 Z39 1)⟩,⟨(R u7 Z1137 7),(R Z5047 u117 117),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 Z2117 121),Z5956,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R Z3119 u116 116) u128 128),Z6812,(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨(R u71 Z329 71),Z4643,(R (R Z7789 u104 104) u116 116),(R u71 Z329 71)⟩,⟨Z1388,(R Z5393 u117 117),Z1388,Z1388⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z6208 u99 99),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3472,(R Z6918 u82 82),Z3472,Z3472⟩⟩,⟨⟨Z602,(R (R Z4796 u12 12) u76 76),Z602,Z602⟩,⟨(R u65 Z1703 65),(R (R Z5531 u93 93) u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2619,Z6452,Z2619,Z2619⟩,⟨Z3710,(R (R Z7075 u80 80) u99 99),Z3710,Z3710⟩⟩,⟨⟨(R u20 Z877 20),(R (R Z4870 u12 12) u76 76),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1871,(R Z5702 u117 117),Z1871,Z1871⟩,⟨Z2878,Z6714,Z2878,Z2878⟩,⟨(R (R Z4002 u12 12) u76 76),(R Z7281 u116 116),(R (R Z4002 u12 12) u76 76),(R (R Z4002 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4408 u93 93) u117 117),Z7593,(R u7 (R u1 Z101 1) 7)⟩,⟨Z1206,(R Z5221 u127 127),Z1206,Z1206⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z6004 u99 99),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u64 (R u62 Z3268 62) 64),(R Z6837 u116 116),(R u64 (R u62 Z3268 62) 64),(R u64 (R u62 Z3268 62) 64)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4720 u117 117) u127 127),(R (R Z7844 u104 104) u116 116),(R u71 Z366 71)⟩,⟨Z1427,(R (R Z5427 u93 93) u117 117),Z1427,Z1427⟩,⟨(R u126 (R u112 Z2388 112) 126),(R Z6268 u99 99),(R u126 (R u112 Z2388 112) 126),(R u126 (R u112 Z2388 112) 126)⟩,⟨Z3533,(R (R Z6941 u80 80) u104 104),Z3533,Z3533⟩⟩,⟨⟨(R Z650 u93 93),(R (R (R Z4813 u12 12) u76 76) u93 93),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨Z1750,(R Z5578 u93 93),Z1750,Z1750⟩,⟨Z2668,(R Z6526 u116 116),Z2668,Z2668⟩,⟨Z3754,(R (R Z7093 u82 82) u116 116),Z3754,Z3754⟩⟩,⟨⟨(R u20 Z976 20),(R (R Z4895 u12 12) u76 76),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z1924,(R Z5752 u127 127),Z1924,Z1924⟩,⟨(R u57 Z2941 57),Z6740,(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨(R (R Z4038 u12 12) u76 76),Z7326,(R (R Z4038 u12 12) u76 76),(R (R Z4038 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4115,(R Z7495 u82 82),(R u1 Z11 1)⟩,⟨Z1032,(R Z4952 u93 93),Z1032,Z1032⟩,⟨Z1977,Z5814,Z1977,Z1977⟩,⟨(R u121 Z2964 121),Z6771,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4503,Z7639,(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R Z1310 u30 30) u58 58),(R Z5303 u117 117),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨Z2221,Z6080,Z2221,Z2221⟩,⟨Z3372,(R Z6865 u99 99),Z3372,Z3372⟩⟩,⟨⟨(R Z462 u12 12),(R (R Z4746 u12 12) u76 76),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1577,(R Z5480 u127 127),Z1577,Z1577⟩,⟨(R (R u112 (R Z2503 u80 80) 112) u128 128),(R Z6348 u80 80),(R (R u112 (R Z2503 u80 80) 112) u128 128),(R (R u112 (R Z2503 u80 80) 112) u128 128)⟩,⟨Z3613,(R Z6990 u116 116),Z3613,Z3613⟩⟩,⟨⟨(R u7 Z719 7),(R (R (R Z4837 u12 12) u76 76) u127 127),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1819,Z5630,Z1819,Z1819⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z6594 u116 116),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3824,Z7148,Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4251 u127 127),(R (R Z7520 u82 82) u116 116),(R u65 Z27 65)⟩,⟨(R Z1099 u54 54),Z5000,(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨(R Z2052 u48 48),Z5860,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u121 Z3046 121),(R (R Z6799 u82 82) u99 99),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z297,Z4584,(R Z7743 u104 104),Z297⟩,⟨Z1364,Z5347,Z1364,Z1364⟩,⟨Z2270,(R Z6164 u116 116),Z2270,Z2270⟩,⟨Z3420,Z6890,Z3420,Z3420⟩⟩,⟨⟨(R Z514 u12 12),(R (R Z4782 u12 12) u76 76),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1637,(R Z5511 u93 93),Z1637,Z1637⟩,⟨(R (R Z2581 u54 54) u58 58),Z6404,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3663,Z7060,Z3663,Z3663⟩⟩,⟨⟨(R (R Z784 u12 12) u48 48),(R (R Z4856 u12 12) u76 76),(R (R Z784 u12 12) u48 48),(R (R Z784 u12 12) u48 48)⟩,⟨Z1836,Z5661,Z1836,Z1836⟩,⟨Z2836,Z6664,Z2836,Z2836⟩,⟨Z3875,Z7185,Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4340,Z7572,(R u1 Z43 1)⟩,⟨(R u7 Z1145 7),(R Z5052 u117 117),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2125 121),(R Z5972 u80 80),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u126 Z3197 126),Z6817,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u7 Z335 7),Z4687,(R (R Z7801 u99 99) u116 116),(R u7 Z335 7)⟩,⟨Z1392,(R Z5408 u117 117),Z1392,Z1392⟩,⟨Z2334,(R Z6226 u116 116),Z2334,Z2334⟩,⟨Z3503,Z6924,Z3503,Z3503⟩⟩,⟨⟨Z615,(R (R Z4800 u12 12) u76 76),Z615,Z615⟩,⟨Z1724,(R (R Z5541 u93 93) u127 127),Z1724,Z1724⟩,⟨Z2630,(R Z6468 u99 99),Z2630,Z2630⟩,⟨Z3722,(R Z7079 u80 80),Z3722,Z3722⟩⟩,⟨⟨(R u20 Z926 20),(R (R Z4874 u12 12) u76 76),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1888,(R Z5706 u127 127),Z1888,Z1888⟩,⟨(R u64 Z2887 64),Z6722,(R u64 Z2887 64),(R u64 Z2887 64)⟩,⟨(R (R Z4010 u12 12) u76 76),(R Z7298 u80 80),(R (R Z4010 u12 12) u76 76),(R (R Z4010 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨Z141,Z4422,(R Z7598 u99 99),Z141⟩,⟨Z1228,Z5241,Z1228,Z1228⟩,⟨Z2173,Z6020,Z2173,Z2173⟩,⟨Z3317,(R Z6843 u104 104),Z3317,Z3317⟩⟩,⟨⟨(R u1 Z392 1),(R Z4727 u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1444 u76 76) u84 84),Z5433,(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨(R u126 Z2394 126),(R Z6288 u116 116),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3564,(R Z6947 u82 82),Z3564,Z3564⟩⟩,⟨⟨Z654,(R (R (R Z4820 u12 12) u76 76) u93 93),Z654,Z654⟩,⟨Z1755,(R (R Z5582 u93 93) u117 117),Z1755,Z1755⟩,⟨(R u20 Z2673 20),Z6536,(R u20 Z2673 20),(R u20 Z2673 20)⟩,⟨Z3776,Z7107,Z3776,Z3776⟩⟩,⟨⟨(R u20 Z980 20),(R (R (R Z4899 u12 12) u76 76) u117 117),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z1937,Z5781,Z1937,Z1937⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6744,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨(R (R Z4044 u12 12) u76 76),(R Z7341 u116 116),(R (R Z4044 u12 12) u76 76),(R (R Z4044 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4197 u93 93),(R Z7500 u82 82),(R u1 Z15 1)⟩,⟨Z1046,(R Z4965 u127 127),Z1046,Z1046⟩,⟨(R u7 Z1987 7),Z5829,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6776,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z268,(R Z4510 u127 127),(R Z7676 u116 116),Z268⟩,⟨(R (R Z1314 u30 30) u58 58),(R Z5307 u117 117),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨Z2238,Z6108,Z2238,Z2238⟩,⟨Z3378,(R Z6874 u104 104),Z3378,Z3378⟩⟩,⟨⟨Z476,(R (R (R Z4750 u12 12) u76 76) u127 127),Z476,Z476⟩,⟨(R (R Z1600 u87 87) u93 93),Z5496,(R (R Z1600 u87 87) u93 93),(R (R Z1600 u87 87) u93 93)⟩,⟨Z2507,(R Z6360 u82 82),Z2507,Z2507⟩,⟨Z3635,(R Z6999 u116 116),Z3635,Z3635⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4841 u12 12) u76 76),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1823,Z5640,Z1823,Z1823⟩,⟨(R u126 Z2815 126),(R Z6604 u99 99),(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z3837,(R Z7158 u104 104),Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4272,(R (R Z7532 u82 82) u99 99),(R u65 Z31 65)⟩,⟨Z1118,Z5010,Z1118,Z1118⟩,⟨(R Z2056 u48 48),(R Z5864 u117 117),(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨(R u121 Z3059 121),(R Z6803 u82 82),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u7 Z317 7),Z4614,(R (R Z7761 u104 104) u116 116),(R u7 Z317 7)⟩,⟨Z1372,(R Z5362 u127 127),Z1372,Z1372⟩,⟨Z2276,(R Z6180 u82 82),Z2276,Z2276⟩,⟨Z3430,(R Z6894 u99 99),Z3430,Z3430⟩⟩,⟨⟨Z535,(R (R Z4786 u12 12) u76 76),Z535,Z535⟩,⟨(R (R (R Z1658 u80 80) u94 94) u128 128),(R (R Z5517 u93 93) u117 117),(R (R (R Z1658 u80 80) u94 94) u128 128),(R (R (R Z1658 u80 80) u94 94) u128 128)⟩,⟨(R (R Z2586 u54 54) u58 58),Z6416,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3675,Z7064,Z3675,Z3675⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4860 u12 12) u76 76),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1842,(R Z5686 u127 127),Z1842,Z1842⟩,⟨Z2849,(R (R Z6684 u104 104) u116 116),Z2849,Z2849⟩,⟨(R (R Z3974 u12 12) u76 76),(R (R Z7213 u82 82) u116 116),(R (R Z3974 u12 12) u76 76),(R (R Z3974 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4372 u93 93),Z7578,(R u65 Z65 65)⟩,⟨Z1182,(R Z5056 u127 127),Z1182,Z1182⟩,⟨Z2136,Z5984,Z2136,Z2136⟩,⟨(R u126 Z3207 126),(R Z6822 u99 99),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4696 u117 117),(R (R Z7821 u99 99) u116 116),(R u7 Z339 7)⟩,⟨(R u20 Z1399 20),(R Z5416 u127 127),(R u20 Z1399 20),(R u20 Z1399 20)⟩,⟨Z2345,(R Z6240 u82 82),Z2345,Z2345⟩,⟨Z3515,Z6928,Z3515,Z3515⟩⟩,⟨⟨Z623,(R (R Z4804 u12 12) u76 76),Z623,Z623⟩,⟨Z1735,(R (R Z5558 u93 93) u127 127),Z1735,Z1735⟩,⟨Z2637,(R Z6488 u116 116),Z2637,Z2637⟩,⟨Z3735,(R Z7083 u82 82),Z3735,Z3735⟩⟩,⟨⟨(R (R Z966 u84 84) u87 87),(R (R (R Z4879 u12 12) u76 76) u117 117),(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨Z1897,Z5720,Z1897,Z1897⟩,⟨Z2908,Z6728,Z2908,Z2908⟩,⟨(R (R Z4019 u12 12) u76 76),(R (R Z7302 u80 80) u104 104),(R (R Z4019 u12 12) u76 76),(R (R Z4019 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4448,(R Z7605 u99 99),(R Z190 u84 84)⟩,⟨(R (R Z1233 u84 84) u87 87),Z5256,(R (R Z1233 u84 84) u87 87),(R (R Z1233 u84 84) u87 87)⟩,⟨Z2185,Z6032,Z2185,Z2185⟩,⟨Z3321,Z6850,Z3321,Z3321⟩⟩,⟨⟨(R u65 Z415 65),(R Z4732 u127 127),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1461,(R Z5439 u117 117),Z1461,Z1461⟩,⟨(R Z2423 u48 48),(R Z6304 u80 80),(R Z2423 u48 48),(R Z2423 u48 48)⟩,⟨Z3570,(R Z6953 u82 82),Z3570,Z3570⟩⟩,⟨⟨Z683,(R (R (R Z4824 u12 12) u76 76) u93 93),Z683,Z683⟩,⟨Z1759,(R (R Z5586 u93 93) u127 127),Z1759,Z1759⟩,⟨Z2678,Z6548,Z2678,Z2678⟩,⟨Z3783,Z7122,Z3783,Z3783⟩⟩,⟨⟨(R u20 Z984 20),(R (R (R Z4903 u12 12) u76 76) u127 127),(R u20 Z984 20),(R u20 Z984 20)⟩,⟨(R (R Z1950 u46 46) u54 54),(R (R Z5785 u117 117) u127 127),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u121 Z2952 121),Z6752,(R u121 Z2952 121),(R u121 Z2952 121)⟩,⟨Z4056,(R Z7395 u116 116),Z4056,Z4056⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4224,(R Z7508 u82 82),(R u65 Z19 65)⟩,⟨(R (R Z1074 u93 93) u117 117),(R (R Z4975 u93 93) u117 117),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u7 Z1995 7),(R Z5833 u117 117),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z3021 57),(R Z6789 u80 80),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z287,(R Z4539 u117 117),(R (R Z7716 u99 99) u116 116),Z287⟩,⟨(R (R Z1339 u82 82) u94 94),(R Z5312 u127 127),(R (R Z1339 u82 82) u94 94),(R (R Z1339 u82 82) u94 94)⟩,⟨Z2244,Z6120,Z2244,Z2244⟩,⟨Z3385,(R Z6881 u116 116),Z3385,Z3385⟩⟩,⟨⟨Z486,(R (R Z4772 u12 12) u76 76),Z486,Z486⟩,⟨(R (R (R Z1605 u87 87) u93 93) u127 127),Z5501,(R (R (R Z1605 u87 87) u93 93) u127 127),(R (R (R Z1605 u87 87) u93 93) u127 127)⟩,⟨(R u121 Z2535 121),(R Z6372 u82 82),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3644,(R Z7034 u116 116),Z3644,Z3644⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z4846 u12 12) u76 76),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1827,Z5644,Z1827,Z1827⟩,⟨Z2826,(R (R Z6634 u99 99) u104 104),Z2826,Z2826⟩,⟨Z3854,(R Z7164 u104 104),Z3854,Z3854⟩⟩⟩,⟨⟨⟨Z35,(R Z4300 u117 117),(R (R (R Z7547 u82 82) u99 99) u104 104),Z35⟩,⟨(R (R Z1127 u82 82) u94 94),Z5031,(R (R Z1127 u82 82) u94 94),(R (R Z1127 u82 82) u94 94)⟩,⟨(R u57 Z2095 57),(R Z5869 u117 117),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u64 Z3088 64),Z6807,(R u64 Z3088 64),(R u64 Z3088 64)⟩⟩,⟨⟨(R u71 Z322 71),Z4632,(R Z7771 u104 104),(R u71 Z322 71)⟩,⟨Z1376,Z5380,Z1376,Z1376⟩,⟨(R u112 Z2285 112),Z6194,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3456,Z6898,Z3456,Z3456⟩⟩,⟨⟨(R Z543 u76 76),(R (R Z4790 u12 12) u76 76),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R u1 Z1672 1),(R Z5524 u93 93),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2610 u82 82) u116 116),Z6440,(R (R Z2610 u82 82) u116 116),(R (R Z2610 u82 82) u116 116)⟩,⟨Z3691,(R Z7069 u80 80),Z3691,Z3691⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z4865 u12 12) u76 76),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R (R Z1867 u99 99) u104 104) u116 116),(R Z5698 u117 117),(R (R (R Z1867 u99 99) u104 104) u116 116),(R (R (R Z1867 u99 99) u104 104) u116 116)⟩,⟨(R (R Z2874 u87 87) u117 117),Z6708,(R (R Z2874 u87 87) u117 117),(R (R Z2874 u87 87) u117 117)⟩,⟨(R (R Z3988 u12 12) u76 76),(R Z7225 u116 116),(R (R Z3988 u12 12) u76 76),(R (R Z3988 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨Z88,(R Z4397 u93 93),Z7589,Z88⟩,⟨(R u20 Z1195 20),Z5206,(R u20 Z1195 20),(R u20 Z1195 20)⟩,⟨(R (R Z2157 u46 46) u58 58),Z5992,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3231,Z6829,Z3231,Z3231⟩⟩,⟨⟨(R u7 Z343 7),(R Z4711 u117 117),(R (R Z7828 u99 99) u116 116),(R u7 Z343 7)⟩,⟨(R u20 Z1409 20),(R Z5421 u93 93),(R u20 Z1409 20),(R u20 Z1409 20)⟩,⟨(R u126 Z2380 126),Z6256,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3525,(R Z6937 u80 80),Z3525,Z3525⟩⟩,⟨⟨Z632,(R (R (R Z4809 u12 12) u76 76) u117 117),Z632,Z632⟩,⟨Z1741,(R Z5564 u93 93),Z1741,Z1741⟩,⟨(R (R Z2663 u99 99) u116 116),(R Z6508 u99 99),(R (R Z2663 u99 99) u116 116),(R (R Z2663 u99 99) u116 116)⟩,⟨Z3741,(R (R Z7088 u82 82) u99 99),Z3741,Z3741⟩⟩,⟨⟨(R u20 Z972 20),(R (R Z4891 u12 12) u76 76),(R u20 Z972 20),(R u20 Z972 20)⟩,⟨(R Z1920 u117 117),Z5740,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R (R (R Z2929 u104 104) u116 116) u128 128),(R Z6733 u80 80),(R (R (R Z2929 u104 104) u116 116) u128 128),(R (R (R Z2929 u104 104) u116 116) u128 128)⟩,⟨(R (R Z4031 u12 12) u76 76),Z7320,(R (R Z4031 u12 12) u76 76),(R (R Z4031 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨Z194,Z4462,(R Z7615 u99 99),Z194⟩,⟨(R u57 Z1244 57),Z5274,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2189,(R Z6048 u82 82),Z2189,Z2189⟩,⟨Z3328,(R Z6856 u99 99),Z3328,Z3328⟩⟩,⟨⟨(R u65 Z424 65),(R (R (R Z4737 u12 12) u76 76) u93 93),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1553,Z5462,Z1553,Z1553⟩,⟨(R u112 Z2429 112),(R Z6316 u80 80),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3579,Z6961,Z3579,Z3579⟩⟩,⟨⟨(R Z703 u94 94),(R (R Z4828 u12 12) u76 76),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1763,Z5606,Z1763,Z1763⟩,⟨(R u20 Z2682 20),(R Z6562 u116 116),(R u20 Z2682 20),(R u20 Z2682 20)⟩,⟨Z3792,Z7134,Z3792,Z3792⟩⟩,⟨⟨(R u20 Z988 20),Z4929,(R u20 Z988 20),(R u20 Z988 20)⟩,⟨Z1968,Z5790,Z1968,Z1968⟩,⟨(R u121 Z2956 121),(R Z6759 u104 104),(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨Z4072,(R (R (R Z7469 u80 80) u99 99) u104 104),Z4072,Z4072⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4104,(R Z7490 u82 82),(R u1 Z6 1)⟩,⟨(R u20 Z995 20),Z4946,(R u20 Z995 20),(R u20 Z995 20)⟩,⟨(R Z1974 u104 104),(R Z5807 u117 117),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u121 Z2961 121),(R Z6765 u82 82),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4484,(R Z7632 u116 116),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u121 Z1276 121),Z5290,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2207,Z6068,Z2207,Z2207⟩,⟨Z3353,(R Z6861 u116 116),Z3353,Z3353⟩⟩,⟨⟨Z440,(R (R Z4742 u12 12) u76 76),Z440,Z440⟩,⟨Z1566,Z5473,Z1566,Z1566⟩,⟨(R Z2453 u127 127),(R Z6340 u80 80),(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3595,(R Z6980 u116 116),Z3595,Z3595⟩⟩,⟨⟨(R u7 Z713 7),(R (R (R Z4834 u12 12) u76 76) u117 117),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1790,Z5627,Z1790,Z1790⟩,⟨(R (R Z2740 u54 54) u61 61),Z6580,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3808,(R Z7145 u99 99),Z3808,Z3808⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z4243,(R (R Z7515 u82 82) u99 99),(R u65 Z24 65)⟩,⟨Z1082,Z4989,Z1082,Z1082⟩,⟨(R u71 Z2023 71),Z5855,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z3032 57),(R Z6796 u82 82),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z294,(R Z4551 u127 127),(R Z7734 u99 99),Z294⟩,⟨Z1349,(R Z5338 u93 93),Z1349,Z1349⟩,⟨(R (R Z2264 u12 12) u48 48),(R Z6144 u99 99),(R (R Z2264 u12 12) u48 48),(R (R Z2264 u12 12) u48 48)⟩,⟨Z3413,(R Z6887 u82 82),Z3413,Z3413⟩⟩,⟨⟨Z491,(R (R Z4778 u12 12) u76 76),Z491,Z491⟩,⟨(R u64 Z1616 64),(R Z5507 u127 127),(R u64 Z1616 64),(R u64 Z1616 64)⟩,⟨(R Z2556 u117 117),(R (R Z6394 u82 82) u116 116),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3653,Z7055,Z3653,Z3653⟩⟩,⟨⟨(R (R Z780 u12 12) u48 48),(R (R Z4851 u12 12) u76 76),(R (R Z780 u12 12) u48 48),(R (R Z780 u12 12) u48 48)⟩,⟨Z1833,Z5650,Z1833,Z1833⟩,⟨Z2832,(R (R Z6648 u99 99) u116 116),Z2832,Z2832⟩,⟨Z3864,(R Z7173 u80 80),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4312 u127 127),(R (R Z7566 u82 82) u116 116),(R u1 Z40 1)⟩,⟨(R u7 Z1139 7),Z5049,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2119 121),Z5960,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R Z3120 u128 128),Z6814,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u71 Z331 71),Z4644,Z7793,(R u71 Z331 71)⟩,⟨Z1389,Z5395,Z1389,Z1389⟩,⟨(R (R Z2318 u46 46) u61 61),Z6212,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3473,Z6919,Z3473,Z3473⟩⟩,⟨⟨Z605,(R (R Z4797 u12 12) u76 76),Z605,Z605⟩,⟨(R u65 Z1704 65),(R Z5537 u93 93),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2620,Z6456,Z2620,Z2620⟩,⟨Z3712,(R Z7076 u80 80),Z3712,Z3712⟩⟩,⟨⟨(R u20 Z879 20),(R (R Z4871 u12 12) u76 76),(R u20 Z879 20),(R u20 Z879 20)⟩,⟨Z1876,(R Z5703 u117 117),Z1876,Z1876⟩,⟨Z2884,Z6715,Z2884,Z2884⟩,⟨(R (R Z4004 u12 12) u76 76),(R (R Z7293 u80 80) u82 82),(R (R Z4004 u12 12) u76 76),(R (R Z4004 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4415 u93 93),Z7594,(R u71 (R u65 Z115 65) 71)⟩,⟨Z1222,(R Z5222 u93 93),Z1222,Z1222⟩,⟨Z2164,Z6008,Z2164,Z2164⟩,⟨(R u64 (R u62 Z3275 62) 64),Z6840,(R u64 (R u62 Z3275 62) 64),(R u64 (R u62 Z3275 62) 64)⟩⟩,⟨⟨(R (R Z386 u80 80) u104 104),Z4723,(R (R Z7848 u104 104) u116 116),(R (R Z386 u80 80) u104 104)⟩,⟨Z1433,(R Z5429 u93 93),Z1433,Z1433⟩,⟨(R u126 (R u112 Z2390 112) 126),Z6272,(R u126 (R u112 Z2390 112) 126),(R u126 (R u112 Z2390 112) 126)⟩,⟨Z3534,(R Z6942 u80 80),Z3534,Z3534⟩⟩,⟨⟨(R Z651 u93 93),(R (R (R Z4814 u12 12) u76 76) u93 93),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1752,(R Z5579 u93 93),Z1752,Z1752⟩,⟨Z2669,(R Z6528 u116 116),Z2669,Z2669⟩,⟨Z3756,Z7097,Z3756,Z3756⟩⟩,⟨⟨(R u20 Z977 20),(R (R Z4896 u12 12) u76 76),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨Z1925,Z5753,Z1925,Z1925⟩,⟨(R u57 Z2945 57),(R Z6741 u99 99),(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨(R (R Z4040 u12 12) u76 76),(R Z7327 u104 104),(R (R Z4040 u12 12) u76 76),(R (R Z4040 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4116,(R Z7497 u82 82),(R u1 Z12 1)⟩,⟨Z1038,Z4953,Z1038,Z1038⟩,⟨(R u7 Z1981 7),(R Z5815 u127 127),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6772 u99 99),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z247,Z4504,(R Z7641 u116 116),Z247⟩,⟨(R (R Z1311 u30 30) u58 58),Z5304,(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨Z2222,(R Z6084 u104 104),Z2222,Z2222⟩,⟨Z3373,(R (R Z6867 u99 99) u116 116),Z3373,Z3373⟩⟩,⟨⟨(R Z466 u12 12),(R (R (R Z4747 u12 12) u76 76) u117 117),(R Z466 u12 12),(R Z466 u12 12)⟩,⟨Z1578,Z5482,Z1578,Z1578⟩,⟨(R (R u112 (R (R Z2504 u80 80) u104 104) 112) u128 128),(R Z6352 u82 82),(R (R u112 (R (R Z2504 u80 80) u104 104) 112) u128 128),(R (R u112 (R (R Z2504 u80 80) u104 104) 112) u128 128)⟩,⟨Z3620,Z6991,Z3620,Z3620⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4838 u12 12) u76 76),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1820,(R Z5631 u127 127),Z1820,Z1820⟩,⟨(R u126 Z2809 126),(R Z6596 u116 116),(R u126 Z2809 126),(R u126 Z2809 126)⟩,⟨Z3830,(R (R Z7153 u99 99) u104 104),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4252 u127 127),(R (R Z7524 u82 82) u99 99),(R u65 Z28 65)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5001 u127 127),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z2053,(R Z5861 u127 127),Z2053,Z2053⟩,⟨(R u121 Z3047 121),(R Z6800 u82 82),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z298,Z4590,(R (R Z7749 u99 99) u104 104),Z298⟩,⟨Z1365,(R Z5348 u117 117),Z1365,Z1365⟩,⟨Z2271,Z6168,Z2271,Z2271⟩,⟨Z3422,Z6891,Z3422,Z3422⟩⟩,⟨⟨(R Z515 u12 12),(R (R (R Z4783 u12 12) u76 76) u127 127),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R (R (R Z1655 u80 80) u94 94) u128 128),(R Z5512 u93 93),(R (R (R Z1655 u80 80) u94 94) u128 128),(R (R (R Z1655 u80 80) u94 94) u128 128)⟩,⟨(R (R Z2582 u54 54) u58 58),Z6408,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3665,(R Z7061 u99 99),Z3665,Z3665⟩⟩,⟨⟨Z811,(R (R Z4857 u12 12) u76 76),Z811,Z811⟩,⟨Z1837,(R Z5671 u127 127),Z1837,Z1837⟩,⟨Z2839,(R Z6668 u116 116),Z2839,Z2839⟩,⟨Z3881,(R (R Z7200 u80 80) u116 116),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4352,Z7575,(R u1 Z44 1)⟩,⟨(R u7 Z1146 7),(R (R Z5053 u117 117) u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2126 121),(R Z5974 u82 82),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z3198 126),Z6818,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u7 Z336 7),Z4688,(R Z7808 u104 104),(R u7 Z336 7)⟩,⟨Z1393,(R Z5411 u127 127),Z1393,Z1393⟩,⟨Z2336,(R Z6228 u116 116),Z2336,Z2336⟩,⟨Z3505,(R Z6925 u99 99),Z3505,Z3505⟩⟩,⟨⟨Z618,(R (R Z4801 u12 12) u76 76),Z618,Z618⟩,⟨Z1726,(R Z5548 u93 93),Z1726,Z1726⟩,⟨Z2632,Z6472,Z2632,Z2632⟩,⟨Z3725,(R (R Z7080 u80 80) u116 116),Z3725,Z3725⟩⟩,⟨⟨Z943,(R (R (R Z4875 u12 12) u76 76) u127 127),Z943,Z943⟩,⟨Z1893,(R Z5707 u127 127),Z1893,Z1893⟩,⟨Z2888,(R Z6724 u99 99),Z2888,Z2888⟩,⟨(R (R Z4011 u12 12) u76 76),(R Z7299 u80 80),(R (R Z4011 u12 12) u76 76),(R (R Z4011 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4428,Z7599,(R Z163 u12 12)⟩,⟨(R (R Z1229 u84 84) u87 87),Z5245,(R (R Z1229 u84 84) u87 87),(R (R Z1229 u84 84) u87 87)⟩,⟨Z2177,(R Z6022 u116 116),Z2177,Z2177⟩,⟨Z3318,(R Z6846 u116 116),Z3318,Z3318⟩⟩,⟨⟨(R u1 Z395 1),(R Z4728 u127 127),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R (R Z1445 u76 76) u84 84),Z5434,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2401,Z6292,Z2401,Z2401⟩,⟨Z3566,(R Z6948 u82 82),Z3566,Z3566⟩⟩,⟨⟨Z657,(R (R (R Z4821 u12 12) u76 76) u93 93),Z657,Z657⟩,⟨Z1756,(R (R (R Z5583 u93 93) u117 117) u127 127),Z1756,Z1756⟩,⟨(R u20 Z2675 20),Z6538,(R u20 Z2675 20),(R u20 Z2675 20)⟩,⟨Z3778,(R Z7111 u99 99),Z3778,Z3778⟩⟩,⟨⟨(R u20 Z981 20),(R (R (R (R Z4900 u12 12) u76 76) u117 117) u127 127),(R u20 Z981 20),(R u20 Z981 20)⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z5782 u127 127),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u121 Z2949 121),Z6745,(R u121 Z2949 121),(R u121 Z2949 121)⟩,⟨(R (R (R Z4046 u12 12) u76 76) u127 127),Z7367,(R (R (R Z4046 u12 12) u76 76) u127 127),(R (R (R Z4046 u12 12) u76 76) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4200 u93 93),(R Z7501 u82 82),(R u1 Z16 1)⟩,⟨Z1047,(R Z4966 u93 93),Z1047,Z1047⟩,⟨(R u7 Z1990 7),Z5830,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3018,(R Z6781 u80 80),Z3018,Z3018⟩⟩,⟨⟨Z269,Z4524,(R Z7683 u116 116),Z269⟩,⟨Z1317,(R (R Z5309 u117 117) u127 127),Z1317,Z1317⟩,⟨(R Z2239 u99 99),(R Z6112 u80 80),(R Z2239 u99 99),(R Z2239 u99 99)⟩,⟨Z3380,(R Z6875 u104 104),Z3380,Z3380⟩⟩,⟨⟨Z483,(R (R Z4768 u12 12) u76 76),Z483,Z483⟩,⟨(R (R (R Z1601 u87 87) u93 93) u127 127),(R Z5498 u127 127),(R (R (R Z1601 u87 87) u93 93) u127 127),(R (R (R Z1601 u87 87) u93 93) u127 127)⟩,⟨(R u57 Z2509 57),(R Z6362 u82 82),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3637,(R (R Z7020 u99 99) u116 116),Z3637,Z3637⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4843 u12 12) u76 76),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1824,Z5641,Z1824,Z1824⟩,⟨(R u126 Z2816 126),(R Z6612 u104 104),(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3839,Z7160,Z3839,Z3839⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4284,(R (R Z7539 u82 82) u99 99),(R u65 Z32 65)⟩,⟨(R (R Z1123 u82 82) u94 94),(R Z5020 u127 127),(R (R Z1123 u82 82) u94 94),(R (R Z1123 u82 82) u94 94)⟩,⟨Z2083,Z5866,Z2083,Z2083⟩,⟨(R u121 Z3060 121),(R (R Z6804 u82 82) u116 116),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u71 Z318 71),Z4615,Z7765,(R u71 Z318 71)⟩,⟨Z1373,Z5371,Z1373,Z1373⟩,⟨(R u112 Z2279 112),Z6184,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3441,Z6895,Z3441,Z3441⟩⟩,⟨⟨Z538,(R (R Z4787 u12 12) u76 76),Z538,Z538⟩,⟨Z1659,(R Z5518 u93 93),Z1659,Z1659⟩,⟨Z2592,(R Z6424 u99 99),Z2592,Z2592⟩,⟨Z3677,(R Z7066 u116 116),Z3677,Z3677⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4862 u12 12) u76 76),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1859,Z5693,Z1859,Z1859⟩,⟨Z2850,(R Z6688 u104 104),Z2850,Z2850⟩,⟨(R (R Z3975 u12 12) u76 76),Z7217,(R (R Z3975 u12 12) u76 76),(R (R Z3975 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4376 u93 93),Z7584,(R u65 Z66 65)⟩,⟨(R u20 Z1187 20),Z5193,(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨Z2138,Z5986,Z2138,Z2138⟩,⟨(R (R u126 (R Z3210 u94 94) 126) u128 128),Z6823,(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R u126 (R Z3210 u94 94) 126) u128 128)⟩⟩,⟨⟨(R u7 Z340 7),Z4700,(R Z7822 u99 99),(R u7 Z340 7)⟩,⟨(R u20 Z1403 20),(R Z5417 u127 127),(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨Z2346,Z6244,Z2346,Z2346⟩,⟨Z3517,(R (R Z6932 u80 80) u82 82),Z3517,Z3517⟩⟩,⟨⟨Z625,(R (R Z4805 u12 12) u76 76),Z625,Z625⟩,⟨Z1738,(R Z5561 u93 93),Z1738,Z1738⟩,⟨(R (R Z2660 u99 99) u116 116),Z6492,(R (R Z2660 u99 99) u116 116),(R (R Z2660 u99 99) u116 116)⟩,⟨Z3737,(R Z7084 u82 82),Z3737,Z3737⟩⟩,⟨⟨(R Z967 u84 84),(R (R Z4880 u12 12) u76 76),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1898,Z5723,Z1898,Z1898⟩,⟨(R (R (R Z2925 u104 104) u116 116) u128 128),(R Z6729 u116 116),(R (R (R Z2925 u104 104) u116 116) u128 128),(R (R (R Z2925 u104 104) u116 116) u128 128)⟩,⟨(R (R Z4020 u12 12) u76 76),(R Z7303 u80 80),(R (R Z4020 u12 12) u76 76),(R (R Z4020 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z4450,(R Z7607 u104 104),(R (R Z191 u76 76) u84 84)⟩,⟨Z1235,Z5262,Z1235,Z1235⟩,⟨Z2186,Z6036,Z2186,Z2186⟩,⟨Z3322,(R Z6851 u104 104),Z3322,Z3322⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4734 u12 12) u76 76),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5441,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R Z2425 u48 48),(R Z6308 u80 80),(R Z2425 u48 48),(R Z2425 u48 48)⟩,⟨Z3572,(R Z6955 u82 82),Z3572,Z3572⟩⟩,⟨⟨(R (R Z699 u80 80) u94 94),(R (R (R (R Z4825 u12 12) u76 76) u93 93) u127 127),(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨Z1760,Z5596,Z1760,Z1760⟩,⟨(R u20 Z2679 20),(R Z6550 u104 104),(R u20 Z2679 20),(R u20 Z2679 20)⟩,⟨Z3784,(R Z7130 u99 99),Z3784,Z3784⟩⟩,⟨⟨(R u20 Z985 20),Z4921,(R u20 Z985 20),(R u20 Z985 20)⟩,⟨Z1957,Z5786,Z1957,Z1957⟩,⟨(R u121 Z2953 121),Z6756,(R u121 Z2953 121),(R u121 Z2953 121)⟩,⟨Z4060,(R (R Z7399 u80 80) u82 82),Z4060,Z4060⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4231,(R (R Z7510 u82 82) u116 116),(R u65 Z20 65)⟩,⟨(R (R (R Z1075 u87 87) u93 93) u117 117),(R (R Z4978 u93 93) u127 127),(R (R (R Z1075 u87 87) u93 93) u117 117),(R (R (R Z1075 u87 87) u93 93) u117 117)⟩,⟨(R u7 Z1996 7),(R (R Z5834 u117 117) u127 127),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z3022 57),(R (R Z6791 u80 80) u116 116),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z288,(R Z4540 u117 117),Z7722,Z288⟩,⟨(R (R Z1340 u82 82) u94 94),Z5321,(R (R Z1340 u82 82) u94 94),(R (R Z1340 u82 82) u94 94)⟩,⟨Z2245,Z6124,Z2245,Z2245⟩,⟨Z3386,(R Z6883 u116 116),Z3386,Z3386⟩⟩,⟨⟨(R Z487 u76 76),(R (R Z4773 u12 12) u76 76),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1606,(R Z5502 u127 127),Z1606,Z1606⟩,⟨(R u121 Z2541 121),(R (R Z6376 u82 82) u99 99),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3645,Z7037,Z3645,Z3645⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z4847 u12 12) u76 76),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1828,(R Z5646 u127 127),Z1828,Z1828⟩,⟨Z2827,(R (R Z6636 u99 99) u104 104),Z2827,Z2827⟩,⟨Z3859,(R (R Z7165 u104 104) u116 116),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4303,(R (R Z7549 u82 82) u99 99),(R u1 Z36 1)⟩,⟨(R (R Z1128 u82 82) u94 94),(R Z5032 u117 117),(R (R Z1128 u82 82) u94 94),(R (R Z1128 u82 82) u94 94)⟩,⟨(R u57 Z2099 57),(R (R Z5870 u117 117) u127 127),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R Z3095 u58 58),Z6808,(R Z3095 u58 58),(R Z3095 u58 58)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4636 u117 117),(R Z7774 u116 116),(R u71 Z324 71)⟩,⟨Z1379,(R Z5381 u127 127),Z1379,Z1379⟩,⟨(R Z2292 u76 76),Z6196,(R Z2292 u76 76),(R Z2292 u76 76)⟩,⟨Z3469,(R Z6899 u116 116),Z3469,Z3469⟩⟩,⟨⟨(R Z544 u76 76),(R (R Z4793 u12 12) u76 76),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨(R u65 Z1692 65),(R Z5526 u93 93),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2611 u82 82),(R Z6442 u116 116),(R Z2611 u82 82),(R Z2611 u82 82)⟩,⟨Z3696,(R Z7070 u80 80),Z3696,Z3696⟩⟩,⟨⟨(R Z859 u82 82),(R (R Z4866 u12 12) u76 76),(R Z859 u82 82),(R Z859 u82 82)⟩,⟨(R (R Z1868 u99 99) u116 116),Z5699,(R (R Z1868 u99 99) u116 116),(R (R Z1868 u99 99) u116 116)⟩,⟨(R (R (R Z2875 u87 87) u117 117) u127 127),(R Z6710 u116 116),(R (R (R Z2875 u87 87) u117 117) u127 127),(R (R (R Z2875 u87 87) u117 117) u127 127)⟩,⟨(R (R Z3992 u12 12) u76 76),(R Z7258 u99 99),(R (R Z3992 u12 12) u76 76),(R (R Z3992 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4400 u93 93),(R Z7590 u99 99),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u20 Z1199 20),(R Z5207 u127 127),(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨(R (R Z2159 u46 46) u58 58),Z5996,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R Z3237 u61 61),Z6830,(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4715 u117 117),(R (R Z7832 u99 99) u116 116),(R u7 Z344 7)⟩,⟨(R u20 Z1412 20),(R Z5422 u93 93),(R u20 Z1412 20),(R u20 Z1412 20)⟩,⟨(R u126 Z2382 126),Z6260,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3527,(R Z6938 u80 80),Z3527,Z3527⟩⟩,⟨⟨(R Z646 u93 93),(R (R Z4810 u12 12) u76 76),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1743,(R (R Z5565 u93 93) u127 127),Z1743,Z1743⟩,⟨(R (R Z2664 u99 99) u116 116),Z6512,(R (R Z2664 u99 99) u116 116),(R (R Z2664 u99 99) u116 116)⟩,⟨Z3750,(R Z7089 u82 82),Z3750,Z3750⟩⟩,⟨⟨(R u20 Z973 20),(R (R Z4892 u12 12) u76 76),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R Z1921 u117 117),Z5745,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R (R (R Z2930 u104 104) u116 116) u128 128),(R Z6734 u82 82),(R (R (R Z2930 u104 104) u116 116) u128 128),(R (R (R Z2930 u104 104) u116 116) u128 128)⟩,⟨(R (R Z4032 u12 12) u76 76),Z7322,(R (R Z4032 u12 12) u76 76),(R (R Z4032 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4464,(R (R Z7616 u99 99) u116 116),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u57 Z1248 57),(R Z5276 u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2194,Z6052,Z2194,Z2194⟩,⟨Z3337,Z6857,Z3337,Z3337⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4738 u12 12) u76 76),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1554,(R Z5463 u127 127),Z1554,Z1554⟩,⟨(R u112 Z2431 112),(R Z6320 u80 80),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3589,Z6962,Z3589,Z3589⟩⟩,⟨⟨(R (R Z704 u80 80) u94 94),(R (R Z4829 u12 12) u76 76),(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,⟨Z1764,(R Z5616 u127 127),Z1764,Z1764⟩,⟨(R u20 Z2684 20),(R Z6564 u116 116),(R u20 Z2684 20),(R u20 Z2684 20)⟩,⟨Z3801,(R Z7135 u116 116),Z3801,Z3801⟩⟩,⟨⟨(R u20 Z989 20),Z4931,(R u20 Z989 20),(R u20 Z989 20)⟩,⟨Z1969,Z5791,Z1969,Z1969⟩,⟨(R u121 Z2957 121),Z6760,(R u121 Z2957 121),(R u121 Z2957 121)⟩,⟨Z4076,(R (R (R Z7472 u80 80) u99 99) u116 116),Z4076,Z4076⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4105 u117 117),(R Z7491 u82 82),(R u1 Z7 1)⟩,⟨Z1023,Z4947,Z1023,Z1023⟩,⟨Z1975,Z5809,Z1975,Z1975⟩,⟨(R u121 Z2962 121),Z6766,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4492,Z7634,(R u71 (R u65 Z231 65) 71)⟩,⟨(R u121 Z1277 121),Z5300,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2212,Z6072,Z2212,Z2212⟩,⟨Z3355,(R Z6863 u99 99),Z3355,Z3355⟩⟩,⟨⟨Z459,(R (R Z4743 u12 12) u76 76),Z459,Z459⟩,⟨Z1568,Z5476,Z1568,Z1568⟩,⟨(R u112 Z2481 112),(R (R Z6342 u80 80) u116 116),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3596,Z6983,Z3596,Z3596⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4835 u12 12) u76 76),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1791,(R Z5628 u117 117),Z1791,Z1791⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z6584 u104 104),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3809,Z7146,Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4247,(R Z7516 u82 82),(R u65 Z25 65)⟩,⟨Z1088,(R Z4990 u127 127),Z1088,Z1088⟩,⟨(R (R Z2024 u99 99) u104 104),(R Z5858 u117 117),(R (R Z2024 u99 99) u104 104),(R (R Z2024 u99 99) u104 104)⟩,⟨(R u57 Z3033 57),(R Z6797 u82 82),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z295,Z4579,Z7737,Z295⟩,⟨Z1358,(R (R Z5339 u93 93) u127 127),Z1358,Z1358⟩,⟨(R (R Z2267 u12 12) u48 48),Z6148,(R (R Z2267 u12 12) u48 48),(R (R Z2267 u12 12) u48 48)⟩,⟨Z3415,Z6888,Z3415,Z3415⟩⟩,⟨⟨(R Z492 u76 76),(R (R Z4779 u12 12) u76 76),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨Z1623,(R Z5508 u127 127),Z1623,Z1623⟩,⟨Z2560,(R (R Z6396 u82 82) u116 116),Z2560,Z2560⟩,⟨Z3656,Z7056,Z3656,Z3656⟩⟩,⟨⟨(R Z782 u48 48),(R (R Z4853 u12 12) u76 76),(R Z782 u48 48),(R Z782 u48 48)⟩,⟨Z1834,(R Z5651 u127 127),Z1834,Z1834⟩,⟨Z2833,(R Z6652 u99 99),Z2833,Z2833⟩,⟨Z3866,Z7175,Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4316 u93 93),Z7568,(R u1 Z41 1)⟩,⟨(R u7 Z1141 7),(R Z5050 u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2121 121),Z5964,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R (R Z3123 u116 116) u128 128),Z6815,(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩⟩,⟨⟨(R (R u71 Z333 71) u87 87),(R Z4679 u117 117),(R (R Z7798 u99 99) u104 104),(R (R u71 Z333 71) u87 87)⟩,⟨Z1390,(R Z5396 u127 127),Z1390,Z1390⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z6216 u104 104),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3475,Z6920,Z3475,Z3475⟩⟩,⟨⟨Z606,(R (R (R Z4798 u12 12) u76 76) u127 127),Z606,Z606⟩,⟨Z1712,(R (R Z5538 u93 93) u117 117),Z1712,Z1712⟩,⟨Z2623,Z6460,Z2623,Z2623⟩,⟨Z3713,(R (R Z7077 u80 80) u104 104),Z3713,Z3713⟩⟩,⟨⟨Z882,(R (R (R Z4872 u12 12) u76 76) u117 117),Z882,Z882⟩,⟨Z1879,(R (R Z5704 u117 117) u127 127),Z1879,Z1879⟩,⟨Z2885,(R Z6716 u80 80),Z2885,Z2885⟩,⟨(R (R Z4006 u12 12) u76 76),(R Z7294 u80 80),(R (R Z4006 u12 12) u76 76),(R (R Z4006 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4416 u93 93),(R Z7595 u116 116),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1223,Z5238,Z1223,Z1223⟩,⟨Z2167,(R Z6012 u104 104),Z2167,Z2167⟩,⟨(R u64 (R u62 Z3277 62) 64),(R Z6841 u99 99),(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩⟩,⟨⟨Z387,Z4724,(R Z7851 u116 116),Z387⟩,⟨(R (R Z1441 u76 76) u84 84),(R (R Z5430 u93 93) u127 127),(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨(R u126 Z2391 126),(R Z6276 u104 104),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3550,(R (R Z6944 u80 80) u116 116),Z3550,Z3550⟩⟩,⟨⟨Z652,(R (R (R Z4816 u12 12) u76 76) u93 93),Z652,Z652⟩,⟨Z1753,(R (R Z5580 u93 93) u127 127),Z1753,Z1753⟩,⟨(R u20 Z2670 20),Z6532,(R u20 Z2670 20),(R u20 Z2670 20)⟩,⟨Z3763,(R Z7105 u116 116),Z3763,Z3763⟩⟩,⟨⟨(R u20 Z978 20),(R (R (R Z4897 u12 12) u76 76) u127 127),(R u20 Z978 20),(R u20 Z978 20)⟩,⟨Z1928,Z5766,Z1928,Z1928⟩,⟨(R u57 Z2946 57),Z6742,(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨(R (R Z4041 u12 12) u76 76),Z7329,(R (R Z4041 u12 12) u76 76),(R (R Z4041 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4120 u127 127),(R Z7498 u82 82),(R u1 Z13 1)⟩,⟨Z1041,Z4955,Z1041,Z1041⟩,⟨(R u7 Z1984 7),Z5823,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6773,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z264,Z4506,(R Z7650 u116 116),Z264⟩,⟨(R Z1312 u58 58),Z5305,(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨Z2228,Z6092,Z2228,Z2228⟩,⟨Z3375,(R Z6868 u99 99),Z3375,Z3375⟩⟩,⟨⟨Z472,(R (R Z4748 u12 12) u76 76),Z472,Z472⟩,⟨Z1579,Z5483,Z1579,Z1579⟩,⟨(R (R u112 (R (R Z2505 u80 80) u104 104) 112) u128 128),(R Z6356 u82 82),(R (R u112 (R (R Z2505 u80 80) u104 104) 112) u128 128),(R (R u112 (R (R Z2505 u80 80) u104 104) 112) u128 128)⟩,⟨Z3632,Z6992,Z3632,Z3632⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4839 u12 12) u76 76),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1821,Z5638,Z1821,Z1821⟩,⟨(R u126 Z2812 126),Z6600,(R u126 Z2812 126),(R u126 Z2812 126)⟩,⟨Z3833,(R Z7154 u99 99),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4264,(R (R Z7529 u82 82) u116 116),(R u65 Z29 65)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5007,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R Z2054 u48 48),(R Z5862 u127 127),(R Z2054 u48 48),(R Z2054 u48 48)⟩,⟨(R u121 Z3048 121),(R (R Z6801 u82 82) u104 104),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u7 Z306 7),Z4592,(R (R Z7752 u99 99) u116 116),(R u7 Z306 7)⟩,⟨Z1368,(R Z5351 u127 127),Z1368,Z1368⟩,⟨(R u112 Z2273 112),Z6172,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3425,Z6892,Z3425,Z3425⟩⟩,⟨⟨(R Z518 u12 12),(R (R Z4784 u12 12) u76 76),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R (R (R Z1656 u80 80) u94 94) u128 128),(R Z5513 u93 93),(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R (R Z1656 u80 80) u94 94) u128 128)⟩,⟨(R Z2584 u58 58),Z6410,(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3666,Z7062,Z3666,Z3666⟩⟩,⟨⟨(R u1 Z817 1),(R (R (R Z4858 u12 12) u76 76) u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1838,(R Z5683 u117 117),Z1838,Z1838⟩,⟨Z2840,Z6672,Z2840,Z2840⟩,⟨Z3886,(R Z7203 u82 82),Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4356 u117 117),(R Z7576 u116 116),(R u65 Z62 65)⟩,⟨(R u7 Z1148 7),Z5054,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2128 121),(R Z5976 u82 82),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 Z3204 126),Z6820,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4691 u127 127),(R (R Z7810 u104 104) u116 116),(R u7 Z337 7)⟩,⟨Z1394,(R Z5413 u117 117),Z1394,Z1394⟩,⟨Z2342,Z6232,Z2342,Z2342⟩,⟨Z3509,Z6926,Z3509,Z3509⟩⟩,⟨⟨Z620,(R (R Z4802 u12 12) u76 76),Z620,Z620⟩,⟨Z1729,(R (R Z5550 u93 93) u127 127),Z1729,Z1729⟩,⟨Z2634,(R Z6476 u104 104),Z2634,Z2634⟩,⟨Z3727,(R Z7081 u80 80),Z3727,Z3727⟩⟩,⟨⟨Z958,(R (R Z4877 u12 12) u76 76),Z958,Z958⟩,⟨Z1894,Z5715,Z1894,Z1894⟩,⟨Z2897,Z6725,Z2897,Z2897⟩,⟨(R (R Z4012 u12 12) u76 76),(R (R Z7300 u80 80) u99 99),(R (R Z4012 u12 12) u76 76),(R (R Z4012 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z4434,Z7602,(R (R Z188 u76 76) u84 84)⟩,⟨(R (R Z1230 u84 84) u87 87),(R Z5246 u127 127),(R (R Z1230 u84 84) u87 87),(R (R Z1230 u84 84) u87 87)⟩,⟨Z2180,(R Z6024 u116 116),Z2180,Z2180⟩,⟨Z3319,Z6848,Z3319,Z3319⟩⟩,⟨⟨(R u1 Z396 1),(R Z4730 u127 127),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R (R Z1446 u76 76) u84 84),Z5435,(R (R Z1446 u76 76) u84 84),(R (R Z1446 u76 76) u84 84)⟩,⟨Z2413,(R (R Z6296 u80 80) u82 82),Z2413,Z2413⟩,⟨Z3568,(R Z6950 u82 82),Z3568,Z3568⟩⟩,⟨⟨Z663,(R (R (R (R Z4822 u12 12) u76 76) u93 93) u117 117),Z663,Z663⟩,⟨Z1757,(R Z5584 u93 93),Z1757,Z1757⟩,⟨(R u20 Z2676 20),(R Z6542 u99 99),(R u20 Z2676 20),(R u20 Z2676 20)⟩,⟨Z3780,Z7112,Z3780,Z3780⟩⟩,⟨⟨(R u20 Z982 20),(R (R Z4901 u12 12) u76 76),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z5783 u117 117),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u121 Z2950 121),(R Z6746 u116 116),(R u121 Z2950 121),(R u121 Z2950 121)⟩,⟨(R (R (R Z4047 u12 12) u76 76) u127 127),(R Z7370 u99 99),(R (R (R Z4047 u12 12) u76 76) u127 127),(R (R (R Z4047 u12 12) u76 76) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4204,(R Z7503 u82 82),(R u1 Z17 1)⟩,⟨Z1049,(R Z4968 u93 93),Z1049,Z1049⟩,⟨(R u7 Z1992 7),(R Z5831 u127 127),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z3019 57),(R (R Z6786 u80 80) u99 99),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z270,Z4531,Z7688,Z270⟩,⟨(R (R Z1336 u82 82) u94 94),Z5310,(R (R Z1336 u82 82) u94 94),(R (R Z1336 u82 82) u94 94)⟩,⟨(R Z2241 u99 99),(R Z6114 u82 82),(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z3382,(R (R Z6876 u104 104) u116 116),Z3382,Z3382⟩⟩,⟨⟨Z484,(R (R (R Z4770 u12 12) u76 76) u93 93),Z484,Z484⟩,⟨(R (R (R Z1603 u87 87) u93 93) u127 127),(R Z5499 u117 117),(R (R (R Z1603 u87 87) u93 93) u127 127),(R (R (R Z1603 u87 87) u93 93) u127 127)⟩,⟨(R u57 Z2512 57),(R Z6364 u82 82),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3641,(R Z7025 u116 116),Z3641,Z3641⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4844 u12 12) u76 76),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1825,(R Z5642 u127 127),Z1825,Z1825⟩,⟨(R u126 Z2818 126),Z6628,(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3840,(R Z7161 u116 116),Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4291,(R (R Z7541 u82 82) u104 104),(R u65 Z33 65)⟩,⟨(R (R Z1124 u82 82) u94 94),Z5021,(R (R Z1124 u82 82) u94 94),(R (R Z1124 u82 82) u94 94)⟩,⟨(R u57 Z2086 57),(R Z5867 u127 127),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R Z3069 u127 127),(R Z6805 u82 82),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R u71 Z319 71),Z4616,(R Z7768 u116 116),(R u71 Z319 71)⟩,⟨Z1374,(R Z5372 u127 127),Z1374,Z1374⟩,⟨(R u112 Z2280 112),Z6188,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3443,(R Z6896 u104 104),Z3443,Z3443⟩⟩,⟨⟨(R Z540 u76 76),(R (R Z4788 u12 12) u76 76),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u1 Z1663 1),(R Z5519 u93 93),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2607 u116 116),Z6428,(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3689,Z7067,Z3689,Z3689⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z4863 u12 12) u76 76),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R (R Z1865 u99 99) u104 104) u116 116),Z5695,(R (R (R Z1865 u99 99) u104 104) u116 116),(R (R (R Z1865 u99 99) u104 104) u116 116)⟩,⟨Z2857,(R Z6694 u116 116),Z2857,Z2857⟩,⟨(R (R Z3976 u12 12) u76 76),Z7218,(R (R Z3976 u12 12) u76 76),(R (R Z3976 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4380 u93 93),(R Z7586 u116 116),(R u65 Z68 65)⟩,⟨Z1191,Z5195,Z1191,Z1191⟩,⟨Z2145,Z5988,Z2145,Z2145⟩,⟨(R u64 Z3220 64),Z6826,(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨(R u7 Z341 7),Z4704,(R (R Z7823 u99 99) u104 104),(R u7 Z341 7)⟩,⟨(R u20 Z1405 20),(R Z5419 u93 93),(R u20 Z1405 20),(R u20 Z1405 20)⟩,⟨Z2347,Z6248,Z2347,Z2347⟩,⟨Z3519,(R Z6933 u80 80),Z3519,Z3519⟩⟩,⟨⟨Z626,(R (R Z4807 u12 12) u76 76),Z626,Z626⟩,⟨Z1739,(R (R Z5562 u93 93) u117 117),Z1739,Z1739⟩,⟨(R Z2661 u116 116),Z6496,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3738,(R Z7085 u82 82),Z3738,Z3738⟩⟩,⟨⟨(R (R Z968 u84 84) u87 87),(R (R Z4881 u12 12) u76 76),(R (R Z968 u84 84) u87 87),(R (R Z968 u84 84) u87 87)⟩,⟨(R Z1918 u117 117),(R Z5724 u127 127),(R Z1918 u117 117),(R Z1918 u117 117)⟩,⟨(R (R Z2926 u116 116) u128 128),Z6731,(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩,⟨(R (R Z4028 u12 12) u76 76),(R Z7308 u82 82),(R (R Z4028 u12 12) u76 76),(R (R Z4028 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),Z4452,(R Z7612 u99 99),(R (R Z192 u76 76) u84 84)⟩,⟨(R u57 Z1239 57),Z5266,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2187,Z6040,Z2187,Z2187⟩,⟨Z3324,(R Z6854 u116 116),Z3324,Z3324⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4735 u12 12) u76 76),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5453 u127 127),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2427,(R Z6310 u80 80),Z2427,Z2427⟩,⟨Z3574,(R (R Z6957 u82 82) u116 116),Z3574,Z3574⟩⟩,⟨⟨(R (R Z701 u80 80) u94 94),(R (R Z4826 u12 12) u76 76),(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,⟨Z1761,(R Z5597 u127 127),Z1761,Z1761⟩,⟨Z2680,(R Z6552 u104 104),Z2680,Z2680⟩,⟨Z3786,Z7131,Z3786,Z3786⟩⟩,⟨⟨(R u20 Z986 20),Z4922,(R u20 Z986 20),(R u20 Z986 20)⟩,⟨Z1959,(R Z5787 u127 127),Z1959,Z1959⟩,⟨(R u121 Z2954 121),(R Z6757 u99 99),(R u121 Z2954 121),(R u121 Z2954 121)⟩,⟨Z4064,(R Z7413 u80 80),Z4064,Z4064⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4232,(R Z7511 u82 82),(R u65 Z21 65)⟩,⟨Z1076,Z4983,Z1076,Z1076⟩,⟨(R u7 Z1997 7),Z5835,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z3029 57),(R Z6793 u82 82),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z290,Z4543,(R Z7726 u104 104),Z290⟩,⟨Z1341,Z5324,Z1341,Z1341⟩,⟨Z2250,Z6130,Z2250,Z2250⟩,⟨Z3388,Z6884,Z3388,Z3388⟩⟩,⟨⟨(R Z488 u76 76),(R (R Z4774 u12 12) u76 76),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1611,(R Z5504 u117 117),Z1611,Z1611⟩,⟨(R u121 Z2542 121),(R Z6380 u82 82),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3647,(R Z7039 u82 82),Z3647,Z3647⟩⟩,⟨⟨(R u71 Z751 71),(R (R (R Z4848 u12 12) u76 76) u127 127),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1829,(R Z5647 u117 117),Z1829,Z1829⟩,⟨Z2828,(R Z6638 u99 99),Z2828,Z2828⟩,⟨Z3861,(R Z7168 u116 116),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4307,(R (R (R Z7550 u82 82) u99 99) u116 116),(R u1 Z37 1)⟩,⟨(R u7 Z1132 7),Z5034,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2112 121),(R (R Z5871 u117 117) u127 127),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3107,Z6809,Z3107,Z3107⟩⟩,⟨⟨(R u71 Z326 71),Z4639,(R (R Z7777 u99 99) u104 104),(R u71 Z326 71)⟩,⟨Z1384,(R Z5386 u117 117),Z1384,Z1384⟩,⟨Z2295,Z6200,Z2295,Z2295⟩,⟨Z3470,Z6900,Z3470,Z3470⟩⟩,⟨⟨Z545,(R (R Z4794 u12 12) u76 76),Z545,Z545⟩,⟨(R u65 Z1694 65),(R Z5527 u93 93),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2612 u82 82) u116 116),(R Z6444 u116 116),(R (R Z2612 u82 82) u116 116),(R (R Z2612 u82 82) u116 116)⟩,⟨Z3707,(R Z7073 u80 80),Z3707,Z3707⟩⟩,⟨⟨Z873,(R (R (R Z4867 u12 12) u76 76) u127 127),Z873,Z873⟩,⟨(R (R (R Z1869 u99 99) u104 104) u116 116),Z5700,(R (R (R Z1869 u99 99) u104 104) u116 116),(R (R (R Z1869 u99 99) u104 104) u116 116)⟩,⟨(R (R Z2876 u87 87) u127 127),(R Z6712 u116 116),(R (R Z2876 u87 87) u127 127),(R (R Z2876 u87 87) u127 127)⟩,⟨(R (R (R Z3996 u12 12) u76 76) u93 93),Z7262,(R (R (R Z3996 u12 12) u76 76) u93 93),(R (R (R Z3996 u12 12) u76 76) u93 93)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4402 u93 93),Z7591,(R u7 (R u1 Z99 1) 7)⟩,⟨(R u20 Z1200 20),Z5216,(R u20 Z1200 20),(R u20 Z1200 20)⟩,⟨(R Z2160 u58 58),Z6000,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R u64 (R u62 Z3265 62) 64),(R Z6832 u99 99),(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4716 u117 117),(R Z7840 u116 116),(R u71 Z361 71)⟩,⟨Z1421,(R Z5423 u93 93),Z1421,Z1421⟩,⟨(R u126 Z2384 126),Z6264,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3530,(R (R Z6939 u80 80) u99 99),Z3530,Z3530⟩⟩,⟨⟨Z647,(R (R Z4811 u12 12) u76 76),Z647,Z647⟩,⟨Z1746,(R (R Z5576 u93 93) u127 127),Z1746,Z1746⟩,⟨(R Z2665 u99 99),(R Z6516 u104 104),(R Z2665 u99 99),(R Z2665 u99 99)⟩,⟨Z3752,(R (R Z7090 u82 82) u104 104),Z3752,Z3752⟩⟩,⟨⟨(R u20 Z974 20),(R (R (R Z4893 u12 12) u76 76) u127 127),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R Z1922 u117 117),(R (R Z5749 u117 117) u127 127),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u57 Z2939 57),Z6735,(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨(R (R (R Z4035 u12 12) u76 76) u117 117),Z7323,(R (R (R Z4035 u12 12) u76 76) u117 117),(R (R (R Z4035 u12 12) u76 76) u117 117)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4466 u127 127),(R Z7621 u116 116),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u121 Z1265 121),Z5283,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2196,Z6056,Z2196,Z2196⟩,⟨Z3339,(R Z6858 u104 104),Z3339,Z3339⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4739 u12 12) u76 76),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1557,Z5470,Z1557,Z1557⟩,⟨(R u112 Z2432 112),(R (R Z6324 u80 80) u99 99),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3591,Z6973,Z3591,Z3591⟩⟩,⟨⟨Z705,(R (R Z4830 u12 12) u76 76),Z705,Z705⟩,⟨Z1773,Z5623,Z1773,Z1773⟩,⟨(R u20 Z2685 20),Z6568,(R u20 Z2685 20),(R u20 Z2685 20)⟩,⟨Z3803,(R Z7138 u99 99),Z3803,Z3803⟩⟩,⟨⟨(R u20 Z990 20),Z4934,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R Z1971 u104 104),(R Z5792 u117 117),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u121 Z2958 121),Z6761,(R u121 Z2958 121),(R u121 Z2958 121)⟩,⟨Z4080,(R (R Z7477 u80 80) u116 116),Z4080,Z4080⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4108 u117 117),(R (R Z7494 u82 82) u99 99),(R u1 Z9 1)⟩,⟨Z1027,(R Z4951 u127 127),Z1027,Z1027⟩,⟨(R Z1976 u104 104),(R Z5810 u127 127),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u121 Z2963 121),Z6767,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4496,Z7637,(R u71 (R u65 Z232 65) 71)⟩,⟨Z1288,(R Z5302 u127 127),Z1288,Z1288⟩,⟨Z2216,(R Z6076 u99 99),Z2216,Z2216⟩,⟨Z3359,(R (R Z6864 u99 99) u104 104),Z3359,Z3359⟩⟩,⟨⟨(R Z461 u12 12),(R (R Z4745 u12 12) u76 76),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1574,Z5479,Z1574,Z1574⟩,⟨(R (R u112 (R Z2501 u104 104) 112) u128 128),(R (R Z6344 u80 80) u116 116),(R (R u112 (R Z2501 u104 104) 112) u128 128),(R (R u112 (R Z2501 u104 104) 112) u128 128)⟩,⟨Z3610,Z6988,Z3610,Z3610⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4836 u12 12) u76 76),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1818,Z5629,Z1818,Z1818⟩,⟨(R (R Z2743 u54 54) u61 61),Z6592,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨Z3823,(R Z7147 u104 104),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4248,(R Z7518 u82 82),(R u65 Z26 65)⟩,⟨(R (R Z1098 u30 30) u54 54),Z4997,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z2042,(R (R Z5859 u117 117) u127 127),Z2042,Z2042⟩,⟨(R u57 Z3034 57),(R Z6798 u82 82),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z296,Z4583,(R Z7741 u99 99),Z296⟩,⟨Z1363,Z5346,Z1363,Z1363⟩,⟨(R u112 Z2269 112),(R Z6162 u116 116),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3417,Z6889,Z3417,Z3417⟩⟩,⟨⟨Z493,(R (R Z4781 u12 12) u76 76),Z493,Z493⟩,⟨(R u64 Z1626 64),(R Z5509 u93 93),(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨Z2576,(R Z6400 u82 82),Z2576,Z2576⟩,⟨Z3661,Z7059,Z3661,Z3661⟩⟩,⟨⟨(R (R Z783 u12 12) u48 48),(R (R Z4854 u12 12) u76 76),(R (R Z783 u12 12) u48 48),(R (R Z783 u12 12) u48 48)⟩,⟨Z1835,(R Z5652 u127 127),Z1835,Z1835⟩,⟨Z2834,(R Z6656 u104 104),Z2834,Z2834⟩,⟨Z3868,Z7179,Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4318,Z7569,(R u1 Z42 1)⟩,⟨(R u7 Z1143 7),(R Z5051 u117 117),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 Z2123 121),Z5968,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6816 u116 116),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z334,Z4683,(R Z7799 u99 99),Z334⟩,⟨Z1391,(R Z5407 u127 127),Z1391,Z1391⟩,⟨(R (R Z2320 u46 46) u61 61),Z6224,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3501,Z6923,Z3501,Z3501⟩⟩,⟨⟨Z609,(R (R (R Z4799 u12 12) u76 76) u93 93),Z609,Z609⟩,⟨Z1723,(R Z5540 u93 93),Z1723,Z1723⟩,⟨Z2625,Z6464,Z2625,Z2625⟩,⟨Z3715,(R Z7078 u80 80),Z3715,Z3715⟩⟩,⟨⟨Z917,(R (R Z4873 u12 12) u76 76),Z917,Z917⟩,⟨Z1885,Z5705,Z1885,Z1885⟩,⟨(R u64 Z2886 64),Z6719,(R u64 Z2886 64),(R u64 Z2886 64)⟩,⟨(R (R Z4008 u12 12) u76 76),(R Z7295 u80 80),(R (R Z4008 u12 12) u76 76),(R (R Z4008 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4420 u93 93) u127 127),Z7596,(R u71 (R u65 Z126 65) 71)⟩,⟨Z1224,Z5239,Z1224,Z1224⟩,⟨Z2171,Z6016,Z2171,Z2171⟩,⟨(R u64 (R u62 Z3279 62) 64),Z6842,(R u64 (R u62 Z3279 62) 64),(R u64 (R u62 Z3279 62) 64)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4726 u127 127),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1442 u84 84),Z5431,(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨(R u126 Z2393 126),Z6284,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3563,(R Z6946 u82 82),Z3563,Z3563⟩⟩,⟨⟨Z653,(R (R (R Z4817 u12 12) u76 76) u93 93),Z653,Z653⟩,⟨Z1754,(R (R Z5581 u93 93) u117 117),Z1754,Z1754⟩,⟨Z2672,Z6534,Z2672,Z2672⟩,⟨Z3775,Z7106,Z3775,Z3775⟩⟩,⟨⟨(R u20 Z979 20),(R (R (R Z4898 u12 12) u76 76) u117 117),(R u20 Z979 20),(R u20 Z979 20)⟩,⟨Z1931,(R Z5778 u127 127),Z1931,Z1931⟩,⟨(R u57 Z2947 57),(R Z6743 u104 104),(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨(R (R Z4042 u12 12) u76 76),Z7332,(R (R Z4042 u12 12) u76 76),(R (R Z4042 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4191,(R (R Z7499 u82 82) u116 116),(R u1 Z14 1)⟩,⟨Z1044,Z4961,Z1044,Z1044⟩,⟨(R u7 Z1986 7),(R Z5828 u117 117),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6774 u104 104),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z267,Z4508,(R (R Z7671 u99 99) u116 116),Z267⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z5306 u127 127),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R Z2236 u99 99),Z6100,(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨Z3376,Z6871,Z3376,Z3376⟩⟩,⟨⟨Z473,(R (R Z4749 u12 12) u76 76),Z473,Z473⟩,⟨Z1585,(R Z5487 u127 127),Z1585,Z1585⟩,⟨(R (R u112 (R (R Z2506 u80 80) u104 104) 112) u128 128),(R Z6358 u82 82),(R (R u112 (R (R Z2506 u80 80) u104 104) 112) u128 128),(R (R u112 (R (R Z2506 u80 80) u104 104) 112) u128 128)⟩,⟨Z3633,Z6998,Z3633,Z3633⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4840 u12 12) u76 76),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1822,(R Z5639 u117 117),Z1822,Z1822⟩,⟨(R u126 Z2813 126),(R Z6602 u99 99),(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨Z3835,(R (R Z7156 u99 99) u116 116),Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4271,(R Z7531 u82 82),(R u65 Z30 65)⟩,⟨Z1105,(R Z5008 u117 117),Z1105,Z1105⟩,⟨(R Z2055 u48 48),(R Z5863 u117 117),(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R u121 Z3058 121),(R Z6802 u82 82),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u7 Z315 7),Z4603,(R Z7753 u99 99),(R u7 Z315 7)⟩,⟨Z1370,Z5361,Z1370,Z1370⟩,⟨(R u112 Z2274 112),(R Z6176 u80 80),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3427,Z6893,Z3427,Z3427⟩⟩,⟨⟨Z519,(R (R (R Z4785 u12 12) u76 76) u93 93),Z519,Z519⟩,⟨(R (R Z1657 u80 80) u128 128),(R Z5516 u93 93),(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6412,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3671,(R Z7063 u104 104),Z3671,Z3671⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z4859 u12 12) u76 76),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1839,Z5685,Z1839,Z1839⟩,⟨Z2842,(R Z6680 u104 104),Z2842,Z2842⟩,⟨(R Z3918 u93 93),(R Z7204 u82 82),(R Z3918 u93 93),(R Z3918 u93 93)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4363,Z7577,(R u65 Z63 65)⟩,⟨(R u7 Z1149 7),(R Z5055 u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2131,Z5980,Z2131,Z2131⟩,⟨(R u126 Z3205 126),Z6821,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4692 u127 127),(R Z7815 u116 116),(R u7 Z338 7)⟩,⟨(R u20 Z1396 20),Z5415,(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨Z2344,(R Z6236 u80 80),Z2344,Z2344⟩,⟨Z3512,(R Z6927 u104 104),Z3512,Z3512⟩⟩,⟨⟨Z621,(R (R Z4803 u12 12) u76 76),Z621,Z621⟩,⟨Z1734,(R Z5551 u93 93),Z1734,Z1734⟩,⟨Z2635,Z6484,Z2635,Z2635⟩,⟨Z3733,(R Z7082 u82 82),Z3733,Z3733⟩⟩,⟨⟨(R (R Z964 u84 84) u87 87),(R (R Z4878 u12 12) u76 76),(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,⟨Z1895,(R Z5716 u127 127),Z1895,Z1895⟩,⟨(R u64 Z2898 64),Z6727,(R u64 Z2898 64),(R u64 Z2898 64)⟩,⟨(R (R Z4014 u12 12) u76 76),(R Z7301 u80 80),(R (R Z4014 u12 12) u76 76),(R (R Z4014 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),Z4440,(R Z7603 u116 116),(R Z189 u76 76)⟩,⟨(R (R Z1231 u84 84) u87 87),Z5253,(R (R Z1231 u84 84) u87 87),(R (R Z1231 u84 84) u87 87)⟩,⟨Z2183,Z6028,Z2183,Z2183⟩,⟨Z3320,(R Z6849 u99 99),Z3320,Z3320⟩⟩,⟨⟨(R u1 Z398 1),(R Z4731 u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1459,Z5438,Z1459,Z1459⟩,⟨(R Z2422 u48 48),(R Z6300 u80 80),(R Z2422 u48 48),(R Z2422 u48 48)⟩,⟨Z3569,(R Z6951 u82 82),Z3569,Z3569⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R (R Z4823 u12 12) u76 76) u93 93),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1758,(R (R Z5585 u93 93) u127 127),Z1758,Z1758⟩,⟨Z2677,(R Z6544 u99 99),Z2677,Z2677⟩,⟨Z3782,(R Z7116 u116 116),Z3782,Z3782⟩⟩,⟨⟨(R u20 Z983 20),(R (R (R Z4902 u12 12) u76 76) u127 127),(R u20 Z983 20),(R u20 Z983 20)⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5784 u117 117),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u121 Z2951 121),Z6748,(R u121 Z2951 121),(R u121 Z2951 121)⟩,⟨(R (R (R Z4048 u12 12) u76 76) u127 127),(R (R Z7378 u99 99) u104 104),(R (R (R Z4048 u12 12) u76 76) u127 127),(R (R (R Z4048 u12 12) u76 76) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4211,(R Z7506 u82 82),(R u1 Z18 1)⟩,⟨(R (R (R Z1073 u87 87) u93 93) u117 117),(R Z4971 u93 93),(R (R (R Z1073 u87 87) u93 93) u117 117),(R (R (R Z1073 u87 87) u93 93) u117 117)⟩,⟨(R u7 Z1993 7),(R Z5832 u117 117),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z3020 57),(R Z6787 u80 80),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z284,Z4532,(R (R Z7713 u99 99) u104 104),Z284⟩,⟨(R Z1337 u94 94),(R Z5311 u127 127),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2242,(R Z6116 u82 82),Z2242,Z2242⟩,⟨Z3384,(R Z6879 u116 116),Z3384,Z3384⟩⟩,⟨⟨Z485,(R (R Z4771 u12 12) u76 76),Z485,Z485⟩,⟨(R (R Z1604 u87 87) u127 127),Z5500,(R (R Z1604 u87 87) u127 127),(R (R Z1604 u87 87) u127 127)⟩,⟨(R u57 Z2518 57),(R Z6368 u82 82),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3642,(R Z7032 u116 116),Z3642,Z3642⟩⟩,⟨⟨(R u71 Z746 71),(R (R (R Z4845 u12 12) u76 76) u117 117),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1826,(R Z5643 u117 117),Z1826,Z1826⟩,⟨Z2825,(R Z6632 u99 99),Z2825,Z2825⟩,⟨Z3841,Z7162,Z3841,Z3841⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4299 u117 117),(R (R Z7544 u82 82) u116 116),(R u65 Z34 65)⟩,⟨(R Z1126 u94 94),Z5027,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u57 Z2089 57),(R Z5868 u127 127),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3071,Z6806,Z3071,Z3071⟩⟩,⟨⟨(R u71 Z320 71),Z4630,(R Z7769 u99 99),(R u71 Z320 71)⟩,⟨Z1375,Z5376,Z1375,Z1375⟩,⟨Z2282,Z6192,Z2282,Z2282⟩,⟨Z3446,Z6897,Z3446,Z3446⟩⟩,⟨⟨(R Z541 u76 76),(R (R Z4789 u12 12) u76 76),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R u1 Z1666 1),(R (R Z5520 u93 93) u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2608 u82 82) u116 116),(R Z6432 u104 104),(R (R Z2608 u82 82) u116 116),(R (R Z2608 u82 82) u116 116)⟩,⟨Z3690,(R (R Z7068 u80 80) u82 82),Z3690,Z3690⟩⟩,⟨⟨(R u65 Z854 65),(R (R (R Z4864 u12 12) u76 76) u117 117),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R Z1866 u99 99) u104 104),Z5696,(R (R Z1866 u99 99) u104 104),(R (R Z1866 u99 99) u104 104)⟩,⟨(R (R (R Z2873 u87 87) u117 117) u127 127),(R Z6704 u116 116),(R (R (R Z2873 u87 87) u117 117) u127 127),(R (R (R Z2873 u87 87) u117 117) u127 127)⟩,⟨(R (R Z3984 u12 12) u76 76),(R Z7220 u99 99),(R (R Z3984 u12 12) u76 76),(R (R Z3984 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4392 u93 93),Z7588,(R u65 Z70 65)⟩,⟨(R u20 Z1193 20),Z5205,(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨Z2151,Z5990,Z2151,Z2151⟩,⟨(R u64 Z3221 64),Z6828,(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4708 u127 127),(R (R (R Z7825 u99 99) u104 104) u116 116),(R u7 Z342 7)⟩,⟨Z1407,(R Z5420 u93 93),Z1407,Z1407⟩,⟨(R u126 (R u112 Z2377 112) 126),Z6252,(R u126 (R u112 Z2377 112) 126),(R u126 (R u112 Z2377 112) 126)⟩,⟨Z3524,(R Z6934 u80 80),Z3524,Z3524⟩⟩,⟨⟨Z629,(R (R Z4808 u12 12) u76 76),Z629,Z629⟩,⟨Z1740,(R Z5563 u93 93),Z1740,Z1740⟩,⟨(R (R Z2662 u99 99) u116 116),Z6500,(R (R Z2662 u99 99) u116 116),(R (R Z2662 u99 99) u116 116)⟩,⟨Z3739,(R Z7087 u82 82),Z3739,Z3739⟩⟩,⟨⟨(R u20 Z971 20),(R (R (R Z4882 u12 12) u76 76) u127 127),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1919,Z5730,Z1919,Z1919⟩,⟨(R (R Z2928 u104 104) u128 128),Z6732,(R (R Z2928 u104 104) u128 128),(R (R Z2928 u104 104) u128 128)⟩,⟨(R (R Z4030 u12 12) u76 76),(R Z7309 u82 82),(R (R Z4030 u12 12) u76 76),(R (R Z4030 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),(R Z4456 u117 117),(R (R Z7613 u99 99) u104 104),(R (R Z193 u76 76) u84 84)⟩,⟨(R u57 Z1242 57),Z5271,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2188,(R Z6044 u80 80),Z2188,Z2188⟩,⟨Z3326,Z6855,Z3326,Z3326⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4736 u12 12) u76 76),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5461,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u112 Z2428 112),(R Z6312 u80 80),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3575,Z6960,Z3575,Z3575⟩⟩,⟨⟨(R (R Z702 u80 80) u94 94),(R (R Z4827 u12 12) u76 76),(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨Z1762,Z5602,Z1762,Z1762⟩,⟨(R u20 Z2681 20),Z6560,(R u20 Z2681 20),(R u20 Z2681 20)⟩,⟨Z3789,(R Z7132 u104 104),Z3789,Z3789⟩⟩,⟨⟨(R u20 Z987 20),Z4924,(R u20 Z987 20),(R u20 Z987 20)⟩,⟨Z1960,(R Z5788 u127 127),Z1960,Z1960⟩,⟨(R u121 Z2955 121),Z6758,(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨(R Z4068 u93 93),(R (R Z7451 u80 80) u116 116),(R Z4068 u93 93),(R Z4068 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4239 u117 117),(R Z7512 u82 82),(R u65 Z22 65)⟩,⟨Z1077,Z4986,Z1077,Z1077⟩,⟨(R u71 Z2018 71),(R Z5836 u127 127),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z3030 57),(R Z6794 u82 82),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z292,Z4547,(R Z7732 u116 116),Z292⟩,⟨Z1346,(R Z5326 u127 127),Z1346,Z1346⟩,⟨Z2256,Z6136,Z2256,Z2256⟩,⟨Z3390,Z6885,Z3390,Z3390⟩⟩,⟨⟨(R Z489 u76 76),(R (R Z4775 u12 12) u76 76),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨Z1614,(R (R Z5505 u117 117) u127 127),Z1614,Z1614⟩,⟨(R u121 Z2547 121),(R (R Z6384 u82 82) u104 104),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3649,(R Z7051 u116 116),Z3649,Z3649⟩⟩,⟨⟨(R Z754 u80 80),(R (R Z4849 u12 12) u76 76),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z1830,(R Z5648 u117 117),Z1830,Z1830⟩,⟨Z2830,(R Z6644 u99 99),Z2830,Z2830⟩,⟨Z3862,Z7169,Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4308,(R (R Z7562 u82 82) u116 116),(R u1 Z38 1)⟩,⟨(R u7 Z1135 7),(R Z5035 u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2115 121),(R Z5872 u127 127),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R Z3118 u116 116) u128 128),(R Z6811 u99 99),(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨(R u71 Z327 71),Z4640,(R (R Z7780 u99 99) u116 116),(R u71 Z327 71)⟩,⟨Z1386,(R Z5389 u127 127),Z1386,Z1386⟩,⟨Z2310,Z6204,Z2310,Z2310⟩,⟨Z3471,Z6901,Z3471,Z3471⟩⟩,⟨⟨Z599,(R (R (R Z4795 u12 12) u76 76) u117 117),Z599,Z599⟩,⟨(R u65 Z1695 65),(R (R Z5528 u93 93) u117 117),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2613,Z6448,Z2613,Z2613⟩,⟨Z3708,(R Z7074 u80 80),Z3708,Z3708⟩⟩,⟨⟨(R u20 Z875 20),(R (R Z4868 u12 12) u76 76),(R u20 Z875 20),(R u20 Z875 20)⟩,⟨(R (R Z1870 u104 104) u116 116),(R Z5701 u127 127),(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨(R (R (R Z2877 u87 87) u117 117) u127 127),Z6713,(R (R (R Z2877 u87 87) u117 117) u127 127),(R (R (R Z2877 u87 87) u117 117) u127 127)⟩,⟨(R (R Z3999 u12 12) u76 76),(R (R Z7276 u99 99) u116 116),(R (R Z3999 u12 12) u76 76),(R (R Z3999 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4404 u93 93),(R Z7592 u104 104),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u20 Z1201 20),Z5219,(R u20 Z1201 20),(R u20 Z1201 20)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z6002 u99 99),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u64 (R u62 Z3266 62) 64),Z6835,(R u64 (R u62 Z3266 62) 64),(R u64 (R u62 Z3266 62) 64)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4719 u117 117) u127 127),(R Z7842 u116 116),(R u71 Z363 71)⟩,⟨Z1424,(R Z5426 u93 93),Z1424,Z1424⟩,⟨(R u126 (R u112 Z2386 112) 126),(R Z6266 u99 99),(R u126 (R u112 Z2386 112) 126),(R u126 (R u112 Z2386 112) 126)⟩,⟨Z3531,(R Z6940 u80 80),Z3531,Z3531⟩⟩,⟨⟨(R Z649 u93 93),(R (R (R Z4812 u12 12) u76 76) u127 127),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨Z1749,(R (R Z5577 u93 93) u117 117),Z1749,Z1749⟩,⟨Z2667,Z6524,Z2667,Z2667⟩,⟨Z3753,(R Z7091 u82 82),Z3753,Z3753⟩⟩,⟨⟨(R u20 Z975 20),(R (R (R Z4894 u12 12) u76 76) u117 117),(R u20 Z975 20),(R u20 Z975 20)⟩,⟨(R Z1923 u117 117),Z5750,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u57 Z2940 57),Z6738,(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨(R (R (R Z4036 u12 12) u76 76) u117 117),(R Z7325 u99 99),(R (R (R Z4036 u12 12) u76 76) u117 117),(R (R (R Z4036 u12 12) u76 76) u117 117)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4467 u127 127),Z7622,(R u7 (R u1 Z206 1) 7)⟩,⟨(R u121 Z1270 121),(R Z5284 u127 127),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2198,Z6060,Z2198,Z2198⟩,⟨Z3351,Z6859,Z3351,Z3351⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4740 u12 12) u76 76),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1560,Z5471,Z1560,Z1560⟩,⟨(R u112 Z2434 112),(R Z6328 u80 80),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3593,Z6976,Z3593,Z3593⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4832 u12 12) u76 76),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1787,(R Z5624 u127 127),Z1787,Z1787⟩,⟨(R u20 Z2686 20),Z6572,(R u20 Z2686 20),(R u20 Z2686 20)⟩,⟨Z3805,Z7139,Z3805,Z3805⟩⟩,⟨⟨(R u20 Z992 20),Z4935,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨(R Z1972 u104 104),Z5793,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u121 Z2959 121),(R Z6762 u116 116),(R u121 Z2959 121),(R u121 Z2959 121)⟩,⟨Z4092,(R (R Z7486 u80 80) u116 116),Z4092,Z4092⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31670 ok31670)
