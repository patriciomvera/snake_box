import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1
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
private def s20333 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 837768493180338228) (lf 155653) (lf 155653)) (node (lf 12416508041) (lf 5682227753418909384712) (lf 12416508041) (lf 12416508041)) (node (lf 7449731147) (lf 107764488405060) (lf 7449731147) (lf 7449731147)) (lf 3260711)) (node (node (lf 112709673787525) (lf 864791189650931766) (lf 112709673787525) (lf 112709673787525)) (node (lf 62126769446957) (lf 828755799051681800) (lf 62126769446957) (lf 62126769446957)) (lf 122060489244826) (lf 100064886947894)) (node (node (lf 12147925139) (lf 1080966173204283450) (lf 12147925139) (lf 12147925139)) (node (lf 12819325083) (lf 7674737324360576057356) (lf 12819325083) (lf 12819325083)) (lf 58830449360938) (lf 8633850931400998748188)) (node (node (lf 6375596055) (lf 112158239883340) (lf 6375596055) (lf 6375596055)) (node (lf 15235375299) (lf 7305676353091263610912) (lf 15235375299) (lf 15235375299)) (lf 2089207) (lf 85769960865820))) (node (node (node (lf 1335443) (lf 1026919677798449204) (lf 1335443) (lf 1335443)) (node (lf 90068884478223274941366282) (lf 7231790284410349322248) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 53331750412361) (lf 1071961172301643838) (lf 53331750412361) (lf 53331750412361)) (lf 3342663)) (node (node (lf 1433739) (lf 100062403919926) (lf 1433739) (lf 1433739)) (node (lf 1466419) (lf 7674701293364533772296) (lf 1466419) (lf 1466419)) (lf 6510329936) (lf 105558753935367)) (node (node (lf 10805764233) (lf 1144019866924777536) (lf 10805764233) (lf 10805764233)) (node (lf 1564735) (lf 7674737328758622568468) (lf 1564735) (lf 1564735)) (lf 110620845065368920025317422) (lf 819740900933943324)) (node (node (lf 53330676293649) (lf 125351171489876) (lf 53330676293649) (lf 53330676293649)) (node (lf 13893165251) (lf 7010528450110397169700) (lf 13893165251) (lf 13893165251)) (lf 140204243271870) (lf 864785691287486508))) (node (node (node (lf 11074183301) (lf 1053941275965423668) (lf 11074183301) (lf 11074183301)) (node (lf 97318390292645) (lf 6125012661583527231496) (lf 97318390292645) (lf 97318390292645)) (lf 1728595) (lf 85770967253020)) (node (node (lf 3288604689) (lf 1080963974181027894) (lf 3288604689) (lf 3288604689)) (node (lf 3557179428) (lf 999873891047030792) (lf 3557179428) (lf 3557179428)) (lf 57731139018789) (lf 119855827861588)) (node (node (lf 120407060603027) (lf 6845792328) (lf 120407060603027) (lf 120407060603027)) (node (lf 140200551866551) (lf 7305703369191469744150) (lf 140200551866551) (lf 140200551866551)) (lf 62129454063665) (lf 85768350007324)) (node (node (lf 12013854883) (lf 9371972930014716657754) (lf 12013854883) (lf 12013854883)) (node (lf 99739700883462732043010058) (lf 855775195645329446) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 3326217) (lf 1053936877918912556))) (node (node (node (lf 1122437) (lf 9371972909123995729972) (lf 1122437) (lf 1122437)) (node (lf 7449468967) (lf 6272631650169745866760) (lf 7449468967) (lf 7449468967)) (lf 2023647) (lf 94567060668460)) (node (node (lf 10403094675) (lf 102261024522298) (lf 10403094675) (lf 10403094675)) (node (lf 9076626847213796245654) (lf 7453232280287582666764) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 66527500755045) (lf 125353386246244)) (node (node (lf 15944663597068) (lf 1144039658134208584) (lf 15944663597068) (lf 15944663597068)) (node (lf 4362469408) (lf 828752501724708890) (lf 4362469408) (lf 4362469408)) (lf 679987) (lf 1144000075715477532)) (node (node (lf 12148056197) (lf 125352379465828) (lf 12148056197) (lf 12148056197)) (node (lf 43985633099788) (lf 7674737340853250474026) (lf 43985633099788) (lf 43985633099788)) (lf 3277079) (lf 94566053888044)))) (node (node (node (node (lf 77978150488493595035746308) (lf 864790089333997620) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12416589961) (lf 6272523563778688778248) (lf 12416589961) (lf 12416589961)) (node (lf 14027448523) (lf 111063023288394) (lf 14027448523) (lf 14027448523)) (lf 3244331)) (node (node (lf 7526974222789667537028) (lf 100061195862070) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 11216124835161333678096) (lf 7231916385199915925512) (lf 11216124835161333678096) (lf 11216124835161333678096)) (lf 1826911) (lf 100064887242806)) (node (node (lf 1237015) (lf 1026926274868215872) (lf 1237015) (lf 1237015)) (node (lf 855786745484361882) (lf 828747003763834900) (lf 855786745484361882) (lf 855786745484361882)) (lf 130857656139978) (lf 7527082315773431414812)) (node (node (lf 10671579287) (lf 9371972922318135263308) (lf 10671579287) (lf 10671579287)) (node (lf 55530505183301) (lf 891813892027105312) (lf 55530505183301) (lf 55530505183301)) (lf 8121139304) (lf 1080949680529866780))) (node (node (node (lf 872488965) (lf 98964100153396) (lf 872488965) (lf 872488965)) (node (lf 8633859947400709554314) (lf 666607518621007880) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 62128917192781) (lf 8781541999571487998020) (lf 62128917192781) (lf 62128917192781)) (lf 3178833)) (node (node (lf 1695879) (lf 981884782378696758) (lf 1695879) (lf 1695879)) (node (lf 3959873587) (lf 7453367386077380771848) (lf 3959873587) (lf 3959873587)) (lf 1859683) (lf 105562445234240)) (node (node (lf 1220745) (lf 105561170165824) (lf 1220745) (lf 1220745)) (node (lf 69823350956091) (lf 936830093333495828) (lf 69823350956091) (lf 69823350956091)) (lf 132507192090831) (lf 8043618171436002656284)) (node (node (lf 12953329823) (lf 128649974825044) (lf 12953329823) (lf 12953329823)) (node (lf 40136939708425) (lf 7010555471708161441828) (lf 40136939708425) (lf 40136939708425)) (lf 3162371) (lf 981879282807144492))) (node (node (node (lf 73735) (lf 981883681659109428) (lf 73735) (lf 73735)) (node (lf 97318390243469) (lf 693629116385280008) (lf 97318390243469) (lf 97318390243469)) (lf 6107586627) (lf 85769960259591)) (node (node (lf 11879456909) (lf 8412580091001303466042) (lf 11879456909) (lf 11879456909)) (node (lf 12148170917) (lf 5682272791614206427148) (lf 12148170917) (lf 12148170917)) (lf 57181383196708) (lf 8053751819)) (node (node (lf 6862900449933387776138) (lf 139646433132616) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 140200551833759) (lf 7305766419586253045782) (lf 140200551833759) (lf 140200551833759)) (lf 62129386946608) (lf 1080949679992668188)) (node (node (lf 1351717) (lf 1080983765390327898) (lf 1351717) (lf 1351717)) (node (lf 120410282221763) (lf 8781541983078813581350) (lf 120410282221763) (lf 120410282221763)) (lf 3260685) (lf 8634058105779951190060))) (node (node (node (lf 352267) (lf 1144013269855158324) (lf 352267) (lf 352267)) (node (lf 12819243183) (lf 7305649318299359805448) (lf 12819243183) (lf 12819243183)) (lf 1108007568218308758) (lf 98965106786356)) (node (node (lf 14161240211) (lf 1144016568389894202) (lf 14161240211) (lf 14161240211)) (node (lf 12416639157) (lf 765688909446594572) (lf 12416639157) (lf 12416639157)) (lf 66527500755017) (lf 131950724382822)) (node (node (lf 10537361549) (lf 139646433280072) (lf 10537361549) (lf 10537361549)) (node (lf 12953526449) (lf 828759098794573850) (lf 12953526449) (lf 12953526449)) (lf 2023603) (lf 981870488727535644)) (node (node (lf 1368103) (lf 9371999957110039068772) (lf 1368103) (lf 1368103)) (node (lf 114912724082829) (lf 891813893100847152) (lf 114912724082829) (lf 114912724082829)) (lf 3244315) (lf 1144008871808794668)))) (node (node (node (node (lf 1335429) (lf 8412580087702768582708) (lf 1335429) (lf 1335429)) (node (lf 101166211170440) (lf 7305541231908302716936) (lf 101166211170440) (lf 101166211170440)) (node (lf 13893198023) (lf 7674728344649111994430) (lf 13893198023) (lf 13893198023)) (lf 3244337)) (node (node (lf 385055) (lf 1080963973643829302) (lf 385055) (lf 385055)) (node (lf 11879686289) (lf 855785093397463048) (lf 11879686289) (lf 11879686289)) (lf 14967070927) (lf 102263641915450)) (node (node (lf 1252030385236402182) (lf 918839882737614912) (lf 1252030385236402182) (lf 1252030385236402182)) (node (lf 1532061) (lf 747678908983590932) (lf 1532061) (lf 1532061)) (lf 1957999) (lf 810733701679185948)) (node (node (lf 14966579351) (lf 1080976068808933452) (lf 14966579351) (lf 14966579351)) (node (lf 125907840311429) (lf 855771897110446112) (lf 125907840311429) (lf 125907840311429)) (lf 69826438225983) (lf 8633886968994110799916))) (node (node (node (lf 2483134469) (lf 918833286875807796) (lf 2483134469) (lf 2483134469)) (node (lf 1417261) (lf 6272568599774962565128) (lf 1417261) (lf 1417261)) (node (lf 62127843385361) (lf 8781560015069509140550) (lf 62127843385361) (lf 62127843385361)) (lf 3309935)) (node (node (lf 7600842271574581133446) (lf 1026920777444524086) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 12148170899) (lf 7453376393276635529224) (lf 12148170899) (lf 12148170899)) (lf 15772459235) (lf 9060483144)) (node (node (lf 1515657) (lf 1144019866925072448) (lf 1515657) (lf 1515657)) (node (lf 69823216705591) (lf 7453178242589612261398) (lf 69823216705591) (lf 69823216705591)) (lf 140203773485263) (lf 9371783744745506291740)) (node (node (lf 2617548835) (lf 128650914381908) (lf 2617548835) (lf 2617548835)) (node (lf 57729796874309) (lf 828755801064947750) (lf 57729796874309) (lf 57729796874309)) (lf 3260675) (lf 1144008871808401452))) (node (node (node (lf 1122439) (lf 1026919677798645812) (lf 1122439) (lf 1122439)) (node (lf 3288719403) (lf 828750301493461000) (lf 3288719403) (lf 3288719403)) (lf 14698569923) (lf 819749699509993516)) (node (node (lf 14026940553) (lf 981886979388538938) (lf 14026940553) (lf 14026940553)) (node (lf 1499191) (lf 828747003226963980) (lf 1499191) (lf 1499191)) (lf 125909249589412) (lf 1144034161448697946)) (node (node (lf 8043618172539877081226) (lf 119854821228616) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 9371810785588751483038) (lf 7674737329858134196246) (lf 9371810785588751483038) (lf 9371810785588751483038)) (lf 132507124760752) (lf 918820092736274460)) (node (node (lf 10773132750418740527108) (lf 125352379449440) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 8043708269824413548682) (lf 792726999885283370) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 3244303) (lf 94564845879340))) (node (node (node (lf 1400971) (lf 1144013269855305780) (lf 1400971) (lf 1400971)) (node (lf 16040452267) (lf 7010510420318724866056) (lf 16040452267) (lf 16040452267)) (lf 50033349713947) (lf 98962489376779)) (node (node (lf 46732801122323) (lf 102262635233338) (lf 46732801122323) (lf 46732801122323)) (node (lf 1515701) (lf 8781442889593360089100) (lf 1515701) (lf 1515701)) (lf 66528037642313) (lf 131950456012912)) (node (node (lf 2214846491) (lf 131949449314376) (lf 2214846491) (lf 2214846491)) (node (lf 5033746499) (lf 101165405372442) (lf 5033746499) (lf 5033746499)) (lf 135255098540210) (lf 85769960816668)) (node (node (lf 12282290339) (lf 128650914381926) (lf 12282290339) (lf 12282290339)) (node (lf 936861435992506508) (lf 7231979457584931782704) (lf 936861435992506508) (lf 936861435992506508)) (lf 3211553) (lf 8412535051706494795828)))) (node (node (node (node (lf 1597575) (lf 9371810779537410097204) (lf 1597575) (lf 1597575)) (node (lf 58827026571307) (lf 8781280757807751200776) (lf 58827026571307) (lf 58827026571307)) (node (lf 16040845519) (lf 7674737351848366751806) (lf 16040845519) (lf 16040845519)) (lf 3350935)) (node (node (lf 1302673) (lf 8633995060882726027318) (lf 1302673) (lf 1302673)) (node (lf 16174817457) (lf 936849886690279432) (lf 16174817457) (lf 16174817457)) (lf 17114587343) (lf 102262634921991)) (node (node (lf 1499287) (lf 1026926274868314176) (lf 1499287) (lf 1499287)) (node (lf 1482925) (lf 891813891221798932) (lf 1482925) (lf 1482925)) (lf 62129856897103) (lf 7527091322972686172188)) (node (node (lf 53330676293663) (lf 1080983764853276756) (lf 53330676293663) (lf 53330676293663)) (node (lf 125358017388676) (lf 891800694129475616) (lf 125358017388676) (lf 125358017388676)) (lf 69826371108926) (lf 8633895976193365557292))) (node (node (node (lf 13221568645) (lf 981883680853753908) (lf 13221568645) (lf 13221568645)) (node (lf 26941055082509) (lf 7453160220494521352200) (lf 26941055082509) (lf 26941055082509)) (lf 131955422773452) (lf 9060483083)) (node (node (lf 3288473613) (lf 9371972910223507357750) (lf 3288473613) (lf 3288473613)) (node (lf 12550824099) (lf 8781541966586139164680) (lf 12550824099) (lf 12550824099)) (lf 15772442787) (lf 9329115208)) (node (node (lf 85231410240267290920763402) (lf 112158239719496) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 140200686117047) (lf 7305649325995941199894) (lf 140200686117047) (lf 140200686117047)) (lf 1080995317913600174) (lf 8412580074508629049372)) (node (node (lf 11476967587) (lf 119854821277786) (lf 11476967587) (lf 11476967587)) (node (lf 468418346611163144) (lf 855785095410728998) (lf 468418346611163144) (lf 468418346611163144)) (lf 3211529) (lf 918828890037256236))) (node (node (node (lf 1122313) (lf 1144013269855109172) (lf 1122313) (lf 1122313)) (node (lf 3154468903) (lf 7453205256490795139080) (lf 3154468903) (lf 3154468903)) (lf 5704925204) (lf 94567060471852)) (node (node (lf 7674638256168252833928) (lf 102262635036730) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 105015777091751) (lf 7305631306099873546252) (lf 105015777091751) (lf 105015777091751)) (lf 57731273252903) (lf 9329115232)) (node (node (lf 15944730714125) (lf 125351171489864) (lf 15944730714125) (lf 15944730714125)) (node (lf 35738356162593) (lf 936831192845123606) (lf 35738356162593) (lf 35738356162593)) (lf 974931) (lf 1026906483659014172)) (node (node (lf 15369281699) (lf 128650914381920) (lf 15369281699) (lf 15369281699)) (node (lf 1679437) (lf 101166479114282) (lf 1679437) (lf 1679437)) (lf 3227925) (lf 8634103141776224976940))) (node (node (node (lf 42334217805837) (lf 8412553067204515938358) (lf 42334217805837) (lf 42334217805837)) (node (lf 1450033) (lf 7674593206973476683784) (lf 1450033) (lf 1450033)) (lf 50033282596890) (lf 98964099989515)) (node (node (lf 46732801122309) (lf 9371972912422530613306) (lf 46732801122309) (lf 46732801122309)) (node (lf 32439015923739) (lf 7231979437793722482700) (lf 32439015923739) (lf 32439015923739)) (lf 58830516477995) (lf 7527046286976412385308)) (node (node (lf 2080595991) (lf 1053954470104957004) (lf 2080595991) (lf 2080595991)) (node (lf 15235326147) (lf 7305649331493499338784) (lf 15235326147) (lf 15235326147)) (lf 8121147447) (lf 1026906485001322524)) (node (node (lf 12416508069) (lf 1080992561483350122) (lf 12416508069) (lf 12416508069)) (node (lf 5436465227) (lf 891817192172601406) (lf 5436465227) (lf 5436465227)) (lf 3227941) (lf 9371765743541136310324))))) (node (node (node (node (node (lf 286725) (lf 8412553066105004310580) (lf 286725) (lf 286725)) (node (lf 12416589989) (lf 5903588682303826657288) (lf 12416589989) (lf 12416589989)) (node (lf 6375989319) (lf 909835988728627270) (lf 6375989319) (lf 6375989319)) (lf 3309863)) (node (node (lf 112711552868493) (lf 8412580088802280210486) (lf 112711552868493) (lf 112711552868493)) (node (lf 62126769446929) (lf 7010528434717234380808) (lf 62126769446929) (lf 62126769446929)) (lf 122060489179290) (lf 981884783653765174)) (node (node (lf 10537312389) (lf 1144016568390189114) (lf 10537312389) (lf 10537312389)) (node (lf 12550758555) (lf 891789699013197836) (lf 12550758555) (lf 12550758555)) (lf 131407411962059) (lf 774704905868115996)) (node (node (lf 10805829787) (lf 1026932872072429644) (lf 10805829787) (lf 10805829787)) (node (lf 1613893) (lf 765699904562872352) (lf 1613893) (lf 1613893)) (lf 17114783927) (lf 1144000075715624988))) (node (node (node (lf 1597587) (lf 98962892193844) (lf 1597587) (lf 1597587)) (node (lf 102816082649251) (lf 7305577260705321746440) (lf 102816082649251) (lf 102816082649251)) (node (lf 62127843434569) (lf 7453376426261984362564) (lf 62127843434569) (lf 62127843434569)) (lf 3162443)) (node (node (lf 1695883) (lf 1053942375477051446) (lf 1695883) (lf 1695883)) (node (lf 3691421747) (lf 855758702970912776) (lf 3691421747) (lf 3691421747)) (lf 6510329888) (lf 105558753935371)) (node (node (lf 1319063) (lf 981890279936835648) (lf 1319063) (lf 1319063)) (node (lf 35738356244535) (lf 891794097059708948) (lf 35738356244535) (lf 35738356244535)) (lf 110621361578709332567638062) (lf 8633895967397272535068)) (node (node (lf 10625612834976808796176) (lf 1053967664244621396) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 113263053914246) (lf 7305676355290286866468) (lf 113263053914246) (lf 113263053914246)) (lf 140204243140798) (lf 864785692092792876))) (node (node (node (lf 13221666949) (lf 98964100251700) (lf 13221666949) (lf 13221666949)) (node (lf 97318390292621) (lf 828747002958528520) (lf 97318390292621) (lf 97318390292621)) (lf 6107603027) (lf 85770967351324)) (node (node (lf 5436088337) (lf 1144014369366933558) (lf 5436088337) (lf 5436088337)) (node (lf 3557179412) (lf 1071931485487693832) (lf 3557179412) (lf 3557179412)) (lf 57181383442500) (lf 125351037141003)) (node (node (lf 120409073885339) (lf 128649974677576) (lf 120409073885339) (lf 120409073885339)) (node (lf 140200551866543) (lf 891813891356016662) (lf 140200551866543) (lf 140200551866543)) (lf 62129789796432) (lf 1026906483658915868)) (node (node (lf 15235080355) (lf 1080983764853375066) (lf 15235080355) (lf 15235080355)) (node (lf 99740291179273090748661770) (lf 7453376409769309945894) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 3178765) (lf 94566053740588))) (node (node (node (lf 1187977) (lf 1053941275965571124) (lf 1187977) (lf 1187977)) (node (lf 7449600047) (lf 6493992579054663139336) (lf 7449600047) (lf 7449600047)) (lf 1826967) (lf 94567329103916)) (node (node (lf 14161191059) (lf 1026922976333430842) (lf 14161191059) (lf 14161191059)) (node (lf 9076653869361651826838) (lf 828755799320117260) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 57731273498697) (lf 125353654681700)) (node (node (lf 17594132365324) (lf 128649974825032) (lf 17594132365324) (lf 17594132365324)) (node (lf 12953575609) (lf 7010510430214329516058) (lf 12953575609) (lf 12953575609)) (lf 64877763379250) (lf 981870487116922908)) (node (node (lf 15369412773) (lf 1144039658134224996) (lf 15369412773) (lf 15369412773)) (node (lf 42336164282380) (lf 891806191687614506) (lf 42336164282380) (lf 42336164282380)) (lf 3293463) (lf 1053936878858616876)))) (node (node (node (node (lf 1106053) (lf 864790090139303988) (lf 1106053) (lf 1106053)) (node (lf 828759099600830600) (lf 6493884492663606050824) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 14027448519) (lf 114361558171728) (lf 14027448519) (lf 14027448519)) (lf 3260715)) (node (node (lf 7527046280383705464964) (lf 981884780365283382) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12953460911) (lf 7305703361494888349704) (lf 12953460911) (lf 12953460911)) (lf 69825498701915) (lf 1144014370239397942)) (node (node (lf 10256632915856606773254) (lf 105559961960512) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1581243) (lf 7305631310497920057364) (lf 1581243) (lf 1581243)) (lf 130857656139946) (lf 810733700471226396)) (node (node (lf 12819095707) (lf 1053954470105104460) (lf 12819095707) (lf 12819095707)) (node (lf 55531042054213) (lf 101165808025632) (lf 55531042054213) (lf 55531042054213)) (lf 991350) (lf 1144000075715772444))) (node (node (node (lf 1409359877) (lf 1144013269854912564) (lf 1409359877) (lf 1409359877)) (node (lf 8633913991695816810634) (lf 5682272789415183171592) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 62127843418129) (lf 936856481612562500) (lf 62127843418129) (lf 62127843418129)) (lf 3318163)) (node (node (lf 1433759) (lf 9371927874227233570870) (lf 1433759) (lf 1433759)) (node (lf 12282405043) (lf 7674728314962298044424) (lf 12282405043) (lf 12282405043)) (lf 6913040483) (lf 105562445381696)) (node (node (lf 1515669) (lf 1144019866924924992) (lf 1515669) (lf 1515669)) (node (lf 35738356211759) (lf 1071938082557460500) (lf 35738356211759) (lf 35738356211759)) (lf 132507192090799) (lf 837755299040804892)) (node (node (lf 10805813393) (lf 131948912361556) (lf 10805813393) (lf 10805813393)) (node (lf 57729796874311) (lf 792723701350400036) (lf 57729796874311) (lf 57729796874311)) (lf 3195139) (lf 1026915279751938092))) (node (node (node (lf 188423) (lf 8634058110177997701172) (lf 188423) (lf 188423)) (node (lf 11879686285) (lf 6125039683181291503624) (lf 11879686285) (lf 11879686285)) (lf 1794259) (lf 85769960259595)) (node (node (lf 14026940557) (lf 864793389882146874) (lf 14026940557) (lf 14026940557)) (node (lf 12148170901) (lf 7305586270103599759372) (lf 12148170901) (lf 12148170901)) (lf 125909316706469) (lf 9329115220)) (node (node (lf 8043492070650799079562) (lf 1026940568519524424) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 7084410014100092207262) (lf 7305793441184017317910) (lf 7084410014100092207262) (lf 7084410014100092207262)) (lf 132507191877809) (lf 85769960620060)) (node (node (lf 55528357404707) (lf 1144034160576233562) (lf 55528357404707) (lf 55528357404707)) (node (lf 129206375243971) (lf 8781559997477323096102) (lf 129206375243971) (lf 129206375243971)) (lf 3293453) (lf 981879284820557868))) (node (node (node (lf 614411) (lf 1053941276905127988) (lf 614411) (lf 614411)) (node (lf 16040468655) (lf 738665112659066888) (lf 16040468655) (lf 16040468655)) (lf 1794139) (lf 98965375320116)) (node (node (lf 7748434236364146507923) (lf 981886981401952314) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12953526455) (lf 8781415867995595816972) (lf 12953526455) (lf 12953526455)) (lf 66528037642341) (lf 9329115238)) (node (node (lf 10805813389) (lf 1080992560946430024) (lf 10805813389) (lf 10805813389)) (node (lf 869299194036617376) (lf 891813891624452122) (lf 869299194036617376) (lf 869299194036617376)) (lf 1859795) (lf 1026906483659112476)) (node (node (lf 30239724199971) (lf 1080989262948466788) (lf 30239724199971) (lf 30239724199971)) (node (lf 112713566560397) (lf 909828291610361904) (lf 112713566560397) (lf 112713566560397)) (lf 3277083) (lf 819754093060210740)))) (node (node (node (node (lf 1597573) (lf 864790091347263540) (lf 1597573) (lf 1597573)) (node (lf 101166882275464) (lf 7453115184498247565320) (lf 101166882275464) (lf 101166882275464)) (node (lf 14966972619) (lf 8191237178713918963774) (lf 14966972619) (lf 14966972619)) (lf 3309873)) (node (node (lf 81605370723245044590002182) (lf 100063611781174) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 16174686381) (lf 882806691161735176) (lf 16174686381) (lf 16174686381)) (lf 17114587355) (lf 102263910350906)) (node (node (lf 10671546515) (lf 918839885153534016) (lf 10671546515) (lf 10671546515)) (node (lf 1581237) (lf 765693307493105684) (lf 1581237) (lf 1581237)) (lf 62129856929895) (lf 8633886960198017777692)) (node (node (lf 14966841503) (lf 1144026463994839116) (lf 14966841503) (lf 14966841503)) (node (lf 125358017388738) (lf 7305793446681575456800) (lf 125358017388738) (lf 125358017388738)) (lf 69826908110942) (lf 810742498980167724))) (node (node (node (lf 2483200005) (lf 8633995059783214399540) (lf 2483200005) (lf 2483200005)) (node (lf 26941055131685) (lf 828744803935240200) (lf 26941055131685) (lf 26941055131685)) (node (lf 101553901283135817486237712) (lf 936857581124190278) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 3252619)) (node (node (lf 1187857) (lf 8634103147273783115830) (lf 1187857) (lf 1187857)) (node (lf 12550856883) (lf 7674737322161552801800) (lf 12550856883) (lf 12550856883)) (lf 15369789635) (lf 125353654517832)) (node (node (lf 828750302433935496) (lf 1026932871938015304) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 96114251527134608588390430) (lf 828750302432985110) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (lf 140203773485231) (lf 864776895194464284)) (node (node (lf 2885984291) (lf 1144042956669141076) (lf 2885984291) (lf 2885984291)) (node (lf 44535120437257) (lf 7305676356389798494246) (lf 44535120437257) (lf 44535120437257)) (lf 3293443) (lf 8412634126500250615852))) (node (node (node (lf 1237127) (lf 98962892390452) (lf 1237127) (lf 1237127)) (node (lf 3288719399) (lf 7010483398720960593928) (lf 3288719399) (lf 3288719399)) (lf 14698569875) (lf 837764098019508268)) (node (node (lf 11879587985) (lf 1026922976333332538) (lf 11879587985) (lf 11879587985)) (node (lf 34638307581975) (lf 7305604284502109274124) (lf 34638307581975) (lf 34638307581975)) (lf 15369535652) (lf 9060532320)) (node (node (lf 1286173) (lf 6845890632) (lf 1286173) (lf 1286173)) (node (lf 9371810785588483047582) (lf 8191246163922941165590) (lf 9371810785588483047582) (lf 9371810785588483047582)) (lf 132507124760752) (lf 8633995046589074866204)) (node (node (lf 10773348923200854310916) (lf 1144039658134208608) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 8634004080183119200394) (lf 8781442906086034505770) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 3260687) (lf 1053936877919010860))) (node (node (node (lf 1663115) (lf 837769591081353270) (lf 1663115) (lf 1663115)) (node (lf 12819226791) (lf 7231871349203642138632) (lf 12819226791) (lf 12819226791)) (lf 51683154083914) (lf 98965107032116)) (node (node (lf 29139004465157) (lf 1144016568389992506) (lf 29139004465157) (lf 29139004465157)) (node (lf 1581241) (lf 891813890684928012) (lf 1581241) (lf 1581241)) (lf 13282196226605860028488) (lf 131950724448368)) (node (node (lf 2214846487) (lf 1144046255204073544) (lf 2214846487) (lf 2214846487)) (node (lf 13356277955) (lf 7305766421785276301338) (lf 13356277955) (lf 13356277955)) (lf 2023543) (lf 1144000075715575836)) (node (node (lf 12282355879) (lf 131949449314406) (lf 12282355879) (lf 12282355879)) (node (lf 114362968260748) (lf 855780693203468336) (lf 114362968260748) (lf 114362968260748)) (lf 3244321) (lf 819754095073476660)))) (node (node (node (node (lf 1204363) (lf 98961684234292) (lf 1204363) (lf 1204363)) (node (lf 58827831877675) (lf 5682263782215928414216) (lf 58827831877675) (lf 58827831877675)) (node (lf 1712209) (lf 891817186803892286) (lf 1712209) (lf 1712209)) (lf 3211591)) (node (node (lf 1433745) (lf 918834387595395126) (lf 1433745) (lf 1433745)) (node (lf 16174686353) (lf 101164197412872) (lf 16174686353) (lf 16174686353)) (lf 17114587295) (lf 102262634921995)) (node (node (lf 12282159251) (lf 105559962058816) (lf 12282159251) (lf 12282159251)) (node (lf 1482909) (lf 7305793440084505690132) (lf 1482909) (lf 1482909)) (lf 62129856897071) (lf 819740899725983772)) (node (node (lf 35736342732817) (lf 119854821228628) (lf 35736342732817) (lf 35736342732817)) (node (lf 56629748359235) (lf 936836690403262496) (lf 56629748359235) (lf 56629748359235)) (lf 140204310388959) (lf 819749698234925100))) (node (node (node (lf 10000375941) (lf 98962489638964) (lf 10000375941) (lf 10000375941)) (node (lf 26391299309580) (lf 7674521149379438624776) (lf 26391299309580) (lf 26391299309580)) (lf 114912791199888) (lf 9060532235)) (node (node (lf 5435957261) (lf 100063612026934) (lf 5435957261) (lf 5435957261)) (node (lf 12550824083) (lf 7674755336560062316552) (lf 12550824083) (lf 12550824083)) (lf 1053967672365564066) (lf 139647037456456)) (node (node (lf 85232590831888008332066826) (lf 119852807913544) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 140200686117039) (lf 7305658333195195957270) (lf 140200686117039) (lf 140200686117039)) (lf 1144046262788145326) (lf 864776898415689756)) (node (node (lf 12013838499) (lf 1026940568653824090) (lf 12013838499) (lf 12013838499)) (node (lf 1663051) (lf 909828290939273254) (lf 1663051) (lf 1663051)) (lf 3227913) (lf 9371864818334892130348))) (node (node (node (lf 1188959098322862084) (lf 1026919677932896308) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 4228243499) (lf 7674566185375712411656) (lf 4228243499) (lf 4228243499)) (lf 46734747664404) (lf 94567060521004)) (node (node (lf 1543675923) (lf 1144016568389795898) (lf 1543675923) (lf 1543675923)) (node (lf 7010591510958326464662) (lf 720652913172807692) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 61029808136231) (lf 125353386098788)) (node (node (lf 18143888187405) (lf 1053967664244621384) (lf 18143888187405) (lf 18143888187405)) (node (lf 4362584112) (lf 828750302701420570) (lf 4362584112) (lf 4362584112)) (lf 974899) (lf 85768752758812)) (node (node (lf 125905692565667) (lf 131949449314400) (lf 125905692565667) (lf 125905692565667)) (node (lf 44535388921925) (lf 7231979454286396899370) (lf 44535388921925) (lf 44535388921925)) (lf 3162391) (lf 8855464070661142249516))) (node (node (node (lf 80999653353768227677749252) (lf 837769593094619190) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 35737416622125) (lf 747672311913824264) (lf 35737416622125) (lf 35737416622125)) (lf 122610245066955) (lf 98965375615028)) (node (node (lf 10182836931262867980292) (lf 102262635282490) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 34088820293674) (lf 855760901994168332) (lf 34088820293674) (lf 34088820293674)) (lf 60480320979018) (lf 774704903452196892)) (node (node (lf 4228112411) (lf 1080976068271833164) (lf 4228112411) (lf 4228112411)) (node (lf 13624729795) (lf 738678306798600224) (lf 13624729795) (lf 13624729795)) (lf 8523800679) (lf 9371972895929856196636)) (node (node (lf 11208532105) (lf 1144042956669255786) (lf 11208532105) (lf 11208532105)) (node (lf 7449747535) (lf 909831590682116158) (lf 7449747535) (lf 7449747535)) (lf 3309861) (lf 837768491569725492))))) (node (node (node (node (node (lf 155659) (lf 837768494790950964) (lf 155659) (lf 155659)) (node (lf 11879620745) (lf 6051162634893771505672) (lf 11879620745) (lf 11879620745)) (node (lf 7449731143) (lf 936857586492899398) (lf 7449731143) (lf 7449731143)) (lf 3162411)) (node (node (lf 112710479093893) (lf 864791190858891318) (lf 112710479093893) (lf 112710479093893)) (node (lf 11215908654132681342992) (lf 7305676339897124077576) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 120410617757850) (lf 100064618610742)) (node (node (lf 12147925125) (lf 918839882200711232) (lf 12147925125) (lf 12147925125)) (node (lf 105015911276699) (lf 7305586274501646270484) (lf 105015911276699) (lf 105015911276699)) (lf 131407411962027) (lf 9371720694350722990108)) (node (node (lf 12819112095) (lf 8634103159368411021388) (lf 12819112095) (lf 12819112095)) (node (lf 42336097181763) (lf 7305703374689027883040) (lf 42336097181763) (lf 42336097181763)) (lf 2023607) (lf 1053928082765594652))) (node (node (node (lf 1597603) (lf 1053941275965325364) (lf 1597603) (lf 1597603)) (node (lf 129205167022243) (lf 7453151213295266594824) (lf 129205167022243) (lf 129205167022243)) (node (lf 53331750395977) (lf 7674737355146901635140) (lf 53331750395977) (lf 53331750395977)) (lf 3195211)) (node (node (lf 1302663) (lf 100063611879478) (lf 1302663) (lf 1302663)) (node (lf 3959857203) (lf 8781505937789120135176) (lf 3959857203) (lf 3959857203)) (lf 53332622835744) (lf 105562176749632)) (node (node (lf 1237129) (lf 1026926276210622528) (lf 1237129) (lf 1237129)) (node (lf 35738356244527) (lf 8781541973183208931348) (lf 35738356244527) (lf 35738356244527)) (lf 110621361578709332299202606) (lf 819740902141902876)) (node (node (lf 10625756950164884652048) (lf 125352379449428) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 44535120453701) (lf 765702103586127908) (lf 44535120453701) (lf 44535120453701)) (lf 140203706269886) (lf 864785694508711980))) (node (node (node (lf 13221798021) (lf 981883681256456244) (lf 13221798021) (lf 13221798021)) (node (lf 11611234469) (lf 7305604282303086018568) (lf 11611234469) (lf 11611234469)) (lf 5704933443) (lf 85770967449628)) (node (node (lf 9731940489) (lf 864793387868880954) (lf 9731940489) (lf 9731940489)) (node (lf 29140413874196) (lf 7305577262904345001996) (lf 29140413874196) (lf 29140413874196)) (lf 57181383442468) (lf 9328967764)) (node (node (lf 120409073901723) (lf 131948912214088) (lf 120409073901723) (lf 120409073901723)) (node (lf 140200551866527) (lf 909828289865531414) (lf 140200551866527) (lf 140200551866527)) (lf 62129789796400) (lf 85768752660508)) (node (node (lf 12013887651) (lf 119854821326938) (lf 12013887651) (lf 12013887651)) (node (lf 120410416455883) (lf 7674737338654227218470) (lf 120410416455883) (lf 120410416455883)) (lf 3195149) (lf 1144008871808499756))) (node (node (node (lf 106507) (lf 1080962874132447284) (lf 106507) (lf 106507)) (node (lf 11879702699) (lf 828752500516749320) (lf 11879702699) (lf 11879702699)) (lf 2023623) (lf 819754097556504628)) (node (node (lf 10403111059) (lf 102261427175482) (lf 10403111059) (lf 10403111059)) (node (lf 9076653868811560468630) (lf 7010528436916257636364) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 66528037642343) (lf 128651921014886)) (node (node (lf 10805813403) (lf 131948912361544) (lf 10805813403) (lf 10805813403)) (node (lf 12953575601) (lf 7305658335394219212826) (lf 12953575601) (lf 12953575601)) (lf 2023651) (lf 8634058096983858167836)) (node (node (lf 15369281669) (lf 8855491123045232099428) (lf 15369281669) (lf 15369281669)) (node (lf 43985633050636) (lf 8781541985277836836906) (lf 43985633050636) (lf 43985633050636)) (lf 3326231) (lf 9371999926323713490988)))) (node (node (node (node (lf 1138821) (lf 8043645206227906461748) (lf 1138821) (lf 1138821)) (node (lf 101166882275492) (lf 828739306377019400) (lf 101166882275492) (lf 101166882275492)) (node (lf 14966989007) (lf 130854232637544) (lf 14966989007) (lf 14966989007)) (lf 3309867)) (node (node (lf 7527046286980976582794) (lf 1026920777310076982) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 16174686383) (lf 792708308187611144) (lf 16174686383) (lf 16174686383)) (lf 69825498701903) (lf 864793392365174842)) (node (node (lf 1252017190627065862) (lf 105561169920064) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 1532085) (lf 7305649324896429572116) (lf 1532085) (lf 1532085)) (lf 130857655943338) (lf 810733701276532764)) (node (node (lf 14966579355) (lf 112158239932492) (lf 14966579355) (lf 14966579355)) (node (lf 55531042086981) (lf 7231979448788838760480) (lf 55531042086981) (lf 55531042086981)) (lf 991336) (lf 810742496564248620))) (node (node (node (lf 2483101701) (lf 918833285667848244) (lf 2483101701) (lf 2483101701)) (node (lf 8633913990596238000266) (lf 5903633718300100444168) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 62128917192777) (lf 7674755370644922777670) (lf 62128917192777) (lf 62128917192777)) (lf 3342697)) (node (node (lf 1695903) (lf 1026920777310273590) (lf 1695903) (lf 1695903)) (node (lf 12550840499) (lf 882780300735184904) (lf 12550840499) (lf 12550840499)) (lf 7181475939) (lf 9060384840)) (node (node (lf 1319049) (lf 1053947873974894656) (lf 1319049) (lf 1319049)) (node (lf 35738356211743) (lf 828747003898052630) (lf 35738356211743) (lf 35738356211743)) (lf 140203907735759) (lf 8412553052910864777244)) (node (node (lf 12953329809) (lf 8053899348) (lf 12953329809) (lf 12953329809)) (node (lf 44535120453641) (lf 8781442902787499622436) (lf 44535120453641) (lf 44535120453641)) (lf 3227907) (lf 94564845682732))) (node (node (node (lf 319495) (lf 8855419039062914973748) (lf 319495) (lf 319495)) (node (lf 11611185293) (lf 6272613635771236352008) (lf 11611185293) (lf 11611185293)) (lf 1728707) (lf 85771236081692)) (node (node (lf 10805715081) (lf 864793391090106426) (lf 10805715081) (lf 10805715081)) (node (lf 12148056213) (lf 675616916899020812) (lf 12148056213) (lf 12148056213)) (lf 15369781444) (lf 119856096395354)) (node (node (lf 8043618172539944263818) (lf 119853613269064) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 9371810785588751548590) (lf 882787997316579350) (lf 9371810785588751548590) (lf 9371810785588751548590)) (lf 16175186128) (lf 1144000075715379228)) (node (node (lf 55528894275619) (lf 125351171489888) (lf 55528894275619) (lf 55528894275619)) (node (lf 129207314784459) (lf 828759099868315690) (lf 129207314784459) (lf 129207314784459)) (lf 3162383) (lf 9371927868729675431980))) (node (node (node (lf 1155211) (lf 9371999930721760002100) (lf 1155211) (lf 1155211)) (node (lf 11745452199) (lf 6272640657369000624136) (lf 11745452199) (lf 11745452199)) (lf 52232909905995) (lf 98962489376775)) (node (node (lf 1220629) (lf 1026922976333529146) (lf 1220629) (lf 1220629)) (node (lf 12953526455) (lf 7010555458514021908492) (lf 12953526455) (lf 12953526455)) (lf 62129454227529) (lf 139647305891942)) (node (node (lf 720662262378037388) (lf 128650914381896) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 4765294659) (lf 909828290133966874) (lf 4765294659) (lf 4765294659)) (lf 1859763) (lf 85768752857116)) (node (node (lf 10846928735012479320070) (lf 9372026978707803340900) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 114912724033677) (lf 101166881767472) (lf 114912724033677) (lf 114912724033677)) (lf 3293467) (lf 819754093865517108)))) (node (node (node (node (lf 1204359) (lf 8633941016587685855284) (lf 1204359) (lf 1204359)) (node (lf 101166882259080) (lf 7674476113383164837896) (lf 101166882259080) (lf 101166882259080)) (node (lf 16040714443) (lf 882809987549134910) (lf 16040714443) (lf 16040714443)) (lf 3244351)) (node (node (lf 1187979) (lf 1144014369366540342) (lf 1187979) (lf 1187979)) (node (lf 132504104607917) (lf 891813890416492552) (lf 132504104607917) (lf 132504104607917)) (lf 14967070879) (lf 1053944576715079738)) (node (node (lf 12282159251) (lf 981890277923520576) (lf 12282159251) (lf 12282159251)) (node (lf 1581229) (lf 7305703368091958116372) (lf 1581229) (lf 1581229)) (lf 69826572574827) (lf 810733702887145500)) (node (node (lf 1318945) (lf 119853210615892) (lf 1318945) (lf 1318945)) (node (lf 112163408068740) (lf 882793494874718240) (lf 112163408068740) (lf 112163408068740)) (lf 69826908110910) (lf 819749695013699628))) (node (node (node (lf 4630683653) (lf 918833288083767348) (lf 4630683653) (lf 4630683653)) (node (lf 26941055131661) (lf 7231799291609604079624) (lf 26941055131661) (lf 26941055131661)) (node (lf 132505178595533) (lf 999907975907491910) (lf 132505178595533) (lf 132505178595533)) (lf 3187075)) (node (node (lf 1140957193) (lf 8855464076158700388406) (lf 1140957193) (lf 1140957193)) (node (lf 12282388643) (lf 8191246156226359771144) (lf 12282388643) (lf 12282388643)) (lf 15369789603) (lf 9328967752)) (node (node (lf 1269787) (lf 112157031759944) (lf 1269787) (lf 1269787)) (node (lf 140200686117051) (lf 7305631311597431685142) (lf 140200686117051) (lf 140200686117051)) (lf 1144046262788374734) (lf 864776895999770652)) (node (node (lf 2886000675) (lf 131949449314388) (lf 2886000675) (lf 2886000675)) (node (lf 57729259970569) (lf 8781415882289246978086) (lf 57729259970569) (lf 57729259970569)) (lf 3318163) (lf 918828888829296684))) (node (node (node (lf 1368199) (lf 1053941275965521972) (lf 1368199) (lf 1368199)) (node (lf 4228259887) (lf 7231844327605877866504) (lf 4228259887) (lf 4228259887)) (lf 46734814781461) (lf 864785695783780396)) (node (node (lf 14027071633) (lf 102261427077178) (lf 14027071633) (lf 14027071633)) (node (lf 531458844581576742) (lf 6493974566855176880140) (lf 531458844581576742) (lf 531458844581576742)) (lf 61029942616135) (lf 9328967776)) (node (node (lf 18143888236565) (lf 131948912312392) (lf 18143888236565) (lf 18143888236565)) (node (lf 9371806279240076607646) (lf 891795196571336726) (lf 9371806279240076607646) (lf 9371806279240076607646)) (lf 16174940336) (lf 9371864809538799108124)) (node (node (lf 10773348927599370608644) (lf 128649974825056) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 8634058124478226456714) (lf 891813892698193962) (lf 8634058124478226456714) (lf 8634058124478226456714)) (lf 3293455) (lf 94566053838892))) (node (node (node (lf 1155085) (lf 837769591886659638) (lf 1155085) (lf 1155085)) (node (lf 16040452263) (lf 7305658325498614562824) (lf 16040452263) (lf 16040452263)) (lf 51683154083866) (lf 98964099989511)) (node (node (lf 46731190509573) (lf 8855464078357723643962) (lf 46731190509573) (lf 46731190509573)) (node (lf 1531963) (lf 909828289194442764) (lf 1531963) (lf 1531963)) (lf 1925227) (lf 139647305891960)) (node (node (lf 4228128799) (lf 139646433427528) (lf 4228128799) (lf 4228128799)) (node (lf 13624713411) (lf 7674737332057157451802) (lf 13624713411) (lf 13624713411)) (lf 8523817079) (lf 1026906483793362972)) (node (node (lf 819750800901554310) (lf 1144046255204073574) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 112713499443340) (lf 8781541988576371720240) (lf 112713499443340) (lf 112713499443340)) (lf 3277089) (lf 8633895980591412068404)))) (node (node (node (node (lf 1335435) (lf 981883680853655604) (lf 1335435) (lf 1335435)) (node (lf 58827831861283) (lf 6124985639985762959368) (lf 58827831861283) (lf 58827831861283)) (node (lf 53331750412365) (lf 936853183077679166) (lf 53331750412365) (lf 53331750412365)) (lf 3227975)) (node (node (lf 1695889) (lf 100062001266742) (lf 1695889) (lf 1695889)) (node (lf 132504104607889) (lf 7231979435594699227144) (lf 132504104607889) (lf 132504104607889)) (lf 1144036915530023070) (lf 102263910498362)) (node (node (lf 10134659209) (lf 1053947873035190336) (lf 10134659209) (lf 10134659209)) (node (lf 1417373) (lf 882786897804951572) (lf 1417373) (lf 1417373)) (lf 69826438324327) (lf 819740900531290140)) (node (node (lf 53328528777233) (lf 8053850196) (lf 53328528777233) (lf 53328528777233)) (node (lf 56630151028807) (lf 7305658340891777351716) (lf 56630151028807) (lf 56630151028807)) (lf 140203773386943) (lf 9371765739143089799212))) (node (node (node (lf 11074117765) (lf 1026919677798547508) (lf 11074117765) (lf 11074117765)) (node (lf 24741830492172) (lf 675614717875765256) (lf 24741830492172) (lf 24741830492172)) (lf 131955422773392) (lf 819740903416971292)) (node (node (lf 2214731785) (lf 1144014369366786102) (lf 2214731785) (lf 2214731785)) (node (lf 6863008549520194945170) (lf 909801898499457032) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 1876069) (lf 112159515000908)) (node (node (lf 87421711769747) (lf 6443139144) (lf 87421711769747) (lf 87421711769747)) (node (lf 140200686117023) (lf 747680008495218710) (lf 140200686117023) (lf 140200686117023)) (lf 1144045712696787118) (lf 9371810766343270563868)) (node (node (lf 15235063971) (lf 8634103167064992415834) (lf 15235063971) (lf 15235063971)) (node (lf 58829979623499) (lf 101166210678822) (lf 58829979623499) (lf 58829979623499)) (lf 3260681) (lf 1026915279752036396))) (node (node (node (lf 9740205138888510980100) (lf 8634103146174271488052) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 7449468971) (lf 720650714149552136) (lf 7449468971) (lf 7449468971)) (lf 5704810516) (lf 94567328956460)) (node (node (lf 1812111379) (lf 8412634134196832010298) (lf 1812111379) (lf 1812111379)) (node (lf 9076653869361651925158) (lf 7010501415318493364236) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 4353927054535982596134) (lf 125353654534244)) (node (node (lf 17594132414484) (lf 1080989262411497544) (lf 17594132414484) (lf 17594132414484)) (node (lf 4362584096) (lf 7305631313796454940698) (lf 4362584096) (lf 4362584096)) (lf 811091) (lf 1053928081825890332)) (node (node (lf 12148121765) (lf 139646433427552) (lf 12148121765) (lf 12148121765)) (node (lf 42336231399437) (lf 855777394668585002) (lf 42336231399437) (lf 42336231399437)) (lf 3211543) (lf 1026915281094344748))) (node (node (node (lf 81000833945388945089052676) (lf 837769594302578742) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 62126769446959) (lf 8781397851398063046664) (lf 62126769446959) (lf 62126769446959)) (lf 122610245001371) (lf 837769595577647158)) (node (node (lf 10182981046450943836164) (lf 1144016568390041658) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 34088820293658) (lf 8781505939988143390732) (lf 34088820293658) (lf 34088820293658)) (lf 60480320978986) (lf 8412490002516081475612)) (node (node (lf 6375596059) (lf 112158239785036) (lf 6375596059) (lf 6375596059)) (node (lf 15235342531) (lf 7305658338692754096160) (lf 15235342531) (lf 15235342531)) (lf 8523800631) (lf 1053928081826037788)) (node (node (lf 12416589991) (lf 1144046255204139120) (lf 12416589991) (lf 12416589991)) (node (lf 5302214727) (lf 104465953521726) (lf 5302214727) (lf 5302214727)) (lf 3162407) (lf 837768492375031860))))) (node (node (node (node (node (lf 286739) (lf 9371783757939645825076) (lf 286739) (lf 286739)) (node (lf 12416491657) (lf 6124949611188743929864) (lf 12416491657) (lf 12416491657)) (node (lf 7449862223) (lf 108864000032838) (lf 7449862223) (lf 7449862223)) (lf 3195179)) (node (node (lf 6346382602072256233604) (lf 864791192066850870) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11216124826914795126800) (lf 828759097586614280) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 999919527894007962) (lf 100064887095350)) (node (node (lf 810733704834072708) (lf 105558754000960) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 105015911211163) (lf 675621314945531924) (lf 105015911211163) (lf 105015911211163)) (lf 131407411765419) (lf 810733699665920028)) (node (node (lf 14966595743) (lf 1026932873280389196) (lf 14966595743) (lf 14966595743)) (node (lf 46734412161093) (lf 792721502327144480) (lf 46734412161093) (lf 46734412161093)) (lf 8121139304) (lf 9371999917527620468764))) (node (node (node (lf 7158066364012550996100) (lf 1080962874132201524) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 6862972516324592599178) (lf 7674512142180183867400) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 62127843418185) (lf 891820485338775620) (lf 62127843418185) (lf 62127843418185)) (lf 3293515)) (node (node (lf 1433735) (lf 1144014369366638646) (lf 1433735) (lf 1433735)) (node (lf 3557187619) (lf 7305793433487435923464) (lf 3557187619) (lf 3557187619)) (lf 6510215200) (lf 105562176798784)) (node (node (lf 1515671) (lf 9371972915721065496640) (lf 1515671) (lf 1515671)) (node (lf 35738356244511) (lf 909808495569223700) (lf 35738356244511) (lf 35738356244511)) (lf 140203907735787) (lf 837755297430192156)) (node (node (lf 10805829789) (lf 1144039658134208596) (lf 10805829789) (lf 10805829789)) (node (lf 57729259987013) (lf 8781415881189735350308) (lf 57729259987013) (lf 57729259987013)) (lf 1148553160883421374) (lf 94563637723180))) (node (node (node (lf 1105927) (lf 8412697181293080428596) (lf 1105927) (lf 1105927)) (node (lf 11611234445) (lf 7453178234893030866952) (lf 11611234445) (lf 11611234445)) (lf 5704933395) (lf 85770967498780)) (node (node (lf 10805715085) (lf 864793388674187322) (lf 10805715085) (lf 10805715085)) (node (lf 3557064724) (lf 666609717644263436) (lf 3557064724) (lf 3557064724)) (lf 55531914428452) (lf 8053751815)) (node (node (lf 120409073868947) (lf 8053751880) (lf 120409073868947) (lf 120409073868947)) (node (lf 140200551833775) (lf 101165136936982) (lf 140200551833775) (lf 140200551833775)) (lf 62129789599792) (lf 1053928081825792028)) (node (node (lf 15235113123) (lf 1053962167626055770) (lf 15235113123) (lf 15235113123)) (node (lf 129206509478091) (lf 891803992664358950) (lf 129206509478091) (lf 129206509478091)) (lf 3244301) (lf 981879283612598316))) (node (node (node (lf 221195) (lf 98964100399156) (lf 221195) (lf 221195)) (node (lf 11879702695) (lf 7231862342004387381256) (lf 11879702695) (lf 11879702695)) (lf 2023575) (lf 837768496066019380)) (node (node (lf 12013756563) (lf 102262635135034) (lf 12013756563) (lf 12013756563)) (node (lf 12416639157) (lf 7453250294686092181516) (lf 12416639157) (lf 12416639157)) (lf 62129454243913) (lf 128652189450342)) (node (node (lf 10537361557) (lf 8053899336) (lf 10537361557) (lf 10537361557)) (node (lf 106115691389105) (lf 828755800259641370) (lf 106115691389105) (lf 106115691389105)) (lf 2023635) (lf 8855419025868775440412)) (node (node (lf 8412526040113556504708) (lf 1053967665184194660) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 114912724082885) (lf 909820590197129258) (lf 114912724082885) (lf 114912724082885)) (lf 3162395) (lf 1080958476622889004)))) (node (node (node (node (lf 1204357) (lf 864790090944610356) (lf 1204357) (lf 1204357)) (node (lf 96768164659336) (lf 7231754255613330292744) (lf 96768164659336) (lf 96768164659336)) (node (lf 16040730831) (lf 7305793463174249873470) (lf 16040730831) (lf 16040730831)) (lf 3178801)) (node (node (lf 7527046286980775231620) (lf 100062403821622) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 12953460909) (lf 8781442887394336833544) (lf 12953460909) (lf 12953460909)) (lf 69825498701855) (lf 102263641866298)) (node (node (lf 1252030384766599174) (lf 1144019866924679232) (lf 1252030384766599174) (lf 1252030384766599174)) (node (lf 1532077) (lf 7305658332095684329492) (lf 1532077) (lf 1532077)) (lf 129207784521898) (lf 8412526031313100505116)) (node (node (lf 12819095703) (lf 1053954471044661324) (lf 12819095703) (lf 12819095703)) (node (lf 125907840311491) (lf 7305766425083811184672) (lf 125907840311491) (lf 125907840311491)) (lf 2089087) (lf 8412526040109193527340))) (node (node (node (lf 1409392645) (lf 8412634130898297126964) (lf 1409392645) (lf 1409392645)) (node (lf 8633913991695749628042) (lf 6124994647185017716744) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 53331750363153) (lf 909835983359918150) (lf 53331750363153) (lf 53331750363153)) (lf 3285391)) (node (node (lf 1695919) (lf 100063611977782) (lf 1695919) (lf 1695919)) (node (lf 12148170915) (lf 8781532959386884407304) (lf 12148170915) (lf 12148170915)) (lf 7181492323) (lf 9328820296)) (node (node (lf 1515681) (lf 1080969471739166784) (lf 1515681) (lf 1515681)) (node (lf 69823350956087) (lf 7305604289999667413014) (lf 69823350956087) (lf 69823350956087)) (lf 140203907735727) (lf 837755300651417628)) (node (node (lf 864779649745649808) (lf 139646433280084) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 57729259986953) (lf 855774096133701668) (lf 57729259986953) (lf 57729259986953)) (lf 3252619) (lf 94566053642284))) (node (node (node (lf 581639) (lf 981883682867068980) (lf 581639) (lf 581639)) (node (lf 792728653582860428) (lf 6493974564656153624584) (lf 792728653582860428) (lf 792728653582860428)) (lf 1728659) (lf 1144000076588236828)) (node (node (lf 11879456905) (lf 102260219117626) (lf 11879456905) (lf 11879456905)) (node (lf 828761849185206420) (lf 6272586616372495335436) (lf 828761849185206420) (lf 828761849185206420)) (lf 15369781412) (lf 119856096542810)) (node (node (lf 8043618171440365453450) (lf 1080983764853276744) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 9371810785588751548574) (lf 7453376400973216923670) (lf 9371810785588751548574) (lf 9371810785588751548574)) (lf 16175186096) (lf 8412634117704157593628)) (node (node (lf 55528894341157) (lf 1053967664244621408) (lf 55528894341157) (lf 55528894341157)) (node (lf 129207314768067) (lf 7010555475006696325162) (lf 129207314768067) (lf 129207314768067)) (lf 3211535) (lf 1026915279752134700))) (node (node (node (lf 1269899) (lf 1080962874669400116) (lf 1269899) (lf 1269899)) (node (lf 12819226795) (lf 828753600028393480) (lf 12819226795) (lf 12819226795)) (lf 52232909840411) (lf 98965106982964)) (node (node (lf 29139004465171) (lf 102261427273786) (lf 29139004465171) (lf 29139004465171)) (node (lf 1515703) (lf 792710507210866700) (lf 1515703) (lf 1515703)) (lf 66527500738633) (lf 128652189565034)) (node (node (lf 1302559) (lf 1144042956669141064) (lf 1302559) (lf 1302559)) (node (lf 5033730115) (lf 936849887898239002) (lf 5033730115) (lf 5033730115)) (lf 1728691) (lf 1053928081825988636)) (node (node (lf 10847144907794593103878) (lf 1144039658134372452) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 114362968260804) (lf 1071957878195994672) (lf 114362968260804) (lf 114362968260804)) (lf 3178785) (lf 819754094670823476)))) (node (node (node (node (lf 1335431) (lf 864790092555223092) (lf 1335431) (lf 1335431)) (node (lf 1400875) (lf 630578721601978376) (lf 1400875) (lf 1400875)) (node (lf 16040714439) (lf 8781532989073698357310) (lf 16040714439) (lf 16040714439)) (lf 3277119)) (node (node (lf 1187975) (lf 8412634131997808754742) (lf 1187975) (lf 1187975)) (node (lf 12953460881) (lf 909828288926007304) (lf 12953460881) (lf 12953460881)) (lf 140202699612319) (lf 1080966174479351866)) (node (node (lf 1237139) (lf 105559559405632) (lf 1237139) (lf 1237139)) (node (lf 1581213) (lf 792714905257377812) (lf 1581213) (lf 1581213)) (lf 69826572574823) (lf 9371756723147742019612)) (node (node (lf 53328528793629) (lf 119853613269076) (lf 53328528793629) (lf 53328528793629)) (node (lf 125357547602052) (lf 7674737335355692335136) (lf 125357547602052) (lf 125357547602052)) (lf 69826907979838) (lf 819749697026965548))) (node (node (node (lf 9463472261) (lf 9371864822732938641460) (lf 9463472261) (lf 9463472261)) (node (lf 24741897609229) (lf 7305586267904576503816) (lf 24741897609229) (lf 24741897609229)) (node (lf 132505178579089) (lf 1071965570348154950) (lf 132505178579089) (lf 132505178579089)) (lf 3219847)) (node (node (lf 2214731789) (lf 1026920778652483638) (lf 2214731789) (lf 2214731789)) (node (lf 12282388627) (lf 891787499989942280) (lf 12282388627) (lf 12282388627)) (lf 15772442819) (lf 9060679752)) (node (node (lf 50031738724379) (lf 1080976068271767624) (lf 50031738724379) (lf 50031738724379)) (node (lf 106115691372719) (lf 720658410730946582) (lf 106115691372719) (lf 106115691372719)) (lf 1144046262788374702) (lf 8043645193033766928412)) (node (node (lf 11208532131) (lf 139646433427540) (lf 11208532131) (lf 11208532131)) (node (lf 57729796874249) (lf 8781442903887011250214) (lf 57729796874249) (lf 57729796874249)) (lf 3178761) (lf 8633995055385167888428))) (node (node (node (lf 1630343) (lf 98964100350004) (lf 1630343) (lf 1630343)) (node (lf 7449485359) (lf 7305631303900850290696) (lf 7449485359) (lf 7449485359)) (lf 5704925252) (lf 94563637493771)) (node (node (lf 14027202705) (lf 1080966172667084858) (lf 14027202705) (lf 14027202705)) (node (lf 531458844581576726) (lf 828750301761896460) (lf 531458844581576726) (lf 531458844581576726)) (lf 61029942616103) (lf 9060679776)) (node (node (lf 18143888236557) (lf 8053850184) (lf 18143888236557) (lf 18143888236557)) (node (lf 1581121) (lf 8781541974282720559126) (lf 1581121) (lf 1581121)) (lf 974947) (lf 85768350105628)) (node (node (lf 12148056227) (lf 8053899360) (lf 12148056227) (lf 12148056227)) (node (lf 8634058124478159274122) (lf 909828291207708714) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 3195157) (lf 1026915279886385196))) (node (node (node (lf 42333143932933) (lf 837769592691966006) (lf 42333143932933) (lf 42333143932933)) (node (lf 16040583343) (lf 7453232278088559411208) (lf 16040583343) (lf 16040583343)) (lf 51683154018330) (lf 98965107179572)) (node (node (lf 46732801187861) (lf 1026922977675739194) (lf 46732801187861) (lf 46732801187861)) (node (lf 34638576050203) (lf 101164465848332) (lf 34638576050203) (lf 34638576050203)) (lf 61030076604459) (lf 774704902646890524)) (node (node (lf 6375612447) (lf 112157031825484) (lf 6375612447) (lf 6375612447)) (node (lf 14161584323) (lf 828752502127362080) (lf 14161584323) (lf 14161584323)) (lf 8121147495) (lf 8634103132980131954716)) (node (node (lf 11879637157) (lf 139646433427558) (lf 11879637157) (lf 11879637157)) (node (lf 114362968211596) (lf 1071953475720249392) (lf 114362968211596) (lf 114362968211596)) (lf 3195173) (lf 819754096281436212)))) (node (node (node (node (lf 1597579) (lf 98962489540660) (lf 1597579) (lf 1597579)) (node (lf 90067113590792198824411146) (lf 828743704423596040) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 62127843434573) (lf 8781587032269226901566) (lf 62127843434573) (lf 62127843434573)) (lf 3260743)) (node (node (lf 1302667) (lf 1026920777310175286) (lf 1302667) (lf 1302667)) (node (lf 8855301943827497320592) (lf 7305766411889671651336) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 53332689952801) (lf 1144016569262653498)) (node (node (lf 1237141) (lf 105561170018368) (lf 1237141) (lf 1237141)) (node (lf 864793395117523100) (lf 7453376399873705295892) (lf 864793395117523100) (lf 864793395117523100)) (lf 69826438324303) (lf 8412535038512355262492)) (node (node (lf 53330676293661) (lf 139646433230932) (lf 53330676293661) (lf 53330676293661)) (node (lf 12027736546106338197510) (lf 828755800930730020) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 140204243271902) (lf 837764096744439852))) (node (node (node (lf 13221601413) (lf 98962892292148) (lf 13221601413) (lf 13221601413)) (node (lf 26391299260428) (lf 5903651732698609958920) (lf 26391299260428) (lf 26391299260428)) (lf 131955422757008) (lf 864776899690758172)) (node (node (lf 3288473609) (lf 1053942376416755766) (lf 3288473609) (lf 3288473609)) (node (lf 1482805) (lf 936823496263729160) (lf 1482805) (lf 1482805)) (lf 57731139264581) (lf 112159515148364)) (node (node (lf 120407194837147) (lf 125351037141064) (lf 120407194837147) (lf 120407194837147)) (node (lf 105015911309471) (lf 7305676347593705472022) (lf 105015911309471) (lf 105015911309471)) (lf 1974385) (lf 85767544700956)) (node (node (lf 11476983971) (lf 1026940569861783642) (lf 11476983971) (lf 11476983971)) (node (lf 58829979639883) (lf 7231979452087373643814) (lf 58829979639883) (lf 58829979639883)) (lf 3293449) (lf 94564845781036))) (node (node (node (lf 9731907717) (lf 1026919679140855860) (lf 9731907717) (lf 9731907717)) (node (lf 4228243495) (lf 6125057697579801018376) (lf 4228243495) (lf 4228243495)) (lf 1728711) (lf 94566053412871)) (node (node (lf 1812127763) (lf 918836586618650682) (lf 1812127763) (lf 1812127763)) (node (lf 9076653869361651925142) (lf 738667311682322444) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 62129454243941) (lf 125352379449351)) (node (node (lf 17594132414476) (lf 125352379449416) (lf 17594132414476) (lf 17594132414476)) (node (lf 35738289045536) (lf 720660609754202138) (lf 35738289045536) (lf 35738289045536)) (lf 811059) (lf 85769960718364)) (node (node (lf 15369347237) (lf 1080989262411513956) (lf 15369347237) (lf 15369347237)) (node (lf 43985633099844) (lf 8781505956480817807402) (lf 43985633099844) (lf 43985633099844)) (lf 3227927) (lf 9371972904725949218860))) (node (node (node (lf 81000834017446539126980612) (lf 864791188845625398) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 35737416605713) (lf 6494019600652427411464) (lf 35737416605713) (lf 35737416605713)) (lf 122060489244874) (lf 100064618414134)) (node (node (lf 10537312403) (lf 1053944575440011322) (lf 10537312403) (lf 10537312403)) (node (lf 32438948806682) (lf 7453376395475658784780) (lf 32438948806682) (lf 32438948806682)) (lf 60480320782378) (lf 774704904660156444)) (node (node (lf 4228112407) (lf 1144026463994544204) (lf 4228112407) (lf 4228112407)) (node (lf 14161633475) (lf 747685506053357600) (lf 14161633475) (lf 14161633475)) (lf 7986798647) (lf 1080949679992913948)) (node (node (lf 11879637129) (lf 5534653800828964536328) (lf 11879637129) (lf 11879637129)) (node (lf 6375989323) (lf 891820490707484740) (lf 6375989323) (lf 6375989323)) (lf 3211559) (lf 8043618184630142189620))))))
set_option maxRecDepth 524288 in
private def p20333 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x162a68ac4590ab2162a689c4b50966009a0a1c1431a23112c2404d0f8a5e02c2686c0f702c1342e2c085a29a1312c42674d078b020cd4682c4930b45340e63883e09a03149c2a64cff854a0bfa67ec1b9045133ee21483e099f3067c0af4cf7895a140267ac44308f133ce03584010b9933c601f8088998b061c06a8cc499df09ac2a5840f0a7112462488ced889611fa0c4c18901ca0522675c5810b4106ee2b881bb004e12cc0f34ce982fe0b4c0854ce7861e33961888086999b12e4666403182ae00c22fbc269053d07460e885f70bc5180e3018bfa99c7324c1ca440b88160e8a670c52d0b3d337e298859e99bb12c42664cdb8a4e143266cc4ab098d331e0c9834a98af09a40c98cc68bf3064c62b41d3836608842fc81d28a5314a405845f1834a01f42e285f099af324c1cb4c5784ee315a66ac4b10a1d17662ec85c6995332a40d24031846e00c2669c2d10695334615282fa8bdf0aa417e44338b9a17ba1aac5cd08650d4e1aa830b06a532fe0868cbf02753326664834a999f0bd41a54ccb8376079a664c2770b3d32262c0859e8bc332242f08600994f01ec651c5c70b7716ec5dd405b82e20554015805a993b2eec2db85db0bfd18a63148bba806300c40d9807b0b96088264dc5df021932466488bba99270de41bb8570991b2eec64886008c1307442fcc5f90c11321606a843a82d700f40b58cca85c705ac04342db85b615a41714637809a323231ac0b7194518ce0b98c84843f01a410f463184be329a317c3ff193918b60b98cc88bff05cc64943c380ca326a02ec2590bfd0126024805c8273019c09c407f80ca01fa110c069044104ee033813a80f7019403d439f80d60f0a027c04f073d0436025810c821f012c087411180960442085c04b02150f0603583c080fb019403e462b88520f7a2d6c6330b5917e631985f88bb318cc2ec45cd8c6a17322d4c6350b51188e31a86228c33186431645fb8c5618c22fbc62b0bf517d631785f48b5718dc2d545b18c6e17da004c5b1001116b62d680088b5716ac00445a98b52002202dc0bd0092016a644c04d1911180606f804b0c0131960388c6498cf01c4633424580e209121e8c07307a1023e036808e811701b404543d380e60f4a0fac05503e908be038822e844f01c4113422980e208a2115c0710455311e0388c46845b01c4116408980da0222043c06d010d0236036808c81d301bc074414b80de052a0a4c06f0291053e037814e9873015461c41a38afe158a02dc1a300b5333625b8026994b02fc6524ccb818e01b41268086996f05ec02682d3196d2eee024805a968b1274305c44b090917ae30585ea8c072eec1698b448bcf18d42f345b3801216cc3014cc981b6042a624c11501d5174e0388c4888e311c42b141ef809a07ba049c5d30125331e06b8cc5881a02c2145c28b0161330e14680b09913096464446258c6e18921eac07307a90f5e03983d6994f05ec0338ca699830b4c0f64ca781be0b4c6534c9b805201fa314c5bb0c1110ce31484329927012408642f985f2158a2e6c5cd0125323664681ee805b0124016805a83db012464d862b0c0607b400380031925326e02485bf0bc6326a30bc62f0c2d32fe2ef85e88b9f002404985cf0b551836315860c997b063c16e4cbb84d614f2310c6190c4132e6135854c834732a40d14cb781be042a10fc2f7043d32d61348350996701a410f4c9f86520d6a305c62f0c15172e306862b0b95092603680c90492327a2d9c62b0b6517562ea809299630a941614caf89c21622656c2a906620bf2062c2a505f900de062803699570a9416046058c6a1812654c5f30b7718cc2dd4ca5809a3292653c04b0c253296015805a8b8b18dc2e24c87990e0a1a64fc03d010d17fe034804d036a327c11085ff0c0f18dc3034ca382e2055c650c09300fa173431a85c2806f01b401b80868ba31744049461d8c66187264fc1b503dd32761b8839e9937016c000810a993301cc64bc4090161184e30980928bbf18cc2ef46138ba6317408545b58b6a184a2edc6350bb53216025802d017a016c0498c850b6d325631785ea8c0305e408545fd8c6a17f22e7c6370b9d17be2f781a4829b01bc0a645af812617442d785df021917862f0862f0c01324e085805b1923176c31a85b68baf18dc2eb4c8b80e2322a62dc07318b5323e25684fa991b180c04985b50ba9322e137822a991306d40f64c878126183c642c6350b99320e2bd859482a301bc0a8434f8aea16221a6c34f01560d320e0c1c1038615c2640c11905c131fe2bb84e90b0d31f609b815c98f709e41ad4c7981aa06ba63bc44308e931d62be859698e7067c1ae4c7188361532637c4370aa531b65488a8105ee290a635c57118d3008401184ba98cf09bc1134c6584da08a221fc3cd07dd10e621c809d087d318e2be832f05a931860078023072909160dc8245044d317e039841106f60f5a1d1c0570745317631785e0837b028c0548026837706ec0de857098b7104c1eb4c598a9a15541358c57883202c262ac48b0949314e04b80a5035d31463d2830f1199313e05581ae989b078c2694c4b8816015c1b983a2989309c41154c47837e089a622c3bd09fd310e1de847881d303a40a54c418af2162a61fc58b0ab60b0261ec2810a9130ee154832305f530e60df826d03e92606213842d1301) (ReplayFast.packedGroup 6 0x140008bec800b01545de8053168e0064005839507ce3024023854b181a09840028d62885f01442178b0b15822a62585c42f075a370a217c05100ae2a542178c04800302fc12985cd0b5e16dc0008bba8c6f06d431b4ad3839e0b1a561c30f02911bc602a86f095830ebc605461f8c3e1b5c63f86d295272a6c1d38a92956b156c1614aaf876e2c8a30fc0df0941001630f861d18ba1744002810c95570e9c5554a4995860e9c55746db89d213bc36d46f180a2083a12fc25f198118c603580571646014c5828055161e011c288826109ae1004695812f0d4e2c2c0cf81731941059e0b383b50752301a0b3cbff075e3002070c0a5002a002c0b380e1061a041a06fc05700a218c406f8a95085f0edc60340fd82b603f21b3c36716ba056456c436782b6055456940df81be18c4217812b076e015c0298b55164604bc01580db193a2e62183c3cd0a11037e318805100ae2ad43788421085e04ac0978a2314ae014402b8053146e05cc06d805514ea02a405380a50b5e098412c825f04a62ae45428a9f151616741b3849d06a211ac18380df14891bc6028805700d6019c5588a4508fa172a318c42d0c620eac2c686f08b9306c42e44631875a0eac2108425085e106c05480a500aa01445608a9b1b8229ec6e3849d0a9a172c2ce8a490c622a8a6e3c3ab075a01440958a291b822b046e3812f1b7d371e0b9846b01b6037c0868a490bba11f43128abd06e20f022e5c0a5002a172c0a546e18886115a330c6610cee073c3704dc585a6184a2ecc5d91406056451f45d982b6055450040fd80fa176407e4dc380ae014454a83ab1535370602b805300a228f41d58a369b7f015c0288a5d0756295a61ac4ab09852b0602b8051158230d41db8ab495830eb41d58ac09b7b0c841724dbb8af6145c2c94db9865e31d2313c279041d18360b685cb862205422e4c2530c6d14860d8826103dd105e0de83a2843f105c1d1407b8b061682003c39f0a4217ec313400385ee08d400181390002001c2e540038bda325430685c9043e000c03d45cb84a2172a65fc44d070215c206fc17901be055465f40e182ce03826dbc4150a060e041e94db58aee161a6d9c5850ae136c61c58daf895a130a6d6c1190b0a369a6d5c55908b136a62c183390b45369e225847f06f611a26d2c38909de130a6d0c4eb1b3b13142ab858888ab157422a84c6848b12c466a82450a1136361e683f49a7b133c26680451a79361603c83e48d2f122c2394667895e13ea147c32f06b9077631e806d00e20a3c0ee824e8c7b18f434e86670d2e19f42bc869309ca1622333c01d014207d414c82f30c7a19f410681c91b0a078c69d86669b0b0a64179820d001a00746c2463d8c7a363415486cb1b3a368437786eb1b4715fc25785629b4301cc038850f0952158c2bf86ea9b3f0c842d04d9d80e601bc2208443090a1b3a6cdc2a90662359a571c23915c536661908d669b2f12ac2b14d958ad611a26c9c07300de120a6c8c4290941363e1c384569b1b18f43444d8b89d616226c4c33117bd19961c684c28c7b199431e4d87839e32aa31ecc410c791a0614c85548c7b0c5c31e46658cca31043404d858626079a6c1c5110b2919963328d7381ee3452332cc410cc92ebe0ef824e97530a8c1614b0995f608dc5d74add846e08cc57646d195ba08d45d44683895a1312233c3bd09f5118e256821b077a1402084c463021235d46b986890c9a0aa417e81370d9e01cc037844b024e121c37a848918e9118e19081091ae6118c23385a30d120cc437a464f895e18fe10d84fc824f01cc03781238896124c243411f80e601c466d41098d06049c091811f1aea35cc0848b090c7904266b9864f0d06049c091811f1aea0424584863e8c9f118c2338d751ae604243688d830c7a360419083310b46193a6c1cd73023e049c341812316111b4615482a50ccb0c4c332468388ce118c6bd8d7302121a0c1548d8106420cc42d186d08c7f15e4154863e961304dc036806f16b62b440ad8b089b0315e416b4d7f855204dc17e4d79887a0fca31fcd790c7d35f624584749af701cc037860a9af30c8c16b4d7786460d726bac06d00de047c091816c9ae719f4620869c9ae3110c22c4d6f8a4e154a6b6c09f012a06ba6b5c03f011535a628e8c829acf086c17d4d65838a071c2b845d580d209442ea40899a820c7404445a9809a06c42d44d6388020dc426d804e9ac334441eb4d5f817203045014d5d83160c1c0a440d381a60614058418781a6061c0584d5b89de13ac4b24d5989ca13a4270895c9aaf12b42634d5585020d6a6a9c4170b3d35465aa8b5709ae2cea6a7c37d0745172e11a807b0b9632ca6a6c17901be04e2291c4f70a4516be02585ae9a9708d40da8cb29a9301140134411836608dc659422184a206cc119822086f710441bd4d47860e319a6a2c5570b252f7e10d851517bd350e25584c481c303840a443998a2a1652122c27104890dee1bd83a287270e4c00983989a83032c0454d3f807e0fac69ec375072934ee15182c09a7315b42684d378916128a69ac5110b2534ce0f182ce9a630464697c58508d134b62c282de9a570a642a74d298ad6133c266804506ee0e52693c1d9004d349615582ce9a47161408c82de9a4312c42844d1f879a11fa68ec4b30999346e1e4847e9a3312d40134d178aea)) (q (ReplayFast.packedGroup 6 0x19405a81b504be171c03e83d904062de401681b10b7216ac1c283951725097e02b8ad9016a10820dac05715b202d40298b3500aa2df4015815306ce06d45c7817f04bd06d600a80a502920bd402b8d5d170206d411b820316f106d602a805716fa06d412c80b50c5232ca0f6c00100ae014c02d8b3501b601545be8009014a005465282530b6e18142ed8ce9171e07b40a9828515b20d9c6ae814917020bd46a542858002002402d805703da054c0298b3501b601545be8ca50b6e176c67485bf0b6a094c05f80970016021c118835d0509090e1db83b5172e0fb45c941ed80ae01545be8ca50b72171405f802b03da2e5c1218b93076a2e62121c0570032002c1ca83d907da01f456c41ed80ae0edc5cc41a5817a00ac64e405b8486002400080bd0056029c052805700aa17c40f6805b00ea056c24f85bb01be2f145ba82f305de2eec64685b705a6179c60c8ccf1a99016e12185f103da002400080bd0056029c052805700aa014c0238bbb0b6e16f42ed85e70bea06942f98bc516a22dd431681551a9a016c65b82d105ea0d5c1a58c188be7002400080bd00562eec2db85e700ae014c06f82f305e20bbc352866f0d0a1b5c15185f3165e36040b880dd02aa0c8c09c45f3817a00ac5dd85b70bb6025c02b80550016036c0b9861f02a605540438b65061e33a4062868e834b090c0f68009000202f402b849f06ce2c040b980df034907b6004805702d207b458083b7160517c600080ed0baf014c028813283db00040ad8169093e05cc00480bd0056029402b8055002a16ec06f8bc503da0524181830117c2306412c8cc083db015402b8bc502e602f405380a5002e0c4418e8317044e2f8412c8cc103da334c60c45bb82e602f430f449f8002015c0298b4316a22b2c06f849e82d3029404b8015001605a45618086893f029c02b8053002e056c3228311063a089c32c8b3f046a08dc5a082031671090e05380a500ae01540298015002e090c0b9817102ea05dc5a18b2f16922d4c2e58363060211f41a88149169e167418e8b57044e143459f84f71aa21b92210c02b0b750dbe65180fa8487090c054809708760f640048001017a00ac02b8053177616dc2dc85db0b8a03ec2108aca848702a404b843d0876002400080bd0056015c05380530016005c1f683e9177616dc2dc85db04860934672822706de2d2c210c0db0bfd0dbe015805700aa014c02383b5178e2d546178be301b60dba121c0bd00ae029c04b80470016005c37882930a96339411382430842127c6798c23076a30ba24fcc29076a30da210c26104b22f92121c05700aa014c59d8bc317662e745e4806b04ba1004319400980a2015c0298a3700022a540978a5702e6036c08685df0be6178c2da8c5d0bba002455980c301be06940a9815b0486284206fc49f01bd090e061805100ae014c51b817301b604342f185b518ba015453a8097008e002c043823108422a142eb8243085a108c545863904a6024a210c0c300a2015c0298a3702e6036c08685df0be61774303805514ea029400a806904b206d42d78cb308420bd40d2814902aa2912004c05100ae295c0548097087610f429f80090be200bc01a8a1107da2a9a2f8c3d90b8a014402b8053146e036c02a8a75008e03ec50883ed154e0fa42eb8ab1150a0dbe1b78a1e8baf025c00580870462015402b805114ea090c545825301820a1a07dc15b0be100261ec85d70b8a014402b8053146e295c06d805514ea029c023800b002e054c18e8a1d14220fb41f48aa7156200d41b780fb143e01ac00482bf150a06c41148a6919ba079a50fc069036a16aa50ec02f0be302dc03e4165814a00540b28301029106060ad85f081c3015c028818101c22a9a0c0ca1b155a0e9455f40e195660ec455b400181c2000402b805103022a4c54a418181c2015c02881810256288a0c0c00101c2060250dc3ab15551b061d28aac8c5f0e9c51e4181830201441d3812b14410606028812b145103860c083b501c2000402b816700ae04ac591461f99522eea30ecc25076e309a0c0c057000203845ff812b16350386000805702ce00041d483af02562c72002c0531699000600c800b072a001409586c10c3e038431783af0c5e0f6420180a9012e0154029804716522c4458383e707da10f40c08b27158e01ac1b8861d1ac62cac2a58001162d187605a806b00aa2c440538047002e186c30e86250b8a17441cf83c304b213d41188229162518be02883d9080601540238a27143a0f9c512837114521364317861b0c4a0f04235846f0b96286a360c0e100a20eb41d58a2881c3015c02880e10d822c845578a228d8304ac0024631843630ea217c05700a615ac2b2846887ff0c440a540e180ae001430f80a9012e014c21d83e702562c1458f818107fe015c0548097087604ac1f68ac507ce2c7c0288057144602d4014806500a62c1402a8b0f0152025c21d83d9087a011c0008b150a962c8c59284d70c621b4a002c3830c3e015c00c800b085e0e541f380051632038402b8c0309122dac241846f08ba1b02002c42f00a2187c0028a1f00a20064005839507ce2a5c1ec8a9b06e2014402a8a6f0806011c26c862f0c3618941e0846f01c2290a002c61f080610bc00c800b072a0fb41f380a9012e01540298047075e30245a38bbd15ee01ac0c080b5087a) (q (ReplayFast.packedGroup 6 0xa0c0c4e11b6905fe56e86d080ff106c03f4179875e286a0b9c4e11ab5034e13480d282d3137c6a14167809618b20b2c0b5078504361368c468217042c0328069047a195a085c657039e1b0a07ec55d08f103ee033806919fd0386257850081bf0ce403d40bf818e0b8a05ec56f05c102ee065808c812f124c68840418082041a048c38d1aad022627684e709e2278203fc3ad036901f603589690a2625ba035c5170a2a258a023c821127e03dc3a1403589be13b42758966805f257c6ac8958802b00a400a402d8df21bf41c686fa802f06fc6324015816a329a005c4b707961422004c1b703e9001e29a80af0a6d001601f80868003001c004805300a200041d4862e800301fc097805300a2001c00480010152029c04b8055008e005c0028a2f145a002c51a8015147610ec12183d907ce27fc51c802f02b60ff41b880fb0b86179c31183c1073e11ac27a85cb145603740b886350272096417a822f146100560038dc0800b014c1d683af16b20ebc029812f000a2cdc02982430152025c21d83d9075e00ac05e836f1599002e053805300a2005c034806500ce28c44ff8a2b048e0c0c11340078012000403f802d006a022400383ab025e36fc06f858d0dad001e09780510032002c003801514b601ac1ec8394802b001c1c1812f00a2092c1ec8015017e152c03e806b14ba136425386d280fb01541ec802f00ca036c0288047149629dc53d816714fa05cc0ad80b701f60dc426a86470b8e170c18e831b062216b431185cd0cb619cc34882a7073e098c6b34015805e036c02a8051002a292c53b80b701f60ff41b880fd0b86188c37083c0802b00bc03a80db00a201ac5278a591abe094c1fe8371012205e40bf8a3f14a6005430d804f09b2297200ac051008e00542e28a1f00fa29340a98d5c8123011c035802f00ea019406d8051002a184c0d882d30b8a287c529807d149a054c6ae85d880d700bc06d8284800f04bc06d805500a202ec1218a131406281c03583fd000e0244505400786e20ff412583d900a201541218a07025e280c0538017017e0da450b853f0a96136450c86d304c2001c353819f09ea13dc3238a09062208ba05dc12f01b601540288abb14f2296c1fe837102e604342f28621009e136455f4089806a00640058395006a0224016807f025e000406d805107b20fac07080bb14b605cc0b240bb800200bc016807f025e02ec6df817301be0602070c02d0012014450a83ab142d0246129810a81130f9c1254035805a01fc097800101b60024054809700a20384044809102e610ec1ec83e9006a283c0b2c15b04be287201ac0a9012e10ec1f483d902e6036c0288035074e06c42e280fb142d0226004802d01c202240b2807f025e000406d805500a2011c0d2816907fa07ac5398a5515122a741298173018237120f5c051074e29741d38051151a0e9c06d805500a207ac5388255021507ae060817301b6014402382530c260b4c551416980a205a20d2c07f01c2029c052836303d6069404b800b19cd07ae054809707ea10ea085c173021505a655483a715790226033806500d2029c0528051002a005c0448a0114120c0c113831d02910226033806b012e0144005816901120fa452341b18bba0432070c02d01c10696177834a82cb00b403f80090002038402880bf0a96292402880db00aa011c149820305e2134c0b28a7b155a29ac26d836d006a06c431d85b30a41059602883a70db6198453340bf8152025c21e409180a229541d38a5c805b01fc097800907520ebc0488165005a090c5ca402d82ca00241d7807f025e01545bf816500120004015807f01b602fc1d7812f15b600b41018b7a817f0594048807f025e002400081a5016a02fc56a41a584960f6409780a9012e07ac0d2853f087907ae1d78b86834b0ebc65282530b7e16d41438adb0462036c65285b70bb633a42dc85c5075e00ac00b807d046a05645af8b911a8e2e0a0b2c1650001059e20283fd17950246004800100fe04bc0b283ad075e2e6a016c1b100ca02d401685b70bb617f42d4810d073602440f7416581b60692085c0c10b5d01fe028816700fe370c54c407f80a2059c0048a930002014402981671466036c02a8a6f0012011c1218a0d005e092c1ec83e7152e0ff41b8810b14a201fc2ee8ce903d62a440bc8165148501fe032805500a229bc0538047002e18942e285ab143e0e7c0d88a8109ea29941148231048201fc05c8a8683d7059c028800100a6016c519410b805e019406d817301f602dc2e385c30bbe16b42e681eb02150a160b980fb04bf326c2e3424b8152025c21d4243812e002c1f6808882cf0024054809700ae0eb41d78243016a059c6058af707da10ea121c00100562eec00483af075a000401580a9014e025c02b805500a6011c00b85b70b72188c2e28167177a2d1c60580db08760f641f383ed18122bdc1fe8371073e01fc50f84f5046208a45ec405b81b60432004c0570012090c0b380090002015c121805b005602a40528097002a301c1db8c0508760f641f68af3016a2eec2dc85c500fa054c0ac8c5316d60c2c0a44243825e016a0f6c28106c106d630e83b3076a30ca045c203099d016e004800100ae016c5c481ed170a06d41258057012e002c0458243173106d602b8053166a036c02a8b7d0056011c00c800b15b2) (ReplayFast.packedGroup 6 0x106c0d246f1833e0d82369ccb90aa901de18880770c3e345c1dd87850d1e1e0230fc6390f1501de18580770c3e24c41dd892d0d1e24a230fc6d301ee01dc30f8ba91b5a22ba30fc0f70c3d1b4e18583bb0da6206440a868f10251b4e01683c507761bc436988550d1e214a369c19f078a1b4a378c859033e1b4e253841b0d5b153465d855480ef01dc35680f708b211742b083830c8a0b12356cd17105631fc43446078722349a03bc077061e181c32081430e261c040e786ad07161d1a320c3110eed181e3038077061e190418883bb0da61bc40e78d5707161d2a378c705191e147437f46d38e2e323c28e87108c83050c3bc460780ee181c0a186408d6f0d8413c85548c0f01dc30386b6873712b41cd854c8c0f0c4438b86070e0d1ade188870e80ef0c3c03b86b71ae6279c3f186d1839e0a9a2dfc5bf05891ade187807701ee0eec35b86d10da62b4c07b8ba90f3a1a3c3cb46d38da203dc1dd8ba911721a3c45846d181ee0eec369830b0da22b4c3d246d1856603dc36886e58f5e1b6e1c5845c8da71b4c36bc30b12491b4e15983bb0fba1b4607b82c70586157c2808217046e08cc686835b026a0c84184461f8c3e090a361c2c7058615842ad845b0982162235bcd7300ef01dc436885d10d6181c41246a78ade0c22342c29b198501de1dd80770d0a1a4418588090d4b13bc6d846858616204203bc3bb0d0a01da348cc8f10e214744334685991e144432b88590a3a214a32bc19f18e2129a03bc3bb10c21a3c42d402d861e00b430983110d2201dc32b86fb0e361d6434b870a8caf0c3c016869100ee184c34286570f82228c34b89a28caf0c2c1dd865712321e8c35b89108caf184c1dd8657134a229434b87c28caf1a9464785110b4a0c8432b835a8d4b2684361889e8d0b00b434880770c2620f441f87ed108619862bf8cae80ef0c3c016831100ee198434287530e021df43bb838d039e3362342c3bb0c260c4435387790d0a1a9437c46a78da21a1435386f88da31dd438f86c38afe162a330c31107761c2438986850e1d01de0168613061e01dc36180f707761b443698ba90cc21e62369cba911311b465d488b28d870c3c01680770c260eec6b980f70d861a145d4889a8d8703dc334cba9116d01de1dd86690c260bd41dd8077106a1a1442f439b8a2213ea03bc39b00ee19ce62087f0873720c40c0882e805b0c44016839b0ec21d741dd868f0eb50e6e348830f005a0e6c3e0897900f221041dd89a3039e08fc33983e087371a44016830f0735104601e808e87370eec361839b082118263048c8e87370eec34787bf1342073c647851112ee01e41f0839b047d1b0e3c6882d107a1ade03c8c8f0a22340a208c97f0f8a269c03c81cf191e0f8411f851107350f8e41e8c8f0a3a20fa016c311061e10441f1802d0ea61c0435b86910eed1ade0e7838d0d5b131c255877c805b1a4401646398f0618d62bb858a805b0c3c1888411005a0eec31a83bb0eaa1a3c3a8402d87761be437e802d0c711a9e3a786a58e321a5e0e78d3a8c6b02443bd868f0ee90f8e1dd87170e261a3c3884091871a33dc1f1823701211046348830f082218d407b86970d4a2b4c4c2469781ee1edc3ec838d08b918d61dd86910cd110463488411061e1a9c07b869700f2343409a848106fe18d234bc3bb0d2e1a3c56989828d4f0eec35386850fbe1a3c3eb46a787761eec34787b48d4b01e430f8d0c8d2f2b4c4c4441188221a462dd86348d1f12bc28e84fa8d0b0e3431ccc8f0a2231c41ef407780ee33da208c30f06161042304c5111a5510461dd868505ea1a3c31c8077871a323c12e83e3012201e403b81b30c12104231cc3bb0c7220da347c811105e1e3c03c861f19f22142342ccf709fe20bc3c7851100f208ec1f0839b84f20e6a339c2790c3519be20a80b084830904114423d80f208f2334c79110ba20cc330c38d0cb701e41f14659854618a232bc2790a9d0a3e0cf828e8c8f144464446458392134a320c58b0ab215d42c68c3f08ae13043bd463b98821fe231cc82f1062147464744bb870212ea31ac3d30c671024317c4150a9918b6190835a8c53072416046238b760f4a30fc1351a21187622981470901186e20d85548c270d042c185a2836f06dc22d460789de0d3a302c511191d17fe03a8cf88bfb16042b845f587ae10241fb45f389d613b44b645f180021ada054c18b06a1006600c80a88bcf113401345d98afa0cbc2ca45cd8af216222e5c1a7016102a605483d68b8f03dc65845c5882a09c42e240fd81fa14022ddc3810b75090613282408b8b08bc01283d68b7f158422c45bd8f0a0d0462087228b770dd426645b9997e0f5a2d9c0f70b5f067c0b145ab8956137c26145a9888614de25582a3034514d60fa82108a43145428e896489b7110c34b449f804e0aec210c44f0ae1101608b846887d3113c08d8d2e8787067c25143c1865223da035c06b12d50e6e20d8552870b03dc22c436f81ee2ea21b6c55f05850da63c480f713690d9e28b8c8286c70e441fb42e381ee0b0a169c4e913990a9e07b82c6850b0004334426d83be134a131c1df099d0986138855084bf03dc22e425580021902129c0010d59092e21684a68487067c0ae424184e2153a0f7c19f125d07ae1498554837f11640dbc561058506c60c48468834b067c253400384aa)))) (q (q (ReplayFast.packedGroup 6 0x210642b8cab11e120fe1bf83d0907b213c65588ea906f1b943d74833864234b2418c2770a791fc63f887e8885f240c19188c2880b15942b58405085d20be194835c905b12c4690850f03721f92409c8130f4910be0de842f004d2096205821f0aa10f4e229814107a61bf424243d388fe12041e98141037904fe09f84808fa715543e9854e8f83239c65588428f2f1e5c3e04815865221ca409c887119a366c4964811845a1f9469047f9923e0ca447347f5900a086c43547f193f6086c48147ed87560edc54a44218b0a10823f2c50f0a56089a3e3c7c7083206340a0849c8fbf0abc15880268f9b1a442c540a7856a1f32052c055014e02923ecc11702651f5e04d809d0a791f4e207843a8fa30e541b98d308f9b0adc01347c9881a10ea3e3c419168a02ac29e47c58ab2115a3e0c8cd0662221a3dfc2dd05c2063c1a841a7827a03fc0d3816c8f77161422782b70ae11ede2cc8c83138a122c4eb47b591e21b0c47547b18b0a32023d1c90319fe21c23cec11905b51e66463833111011e5e197832910f91e4647388eb11be1b9446c45cb86520bea0d5c1ab0b951e3e0c283508f1b05440b64787854a0a8c43b477b8962098a3bbc9131246247c372890c8edf0ca41b340a580a602941a882da8ecb073c6d0475d8fc2073c433475989c627ca3a8c38d0ea11d563f381cf10dd1d4e19783668ea30e2c49c4343868614bc2d0474f82d224a237cc4af09f918161de86048c4f122437c42d583ae078401341e985aa0d6c0f48626898330fc37084c10b191d1e24485110b4d1c8e6aa89b48e3f0e341c589368e37351427e4719895a13f2389c1cf05811c462718d428e1f0e346d7470b815a10ea226c44d0bf91c2622685708e0b0a042a347018502151237fc1c90706134a37ec41307a51bee20d848909411be6288859e8dcb110c6c740fd877a03f2361c4431af90d8e0f284d28287124c0a14085810a0d8a35bc9b7136235a44d646a580da01cc04a80a31af11a462ba85790aee22f2339c4af0a2613f2334c4f109ce219a217c0a5093a10ba333c4f11045198615c82bb004d195e2168c3c8c8f0c842d145f58bea0fd2321c37507a5190615c84b50ae118ce25a84168c13157c16044fb8a2a13ec2ab85948bdb03dc12145bd85021bc22d4c239058d16962d284eb09e2256a2d2c9e509de25aa247c48b0b2d0f562048622873712d426641db807603240434139896a0764267410b956a162a03bc4b503b6133a016c07919f10066016848f00ee00644d189b1021626cc309839a821715d42c484ef1285041e197835a803300b4247810700ee00b41ea80190a22042a00cc6330031041e016848f00ee041c1dd8139136e1a3c4d6435585660c2209cc1811a2e26ba083c077134e345c4d24077805a123c01681070c2601dc09c83550b4a27c445f85a9138d169608380770c2604e418885810b46345407b85bc86ab279c6b986408273217443588630cc21fd203bc077005a123a03bc355005a041c2f681390c260eec00c85110622323c03b80f71ae619a200cc3d706ea006403985a506860d1405884370aa603241fb4355820e0eec1aa86130ce6217a2f6c107005a0f561ea81398b023382083c02d0272041c1dd85ed06221dbc26d87648bdb0c443c344bf897e158a2c8c38d08ad14961c584568a3f01141cb4139805a123c09c417d8a3a15ec2c94139861e041c01683bb027205f468b84db06221dc20bec3bb1a2e147c647851d138904e61dd85910c1204e4188878a8273110c29f82f50c86323c67b86c304ba03c42398cf5080e05f409c85ed0bf60604292464386221dea304c9cb13821f34303c1cf187d16461888716820f00b42478107005a0c3c30380f7077618242c88ad30f92136c3e9460993d22b4c3f246078776212c43684db10a916464de84db139d0f8e03c8162820f00b4247830f07c600b408380f707761644647851d15a60eec3e884db0f8d16461dd868f1376136c4e6451f93a2136c4df41078b22147c18783e3005a27bc07b815318be0eec647860707ae00940118013020e079c3048643039e355c586838b09aa25a2321c0f70dc918263418db1039e1ec2303c3bb191e144421a854c8b2335cc1f1451f805a16421f1c02d0a3e0eec247869107c5147e18583bb0a3e323c28886a51012195c40f45918c660f5228fc02d07760f8c247c5bb0c660f5a1f1c84710c2136c428439b934626a4451866113610d563238c8e82170eec08541bb828a0d1424085670b45042e6478667134100b60168581012e0c042d140778cce1dd2016c02d0c3a0c3c03b810b06aa0c4432183c5079201cc13f81bb0d590d5603b810b02861d843ac875f0aea1624270875a8217042c03b8073061e00b430e8253079209fc1aa81bb87ce13342b5856d0aca07940dd435584a609fc0a985550492181c1fb427f89a6133c1c88d188433106c35b410b87760c3c01680770736042c10c83bb04fe0f8c1aa830b12390d5624781cf0d0613bc1aa448f861624621f1c30b123d0d56185890684ff1ef43e086090f4508661dd830f005a01dc1cd810b0616202a085c3e307b214fc0858d171361042e37c810b1a2e2694363899d039e33dc647819f09461a0c6ab82190a3e129c247859107620d5413f835e8df3345c3e143e387c621021cdc9b3134e267c185839b1242) (q (ReplayFast.packedGroup 6 0x28361a5831514052826187829e9407028404f863d069505fe127817f0cc5218618986aa8d3f07ec430468d80e201bc1a083548cfb0ca46414353814200740fa80a3013e01c40378a6d1482280c29e8a010ada0d4c53889e906120bdc346867d065e1a7a501c0a1003a07d40398a7700e213dc53e84d50a1a1b9a500c07300e2143a27bca6d09ee29f24ffc071150127a618a830b0c7927365048a61047229fa4e0c2f7153d26f637589b38dc6138c35c44878896121a15ecab909ae29d2011c02500460af23c8c4850f2211fa4c9c07100e633524bbc493191107fe0ff8132926f24dc421493d8392085249bc38d10691d0649e80f70e810fb61f68cf0925707d4105490781ee1d2a465c49919c1231e3b880f7133922ce297854e91470724655489f8afa0cc42ca488586460d6a0d8c1b1090d0dfe1bf847b07ad216e2888d9e908f073c6ce48418a22150a052c0a5004d061e20c81868f7f160424d85a282b321040ac87be9083056c3df483d97f213645dc48139256232c1988884809302d402447d7800e14e420c85a2845f09c411747d18712130a3e3c7c7178613545e547c789b2135c61847bf95ae0554568415982b22d6a3dac6e30cc6073c33d47a39aca089a321cd6518cd102620486428f2306340a4428984a20a221fdc40707f6128202dc5df00b51e361e684848eef0bc40f18139189a133c16783790086040401343818ad6120424283810df91c2e2c0859f09260f4620983d08da713343f283e70f191aee21e83c707e91ac614c85550a9e133c20784b10a7a09d4179820c8d2313941a74183808a212a0b8c49319d904ee0c1806f01aa325a06ec0dd02e204ea115c22b044e071c284468b81a21f22335c4b10a1518ce293854e8c5f149c28545c5864a0d6a2d4c323018915461dd850889970ea4615449d80021ac2248c5271a41108614a854e880b141c2e243d38b520d821cac1c9042e093a0dec0430729069e2968d0e830f09ac0c3416b867a0cec058413d891631d2007c31b063a003a097c06d00e60fd207fc06f00e6121206cc2df03f20b92052c0a70841003e00785f10002345c35d400f801e06ac09c80d9099a15ac2b684b3014a069c01381bd01cb01bc039809f168a364a052c0d9099a12cc2b6856b062204e4052800f035617d4036802701fe211426681ab027a039425985650ad604bc1f7843508160f4a06cc00f035604e41c780d90ad615b40b581a71096009c0378484834f03fc0a0884482d70364007838f062206ac0b5801b013e028c31983d282d7003c06c84cb071e09fc18881ab02d60fb421a8c4b034e0f4e24e840482db0454170416b801e0364265838f04fe03fc2b6856b108a003c06c84cb071e09fc2b2856d0ad60e0c0528311062e04d4072816b02da0bbc17082df03e602a20b6c16d04f2154441287c708d105b63e6885b10261ed41ad416b81ca003c1c780a5025f317c62d846881b3003c1888317099e0364037806d00e60fcc30581c907060f4c09780ed058e1174335412f8146027c24e812f05de01bc036816d014235d409684910b0a15bc6258468825f345c620868a81b3003c0d58139071e009c2678311014a04bc2298141090a34fc1f383c50da60362097c62f01fe0724348812f07da05ac2aa820504061f62097c0ff07e6069c0b68435086e02c4097812d051a084c361c2750a9d1a46227813501ce15c42b986911a2e1f0442086c3107918be1f3862f07ad1a462c5870a83570e441b140a5801e0c4418b8139096213342678391039220b469f83e7078e1a4406c88a305de029206cc0731096069c05881ab05360362348c28d0a561542007c31d001d000e05c80028c77134c26784b307290f4e33d8cab0d39040e16d81f7099e02b62b6856505bd003e188878d0206003c269820303ee0a3414c84cd0aca15b418887bf001e0d8c2698299099a12cc0e483110f1a0e6c45183d30c7602b434887768e171fc43d1463b908e30fc31d400f86221e34081800f06221f5c146829b1a521c2c0f2889f0fa11e3e0c983508e170a3414c84cf0ada1594671803900860bbc248c1191a5a1e3c099400f801e0c4424884cb1a7a1e440814491899e12c4081400f98c234a4188829905361f5c146800f0392079426581d9072a34f415e801f192615cc45180ad08fe1214248818d016102b6459858b0eed003e18887d7053635ac1468d29099e15b42b284b519c607d401c82110e1636dc29e889f015a11fc007470b8e16227c2a6847f081210ea385c54d0e16003e097800e9167162c42348a3850a000469d867e81b3018c06c43d39af60f4c013489f8f92153420c853c885f10bc4984845822e03aa384c5850e1120ee41d86e11089226610d8cfe90d314ac285468f877a1a3a415c86909d220aa439c23306b521b62ad8596906f08cc6684791905a34223bbc7770f2220f44208329106d21865e68ae3173d1ed63fc83290f6905fe0bf8bcf15ca08e45d0484b80e6212a202c56b0aca12d469884690212101217ec32905f921762258db290ab0994135850a8faf0c443c6c8551a111c2e04c870a82071f4c3eb854e801f003c081878c90b726dc37089ca90ab12c469e882c90a3062c0a8484b86ea009a423c9b712ea264c37289ca906f20dc24587910b2e156c2bd8d6713e120de3dc87cb106e1f0a3fac7f50f25) (ReplayFast.packedGroup 6 0xaf645388e9064624820f4c3ad0d81025669e8392802b005404a86350d6902561a9801509d207a44c982bd01460254039801f0036003400e843b082e1b9c36a86bd077a10941ef83a718590d4e00a84e903d2264c15e846b00da007c36286e1070617d216fc19f0c36129a0f4c01503d21acc27486dc857b35ec00a86350d9908ee1498a0e841328042b580fe83fb086c039806d00e201bc03c8ae7159e0ef409b869483d3005427784e10d6907762448da8802b005400f801b001a007420b40e581460392090c21b0e3104261c18456802b0424430801482131bac4d98121002a04241ab86d9061a1a7417383190cc6016404f809500e212f44c981e30dde085418d821b04f2082432681af047614fc0cf84d7075e2e020bfc2e70556348a084c015061a1a7400a817f02121aaa0bfc30d03b90426050801d03ea0054186809f00de0d5c1a586eb0d120aa419181e905e21a242bf80a1013e00541868357069600740fa810902420164039806f0422180c0f186e3095611c436785630882121200ac12103fa198c00a817f0d560c2c34e82eb00b2003400e86eb057a0a6410a81e7132634ac37785110c9d0af637581fd0cc605fc355830b0d3a1bcc26f86e313261bbc103c4af0a2618fa0fec17f062a1aaa0bfc67b00da01c4104817f061e0a4c16f869c82ff048433182090a7e005403886eb06a612f44c9820703fa1bbc13c82bd0d3a086c0bf823b0a96135c1d783b717c10d4e104801500e60034038801d00de1b8c3da81e706a61bbc08f86f50a1a144433e869d06aa0c8464143538cc6005403882bd0d3a086c5d184d50e310af6038806f057907f6375866306ae005425e89930dde081c13c81fd09e6086c1a9869c89e7082429f812100e208ec26b83af17a9135e01484f3009218642e042078dd6264c37784af0412005416d869d0436153c28884fc802b00544f486ab040e1bcc33d868900da01c426b84f706b60a043318659049d13de050807300e201bc190832f06121bd42b4856d0a1e13663eb85a089af028404a8a08802b1a2426c812113d21aac344869d0646028404f834b040e1bcc33d864d09ae0054140831d0cc500560368071179e34ec5768add0029135e355832318f5081e33d89e90d56135c103869d0d120a4c3318c3b04361bbc4c986970dc5136633d836f0d95081e26b89e90d560c4432682070526198c34480a100e601b4038801d00de0c8419783090dea15bc2b48cdb01fe168437581f50dde1b3c67783f30d7e01e41de8aff09b22b8226bc1210cf61a2402c80a1003a07d44e642df9146093a103c6d9062231cc32642018a7614320f4cb7309b22d8a0dac3af036905fe32884d709aa2eca090c9bd09ee283c0bf899300e21bbc375866302421aac10082070d3a086c17781e8840f1bac4de89930dde13dc0bf80a300e201bc1aa868d10621bd428e82db040e0a04379420182421aac4de84f7141e198c37589930dde028c050806d00e2080429c86f30a260a045e98af1151e08dc0fd8bac840326f427b8a0f0cc6264c377817f05b61a7410d8201138207e44ff420180da01c4100869e85b7028c038806f06aa1a34418854e824326f427b8a0f0cc6264c377817f00e20c2c175869d04362a044de84f7141e198c4c986ef02fe0c2c34e821b0dd6028c050806d00e20b6c0fd81210a721bcc2898bd315d608e45d3412185d61ac42678583067215b41b5812105bd0b6e4de84f7141e198c4c986ef02fe0c2c34e821b05d6028c05086531a5614f419c836b02420b6a329c6eb137a264c37780a3014201c429c86f30a2619465f284d9176913de32889bd02fe082414986630dd6264c37780a300e601c403781f7040a1a1c10d869d06aa1a3441886f50f8e147427b84d9157119464de84cf09a615ac07f86510d9d0d4e18883528ca30e0c37086ca86a701c4037831f057b0d5434683211ad21bd2104c6eb0de6139c35c41e9976213645ea417f82fe26f44c980a100da01c400e81f504120af44f481e914061ba4101865d140e1a1c34982370ca2194c1a986548d2729a426c8a5e8d0f2a1426c8a6c8cbb280c03886930d0e1aa4373865d04360c8c54141e9937a05fc4f482090dda26f40bf89e9061a1ba4101832104121a24375867b0d5615fc15181e88dd326f40bf8209014200740fa86eb14de136454a42bd937a05fc10489930146028404f831504c60a4c2b28539061e0d2c2d082bd0dd21aa2104c205041209e44f484cf0ada2814050809f069600740fa86890d561a74375832310792816038806f06120c841ad86aa82ff05fc5058a05061a028400e81f50d1219ec32c81310419282e0bf8a05061a028400e81f5041e07245098688940f284426c8a06940b028404f8a0c939b0a8c314820e938301b403889cd138228141198a0a938308d411b8a6282ff26f44f4817f0ddb26f43558689014201c400e806f0dd607d41a9869d061a0c2433d856d0cb2133a1a9c9c10646136453842bd814226f44c980a30a7a00740fa835305791ba605080a30a7a1ba437686870dce14541978aa4938301c40378a85138229121a9c4d906a528560fa820e82ff028400e81f513d21a2437586ab00e201bc50a817f06461a74184856d099d28560e481e3142734ec33d4a0f80da01c45d74207976e13645fa417f80da01c441e820702fd))) (q (ReplayFast.packedGroup 6 0x2b42ba854f0692069a0ffc31d03fe1cfc2c684e90eb507fe04481ff12761634274899683ff0fb412783ed01120c740ff8395132a04dc3ab4395863a1d0407b858d09d21db20ffc31d01120fb46208803018a0c840ff80f70e3a1d8c3b985850886168c244847483ff0fb404480ed063a0314190880318820c3c44e899f0f7e05341ca819506b20464177879d03fe2da21cac089063a26543ab813702be01d41b0831d0eae02244ca813704f232ac1ca8cfe849f04dc3788cab19fe09e40e482170bfe093a1f6c30f063202241f687ff0ffa110c0848319061e0c74235830f06320fb43fe80890ffe110c29287fa87db0fb41878089063a03dc39484430e4e0c7418c830f08ae14941c1846b84da1cb21f6c30f119e163427488e4845f0fb411743fb864635fa1efc1370f890976278858c84af110c1c2419b8e2a31cc40b408984ba16142b98315061e0c7418c823103361ce41fd82570e720f7c2cb84891a2204d43e6808887bf1f343cb425784ae16a46398d170f2d095e68b881683370c541878319063a1ce412e85730b0a0fec118846b10ae203c3868853100219b433887ef07be1a442cb889f06ba0d6c203825702ee066c643446b84ba1614187831d0f0e11ac39582e311c111ae12e8585061e1e1c18e856508d60b8c3b8876d04c606043b5446b84ba161418a8319061e0c7439c857307f6245c1ef88b90912344409a80c487f7162c47e425d862a0c3c18e873908960c642f684810912097447e873907f6216438b83c310310fee1fd877311e6171c4cf43fb8c7235cc1e1892084bb17b468b844b09020c541878319063a1224118846b124e243c43683290b32165c2ac855b05f609741fd899d10ae0e143b843fb80ce128c1e183fb03320684324875f0126116464a80dc8bdb1cc468b85ec8e630c7418783150e720c6439e8731100d1cf62f6830f063a0c5439c83190ec223a439e4761862a0c3c18e8739102a122418c876110b20f0c38b47618bda0c3c18e8135062a1ce431a8cab039233fc10b82a5063a1e0c18e82e30ec2057c1b0807504f2093a2f6c31d061e205424483150e7217b43c589dd078624c22f6c30f063a20542448135062a0c6411885ec924f23c462883c30e5d17b649388f118a21cbc40285ed11cd249e487886d865221b417e490f89aa32c440b48fd8f1621c448185c7136d205618e830f102916a638a8d170e2d01765e0805d17b90a3e65588d881130a3c43e808901890a3e1478cad0b5224c2147c90318a20a3c39748b3864617ba39cc493012e16042d18739116523e61c3842508ba129c0ad83e482930edc635814891d324846b988189193067c41748bd93ae27640be89dc8eb31d6468b84d48e73112c2498977012e1ce423f84150312353c6974761933e067c3b048b9933e36e444e47318e6223a46b989029167062c35441ef93b607bc3c448a7987207d413a866a9107055441747398896124c04b85810b4617f40c583b689ef1ce407b891889e713cc27b487b8926025c2c0881490f3149c4bb480386520312396c80311c61cb46b988f6887712646a9440181ce053a0f4c401087505ee1d581e8800705ec00140dd82aa037243bc58111950fb606583ec8377125c0dd44d789ae084a435c47d18b5218e138850719f902f62b380bc8aaf161c2ab8da490c321ac31a88628a3709f428d85448c4f10b42a18627094120f628b8542902b06246d3481383e614e23ebc13708e91f1e27184ab0fa11f1607b815c8f6f1edc4f9851d13f11ede28a851713e11ed64fb89fd0a2627ea3acc92101ee1cf238fc495027d08fe03c823e845f093c187822e8e33143c28482710a751bd615282c48ddb0c842d346eb892636b2374c4930dcf112c68f46dd8c12131236ac4a90aae360c285467d8cfa15ac3c646cd8a3a1be2362cccd0a1d1b0638f8945071225ea35ec16b0f7e069a35cc03f19ad1ad63e2858a8d5333242d1469f86460cc448745e783e21ec2071c0e30bcd0cde17781f3066e1e7234ac4ef0b191a4e3ef85708d0f149c67540898f2e230a017c02f01121a1c27784e913bd1a1e04489eb097a02243ac400b804a089c1168271001519be1e68cda8c1f12e433e45c38a4e16822dbc28d116514a6295852885d30aac1748105059d102615582e90f611016127830f080a0fca1bac20f03921a0a143c3f707e60dd41eb425180e6015413a866e82e705cc5778adf04662ba20b2c06504a208d464340498b8616dc30781650092109c143425984b21022314c2a30c52342233ec3cd0a1d19761f7865587ea194e06580868ca315b42b282dc82e705cc5e88237175505ce11c8235174900be0178173006a25c231fc0070a7610542874637813607d22fac2510be9186625884d084e709cc0fa45d189020f5a2cdc59b0ae1005e18780170611033e2cf85650a11014602880cf016101a6034825b0ba1180e6498d488beb08cc143437f88260dfa204c0690c6d0f9e1f384088b8302c40d38ce1081a154a2bac29b0aaa034410a453d8b2a15d43db43c187822492291c81311fa0c8c45e44f79172249c19188f889e713cc4418331119113ce197832910f11196409832f065221ea22fc46508be15c226bc009042910be3cb842e89ab247c39d80f7102d11c61778d2c8877097429143df86520cbc43b43b781ce05221a9c32f1029) (q (ReplayFast.packedGroup 6 0x24341238d71049a20a40e7819b063a1eba126c5830b3e0c6c24487d70e95091e28887010a8615143d7841b04f20c74202874b00ea0c6409b8d0d1051068e0d1888f0b9a259a0d1c4430956091c15481a2848f36d444941d591ae2364275824c82ab09bc11581550c85061666d81850c5d0246048824681c318cc129854c81230754127809101c1091615485790ac502461438245050e02f4048894304b6037c44482a919d60c846b383150f4d096e3028942812302444b6825b0a22108423187ae812309c42708963077a096c288842101221eb2143c94b017a256c4ac83bd095e119c2888501043610843d540e181c20a164a5824592a206044a640e181c2091412a4271871a1c3c61a896284b70ef46474255928e06044a040cf8002149c2a68633023e033c2848c570aca170a070c24f03aa24fc4af8909088609544ad83bd188625642bb84af05f2038212ac5270d6618cc2a6827904a6221444642538002160c03d8c570b3d093e46988d1048a233a123c9391266060449a4245888616420eac02f048e00bc0ea802f043a093c1c68244849f0e342d586e1129905562b3883f02aa337a126cdb511a9091e49c8db51269091661a8964845f0c6c411421d805e07fe4af8db512b107564a38db51281074600084b1079a143c11281d102160e4466e41d1879a12c428783030f19020604083f28367251c3a8895e835f0004666419b920e251a0c3c00103ae0b5425b8110830b12dc1e840bd8a4e34aa02bc135116501560f18d0880a70c8c4398c3a8003014c177800080a7014c2eb80ed0be23454129405380aa014c00080bd032a015c24e8d3102fb122425140018be20004620867e82f7144c2a1407f80fe2afc2658c3282d7020c61041678a12143c13887a280ff01fc0bd8ab682bf0d243df415b8d7a05ac67541598b4a279c2f989f882af055c001415588f6104c41f409f813e0c341a8414f871a0f92052c709014904462b8810b88a6114401340f3918224bc1918900819b0ffc18440c783160c141db404d887e1bec68f404b8096013459e40b38b42061c2d1408981ae10f2041c7b70f6901262aa83f3019200161f9800507dd00ae15b8c4880530c74015802900921d7a034c5270b3d012618e802b005202243b4844300921de4292874a80930c3c18e802b00521cbc04188a300560c7401480890ed2134c1c186e0805300ac041830f005223c42e3899c805300ac044804901060c3c47582a505c600a2024c02904ae020a014c10b033e00ac044830f1336239c09b830f063a022401583150216239c0a782ef01e604641688231105e0d745ad8b2d136e0c9c1928069035e033406380d5022202cc1488a4315a22dbc2ed8b69005201220a7c8b31149043e1908c728217022418a802b0216248a03bc29303be342403b854e82170c54015891f00560c7418c831509aa35c2084c38b1869020e015831910ce022418e8315102e0c3c402871510ae067c4278109021621bc0878861095e19ec33b84a502fa106c438858110ee053c19085a10f7e14440d38467106a020c143414f80560c6418a830f063a0224084810b10de219c40b88050e2a215c0cf884f026e043c430817d10e221dc252841b095e0d7c13c85530a22119c41a85ff050d043e42b810f06be129413c841b0aa61444293853d10e1043e19083290d0e21c2085c715102e215c0cf84a5085a20a2084c319062a12240158089109e215c24588710b02168c190831d033501de18e81df04da155403b822e81eb2ea443e40ef8b020dcc21d83a2815b0464238402b815a00ac08540db86a6236a056c02b01120c6418780ad0ffe35c43fe40ad863202b405ac81f18fe214a056c089063202b40158d15107102b60848319062a00ac63e819f1ae2202a034c1850f7d00ae0778119063201a4044831d07da310418782ef01e602b40ca812d029e163405a8137005502d640e84e9109100ae5968a4302be036c087802b016a3242056c30f063a022407782ef01e604640348319050a310407a80ad046205640aa8247049a2cb45b38b6101b6043c01981b303a103d6077811905de0c3c18e808901e60c6403483ed188208c45998b5b01b6043c2ee85b1029e04dc0ac8839103a09342c680f509de07545bb414f80d2042618c828518820c74056c7071a2e1634056871681e710040a6818b1a4503be0348c41063218d43f9409389de155a034c3ed03fe022418a831d049e042448b89150e6a03cc077809300d231044408585026e0314190839508ed01a62248315063a1cd409b86a10d460a9418783bb08da053c48e83bf018a0bfc10e84a30b5a065c0ce8068829f09146844093862a07fc18e81091882220408c858507da022448a8735122e093c152830f04aa1eec266814f08d6163c09b86a10d460a9406282ff0642096c1ca84a10946030c0cb815b0666185430b85df0126059c20e83f9159224441f58b3088d70c7418c83150eb10e56244848b0b46248212ac4a90ac615dc48d4109862a022418e81ff01ee1cdc221824f04aa072408484d284ab32ac1f6424f83fe022418e8315049e03dc27b873708861494399424f862a07fc48c8181123507fe18e81ff01ee093c68b8638849f07fc07b858d063a095462080ad0c6a1d12056c31d09de13c4274877f002a0c7439087750232098c17781df0526) (ReplayFast.packedGroup 6 0x13bc4d08775130623e416943e987d20ffc00a81ab02720fcc158827e87ff0ffc62082c50c6a223a1ffc4e9058a0fa41ff8c410fe50ffe27482c51882228461f86ff0d690fa627484ef058a0f4662088b0836b16dc0fa4179836a05e455383b115650e563f68a99075e30121b1cd9b11e903361a080cc8487090c1b5435f87d6155219ec02705161c22162c35f067a0b14200841286bf0cf41628395002a057c43b835107a2155420d8363080a34a41c180ef1a62122424984a110750b6610a82d9041d0b962c182e503e61362162c2c506be0e0c1ca86eb07fd0b161ca887702be005420e80b1067a0f44694835f01de34c41a8854f0b3a155464280d105de046409985751a4603b40e482a105890d7e19e835f09a50d8e2c1801502be21dc26984cd06c60d442b684b30516153c412811b07d2167406c441d868e14bc03d4413882613943334413904e13a44324377877611fa16ac585002a12c46848cdd04c2098c09c826503060b541bb82b302cd0ffe1ff84e509e22534370894087ff0ffc4a786e112890ffe27489ab0dc2270a1cac3ff072a104c2748d1712e5104e68b89f4872b1394278839484cb04e40f2802684c312c43dd422984520994130440585ce0aac0f18c4d099e0b3c25981bc87ff0cf41ff8401802a0aac13f43ff867a003c68b882b07fe13a44a48d730e990ffe4d78d730f050fe637e801887e700541f8c02705160fb61c784cc84a70054269838f04a50fae21b843501610b4e27782d2867b0cf401f84ef005e13a44d0803f07a2260c37286eb13750f96288807a81c3149c07043d18b6e00541e1c15f10ee0efe1a880b1086e15521dbcc690f750cf631a833d09c213bc1cacd1712d10dce225871e845708ac286436587de1ae41f9435f839230fa06fcda90832037a1a9c11b1b790a5e14b836a82db0adc0b642e983c20ba219ecd1713c50cee1408c9e866325b46cd87ae827b0cc409e40578522255c01f8975121a236444983310afa123c2cb89510912015c6884291988200fc68b8894850b00bc5fe40db81b621fc06d869f1189036e06d832306a62252122c5c306760cf4293824506ca0a42127c2b30322063400b82e482ab149c0aa85c2848b0a7463741858b0234120c0c59f030215320aac1550309068e2c4857712c9056e04d8c4e82a31264058407590a21efc0a8403f807e0c2c03a411190ee056a064c29705090236064808c80eb093c03a890d048a20240d18d730e65000600081108217000408540a580020292059c00101650d4600086848667000436240e38002038a182c0010d250be6000852882b700040ad42ed8002326216ac0010c05060e0008182852300042e0428b8002344a143c001093d0a16000828a8277000409d427f80021dda0d3c001034d09c6000884a84b700043ef40a78002029a12bc00105a90956000866084a7000413f40d38002034a121c0011989066e00085f88303000462b416380023162058c0010161009e000802680eb091401f816312ae20a40c083110e96066c0cf81a50486106c09a8ba900e9060601f81b308ba1b840cd814312a1058e122803f02c620846b983110e85058e1888c410302058c244825512a5058e309888e80eb058c03a84a308ba11646b884890706110430983f111160f341e283c90ba10916186803e845f12dc226421d85660d0405641a3862200fa09fcd550f5d00fe01f887b062e00fc43d803f089616042498171027e0dec0d141dd8a4e0f343378307045615940eac26f0b85068e69886a8824304d404b40918a221bb2023c4931b5100fe0008091007e068c0ea8047119e1abc49f87a710ee056c21b829d0aa6144429381211285011e142822f0346075410e8313048a00fc0d181d5043a08bc1898443008e094c0ee8443055215e42c384bf0dc1094e37b8d870e0d09362b4856d055e170c633862e83bb07743eb852709120604129424592be1ebc414819b039e1bd2023c0471ae108be18b81a2843b234418b872704ae0c4c3fd41dd843a07743eb421d8302223c4b184ad0489075618a81a3849e00fc04881a3005208bc142824d03aa087448641d584b635c40cd81d51051096e0c08c4112a6096c1388489078613040ea870684e3094c3d689630a22048212dc52704a6122412ac3c30e89094e2cf8583111d09363d58743026e31dc24489590b02167c28885270c9e256a117c029063608bc4a58951103a181c3d4422f834600a40ff831b045e20a46c387ae845f0604260822e83ff257c31a895883ab110c18d81d5121a1d2c4ab8137034a1b8420d838308f2093467c41d5843a110c18d86e1070606040ea841b0e8a06944a941d586361d1409b847907760fc42ff89528347234c46c818111a902fe0e786dc807f068c01f8945127e251c189881b09d60c5442387a6807f00bc0d181ff03aa00fc1898829062a1ebc0e7831703361bd201fc091034607fc0ea8313007e253c22185cd112236a424483170fae1d2201fc03f103a0c5442387a8807f110c12983391b52037c244851108e6150c2a283bb083609e418a82ed06d60fbc1f9803f017d094e18a85cd0f2a1d943f541a38346093e12a893e849b01d41dd83f0848f00a43d7421d8302242a0d1c21d0346253c4a8894d0aee362a0d1c02f012208740d1858d12cd068e0ea81a30886350c0e4818112e2))))) (q (q (q (ReplayFast.packedGroup 6 0x2f6c6078b8d177e138c060840304b1012e1e883b917ba2bec5f9804b00ba0e7405c4117822e113c3ec80eb02b604ea055c2cf0ade15a42b682af0562002c5008167004e0f1c03080ab06a2082c61c886903e9023e09482cd011e04e410a408f86260c3418c808d020a0404165807d069a015c047819188a6126c35b8507071604962718c34811f036c097822c811b114c217407d86260c3418c831b011e05ac1c98057066201f401b8235011e00e403e8191059e01f4092830d063200e40868313069a023c0b5805706620e4c2b7856908d21a2c1d2407d86360c64189830d069a00e4047816b0726015c198807d046a0434046408f859a041431d8129011d04361bd84cb004a1302047c313061a0c6c18c80ed021a015c1c98105011e040416682cb069a08d4116801d042908d61a6845305521adc23b8470845b06bc22f808d811a104a0c8c20509c905ae0f184cf0ada0b3a05dc3dd059d02360468a9d075e303a046c3b5074e2a7a03ec08d0176023c2a9807d0026087a0accb0917b9043615e819108ce10ba06dccd702d60e4a049c50b021a0a7c105405d846a017201cc3190072078c049830d0626114c0e480570932126c27680db0d060eaa06dc4c901b605620bcc8f704361f7206dcd570551024e0498039059207840f1831906360c3418980db19ae05ae1cb85650015036e0e480db07da05ac6c68653087d05ae0bc816911aa223c4a68969027a254a06dc1c9055a0a141a683a50ca6123c04d80d701a2135a049c03903c6075c0e48313061a0d3418c831b08721044049822d000e0ab41c9826706c60fb41d683b1085a0ecc1c38c1081270c6401c81e308720c4c186834d02120a141d0403981261a9406d82cf0ada112401c8007061a0c4c229834d085e05aa01cc0db059e0abc2b680930d4a0c6418d830d0626096c01c84bf044e142c42a84a2807300dc01c805f091d0cc6217869509e50a7e42a829e81b70c4c186831901b6114c0418499085e0cc428384e71906151449882810fd1123e35d83f6853f076c14f80d707ed024e189830d069a123c186831909ee0b3c2b685690ade0ac4157843906260d34142822710aa143c04983a08a1f229c13880610415024e02b842f012613ca27bc313061a0d3406d848f88a610bc2298439000e020c60f848f130224bc4fe85d911810e8602b839307490a161bd84cb06fa0e8438c40db81b60c4c1868d09069a0a1206dc0ed061a0c4c06d8d0909ed13be28788de897f13bc13584bf04ea082a287c91311361ee4318898e8a0f23ec3f089f113ee366c45d4501986a36bc4f8447b936211ec47343b191c6269c4d18bdf0f790eae1c589b0874b0e941d58c0f076230621d2cc1b074a307224dc8f713de22dc28087dc88ab117422a84568017002c24d44ef8136027429d44c1896e1302135c26b053d13a6283822c89c32674270899b091626da1dcc3b907a313a427783d087db25644ae83ed111a1d4c48444e1923e26dc6dc88a487e726744da842912f9042627982bd01b60fcc270810882d700bc0b544f789e61b6c15e43898712143c4d2447789de138c1c48af9131a1f8403c87808553114c21782a887bb0abc10a42bd857a1e64194832f10e90d9e459833f933604dc3af4267800e0e4c133806b06ce2bf460b8c8f0d060f7436084df1269099e23b8711095a1df44ea833f11f2262a10ac21504ce0842154c8f7116e279c15484f68a430e243888d5713e1143e1c3838b130d0e261c4838b12f91426331821b0d390cc6449897506622362280cd9b13cd13de47b8d670fb913ae4c0848e84e318641388166812713bc0498471069e25fa272c0630fa508d65ee8bf3046a2bea0c8c4f3032210ba1d2c3a518290eae1d583a7182111de26284ed0d82131a156c0db09e60fcc2708d4284b70ab412d800b08ed13861f984e309e5132e1d1821f06f602bc11544c18fca1422055c0ab0a6912fe14f892a8947043410544778ada126c12d4227844e11da24fc8c10f1227246bf8900893b2804052449b8796143a24cc7e713f224044608d9b13f90d9e4b1896b06ce25ba1d9c8dd112e26143d98d9b13110d8e1b187da875b22b447689cf0f9e36244e94363916a27b41b189e4875323e44ed407d875a01f41d483b318310eb66088a9d075a303a03fc3ef06f601fa247c971127210a44ab407d953e0e94550406b80fa01aa23bc63f0a1505e623b895480fb01f4247407f82f201fa1cac3951536302c1d68c06891f14844b9447b84361f0a23cc425132111de46b8973112204f44a74471871611b622b855d098501ae035896e88d70d442aa44679b56161a232c803110632c21b9c14306e5118e13a85a088b3078c69c845088a70a442c643738b020dca228c2f11a65112615882af09a20e3c1c8802688770d442a9443598b6006219fc9a912f21f1c4a1415189360542133c26703e9093e19f824e8843160421d43ed807e25820b2c4b307d902e605c816481231224048441398362a8c1d48c14813f028404f440585461914160419189c20fca0c7c191031e168a200c49b19110ffe0a2848487e7119429143e99b2a13321b9c37309261aa2169c3450f7d084e1798299042a084c361800885230ffc1f982c505220ffc18d82d284ff078c267856d04fd0b4e1f482d307fe0fce0f184cf0ada005413f42d389d2) (q (ReplayFast.packedGroup 6 0x4f63c280f7136104ee4d680f70f0104be3e180f70e05040625584e30201037e01e865281b713ac4ed847912e1032619b833901be1efc06480db016104961e3822a823f08cc17d411d856a179a08bc44f1891044e2938d6f0b86167c0c983ea8073159c2b580390c5d038e2c080e2821300a418f4105842e172a080c1cf098903f6162834e81e7264c0e840eb8016332a071c11f0489036e0d6836a8047008c65f40bb883a057c05840b98a221542055c2b3015902a6409879c813f0464099409d8a4e19aa049c3350d0d015e0d481ad00ad021e0c680b080ff25f403c87c280030a2c000406d91be0ef447540579326015a031c913125a0ef449140578a6614c405840558436359c42d84fc806f1ba42c0844b092625dc2d182770a72108420a81b0805f27443bc819f1249002e186831b005e00dc02b831905560154031806d03ae0784005406d80ae161417380fd1a49018e02b82e702dd015601b80a900ad00de18c802f006e0bc402a82ab01b6057c43b806d025e018c0768453189a0e0c13f845d0d9501b6293811f07d610ea031c2f100aa0aac06d802f006e34940b581d703c2057c031800b876e047400540638a4e047c1f5854c80ab00bc01b84530626160401c873900c60424080805508a60c4c0f1827f04a601b450186890cc61a740ac86aa80c700dc178816b06261604229814d00fe015611a8063007e0e2c02a84e30a01015602a892880ff0c4c2c08039005e02ac08f824d045e18bc12b856b1089018e47388a5123e11ec61d4055824a096a01bc31905e200bc229803705561bac20482e903e20154076810100c6002c3658d710d9d002e0528027001612ec1bc865c80c70ba4155802f027612cc226405582fe0d2408c82e908120aac01785810626349422881fb007e335c0998c7900fd00de189873908a60c4c01782f100aa021c076810500c60724079809302b6096c12c85ab09be0e0c01b879b0e060fec3e5409388a60c4c46688fb11ee1e7c25584df09860e0c01b40878202041407682cb03c6114c18986a5051613442fe83830882021c22d88a506ce247a043c45d11cd0156229831305e2021c02a81c90e72018e07980630e9e2492031c25b012605a403182148127096c0498d430ef1024e12d8d4300c723dc45b83fb137d015616782af0ad207d418980bb041a018c02a4087805e078c22884590ade15a42b682af05620e3c1c88271032100ee0e081f4806f0c4c0178701187a144420d83ef07ee00dc0ed803b010e082c01281c3013a024c1eb403b806e076c01d820b0c6e021a02ac26b0bee168201cc16703aa04f2017c31b061a0154178802f00720aac04f80eb01720edc07187b0817300e4155885d0896161418981e3017207cc1c08113031234b2075c2f1005e02a401c409f80720aac42e844b1a4a075c0f1809f076e12ec3c8409f807235ec69281e103ae1614155831301d6061c0f9811b022e34b202ac2f1005e00e402a82ab013e1ec202ac2f1005e00e469281b308a602a402a41b385e200bc01c816f8b0a0aac0f182cf01fb02e404fc1f103e6027a02ac1c900aa01661c481b280ab08b402c4043878227ba017c31906261ce4017887708a601f40fe805502be0d4417882ab01b602c402180fd00c624f4290803e80ab00bc229807d00860c4c01f80fd02de138c4d689c50dca2632021c58105e2078c0b58c4d099e010c2b68ce2805f114c017805504e60a140938266850b09cc229805503fa099e0828101051603b40f1845304ce1342139c2f102d5015602a8453005f00fc1c98439005e0e24615898107e61e241d4899084cf0e0c22e89b1135a11ec33989b4827b149c09e85c284b723ec3c089c507f622ea12cc92511ee1de445b89bf1afe23dc19188b681fb261c4f388f70ef226fc0bc813701f908d649289e711ee22dc31887dc82f305e44f341fd8dde193434e86630d7e07f4367422d898e355c25589f083eb07d41398462842b1e0426f8778835f0c8c3cf4159864605620c8c0270142280c26c416f89de1f443e384ad13e1059e2e98c8b0b41056e4918d71123d03ce079849e829b05340c58155831a168a09eccc70b3d04ee0f182e71a4a040420481f10d4a009a097c58505560c4c20e887702be1ce42dc8365025b0fac094c00d0239027e080809e81c707c40f9809f8b0a0aac18982e902fe046404f878f014a038c013837d08d1045e04f810b022503ae0f081d705560c4c2c2849d05c20b7425b811b013e095a054c2ab062605fc2048119022e07cc080844f01d60c3405440b985560b8465e80b8823b007c1cb812e801706bc0058026822f0ba4155831302fe102404f81f1035e0292089c0a90f1e1202086c027079e0cca084c05d00ad02e615582dd062634941868cb50171036e2c1834703e60b7205cc2e1023a082a03ec5270b0221e403e408f8a4e01f60aa859e80bb149c08f887708020d44319405993ce261c4f089ef0d1e26fa02bc2f10071012e4b68939077a254201cc319061a0c4c047816b00ae04240c88313061a0c6c18c8039011e05ac084805700fa14fc1a684f5021a02ac0eb81e10592036c09783a50836194c21b83f51b1a0f2c0138117040a07ec2a782f910c6140c0b7811300b2015c1a6812d089e0c14230804b09c2017447b88b713de26fc09e89d080bb0e2c60a8bf11826) (ReplayFast.packedGroup 6 0x2f5c5fd8beb15ea000c5b6401f801631840de860d019a0c7a00dc1e307d10056006841d0785003611d817707b21a344c9801500e6007c00d800d00e20074037853f0b1e0b4420b811905de2d1c5b88bd91812301c30081ad0bc20dc41fe85dd0bc6179431285fb0c420e7c0f4804f09f200920bbc99300e6114c0f840d39956239a059c0d3016505be00580fc82db32c40c4412d885207541ad40bb90ee02ea083c32f020e0d741418176823b04b41fc410585de047207ec45310dd01ae11c85ae804f0ca40824007833607fc07e800706220e0c229874b04be251a003c1ff0336009c003402b8df204ea003c4cd036203f425a8007096615942b582b30616003c269807703920b1c076806b05b6099408a802b06020362035c1c904f2080c0fb816f0c5a1942013c1ff033606c407e82bf037212cc013800f09a606ac096826d00d609241fa406b8caa1552013c1ff033606e41cd800789a606c4003806b0966159407e82b303be07940d781c1181a2fbc00a81f702da009a0e0c20303f22fdc00a82c5004e25d409d857b06a616520d7c00700d6068c0e082eb035e06ea0e0cc0d06160b140ddc90d05021eba0dcc4cd03fd06c607e8261132612c4159870904ca133a07ec1b111b20a9407e874b027f0b8c4a340fd81fa068c09f81b112da236418e87af040e07720d8c291038104fe09f81af858a070209fc0fd0192068c48681c30ef604fa07ec1af039232ac46d80fd11b106be0078077057e1ac418f419b833622520d4c8a31a11066e68b889282ef0a8c2ec8db91a76318c20381770b9102d605a88568327323c2a183db098503be1d180ef1a390626477863511e1059e4fe8329125d056e3cd81af0f49055e2218977109d05165d488ae826306c43cd412d802610d2094c48b094104363c987c303a206da079c4d3099a12cc13240eb861623fa072c30b11b1037e00588288103218428e887080db056c3fb406180da23fa024c4b309a101165fe8b7117162f645f6815715ed00f63cf87e906521e92009c31100c20c34187803d079a03cc00980de807b0394024837f00c20c3c1868081002621ac1e280ff03f603ac01e804508a60f1409481c707ee106c244816681ff06e41204049861e0204030830d0026012206fc0df0a3e0fba072c061061e0c3404080130032012602480df8a3e037c1fa40818102364c30e818881030c3c03081d90482112c0b2806103ca03fc12a8189028e121418483c503260d440d483be80c30c3c03080f3099e134c0d5856b0ada159425a824101fe00040a3861d090a0c241e283e7032611aa030c1c500c20f34104867d0c1e143408681450a560be41f5808080c30c3c030831101ca16dc0dd812d00910396030830f06220394098829b051a00141f581450c1504c60e2806101ca153c2aa819b03ce0fac13a820d0262083a0f3c1450d4e0ffa0cdc437033609dc241814507d506c60d888b682cf128445e4061838a0c3403983c50792006423e81fb00c200440f3816683f7006403985690612079e0c9835103c6153a030c4bb061a00641bf83c900e615c40308254838f125c2db83be80c311f41e28073012e12543568351086e153c1288061041d071618781e7079a090411181c7038a01c40fd837f03fa125c1f5859b0a9907f60f383cd078a1ab418781e7079a07ec120822300e212541f541fb861a00620f3c3030c15008601088a8804b15dc26e4013804a004c0f341f388a626720f8c071002a1bbc35f81270d9e1a3401483bd035a2f9a0f1c4190b3a20c20d9c329036507861b4886e8323114c49688bf064623fa09dc1910fc207743c089ad0016219c09d86d113c206dc37f82a6832306440f141dd83220c4447d41db877a13ea0eac3210b4616842448511094a0d642a3419183b60c740058867032227843ae8caa83231f84005886703ba24a465581c900a622ec0ea89f70016219c68484cf13e212a40c841d583aa32ac0ee8929065233440f882330fc20c740f041f183ba327c49441e3861e23ea0f0c78103ba1194494410d828e043205cc48b09b602e42c941dd862e07720edc00b03b6219a0eec31310ce0c2c47d81db8f020a9417189ac83af0db427e41d58016219a0adc72501ee2292064c4b104c612c44c982eb0616056c19b80c9023a089a0e8c12f0f25068e0d1829112e1068e0d1897082d70bac0b541c18b120d3c0e041c392ea243419488d8838315dc4b4418780160c7a0b7c7330f4208fc482416784aa0c22026c21f08161532010c02101e622dc0e188a4804300a40e088c1009a0f3445281c3116e059c66a816f0042112c0c341c380521e6c45d84ab0362131c1c58892809b07044608311009a0c740ee404d86361fdc014879b115e0c4443e82a50382230445d800f116e12ac461857b0362365c2638441070601320e0c1c10dd2230a0e0c44b1a3e12246dd88ba820b157c08286d48367145427d859908de200a0d8c1cf00161fda0d6c5090ddd06a613b854e82db16140b64117856e045a0c8c2a50436359c27e832107c9060e4fd87f10df227da0adc1390962056c0c14189827206ac1f8418382723424130882d030633720c3c3cd0f2105fe25886d282df174c28284e9102105ae20e8299067236a4121855482d334d4690416789620c1a0adc2b302b313342678045014905361c78391014d))) (q (ReplayFast.packedGroup 6 0x8cc2e5407d8a2a2182035c4e7000d018e229806280cf1824263406380d6018c2c78067139201f400789be80fb01ac04880cb01b223aa033c06b063a01f418889c70f96019c475407d80fa26fc68480cb11d607240058cab109d024618e87ca80fb00d4035831d01a9019628b813a80c701944dc807d139210b4031858100d60c7418b87cb124635543828091094101f6031800b109e01ac188831d11d60c5c3e582a5124601f40018713137d01f6031800b109e23ac15287cb00ca22a41918d67138e01f409d8101137d032e188806a80e7109c00340718716001a035c0cd01be002c03589b9016a1d8c6b981f280d7114c3b4807111d6002c42780cd061e1f2c039806b01ee266a038c00b019632ac22980d3137e073c03840d38ed2034c09d846500c601f44e384af0b02015403b87ca81a7002c072884d0ece034c4e440e581ca0334005880d0e6e248c6b9804e81cb0394077806504ba1da2077c19f04960192072c4531371037e229892281b3002c6c3884e81ab002c42780bf0f95033606684530ed2266c07b830b196223aa069cd731331033600580cb88a6213a063c4e709e204ea05ec9031202145447f403f895a064a003c453000e037a012c7530049001e065874b017a04ec003896d1956072401f400781961d2c18e87af000e081c0d1403f818e25d4684803e818f032c3a58007018e24340d1831d0376327a065c0c7121a001c0d189570b7a091a063c31310520c5c3a5894701ee32c407240bd86222362003c0df000e0c4401487af017a07fc0e7828e817b001c01487af001e01f4188813b12da160446c80bb895e0152003c74b000e224c151813e800f02ec25e82bf05a2000c00340bb8e9600a43d781ff0da2251a058c453136102ae2988124814712ac25789e68043008445f40a191ee073c402409d8b4610642d0406b80d60b1a030c061031a058a04dc54f0302168204ac1350f89013e229891e800301f400184530276000445f84af08a622fc005879b0fee22942c0805510fa0c440278724800301f4229804500020e0c2668565119602541c18404812b002c05a88610f26205c33d8631100a0b4c188871506a20b7a022c453009a1f0a000c0450b02232c12f845d0006114c0008373012a1b843e5409580fa000c22980450b02117412f88cb00020c441b980950dc2271a000c00b00fa114c09e812f095e0154370872f00021da2022c00b00fa114c4308793102e1b8422b884f02ae18c42968805000301140004095854612bc6d18055088623aa02fc8cb0162069c2a782690b4100062c080030896049c0c2837312ee048c297818b018e0d2c3208147000202c40f2835100be133c25a82d9142901fe31e8111053a1554068821280fb12c426680bd092216ec293809d0962264c2c0868700061004385826f06960e441128286809b01f402681f3123e002c2c0884300fe26c418888e7054a32ac6b381cf00a626944528003128e26d421681d480ff002c4218095114a34ec34b81c900fd025604a83210156160419085c3136a07cc026891f0016210c47387c10646073c45289a505aa195c4a34095809a247c391804d123e0d6c13c863280fb1d7c026891f03e6067c2c085bd06ba26d419083610b4609e4244861b094901362c082310d960134088809b053a0254049811300f902564d8830b11ce002c42182a51ace22641908185062e0cfa026c9b5009a0c2c4d8806711cd01360058843009a0c2c3e081cf00ff34244d2404d80160c2c0e487c08027002c42181c9002601fc3af4013802607cc0ef800b0142247c026897d01461244258809519b9028e0e488430f8632ac47380ff18e60c8401682c1026a0a8418440a1802604ec0ef8d2b06161444293847b0df226c2009c1df03b2004c3408d2b01420c2c0bf40a18026077c4d889b702761b34185847a80ff0c440694013936e003c3af891f03e6067c0f980131a6e266a026c16503e6251c026807f0836069448f407f8aaa081410183948027077c00581f3128e054c03f841b085a10944da897d00261a0418f407f8d9607640f2810b03be07cc050807f12fa028c4da8d9109120ddc1f040a383be1f0c050897d039207cc363853f014626dc25384a1047a08fc0d2819d032e123414485b50ba9028e43c88770c4605c2050c6cb03b2079408581df0016210c0f984a10142122468d826481431284244861d1a22347c473813508f633fa012c025020d021e012843280eb00942d6407393721bc4491407180521f2a02ac2a500a901be03c85b280cf086c339813a80cb25441488db51299018e4e5858d058a31044554061881a021a027c2e30ac20e12025c02508ae111c22285ce804b114c01240458b760472012c045004a192a022c00b0cf203ec188869a804b00940058678804b019c0328d0d0d91007e2a187470941006e0b680b4802b01c403980a101460802003c007105100360a280b48007160c43b815f001a0d44077854f0c66000c26684d301e615b408d801b01b1000e00680bb10ee057c1a8855501aa032c319813902d600542c180290482000c15986131926124c00f400390ee0034077815f06a218cc00a855507aa05c409c80bb019600a412080d501a2153c0b58d2918c234c40c380750b3a054c306812b008a0b1400180610096018c63683af17d22fe41ac8b888007) (q (ReplayFast.packedGroup 6 0x31c0048c3907d60042000c2d3000216041a14001861602c41878000816318cc06780d705d901fe0a580e901ce31aa000c0bb000e04ec048807f01ae000401184e306e901fe03f83eb016102ee03f83eb01a202c60d387c9191101fe346831100b901de011814303761a5c0db405d801606ec0db81ab06de06c202dc05b00ba024202dc02900fe00a409c807700460394152805b0e26040202dc13901ca002c014813b0a7e02ec0ad8149029a15fc15280b1195622146bb81a103320b5c61d85f500b61842072c00b0052039205dc581017504e6014800b02ee047409c80010045051e15282a30225050661c862f0aca12e40fa41398d2e044a072c17102ee03ac3188178802300442aa8d410276008c255800709c605cc3e88196818f04e40da40b181d62ea40804097868a160402f40958282018a048c00b10c202c40a38095012e02440bf80e502d611940f140b1816202440bf800b10c2031c12f86d103920e0c090c4d30045024618e81470242025404b816b01ca0ca41ad800b012221820f2c19f00710486188812083c70c3c09041e188a6231a011c453004503d622980f480cb114c03240bd88a602f2009c4530025008622980208143114c050404d88a60132036c45300d90036229800c82cf114c0b3413188a604c20adc45302b502062298080821b114c086403d88a600f20efc45303c104ee229813a8307114c0c141dd88a61fd20ecc4530ea904be229812e83a3114c1b441c788a624da06dc45301b501662298058838b114c23d41c388a607ba041c4530105070622984d4837b114c3fc41bb88a619ea0dcc4530ce906de22986888363114c32641af88a6197a0d6c4530db106ae22986ca834b114c37941a388a61aaa0cec4531199066e229892e832f114c3dc419388a620d20c8c4531225063622989908317114c3b8418788a61e220c0c4530e0505fe229878482f3114c40b417788a620120b8c4530fed05b6229884282d7114c496416588a6221a0b1c4531149057622987c282af114c3f3414d88a61f520a4c4530f49051e22987e2828b114c3f4414388a6198a09fc45313b504f622988ae826f114c498412d88a627f2095c4531205049e22989dc824b114c461412388a626da090c45311fd047e22988de823b114c3cf411b88a62402089c45310f9044622988e68217114c34e410788a61a62081c45310e10406229879a81ff114c46040fb88a61cea079c4530e5d03ae229879281cb114c4fd40e388a61c5206fc4530e490356229875e81a7114c4da40c788a626c41538784812f0c5c229830b0016218409e8cb111fd02562298095125a025c07540a989c6001a052c45305461c4c011409588a602544ec40a38242018a04ac453012a00a43f1409588a602543c2819f0016218409e8038812f114c0058861012a1e142e389b0812b025418b80a300ef01dc000409588a600a43f18317125a002c430831111fe0a9404a82c10322073c04b80228147114c18888ff0016218418e87e31b0e008a04bc311012d02660638006812f114c47f80970642000c177858300f602740544097812a114c0058861063a32ac3f18003039e008a04ac45313f2355418e87e28127114c3f387e30a2a1fa203ec45310e201f407e408f85d604640814049871e012203cc49300c500be0a6802e80df0b042b0845680d31b9c0314055890e018a023c3bb008711fc031403784fa1712017c105014900ae1c380068047008c3bc80d50056011c47b402380460392015c6d7004703540118779134a03dc01487dd06ae2744017803880470c440118357008623dc06f802313de11943bc40238016217c4d2802301a6269418e8023806e008c3bc83110055008e005885f006e261c4e88023124a01bc3ee4037806e269401180f3005e1de4005885f012a025a01bc0370622002c42f8023124a27443bc802f134a03dc01c87dd061e00da01cc3d30b5d00de03180230016217c47b80370ef200bc1ef89a4806f00a44e8803700aa018c01189a50b02110c03484890072336c1dd8472807316042e1864318ce041401c405591ee002c42f89e70b020c743ee8055014604ea011c9d100f20c54011803680f3261c18a87dd062e1de403c802313d6002c42f89d119f626941dd80f702e235c403140478b8e2692011c0470046160443c80e30126023a023c2950c66008e4f38357061623dc072800b10be1de427a802300c604dc44c83150fb9008e3718111013221dc2c0800b01e6112c2498d07008e052409180231ac102b619080ac81e70c5c492800b10be03cc0a1849311ee037c1908d0a81e727bc18888f7062e2494005885f0652037e152835b19560bec119831d0fb900ae01588f6812320dc655402b80560d5c072402b8fba054c492831b0122217c4f782a5195600ac08f835a80a7014c65540918b1e1f7417a831b10be0a946558317124a010c048835a80571f744c38925064622dc2c18327064a0c8417a86df0b42144401589eb03da1c1406f842b083e021a015c5c313ce05e401540df850204b201bc7dd0b0227ac01b8779062e037a01bc00b10be26940a980f701e600bc1858d71006e018a079c9a50016217c07b815d026a35c4077c09700c5039618b892481bf24946aa81d501b310b400340d58016217a069c7790b8e0c3c47b40cd870606da065cc9f0123) (ReplayFast.packedGroup 6 0xc009802300b3026c2364013801605e4001804f04be003c07d40038016000c0bc801302920c3c0ce80590006004c00cc31d0291004e001800b02f20e0c0098311033a006465540138016000c0bc8231009e03ec2e3800d0339000e1c1800b00060c44056816d063a057408880e10026134a056c00300e202660078022803307240e78120800700a404c8383015a002c00c800300e2008c26981c90b7e003407b80be800700040068002817f000430f80f300f20a94065401981c600640cf817c815b002c05a81e1196200340c440998052002c000812301aa05b4232800d0221000e08e8149029a0514001882e80f332ac06782c68037078400d40638b8e061a02cc1c11961011e00580ad017e01640c9816d01ae031c015844100f2011c3154059817e000406d8059012202640bd813a80b3018c0d4800101b610e405f80230726016401a8c2a817f002c031800101fa02fc2c080c581de01e409a8647018902fe000818d018e034a056c001027e02b404880010276144c05f40cd840e04ea05fc0db015f01ac2a140ad8052002c05a814d011e06a4031c029001a018a047c02300db00d405f4063823e018c063811080c7047c014811d00da002c0bb8001023606242148063028e044c16080a10c52024409d85130ce608cc2a340638002046c0c484290b060c5c0ce8d550e0a0c84031406d801605dc0148001023604740c480f30b7a067406780f5058e02bc175833901420654047836a80c7144403c85a6809b01f437e8062803f00a4006c311061602b415f801f001a01b406f813d02ca0794080400d801a000405682bf0546013409781c101560cbc38980230cb234240488d69027501365d480ac801b003400f80ff015a07445d4401f8566003405682bf003e04bc0ef8001020a0bbc69180ab064204ec6b48091009a008c01cc09b017d007e18582b3003e06040a482ef029a043c691401f803e0acc056811905de34b4190813b020a00e408c82ef1a5a0c8409d8105019a187c6b48091009a039a066c11905de34b4190813b020a033404881e5009e1b440268022819b35a46398136809b12c44c981588073049c0c581f3035a35a43688091004612c40ac401f801a02b4000830b02ae061c0cd813f038600e2006c00d043a0c2c00f800d056602b415f804d019a02b4163801f016e02b2066c30b003e0034159853f015a0afc048804d01062b4c01182c703920b0c2ad81d7046e085c11980cd06420e641ad8136819b0d5409a816109a6033406a404d8382046417788331aa9007e056812f037e0572006c0ad0616007c0068101028a00940a4400d815a0afc185801f001a013430f80df004a03ea026c04d057e2ea42de81c0803f0c2c00f810101be04f4026c5bd02c9007e0568117015a0a8c185804d01f6062c140858106b60c8406c8099003d0136171804c816f07240e780b680d301a403b848902d102ae0558122822f04bc5d440ad80160c2c07180eb02f202b40008116815b05e400c8489020636e40b882b30159045e07e85bd016902b607180ad033e02d2056c0ad06b9042e0ab80d9029903a661a813a81cf2b4c01140e58956131c2d581d8812b025408b40e19b0e008a028c03b01fa03ac0818051067605e2028c2f500a20072045c08b0b2d035e0b6802b08ad033e07980f70221031e01586e080a30c4c02881028177002c0bc40b98a6e04ea05bcd090045019e1c680668167110c02240b1825a04dc0468d5480ab04d402a40af9962047408f83e301e502ae08180f70c3d02a6032889e80871224021409b827602a401140978172022e2bd813a805b00ac6c2401981c602d40cf808b02ee025c016809b02de00040818d3700320184021401980ee006204dc0b501c600a42de80ea805b038c05a802901d600b40c94097826a025c0308062812f00a407580e3016a067c04b81ed01f9025e071819f0002040c10c8c548117038c05a819f011620bc081408b800200ea003c423000d01fe218800680c71204031407d890a018a03bc3cd00c501862258062806302dc018405f815e02aa02ec0010d61016e00082e480a302d40288489091601a2028c0fd1b7604ea020c6e900c500ee07e80b5000e19a42c08626802f005c048401d83ba024427a807d002f1be409d40118002051440183170291003e000800e801b00340f080b48013002c08140038302067c0a440018002016c008802300520024001841d002e00740af835e802f0044011813b0f8e001a008c0010021000e000805b00060a4c000805b0012005a00ec00b032e047c6c38192802f21dc0af83508023000c02d40098016008c0a1810b1b0e06ea000c009000207aa004c581001200040058343002215b44658555002e0814267807705a6014200bc0010622232c2aa830b002e35b405940178002155414d8009002215bc01d82bb0622005c108801d0266063c02e805e803b002c02040178002002c2aa829b002215b41a18009011601dc00b40118002340400e822906860024188855505360174008809700c20c2200ec0010aaa00741a1829b002f0544008c59f0b460d140d34009800234042c1868d0682184c04e824f08d5000600080090b06000c34683410566038430980170622093c0c2807e80130c3c00081410b020d0c0fa82b900120d140aa8016801307d400e809b0a96)))) (q (q (ReplayFast.packedGroup 5 0xa401780070036008c01d81cf02ba05140a48027006a01c4261403b99560082017c0290042006c0178033819a0242017c091000e000c049801b0042001c0a28149001603ac0d98311007a018427d83bb00861662010c00700360c74188811d06220674095813b0a2e01ac38040078622006c0a98021033a0c7408e81071aaa07b40ba813b00d6146c61e80c301b2001c043402180060084005803a804332ac010831d00890086007831d0392006c01081a30292073c011813b040e0244012c4b10c320e4401740218392006c0078021039e3554011832100f6144438082531a12045415b805a8043006c01b8cb101f2000c18e85810042008c01a807101d1008625e813b00d6053408581d502f6074c668401b80060c4408d831d0006002c07e8cab0006006c00580fd054a0bd40ab812d01a61604023800f0392076401182ef027e32c407680210836129c25081950912027c068843d00be103c0488d990b4d008602481a5010a029c26983830dc20254082833c8037000c0b780030336163c188811b02ce046c152831d0b9632ac4398156801f0c44010808d0006006c007831d0082009401980fe804b000c007801b0042023418e8041004a04943b7813a804b0234020802501620512020c19b02ca04dc2be80650b29008600d800f0006008407f819b063a00ce02981568043006c0078021009e058c18e815d18761a5c0e28629004500860108019001e00840b280a50042006c0198091008e012c0e4861907061b84020404b801e32ac00d4033863a03340a44021801e006c0a38021088600cc18e804b1b4604ea025c0cd020100ce221800f012200cc65581c9005234240984033864634ec61d8ba9006e355401980b903a50086007801b008e012c01083230bde34ec61d8ba906b60d7406e85eb0441012e00d813b040e0c74080815b014617ba00dc003033a046c00d8153063a04740898107027601ac1ad87010a920cac196851901b201fc043836080370a04009c31d0239003e00783110023002c0bb400f801600a40bc8171000603f41918d5501d5000e000800b0006004c008801b0622000401480eb020605dc05a8329003605b40dc882f193e03040cc827b001e008c045845d08aa123401981cb0095006e05a80290206038c00688c902ed0046009800300160004014809905ea004400d8cb1021a02ac46480be8023004c04c802900060a940008cab0022048c065815c802332ac0078023039a32c40788033054a000437084570e2611140a281af002201d441785e901b902660148003015a0c44088811d08ae15843898098815b00a400680030222097c0794013809e) (q (ReplayFast.packedGroup 4 0x3ac0008103062e20b425880b501c60eec04b8077032600ac32d40118122077404086f8801f0024001805d001e000c18a800b004605b401c815c801f0024001805d004601c402c400980060c2c0b7811b01a6018c003c3170007002c001801f0211000e00d8007008e000c004800f062204aa007c31d00660512004c007008e000c188812b001232ac18d81028013001c0238003063a051405b80088007002c00780030622001c023801b002202440098029023a0574075803d054a0d6c1ae82c3195609f407c8803004e334401b80310cca15040a740138006001c00940118006001c0088013863a065a008c0110046006c28a8035007d004600d84f5001e000c18880070022064c08f81b3100604d4694804d0b7601f2008c51500220ca427d859503b616641dd855b0912015417e40118622004a007c019000708c40068003000e064400d819d001e024428a821b188a13f427f871b0abe0eec244805505fd003e00180bb033a02dc65540038622006c0078003000e011c140835b065206f408f802b05020d6c194801100de072403987051a1202f2008c2bf00460284033400f8622006c19d8010800f006c0038021001600a4007817902060cec075400f8042000c003802f002a00ec0078cab0392009201bc149006e074c2e5403b8042) (ReplayFast.packedGroup 3 0x1417a80150005004e014800500020bd400380030b8e060400980159956073c01180d901920042009c001000e171c05480de800b000c18a8581018a004c24480030b02011c00380010a7e02cc23a84730fae0eec0c0801506420bdc04e85a10a2201b4011801705e6015c1b582970112001200ac2a519a2359c10b809119aa023a009c5810002167c288813b01b202ba008c0010a7e04ec041818300d620f2007c001024602a40b14009831210a408f4001803e003c0038001039201e2000c003062a0034004800b001e000c18a8001027600540098010802b04ec00781c90046026c6a140138012002c0b68003062a))) (q (ReplayFast.packedGroup 2 0x140888007054e03ca004c0050002044400380f3001e047c004802c801f00140888189000e033c000800f02560afc050823101b204a46d580690021003e00281890002160406c84a10276122403588410b3d001615280050586001c0f04005800e0afc002800f015632c2007c0050026003c000802902ba) (q (ReplayFast.packedGroup 1 0x340bb8003004601440e380e50275000e014800b000a05dc000853f003a040c00180c9015205c2002c003000e001400f83150239001e118800d0012) (ReplayFast.packedGroup 0 0xa400280010a7e002c001804700a200340bb400380160014000853f0052))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20333 : (runProg 6 (evenMask 217) (s20333,get4 s20333 0) p20333).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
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
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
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
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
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
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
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
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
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
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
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
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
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
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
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
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h58 h61 h64 h76 h84 h94 h107 h108 h115 h116
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u20 := (R u84 Z970 84)
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u106 := (R u108 (R u107 (R u76 Z2272 76) 107) 108)
  have u112 := (R u108 (R u107 (R u76 Z2275 76) 107) 108)
  have u100 := (R u108 (R u107 (R u76 Z2277 76) 107) 108)
  have u124 := (R u108 (R u107 (R u76 Z2278 76) 107) 108)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u214 := (R u190 Z3878 190)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3882 u208 208)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u164 := (R Z3653 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s20333 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5333 u112 112),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u84 Z1004 84),Z6715,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u7 Z1993 7),(R (R Z7746 u28 28) u116 116),(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3503⟩,⟨⟨Z286,(R Z5433 u106 106),Z286,Z286⟩,⟨Z1197,(R Z6819 u28 28),Z1197,Z1197⟩,(R (R Z2344 u110 110) u125 125),(R Z4332 u106 106)⟩,⟨⟨(R u76 Z469 76),(R Z5584 u124 124),(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R u94 Z1476 94),Z7017,(R u94 Z1476 94),(R u94 Z1476 94)⟩,(R (R (R Z2744 u54 54) u61 61) u181 181),Z4933⟩,⟨⟨(R u7 Z723 7),(R (R Z5736 u112 112) u124 124),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1704 65),Z7427,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u121 (R u107 Z3056 107) 121),(R (R Z5049 u115 115) u124 124)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z5357 u100 100),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1046,Z6740,Z1046,Z1046⟩,⟨Z2035,(R Z7796 u116 116),Z2035,Z2035⟩,Z3651⟩,⟨⟨(R u71 Z325 71),(R (R Z5468 u106 106) u115 115),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1235,Z6851,Z1235,Z1235⟩,(R (R (R (R Z2475 u44 44) u46 46) u64 64) u176 176),(R Z4429 u106 106)⟩,⟨⟨(R u76 Z577 76),(R Z5616 u106 106),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨Z1553,Z7153,Z1553,Z1553⟩,Z2848,(R Z4961 u115 115)⟩,⟨⟨Z778,(R (R Z5774 u106 106) u115 115),Z778,Z778⟩,⟨(R u107 Z1802 107),Z7503,(R u107 Z1802 107),(R u107 Z1802 107)⟩,(R (R Z3259 u125 125) u128 128),(R Z5235 u100 100)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5378 u106 106),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1103,Z6766,Z1103,Z1103⟩,Z2083,(R Z4074 u100 100)⟩,⟨⟨(R u7 Z342 7),(R Z5506 u124 124),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R Z6881 u116 116),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,Z2576,(R Z4558 u106 106)⟩,⟨⟨Z632,(R (R (R Z5667 u100 100) u106 106) u115 115),Z632,Z632⟩,⟨Z1592,Z7241,Z1592,Z1592⟩,Z2897,(R (R Z4995 u100 100) u112 112)⟩,⟨⟨(R u65 Z851 65),Z5827,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1893,(R Z7603 u116 116),Z1893,Z1893⟩,Z3359,(R Z5273 u106 106)⟩⟩,⟨⟨⟨(R u84 (R u76 Z181 76) 84),Z5407,(R u84 (R u76 Z181 76) 84),(R u84 (R u76 Z181 76) 84)⟩,⟨(R u7 Z1148 7),Z6794,(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R u108 (R u107 Z2221 107) 108),(R Z4246 u124 124)⟩,⟨⟨(R u65 Z418 65),(R (R Z5544 u106 106) u112 112),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1391,Z6965,Z1391,Z1391⟩,Z2668,(R Z4686 u124 124)⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),(R Z5697 u100 100),(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R Z7310 u28 28),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,(R u57 Z2947 57),(R Z5020 u106 106)⟩,⟨⟨(R u84 Z904 84),(R (R Z5855 u115 115) u124 124),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R (R (R Z1948 u46 46) u54 54) u166 166),Z7668,(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R (R Z1948 u46 46) u54 54) u166 166)⟩,Z3427,(R (R Z5305 u115 115) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5340 u100 100),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z1013 84),Z6719,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u71 Z2007 71),(R (R Z7757 u28 28) u116 116),(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3521⟩,⟨⟨Z295,(R (R Z5444 u100 100) u106 106),Z295,Z295⟩,⟨(R Z1207 u20 20),Z6831,(R Z1207 u20 20),(R Z1207 u20 20)⟩,Z2401,(R Z4364 u124 124)⟩,⟨⟨Z493,(R Z5592 u100 100),Z493,Z493⟩,⟨(R Z1499 u125 125),(R Z7058 u28 28),(R Z1499 u125 125),(R Z1499 u125 125)⟩,(R (R Z2766 u118 118) u125 125),Z4941⟩,⟨⟨(R u71 Z742 71),Z5742,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1724,(R Z7446 u28 28),Z1724,Z1724⟩,(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R Z5054 u124 124)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z5361 u100 100) u124 124),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1072,(R Z6746 u116 116),Z1072,Z1072⟩,⟨Z2044,Z7802,Z2044,Z2044⟩,Z3689⟩,⟨⟨(R u71 Z329 71),(R Z5486 u124 124),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u57 Z1248 57),Z6857,(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2507,(R Z4452 u115 115)⟩,⟨⟨(R u108 (R u76 Z587 76) 108),(R (R Z5645 u115 115) u124 124),(R u108 (R u76 Z587 76) 108),(R u108 (R u76 Z587 76) 108)⟩,⟨Z1557,(R Z7165 u116 116),Z1557,Z1557⟩,Z2854,Z4971⟩,⟨⟨(R u76 Z790 76),(R (R Z5779 u106 106) u115 115),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1822,Z7513,Z1822,Z1822⟩,Z3317,(R Z5250 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5392 u115 115),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1114,(R Z6777 u116 116),Z1114,Z1114⟩,(R u57 Z2100 57),(R Z4113 u124 124)⟩,⟨⟨(R u71 Z363 71),Z5515,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u94 Z1319 94),Z6901,(R u94 Z1319 94),(R u94 Z1319 94)⟩,(R (R (R Z2586 u54 54) u58 58) u178 178),(R (R Z4583 u106 106) u124 124)⟩,⟨⟨Z646,(R (R Z5671 u100 100) u106 106),Z646,Z646⟩,⟨Z1598,Z7258,Z1598,Z1598⟩,(R (R (R Z2904 u54 54) u64 64) u184 184),(R Z4999 u100 100)⟩,⟨⟨Z864,(R Z5835 u124 124),Z864,Z864⟩,⟨Z1902,Z7617,Z1902,Z1902⟩,Z3376,Z5288⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5411 u115 115),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1163 71),Z6799,(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R u107 Z2241 107),(R Z4266 u100 100)⟩,⟨⟨(R u65 Z431 65),(R Z5550 u106 106),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u76 Z1423 76),(R Z6980 u116 116),(R u76 Z1423 76),(R u76 Z1423 76)⟩,Z2674,(R Z4700 u115 115)⟩,⟨⟨(R u94 Z686 94),(R (R Z5701 u100 100) u115 115),(R u94 Z686 94),(R u94 Z686 94)⟩,⟨(R u94 Z1643 94),(R Z7343 u28 28),(R u94 Z1643 94),(R u94 Z1643 94)⟩,(R u121 Z2957 121),(R Z5034 u124 124)⟩,⟨⟨Z917,Z5859,Z917,Z917⟩,⟨Z1954,(R Z7690 u28 28),Z1954,Z1954⟩,Z3445,(R Z5312 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5346,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R u84 Z1020 84) u116 116),Z6724,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R u71 Z2016 71),Z7771,(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3547⟩,⟨⟨(R u7 Z314 7),(R Z5451 u100 100),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u84 Z1220 84),(R Z6839 u28 28),(R u84 Z1220 84),(R u84 Z1220 84)⟩,(R u107 Z2438 107),(R Z4402 u115 115)⟩,⟨⟨(R (R Z518 u12 12) u43 43),(R Z5598 u106 106),(R (R Z518 u12 12) u43 43),(R (R Z518 u12 12) u43 43)⟩,⟨(R u126 (R u94 Z1536 94) 126),(R Z7105 u116 116),(R u126 (R u94 Z1536 94) 126),(R u126 (R u94 Z1536 94) 126)⟩,Z2825,(R Z4947 u115 115)⟩,⟨⟨(R u71 Z749 71),(R Z5750 u124 124),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1757,(R Z7459 u116 116),Z1757,Z1757⟩,Z3231,Z5204⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5368 u115 115),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1076,Z6752,Z1076,Z1076⟩,⟨Z2049,Z7822,Z2049,Z2049⟩,Z3824⟩,⟨⟨(R u71 Z333 71),(R Z5494 u115 115),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u121 Z1271 121),Z6863,(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R u121 Z2538 121),(R (R Z4486 u100 100) u112 112)⟩,⟨⟨(R u108 (R u76 Z592 76) 108),(R Z5652 u124 124),(R u108 (R u76 Z592 76) 108),(R u108 (R u76 Z592 76) 108)⟩,⟨Z1566,Z7182,Z1566,Z1566⟩,Z2865,Z4978⟩,⟨⟨(R u1 Z814 1),(R (R Z5784 u106 106) u124 124),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1830,(R Z7568 u28 28),Z1830,Z1830⟩,Z3323,(R Z5257 u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z5397 u112 112),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u7 Z1132 7),(R Z6783 u28 28),(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R u121 Z2126 121),Z4196⟩,⟨⟨(R u71 Z367 71),(R Z5524 u100 100),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1341,(R Z6922 u28 28),Z1341,Z1341⟩,(R (R Z2611 u118 118) u122 122),Z4648⟩,⟨⟨Z651,(R (R Z5685 u100 100) u124 124),Z651,Z651⟩,⟨Z1603,Z7273,Z1603,Z1603⟩,(R (R Z2927 u116 116) u118 118),(R Z5007 u115 115)⟩,⟨⟨(R Z885 u20 20),(R (R Z5841 u112 112) u124 124),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1919,(R Z7641 u116 116),Z1919,Z1919⟩,Z3385,(R (R Z5293 u112 112) u115 115)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z5417 u124 124),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1171 71),Z6809,(R u71 Z1171 71),(R u71 Z1171 71)⟩,Z2313,(R Z4287 u112 112)⟩,⟨⟨Z450,(R (R Z5570 u112 112) u124 124),Z450,Z450⟩,⟨(R u84 (R u76 Z1434 76) 84),Z6991,(R u84 (R u76 Z1434 76) 84),(R u84 (R u76 Z1434 76) 84)⟩,Z2683,(R Z4722 u124 124)⟩,⟨⟨(R u7 Z707 7),(R (R Z5705 u100 100) u124 124),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u1 Z1672 1),(R (R Z7360 u28 28) u116 116),(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R Z5040 u112 112) u124 124)⟩,⟨⟨(R u84 Z945 84),(R (R Z5864 u115 115) u124 124),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R Z1973 u118 118),Z7697,(R Z1973 u118 118),(R Z1973 u118 118)⟩,Z3470,Z5321⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z5351,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1027,Z6730,Z1027,Z1027⟩,⟨(R u71 Z2023 71),Z7777,(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3613⟩,⟨⟨(R u71 Z320 71),Z5460,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u84 Z1226 84),(R Z6843 u28 28),(R u84 Z1226 84),(R u84 Z1226 84)⟩,(R u107 Z2444 107),(R Z4413 u124 124)⟩,⟨⟨(R u107 (R u76 Z529 76) 107),(R Z5611 u106 106),(R u107 (R u76 Z529 76) 107),(R u107 (R u76 Z529 76) 107)⟩,⟨(R u126 (R u94 Z1544 94) 126),(R Z7130 u28 28),(R u126 (R u94 Z1544 94) 126),(R u126 (R u94 Z1544 94) 126)⟩,Z2831,Z4955⟩,⟨⟨Z768,(R Z5765 u106 106),Z768,Z768⟩,⟨(R (R Z1764 u100 100) u106 106),(R Z7472 u116 116),(R (R Z1764 u100 100) u106 106),(R (R Z1764 u100 100) u106 106)⟩,(R (R (R Z3235 u61 61) u64 64) u191 191),Z5218⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5374 u106 106),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1088,Z6758,Z1088,Z1088⟩,(R (R Z2077 u100 100) u112 112),(R Z3947 u112 112)⟩,⟨⟨(R u7 Z337 7),Z5498,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u121 Z1279 121),Z6868,(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R u121 Z2551 121),(R (R Z4508 u100 100) u124 124)⟩,⟨⟨Z620,(R (R Z5661 u100 100) u124 124),Z620,Z620⟩,⟨Z1586,Z7208,Z1586,Z1586⟩,(R Z2874 u115 115),Z4985⟩,⟨⟨(R u65 Z843 65),(R (R Z5821 u112 112) u124 124),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z1843 u44 44) u164 164),(R Z7588 u28 28),(R (R Z1843 u44 44) u164 164),(R (R Z1843 u44 44) u164 164)⟩,Z3352,(R Z5266 u124 124)⟩⟩,⟨⟨⟨Z141,(R Z5402 u112 112),Z141,Z141⟩,⟨(R u7 Z1141 7),Z6787,(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R (R (R (R Z2159 u44 44) u46 46) u58 58) u170 170),(R Z4226 u112 112)⟩,⟨⟨Z386,(R (R Z5530 u100 100) u124 124),Z386,Z386⟩,⟨Z1372,Z6939,Z1372,Z1372⟩,Z2623,(R (R Z4668 u112 112) u124 124)⟩,⟨⟨Z657,(R (R Z5693 u100 100) u115 115),Z657,Z657⟩,⟨Z1614,(R Z7285 u116 116),Z1614,Z1614⟩,(R u57 Z2940 57),(R Z5015 u106 106)⟩,⟨⟨(R u84 Z894 84),(R (R Z5848 u112 112) u124 124),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1924,(R (R Z7650 u28 28) u116 116),Z1924,Z1924⟩,Z3415,Z5299⟩⟩,⟨⟨⟨Z267,Z5425,Z267,Z267⟩,⟨Z1182,Z6813,Z1182,Z1182⟩,(R (R (R Z2320 u46 46) u61 61) u173 173),(R Z4307 u124 124)⟩,⟨⟨Z460,Z5576,Z460,Z460⟩,⟨Z1464,Z7001,Z1464,Z1464⟩,Z2738,Z4926⟩,⟨⟨(R u7 Z716 7),(R Z5713 u106 106),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1695 65),Z7404,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u57 Z3022 57),(R Z5045 u124 124)⟩,⟨⟨(R u84 Z998 84),(R Z5869 u124 124),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u7 Z1981 7),(R Z7734 u28 28),(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3491,Z5326⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z5334,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u84 Z1007 84),Z6716,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u7 Z1995 7),(R Z7748 u28 28),(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3505⟩,⟨⟨Z289,Z5437,Z289,Z289⟩,⟨Z1202,Z6820,Z1202,Z1202⟩,(R (R Z2345 u110 110) u125 125),Z4340⟩,⟨⟨(R u76 Z477 76),(R Z5586 u124 124),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u94 Z1481 94),(R Z7020 u116 116),(R u94 Z1481 94),(R u94 Z1481 94)⟩,Z2757,(R Z4935 u124 124)⟩,⟨⟨(R u71 Z733 71),(R Z5738 u115 115),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1712,(R Z7432 u116 116),Z1712,Z1712⟩,(R u121 Z3057 121),(R Z5050 u115 115)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z5358 u100 100) u115 115),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1060,Z6741,Z1060,Z1060⟩,⟨Z2036,Z7797,Z2036,Z2036⟩,Z3661⟩,⟨⟨(R u71 Z326 71),(R Z5469 u106 106),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u57 Z1239 57),(R Z6854 u116 116),(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R (R (R (R Z2477 u44 44) u46 46) u64 64) u176 176),(R Z4431 u106 106)⟩,⟨⟨(R u108 (R u76 Z579 76) 108),(R Z5630 u124 124),(R u108 (R u76 Z579 76) 108),(R u108 (R u76 Z579 76) 108)⟩,⟨Z1554,(R Z7156 u116 116),Z1554,Z1554⟩,Z2849,Z4962⟩,⟨⟨(R Z779 u12 12),(R Z5775 u106 106),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R (R Z1814 u100 100) u115 115),Z7505,(R (R Z1814 u100 100) u115 115),(R (R Z1814 u100 100) u115 115)⟩,(R (R Z3260 u125 125) u128 128),(R Z5237 u106 106)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5380 u106 106) u124 124),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1105,(R Z6769 u28 28),Z1105,Z1105⟩,(R u57 Z2089 57),(R Z4082 u106 106)⟩,⟨⟨(R u7 Z343 7),(R Z5508 u124 124),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R Z6883 u116 116),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,(R (R (R Z2581 u54 54) u58 58) u178 178),(R Z4567 u106 106)⟩,⟨⟨Z635,(R (R Z5668 u100 100) u106 106),Z635,Z635⟩,⟨Z1594,(R Z7250 u28 28),Z1594,Z1594⟩,(R (R (R Z2899 u54 54) u64 64) u184 184),(R Z4996 u100 100)⟩,⟨⟨(R u65 Z853 65),(R Z5829 u115 115),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1894,Z7612,Z1894,Z1894⟩,Z3372,(R (R Z5275 u106 106) u124 124)⟩⟩,⟨⟨⟨(R u84 (R u76 Z184 76) 84),(R Z5408 u115 115),(R u84 (R u76 Z184 76) 84),(R u84 (R u76 Z184 76) 84)⟩,⟨(R u7 Z1149 7),Z6795,(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R u108 (R u107 Z2222 107) 108),(R Z4248 u124 124)⟩,⟨⟨(R u65 Z422 65),(R Z5545 u106 106),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1392,(R Z6972 u28 28),Z1392,Z1392⟩,Z2669,(R Z4688 u124 124)⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),(R (R Z5698 u100 100) u115 115),(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨(R u94 Z1633 94),Z7323,(R u94 Z1633 94),(R u94 Z1633 94)⟩,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R Z5029 u112 112)⟩,⟨⟨(R u84 Z905 84),(R Z5856 u115 115),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),(R Z7671 u116 116),(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,Z3428,(R Z5308 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5342 u106 106),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z1017 84),Z6720,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u71 Z2010 71),(R (R Z7761 u28 28) u116 116),(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z3522⟩,⟨⟨Z296,(R Z5446 u100 100),Z296,Z296⟩,⟨(R u84 Z1213 84),Z6832,(R u84 Z1213 84),(R u84 Z1213 84)⟩,Z2404,Z4368⟩,⟨⟨(R Z514 u12 12),(R (R Z5593 u100 100) u115 115),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u126 (R u94 Z1530 94) 126),Z7075,(R u126 (R u94 Z1530 94) 126),(R u126 (R u94 Z1530 94) 126)⟩,(R (R Z2767 u118 118) u125 125),(R Z4942 u106 106)⟩,⟨⟨(R u71 Z745 71),(R Z5743 u115 115),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1726,(R (R Z7451 u28 28) u116 116),Z1726,Z1726⟩,(R (R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64) u188 188),(R Z5056 u124 124)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5362 u100 100),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1073,Z6748,Z1073,Z1073⟩,⟨Z2046,(R Z7810 u116 116),Z2046,Z2046⟩,Z3756⟩,⟨⟨(R u71 Z330 71),Z5487,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u121 Z1265 121),Z6858,(R u121 Z1265 121),(R u121 Z1265 121)⟩,(R u57 Z2509 57),(R Z4464 u124 124)⟩,⟨⟨(R u108 (R u76 Z588 76) 108),(R Z5646 u115 115),(R u108 (R u76 Z588 76) 108),(R u108 (R u76 Z588 76) 108)⟩,⟨Z1558,(R Z7172 u116 116),Z1558,Z1558⟩,Z2855,(R Z4972 u112 112)⟩,⟨⟨(R u76 Z795 76),(R (R Z5780 u106 106) u115 115),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1824,(R Z7520 u116 116),Z1824,Z1824⟩,Z3319,(R Z5252 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z5393,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u94 Z1116 94),Z6780,(R u94 Z1116 94),(R u94 Z1116 94)⟩,(R u121 (R u107 Z2121 107) 121),(R Z4115 u124 124)⟩,⟨⟨(R u71 Z364 71),(R Z5516 u115 115),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u94 Z1320 94),Z6910,(R u94 Z1320 94),(R u94 Z1320 94)⟩,Z2596,(R (R Z4584 u106 106) u124 124)⟩,⟨⟨Z647,(R Z5681 u100 100),Z647,Z647⟩,⟨Z1600,Z7265,Z1600,Z1600⟩,Z2914,(R (R Z5000 u100 100) u124 124)⟩,⟨⟨Z871,(R Z5837 u124 124),Z871,Z871⟩,⟨Z1903,Z7622,Z1903,Z1903⟩,Z3378,(R Z5290 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5413 u124 124),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1165 71),(R Z6804 u116 116),(R u71 Z1165 71),(R u71 Z1165 71)⟩,Z2295,(R Z4276 u106 106)⟩,⟨⟨Z436,(R Z5564 u124 124),Z436,Z436⟩,⟨(R u84 Z1425 84),Z6981,(R u84 Z1425 84),(R u84 Z1425 84)⟩,Z2677,(R (R Z4704 u115 115) u124 124)⟩,⟨⟨(R u94 Z692 94),(R Z5702 u100 100),(R u94 Z692 94),(R u94 Z692 94)⟩,⟨(R Z1657 u128 128),(R Z7355 u28 28),(R Z1657 u128 128),(R Z1657 u128 128)⟩,(R u121 Z2961 121),(R Z5036 u112 112)⟩,⟨⟨Z928,(R Z5860 u124 124),Z928,Z928⟩,⟨Z1957,(R Z7691 u28 28),Z1957,Z1957⟩,Z3446,(R Z5315 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5347 u115 115),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R u84 Z1021 84) u116 116),Z6725,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R u71 Z2018 71),Z7773,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3550⟩,⟨⟨(R u7 Z317 7),(R (R Z5452 u100 100) u124 124),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u84 Z1221 84),(R Z6840 u28 28),(R u84 Z1221 84),(R u84 Z1221 84)⟩,(R u107 Z2439 107),(R Z4404 u115 115)⟩,⟨⟨(R u76 Z520 76),(R Z5606 u124 124),(R u76 Z520 76),(R u76 Z520 76)⟩,⟨(R u126 (R u94 Z1539 94) 126),(R Z7116 u116 116),(R u126 (R u94 Z1539 94) 126),(R u126 (R u94 Z1539 94) 126)⟩,Z2826,Z4948⟩,⟨⟨(R u71 Z751 71),(R Z5752 u124 124),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R (R Z1759 u100 100) u106 106),Z7461,(R (R Z1759 u100 100) u106 106),(R (R Z1759 u100 100) u106 106)⟩,(R (R (R Z3232 u61 61) u64 64) u191 191),(R Z5206 u124 124)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5369,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1077,(R Z6754 u28 28),Z1077,Z1077⟩,⟨Z2053,(R Z7825 u116 116),Z2053,Z2053⟩,Z3854⟩,⟨⟨Z334,Z5495,Z334,Z334⟩,⟨(R u121 Z1274 121),Z6864,(R u121 Z1274 121),(R u121 Z1274 121)⟩,(R u121 Z2541 121),(R Z4492 u100 100)⟩,⟨⟨(R u76 Z593 76),(R Z5657 u100 100),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1578,(R Z7192 u28 28),Z1578,Z1578⟩,Z2866,(R Z4979 u100 100)⟩,⟨⟨(R u1 Z817 1),(R Z5785 u106 106),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1831,Z7571,Z1831,Z1831⟩,Z3325,Z5262⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z5398 u112 112) u115 115),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u7 Z1135 7),Z6784,(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R u121 Z2128 121),Z4200⟩,⟨⟨(R u71 Z368 71),(R Z5526 u100 100),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1358,Z6925,Z1358,Z1358⟩,(R (R (R Z2612 u116 116) u118 118) u122 122),(R (R Z4654 u112 112) u115 115)⟩,⟨⟨Z652,(R (R (R Z5688 u100 100) u112 112) u115 115),Z652,Z652⟩,⟨Z1604,Z7275,Z1604,Z1604⟩,(R (R Z2928 u118 118) u128 128),Z5008⟩,⟨⟨(R Z887 u20 20),(R Z5842 u112 112),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1920,Z7642,Z1920,Z1920⟩,Z3386,(R Z5294 u112 112)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5419 u100 100),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1172 71),Z6810,(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R (R (R Z2316 u46 46) u61 61) u173 173),(R Z4294 u115 115)⟩,⟨⟨Z457,(R Z5571 u112 112),Z457,Z457⟩,⟨(R u84 (R u76 Z1437 76) 84),(R Z6994 u28 28),(R u84 (R u76 Z1437 76) 84),(R u84 (R u76 Z1437 76) 84)⟩,(R Z2692 u20 20),(R Z4724 u124 124)⟩,⟨⟨(R u7 Z710 7),(R Z5706 u100 100),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1689 65),Z7363,(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z3018,(R Z5041 u112 112)⟩,⟨⟨(R u84 Z948 84),(R (R Z5866 u115 115) u124 124),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R (R Z1974 u110 110) u118 118),(R Z7703 u116 116),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,Z3471,(R Z5322 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5353 u100 100) u106 106),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1032,Z6732,Z1032,Z1032⟩,⟨Z2030,(R Z7780 u116 116),Z2030,Z2030⟩,Z3644⟩,⟨⟨(R u71 Z321 71),(R Z5462 u124 124),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u84 Z1227 84),(R (R Z6846 u28 28) u116 116),(R u84 Z1227 84),(R u84 Z1227 84)⟩,(R u107 Z2446 107),(R Z4415 u124 124)⟩,⟨⟨(R u107 Z535 107),(R (R Z5612 u106 106) u115 115),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R u126 (R u94 Z1545 94) 126),Z7145,(R u126 (R u94 Z1545 94) 126),(R u126 (R u94 Z1545 94) 126)⟩,Z2832,(R Z4956 u106 106)⟩,⟨⟨Z772,(R (R Z5766 u106 106) u124 124),Z772,Z772⟩,⟨Z1768,(R Z7481 u116 116),Z1768,Z1768⟩,Z3254,(R Z5220 u124 124)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5375 u106 106) u112 112),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),Z6759,(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,(R (R Z2078 u100 100) u112 112),(R Z3955 u115 115)⟩,⟨⟨(R u7 Z338 7),(R (R Z5501 u115 115) u124 124),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u121 Z1280 121),Z6869,(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R Z2556 u115 115),(R Z4510 u100 100)⟩,⟨⟨Z621,(R (R Z5664 u100 100) u106 106),Z621,Z621⟩,⟨Z1588,Z7220,Z1588,Z1588⟩,(R Z2876 u115 115),(R Z4989 u124 124)⟩,⟨⟨(R u65 Z845 65),(R Z5823 u115 115),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1871,(R Z7591 u28 28),Z1871,Z1871⟩,Z3353,Z5267⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R Z5403 u115 115),(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨(R u7 Z1143 7),Z6788,(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R (R (R Z2161 u46 46) u58 58) u170 170),(R Z4234 u115 115)⟩,⟨⟨(R u1 Z389 1),(R Z5531 u100 100),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1388,(R Z6944 u116 116),Z1388,Z1388⟩,Z2632,(R Z4674 u115 115)⟩,⟨⟨Z663,(R Z5694 u100 100),Z663,Z663⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R Z7297 u28 28),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,(R u57 Z2941 57),(R (R Z5016 u106 106) u115 115)⟩,⟨⟨Z897,(R (R Z5850 u112 112) u124 124),Z897,Z897⟩,⟨Z1925,Z7652,Z1925,Z1925⟩,Z3422,Z5300⟩⟩,⟨⟨⟨Z268,(R Z5426 u115 115),Z268,Z268⟩,⟨Z1184,(R Z6816 u116 116),Z1184,Z1184⟩,Z2332,(R Z4308 u124 124)⟩,⟨⟨(R Z461 u12 12),(R (R Z5579 u115 115) u124 124),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),(R Z7007 u116 116),(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,(R (R (R Z2740 u54 54) u61 61) u181 181),(R Z4927 u106 106)⟩,⟨⟨(R u7 Z719 7),(R Z5714 u106 106),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1698 65),(R Z7409 u116 116),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u57 Z3029 57),Z5046⟩,⟨⟨(R u84 Z999 84),(R Z5871 u124 124),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u7 Z1987 7),(R Z7735 u28 28),(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3495,(R Z5328 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z5338 u124 124),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u84 Z1008 84),Z6717,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u7 Z1996 7),(R Z7749 u28 28),(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3517⟩,⟨⟨Z291,(R Z5438 u115 115),Z291,Z291⟩,⟨(R Z1203 u20 20),Z6822,(R Z1203 u20 20),(R Z1203 u20 20)⟩,(R (R Z2346 u110 110) u125 125),(R Z4342 u112 112)⟩,⟨⟨(R u76 Z480 76),(R Z5587 u100 100),(R u76 Z480 76),(R u76 Z480 76)⟩,⟨Z1485,Z7046,Z1485,Z1485⟩,Z2758,Z4936⟩,⟨⟨(R u71 Z739 71),Z5739,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1713,Z7437,Z1713,Z1713⟩,(R u121 (R u107 Z3060 107) 121),(R Z5052 u124 124)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z5359 u100 100),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1067,Z6742,Z1067,Z1067⟩,⟨Z2041,Z7798,Z2041,Z2041⟩,Z3663⟩,⟨⟨(R u71 Z327 71),(R (R Z5471 u106 106) u124 124),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u57 Z1242 57),Z6855,(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R (R (R Z2478 u46 46) u64 64) u176 176),(R Z4442 u112 112)⟩,⟨⟨(R u108 (R u76 Z581 76) 108),(R Z5641 u124 124),(R u108 (R u76 Z581 76) 108),(R u108 (R u76 Z581 76) 108)⟩,⟨Z1555,Z7157,Z1555,Z1555⟩,Z2850,(R Z4964 u124 124)⟩,⟨⟨(R Z780 u12 12),(R (R Z5777 u106 106) u124 124),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1819,(R Z7510 u116 116),Z1819,Z1819⟩,(R (R Z3261 u125 125) u128 128),(R Z5245 u124 124)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5390 u112 112),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u94 Z1107 94),Z6772,(R u94 Z1107 94),(R u94 Z1107 94)⟩,(R u57 Z2091 57),(R Z4094 u112 112)⟩,⟨⟨(R u71 Z361 71),(R Z5509 u100 100),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z6894,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R Z4572 u106 106) u115 115)⟩,⟨⟨Z641,(R (R Z5669 u100 100) u106 106),Z641,Z641⟩,⟨Z1595,(R Z7251 u28 28),Z1595,Z1595⟩,(R (R (R Z2900 u54 54) u64 64) u184 184),(R (R Z4997 u100 100) u115 115)⟩,⟨⟨(R u65 Z854 65),(R (R Z5830 u115 115) u124 124),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1899,Z7613,Z1899,Z1899⟩,Z3373,(R Z5276 u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5409 u115 115),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1158 71),(R Z6796 u28 28),(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R u108 (R u107 Z2223 107) 108),Z4256⟩,⟨⟨(R u65 Z424 65),(R (R Z5546 u106 106) u115 115),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1393,Z6973,Z1393,Z1393⟩,Z2671,(R Z4694 u115 115)⟩,⟨⟨(R u94 Z681 94),(R (R Z5699 u100 100) u115 115),(R u94 Z681 94),(R u94 Z681 94)⟩,⟨(R u94 Z1634 94),Z7325,(R u94 Z1634 94),(R u94 Z1634 94)⟩,(R u121 Z2955 121),Z5032⟩,⟨⟨(R u84 Z906 84),Z5857,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R (R (R Z1950 u46 46) u54 54) u166 166),Z7672,(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R (R Z1950 u46 46) u54 54) u166 166)⟩,Z3430,Z5309⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z5344,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R u84 Z1018 84) u116 116),(R Z6721 u28 28),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R u71 Z2012 71),(R (R Z7768 u28 28) u116 116),(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3524⟩,⟨⟨Z297,(R Z5448 u100 100),Z297,Z297⟩,⟨(R u84 Z1215 84),(R Z6837 u116 116),(R u84 Z1215 84),(R u84 Z1215 84)⟩,Z2409,Z4372⟩,⟨⟨(R (R Z515 u12 12) u43 43),(R (R Z5596 u100 100) u124 124),(R (R Z515 u12 12) u43 43),(R (R Z515 u12 12) u43 43)⟩,⟨(R u126 (R u94 Z1533 94) 126),Z7088,(R u126 (R u94 Z1533 94) 126),(R u126 (R u94 Z1533 94) 126)⟩,(R (R Z2769 u118 118) u125 125),(R Z4945 u112 112)⟩,⟨⟨(R u71 Z746 71),(R (R Z5745 u115 115) u124 124),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1729,Z7453,Z1729,Z1729⟩,(R (R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64) u188 188),(R Z5198 u106 106)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5363 u106 106),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1074,Z6749,Z1074,Z1074⟩,⟨Z2047,Z7818,Z2047,Z2047⟩,Z3800⟩,⟨⟨(R u71 Z331 71),(R Z5488 u112 112),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u121 Z1268 121),(R Z6861 u116 116),(R u121 Z1268 121),(R u121 Z1268 121)⟩,(R u57 Z2512 57),(R (R Z4474 u100 100) u106 106)⟩,⟨⟨(R u108 (R u76 Z590 76) 108),(R Z5648 u124 124),(R u108 (R u76 Z590 76) 108),(R u108 (R u76 Z590 76) 108)⟩,⟨Z1559,(R Z7178 u28 28),Z1559,Z1559⟩,Z2859,Z4973⟩,⟨⟨(R u76 Z801 76),(R (R (R Z5781 u106 106) u115 115) u124 124),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨Z1825,Z7521,Z1825,Z1825⟩,Z3321,(R (R Z5253 u100 100) u115 115)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z5394,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u94 Z1119 94),Z6781,(R u94 Z1119 94),(R u94 Z1119 94)⟩,(R u121 (R u107 Z2123 107) 121),(R Z4116 u124 124)⟩,⟨⟨(R u71 Z365 71),(R Z5519 u124 124),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u94 Z1331 94),(R Z6915 u116 116),(R u94 Z1331 94),(R u94 Z1331 94)⟩,(R (R (R Z2607 u116 116) u118 118) u122 122),(R Z4632 u115 115)⟩,⟨⟨Z649,(R (R Z5682 u100 100) u115 115),Z649,Z649⟩,⟨Z1601,(R Z7270 u116 116),Z1601,Z1601⟩,(R (R (R Z2925 u116 116) u118 118) u128 128),(R Z5001 u100 100)⟩,⟨⟨Z873,(R (R Z5838 u112 112) u115 115),Z873,Z873⟩,⟨Z1905,(R Z7633 u28 28),Z1905,Z1905⟩,Z3382,Z5291⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z5414,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1167 71),Z6806,(R u71 Z1167 71),(R u71 Z1167 71)⟩,Z2306,(R Z4285 u112 112)⟩,⟨⟨Z440,(R Z5566 u112 112),Z440,Z440⟩,⟨(R u76 Z1426 76),Z6983,(R u76 Z1426 76),(R u76 Z1426 76)⟩,Z2678,(R Z4708 u115 115)⟩,⟨⟨(R Z700 u110 110),(R (R Z5703 u100 100) u124 124),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R u1 Z1663 1),(R Z7356 u28 28),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u121 Z2962 121),(R (R Z5037 u112 112) u115 115)⟩,⟨⟨(R Z938 u20 20),Z5861,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1963,(R (R Z7695 u28 28) u116 116),Z1963,Z1963⟩,Z3447,(R Z5317 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5348,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R u84 Z1022 84) u116 116),Z6726,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R u71 Z2019 71),(R Z7774 u116 116),(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3609⟩,⟨⟨(R u71 Z318 71),(R Z5453 u100 100),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1223,(R Z6841 u28 28),Z1223,Z1223⟩,(R u107 Z2440 107),Z4408⟩,⟨⟨(R u76 Z522 76),(R Z5609 u106 106),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u126 (R u94 Z1541 94) 126),Z7121,(R u126 (R u94 Z1541 94) 126),(R u126 (R u94 Z1541 94) 126)⟩,Z2827,(R Z4950 u124 124)⟩,⟨⟨Z758,(R (R Z5761 u106 106) u112 112),Z758,Z758⟩,⟨(R (R Z1760 u100 100) u106 106),(R Z7466 u116 116),(R (R Z1760 u100 100) u106 106),(R (R Z1760 u100 100) u106 106)⟩,(R (R (R Z3233 u61 61) u64 64) u191 191),(R Z5210 u100 100)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5371 u124 124),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1079,Z6756,Z1079,Z1079⟩,⟨Z2059,(R Z7830 u116 116),Z2059,Z2059⟩,Z3866⟩,⟨⟨(R u7 Z335 7),Z5496,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u121 Z1276 121),Z6866,(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R u121 Z2542 121),(R (R Z4496 u100 100) u115 115)⟩,⟨⟨Z599,(R (R Z5658 u100 100) u115 115),Z599,Z599⟩,⟨Z1583,Z7195,Z1583,Z1583⟩,(R Z2872 u115 115),(R Z4981 u106 106)⟩,⟨⟨(R u1 Z823 1),(R (R Z5786 u106 106) u124 124),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1834,Z7577,Z1834,Z1834⟩,Z3326,(R Z5263 u115 115)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z5399 u112 112),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1137 7),Z6785,(R u7 Z1137 7),(R u7 Z1137 7)⟩,Z2145,Z4204⟩,⟨⟨(R u71 Z369 71),(R (R Z5527 u100 100) u115 115),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R (R Z1363 u28 28) u155 155),Z6935,(R (R Z1363 u28 28) u155 155),(R (R Z1363 u28 28) u155 155)⟩,Z2619,(R (R Z4656 u112 112) u115 115)⟩,⟨⟨Z653,(R (R Z5690 u100 100) u112 112),Z653,Z653⟩,⟨Z1605,(R Z7276 u116 116),Z1605,Z1605⟩,(R (R (R Z2930 u116 116) u118 118) u128 128),Z5011⟩,⟨⟨(R Z890 u20 20),(R (R Z5843 u112 112) u115 115),(R Z890 u20 20),(R Z890 u20 20)⟩,⟨Z1921,(R Z7645 u28 28),Z1921,Z1921⟩,Z3388,(R (R Z5296 u112 112) u124 124)⟩⟩,⟨⟨⟨Z247,(R Z5421 u106 106),Z247,Z247⟩,⟨(R u71 Z1174 71),Z6811,(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R (R (R Z2318 u46 46) u61 61) u173 173),(R Z4305 u124 124)⟩,⟨⟨Z458,Z5574,Z458,Z458⟩,⟨Z1447,(R Z6995 u28 28),Z1447,Z1447⟩,Z2719,(R Z4732 u124 124)⟩,⟨⟨(R u7 Z713 7),(R (R Z5707 u100 100) u124 124),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1692 65),Z7378,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u57 Z3019 57),(R Z5042 u115 115)⟩,⟨⟨(R Z969 u115 115),(R Z5867 u115 115),(R Z969 u115 115),(R Z969 u115 115)⟩,⟨(R (R Z1975 u110 110) u118 118),Z7717,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,Z3472,Z5323⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z5355 u100 100),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1041,Z6735,Z1041,Z1041⟩,⟨Z2032,(R Z7789 u116 116),Z2032,Z2032⟩,Z3645⟩,⟨⟨(R u71 Z322 71),(R (R Z5466 u106 106) u112 112),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1228,Z6848,Z1228,Z1228⟩,(R Z2451 u112 112),(R Z4416 u124 124)⟩,⟨⟨(R u76 Z574 76),(R Z5613 u106 106),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u126 (R u94 Z1546 94) 126),(R Z7150 u116 116),(R u126 (R u94 Z1546 94) 126),(R u126 (R u94 Z1546 94) 126)⟩,Z2836,(R Z4959 u112 112)⟩,⟨⟨Z773,(R (R (R Z5772 u106 106) u112 112) u124 124),Z773,Z773⟩,⟨Z1771,Z7494,Z1771,Z1771⟩,Z3257,Z5221⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5376 u106 106),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),(R Z6762 u116 116),(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,(R (R Z2081 u100 100) u112 112),Z4064⟩,⟨⟨(R u7 Z339 7),(R Z5502 u115 115),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1282,(R Z6872 u116 116),Z1282,Z1282⟩,Z2560,(R Z4536 u115 115)⟩,⟨⟨Z626,(R (R (R Z5665 u100 100) u106 106) u112 112),Z626,Z626⟩,⟨Z1589,(R Z7225 u116 116),Z1589,Z1589⟩,(R Z2877 u115 115),Z4990⟩,⟨⟨(R u65 Z847 65),Z5824,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1879,(R (R Z7595 u28 28) u116 116),Z1879,Z1879⟩,Z3355,(R Z5271 u106 106)⟩⟩,⟨⟨⟨(R Z163 u12 12),Z5404,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u7 Z1145 7),(R Z6791 u116 116),(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R (R (R (R Z2162 u44 44) u46 46) u58 58) u170 170),(R Z4236 u115 115)⟩,⟨⟨(R u1 Z392 1),Z5536,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1389,Z6950,Z1389,Z1389⟩,(R Z2635 u179 179),(R Z4676 u115 115)⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),(R Z5695 u100 100),(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z7300,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,(R u57 Z2945 57),(R Z5017 u106 106)⟩,⟨⟨(R u84 Z901 84),(R (R Z5852 u112 112) u124 124),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1931,(R Z7658 u116 116),Z1931,Z1931⟩,Z3424,(R Z5301 u124 124)⟩⟩,⟨⟨⟨Z269,(R Z5429 u124 124),Z269,Z269⟩,⟨Z1191,Z6817,Z1191,Z1191⟩,Z2336,Z4316⟩,⟨⟨(R Z462 u12 12),(R Z5580 u115 115),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),Z7008,(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,(R (R (R Z2741 u54 54) u61 61) u181 181),Z4931⟩,⟨⟨(R u7 Z720 7),(R (R Z5715 u106 106) u124 124),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1701 65),Z7416,(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R u57 Z3031 57),(R Z5047 u115 115)⟩,⟨⟨(R u84 Z1001 84),(R Z5872 u124 124),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u7 Z1990 7),(R (R Z7739 u28 28) u116 116),(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3498,(R Z5330 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z5339,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u84 Z1010 84),Z6718,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u7 Z1997 7),(R (R Z7752 u28 28) u116 116),(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3519⟩,⟨⟨Z294,(R Z5441 u124 124),Z294,Z294⟩,⟨(R Z1205 u20 20),(R Z6829 u28 28),(R Z1205 u20 20),(R Z1205 u20 20)⟩,(R Z2347 u125 125),(R Z4352 u115 115)⟩,⟨⟨(R Z491 u106 106),(R (R Z5588 u100 100) u106 106),(R Z491 u106 106),(R Z491 u106 106)⟩,⟨Z1487,(R Z7051 u116 116),Z1487,Z1487⟩,Z2761,(R Z4940 u100 100)⟩,⟨⟨(R u71 Z740 71),(R Z5741 u124 124),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1723,(R Z7442 u116 116),Z1723,Z1723⟩,(R (R (R (R Z3092 u44 44) u58 58) u64 64) u188 188),Z5053⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5360 u100 100),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1070,Z6743,Z1070,Z1070⟩,⟨Z2042,(R Z7801 u116 116),Z2042,Z2042⟩,Z3668⟩,⟨⟨(R u71 Z328 71),(R Z5472 u106 106),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u57 Z1244 57),Z6856,(R u57 Z1244 57),(R u57 Z1244 57)⟩,(R (R (R (R Z2480 u44 44) u46 46) u64 64) u176 176),(R Z4450 u115 115)⟩,⟨⟨(R u108 (R u76 Z582 76) 108),Z5642,(R u108 (R u76 Z582 76) 108),(R u108 (R u76 Z582 76) 108)⟩,⟨Z1556,(R Z7161 u116 116),Z1556,Z1556⟩,Z2853,(R Z4967 u100 100)⟩,⟨⟨(R u76 Z785 76),(R Z5778 u106 106),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1821,Z7511,Z1821,Z1821⟩,(R Z3263 u125 125),(R (R Z5248 u100 100) u106 106)⟩⟩,⟨⟨⟨Z88,Z5391,Z88,Z88⟩,⟨(R u94 Z1110 94),Z6773,(R u94 Z1110 94),(R u94 Z1110 94)⟩,(R u57 Z2093 57),(R Z4102 u115 115)⟩,⟨⟨(R u71 Z362 71),(R Z5511 u106 106),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R Z6899 u116 116),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R Z4581 u106 106) u124 124)⟩,⟨⟨Z644,(R (R (R Z5670 u100 100) u106 106) u124 124),Z644,Z644⟩,⟨Z1597,(R (R Z7255 u28 28) u116 116),Z1597,Z1597⟩,(R (R (R Z2902 u54 54) u64 64) u184 184),(R Z4998 u100 100)⟩,⟨⟨(R u65 Z856 65),(R Z5833 u124 124),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1900,(R Z7616 u116 116),Z1900,Z1900⟩,Z3375,(R Z5287 u115 115)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z5410 u115 115) u124 124),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1161 71),Z6798,(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R u108 (R u107 Z2225 107) 108),Z4260⟩,⟨⟨(R u65 Z430 65),(R (R Z5549 u106 106) u124 124),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u84 Z1422 84),Z6976,(R u84 Z1422 84),(R u84 Z1422 84)⟩,Z2672,(R Z4696 u115 115)⟩,⟨⟨(R u94 Z684 94),(R (R (R Z5700 u100 100) u115 115) u124 124),(R u94 Z684 94),(R u94 Z684 94)⟩,⟨Z1637,(R Z7333 u28 28),Z1637,Z1637⟩,(R u121 Z2956 121),Z5033⟩,⟨⟨Z915,(R Z5858 u124 124),Z915,Z915⟩,⟨Z1951,(R Z7676 u116 116),Z1951,Z1951⟩,Z3441,(R Z5310 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5345 u112 112),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R u84 Z1019 84) u116 116),Z6723,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R u71 Z2013 71),Z7769,(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3545⟩,⟨⟨Z298,(R (R Z5449 u100 100) u115 115),Z298,Z298⟩,⟨(R u84 Z1219 84),Z6838,(R u84 Z1219 84),(R u84 Z1219 84)⟩,Z2411,(R Z4394 u112 112)⟩,⟨⟨(R (R Z517 u12 12) u43 43),(R Z5597 u100 100),(R (R Z517 u12 12) u43 43),(R (R Z517 u12 12) u43 43)⟩,⟨(R u126 (R u94 Z1535 94) 126),Z7100,(R u126 (R u94 Z1535 94) 126),(R u126 (R u94 Z1535 94) 126)⟩,(R (R Z2770 u118 118) u125 125),Z4946⟩,⟨⟨(R u71 Z748 71),(R Z5748 u124 124),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1744,Z7454,Z1744,Z1744⟩,Z3211,Z5202⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5367,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1075,Z6751,Z1075,Z1075⟩,⟨Z2048,(R Z7821 u116 116),Z2048,Z2048⟩,Z3823⟩,⟨⟨(R u71 Z332 71),(R (R Z5492 u112 112) u124 124),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u121 Z1270 121),Z6862,(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R u57 Z2518 57),(R (R Z4476 u100 100) u106 106)⟩,⟨⟨(R u108 (R u76 Z591 76) 108),(R Z5650 u124 124),(R u108 (R u76 Z591 76) 108),(R u108 (R u76 Z591 76) 108)⟩,⟨Z1560,Z7181,Z1560,Z1560⟩,Z2860,(R Z4977 u124 124)⟩,⟨⟨(R Z808 u112 112),(R (R Z5782 u106 106) u115 115),(R Z808 u112 112),(R Z808 u112 112)⟩,⟨Z1828,(R Z7537 u116 116),Z1828,Z1828⟩,Z3322,(R (R Z5256 u100 100) u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5395 u124 124),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1125 u118 118),Z6782,(R Z1125 u118 118),(R Z1125 u118 118)⟩,(R u121 (R u107 Z2125 107) 121),Z4120⟩,⟨⟨(R u71 Z366 71),(R (R Z5522 u100 100) u106 106),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1338 u122 122),Z6920,(R Z1338 u122 122),(R Z1338 u122 122)⟩,(R (R (R Z2608 u116 116) u118 118) u122 122),(R Z4644 u124 124)⟩,⟨⟨Z650,(R Z5684 u100 100),Z650,Z650⟩,⟨Z1602,Z7272,Z1602,Z1602⟩,(R (R (R Z2926 u116 116) u118 118) u128 128),Z5006⟩,⟨⟨Z882,(R Z5839 u112 112),Z882,Z882⟩,⟨Z1914,Z7634,Z1914,Z1914⟩,Z3384,(R Z5292 u112 112)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z5415 u124 124),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1169 71),(R Z6808 u28 28),(R u71 Z1169 71),(R u71 Z1169 71)⟩,Z2310,(R Z4286 u112 112)⟩,⟨⟨Z446,(R (R Z5567 u112 112) u115 115),Z446,Z446⟩,⟨(R u84 (R u76 Z1428 76) 84),(R Z6990 u116 116),(R u84 (R u76 Z1428 76) 84),(R u84 (R u76 Z1428 76) 84)⟩,Z2680,(R Z4716 u124 124)⟩,⟨⟨Z705,(R Z5704 u100 100),Z705,Z705⟩,⟨(R u1 Z1666 1),(R Z7357 u28 28),(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u121 Z2963 121),(R Z5038 u112 112)⟩,⟨⟨(R Z940 u20 20),(R Z5862 u124 124),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R (R Z1971 u110 110) u118 118),(R Z7696 u28 28),(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,Z3469,(R Z5320 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5350 u124 124),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1023,(R Z6729 u116 116),Z1023,Z1023⟩,⟨(R u71 Z2022 71),Z7775,(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3610⟩,⟨⟨(R u71 Z319 71),Z5458,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u84 Z1225 84),(R Z6842 u28 28),(R u84 Z1225 84),(R u84 Z1225 84)⟩,Z2443,Z4412⟩,⟨⟨(R u107 (R u76 Z523 76) 107),(R (R Z5610 u106 106) u112 112),(R u107 (R u76 Z523 76) 107),(R u107 (R u76 Z523 76) 107)⟩,⟨(R u126 (R u94 Z1542 94) 126),(R Z7126 u116 116),(R u126 (R u94 Z1542 94) 126),(R u126 (R u94 Z1542 94) 126)⟩,Z2830,Z4951⟩,⟨⟨Z762,(R (R Z5763 u106 106) u115 115),Z762,Z762⟩,⟨(R (R Z1762 u100 100) u106 106),Z7469,(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,(R (R (R Z3234 u61 61) u64 64) u191 191),(R Z5217 u115 115)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5372,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1082,Z6757,Z1082,Z1082⟩,⟨Z2072,(R Z7832 u116 116),Z2072,Z2072⟩,Z3868⟩,⟨⟨(R u7 Z336 7),(R Z5497 u124 124),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u121 Z1277 121),(R Z6867 u116 116),(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R u121 Z2550 121),(R (R Z4506 u100 100) u124 124)⟩,⟨⟨Z609,(R Z5660 u100 100),Z609,Z609⟩,⟨Z1584,(R Z7200 u116 116),Z1584,Z1584⟩,(R Z2873 u115 115),Z4983⟩,⟨⟨(R u65 Z840 65),(R (R Z5788 u106 106) u124 124),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1837,Z7587,Z1837,Z1837⟩,Z3351,Z5264⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z5401 u112 112) u124 124),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u7 Z1139 7),Z6786,(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R (R (R (R Z2157 u44 44) u46 46) u58 58) u170 170),(R Z4215 u106 106)⟩,⟨⟨(R u71 Z370 71),(R Z5529 u100 100),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R Z1364 u28 28) u155 155),(R Z6936 u28 28),(R (R Z1364 u28 28) u155 155),(R (R Z1364 u28 28) u155 155)⟩,Z2620,(R (R Z4666 u112 112) u124 124)⟩,⟨⟨Z654,(R (R (R Z5691 u100 100) u112 112) u124 124),Z654,Z654⟩,⟨Z1606,Z7277,Z1606,Z1606⟩,(R u57 Z2939 57),(R (R Z5014 u106 106) u112 112)⟩,⟨⟨(R u84 Z892 84),(R (R (R Z5845 u112 112) u115 115) u124 124),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1923,(R Z7646 u28 28),Z1923,Z1923⟩,Z3413,(R Z5298 u115 115)⟩⟩,⟨⟨⟨Z265,(R Z5424 u112 112),Z265,Z265⟩,⟨(R u71 Z1175 71),Z6812,(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R (R (R Z2319 u46 46) u61 61) u173 173),(R Z4306 u124 124)⟩,⟨⟨Z459,(R Z5575 u124 124),Z459,Z459⟩,⟨Z1461,(R (R Z6999 u28 28) u116 116),Z1461,Z1461⟩,Z2735,(R Z4925 u100 100)⟩,⟨⟨(R u7 Z714 7),(R (R Z5712 u106 106) u115 115),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1694 65),(R Z7401 u28 28),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u57 Z3020 57),Z5043⟩,⟨⟨(R u84 Z997 84),(R (R Z5868 u115 115) u124 124),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R (R Z1976 u110 110) u118 118),(R Z7732 u116 116),(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,Z3489,(R Z5325 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z5356 u100 100) u112 112),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1044,(R Z6738 u28 28),Z1044,Z1044⟩,⟨Z2033,Z7790,Z2033,Z2033⟩,Z3647⟩,⟨⟨(R u71 Z324 71),(R Z5467 u106 106),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1232,Z6849,Z1232,Z1232⟩,Z2463,Z4420⟩,⟨⟨(R u108 (R u76 Z576 76) 108),(R (R Z5615 u106 106) u124 124),(R u108 (R u76 Z576 76) 108),(R u108 (R u76 Z576 76) 108)⟩,⟨(R u94 Z1547 94),Z7152,(R u94 Z1547 94),(R u94 Z1547 94)⟩,Z2839,Z4960⟩,⟨⟨Z774,(R (R Z5773 u106 106) u112 112),Z774,Z774⟩,⟨(R Z1791 u43 43),(R Z7502 u28 28),(R Z1791 u43 43),(R Z1791 u43 43)⟩,(R (R Z3258 u125 125) u128 128),(R Z5233 u124 124)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5377 u106 106) u115 115),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),Z6764,(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,(R (R Z2082 u100 100) u112 112),Z4072⟩,⟨⟨(R u7 Z340 7),(R Z5504 u124 124),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1288,(R Z6876 u116 116),Z1288,Z1288⟩,Z2563,(R Z4548 u124 124)⟩,⟨⟨Z629,(R (R Z5666 u100 100) u106 106),Z629,Z629⟩,⟨Z1591,Z7231,Z1591,Z1591⟩,Z2878,(R (R Z4992 u100 100) u106 106)⟩,⟨⟨(R u65 Z849 65),(R Z5826 u124 124),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1885,Z7597,Z1885,Z1885⟩,Z3357,(R (R Z5272 u106 106) u115 115)⟩⟩,⟨⟨⟨(R u84 Z179 84),(R Z5406 u124 124),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u7 Z1146 7),Z6793,(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R u108 (R u107 Z2217 107) 108),(R Z4245 u124 124)⟩,⟨⟨(R u1 Z398 1),(R Z5540 u124 124),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1390,(R Z6957 u116 116),Z1390,Z1390⟩,Z2667,(R Z4685 u124 124)⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),(R (R Z5696 u100 100) u124 124),(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨(R (R (R Z1630 u30 30) u64 64) u160 160),(R Z7305 u116 116),(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R (R Z1630 u30 30) u64 64) u160 160)⟩,(R u57 Z2946 57),(R (R Z5019 u106 106) u124 124)⟩,⟨⟨(R u84 Z903 84),(R Z5854 u115 115),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R (R (R Z1945 u46 46) u54 54) u166 166),Z7659,(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R Z1945 u46 46) u54 54) u166 166)⟩,Z3425,Z5302⟩⟩,⟨⟨⟨Z270,(R Z5431 u100 100),Z270,Z270⟩,⟨Z1196,Z6818,Z1196,Z1196⟩,(R (R Z2342 u110 110) u125 125),(R Z4322 u100 100)⟩,⟨⟨(R u76 Z467 76),(R Z5582 u124 124),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),Z7016,(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,(R (R (R Z2743 u54 54) u61 61) u181 181),(R Z4932 u115 115)⟩,⟨⟨(R u7 Z722 7),(R Z5716 u106 106),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1703 65),(R Z7421 u116 116),(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u57 Z3033 57),(R Z5048 u115 115)⟩,⟨⟨(R u84 Z1002 84),Z6714,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u7 Z1992 7),(R Z7741 u28 28),(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3500,Z5332⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20333 ok20333)
