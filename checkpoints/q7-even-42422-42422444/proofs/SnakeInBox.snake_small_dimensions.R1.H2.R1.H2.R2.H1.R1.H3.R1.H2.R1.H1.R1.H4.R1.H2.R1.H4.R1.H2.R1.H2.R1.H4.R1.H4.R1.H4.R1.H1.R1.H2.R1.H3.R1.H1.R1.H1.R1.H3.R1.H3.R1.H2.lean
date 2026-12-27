import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s35896 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3473755) (lf 90117) (lf 90117)) (node (lf 11208532131) (lf 136350717116456) (lf 11208532131) (lf 11208532131)) (node (lf 125908377182341) (lf 131956428636256) (lf 125908377182341) (lf 125908377182341)) (node (lf 66527500755045) (lf 134704670769240) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 42334217805837) (lf 10469212171) (lf 42334217805837) (lf 42334217805837)) (node (lf 2751782921) (lf 136350985551916) (lf 2751782921) (lf 2751782921)) (node (lf 1695949) (lf 116556688998484) (lf 1695949) (lf 1695949)) (node (lf 1153054011731837104) (lf 8781623039076013375510) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 46731190509587) (lf 1117010364392734806) (lf 46731190509587) (lf 46731190509587)) (node (lf 7449600047) (lf 8265060178308352278580) (lf 7449600047) (lf 7449600047)) (node (lf 1777753) (lf 1035951068054077536) (lf 1777753) (lf 1777753)) (lf 1007707)) (node (node (lf 33537319477275) (lf 7822338307344378200092) (lf 33537319477275) (lf 33537319477275)) (node (lf 8120623157) (lf 8486466144289054965814) (lf 8120623157) (lf 8120623157)) (node (lf 123160269275294) (lf 1103512760522489876) (lf 123160269275294) (lf 123160269275294)) (lf 3293467))) (node (node (node (lf 1335431) (lf 3424615) (lf 1335431) (lf 1335431)) (node (lf 55528894308389) (lf 8265105207707556298792) (lf 55528894308389) (lf 55528894308389)) (node (lf 1630405) (lf 16107159664) (lf 1630405) (lf 1630405)) (node (lf 61030076604459) (lf 747672311913824264) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 385041) (lf 12080021511) (lf 385041) (lf 385041)) (node (lf 97318121808009) (lf 954857687458938924) (lf 97318121808009) (lf 97318121808009)) (node (lf 1080987069697327248) (lf 1117009263874359380) (lf 1080987069697327248) (lf 1080987069697327248)) (node (lf 2007251) (lf 8191147093527231856678) (lf 2007251) (lf 2007251))) (node (node (lf 14295670933) (lf 92369446043676) (lf 14295670933) (lf 14295670933)) (node (lf 1466419) (lf 9150548929844295155764) (lf 1466419) (lf 1466419)) (node (lf 16711885013) (lf 126452293779558) (lf 16711885013) (lf 16711885013)) (lf 1941725)) (node (node (lf 121506572181645) (lf 954848891365916700) (lf 121506572181645) (lf 121506572181645)) (node (lf 4094074909) (lf 8855464076158700388406) (lf 4094074909) (lf 4094074909)) (node (lf 1859683) (lf 1103475377931894816) (lf 1859683) (lf 1859683)) (lf 3195179))) (node (node (node (lf 11074084997) (lf 3408241) (lf 11074084997) (lf 11074084997)) (node (lf 99517413499013) (lf 1026913082473742376) (lf 99517413499013) (lf 99517413499013)) (node (lf 113263389532354) (lf 112157300310092) (lf 113263389532354) (lf 113263389532354)) (node (lf 7315497005) (lf 7231790286609372577804) (lf 7315497005) (lf 7315497005))) (node (node (lf 2214731789) (lf 14362001419) (lf 2214731789) (lf 2214731789)) (node (lf 26941055131661) (lf 9150620983040286703660) (lf 26941055131661) (lf 26941055131661)) (node (lf 102762974726248130400632900) (lf 1026938371241181270) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2007253) (lf 8781623053369664536624) (lf 2007253) (lf 2007253))) (node (node (lf 14429905047) (lf 6715425576528734748700) (lf 14429905047) (lf 14429905047)) (node (lf 4094074917) (lf 9150666023434607001652) (lf 4094074917) (lf 4094074917)) (node (lf 6510321755) (lf 1103489669972656136) (lf 6510321755) (lf 6510321755)) (lf 3252619)) (node (node (lf 6375596055) (lf 8855211866882985787432) (lf 6375596055) (lf 6375596055)) (node (lf 5033746499) (lf 126457528238156) (lf 5033746499) (lf 5033746499)) (node (lf 107598678076773038304280644) (lf 90168208719908) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3162431))) (node (node (node (lf 1122313) (lf 3187075) (lf 1122313) (lf 1122313)) (node (lf 88859811120685952352403462) (lf 7527091331768779194412) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 5302214727) (lf 9150666036628746534988) (lf 5302214727) (lf 5302214727)) (node (lf 132507192058063) (lf 8191327223218675843084) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1543675923) (lf 16643981319) (lf 1543675923) (lf 1543675923)) (node (lf 130303739076749) (lf 9150404814656219037748) (lf 130303739076749) (lf 130303739076749)) (node (lf 52232775720983) (lf 123153758814298) (lf 52232775720983) (lf 52232775720983)) (lf 16577781975)) (node (node (lf 87970997764232) (lf 8412535038512355262492) (lf 87970997764232) (lf 87970997764232)) (node (lf 3691307031) (lf 8265060179407863906358) (lf 3691307031) (lf 3691307031)) (node (lf 1008927826794610844) (lf 1103490769752735756) (lf 1008927826794610844) (lf 1008927826794610844)) (lf 3162383)) (node (node (lf 1297089471455674384) (lf 8264961092519480180776) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 11953940561512599404548) (lf 125358687682646) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 108203214782563847118798886) (lf 134702925938750) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3375437)))) (node (node (node (node (lf 155659) (lf 3375457) (lf 155659) (lf 155659)) (node (lf 11476983971) (lf 8265060171711282511912) (lf 11476983971) (lf 11476983971)) (node (lf 12027736546106338197510) (lf 15301689444) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 66527500754985) (lf 1103512765488545886) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 95118293082253) (lf 11274616843) (lf 95118293082253) (lf 95118293082253)) (node (lf 26940786647049) (lf 918828888023990316) (lf 26940786647049) (lf 26940786647049)) (node (lf 1974479) (lf 8855446078252865290324) (lf 1974479) (lf 1974479)) (node (lf 974947) (lf 747685506053357600) (lf 974947) (lf 974947))) (node (node (lf 10182836931262867980292) (lf 136348502523994) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 11215841098488869093392) (lf 9150503893848021368884) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 66526963769429) (lf 9150666047623862812768) (lf 66526963769429) (lf 66526963769429)) (lf 958525)) (node (node (lf 33537319477269) (lf 8486421093999130017820) (lf 33537319477269) (lf 33537319477269)) (node (lf 171531867439156) (lf 963870384271835190) (lf 171531867439156) (lf 171531867439156)) (node (lf 53332690018337) (lf 1103489670912180246) (lf 53332690018337) (lf 53332690018337)) (lf 3178785))) (node (node (node (lf 1597603) (lf 3309929) (lf 1597603) (lf 1597603)) (node (lf 95119098552483) (lf 9150548923247225389096) (lf 95119098552483) (lf 95119098552483)) (node (lf 1630345) (lf 8265096220299510841420) (lf 1630345) (lf 1630345)) (node (lf 109412288167125515646877738) (lf 855758702970912776) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 647199) (lf 1008905281637974068) (lf 647199) (lf 647199)) (node (lf 92919873962120) (lf 94565114265644) (lf 92919873962120) (lf 92919873962120)) (node (lf 6107619411) (lf 1117009264277127252) (lf 6107619411) (lf 6107619411)) (node (lf 2023603) (lf 855775195645329446) (lf 2023603) (lf 2023603))) (node (node (lf 117110136283269) (lf 8264898035527627112476) (lf 117110136283269) (lf 117110136283269)) (node (lf 1482931) (lf 1080962874132348980) (lf 1482931) (lf 1482931)) (node (lf 1843417) (lf 1117024657037197418) (lf 1843417) (lf 1843417)) (lf 69826438225983)) (node (node (lf 8117414157133615939724) (lf 1116978477548650524) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1548445) (lf 1035927978309894198) (lf 1548445) (lf 1548445)) (node (lf 7181459523) (lf 1103500666699710496) (lf 7181459523) (lf 7181459523)) (lf 3522861))) (node (node (node (lf 11074183301) (lf 3359091) (lf 11074183301) (lf 11074183301)) (node (lf 6641602578041397330052) (lf 9150666016837537234984) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1679437) (lf 1008918473831350348) (lf 1679437) (lf 1679437)) (node (lf 15906676941) (lf 8191020978444014092300) (lf 15906676941) (lf 15906676941))) (node (node (lf 3288604689) (lf 15033491552) (lf 3288604689) (lf 3288604689)) (node (lf 26941055082509) (lf 9150666019036560490540) (lf 26941055082509) (lf 26941055082509)) (node (lf 117112149942421) (lf 1035945570495938646) (lf 117112149942421) (lf 117112149942421)) (node (lf 8121147495) (lf 8781650087062056714310) (lf 8121147495) (lf 8121147495))) (node (node (lf 118209782210711) (lf 7896017197248293535772) (lf 118209782210711) (lf 118209782210711)) (node (lf 93091568025196665124454420) (lf 116560447045686) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 6510321749) (lf 134699302060040) (lf 6510321749) (lf 6510321749)) (lf 3449251)) (node (node (lf 12819112095) (lf 7896017203845363302440) (lf 12819112095) (lf 12819112095)) (node (lf 13624729795) (lf 13691240524) (lf 13624729795) (lf 13624729795)) (node (lf 130307497435301) (lf 1103490771497566246) (lf 130307497435301) (lf 130307497435301)) (lf 3350935))) (node (node (node (lf 1188972292462395396) (lf 3416479) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 127005875298467) (lf 8855256905078282829868) (lf 127005875298467) (lf 127005875298467)) (node (lf 7449731143) (lf 8412679184486756958292) (lf 7449731143) (lf 7449731143)) (node (lf 16040902862) (lf 8191264177221939052564) (lf 16040902862) (lf 16040902862))) (node (node (lf 3422773267) (lf 1032203) (lf 3422773267) (lf 3422773267)) (node (lf 8707709976289488486540) (lf 117659824472116) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 103367511432038939215151126) (lf 126452293746778) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 2039929)) (node (node (lf 118757994446984) (lf 819740902544556060) (lf 118757994446984) (lf 118757994446984)) (node (lf 100617327796375) (lf 9150503894947532996662) (lf 100617327796375) (lf 100617327796375)) (node (lf 53332690034719) (lf 1103503963892465676) (lf 53332690034719) (lf 53332690034719)) (lf 3293455)) (node (node (lf 10805813393) (lf 8855256902879259574312) (lf 10805813393) (lf 10805813393)) (node (lf 117111747289283) (lf 136353804124246) (lf 117111747289283) (lf 117111747289283)) (node (lf 127008828350631) (lf 1103503967650562116) (lf 127008828350631) (lf 127008828350631)) (lf 3375445)))) (node (node (node (node (lf 548883) (lf 3514795) (lf 548883) (lf 548883)) (node (lf 15235113123) (lf 9150503887250951602216) (lf 15235113123) (lf 15235113123)) (node (lf 14430036163) (lf 15435907174) (lf 14430036163) (lf 14430036163)) (node (lf 66528037642281) (lf 6124994647185017716744) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 112711552966797) (lf 11543830572) (lf 112711552966797) (lf 112711552966797)) (node (lf 57727112224777) (lf 8855355984270085161004) (lf 57727112224777) (lf 57727112224777)) (node (lf 1679505) (lf 1026937270387376212) (lf 1679505) (lf 1679505)) (node (lf 1007699) (lf 6494001601647080685604) (lf 1007699) (lf 1007699))) (node (node (lf 99516339626131) (lf 126452897759334) (lf 99516339626131) (lf 99516339626131)) (node (lf 132503030833321) (lf 8265096207105371308084) (lf 132503030833321) (lf 132503030833321)) (node (lf 14564384981) (lf 9150621013826612281444) (lf 14564384981) (lf 14564384981)) (lf 14020074998952721350716)) (node (node (lf 85837127663780156267462668) (lf 918820094346887196) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12819194011) (lf 100064014581814) (lf 12819194011) (lf 12819194011)) (node (lf 1585320401457348640) (lf 134700241584150) (lf 1585320401457348640) (lf 1585320401457348640)) (lf 3424547))) (node (node (node (lf 1409359877) (lf 3441003) (lf 1409359877) (lf 1409359877)) (node (lf 125905692565667) (lf 1116985074618417192) (lf 125905692565667) (lf 125905692565667)) (node (lf 14564237449) (lf 9150539935839179931724) (lf 14564237449) (lf 14564237449)) (node (lf 7315742821) (lf 5534689831825006821388) (lf 7315742821) (lf 7315742821))) (node (node (lf 1302673) (lf 12214255627) (lf 1302673) (lf 1302673)) (node (lf 58826892337187) (lf 9150593961442522431532) (lf 58826892337187) (lf 58826892337187)) (node (lf 14295916691) (lf 1117010363385856086) (lf 14295916691) (lf 14295916691)) (node (lf 1108019663920054450) (lf 8781623047872106397734) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 10256777031044682629126) (lf 9150341751067296202780) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 12282388643) (lf 9150593965840568942644) (lf 12282388643) (lf 12282388643)) (node (lf 52232909840411) (lf 16442679400) (lf 52232909840411) (lf 52232909840411)) (lf 14093884496544365527102)) (node (node (lf 2214846491) (lf 9150593952646429409308) (lf 2214846491) (lf 2214846491)) (node (lf 1564735) (lf 9150666024534118629430) (lf 1564735) (lf 1564735)) (node (lf 15369789603) (lf 1103475378200330276) (lf 15369789603) (lf 15369789603)) (lf 3309873))) (node (node (node (lf 73735) (lf 3506547) (lf 73735) (lf 73735)) (node (lf 8412526040113556504708) (lf 98967589650476) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 100344827939107644646129676) (lf 9150611993433217990732) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 62129856929895) (lf 738667311682322444) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1187981) (lf 15301640203) (lf 1187981) (lf 1187981)) (node (lf 97318390292645) (lf 7527091336166825705524) (lf 97318390292645) (lf 97318390292645)) (node (lf 9003002018649834406036) (lf 9150666042126304673878) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 8523800663) (lf 1071978764487688286) (lf 8523800663) (lf 8523800663))) (node (node (lf 14563860629) (lf 9150395794262824747036) (lf 14563860629) (lf 14563860629)) (node (lf 1098977826827436180) (lf 125356540198966) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 6241820701) (lf 1103469879031496716) (lf 6241820701) (lf 6241820701)) (lf 3178761)) (node (node (lf 14966579355) (lf 8855247895680004816936) (lf 14966579355) (lf 14966579355)) (node (lf 15235375299) (lf 125358553464916) (lf 15235375299) (lf 15235375299)) (node (lf 9003074083391570215076) (lf 1103512761730449446) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3211591))) (node (node (node (lf 1187977) (lf 3539325) (lf 1187977) (lf 1187977)) (node (lf 1035927981128999046) (lf 116559775957036) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 1827023) (lf 9150548947436481200212) (lf 1827023) (lf 1827023)) (node (lf 62129722695729) (lf 747680008495218710) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 14161191059) (lf 963886877550231636) (lf 14161191059) (lf 14161191059)) (node (lf 3288719399) (lf 126455917625396) (lf 3288719399) (lf 3288719399)) (node (lf 122609976631495) (lf 1117024657037197402) (lf 122609976631495) (lf 122609976631495)) (lf 13872496543863466164312)) (node (node (lf 10404368998033136959498) (lf 10469720092) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 135801968320663) (lf 8412670160794827784246) (lf 135801968320663) (lf 135801968320663)) (node (lf 69825364451415) (lf 1103466581033435156) (lf 69825364451415) (lf 69825364451415)) (lf 3162391)) (node (node (lf 1335331) (lf 116559507521576) (lf 1335331) (lf 1335331)) (node (lf 15369609413) (lf 15435874394) (lf 15369609413) (lf 15369609413)) (node (lf 135805189808295) (lf 1103503967784779846) (lf 135805189808295) (lf 135805189808295)) (lf 3490133)))) (node (node (node (node (lf 1204357) (lf 3457381) (lf 1204357) (lf 1204357)) (node (lf 55528357404707) (lf 8486457129393218813992) (lf 55528357404707) (lf 55528357404707)) (node (lf 15503909063) (lf 16107044970) (lf 15503909063) (lf 15503909063)) (node (lf 13282196226605860044840) (lf 6272640657369000624136) (lf 13282196226605860044840) (lf 13282196226605860044840))) (node (node (lf 918828892453732493) (lf 1008900883591462956) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 7046766601) (lf 8265096202707324796972) (lf 7046766601) (lf 7046766601)) (node (lf 1974497) (lf 8855473099850629562452) (lf 1974497) (lf 1974497)) (node (lf 679987) (lf 972867686445547556) (lf 679987) (lf 679987))) (node (node (lf 12147990677) (lf 9060728938) (lf 12147990677) (lf 12147990677)) (node (lf 131953275011240) (lf 954862085505450036) (lf 131953275011240) (lf 131953275011240)) (node (lf 16711885015) (lf 1080989263351119972) (lf 16711885015) (lf 16711885015)) (lf 2105533)) (node (node (lf 86322065875085) (lf 8486457122796149047324) (lf 86322065875085) (lf 86322065875085)) (node (lf 103366039781530) (lf 8855446061760190873654) (lf 103366039781530) (lf 103366039781530)) (node (lf 15101321377) (lf 1103500666297057306) (lf 15101321377) (lf 15101321377)) (lf 3260711))) (node (node (node (lf 4630683653) (lf 3162479) (lf 4630683653) (lf 4630683653)) (node (lf 125905692598437) (lf 8486529186987256873000) (lf 125905692598437) (lf 125905692598437)) (node (lf 58829979623499) (lf 8486466156383682871372) (lf 58829979623499) (lf 58829979623499)) (node (lf 7584194637) (lf 6124985642184786214924) (lf 7584194637) (lf 7584194637))) (node (node (lf 1695903) (lf 13690830859) (lf 1695903) (lf 1695903)) (node (lf 11544125602) (lf 8855464070661142249516) (lf 11544125602) (lf 11544125602)) (node (lf 1744981) (lf 9150593984532266614870) (lf 1744981) (lf 1744981)) (node (lf 958549) (lf 7969903260431649685546) (lf 958549) (lf 958549))) (node (node (lf 12282159251) (lf 8412490002516081475612) (lf 12282159251) (lf 12282159251)) (node (lf 1482805) (lf 8855473082258443518004) (lf 1482805) (lf 1482805)) (node (lf 104576584825608357357895706) (lf 1103472077786349576) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 141303889133792)) (node (node (lf 2080595991) (lf 1116978477951549468) (lf 2080595991) (lf 2080595991)) (node (lf 12819292319) (lf 117661435084876) (lf 12819292319) (lf 12819292319)) (node (lf 59930430972003) (lf 1103492970386636836) (lf 59930430972003) (lf 59930430972003)) (lf 3473717))) (node (node (node (lf 1122439) (lf 3424633) (lf 1122439) (lf 1122439)) (node (lf 88858040197222780681601030) (lf 8855247897879028072492) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 13758931085) (lf 1035940072937799756) (lf 13758931085) (lf 13758931085)) (node (lf 69826438291503) (lf 8781442889593360089100) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 11879587985) (lf 1106026) (lf 11879587985) (lf 11879587985)) (node (lf 130303739125901) (lf 8264961099116549947444) (lf 130303739125901) (lf 130303739125901)) (node (lf 1761367) (lf 1035951066443415642) (lf 1761367) (lf 1761367)) (lf 7986667575)) (node (node (lf 10805747849) (lf 7822239228152575868956) (lf 10805747849) (lf 10805747849)) (node (lf 4228309043) (lf 136351656640566) (lf 4228309043) (lf 4228309043)) (node (lf 15101304989) (lf 792710508083281932) (lf 15101304989) (lf 15101304989)) (lf 3293449)) (node (node (lf 1318945) (lf 7527091329569755938856) (lf 1318945) (lf 1318945)) (node (lf 55530505150531) (lf 136353669906516) (lf 55530505150531) (lf 55530505150531)) (node (lf 61029942616103) (lf 1103489672657010736) (lf 61029942616103) (lf 61029942616103)) (lf 3342663))) (node (node (node (lf 221195) (lf 3441023) (lf 221195) (lf 221195)) (node (lf 57727112241189) (lf 125355869110316) (lf 57727112241189) (lf 57727112241189)) (node (lf 16040714443) (lf 1035944469373599828) (lf 16040714443) (lf 16040714443)) (node (lf 1657386792527921200) (lf 8191210135125922136086) (lf 1657386792527921200) (lf 1657386792527921200))) (node (node (lf 12013756563) (lf 117656804606038) (lf 12013756563) (lf 12013756563)) (node (lf 4228243499) (lf 12080627764) (lf 4228243499) (lf 4228243499)) (node (lf 9076798002144061571222) (lf 8855464099248444571744) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 136905708437720)) (node (node (lf 86871888846994) (lf 10469851164) (lf 86871888846994) (lf 86871888846994)) (node (lf 1107986125593821334) (lf 954863185017077814) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 123710025162911) (lf 1103486372243030036) (lf 123710025162911) (lf 123710025162911)) (lf 3326231)) (node (node (lf 3422871587) (lf 125355600674856) (lf 3422871587) (lf 3422871587)) (node (lf 15369543813) (lf 1032282) (lf 15369543813) (lf 15369543813)) (node (lf 1108012517094375590) (lf 1103503968053215306) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3490135))))) (node (node (node (node (node (lf 155653) (lf 3490139) (lf 155653) (lf 155653)) (node (lf 11476967587) (lf 11275321384) (lf 11476967587) (lf 11476967587)) (node (lf 8412670172895966150788) (lf 136354475212896) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 57731273498665) (lf 118755511042136) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 80999653353768227677749252) (lf 963856091224653852) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 7046766631) (lf 11543756844) (lf 7046766631) (lf 7046766631)) (node (lf 15101190349) (lf 8412724220483030745172) (lf 15101190349) (lf 15101190349)) (node (lf 974965) (lf 7453250302382673575962) (lf 974965) (lf 974965))) (node (node (lf 46732801122323) (lf 117656200593419) (lf 46732801122323) (lf 46732801122323)) (node (lf 1450033) (lf 8486421107193269551156) (lf 1450033) (lf 1450033)) (node (lf 53332287348821) (lf 1080987063388291168) (lf 53332287348821) (lf 53332287348821)) (lf 1007725)) (node (node (lf 15944730714125) (lf 918820091930968092) (lf 15944730714125) (lf 15944730714125)) (node (lf 8120623145) (lf 963870382929657910) (lf 8120623145) (lf 8120623145)) (node (lf 1008928926440472734) (lf 1103466581167652886) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3375389))) (node (node (node (lf 1597575) (lf 3457383) (lf 1597575) (lf 1597575)) (node (lf 55528894341157) (lf 8412679160297501147176) (lf 55528894341157) (lf 55528894341157)) (node (lf 14564253893) (lf 16644030584) (lf 14564253893) (lf 14564253893)) (node (lf 109412288176133265261609034) (lf 7969786148149640167432) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 647185) (lf 12080701492) (lf 647185) (lf 647185)) (node (lf 792726454291169416) (lf 8412679162496524402732) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 1728595) (lf 116556689129556) (lf 1728595) (lf 1728595)) (node (lf 2007219) (lf 792724800862027814) (lf 2007219) (lf 2007219))) (node (node (lf 99516339626117) (lf 7527028272577902870556) (lf 99516339626117) (lf 99516339626117)) (node (lf 3691421747) (lf 963869284760207412) (lf 3691421747) (lf 3691421747)) (node (lf 1777877) (lf 9150666050922397696102) (lf 1777877) (lf 1777877)) (lf 1941693)) (node (node (lf 6936696433977169445004) (lf 1008892084881145884) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 4094009373) (lf 9150611981338590085174) (lf 4094009373) (lf 4094009373)) (node (lf 6913040483) (lf 1103489671583268896) (lf 6913040483) (lf 6913040483)) (lf 3375405))) (node (node (node (lf 10000375941) (lf 3441009) (lf 10000375941) (lf 10000375941)) (node (lf 125906229502117) (lf 8855473075661373751336) (lf 125906229502117) (lf 125906229502117)) (node (lf 13826097355) (lf 1117004865827717196) (lf 13826097355) (lf 13826097355)) (node (lf 16175177957) (lf 7305577262904345001996) (lf 16175177957) (lf 16175177957))) (node (node (lf 3288473613) (lf 737287) (lf 3288473613) (lf 3288473613)) (node (lf 33538124898341) (lf 1080958476085968940) (lf 33538124898341) (lf 33538124898341)) (node (lf 102762974726248130400632852) (lf 1035945569153761366) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2007221) (lf 1071953475720249392) (lf 2007221) (lf 2007221))) (node (node (lf 100615985488019) (lf 98966515908636) (lf 100615985488019) (lf 100615985488019)) (node (lf 4094074901) (lf 1080962875072053300) (lf 4094074901) (lf 4094074901)) (node (lf 6241869909) (lf 1103490769484300296) (lf 6241869909) (lf 6241869909)) (lf 3260675)) (node (node (lf 6375858207) (lf 9150359772062875484200) (lf 6375858207) (lf 6375858207)) (node (lf 13624713411) (lf 13691076684) (lf 13624713411) (lf 13624713411)) (node (lf 107598678076773038304280612) (lf 1103512761596231716) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3244351))) (node (node (node (lf 9740061023700435124228) (lf 3219847) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 100616656707747) (lf 8412535047308448284716) (lf 100616656707747) (lf 100616656707747)) (node (lf 6375989323) (lf 1080976069211586636) (lf 6375989323) (lf 6375989323)) (node (lf 16108085478) (lf 972854492306014220) (lf 16108085478) (lf 16108085478))) (node (node (lf 1812111379) (lf 16644104312) (lf 1812111379) (lf 1812111379)) (node (lf 6936768500368374268044) (lf 819754096684089396) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 48934106488855) (lf 125351439925338) (lf 48934106488855) (lf 48934106488855)) (lf 16577781943)) (node (node (lf 972865490509791368) (lf 8486322014807327686684) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 34638307581975) (lf 8486421108292781178934) (lf 34638307581975) (lf 34638307581975)) (node (lf 1826911) (lf 1103492968776024076) (lf 1826911) (lf 1826911)) (lf 3211535)) (node (node (lf 10805829789) (lf 8412535045109425029160) (lf 10805829789) (lf 10805829789)) (node (lf 13758931139) (lf 126458199326806) (lf 13758931139) (lf 13758931139)) (node (lf 108203214755541699262988326) (lf 1103490773510832196) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3391821)))) (node (node (node (node (lf 286731) (lf 3408225) (lf 286731) (lf 286731)) (node (lf 12013854883) (lf 8412634124301227360296) (lf 12013854883) (lf 12013854883)) (node (lf 12027736550504384708614) (lf 131956697071716) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 66528037642341) (lf 134706147213416) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 112710479126669) (lf 954855489039663144) (lf 112710479126669) (lf 112710479126669)) (node (lf 57727649128485) (lf 8265060173910305767468) (lf 57727649128485) (lf 57727649128485)) (node (lf 16175079631) (lf 9150593983432754987092) (lf 16175079631) (lf 16175079631)) (node (lf 974931) (lf 7453250305681208459296) (lf 974931) (lf 974931))) (node (node (lf 10537312403) (lf 9060728922) (lf 10537312403) (lf 10537312403)) (node (lf 91882494582086001678942224) (lf 918833288486420532) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 123709622509781) (lf 1080987064327864416) (lf 123709622509781) (lf 123709622509781)) (lf 893021)) (node (node (lf 33537319477261) (lf 918820093004709916) (lf 33537319477261) (lf 33537319477261)) (node (lf 12819341483) (lf 1008906378532306998) (lf 12819341483) (lf 12819341483)) (node (lf 53332555800609) (lf 1103490770423824406) (lf 53332555800609) (lf 53332555800609)) (lf 3211553))) (node (node (node (lf 873787397950718084) (lf 3342697) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 99517145063587) (lf 963862687690440744) (lf 99517145063587) (lf 99517145063587)) (node (lf 14564253833) (lf 8486457149184428113996) (lf 14564253833) (lf 14564253833)) (node (lf 109412288176132714901618730) (lf 8191246156226359771144) (lf 109412288176132714901618730) (lf 109412288176132714901618730))) (node (node (lf 647215) (lf 1080962874132037639) (lf 647215) (lf 647215)) (node (lf 96768366002312) (lf 1116987273641672748) (lf 96768366002312) (lf 96768366002312)) (node (lf 5839151123) (lf 1026938369496268886) (lf 5839151123) (lf 5839151123)) (node (lf 1859795) (lf 8191246172719034187814) (lf 1859795) (lf 1859795))) (node (node (lf 7822230220957683957892) (lf 8412471988117571960860) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12148170915) (lf 98964502954036) (lf 12148170915) (lf 12148170915)) (node (lf 16711950553) (lf 131949851967594) (lf 16711950553) (lf 16711950553)) (lf 14093884496544902529118)) (node (node (lf 8117414155484147122316) (lf 8412724189696705167388) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12685058221) (lf 1080963973644107830) (lf 12685058221) (lf 12685058221)) (node (lf 7181459491) (lf 134700912672800) (lf 7181459491) (lf 7181459491)) (lf 3178801))) (node (node (node (lf 13221666949) (lf 3391859) (lf 13221666949) (lf 13221666949)) (node (lf 8412526040113757855906) (lf 1080956278002286632) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 42336231399437) (lf 9150593979034708475980) (lf 42336231399437) (lf 42336231399437)) (node (lf 15906676909) (lf 666609717644263436) (lf 15906676909) (lf 15906676909))) (node (node (lf 9731940489) (lf 15033171979) (lf 9731940489) (lf 9731940489)) (node (lf 90673421238059478307651620) (lf 1080958477025542188) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 119311307415701) (lf 1080981565830152278) (lf 119311307415701) (lf 119311307415701)) (node (lf 8121147479) (lf 1071967769371410506) (lf 8121147479) (lf 8121147479))) (node (node (lf 7896026205551422750854) (lf 8264952078723155656732) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 103915996881045) (lf 117659958689846) (lf 103915996881045) (lf 103915996881045)) (node (lf 6510321741) (lf 1103512759717183496) (lf 6510321741) (lf 6510321741)) (lf 3482023)) (node (node (lf 14966595743) (lf 810740297943646248) (lf 14966595743) (lf 14966595743)) (node (lf 14161600707) (lf 117661971955796) (lf 14161600707) (lf 14161600707)) (node (lf 1099008066820260036) (lf 1103492970520854566) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3547567))) (node (node (node (lf 1188972292932182022) (lf 3441021) (lf 1188972292932182022) (lf 1188972292932182022)) (node (lf 819747502366670982) (lf 9150404810258172526636) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 7449862223) (lf 8486466160781729382484) (lf 7449862223) (lf 7449862223)) (node (lf 1974385) (lf 6494001593950499291158) (lf 1974385) (lf 1974385))) (node (node (lf 10134659219) (lf 1008918473160097803) (lf 10134659219) (lf 10134659219)) (node (lf 8707709974640019669132) (lf 12080332852) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 103367511405016791359471638) (lf 131948912394330) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 8121147497)) (node (node (lf 118757994430600) (lf 112160655638556) (lf 118757994430600) (lf 118757994430600)) (node (lf 105015642742935) (lf 918834387998048310) (lf 105015642742935) (lf 105015642742935)) (node (lf 69825498701911) (lf 134699570495500) (lf 69825498701911) (lf 69825498701911)) (lf 3326223)) (node (node (lf 15100813469) (lf 9150404808059149271080) (lf 15100813469) (lf 15100813469)) (node (lf 125907840311491) (lf 14362329174) (lf 125907840311491) (lf 125907840311491)) (node (lf 135805726941383) (lf 134703328591940) (lf 135805726941383) (lf 135805726941383)) (lf 3391829)))) (node (node (node (node (lf 548899) (lf 3375461) (lf 548899) (lf 548899)) (node (lf 8338730055520019054755) (lf 7896161319033439420456) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 15503777987) (lf 131956831289446) (lf 15503777987) (lf 15503777987)) (node (lf 13282196226605860044900) (lf 8191029983444245594120) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 774704907479523460) (lf 11543085067) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 3288670217) (lf 9150503889449974857772) (lf 3288670217) (lf 3288670217)) (node (lf 16175079629) (lf 8855464092651374805076) (lf 16175079629) (lf 16175079629)) (node (lf 1007667) (lf 747687705076613156) (lf 1007667) (lf 1007667))) (node (node (lf 117108525670547) (lf 1117019160485757030) (lf 117108525670547) (lf 117108525670547)) (node (lf 132503030833297) (lf 8486457135990288580660) (lf 132503030833297) (lf 132503030833297)) (node (lf 15101272279) (lf 1080989262411546724) (lf 15101272279) (lf 15101272279)) (lf 2105589)) (node (node (lf 85837127663781805736230924) (lf 954848888949997596) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 104466222563498) (lf 8412724203990356328502) (lf 104466222563498) (lf 104466222563498)) (node (lf 1585320401323098144) (lf 1103469879971020826) (lf 1585320401323098144) (lf 1585320401323098144)) (lf 3195173))) (node (node (node (lf 2483101701) (lf 3457387) (lf 2483101701) (lf 2483101701)) (node (lf 125906229436579) (lf 8412724196293774934056) (lf 125906229436579) (lf 125906229436579)) (node (lf 1777801) (lf 954875279644983372) (lf 1777801) (lf 1777801)) (node (lf 7315742797) (lf 5682263784414951669772) (lf 7315742797) (lf 7315742797))) (node (node (lf 1695889) (lf 1035927978913873974) (lf 1695889) (lf 1695889)) (node (lf 10994466657705893576714) (lf 1008900882987483180) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 14430134467) (lf 8412724221582542372950) (lf 14430134467) (lf 14430134467)) (node (lf 2007157) (lf 999890383721447462) (lf 2007157) (lf 2007157))) (node (node (lf 10256777044239291965446) (lf 6641602571436743295004) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 12282388627) (lf 1008905281033994292) (lf 12282388627) (lf 12282388627)) (node (lf 50033349713947) (lf 1103463281693196296) (lf 50033349713947) (lf 50033349713947)) (lf 17249018097)) (node (node (lf 2214846487) (lf 9150611967044938924060) (lf 2214846487) (lf 2214846487)) (node (lf 69823216672815) (lf 1080963974583681078) (lf 69823216672815) (lf 69823216672815)) (node (lf 15504007363) (lf 1103486373316771876) (lf 15504007363) (lf 15504007363)) (lf 3277107))) (node (node (node (lf 188423) (lf 3252619) (lf 188423) (lf 188423)) (node (lf 8412526040113757855876) (lf 7527082324569524437036) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 12249124504285601103884) (lf 1035940071595622476) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 69826572574827) (lf 7453250294686092181516) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 10805715081) (lf 15436144742) (lf 10805715081) (lf 10805715081)) (node (lf 97318390292621) (lf 7822239241346715402292) (lf 97318390292621) (lf 97318390292621)) (node (lf 9002984002601856041108) (lf 1080981566769725526) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 8523800631)) (node (node (lf 10805764233) (lf 810733703289798684) (lf 10805764233) (lf 10805764233)) (node (lf 9002857884217955877012) (lf 126456051843126) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 6241755165) (lf 1103472078054785036) (lf 6241755165) (lf 6241755165)) (lf 3211529)) (node (node (lf 12819095703) (lf 9150395800859894513704) (lf 12819095703) (lf 12819095703)) (node (lf 8338874188302428700867) (lf 126458065109076) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1099008066820014244) (lf 1103489672254357546) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3227975))) (node (node (node (lf 11342585993) (lf 3359103) (lf 11342585993) (lf 11342585993)) (node (lf 1035927981061849222) (lf 117659287601196) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1958095) (lf 963886876946251860) (lf 1958095) (lf 1958095)) (node (lf 1657386792662171752) (lf 7969786155846221561878) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 10403111059) (lf 1008922873824018516) (lf 10403111059) (lf 10403111059)) (node (lf 4228259887) (lf 12080463924) (lf 4228259887) (lf 4228259887)) (node (lf 122609976533143) (lf 131949851967578) (lf 122609976533143) (lf 122609976533143)) (lf 1153058410315284696)) (node (node (lf 10671595675) (lf 123155772080156) (lf 10671595675) (lf 10671595675)) (node (lf 855784546461073558) (lf 8486457137089800208438) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 69825364451359) (lf 1103469879568367636) (lf 69825364451359) (lf 69825364451359)) (lf 3227927)) (node (node (lf 2617548835) (lf 117659019165736) (lf 2617548835) (lf 2617548835)) (node (lf 13758931077) (lf 868442) (lf 13758931077) (lf 13758931077)) (node (lf 1108016365720846534) (lf 134703462809670) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3539285)))) (node (node (node (node (lf 1335429) (lf 3506533) (lf 1335429) (lf 1335429)) (node (lf 55528894275619) (lf 954855487093506088) (lf 55528894275619) (lf 55528894275619)) (node (lf 127008023044291) (lf 16643981418) (lf 127008023044291) (lf 127008023044291)) (node (lf 61030211084387) (lf 6494001586253917896712) (lf 61030211084387) (lf 61030211084387))) (node (node (lf 918828892453707908) (lf 94565113888779) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 97318121824421) (lf 8486457131592242069548) (lf 97318121824421) (lf 97318121824421)) (node (lf 1843345) (lf 9150621005030519259220) (lf 1843345) (lf 1843345)) (node (lf 111830139851395718072385586) (lf 8781623046772594769956) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 14295474325) (lf 1117024658043895920) (lf 14295474325) (lf 14295474325)) (node (lf 1080961228892078224) (lf 963869282344288308) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 1777879) (lf 1117018060370149476) (lf 1777879) (lf 1777879)) (lf 2007277)) (node (node (lf 121506572230797) (lf 954848890023739420) (lf 121506572230797) (lf 121506572230797)) (node (lf 104465551409306) (lf 1008906380545622070) (lf 104465551409306) (lf 104465551409306)) (node (lf 15101304993) (lf 134700510019610) (lf 15101304993) (lf 15101304993)) (lf 3309863))) (node (node (node (lf 4630814725) (lf 3285391) (lf 4630814725) (lf 4630814725)) (node (lf 99517145063557) (lf 1026913081131565096) (lf 99517145063557) (lf 99517145063557)) (node (lf 99740291179273090748661770) (lf 9150548943038434689100) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7584194605) (lf 6272559594774731063308) (lf 7584194605) (lf 7584194605))) (node (node (lf 113260302041222) (lf 14228185172) (lf 113260302041222) (lf 113260302041222)) (node (lf 1417261) (lf 9150611975841031946284) (lf 1417261) (lf 1417261)) (node (lf 46734814781461) (lf 8486529212276024311894) (lf 46734814781461) (lf 46734814781461)) (node (lf 958517) (lf 7969849220534656024624) (lf 958517) (lf 958517))) (node (node (lf 14429642899) (lf 8855211860285916020764) (lf 14429642899) (lf 14429642899)) (node (lf 4094074931) (lf 9150620987438333214772) (lf 4094074931) (lf 4094074931)) (node (lf 104576584816600607743361050) (lf 1103473177297993736) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3187075)) (node (node (lf 4228112411) (lf 94569274638376) (lf 4228112411) (lf 4228112411)) (node (lf 12819284126) (lf 13690945612) (lf 12819284126) (lf 12819284126)) (node (lf 57731139264581) (lf 1103500666968145956) (lf 57731139264581) (lf 57731139264581)) (lf 3522869))) (node (node (node (lf 1237127) (lf 3449251) (lf 1237127) (lf 1237127)) (node (lf 88859811084653856798556166) (lf 9150395803058917769260) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14832738445) (lf 1080976068272013388) (lf 14832738445) (lf 14832738445)) (node (lf 110620845065368920025317422) (lf 7453340366678639755276) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1319057) (lf 868363) (lf 1319057) (lf 1319057)) (node (lf 103915728511141) (lf 8412535051706494795828) (lf 103915728511141) (lf 103915728511141)) (node (lf 52232775721043) (lf 123152416637018) (lf 52232775721043) (lf 52232775721043)) (lf 16712130791)) (node (node (lf 14563942549) (lf 7896026204447548293148) (lf 14563942549) (lf 14563942549)) (node (lf 3691405335) (lf 12214845494) (lf 3691405335) (lf 3691405335)) (node (lf 14832804045) (lf 792710508485935116) (lf 14832804045) (lf 14832804045)) (lf 3326217)) (node (node (lf 53328528793629) (lf 7822239234749645635624) (lf 53328528793629) (lf 53328528793629)) (node (lf 55531042021443) (lf 14228111444) (lf 55531042021443) (lf 55531042021443)) (node (lf 57731273252903) (lf 1103500667773452336) (lf 57731273252903) (lf 57731273252903)) (lf 3162443))) (node (node (node (lf 352267) (lf 3473791) (lf 352267) (lf 352267)) (node (lf 3288670247) (lf 126455380754476) (lf 3288670247) (lf 3288670247)) (node (lf 14966972615) (lf 116555346821204) (lf 14966972615) (lf 14966972615)) (node (lf 16175194289) (lf 855766399552307222) (lf 16175194289) (lf 16175194289))) (node (node (lf 14161240211) (lf 1008923973335646294) (lf 14161240211) (lf 14161240211)) (node (lf 7449468971) (lf 7822338320538517733428) (lf 7449468971) (lf 7449468971)) (node (lf 9076770979996205891734) (lf 9150612004428334268512) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 140754200461528)) (node (node (lf 1286173) (lf 131951865233436) (lf 1286173) (lf 1286173)) (node (lf 1107989974220062870) (lf 963870381855916086) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 123160269340878) (lf 1103489670777962516) (lf 123160269340878) (lf 123160269340878)) (lf 3195163)) (node (node (lf 6644097059) (lf 126455112319016) (lf 6644097059) (lf 6644097059)) (node (lf 125908377247941) (lf 125359358771296) (lf 125908377247941) (lf 125908377247941)) (node (lf 1108016365720617126) (lf 134703731245130) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3359067))))) (node (node (node (node (node (lf 286725) (lf 3539291) (lf 286725) (lf 286725)) (node (lf 12013838499) (lf 7822338313941447966760) (lf 12013838499) (lf 12013838499)) (node (lf 1630279) (lf 15033417824) (lf 1630279) (lf 1630279)) (node (lf 66528037642343) (lf 1103512765085892696) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 81000833945388945089052676) (lf 810740300963545128) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 57727112241161) (lf 7822338316140471222316) (lf 57727112241161) (lf 57727112241161)) (node (lf 16174932173) (lf 8486511196778003169364) (lf 16174932173) (lf 16174932173)) (node (lf 958563) (lf 8191327230915257237530) (lf 958563) (lf 958563))) (node (node (lf 46732801187861) (lf 123151745499147) (lf 46732801187861) (lf 46732801187861)) (node (lf 62125695672361) (lf 918833287144243252) (lf 62125695672361) (lf 62125695672361)) (node (lf 66526426882133) (lf 1117015860944126048) (lf 66526426882133) (lf 66526426882133)) (lf 1007709)) (node (node (lf 33537051025429) (lf 8265060165114212745244) (lf 33537051025429) (lf 33537051025429)) (node (lf 8120606761) (lf 8855401025763917086774) (lf 8120606761) (lf 8120606761)) (node (lf 122609909481630) (lf 1103469879702585366) (lf 122609909481630) (lf 122609909481630)) (lf 3490077))) (node (node (node (lf 1335443) (lf 3178857) (lf 1335443) (lf 1335443)) (node (lf 88253503491431971867082756) (lf 8486466136592473571368) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 13356277897) (lf 7896161338824648720460) (lf 13356277897) (lf 13356277897)) (node (lf 109412288176133265261609002) (lf 8191147077034557440008) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 253963) (lf 12080021515) (lf 253963) (lf 253963)) (node (lf 96768366002340) (lf 963864885371519020) (lf 96768366002340) (lf 96768366002340)) (node (lf 5839167571) (lf 9150666041026793046100) (lf 5839167571) (lf 5839167571)) (node (lf 2023651) (lf 7969849215037097885734) (lf 2023651) (lf 2023651))) (node (node (lf 117108525670533) (lf 7822176177757792567324) (lf 117108525670533) (lf 117108525670533)) (node (lf 11289650596080848748562) (lf 1008905279020679220) (lf 11289650596080848748562) (lf 11289650596080848748562)) (node (lf 16711885013) (lf 1080990362862747750) (lf 16711885013) (lf 16711885013)) (lf 1810621)) (node (node (lf 8117288054694580748428) (lf 1026906483659063324) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1548469) (lf 1035927976967716918) (lf 1548469) (lf 1548469)) (node (lf 7181475939) (lf 1103490771094913056) (lf 7181475939) (lf 7181475939)) (lf 3440941))) (node (node (node (lf 11074117765) (lf 3457393) (lf 11074117765) (lf 11074117765)) (node (lf 125905692565637) (lf 9150620980841263448104) (lf 125905692565637) (lf 125905692565637)) (node (lf 13691871426) (lf 112158642487372) (lf 13691871426) (lf 13691871426)) (node (lf 16175177933) (lf 7453151215494289850380) (lf 16175177933) (lf 16175177933))) (node (node (lf 2214731785) (lf 1106010) (lf 2214731785) (lf 2214731785)) (node (lf 24741897609229) (lf 1116987273641803820) (lf 24741897609229) (lf 24741897609229)) (node (lf 102762974726246480931749908) (lf 8855473100950141190230) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 2023543) (lf 972886378143219782) (lf 2023543) (lf 2023543))) (node (node (lf 118208171532435) (lf 7527082315773431414812) (lf 118208171532435) (lf 118208171532435)) (node (lf 3557072917) (lf 1116991672091082804) (lf 3557072917) (lf 3557072917)) (node (lf 6241869901) (lf 1103500665089097736) (lf 6241869901) (lf 6241869901)) (lf 3318163)) (node (node (lf 10805829787) (lf 98967321215016) (lf 10805829787) (lf 10805829787)) (node (lf 14161584323) (lf 131955086458956) (lf 14161584323) (lf 14161584323)) (node (lf 107598678076771388835266596) (lf 1103475378334548006) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3277119))) (node (node (node (lf 1188959098322862084) (lf 3375485) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 127004935774371) (lf 8486322023603420708908) (lf 127004935774371) (lf 127004935774371)) (node (lf 7449731147) (lf 1117004866230616140) (lf 7449731147) (lf 7449731147)) (node (lf 16108085454) (lf 1071933684510949388) (lf 16108085454) (lf 16108085454))) (node (node (lf 3422724115) (lf 16643981323) (lf 3422724115) (lf 3422724115)) (node (lf 8707709976289488486564) (lf 112162266251316) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 52232641372183) (lf 1117018059967332442) (lf 52232641372183) (lf 52232641372183)) (lf 16577650871)) (node (node (lf 118757994446996) (lf 819740901202378780) (lf 118757994446996) (lf 118757994446996)) (node (lf 105015642841255) (lf 918834386655871030) (lf 105015642841255) (lf 105015642841255)) (node (lf 53332690034775) (lf 1103500665357533196) (lf 53332690034775) (lf 53332690034775)) (lf 3244303)) (node (node (lf 123705863954589) (lf 8486322021404397453352) (lf 123705863954589) (lf 123705863954589)) (node (lf 14295802051) (lf 14362165334) (lf 14295802051) (lf 14295802051)) (node (lf 131407143526599) (lf 1103492972534120516) (lf 131407143526599) (lf 131407143526599)) (lf 3457357)))) (node (node (node (node (lf 548875) (lf 3440993) (lf 548875) (lf 548875)) (node (lf 15235080355) (lf 8486421100596199784488) (lf 15235080355) (lf 15235080355)) (node (lf 12027736550504854511622) (lf 136354743648356) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 62129454227497) (lf 5460866824533992112136) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 95118293049477) (lf 1035920282332479528) (lf 95118293049477) (lf 95118293049477)) (node (lf 2751766537) (lf 8412634126500250615852) (lf 2751766537) (lf 2751766537)) (node (lf 1843405) (lf 1008922873220038740) (lf 1843405) (lf 1843405)) (node (lf 974899) (lf 7969786161343779700768) (lf 974899) (lf 974899))) (node (node (lf 12147925139) (lf 8456454155) (lf 12147925139) (lf 12147925139)) (node (lf 11216124826914795094032) (lf 7896161325630509187124) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 14564384981) (lf 1117015861346893920) (lf 14564384981) (lf 14564384981)) (lf 892989)) (node (node (lf 51129505521677) (lf 8855355975473992138780) (lf 51129505521677) (lf 51129505521677)) (node (lf 12819259563) (lf 1026920777310224438) (lf 12819259563) (lf 12819259563)) (node (lf 1585320401457348696) (lf 1103500666028621846) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3244321))) (node (node (node (lf 1089541) (lf 3359083) (lf 1089541) (lf 1089541)) (node (lf 125905424130211) (lf 1026913080728829992) (lf 125905424130211) (lf 125905424130211)) (node (lf 1777861) (lf 954875278302806092) (lf 1777861) (lf 1777861)) (node (lf 1941613) (lf 8191327221019652587528) (lf 1941613) (lf 1941613))) (node (node (lf 81605370723245044590002182) (lf 1080962874132037643) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 96768365985928) (lf 1008900881645305900) (lf 96768365985928) (lf 96768365985928)) (node (lf 14430150867) (lf 1035945568885227606) (lf 14430150867) (lf 14430150867)) (node (lf 1859763) (lf 8191327237512327004198) (lf 1859763) (lf 1859763))) (node (node (lf 1237015) (lf 8486258964412544385052) (lf 1237015) (lf 1237015)) (node (lf 12148170899) (lf 8486511179185817124916) (lf 12148170899) (lf 12148170899)) (node (lf 2040025) (lf 136347898544234) (lf 2040025) (lf 2040025)) (lf 14093884496544902529086)) (node (node (lf 8117414157133615890572) (lf 8486511165991677591580) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 12685058205) (lf 1116992771199942710) (lf 12685058205) (lf 12685058205)) (node (lf 15504023779) (lf 1103512761327796256) (lf 15504023779) (lf 15504023779)) (lf 3211569))) (node (node (node (lf 13221798021) (lf 3424627) (lf 13221798021) (lf 13221798021)) (node (lf 8412490009117514285188) (lf 1116985075021316136) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12249124504285601153092) (lf 1026932872340865100) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 15906480301) (lf 8781316788803793485836) (lf 15906480301) (lf 15906480301))) (node (node (lf 10805715085) (lf 15301640199) (lf 10805715085) (lf 10805715085)) (node (lf 90673421238057828838834188) (lf 1116987274044571692) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 121510330671253) (lf 1117010363385987158) (lf 121510330671253) (lf 121510330671253)) (node (lf 8121147447) (lf 999917871512141912) (lf 8121147447) (lf 8121147447))) (node (node (lf 10805764245) (lf 8412526031313100505116) (lf 10805764245) (lf 10805764245)) (node (lf 1098981675319574692) (lf 12214550582) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 6510321693) (lf 1103463281961631756) (lf 6510321693) (lf 6510321693)) (lf 3514795)) (node (node (lf 10671579287) (lf 8412526037910170271784) (lf 10671579287) (lf 10671579287)) (node (lf 15235342531) (lf 14227816532) (lf 15235342531) (lf 15235342531)) (node (lf 1099008066820260004) (lf 1103500667102363686) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3195205))) (node (node (node (lf 1122437) (lf 3473789) (lf 1122437) (lf 1122437)) (node (lf 1035920284480454790) (lf 819749698637578284) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 1695947) (lf 963886875604074580) (lf 1695947) (lf 1695947)) (node (lf 62129856946281) (lf 7969741119849947774998) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10403094675) (lf 112157300195339) (lf 10403094675) (lf 10403094675)) (node (lf 8707709976289488437388) (lf 123157382692916) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 122610110881943) (lf 136347495776346) (lf 122610110881943) (lf 122610110881943)) (lf 8121147481)) (node (node (lf 1269787) (lf 116558702215196) (lf 1269787) (lf 1269787)) (node (lf 135802505322663) (lf 7896161326730020814902) (lf 135802505322663) (lf 135802505322663)) (node (lf 69825498701903) (lf 76974069186572) (lf 69825498701903) (lf 69825498701903)) (lf 3195157)) (node (node (lf 15100813457) (lf 819747499614322728) (lf 15100813457) (lf 15100813457)) (node (lf 125908377182403) (lf 15033172058) (lf 125908377182403) (lf 125908377182403)) (node (lf 135805726941351) (lf 1103512763743715396) (lf 135805726941351) (lf 135805726941351)) (lf 3424597)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391845) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1351717) (lf 8265096200508301541416) (lf 1351717) (lf 1351717)) (node (lf 14430101703) (lf 136354877866086) (lf 14430101703) (lf 14430101703)) (node (lf 13282160193960349040680) (lf 6125057697579801018376) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 918820095555379332) (lf 918828887084204043) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 7046832169) (lf 918828890439909420) (lf 7046832169) (lf 7046832169)) (node (lf 15101173905) (lf 9150611997831264501844) (lf 15101173905) (lf 15101173905)) (node (lf 811091) (lf 765702103586127908) (lf 811091) (lf 811091))) (node (node (lf 117110136283283) (lf 131948912394251) (lf 117110136283283) (lf 117110136283283)) (node (lf 132503030800529) (lf 8855392017465150701620) (lf 132503030800529) (lf 132503030800529)) (node (lf 136904298930391) (lf 1117018059967381604) (lf 136904298930391) (lf 136904298930391)) (lf 2105581)) (node (node (lf 88521223397525) (lf 8265096193911231774748) (lf 88521223397525) (lf 88521223397525)) (node (lf 104466222563482) (lf 8486511180285328752694) (lf 104466222563482) (lf 104466222563482)) (node (lf 15101321433) (lf 1103472078994309146) (lf 15101321433) (lf 15101321433)) (lf 3260709))) (node (node (node (lf 4630585349) (lf 3506539) (lf 4630585349) (lf 4630585349)) (node (lf 99517413531813) (lf 8486511172588747358248) (lf 99517413531813) (lf 99517413531813)) (node (lf 118760544960648) (lf 963882476483821644) (lf 118760544960648) (lf 118760544960648)) (node (lf 7315742765) (lf 5903624713299868942348) (lf 7315742765) (lf 7315742765))) (node (node (lf 1302663) (lf 100064014286855) (lf 1302663) (lf 1302663)) (node (lf 90068884478223274941366282) (lf 8486529189186280128556) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14430134419) (lf 8486511197877514797142) (lf 14430134419) (lf 14430134419)) (node (lf 991349) (lf 8781650069469870669862) (lf 991349) (lf 991349))) (node (node (lf 84023517546408279781031942) (lf 6715389547731715719196) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1466531) (lf 8855464075059188760628) (lf 1466531) (lf 1466531)) (node (lf 104576584825608357357961290) (lf 1103464381204840456) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 17249018081)) (node (node (lf 4228128799) (lf 9150620974244193681436) (lf 4228128799) (lf 4228128799)) (node (lf 1432179319744348190) (lf 1116992771602710582) (lf 1432179319744348190) (lf 1432179319744348190)) (node (lf 15504007331) (lf 1103489671851704356) (lf 15504007331) (lf 15504007331)) (lf 3309875))) (node (node (node (lf 319495) (lf 3375481) (lf 319495) (lf 319495)) (node (lf 1368103) (lf 8412526040109193527340) (lf 1368103) (lf 1368103)) (node (lf 13758980293) (lf 8855473095452583051340) (lf 13758980293) (lf 13758980293)) (node (lf 69826572574823) (lf 765688909446594572) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 11879456905) (lf 15435874315) (lf 11879456905) (lf 11879456905)) (node (lf 95119232770189) (lf 7896026217641687826484) (lf 95119232770189) (lf 95119232770189)) (node (lf 9003002017000365523092) (lf 1117010363788755030) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 7986798679)) (node (node (lf 14563942551) (lf 100066027552796) (lf 14563942551) (lf 14563942551)) (node (lf 1098981675319459988) (lf 12214681654) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 15101305045) (lf 1103473177566429196) (lf 15101305045) (lf 15101305045)) (lf 3227913)) (node (node (lf 14966579351) (lf 810740300359565352) (lf 14966579351) (lf 14966579351)) (node (lf 1613893) (lf 14227947604) (lf 1613893) (lf 1613893)) (node (lf 1892455) (lf 1103492970789290026) (lf 1892455) (lf 1892455)) (lf 3260743))) (node (node (node (lf 1384585) (lf 3383707) (lf 1384585) (lf 1384585)) (node (lf 1384489) (lf 11543461932) (lf 1384489) (lf 1384489)) (node (lf 13893198023) (lf 1008922871206723668) (lf 13893198023) (lf 13893198023)) (node (lf 13577312605488510992432) (lf 792716004769005590) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 12013723795) (lf 1026937272333533268) (lf 12013723795) (lf 12013723795)) (node (lf 7449485359) (lf 131953475846196) (lf 7449485359) (lf 7449485359)) (node (lf 9076798002144061571270) (lf 136347898544218) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 140754200477940)) (node (node (lf 10537361555) (lf 125354795368476) (lf 10537361555) (lf 10537361555)) (node (lf 1107989974220161190) (lf 954863183674900534) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 69825364418639) (lf 1103473178103300116) (lf 69825364418639) (lf 69825364418639)) (lf 3277079)) (node (node (lf 2885984291) (lf 11275026472) (lf 2885984291) (lf 2885984291)) (node (lf 15369674949) (lf 16107044954) (lf 15369674949) (lf 15369674949)) (node (lf 1108016365720846502) (lf 1103512763877933126) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3359063)))) (node (node (node (node (lf 1597573) (lf 3359079) (lf 1597573) (lf 1597573)) (node (lf 29140078370853) (lf 8855392010868080934952) (lf 29140078370853) (lf 29140078370853)) (node (lf 127008023109831) (lf 1032298) (lf 127008023109831) (lf 127008023109831)) (node (lf 61030211084363) (lf 7010510420318724866056) (lf 61030211084363) (lf 61030211084363))) (node (node (lf 139275) (lf 1080958476085461003) (lf 139275) (lf 139275)) (node (lf 92919941079177) (lf 954857686116761644) (lf 92919941079177) (lf 92919941079177)) (node (lf 1974417) (lf 1035944470984310868) (lf 1974417) (lf 1974417)) (node (lf 2023669) (lf 7010555472807673069606) (lf 2023669) (lf 2023669))) (node (node (lf 12147925125) (lf 6346436651858344083484) (lf 12147925125) (lf 12147925125)) (node (lf 131953275011216) (lf 8265105214304626065460) (lf 131953275011216) (lf 131953275011216)) (node (lf 15101272277) (lf 1080990361923174502) (lf 15101272277) (lf 15101272277)) (lf 2007261)) (node (node (lf 88521223348365) (lf 8855392004271011168284) (lf 88521223348365) (lf 88521223348365)) (node (lf 1548349) (lf 8486529194683838267446) (lf 1548349) (lf 1548349)) (node (lf 17248821409) (lf 1103472079396962336) (lf 17248821409) (lf 17248821409)) (lf 3326247))) (node (node (node (lf 9463472261) (lf 3309935) (lf 9463472261) (lf 9463472261)) (node (lf 125906229469349) (lf 8855464068462118993960) (lf 125906229469349) (lf 125906229469349)) (node (lf 99740291233317385788735498) (lf 963882478899740748) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7315693645) (lf 6493920523659648335884) (lf 7315693645) (lf 7315693645))) (node (node (lf 1187857) (lf 14227767307) (lf 1187857) (lf 1187857)) (node (lf 26941055131685) (lf 1026915281496997932) (lf 26941055131685) (lf 26941055131685)) (node (lf 51133264076821) (lf 8855464093750886432854) (lf 51133264076821) (lf 51133264076821)) (node (lf 2040053) (lf 855780693203468336) (lf 2040053) (lf 2040053))) (node (node (lf 12282224791) (lf 9150359765465805717532) (lf 12282224791) (lf 12282224791)) (node (lf 3557187621) (lf 1035926878798266420) (lf 3557187621) (lf 3557187621)) (node (lf 104576584825607806998102042) (lf 1103478674856214536) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 3195139)) (node (node (lf 6375596059) (lf 7527046293573482151976) (lf 6375596059) (lf 6375596059)) (node (lf 4765294659) (lf 123158993305676) (lf 4765294659) (lf 4765294659)) (node (lf 59930430971973) (lf 1103503965503078436) (lf 59930430971973) (lf 59930430971973)) (lf 3211577))) (node (node (node (lf 1368199) (lf 3473785) (lf 1368199) (lf 1368199)) (node (lf 88859811120682653817520134) (lf 810742499382820908) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8707854107422429315212) (lf 1117004865827848268) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 110621361578709332567638062) (lf 8191264172823892541452) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 1450129) (lf 16107233392) (lf 1450129) (lf 1450129)) (node (lf 97318390243469) (lf 8486322028001467220020) (lf 97318390243469) (lf 97318390243469)) (node (lf 48934106587207) (lf 1080987063388209242) (lf 48934106587207) (lf 48934106587207)) (lf 16712130775)) (node (node (lf 14563844233) (lf 819740900128636956) (lf 14563844233) (lf 14563844233)) (node (lf 4228309031) (lf 7822338321638029361206) (lf 4228309031) (lf 4228309031)) (node (lf 14832803997) (lf 1103486371706159116) (lf 14832803997) (lf 14832803997)) (lf 3178765)) (node (node (lf 53328528777233) (lf 7896026211044618059816) (lf 53328528777233) (lf 53328528777233)) (node (lf 55531042086981) (lf 14362034262) (lf 55531042086981) (lf 55531042086981)) (node (lf 61029808136231) (lf 1071953476190060592) (lf 61029808136231) (lf 61029808136231)) (lf 3293515))) (node (node (node (lf 614411) (lf 3506559) (lf 614411) (lf 614411)) (node (lf 26940786663433) (lf 11543593004) (lf 26940786663433) (lf 26940786663433)) (node (lf 16040714439) (lf 1080980466318393428) (lf 16040714439) (lf 16040714439)) (node (lf 16175177905) (lf 891795196571336726) (lf 16175177905) (lf 16175177905))) (node (node (lf 7748434236364146507923) (lf 117656804737110) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4228243495) (lf 7896125296833490157620) (lf 4228243495) (lf 4228243495)) (node (lf 9076798002144061472918) (lf 1035951066711900256) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 1040507)) (node (node (lf 18143888236565) (lf 136349911810076) (lf 18143888236565) (lf 18143888236565)) (node (lf 9076653868811560468630) (lf 8265105215404137693238) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1008928926440472734) (lf 1103500665894404116) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3244315)) (node (node (lf 3422904355) (lf 11275157544) (lf 3422904355) (lf 3422904355)) (node (lf 117111747289221) (lf 126458870415456) (lf 117111747289221) (lf 117111747289221)) (node (lf 9076870067985174806694) (lf 1103512764146368586) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3391835))))) (node (node (node (node (node (lf 548869) (lf 3318163) (lf 548869) (lf 548869)) (node (lf 15235063971) (lf 918826689000734760) (lf 15235063971) (lf 15235063971)) (node (lf 12027664488512300269574) (lf 126459138850916) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 62129454243881) (lf 134705073422430) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 81000834017446539126980612) (lf 11275395112) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3288670245) (lf 7896125292435443646508) (lf 3288670245) (lf 3288670245)) (node (lf 1843407) (lf 1008922871877861460) (lf 1843407) (lf 1843407)) (node (lf 1007735) (lf 6494001599448057430048) (lf 1007735) (lf 1007735))) (node (node (lf 46732801122309) (lf 7114276875) (lf 46732801122309) (lf 46732801122309)) (node (lf 62125695672337) (lf 8855355988668131672116) (lf 62125695672337) (lf 62125695672337)) (node (lf 66526963769431) (lf 123153758896224) (lf 66526963769431) (lf 66526963769431)) (lf 1007677)) (node (node (lf 18143888187405) (lf 8412634117704157593628) (lf 18143888187405) (lf 18143888187405)) (node (lf 171527438237736) (lf 9150548930943806783542) (lf 171527438237736) (lf 171527438237736)) (node (lf 1843297) (lf 1103472078725873686) (lf 1843297) (lf 1843297)) (lf 3522845))) (node (node (node (lf 1597587) (lf 3228009) (lf 1597587) (lf 1597587)) (node (lf 88255274378863047984037892) (lf 8855401018067335692328) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1777863) (lf 954875277229064268) (lf 1777863) (lf 1777863)) (node (lf 109412288176133265261412394) (lf 792708308187611144) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 385035) (lf 963869285364187188) (lf 385035) (lf 385035)) (node (lf 792726454291169416) (lf 9150548925446248644652) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 6107603027) (lf 1080980467258097748) (lf 6107603027) (lf 6107603027)) (node (lf 2023635) (lf 8191210143922015158310) (lf 2023635) (lf 2023635))) (node (node (lf 117110136348821) (lf 756690505345335324) (lf 117110136348821) (lf 117110136348821)) (node (lf 12282405043) (lf 1035926877187555380) (lf 12282405043) (lf 12282405043)) (node (lf 16711950553) (lf 1117019159881777254) (lf 16711950553) (lf 16711950553)) (lf 1153055660864929980)) (node (node (lf 8117414157133615939732) (lf 1035913683048022044) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1548461) (lf 8855473083357955145782) (lf 1548461) (lf 1548461)) (node (lf 7181492323) (lf 1103492970118201376) (lf 7181492323) (lf 7181492323)) (lf 3457325))) (node (node (node (lf 13221601413) (lf 3482023) (lf 13221601413) (lf 13221601413)) (node (lf 125906229436549) (lf 1080956277062713384) (lf 125906229436549) (lf 125906229436549)) (node (lf 13826089154) (lf 8486511192379956658252) (lf 13826089154) (lf 13826089154)) (node (lf 16175177901) (lf 7969660049559096819724) (lf 16175177901) (lf 16175177901))) (node (node (lf 3288473609) (lf 737291) (lf 3288473609) (lf 3288473609)) (node (lf 33538393350181) (lf 94566456573996) (lf 33538393350181) (lf 33538393350181)) (node (lf 102762974726248130400518164) (lf 9150621006130030886998) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 8523817079) (lf 999907975907491910) (lf 8523817079) (lf 8523817079))) (node (node (lf 118209782145171) (lf 7822230220953321111580) (lf 118209782145171) (lf 118209782145171)) (node (lf 33538661720085) (lf 112162400469046) (lf 33538661720085) (lf 33538661720085)) (node (lf 6241869853) (lf 1103503963624030216) (lf 6241869853) (lf 6241869853)) (lf 3326211)) (node (node (lf 10805829783) (lf 7822230227550390878248) (lf 10805829783) (lf 10805829783)) (node (lf 15235326147) (lf 136353133035596) (lf 15235326147) (lf 15235326147)) (node (lf 107598678076773038304034852) (lf 1103489671985922086) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (lf 3309887))) (node (node (node (lf 9740061023700435124228) (lf 3391869) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 127005875314855) (lf 819749697295401004) (lf 127005875314855) (lf 127005875314855)) (node (lf 6375989319) (lf 8265105231896812109908) (lf 6375989319) (lf 6375989319)) (node (lf 131957436235982) (lf 7453250299084138692628) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 1812127763) (lf 1106046) (lf 1812127763) (lf 1812127763)) (node (lf 8707655931444491223180) (lf 116560312827956) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 103367511432038939215151174) (lf 1117019159478976602) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 1117028512710705334)) (node (node (lf 118757323341960) (lf 8855256896282189807644) (lf 118757323341960) (lf 118757323341960)) (node (lf 105015642841239) (lf 8855355989767643299894) (lf 105015642841239) (lf 105015642841239)) (node (lf 69825498701915) (lf 999876090942701580) (lf 69825498701915) (lf 69825498701915)) (lf 3260687)) (node (node (lf 15100813471) (lf 819747498272145448) (lf 15100813471) (lf 15100813471)) (node (lf 15369543875) (lf 131955757547606) (lf 15369543875) (lf 15369543875)) (node (lf 131407143526567) (lf 1103500669115629636) (lf 131407143526567) (lf 131407143526567)) (lf 3490125)))) (node (node (node (node (lf 286739) (lf 3490145) (lf 286739) (lf 286739)) (node (lf 12013887651) (lf 8855355982071061905448) (lf 12013887651) (lf 12013887651)) (node (lf 98531217821735768159698950) (lf 15301853284) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 66527500738601) (lf 6124949611188743929864) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 112710479093893) (lf 1080956277062172683) (lf 112710479093893) (lf 112710479093893)) (node (lf 7046766629) (lf 918828889097732140) (lf 7046766629) (lf 7046766629)) (node (lf 1974477) (lf 8486529211176512684116) (lf 1974477) (lf 1974477)) (node (lf 1007715) (lf 972865487422292000) (lf 1007715) (lf 1007715))) (node (node (lf 14295408787) (lf 1117015861950873696) (lf 14295408787) (lf 14295408787)) (node (lf 97318390276241) (lf 954862083089530932) (lf 97318390276241) (lf 97318390276241)) (node (lf 136903762043093) (lf 8855473108646722584676) (lf 136903762043093) (lf 136903762043093)) (lf 761917)) (node (node (lf 85837127663781805736280084) (lf 9150503880653881835548) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 12819259547) (lf 1035927976699183158) (lf 12819259547) (lf 12819259547)) (node (lf 12986944728738600517664) (lf 1103503964563554326) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3277089))) (node (node (node (lf 872488965) (lf 3391851) (lf 872488965) (lf 872488965)) (node (lf 99517413499043) (lf 92366091010088) (lf 99517413499043) (lf 99517413499043)) (node (lf 1613961) (lf 8855392030659290234956) (lf 1613961) (lf 1613961)) (node (lf 7584194667) (lf 1071931485487693832) (lf 7584194667) (lf 7584194667))) (node (node (lf 1187975) (lf 12214919222) (lf 1187975) (lf 1187975)) (node (lf 1400875) (lf 8855446056262632734764) (lf 1400875) (lf 1400875)) (node (lf 14295916739) (lf 1080981565830021206) (lf 14295916739) (lf 14295916739)) (node (lf 1728691) (lf 972868785957175334) (lf 1728691) (lf 1728691))) (node (node (lf 10256632915856606773254) (lf 8855193845887406506012) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1499315) (lf 8855446060660679245876) (lf 1499315) (lf 1499315)) (node (lf 51133398212635) (lf 1117024657439916144) (lf 51133398212635) (lf 51133398212635)) (lf 14093884496544902398014)) (node (node (lf 1302559) (lf 8855446047466539712540) (lf 1302559) (lf 1302559)) (node (lf 12684992669) (lf 100064014712886) (lf 12684992669) (lf 12684992669)) (node (lf 15369789635) (lf 1103473179177041956) (lf 15369789635) (lf 15369789635)) (lf 3244337))) (node (node (node (lf 7231862348606289805445) (lf 3473779) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 8412526037914533249156) (lf 6715425585324827770924) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 12249124504285601153036) (lf 8855464088253328293964) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 1957999) (lf 7453178237092054122508) (lf 1957999) (lf 1957999))) (node (node (lf 11879456909) (lf 15301927012) (lf 11879456909) (lf 11879456909)) (node (lf 90673421238059478307602444) (lf 100067638165556) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 9003002018649834406084) (lf 117656200757334) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 8523800679) (lf 1071975465952804952) (lf 8523800679) (lf 8523800679))) (node (node (lf 10134659209) (lf 8855247889082935050268) (lf 10134659209) (lf 10134659209)) (node (lf 1098981675319574676) (lf 123157516910646) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 6241820749) (lf 1103466580496564236) (lf 6241820749) (lf 6241820749)) (lf 3383707)) (node (node (lf 12819095707) (lf 8486313014205142695976) (lf 12819095707) (lf 12819095707)) (node (lf 14161633475) (lf 123159530176596) (lf 14161633475) (lf 14161633475)) (node (lf 1099004218327990436) (lf 134701315325990) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3162439))) (node (node (node (lf 11342585993) (lf 3506557) (lf 11342585993) (lf 11342585993)) (node (lf 8486322021408760414342) (lf 112161729380396) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1695943) (lf 8855401042256591503444) (lf 1695943) (lf 1695943)) (node (lf 62129856913457) (lf 8191102048734865047574) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 12013707411) (lf 1080976068271767563) (lf 12013707411) (lf 12013707411)) (node (lf 3288719403) (lf 125356405981236) (lf 3288719403) (lf 3288719403)) (node (lf 119311441649815) (lf 8456585306) (lf 119311441649815) (lf 119311441649815)) (lf 8121032793)) (node (node (lf 10404098780955983101962) (lf 117658213859356) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 135802505322647) (lf 8265096208204882935862) (lf 135802505322647) (lf 135802505322647)) (node (lf 69825498701855) (lf 1103512759985618956) (lf 69825498701855) (lf 69825498701855)) (lf 3277077)) (node (node (lf 1008894837821505680) (lf 112161460944936) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 14295867589) (lf 15301640282) (lf 14295867589) (lf 14295867589)) (node (lf 131407143297191) (lf 1103500669249847366) (lf 131407143297191) (lf 131407143297191)) (lf 3473749)))) (node (node (node (node (lf 1106053) (lf 3424613) (lf 1106053) (lf 1106053)) (node (lf 29140078338083) (lf 8412670153098246389800) (lf 29140078338083) (lf 29140078338083)) (node (lf 15503843527) (lf 15436071014) (lf 15503843527) (lf 15503843527)) (node (lf 13282196222757368004648) (lf 738665112659066888) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 918828891648401540) (lf 954857688062918700) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 57727649128457) (lf 7896161321232462676012) (lf 57727649128457) (lf 57727649128457)) (node (lf 16174915729) (lf 1035944469642133588) (lf 16174915729) (lf 16174915729)) (node (lf 811059) (lf 792723701350400036) (lf 811059) (lf 811059))) (node (node (lf 10537312389) (lf 136347495776267) (lf 10537312389) (lf 10537312389)) (node (lf 97318323159184) (lf 9150539922645040398388) (lf 97318323159184) (lf 97318323159184)) (node (lf 15101272279) (lf 9150666049822886068324) (lf 15101272279) (lf 15101272279)) (lf 2105565)) (node (node (lf 88521223397517) (lf 8412670146501176623132) (lf 88521223397517) (lf 88521223397517)) (node (lf 104466222497946) (lf 1008906379203444790) (lf 104466222497946) (lf 104466222497946)) (node (lf 123710025179297) (lf 1103489671180615706) (lf 123710025179297) (lf 123710025179297)) (lf 3162407))) (node (node (node (lf 2483200005) (lf 3539307) (lf 2483200005) (lf 2483200005)) (node (lf 95119098552453) (lf 9150593959243499175976) (lf 95119098552453) (lf 95119098552453)) (node (lf 1663051) (lf 8265105227498765598796) (lf 1663051) (lf 1663051)) (node (lf 7584194661) (lf 6051198665889813790732) (lf 7584194661) (lf 7584194661))) (node (node (lf 1695879) (lf 13691314252) (lf 1695879) (lf 1695879)) (node (lf 11611234467) (lf 1026915280154820652) (lf 11611234467) (lf 11611234467)) (node (lf 963886882651390098) (lf 8855446079352376918102) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 958565) (lf 792726999885283370) (lf 958565) (lf 958565))) (node (node (lf 10671546515) (lf 94568469331996) (lf 10671546515) (lf 10671546515)) (node (lf 1466515) (lf 9150611980239078457396) (lf 1466515) (lf 1466515)) (node (lf 104576584825608357357961242) (lf 1103469878763061256) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 17248952545)) (node (node (lf 6375612447) (lf 9150666010240467468316) (lf 6375612447) (lf 6375612447)) (node (lf 11732696719070564040734) (lf 116561923440716) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 1876069) (lf 1103490771363348516) (lf 1876069) (lf 1876069)) (lf 3424565))) (node (node (node (lf 581639) (lf 3408249) (lf 581639) (lf 581639)) (node (lf 56628540153895) (lf 810742498040643628) (lf 56628540153895) (lf 56628540153895)) (node (lf 13758980237) (lf 9150621000632472748108) (lf 13758980237) (lf 13758980237)) (node (lf 69826438324327) (lf 792710507210866700) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 1187977) (lf 868359) (lf 1187977) (lf 1187977)) (node (lf 130303739125925) (lf 819754094268170292) (lf 130303739125925) (lf 130303739125925)) (node (lf 9003002018649834291348) (lf 1026943867054456922) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 7986798647)) (node (node (lf 14563860617) (lf 7527091322972686172188) (lf 14563860617) (lf 14563860617)) (node (lf 1499191) (lf 131953610063926) (lf 1499191) (lf 1499191)) (node (lf 15101305037) (lf 1103475376589717516) (lf 15101305037) (lf 15101305037)) (lf 3260681)) (node (node (lf 14966841503) (lf 100066832859176) (lf 14966841503) (lf 14966841503)) (node (lf 46734412128323) (lf 131955623329876) (lf 46734412128323) (lf 46734412128323)) (node (lf 61029942616135) (lf 1103500667370799146) (lf 61029942616135) (lf 61029942616135)) (lf 3293511))) (node (node (node (lf 106507) (lf 3408255) (lf 106507) (lf 106507)) (node (lf 2751782949) (lf 123156845821996) (lf 2751782949) (lf 2751782949)) (node (lf 14966972619) (lf 1026937269984641108) (lf 14966972619) (lf 14966972619)) (node (lf 1657386792662171696) (lf 7969849206241004863510) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 14161207443) (lf 1117009264881107028) (lf 14161207443) (lf 14161207443)) (node (lf 3154468903) (lf 136351522422836) (lf 3154468903) (lf 3154468903)) (node (lf 8191327264458147414166) (lf 8486529217773582450784) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 1153058410315284696)) (node (node (lf 10671579283) (lf 126454307012636) (lf 10671579283) (lf 10671579283)) (node (lf 1107989974220161174) (lf 8855392018564662329398) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 123710025162959) (lf 1103475377126588436) (lf 123710025162959) (lf 123710025162959)) (lf 3293463)) (node (node (lf 2886000675) (lf 123156577386536) (lf 2886000675) (lf 2886000675)) (node (lf 14295801989) (lf 16643981402) (lf 14295801989) (lf 14295801989)) (node (lf 1071983720075411622) (lf 999910175803162698) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3424599)))) (node (node (node (node (lf 1204359) (lf 3408231) (lf 1204359) (lf 1204359)) (node (lf 55528357437477) (lf 9150539916047970631720) (lf 55528357437477) (lf 55528357437477)) (node (lf 8486466157489704943750) (lf 136355548954736) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 61030076801099) (lf 7969741112153366380552) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 253969) (lf 1116987273641295883) (lf 253969) (lf 253969)) (node (lf 97318121824393) (lf 8855392013067104190508) (lf 97318121824393) (lf 97318121824393)) (node (lf 16175079569) (lf 1080980466318524500) (lf 16175079569) (lf 16175079569)) (node (lf 2007267) (lf 7969786164642314584102) (lf 2007267) (lf 2007267))) (node (node (lf 14295408773) (lf 6641584557038233780252) (lf 14295408773) (lf 14295408773)) (node (lf 131953274978448) (lf 8855401024664405458996) (lf 131953274978448) (lf 131953274978448)) (node (lf 15101272277) (lf 1117019159479009382) (lf 15101272277) (lf 15101272277)) (lf 2007229)) (node (node (lf 121506840682645) (lf 9150539909450900865052) (lf 121506840682645) (lf 121506840682645)) (node (lf 4094074925) (lf 1026920777712959542) (lf 4094074925) (lf 4094074925)) (node (lf 9445746397716005191840) (lf 1103473178908606496) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3162411))) (node (node (node (lf 10000343173) (lf 3375473) (lf 10000343173) (lf 10000343173)) (node (lf 125905424130181) (lf 9150611973642008690728) (lf 125905424130181) (lf 125905424130181)) (node (lf 113263389532354) (lf 1008918473160212556) (lf 113263389532354) (lf 113263389532354)) (node (lf 7315693613) (lf 7010429357724455305228) (lf 7315693613) (lf 7315693613))) (node (node (lf 1140957193) (lf 14362402902) (lf 1140957193) (lf 1140957193)) (node (lf 33538393350187) (lf 1035922479409578028) (lf 33538393350187) (lf 33538393350187)) (node (lf 48933972254741) (lf 9150611998930776129622) (lf 48933972254741) (lf 48933972254741)) (node (lf 2007269) (lf 972874283515314224) (lf 2007269) (lf 2007269))) (node (node (lf 14429708439) (lf 774704906270769180) (lf 14429708439) (lf 14429708439)) (node (lf 3557187605) (lf 98964503085108) (lf 3557187605) (lf 3557187605)) (node (lf 1810525) (lf 1103486371437723656) (lf 1810525) (lf 1810525)) (lf 3227907)) (node (node (lf 4228112407) (lf 8412490009113151242280) (lf 4228112407) (lf 4228112407)) (node (lf 5033730115) (lf 125358016593996) (lf 5033730115) (lf 5033730115)) (node (lf 57731139018789) (lf 134701181108260) (lf 57731139018789) (lf 57731139018789)) (lf 3227961))) (node (node (node (lf 1630343) (lf 3506553) (lf 1630343) (lf 1630343)) (node (lf 88859811120685952419553286) (lf 100067101294636) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 1695823) (lf 112158642618444) (lf 1695823) (lf 1695823)) (node (lf 110621361578709332299202606) (lf 8781559983183671934988) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 1204243) (lf 16107044875) (lf 1204243) (lf 1204243)) (node (lf 103915460010125) (lf 8855256909476329340980) (lf 103915460010125) (lf 103915460010125)) (node (lf 52232775721031) (lf 1117015860944044122) (lf 52232775721031) (lf 52232775721031)) (lf 16712130743)) (node (node (lf 14563942537) (lf 8264961085922410414108) (lf 14563942537) (lf 14563942537)) (node (lf 4228309015) (lf 918834385582129206) (lf 4228309015) (lf 4228309015)) (node (lf 14832738461) (lf 1103489670241091596) (lf 14832738461) (lf 14832738461)) (lf 3244301)) (node (node (lf 1297054836638056464) (lf 819747497198403624) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 46734412128261) (lf 123159664394326) (lf 46734412128261) (lf 46734412128261)) (node (lf 108203214782563847118798918) (lf 1103489673596534846) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3342667))) (node (node (node (lf 1155085) (lf 10470088732) (lf 1155085) (lf 1155085)) (node (lf 57727649128487) (lf 131952938975276) (lf 57727649128487) (lf 57727649128487)) (node (lf 16040845519) (lf 1117009263874228308) (lf 16040845519) (lf 16040845519)) (node (lf 17248952497) (lf 8191327228716233981974) (lf 17248952497) (lf 17248952497))) (node (node (lf 1220629) (lf 117654858416139) (lf 1220629) (lf 1220629)) (node (lf 7449468967) (lf 918833286070501428) (lf 7449468967) (lf 7449468967)) (node (lf 9076798001593970114710) (lf 9150621011627589025888) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 1007723)) (node (node (lf 18143888236557) (lf 10470015004) (lf 18143888236557) (lf 18143888236557)) (node (lf 3691421737) (lf 8412679167994082541622) (lf 3691421737) (lf 3691421737)) (node (lf 123160269340830) (lf 1103503964429336596) (lf 123160269340830) (lf 123160269340830)) (lf 3277083)) (node (node (lf 87650737709102135901454371) (lf 131952670539816) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 125907840311429) (lf 15033253984) (lf 125907840311429) (lf 125907840311429)) (node (lf 62129454243941) (lf 1103503968992739416) (lf 62129454243941) (lf 62129454243941)) (lf 3440987))))))
set_option maxRecDepth 524288 in
private def p35896 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x17c20f479b84fa1e6a3e3c8070f8d1e6e063879aa04b0d843cd47df8f921f7a811c36104f6275a810c4e10b122f7a80fc43302c940760138402a03707448055019838e02ea80bc0290805405609c80fca02708041265011827e13ea7d0c41909f51d9e23e8fa08a6711cc332452f8a6614bc77d40ad8ece02b2807c0dd201b11bc05d500b81ba1d7623880ba810f1d740434f9588fa02ea3b9c0d501751dbe0ab84f48ecb20ec3b7476180a202b402887610eca218442987510ee63e5403150098176036c06881aca00f1f3c3a850058ef61f42801c0d101314006068809280d701443a8806a9f0b0bdc7c24fff80be02ea7fec31301753fee02380949f3703747fc4a4b815a3e6c0984a479486291c32b8a4a9ff3017405d4ff7808a026a7fac0dd01753fce1b1879a9fe3187c77d4fef892202ea7f6c0b3063d3fae23684469fd300bc0434fe788f2111a7f2c0db1f751dae3b580ac9fc70144098443d8c4210f23a0c0510e813f863b080ac9fbf0144035425384a6096a425c86910961a6a7eec0c504fa0bc43cd406580a201927d0c5ef0cd13e3e028803500c9197e05887290cbe19ac18f479b80a23e84403879b04b2003c0028f8e9f4301443ac87771f411f1641d87c49fb306ec03c8fd89fb7080c17447d98f921f627ecc3b502de1f1c40387808ebb1d740564fd7840609223b1c76301593ede1f38f0683bf3edc0ef4fd580920804124408380a202fc0414fd381620c5a041c08300ca1d7e3aa875e9fa3039c0974fcf8a8212a42b28536856701ec1594fcd819e0b7418b4fcb820a2f527d5c0cf05ba3eaa7e4c71110ae21a44334fc7883213fa3a6c74d0fe13f1643b87fd90d21ff242cc85b10b11da63b480ac8ff31fe4408887c8fd721a43f54fc381a202ea7e0c26706e93efe2fa85f91f7b11f4332472f8da215ac397487390ea21cc7b74fbb88e602ea7dcc47f0b011cee065873a8f330ad405687990f411e7e430879e9f6f1e343aac8530ea93ed602980ad1f3604d27c1cf8306153bee34d87111df621227d9cfaf0e5d3ec635a8f6f1f5f1c4477d88729f5b3b8c4094f8b8d363e2c4094fab808a024a7d2c22905493e5e43187a08f2f01547d2475d8ec221843ae4745808e025a39dc03d0125019e3cb879b0e761d143a887d700cd1f4e3b280ac8e8302b43b087650e761d043a887d300cf3e5c0334fa990a61f4a7d3c79b100e1f5a7d2c1f704b53e8e1e084e5081d3e860318003025d1eb643187ac9f3f11b405d4f999f3202b27cec8530ee53e6e3b988530ec93e663b38f2f025d1ec63a287b09f2f001c204477190c21dc27c0c0530066031403180ad1f021d423bfc83b0efd3e5613a826b06ae04ba7c9c1b9025d3e4643087968ef7218c3bd47cf90c21f3a3ccc8630ec51e260ef80ad1f021e223bac77510761e627c7c12f00c63e363b888610ea11e2e0ef81090f161db6431876c9f1721d44244225868a00dc1124f898e8a1e6a7c3c877105f21a441742538f3602b43a287688497092c00d82529f0b07dc12c4f83815a1eac7c0c8610ec13dfe02e820104d53df602e820104d9211633a874b8e9621127bdc6c70e5a3b9677286f08e9f007401482488e9321cc43c874f0e9220fc410867504f617827bcc6c107de156c26746f78d82143c37b4f77841608343584f758d7a1484379474d8e9a217a7b9c07505553dc60a083789edf1b1c7904f6d875a04647aec6c3064e0d3a2c8c7110b223d744334f5f9ebe163a7b5c6bd0e661bca7b4c20700553d9e2c786b9094a20343f684c29ecb1b4c3974f63875204647b0c6bd06520d3a7afc7eb1ebb21a44054f5b83d2046c0d34f598d8212b4288855d02361342790c6fd0e5d1ede3888f210f6d3d5e360832902420d3a426c84d0d351fb642d87ec9eab1af436d86f49ea71fa43fdc8750ff53d4606c83169e9f1af437947f590ea1fd27a6c395072e0cd415c4f4b90b61eda7a4c6fd0e5619cc4398875107d3d1e3788f458b1a3d0e42c885b10193d0635f85cb0e42133a79fc20504060e6279ec3991e77080c15c4f3989e613c407e44fd879213f279bc4751e6b0f2422346fb8e6a1bea799c3a707313c7e78f86f88f8321843e04f318faa3cbe41d87749e5b0e94194834c9e57072c2c04f29816e00aa793c6371e4b1adc2e38f238e22205c790c85b10d5081e10282070d613c7e36e857a9e3b11fc05d4f1b81e212da78cc6a50d5613e278bc6db0df13c562b385909e271af437d4f1181b20c722cec10d045e00aa27ec475087d13de27e86a709ed166e2ce859b0e4d3c2e21084f68aff0f0c785457b8afe02e42bd4f0f83961664786c4710b013c2e22a8f0988da10fa783c247046600aa782c64d0d42157c1d787269e07157c3934f018a8a1c0421c86331dff14d477ec7110ff63bee43a88649df31c0431984390c4d3bde42b881590d2205277ac7110f4e211c43645578aae1c9a779c26706f13bc635786a7039a073c1bb4eef8e02151421c853a9ddb17bc76c4eeb8a8214da774c0f101f6069a773c487093602ea772c8551dc721d44394ee181f605e276fc6ab0d4e09ac2fc4c6f98de32242828cb698df141c2848c6e9dbb0e8c53f4edb895e12c40154ed9841209ca76bc5410e02159425485349dab18e42a5844c9da73b4c1c18b4b0a0e2d3a769c9f30a0e27da378c6b50de1) (ReplayFast.packedGroup 6 0x43ee771872a8a5714ac37d4f678e1e140c7b350f986be39b287bc5a30b8543d62528503098543ce2f08807102543b625290eca1e3163c877c80f10f943b6281872f09861fb443c50eb8a5615642cf50e982320d3a873c5550e4d43962aa84cea1c71b7c870c7330de9437e329872ca1bb133c35585caa1b70cbc1bb50d981a2128286bc5c121ab205c41850d38e661c9a868c0d1012d433e7a786a50b99433635685d0a1971fc443250c98dba3d3a863c7e508a143162a0858ea18718c483850c18fd620542e08695098114f62b8853c8c4f18bc31350bf84860d4a85ec329069d42ee37284fea1730c9c84f50b78dca0dda85ac3f5216712b426950b187ea135a857c7370e4d42b603a816aa15721244158628a15312b426850a7864e0d42852c81d0f45428e28e84cea1430fec2e8509f8dca05041bb509d84863b62313c6530c4d426e1d88394a13320743f050978dca050484ac51b09f1424e405858ca1231b940a0851109f1423e1fa8f40a11b16c4015508b8ace14e2844c7ff210f1fb426150858c72113a841c5b10b5e00aa840c81d109d41fe28484c301fe06b40ec8592a0fb01f403d862f0c4d41ee1d38726a0d7150c83550798236134283bc105032141d63d482cca0e708f41a64fc99f921bc2838c07d00f641b2837c8591061127e24f80baa0db1694314506b894e14ea834c0550fae3ea47c487d30016096a833c07d08ca2042832c0cd0175418e00c8248a067036c81950618782417e204900700c541760e580db0eb9416e02984e510d63cc409a505985e60ed282bc6c30d7e093a82ac7690f8f1f1c1da50538ab206b2828c03d0129413e326845ca09b0d7c097504b836a077a276c14b09da05aa2f5c4e1026917962f285eb0d6141262ae8726879b0f341e586b0a08f0eb41a641bb86c606ec3ba8258a08b00cc034504388e6199a820c8330ffe14d281fc67b063d40f6193834ca077038c084503980b6074c05d40858ebe0212816c3bb075240b280cc05b203119fe33d831c8cfb19fc33e8726a06f02fc81ac02f00c940ce2cc81eea063156c393502f877640b61978398a057075c8054f1d83ae3c72814c50d095a3de2807c3bd080d3fa624480ba9fc703ac0a54fe183a6016c7dd4109806e0d14084436f802610221b3c36f06ce1ac222dc4710b050b861b08f9285bf0b8416f8726834303440d0845b01293f76272813485cf11bc20f42e385ce1c8c1714fb387e2172a7d8cf230b893e8e01280f5069e09427c6c7fb0a693e063aa8fde878f0f1c1e286b09ef7018c7c68f929ecb1ccc7894f1f90ca203c2c64eeb8fce21921bdc6e506e90dce1b986a906f53b7612f88759f4e10223b0c05d0ec1197e235865e810f01dc043425380aa094a438c6fd1f65019e02b806690df06cc7c0459d823a1672436c2f3061910f603e843c90d7118c7d148698dfa3ec2041c0770105219e35e8f1e90c7036418f486180be403a42dc1b31fc5214e0d98fdc90a301dc7f4484d8dfa3dea423c6fd1ec9018e028806280d30144034462b8dfe18aa313c6ff0c4d18a637f86288c4b1bfc31246238dfe188a29ec7010a7914e638085388a6b1c0429a45c58d6e17120b7c07902dd096602a8258856b01ec15a417180f205c2205c0570815102602b8408887701f421d440780ae101a207c057081d103602b840c84bb015412e426180aa098212dc05504b5097e02a825e826b014c09a413180a604c2099c053026504be029812e810b01dc04243498d760d22263c6b9098d131635c84c489871ae4261472b8dfa1caa29dc7010a7514de3808536907b1c0477544c18d721302396c6fd0e591cc637e873090733b744bd45c78d6e171a2e0c6b70b81170e35b85c28de71af4379483390b621320ffc85b03fd208642d88208fef216c3fb481790b6205a416c86910a11f8e43487e28e7f214c39f482790a6209a3dfc8530f7d20464308fe08fb7218441c47cb90c21f6a3ddc7cb0f751ea63e587a88f0f1f2c3c3480f9022203a401c81110051fc640887f08fcf20443f3478590221e12415c8471065208e42388228fcb211c3f24819908e20623c8c8750f21207643a882c900f21d440e47c98f9220aa3a3c8070e8d20ee403883c9053201c414432590760c923c7c83b0f1d1cf6431873c8f9b218c3e6479390c61e4a388c8710e212196437871090a3219c388484f90ca1c42424c86d0e211ed643587108d37214434d47b3909e1a6a3c8c8490d350c963d983248e8f1ed419241ff8f2207fa00ac74700291d0e3a180148e7f1cfc00a473d8e7a00520efc0c500a2077a7c2c0551f093e4e07380531f253d6e2ae8f5a9f9f1c047e7472f8dfa1cba813c6db1ee91bde36e86f69ec30e947b04f57874a3d5a37dc6bd0df53c5e35e8f168b9b1afc2e643518d860d421a9c6c306a53bb602e8eec84d70174135427380ba09ca137c05d04dd09b602e826c84e3017413844d18d8213420a5c05b0295172e35f85ca8ba71afc2e945cf8d7e173a2e8c6bf0ba1135e36084d689a71b0426944cf8d82133a26ac6c109a90d3e361834e86ab1b0c1aa434d8d860d3237ac6bd0de91be635e86f89e5b1b6c7b54ed98d863cb23d3c05d1db1077e0ef8062834b211c3d341a3834a1c940d146f38a321b743794fd185e61eb606483088f431eb43d041bb837601541b18fd0883f)) (q (ReplayFast.packedGroup 6 0x1e8c316807d00ee01ec44d8629113b20d43f3844e9137169446848958dfe1aec1cf807d00ee20de42487e5089d1e8e3d1864911711e8e468862d00ee01ec3d1889b112a191448a889d20e2088c1cf9075106d225644d862d00ee01ec44a8223073e23b416690a520e1226e323864d11dd1e8e3d1889b0c9a22e23d1c6bb0c5a01dc03d8223073e0b343d4923d0c5a01ec03b8223073e0b343d1881d20e21e9440b87150b8617fc30588d51eaa245a44dc6bb0e2a18b444d86ff20e21694418882b102e490444f860b247d490e1978374a48314b478951558442455291fc8490682170a91ec68f0e2148ee40b85c2a4731b4439552378a1a133a91ac82f108219d2919c51b09ed48c61d28392a45f180c10f863f21ed48b60128019049d09be100826ea45718dc2e052298d5a17e2459c3611165489e3578378a44b0ca41d28394a4470a6c7bf5221877a102a90fcfe302d5417e15e8fd080cf417c033521d88fe486e0eb8580a433012409552118a86484290bc3dd2241485690a92170c7218dc6265217a42a344c31e8c5aa42b18bc3198631189d484e28284a509d548462a8854f1305483e1d083a314b548362aa84d0a4171b5436586d11a4d482637185ad0be5481e15080d581aa0c7a902c10521d9480e8bc8674a0a3032c82852018b6a00aa772c6c71dca1caa866c209057124ce23b8580923f0eac866491d923a247c49982211271247e10e821f1299247648e892b0446247a8a8c559075e1cdc8a851ffa3fe2f3c2828c02a3ff140c2838bd8a3fb2d2c5a78503169147ee0e983baa3f3080413950f38b463b3c32a90f2a3ef18f42e051f5a3ea23cc28388f0a3eb142428288faa3e70c8c77d51a98bba46a28f8c55b09a947be350869d09fd47b60cb8094a3d7150c25384c0a227444c2c945958b2a15f28f4c1c123cf139409851e580be005c01090571b6d478e372837ca3c3157485451df8d5613528eec05f00ba1b842fc51db86c6214a8ecc2ff010d475e32a85dea3ab017c02d86ab0d4a13fa3cbc2f70f2d4546323872683f7150c8a841f983f607e43c851d38f2221528e8c5a50c62170a8e7c5ad0b99473635586a509f5419e83387509fe7168c2e045fb85fa3fca2fbc5fb0d4a17da8e5c6c70e5544be0dc912ea393088c31f85c6a0bf004c002905ea38f03fc0ec8160a37f190c2e547cd806a01941f0c3e10f9a1d4a764c54110e138b625284c09c571b7c8df4e1380be016c02c8e2d1c26138c7154eb58a5a1be42968ec70db63c4c3998eb511a53b1e05b80b50b0104d6130877502693ad605b805f00ba17543338eab9d8e3acc75585d71d693b1e8e38ec70bb23b228e3c5db0bba3b428e2c05d00b61b7c8e1c32f06f143f61d790fca3830b4418b50cd8c96090c866834ca37f017402d832706f146f632585d2a377017c02e91b98b5a17e28dbc71f20ae0baa8dac1b520b1019e033825aa3671aac3578212a3630ae48d7c32f235b0e9c1ca51ab83e646a617f825a8fbb007401180291db6134a3c4c1b50f11196e7bb826a887710ec32d883b0fb93c0e1d48f02a34f14c40b851a580a607043b451a3909220ac31151a1905620028cfc05b0175467642b88150b81466e36486f0a3331b9435842e785ce10d28cbc5211ef146562d285c0a32718bc2b391930d2a1a2c3118f870e55464e2b3862f220246028c8c6c70de112ee34a84bb0b8943b62a490eca3130e8c8c4518f8e461c840d481a70086025a8c6c5ad0b95462e3f3881aa313190404088490fca114a8c3c6e509e9461631b86530b4a435c3115183865a04541a951818a82159c29a4eeb8a963bac76a517f8ca2169c311517d87ce0fe4015501d803240728bdc047013545e640b8842a2ef01d415651758fea13a28b9c6d70b4e3bea753c5a30d6e3bea73cce7906c23a9a864d1130b1d149e2938f4e8a2b145486451718d3645be3f884c0a2db190c393516b80ea059a8b4c4391dad459e29184d0a2cb01d428d84190869458e03a81688f7320643dc516181fe06aa8afc6e11f4145762aa850b2151456e3888787032145662d285c2a2af10e431151558c1a170a8a9c4390a69454625384c2a29f10e431447f38f761fca8a6c8490e9619ca422c8451091452e42488190b8145264158624a0c311848305147a10218928a2cfaf0e59450e3f884c290a3159c29b475f805e01943af88508e9b1d342615141906621e2843d0870f6944fe86584c0a27b1ad4378885722772054416868f0b8544e6104826ca26f080414d826ca26b1bf431a8657105a21dc895420f841e08443585133a1a20ebc04a513181ba1282897c0e7149544b617e81c30fa544ae367872ca2530364893c1c90175449606c81cb0175389e8928e2705023a8a892c29504f60a4c7104ecf8c6e43da439c87310a93b167678eaf0bba3b12891c4110055446602d9118a24316942e2511f8cea44763a5885ca2373f1429b511980be13da88bc5ef04e544560dc80e702dd444e40788648cbb188432e511181c2039c7194a4b80a6292a887c04d005544362d9910b8dc61ac23d0c0b30cc90c2617783090f420aca884c4690bae1022883c1cd01e6052a882c62522070ec41578392a203200c43e88011056194c31190ff8d121caa87ec55f012206b259acb3521fa274c3068b36a1fb184430589cc966b2d044e8860f1669) (q (ReplayFast.packedGroup 6 0x4b4477e5389873e4e229d5c54317d94ea62a1854f0a9230fa670c5430a923382982d30508894e9e3fd928aa74b05b41cb53a38a122e4a9d0c22326294c661978399263205e29cfc63514f14e7634e869f0be54e6e1908398a733123c9cb502f82f240ba9cbc46d088540be8178396a72b13947245393902e43da9c4c6ff27114e46157906ca71f20a43eb538d8d320d22997d32f10354e2e2b5872aa713153c91f53878702297a9c2c54912bd42362e985cd07fe42329c1c8270fa54e063568f3ca6ff1b8c1bc537d922a1fa43fa835f09d14dee36e8f6aa27f1ae489f537996622c843978b44926f0e7c49b52df8a9225ca045c08b25bd4afe3da8f4b0fda4afc1a453778dca050427c537582da0ec41cd4ef382823bca9b9d1030e594dc65a2865716754dbe18a80baa6db1b8420c84f4a66b4cd457c536b8dc61bd2921d0cd2485462e228918b0b894da61c08b78a47f0f7431986b910ca1ed491f87e7102e11441629132a6cf21244159360a6cb14142848cb2a6c71ae4111931506921a6437784c2a69b18c49a653618b4e195c311535f8c6a18cc529535d8e663d529adc64f0be54d661d18a50a6af0e7c5385355902e44ca9a9d0d522654d461918348a69f1b8c9214c4d989a18fc31e8a8e989b2adc3208c4ca69b18d43198a8ca6973bd41665349979e15344b64995a6924d2c4c0854b13294d2e2a6855318514d262a785490aa226129a3c04501294d0e9089342a68b267c2a98c30a6872edc2a9896ca6832f6497ad2f515cd1ee63dc8348a6674ccc1a4533f8c02466a99ec633267718c45df5339870a27da92bd25715e54cde188823905c94cd632b8af0a6671a6426253318c6618c462849878c6618c44c3532f8fe2131a996c6cb17d54cae1c08b5aa6532b3c1c189c4a64f0ab4992d05105d94c8e1c289eea64345f42e552af8c664aba865d0cb098d4c7e37085f2a63b0cbc886531b8a0e320a817c179205d4c6619783b907254c5e1c981cf02f14c5637f85a50c624c4e79185c2a3471bfc2d2863123454c3e2ad845508da4c3c26753118dc217f2987c4af088d4c362d085ca93d30e041c289e8a61715c429a53098da215c44385307a1de1632982c485088d4c0e05c83baa603163c7a1cf430de1495692a8af2995715ac65552ff8d6a1adc59b491991c60e0445748fd91fa15ac48c52fd8ffa424a97dc38513e94be61c28a02a5ef007412752f587022d22979c38116994bc61c28a14a5df1aac2f952ed896600aa975c4c709820d1425d506d8c6241b2974c14124654b9e07f90fca5cb194c33952e381b6078c05d52e184ce17da96fc1e9035141fe2af907ea5bb042c0d5507f90ae217c3f5880f20fd4b6e401887d0e554b6637084f4a5af09dc2f052d5898a4b4e3f8881aa4f3084493c52d1894e142494592b70ffd4aee95d8af6a59f12d401552cd8c0a466a965c6ab0d4a13d2964c3f123194b1e1ea85ca909b1954302884ca58b0ddc961c1cd258303cc0bc52bf8d32130a95ec3d50ba14aee1d0897ca573144c27a52b78fda0d0c2615089a516129c2849088a56b168c2ff863722954ace11c85d2a56305b41d88833064246b2957c5a721554ab636786550e554a5694a8c9ea55701d421a52a984e60aa2953c6dd254b146427a52a381ba0c7a950c3b906ed4a7e15582d105514a7636d85f2a537306432a8c10a5330e844b85297874225ea94ac655192d4a4e4ff837f16ad4a461d0897ea51f194c32b8c98a51b194c32b8b38a517129c8c0528980560cdc943c4b50d613d4e253906b1ea61302942c57119694a0e1c189fca1a71af48695281a43e05a293fc32322e549f63288c9c8c57169c32b862aa4f7194c3058ee48c37186c39552798406173293bc7f110be464293ac7e91dc64992939c653109949c61c08954a4df20ac43d872ca4db0ffc935c2450ba1420637e9080a4d326dc0828ca4a4cf1ad435c8b16a4cb19548955263838a02ea930c3a112e5485e2839216a1571bfc855525f8a021be292ec6fd105a215c8c8525ba1aa170a92cc62f1a2d495e60d838513f94206313862f210149561d08978a4a7215c378443182ca10c40b0525195ce0e844b6524f8d6e48fa926cc0d24970e045a852498fe22452923c4270bed49161c08b7492cf0e044b346e786e61b9a91fc6ff0c621694855515b8d720e84082915aa47b0e045aa52319a5218dc68a52178caa15ac77252138a12140c59051d7838a07ba8dbc6fd0dfe2cfa8d3c4a522e510ee232843aa313154c8c444ed83aa13b27d1c0eb1f4543ce2ff90f2a3271c6c8db517f8d9e475a812c281204944b602a912ca0b7070482d41bb85fa06ea3cdc2f10f35455631b9154a26718c490b51218d96484a880c653232543d60de91a68bd707042f550eb8c5e4402874c1eb21d541360df904c8a7b12a429e508b8a82422a852c2f9056521b6064886c887b119421e486b80ae21aa041c02f0105219e37d88669e2b150478a50a38aaa428a499c1d1126541d60e88178a0e318c489050338c5e45fa767c3ad21d1245e2ff8ece922b152487a490d81a244ca483c1cb206523fe19492308a2b1cd428a41a180860682477c5dd00cd23b6357839888ef11dc22147a38f46229244fc6fd0e0224323d1c7a311b5226e03e88ff1dae241a44ac22305991e8e31687a3112a226c32588929137) (ReplayFast.packedGroup 6 0x1c0437f8cdaa9a7534c2a58541184d534e614854518e9442e345913e9893531c79e85cc955b1afc2d6910a955351d41cf9411283a29bc53a84390c352a2655486330c6a2a22428c4a710a12a2e55686330c6a2a2a556cc490c822ab2a68c23f0ba5420635d8bff180a30045de908117d9533e2d885af292153361f585d0a97746eca5d85cca997501457b51d38d6a1b242d391d325990ffe2d8822d0ba1023e2af8649003a023c1ff9482a9931b842c084f108fe17f28eacfd704920cd41c94c7b993e31ec6514f2982ea05cc2d885af1e524754a485311883a4c42a63c6ad0b624ff2a62c5490a86337aa61ccdf094e322aa60d4bd297f2d641bf8a00a97b0e141c089d6a97708b4a4854b9870a27c27a9c5431ea549e693c82b8a96f009425b9478a96b523c1c954b3804202eaa58c54118fd52be8838168a95b1504a5254aba88252a62478738a94f1b1c36686c9175122a645494909eb7157408d8f5b0e8a06aaa52cfcf0aca4bf2a51c5a70ca21892a50c6cd0d962b52a4fc6650be55276093834ea9371c542e54b1b96362cac2b28b22963715ac2b38b1aa3ab16048ea46e78dce1ac2a4cc439287d525e0b68f3ca92b194c7724b058c822c12a49d48f072952461d4948f005605d49fe4aab95563f3c553548f866a0cdc015548d83d206b40658162a9171b343658b4aa913306c5fb8f01178d14ee380884f0ff63f3c29d8bb908722f92676c7010dfe33b2a43c7010dfe2fcaa42c54b0a822d7aa41cfeb08b9520611f85cea8ff213c3fd8eeea8fb152c78f547b8ca6472aa3cc6bf066a16c43585237895a157491b542188724402563cac70c6618d454a4ac7958e190462f4acba84218d43178acaa8371574a0d5477895a48daa3ac39f15052a3e54786330c6a18bc548547387ea519aa38c5a70cae44148955427a84e18d43178ac8a8df51bc3198635152551be562864118b951b634583b10c4a20f49d2c2af274951ae2b58507260e472a61ac5071eb230d2a34cf5917b9519e2ae811b0a46135aa32c6e304ce16b42fa5463a8c23106319863514dd2aa655486411881518653e86411785517e2b58bdca8bb10e49e4545ba7622f02a2cc7150de9515e32190d29f831b8c7e0545582da0e5291cc57124713be632984391df2458431182af07621a541cb816d1ddd514e36f94518a4a1be29c0c5cb2702174a840c6fd087215148408849109e0abc4158ee307260ec48b04aaf8c5e18d4557544f8946133aa26c4ad0a1e133aa25c6550c0a19caa24cc03288f0e045a7544587ea4f92a21c1d71e994b2632492c8a8831afc3248f0294d30e04534543f8a821bfc42787fb109220ac2b3908b230205b434a868b0c5221c49f7c2af27dd50f632483fb0b9550ee2b585071dc950e66798ed719a550de8758534a86b15c43955433971615145b0530b89524c2aa03c6df065e501aa0dc5252835458632986230d121cb20d2c6bb0f6a21247a581a506920b3403f9160a86303fc0ec81a6a85f14b478b542d8dba1be284dd09b0e5d4b4638092d0906f020441b542b983218ec53e5429873e3ebaa13cd290c762b12a10cd2b0c762b1a63dcc7b2842325aa12c5490a8231ea62dc2231e492b0e2d1891710262064771880710ba4ab48bf84df25992a3e5478c5b0c822b0aa11c3c3088943ee36786550ad643ea547c6390c762a3aa10c5672559344e3fb87fe956f344c31d8637156d344e689863f1585507e3648fc8a83b0e7c53e541b8236135aa0cc64720f5505e32185d2a82b12a429a5413873e29eaa08c39f14ed4fae1cf822327d532ae2b38caaa81f1ccc2908f12a81b3d2ca05c697069124f61cf893ca81305b41d88f211f8a422aa03c3a92487490c1c946998d320c8c8c08bb4a80b0e7c54054038dc616d4358540199ca150467d53ff8ae2159c65c50d78b4a4d8430090d6a6330cbc98c80ed07314ff615c839892730e841cf8938a7f74fe45de854517d94fe62a0854b17754fde77b86f0a7eb1a649f053f392e215044b94fc98d6a3f229f8c16d27df0ec41cb53ed8a8e15345f653eb8f6a4f867a5881706924f842e253dfa7be300a9f4c5b1045a17329f3c385110d4f96321918ca7c71b84358539f8c624e7a9f0c3d501fe13529efc54d12f94f769ee898f0a9626c29eec5530a9a312a9edcd0d26c233fa9ecd3d9177a154c4b953d98a9615344b553d7906220842f053d59ede05b484d53d398f2151461553d18cae4d847c3912aa79f32042a28c32a79b1af419786df0d613d167a29190a5df4bbc27a53cb86220bb293fc50724fd4f269b08f8727614f1e31f882ca78b46548b7d16f10354f0e25393c1894a32c2952c223044226ea1e7c3cf25494d669ac8942926f0e8449b52df8aa24b7a93fc5651dae1ffc3fb883306b70d6c2744c5996d649fc62c53bf8b763bea9dec63f14f94eee07f8348a7730e7c53a4c458a86153c62252f9a5f2308a9dbc5430a922fb29dacaeb15da4a2c2b393b510062cec43e93b0a76b4a2c2b3880310fa4cd48e553b390ca3bec3f8833f09854ec632b86cf0e554b46253913ea1130f74860461b894e150c36386ff0d724a2c2b3908925a2200c19f887d0c361a6a9a7c267269d4ebe25385a50d8e1bfc35c928b0ace1ffc4008803106620ac43e832120da440c7b753a1873e4e829d6c33f1df54b462a186b92516)))) (q (q (ReplayFast.packedGroup 6 0x23f475a53aba8e60ea4a2b855f0e665094a4386bb28c2219488e880302da1bcc9d38cef1f9e333a9d3d42517aa4e6e4288bf2a70730cc6408c9d194e4d7e21c9032a55f318ca6a8cf2a36b0eec1ca48f99d6a15ac47c4bab97561b4c94d872a97572eac9568ba49df30fe42e74c878bc2201c41f437b980a321c545941106f61aec08186fd17fe46d44168865109e21dc401881d07522a2c9578bbd1df22fb2968c32f0dbe4ff4624802923aa52da957d11d1801475638a86f2a36b51cc9d4511d8c861ccc62491058d521bd2643c37b155f19241d483f127012a6e18289f686f7336c0b686bb020651cc1d4941106f62a2c9d4882d10ca213c43b8803103a2ffc5578a9a98eb51648c68b6507ce12da5b2c5ad231a17348be8419040217e2557d41117da1aec4328803094e3bbc5de4a9b98ea30a46468eef1df212a4644889918cd146628c86f891331ccc379437b82060ea4324855f21a62d941bd8bff1802301444c8bed0ca6504435d8cdb02060ea42af864921a62abc4328803105a21dc047816d094e14dc2b88b4f11922f7c19186d3299e1b748b9872d0b9617345fe83b107d652ec8ea48998dbe0cbc324808f0752157c8698bff1802504466d86bb155e213c40e882d1082194c5f68899153623245fe94cf231a321c1f58305297627da44cc6df1132533c2e58fd987aa497c9684c878c7619da5b2d3ab06f52cfe420883f105e3b8c39587310d124412563c841107e20bc771862722064582554c54b0a922bea536c6530da61caa476c653116b20b443b872a912f0e045d5473f8dfe20b21bdd473179d040e081837b15d51a66a25911d2599186e42e88230bc10dee081837b15ed15a62d692f086f752ac081947315da2bcc573850906f61ab457c85a907aa46fc2b445a9a3d62b943f48439274d0dee1d494732956040c57393a906f615a657a83df95f25084572437b8c8631240b68b3f0ffe1fb48f58af915ca0f5421c93e527690ac63218c4927020cd419b917c83ff1b8444b4103a956040c0ff8bf6842f4e0c30b41ffa80a51cc9d48ced02de07fc60d8501094e1aeca37884f1dc6219440183a9042e140ca6b816d05624d7c21c8f0125161a642b18cd506f62ed2158cced28de219440194d702da0cbc1cc82af05620f7c54942b1894e10e4780928b255e158c1588cd487bf0cbc1ca83b907324334a638ced28de213c40e86bf18ca30ec54d86e518ae1ac4a6488ec842f51cc9d48ced28de213c40e886510060ea462594c31a1a10e4780816d27b6158c47693fe83ff05bca3993a90d7633b4a3788650fe2129c26180ff25a20f54427881d1dc6200c1d481ff042e535c0b681ab06420cbc9af84391e024a2c76b856319aa2ed428d837ba2e60ac64768d26842f312c68684391df24f6c9f28d0883ff33b4432880f1a0a4e6c696416fa8e62f62081d4ab02de4ee45f681ff25e651cc9d4832f15121aec1d49487109e20745f9810309462ab45fc832f020f29d454d8bf082072a242848bf30d76521c43287f1227e130c081810717f20f5435d8a89109e0d5c363833f0f2216842d485ab0b96190c3d188490e96213c77188c317ea1d0c32987c522261cb48da867683ff51cc5e6416fa9560dec5548c8728e64ea40b741f98b5a173a0b7c509094e1c0435d83a902f6186c5b28865109e1ed41c092d1158e1fc4401880f07aa0f7c1eb84c301fe040c7ec816d00f206ac190940914da22d45d784391e023b5c2b18569171205bc28d877d11da1cfca5382170b560ac40fc81fea81314249cdc5670b193f6625388511dde2eba563c509094e1c0435d8865109e0e043f888031dc62dac26188510d8e159c08188710e560c047ec461b8a120ea4197861b26d218b45638567189205b497e8850a6d30cbc25387010d76219496887f110060f5426180ff035605b442894d91f9e3bbc2b18ccf2226050428d81d92466187621481628c370cbc1d48bc326d218b456385670c36187462491cb02da21dc3fe8850a6d30cbc28484a70e021aec43292d10fe2200c1ea84c301fe06ac0b6936883570ea40d5536990a22f22978c419263d4916157939a990f504464348eda98e106437085f909ea43344764c87990e511a840c6e3112d321e197947327521c0435d8a8b10ca200c5ff84a707522ef421c8eef02da0e6479e82af255e42045fe8c6d8c86473a54dd1350cae169c8824897883217e21bdd2f1190e51cc582837b248a10e49b486bb07521b1c2b3943f22024f241cf8a9f1536225c32193e5239e0fe41f39491291e49e479f940907250dee9788c8728e62c149d483a906f610e45ed86bb07524d5ca1f437b865e1c0435d8a9d19460e7c363856710ca21c440183b1072a0e4c0b690cd1f9e0dec63652f1a8e62eda643d473160a1c0435d93a9153230a41cf8865109e200c771881d191a51cc643843911e60ea477c93611912321432193e5239e0fe41f39491045a4bc29d4d3a929a5536e3f287eea6bf1aec62e8c6516d250fc3698567064614bc30f872a96cb0e045b286410c66299a5b2cb650c6a2982582cb050c8218cc54e4b05985a18d454241aba98e3cf49fe85d100361c840d54a57a6be2c1452b4b3f90a241ac5858439167d5366253883ca987312ca618cdf1dde34120d5c1a70356033404b54d790a241ac63284391a5953562538eee99b7) (ReplayFast.packedGroup 6 0x2bcc5678af515d2169453684a9228149167b18b1b0752157c7f79487248a2bca937c6d10da62b52922c5a50d6e2bac5678af515d21b4c4238653095221dc417884b248a3f628a4cf6322922be28eac11b0a4a13428a4c3a90d7a45248d3c32f0dbe514454c5149a8ea447635b948716b62fe45f58c1d06461b642a084a90b4a3bea882d0c717ce29fc5fa86d1073e3b22863c56728bd41ce9378fd89fdf19148694fd98b4a18927dbc39f14f13ece55b862f0c6a2ae27cac6a70df13dae3188ab69eab1bfc79191949ea71b7c37c4f2d8a92150463e4c778a92150463b4ceb8e021bfc6754ce38e021bfc6714f29909216948a44e2b8b4e1b5c3288d1384ae178263dc3ef28cd31d668984e898e712047f74c67a0d631668d08622989b017c7ca4bab898a4b4c8ca437b86f65362226c43908992d969aa87b4967f085476c4ac788720f748f58f530fde05b4415939107312abe9a68c4c95334ff41cc802515312a6e1e6841e953300a425b820e95171adc98a4a89a5a6171a485c4a517b924261ee93c491fb13e427d847b0b0123e61ea91be91e7431c40048c58c5e18d453f48a981ba0c7241fc4b31e0d15be05c84a0856308f476c41ab860a27c2081c3b1055e23fa047c08f0dd2040a047c08f0356040e081821786523b3a0d5cf63042e2bca047c1ab17da06ac10b82b107e2023c324856f020624245d542b183562fdc10b82b115d50c1e4058306856320fc39982b10de623e4485483f97f22fd453a865307520ca42b69073151222a433b8841107e2cfc4178ee30ad62f74a3886f3118a2fc438a94cf16c922a618289f48357085c0d588f3011e22a4081890f175523ee33a8841155e20fa454c64907e2172c2d885af11fa22a2479c1ab1806085c5768a8b28e64ea435f83a9065215b483988fb11e62a646468c29142a533c158843919122b1c32983050cea181c64286db0d62128ca1b857118ce316437948fb980a2a6c39982b10de63ad42b888fa953730045de8653094e0ea41948a8b28e64ea421c8ac7286e15c453b83a9065241cc2b68a8b153619d446489f717be181ca6786f317fa316638a8b648b53150497e85348357085c0d583f12882023c32494a90adf0ea49c085cb0ba605d40b985af1e52533c2b78b1b1d6906ae0d58c23042e3d8c57c41ab8356040c2d48c1f11c60ac22d4c1ab220210e45e341ab842e51cc7b18ae703561aa435683df15ea3dac8df850107aa16a20d5c1ab0a060f7c57a87330de62ba20d5c5670a8216a40d583d510ee4ec41ef8af127ca2bd2158c3a9065215b4a678643056246fc2e681751f6d2d9635f86db0d6212d45b24c49847a173a61ec4a327c52eae1d483290c9231240ba856d299e172c2e683eb1e0d2dee2b384a70a920ca428483b30ffe21e44288f6f02da0ec491243b38fda0eca0d5c4a70fd61ff426084c310a20f5407f816d03550ece1d984c2955f20bc771947091fb192493c83a9065223fc1cc81cf02ea3b642b7c2330ade3c1a461c7fb0a6d15be71582b9077623fa2b6c123048e0d4a1d9c0ff069d085e19c821686f71ffc3f691ea860f15ac2c6421786f6040ca3982170e1a0e7ca3a9357283a29d42b3830714de10e4945910127921ffc53f8a7b0fda3cb49f2850107aa47aa183c8910c92023ca678fb2842f0dec081947311fa316455785d50db62eac96493a9042e2fe42ea86db042e1aeca438a8f10ca200c1d48307179210e47758ed707aa463438a86f317d50c1e35d9487151e21944018ca7255e318c0b6843918ea4754a1c4217a90e1aec547884f103a20b443b88410dd216dc5bd8bf50ca641f453a8b4d11861b4c536872d0ade15b4339867707660c1c182821696f71aec5478865100620b443b83a91fb250fc2b3816d087231ec6178a6d16b92abe62c88fd290e0dec35d810328e62abc54793a9109e207461e8b7b27062fe454784a7182e1aec427881d1eaa0c8c6394f55909e20748b98c7397664d7c5b54b7b8d7630f4a438a8f28e64ea4427881d105a21dc1d48c73020e1abc3568335066e2fc436786570b4e4ec439686250ac60ec4157839702da2dec95386f300be1c549904c73a87e159c21c945a987b521c54794732752213c40e8865100620b443b83a9065e4b440b68c3d020e2fe261ec6df18e6146461e4c73a87e159c4288439276230aa557c3a90c9231cc557817307e2172c93c86ad07760e4a639c08f0c92040c1f885cb238a533a62cc1030e663d541d4810328ae157c47e837b28e6438c6208c58987b3f3c61e94d518e52dee35d8865100620b443b8fd9179a2dec1918bf1234e2f725bdcb8f16f615ac9d84c59a8ae14fc39994870d762194427911d100620740b6910517f21aeca43886510062f6c25394d518b1441635d8fd90d7644140834fd9a87e214421c8bb691fb521c1bd810328e64eac47e92c9151e307435d942510ca200c36d8bd5274e05b45f98c7b8d761ed43f683a9094e159c63a87150e423d3c28084c32862432263acfd927012eae08186db237616b4a3983a9279a4b440ba8c7491fb4eaca399425290e1aec63d88fd151e20b443b8c1d17e6159c5d548fd8c92023c47e8aae98f74eaca399425290e1aec1d486df276a2a3c968882d10ca05b443b880318f64e6c62f8cef24be4da29dac3a9065e19240478c4911fb0fc42e58f29299e)) (q (ReplayFast.packedGroup 6 0x20b443b839507621cbc10894710abe022c3c483b92966339c2b388710d8a1a340d29379083a4dc2673cce7262232c220ec41d0bf91e261d48399055e0e5435b854929961c443d491b517ee0724253856703521e2403f889515c1497e3728f70908f030c4238c02a4b70f749979132a487194c30682be908f030c5628f6d108d2b1631f86311589211e06190f116b2306c423922511fe05b41578c230b4a15245fb856710a23e1c4008c1f105641b421c8fc5891e2f1a423c32907520ec476c8f3d02da308c5fb85490ace21447e288469f0f194c5368f870c4948fe0618c0ca3ff3e2c87b51f38c160afa8d3d2f315d545660618bf6a1ff0f7489992d323d50b0e3fd94d8857f18fc35b82bf105a213c98a8841103a19d415e8fd8857f0afc4208815105e45641618fd8a1e3030c5ec4a358c02183c51a50278a9252925b2c6b70dfe2d927d9c16d1f9e2fda77bc6f11dee456244ccbff17be47fc44c4f8d902a1fac8ac91a709853d8e2b2883c8d371b64191869a88a7536c2294c7598ea14da1efcf8d1025030e061808f17f60f7c0618bfe9e9b1bfc91f4df7883217da670c32f24850f7e28c83de991b33846464a998da212a42b8911b1e410f7e31886b701863d8c1ef8a99280e0ec49fd8df69533030c35b86311ec60f7c37f85a51531320621c930a95334fec64043df81863d8c1d4855f1532514c1ef4f15a8222bb26fbcc0517da2f7c57686d10ae2504443843df9fde169435b86ff180a2fb45ef8aed18022d3c36884a90ae20f7a640cc0517da2f7c5768b4f0da212a4a0891f295330ea42af8fef1ec618c435b80c311db1bfc6028bed17be2bb45e78c010da215c4a08854311d9235e1d4949c91332fb45638bbc8f1320b443b86d3108e3bec1d8925a8e630c8c36c88328de715242a08c8087bf0c8c1ef450f8a1e42a229dd0f11e410f7e8a08a6c87a3194c306872b1f5a4562166cfd91f0e1cc2061c08f1532030c1668bef1812303c5df94211132302a166c08f1532030c55783a90af60b346048c0f177e2fbc21c8cab293237dc9e4844309fa111423c83d1253a301a166c0c3011e3edc7b18aee8187023c54c83df1ec63ecc06186b7155e0ea4166853b204e526487f453b9532023c1ef8f631f66030c29d839f113229fa29dc89915e914be537839f15c90b3644c8c2081872abc06142cb8a82213c3fd882d10ee1b443978fcf24be14ba061c6b7290e0ea47a685670a76030c53f8a7d08724f249ae8a7a8187159c2a086b7075205ec9379499105a1c444278af311b62f9446b880b10ee1ea43fd82230da21cbc3958ed70de60c0423282af05960b3406187891e2949be35b839f15e62ba42d284390da212a476b87ff1002200c419882b10fa0c8431491030e5d14ee2b385410d6e2f0c5378bb915ca169436884a9073e21c429d8efb24bf0ec40b6925b86420e527d9c3df1f6622645fa4fb39ec60f7c0478a99155e1adca4393f915d62fe45dd8bf517e629d41cf8223218e20b4424887710324ec48998bf11f662f3291fc439247d4916399936aa34f03fc10a8352a1ff226460c502791322f127d9c733204d0f7e0478a991ec60f7a7b5c5670a820e4c1cc83b102da21c4775c68b10791bce7e793f10e5d0f7e557948707524fe47d98eeb0de63dac2b386dd0d6e0ea41ef8af3073e20b4405925f0b191bce35b8aaf17762fcc5758a75073e088c424881920e244cc37983d5179a1c5ca264eeb8d6e521c5e48a8317f2307457c843928ea3bac9c483d517b61574a264fb3a7f21adca438f4d218e3ecc7b586b707be2bcc5f2839f0da212a4416853b10e221dc0b683b1255a1cac1ca83971822193c35486ad219a17d27d9d1a714e93d365e48beb17f2307457c84a90aca51d478043df9e9a0e7c1ef4f6b94de508453e42c78ace1ae441682c710ee43fa7a6c5410d6e20b442788770ff620742b385a50ca61cc4a36872a9dfb08541a642c78ace1504416884f10ee1fec40e873110a218941d893a4857f169433a82bf058e496c7ec4a99811e0ea42af8fef156e2a6428cc6dd0a312ade55b862f0c6a18c455c4a998752157c7f7808f1dfa302c77e808f290e0ea42af8fef153205b46078f63195629e45f78aef24de1aec7a64efd953205b41d4855f1fde521c7b18f6b0d6e3ecc57a8be714fe2fd41cf8efc9f67431c7d98a7314ea491453e4fb3a18e1adc93c85490a822f345f98fb315d6506c43b822307aa20548385279a18e469c937884f0ff63f3c41e8851094647545e5526f873e2ba457992458da23f3c32992daa34f3ecca148aea9ed73d8c35b8a9902da521c7b551498a5a1be2882d47515f132be2b3856b195d3ece5ee8bf30da2194c3954f6b95f251d45fc8beb1dfb150477e8fce95330ea42af8fef011e2a647d9808f290e0ea42af8fef1532303c7b18aef0d763edc7a6ccab18122f846058bef0da2194c2a088b495330ea42af8fef011e3dac1d486bd1e9a0cbc36f8c7b15313d361d4910507623d320d2c223034944168a491a70752157c7f794870d6e431c8829245283a2fcc5aa85410da621c2922d0c70d6e1694329873110ee21e44178fd9055e0e643578321248a297c5398a750da612a441952458d6e0e7c111882d27c215242a08bcca34f0ea435e91a71ec62c6c1d4855f1fde521c92283b1072a0c8493786b715d6) (q (ReplayFast.packedGroup 6 0x29e45778c0f17de0e7c363856710a221c246bc08b011e235c543c54117dd235e047939f01861ad437f808b011e0ea454388d701861bfc045808f273e1ad41d48aab150f2bbc7db8c0f17c22fbc8638a8695570ea45554b8ba6ca2dee2838c6895572f446078b7b17dd1e26197832901d3492c57740c3811e48fc045c08b01d20cbc061944901d20ca40458aec86b7150c5c5408b81d2022c1ad8789065e48f23c4c08b0186306a20ec11b22cd0d6e04580e906522bca045c41d1eb203a4045832f06b64e1c1ad80e901160cbc19486b7234e15049d083810dde3f045ad435b81d20ca4045832f234e0d6c2848ae686b70ea4673856724f62bd457393af08720d6a20ec41d0aba022c2d286310dfe03a4197832906421abc3c491a70a824e1c35b93ea8f13107404580e9065e0ca455591a6883b022c074832f065210742a091a6883b107404580e9065e0ca48d393870c621adc1cf93a10dde3f0488e441d8116169431886ff01d20cbc19486b701860ea420e8b1b19ce49ec57a8a51234e30d4937835a8117030c54080c30f125014045855d0b4a18c437f80e906421abc35b822327c21ed4552c54117ed1e260748329255d03a6074878917fd226637f854528fd1e2644c8f590f122a9444c833901d23c545f686b717be12a42b88f0118f62ef2552c0e918092a7637086b1152f16cc9004a878952219498488030762515429b489981d222645ff48ed8b6a09942fc48998f120ce40748f150186022c35b83a9180a226499c94490dca2f3c53b8bed19c2150c7b883b1226a099c5fe48998c62030c3c480e906721adc1d48bcf11da123c44c483da80600aa3c4c0e91d9e2bb23c0c5710f010b2e1ea944e834b0fa426a41078ff213a2074c3a9034a041c2a080e90596141c2848789107a159c5438aa51eb22a72543c6c70e021adc31f8223073e21c43da88650762205c401839502da14dc34a86ef0b8520f660e8789834a0b2c28480e9020e15043c4883d150e3d645384a878ace18c428385410d6e0ea454b857b28ce046c63d83d51eb60f94543844502da10e4a4c929d068e39a241ec6b71079409e07f92d0859703a408381a50596409c84d85670a8229f4a0e863f070221a45aa83b1213d426e1d486b7283a4ef42b385410e0221a44328be50762200ca2a8fcea04f3074165c0e9020e06943c482cb070a15042b383a91eb23f044dd8a71094e4e1c3c086e5267e3dc41338a7a9f83150431885670e021adc1cf8f1e85970ea41c285410ace0b2c9c38a73137612a43c0933f14f61b8c1338ce100ea0ec4154949715310b2e31885a5070a159c2a087010d6e0e7c1c093a1287e21a430082cb07622f8c4f98fc116951e263c480e9020e15043808a830b4a18c435b8223073e1ed440b92790b893bce32991f298eb129c3c0c85710aa1ff477193d50a6d03a60d280e91d9e1e047ac8ac78a0e2ba23c0c1a501d214247678ae681d33b3c57980e91eb2041c0d28ecf0f12159c93d83a915ce2bd4563835b891e2b92074c107034a3b3c1ad83570b4a150435b83a916362be43638ae9095203a41d88393072a43340b68c750e8f04b41b940e98952150438083a902f62a64397816d10ee21e49fe884b0fee07c407484e90e8e1e0488a4c358e0250fc1658ae886b7041c0d28ecf06b62aae56794a10b4a1c0435b8ae9095249fc21c8c7b15c90d6e2d28107034a3b3c35b83a90f122b9c58d94a1159e129c3808ae9204e0d6c0b6909a907b1bbc9d0435b90ee21e442587f706b5107628392131619041e0d28ecf075220f420e8aab15d62fe453a863f073e1adc083902927f12aae20e883d034a3b3c1d4878915d629d41cf863f0d6e4b6c083c6fd0dca2124415838517e6041c77989f4883b29d48ba81a5083a152c5558c7b18692aae20e8aab044618fc5fc81a50d8e2fcc9fc8ef70c16123c5fa441d95560e7c31f917517f220f435b86fd109220ac4168877075251a43978bf3020e0ec420e5175834a2fe436386fd155629d48ba92db8a922f328bac63f073e1adc3da8f4b10ca1fc45e68bf317ba4d8c2d284a527592a5e2838509152d456603a82a89ed745d442a4aab9d9e2baa41ec1a51d9e469a0d2c08b1eb245642a08701011615740618ac51d9e1adc1d48af7280a1ed442787fb25b6159c7b582af034a05b4555883d0446128c34a93f4834b1adc380882d10ee0ea41ca83b126123c84553868d03494b6e0618c22a5a30f5426b52af81862bda953c6311ded4a76838843910261fec29c528b8a1a42a293cc3d528cd43c6115823b0055211e37182670b66104c2fc478981161bcc5ed8847183a1ad48828af915062fe49d08f4d0c161e245e44ce7a6562be2423cbdb1eda211a428c3b119c1211e60e8bf907521424563863116b62f243668ed9042a3bdc3058789891e3082045c08f01863034061808b180510763718ce0858f0c8c36988328117030c54080c321e2211c5628ced01160c841978c23183615245fb86b72996213c3fd885102da129c1d485a5083a3bec2af943f058e1b4c31081a515c1022e0618c1b018643c42a48847083a030c8788ac5108e532c61186b719da152442787fb011605b44288bf68117030c878884718460ea45628ced07324ff4866808a883b532c5fb8f4d178d022e2d286b70a92532c427881d07520e6415786250c9e) (ReplayFast.packedGroup 6 0x20bc41090330c4a177c17c84df076a1f0c7d48e7e9cd31b1c32985a704f6178441088432895186e2d386530d8e39a4378827b0c35470e2d28819105652f42e150d988ae4362794c6b71e513b562a785031daa536c716511980b6524c079802a9fbb280c57c837f16b5317668a863d18b900563ec80149ef706640bc4eb5853a3dfa756c467201d3a1606b805903ae1d7273fc4610782101a730c1b90261384e0e08fdc921f1d5c03244ab921e12ac451805d00b60e048e188ae921f238c296805b00b2059c47380b7016a160c464801f002e446409588bf0ad6384c75a890f00b639fc02e8ead00b205a41408361032a06747428e61017e00bc7bd5119816a02bc02d8059023607bc0b444ab8956232442685070a1222fc88c88ba9233140483c91f4895712ac426c8c911c63ad436e89188957228c25588c90dd2213448cc8bf0ad6239a426c6e5123112ae46486b500ba016c02c88a3070a0e0444388af0dc60dcc46988e707621bf47b7884d10ee23741558311091e224445b839f0c82152c41640e181c212ac27454dd87520e5283cc55d20f1535e2a5858c883b157420e54cf894a139aa64c3f5237d39be1af835d1cdd446605b805b00b214440b48f2b22313c8e79191f698eb159c63a54c78aa2131aa61c05d00b61ab43528378a97f0c843c8474d8e9a1bc2a5ecfd9042a0abc17254bb812a0bb2a5cc7eb1c5952de37194410d5a0df23e6c3bd0f9952ce1fa918c921f13648fa88f70a06243a107c20f236152ae2f7826ca6b3093c126934987563d72948d29115f143ce36790f28f370d843cd504f8122413a99fc3ad267d446e318911aa3ab15748ea4fd98c623f622b6c3ad0ad94b7e96f9348926f24dc9ac526d8c9a49b2a53c64b256546563189194a143192485050e98e6a43a266fc64b19bd42f61d290bca5ff1aec97f51738dfe45ca32fc3010cbd3e660298f9890eb177443a91a8a25f01e489754a5a15e022a9e3c6b7278d52862c690ef1e4152761888235055944ee35b913aa93315143da5497875608d41a654918b964fa48be54818a3e4832a3fc2351db151d603a81410a36059a986c7b50fda130c89f833f07aa4c3477d51bb86660cc437191bb0b5a211c8be9481270151b6a368d290c723172a36c62f0c663182439c873232151a60a391cca8c3051c1bc545f82720de2a2dc14126ee1abc85b54598d4e1aa407e5431a91e00ac0858175096a50c2065c0cb012d515e2d783ed0b95500ea018bbb0a9e2f32a2ad44915d951461b9829b0b9a513e35686a506ed513628b91cca3e71b1c8f945ed8bda1ac2a23c4a70989510e2b1859ea8831b8c2fc53b9a91e4ee2a1fc13f02d14ee62ae8edb277200aa66fc5b104621732658d3ff1962337aa1cc5b127e150de25983d2a86304ec07e5429865e497aa12c175283b042c80a5311a4164c42a0dc56b1e3d504691281c923694c8e9918ae4a8130924a03c20124bd4bee97d8aeaa21b0c9c88654038a8615145db50af875242ba9fdc3ed095e1352943c6e1250d4fe638c81aca7eb4fd4645854b18614fd62a4854f18954fc632185cca7d7075c1ca53e194e2152453b4317815e0c5a21dc3c10c42177421d53db809a172a831c02520c54f560708130a79f188415a53a18d5e0d3a41fc6bf23321afc9d0883e91af02c446b52678d76499a8f9d20b23e53b1e7639118a79b09b492f53c989ca44ba8ccc32723314f065a68567169d31fe15f93c118fd4ee69ae811307524ed60ba80fd02aa069a9d7c6e327021ac29d6c62108754eae57493a7870a27ca646d4b915cd1bce3798c8ca74b0de407b86b0a7431b94943539b8b9a1ab41a653918b9a1ab42d785b106a60444015538986560cb4015538186624e029c3c1d502d14e0e09c8162a7030ccc0155379832e06640b54cb18ad632c29b8d18306a60cac015536b96aa195c5a95335a66a2bca9b4d32915d94be697c8af8a6c7277c2b389e0a6bb157476d802b02261342857c559215d478e90e85810af607548f15355827a058a9a6c14106e54cfe08c8354a1771abc1ba4149829242ea99ccbf70ace300a713ce2705320a541418e1aa65f03bc07886b0a09f157c827532d91c6221c30488d2a6570e144ff5329a672300a2d4c5670b514c562a29308a6231b2466452fda5e652fc57b52f3a97a4ca296dc3290699311662293cea5a3005c011805900be100c21a4c5b873e316a957cbd50a0a2f9293fc4a70a86230a93dd10702c549be79d88fea497464499686f0a47f1b1c3658cd28c530abc3145201a83a2bca8f9c6cf198d18a621b8628a34302c41dd51759582088c59d511f844608844e1511d8d523d3a24fc48b093d446e2d28622a22b150c2a78b5ea137106428984349f8348f45794f8b8dc617d27b8c6fd0dfe328a63ecc7d0a8a30ba7add0f10699242e253890a9cd3194c88f9190970f2e1c6114ce19592088c5a04c35875205cca2148c39186213a5c3c6d10da62e1a24ac6db09292aae246808a950f1b442b884a922361caa46bc0b30b09149e36f8494864b0c943a144958e6a149a241cf8b122d0afe25384a918e1030e2ff8651057d023e24a84830175022e045808f01862fea428c55d09a11e268d08eee8187030c045808f1811030e061808b011e1e24045808f150e235c7ac88d70186022c04783a9155603a49cf86e50d6a))))) (q (q (q (ReplayFast.packedGroup 6 0x12f4359850928a91ace69886bd0d661b0c60a88f5183e2bdc1a186371453168c8a54a278d822f2c4e786bd17be28762848be8939f14040f581e71dce2734441491b8932246a4d9c6311ea924b696091b4887736946d68da11b3e10ec6d3491b82fa127413a80750912352401880690ea21dc448d892d114f140435e86c10176229c8fa8900925b06bc0e393d51b21246e03a850129ed23de97180bb03a2546a478c69d0d42072c0e384f8914f27347f4417d8a02229c30e86ef02f9187634e86a1082a11c427a417d8c3a01d428088a7139a03fc35f86bd0d821b0c0be8c95166e04144d992e302c604fc478417d8c3a01d428088a7139a03fc34e86a102fa23dc496841909f2058c0e586bd01764b8c24e891a925b140447b84150832273409f84f3125923de4e680ff0d3e1a7435e86a109f613d409f847111e24c7ca77891a82fb140445389cd0c3a23dc0be49cd8d3a1a8402d805f09f505f6280869d0d4205f423e89cd09f204fc496c9cf29da24b24e7c69d0a021a8427c813f01fe1c7438f86bd139e17fc05d80db01a212740d689b6939f1a7428086a109f204fc07f871d0e3e1af480489b4939b05f403a80ff125f13cc0b3491b923624b635e86c10d8624b42ff8ca5020a2d02496c6bd0d821b0c64d8105167505f607f869d0d4213ec27a813b027e11c44788fe50d421a7435e80bb29de03440bc817d123726d42ff89b691e34b8c47848f7914e1404350869d083213ec09f861d00ea1a7c8ee80ff1fca05aa478c71d0e3e3f0c0d648a78d7a458230ec6bf0d7a187444588a71452288c284860b1442126451348a7914e1af45f448a78d7e1424308860f1966126465e488b8d7a1b044538c708c3b140444588f1143a142430e888b0d7e1af436188f7020a2cd44e6891b0c02273a47bc6bf1256182c300892f123624b230ec0ff0d3a1a8430e84fb00b61afc35e88f7147a126451a8a328c3b1c7435f8713191e07ac2cf84f30c39323e51984191469287647886bd140123de07f871d0d3a1c7c350841909f6287427a48f18a0223dc478491b8d3a1a7c20c85f30d4213d423f84fb03aa12748cf48f79116180c307860d01fe1c7435f869d0e3e1af436186a111ee246c51e8b350832041427d84f5136e287609f8471201123de07f86bf0d7a1b043618489093a123c96888f7167604144da80bb0d3a1a8409f81e30c3a13ea47bc69d0d42106427d813f017523c647888f58d7a1afc60648f18a02222c28486090c2223c420c88f491e31a8434e850109ea13ec0ea86bf11e211c48cf48f58d7e1af43608cf7093228f2478c49d093633e2445c6bf0d3e1a7435e86c10d42222c47b8c9511ea18243088c8f11e2551464948f78d3e1a7435e86c10d42180c307860d193623dcaa38ca491171afc34f869d0d7a1b04350888b142e287c3058601143a2864aa3c4192a8b13ec2f984f503aa11fca7648f18d7e1b0420c8c8e914f1afc3608c690c1e284a441c6c10d8623c44418105114d550e371837c9f5b437c7d691d09a271b5c68955418ca219ca044c08905d9470e18191c2aa7f1b041d79048aa7b4304929553b8086026aa9cc64b0486473aa9bc2392a6b192c2e655338ab60fec26753eb83a24faaa98c0290042006c1d494b4aa5f12b4372814109f554b62b391ca9e8f1b2c2b28f46820f1b440838f20aa571294368872f0ad6140c08355298a3e135aa6dc7210e4a0ba2065c55d29b500f601e80caa12312b484843df8a86129c2d283dd23ee10e41ef5527a2ba1554285804b099d54962549152aa47194c312552188fe1992a8fc6490ba554762ae84d49e9317fc32a86cf1e9154661ae9518aa371c7c38e81a6aa330bf412f4fa784be3e9c91050bb8d4e42ea76ec5db05fa3b728b0c6ef17d123be23488ee87c300d41df844b07c202fc0314ea38dfe18bc751882b0c4645843428fae9d4721ec42486830e593a467518295051e0a0c7484ea3aa3209dc1438ea2aa333a5c13d8e929dd7099c152472b8ace3b8c3fd8eeb0e55343e2ad84d683071ae42a8882c82fb05f46c981871a9d05f60c1817d1aa121d67208e391c8611a40f983bd10e92926013814a948b0ef40fb846910e928f651e9519147e29242ff8a44948728fc4e982231385087610e821f166d28f66878a43147a181451c4a438c02182c5214d0f8c12183c3088d0eaa33546468b86071a215466301860d1a4554560199514aa2f0a5c7ef529d8a8a4a72a8ac28900c5544e1e084610811544607b814aaa1f010412782492a1b192c2e5550b86fe2bb2a84c1d51e19541e7d582d304255416104826a99ef33dc64785091a21540e23a83c9083d54062ec91ab0f3a1f2430a54ffa0d21024a7ec00d0026094aa7dc46b0b19178e30085e2a9f32d1c1c08ae4a9ef03fc0b554f5828205a2a79c12106a953c620b9038a18b159486254ef89ea13ec0ea94ed893a02eaa75c04d04a153a638a85cca9cf4e24015810d069d539611e85ad069a1c8c2e654e3894a141493b84c2a9c30c9ca03d407279944f635b913d0d121a1c98954df8242148c2695141a2823c82a46c3ad02325232886c6c322191d26879835d0e912b0e3028ac2a9b73b6c26754bd8e4a1342819c82310f539a611e903c8e9349947d689168c371e9c15241c38b4e194c36383830e92186c86f947b038639a433a88411086) (ReplayFast.packedGroup 6 0x11ac6dc846d2032361c0e0881106020bfc6d98daf03923fe2021c0430255008e01182dd05a636c418882bb0cf623bc6e182fb05660b4c351871f07c1008e16e82d31b62021c351871f06220c4c15d80a100460acc1f0d54910c10ace6da867b1b8636fc34f869d1b6e17cc1de910912321f441368f9703e20aca011c6bf0d82011c22c80950806122401192e2810f0c4404380c5017e36747e68d50830f012c095408780a21a7c34e83110cd619ec47781871b3a368c6d68fcd05a200d46a88e931b420bec0438da9091e109c78485f31b4e44dc225843a810f19ec6d682fb1aa2368c280867b1b5a1afc36082bb091e122478492d11ffa369c0d784650896021a0c3c8ef0cf61a7c34e83110c8e0aec1f085f50be601742378ffd084e115c6da8fcd0402415c6af80490106061c6bd4457835e014401a879905a60b746d88dc305f6115c6dc906700c91e6601a80610f320804911905700924d523ccc1af00ba1c7c15d8dbb05d6354ca82806501060d5c3a8817f0ee2365409e901b1b0e36f4270813287c3014418883e100ba44dc1369139005207c46d8867b1b860bec03d82bb091e12247848ffd1b7206bc31084650f310f86477867b062224641f08021002e415a1f0c67b062223bc48c82d11f9a3a4c02882bb0cd6123c24484411ffa06bc1f08deb1c1635ac6fd8dcf006a112c23291d887c31af448d8ded1ba235bc6fe828507c2112c4fd86011421246e48d89fb050a371c6aa8dc51b960bec1df844b2759246e02885d91aaa37146e5903505f6419a48cc6bf0d8236fc6e18daf1b6a17641428a391432123c1ee8a0c91df19ec35f869f0d3a1b0c188848f084217cc48d826d123236fc6e18db71b5e0bfc14288ee92371afc360801b202d00ee48d80eb0d860c4434e86a30d7a0c4c97e810b06ee289c48d80eb007601840b4802506221a74351891b01d61b0c35e92fd06f209b434f867b084e17ca67bcf2f18731d5c0344a278392289624c81ee923700ec03086a30d42246c09b80fd038a058248dc01f11eb12247fe488b8272059a3a1c6bd0d821b0c3a1888b0a06141c58b488b8e861af4361919311e91d0e35f86bd0e8623d42828cfb044228da3a1c6bf0d7a1b042818507144d184e34e86a30d7a1b0c73c403b86220c4c01d861283e7138c26f8d8e80771b0c35f922d003e009434f869d0d4219ec214842f0932122424784330be602ec13681af026e13ec01d8deb1b12378c6da8de71b8e37242718279144900ee34e86a109f61a7c2f986c30d7e48b406f86bd0d8200ec6df8d871b7636dc6e484e319ee222c1ee8c3880771a7c34e85f30076246c4978e0b1b2237cc6e7835700a604bc1de81f30bba3cbc46a8742923716fc48d8dc99b9217642ed8df49b9337442eb8dc892371afc35e86c1147233dc13c8dcc8c270c4400c86c30d7e48b406f8027004a1b043358d39125e0d5c09c8d350cf635246a5954f1a6e06cc09787771f1220a424c848f080635042df861304da34ec2ec82792355184e6a486bf0d3e1a7436085d50be6184c21384191a8a4d9498d891aaa9f24bc09c801f0d3a1a8c244954da2520ddaaa5c37725f9464e2828b3090df11ac437445788ae13f2749c029003a464a73cc37925f9197617d865c9c2b39e474982991c2939e6146828f1c4139be7378e78aa933ccc0e78392aa8f079c2cf55458a921534492551f938a4a944fc551b8aa2154c61548998c662262a7bc4210b954e4e9c982aaa9df0fc4a8f54ed820a1312889c54b22254c36252930ca7ef129428284c2a7e70fd40fc53ed87ea51da9eac5550a3a42c29d3c633227d316621c863318b214d29c9c2350639468e35b91a2a6ef1aa435685f2a63f099c15552c198d221da935c52d1ea548a62548536a3eb1aa491451df8c321f243ce51dd9c6e16fc720519f84ce17e4356837490d721ac802d00521e94236324908ca2c319242e5514b846a4cfa804c64721a53fa6087813b0a22059a7e1c55b07f6477c8504f558dfe18cc2a9882c9b4b25ec4bf926512ed367e39c86df077526c69fb9194933f267c2a489b0932f15342a489969a634fb49f94cb38c9610049354c9385d6033c04a4c8f875608d41724c6987461534416417d8a0e05f259ac51b215928761ee9194939f085415649cd84aa0a8a48cc04d049d240610094aa91ef4e9c5f4488387022d2a018c0ff0a0200c40be89cf1106240447b88f10d7a1b0c97e81ef0282034c0b348f78d3a1af436186a103d24bf40a0937709f611ec47b4901939e00c435e84bf8d8612fc50e93689107273c28086bd0d4227344418919120128d620a84fa939f273c0be4a27992a088450f492f8d7a1b0c97e417d8a0203fc0b580310a0203fc35e86c302ca05f425f814125f912fe35e86c10d86284c6388385161905f625f817d085e37aa48dc6bf0d821b0c5098c6904422c3247ac6bf0d821b0c6418a1504422c42359c343068a4e4c3da40318a0203fc03a803102d51876803806881a3034422c8ffa897b10846f5403181fe1af436086c3144e51d49a0807502fa12f40188d48897b01d40be8d490a0205f448d89cf144e12f425f827500d21d443e78deb0c3a37cc06d84a11cfe11546fd44bd897a03fc513850100ea24ba25ec0ff144e51d428089cf123605f434e86bd0d821b0c35084f508324d0435e86c3097e)) (q (ReplayFast.packedGroup 6 0x1dd412d47738faa1f5c7978f890262003c12d425980b21dca053ce4911ea137c72381551c6a06dc7c8879506ae014405e80a71c7e0dac71c82810f96204400582588f9702cc05880af0f95029e0db87c10f2a0d5c02880bd014e23bc06e8e3c814f029c1da48f58f2a1f3c06d806102d6101c1de842d1c8123be0da82f31021229e14c8409200e3f7a3edc07b05f21f4a3cac05b0f2a1f6c0b5813d1fca39342358885a0ba39223edc45f028204f42138e4308ce1654724479582ae1e523e5c2f11fea38f23ccc4730b291e560a9879501ae05aa3cac13d00b6117c05d476d878e443a3b2c05d1a9a54540318e37005a080401a802b078e39023afc4090e87176c725465d82aa391a309ce3b1c6e38f417182bd051626fa2f1cf1d272915ce2338e851c9112fe807842f1c81127e0af8e4688af054c718444b853201a21c5ce4b0cde10ec2ee84690866391c3778619104a1f3c7c8838a887709fc725438b8812004c8d442538852390a0fbc66f0bb209fc17881f1001600140fb8e3b05720aec1c8830b1c661ebc3aa80631c1a3a14724846b037a0bc402a82531f0607c40fb82bb1c760e2c1c8838d27f9100e3a8951687c31e6c71843bf8fae1d64884800700c50c4e3d8830c85bb035c15642d38e460d3215ac6470622323a159c51b22c50a365fd850917a1056e0ad8270844b168c2f141df97b630142848c2282fb0e9caa4415ba3f20ab2041cbd912fa041457b4065a70242da01dc6e509f1008e34e86a30622008c032892f01060de402d803b1a6e071c47a408380ca008c01d8d37062224bc34e86a30626017424490192a99019635e86c306224bf4041803b0d7a1b0c188843302b6054c0328d7302fa36a20adc43301061a74351816506ee01640e488f48107016401d869d0d461af436186a1062205640a7815d093236a497e837906ee056c6ce808309f213ec20a81d71ff905fe1de910882b701040ef403b82b600ec011869f0d3a0c4433d84270be644dc2198d491a96350c69c85d7051e27ea0adc03b00ba076435f869f0d3a1a8c35e86c30d420c440bf867b085e056c0b2803f03be10a424c84fb0be609c41bb902b26d24be41128e011bce36ec6ff85bf1955089635e86c326d2020c2c48dbc82b701740ad417f83b205fc0b4419d88fa06720efc6bf0d860804127419da95617bc014841e82fb05f49b4415b8d7a1b0c188815a807700ec0bfc31100b61af4361815b82b64bf20bec6bd0d8200c40be81098a062f62032c05b0e3a1c4c2cf848b03aa3ff2021c4e3026500ee188861280471b0c360803b00ca042402182d300461af4188831305764bf4146817f02aa40640e38141056605ec0cb81eb0106375c6be8d9903ea089481d87650f2905fe36186bd25fa1a74351871f06ee072481781c9032e40b2021c19d00850426032806100761af436086c306224bf4084804302c2016c0adc13d11e9042618886c30d7a4bf41ab8023051a0194169803300c20aec0bd815b021205840cc817f1b26361467b8f9282ff0a34019817f1b0606c40ef417f8366077a084c28d0066054403487510ea63e443b6879302fe35dc112800f021105fe1ab828d006607d47c282251aea35cc1b5904b1af1056e03282d300c21a8c9bc8f3281071af43a184be80cb191c38f8023042a0bac01d86c10d860c4418982bb00ca056c15a812b002e012c1df80bf0ebe020c81a875107c20e44201817f1b560b746d144039b2e0b746cd43e1817e01dc028867b07c2112c16e8dfb1b56382c6f0846d02fe0c040da80bb1b3620440e8846b1c0d0b7635f82dc87c301dc6ef8ded1b4606d4180817f1022365c235901b1bd10efe35f8d5f1ad60b7614885bf13f10ad6019871d0e3e05ec0d480831aa235ac1488391209635720adc15b029a0b740e482b502f607ac0418d650e86122445342b58d821b0c095801705690b7634e86a30d7a1b0caa542b583920b72159c48b03dd0196323871f00460854175805100760c4c15d80651a9a19ec03b80bf010640d46c0817b0ea20acc6b989071afe11ac15a8d71037a204418082ff1af235d40e4805d05bb127c0f742b58932475a159c17b00ee05fc6b883911af206d4180881108d641d46bf406580460c4418980610d3a1a8c35e86c325fa0d141468489110a02ec09e954d02c1008e188802305660b4474986bf0d820194026848f0805021e05f875e80cb008c043831100ca0ad433d8d6f08d611a46b491e520b90ad603280a30622021c159802305a23a4c15d875f010611240bd84450cf6241c15a8dfd08d637e215ac465089637b2032c31100460acc1688e93010e019415a93051ac50ad633d8d6f05a21a7c6b58d570d3a188415a88611ac217cc2eb891111e90ad66b781c50392072c6a78d5d1ad21ca42988cee80cb0aec05f875f0622008c15982d11d26014422482b51aae357c33d807b006a35ac6b78f0905f6358c1df80650ea21f3c4089109035e21846b042b588920c4401182b305a23a4c0438313057619ac22282dd0896374c33d8ded0c420bec017807700a20194041875102f61e7c3e587db1022241c15a865d1bd2004c2b9843c85bb00bc03b80511baa19ec6fe82fb00ca020c3a8817b102206bc51242b38046021c02883130576354c03b80bf005e01943af80830ea205ec33d88ef120e370c6da8dbd0896) (q (ReplayFast.packedGroup 6 0x100c71f8e490eae1d543c782091c6a03140f087610b0e16247188e47039a38cc03c82270cf63934148846b0fa5089e05c80b10942109c21684491c8639048ee87cc8413071c069814281cf039c064c0c9018e38d40218e0c83ef057c3b883b700c606bc0e981cf0f2638c48888e43061a04c47268227222d039e0fb87af0eaa100c0738e0c83ef0c0c1db806303ee08243bb8e43055a080488b8e4b0bd639323bbc2091c1a100c3aa805102be1dc41db81af0f2638fc179877723f2392c2ea87991c92119c3e9800d114d1dde18182ad00c508260af8771076e018c0fb8043053a38d47258e370bd639343bb8e3b04123bb472187931c7e3f4415d82b88f2706bc0e981cf03ae38c488891e71c91057e1db806303ee1d443d5882508063834021829f053a38d471e8e3702be1e9c71d877785de0af43d6415f83ee018c725829d0baa10cc2178e4723ba057a2f5c2f50f25100e725806303ee100c71e829b08af411471b4403818e545a1dbc06301ce383422b829b1c7a392c06383b70805115e0738e0d03ee38dc01980690ea20ede07383570ee2050c71a876110dd050e0e381c5102238c2073c07500c7039c0318e0d027a17aa031c14301ce071c71a80c500a2075472481d31c7e07dc0d780b100c61d443ac87550f3e1ec41db826b2a0a07c41008e3b1c6e417c3ed90a51c7a11ac15d831b0cf639321dbc13d01cd050e07380b51a9a00cc01a8e371c820804136826b0dc60da40a1876c841b3cbc3ab8fde81cf08347188e0d01ce1d8471840e79c6a072471f81cb1c92071471981f70f8e09b413584570baa0d5c7268f9308d60c043bb80e71076031c1db47c79c6a07240e2820b04120e6a2f5c26b2a0a082c10681d3039a0e6a0fbc5eb0f8e3ad40fb47c78f8e21be09e8e308f8f17ac096820c83ef07dc71b45eb9c960a647064457a956390c2f584568f3307540e58e310cbf1d8471a45eb84d604f471885eb09ca39240e58e35041a1d822f5c51b13e5115e13694ab1c8609ac1ab85d5035e391c09e8e3109c604cc3bc8f2f0fb21d5c2059221000e3904034842f1c190ede32f8e3c86271394206430d84ea0c340e483131c690c3613a81af1c7e0c0422b8043053e38d47258e3d0cde03241af830d0f5e1eac7ce87c11f260edc71987290f8d115e7068e3f06021d8471a81c5039638cc724846b08ae00cc71b829b01ce031c71e4457838a444413a8cf720990c4e0e781d71c66392403c83131c1a0a442f584570f310c4e235829f1c9638f417a866f01920c4c8d245eb83ae392423581cf1c6601e488881af1c1a031414893c90bd6390a148c2911c9520467c98e328f8f07447244799840238da3c9c66f06191d860ec861d825a0582073c0e700f206bc1af8f98852302e405880b51c1a028418082f51c7e38f489381d3039e075c71a8e312222392430e8e3700660a4403187510ee2216c8f484e11c861d4e2138e468c3b0ee491145eb80f244bc3b084e1006a391c2f1c4231c8112fe2eb861d0819115e0e481d71c6a21bc7244227841238ec1008e370042115c2f782270bc6390a22bc4d90052115c72184e509c6392472381d70f31127e2f7845788fa107a22ac4551c7602ac05080dd1ff22184239846d1c86393472285d70782055c4538e0c82af0a7ca8281570419115617782fb1c7a393406e84731ff10836021901e82af0a7c2178e4b06e2055c136820d008238dc8ee81f9051e27e2106c29f04da0dc402e8429027a04e412c802b08e616cc2f941579c9608341008e3723ba173c0ab828f1c8e1be43778a3e8857036480c42a182aa38d20fbc28f1c95054e1e084088087010c0a940d386be38c2021c0d3085e39042148e43097e38fc02c845706be010a0a9c4331c8d010e0df84e300861de43ec8ead1109034e0fb815304ea38e472580d300b210bc72084730852390c1de91271c7e417480c8e491c62119c1b18edc83ef10bc7258e391c9a176417f815304ea10ac2198e470bd60a8471e86ef0c3220947c8951904b611540fb8e3e8857392c71c85d902a609d43378e3d054238dc8ee91ab0f3a1f2424f815f8dde185a0a9ce39085639343a98e3d1c96176417f815f02a6391c71882830dde0d8412f879d0f9210bc2ec8e410c32185c33591dd06320b442148e3b148a390a3a9ce4b0bb20bfc13f866f02be391c0a98e310dde0d848ef825e8bd738dc8ee9500885738e42f58e3d0ea610ac72147539c9609fc0af8e4705e2176c2178e4102a638c427183611f4d17ae069903e897f392c069875302be391c0a98e31039201642f586ef0176390c22f84e320ba10bc25f8e4924661f540e08f2f00860d5c75a827123ba07e478b8cbe8ea70724069805904ea0a7c71e8e4b0bd602ec721847300b239342eb866f20ba10cc2368e491c8e391437784df1cfe4e3c30c45eb80b2034c0e4900c885711f40698059224e38fc05d901905fa06bc0e581c51c6239241b1911108561f1c3bb442b8bd610ac7234455819238d413d80a1017a016412f835d06c238fc71891271fc211bc726838b1c8504d62c28e48801700240058134888306cc0da8e3106d638fa113c2270787035c706422783ea08542f78e431c96175405e80b300660a4403190610ea6391406e87931c7a0af411391dd0786115422047cb8bae392a3bad5171c95004600880130262) (ReplayFast.packedGroup 6 0x18c71c85dd04c103d602a8e4300a238c406f801f001e02f405d847108da392482d8e4480c7015472180511c62037c00f8025001e018c07a80bd019238f47fc8fbb201609cc2368e4d1c920d5c7228e4b0bae416a07ac07900a238c40dc80ab00a605b403180f5015a3cbc02a8e4301be0094007827306ae3ed470984d909c6392472384710b2903d602a8e4300a2007c012800f08be119c724827301760ccc07e84b511ad018e0b6805100aa018c0b680f500a238c40dc80551c86037c00f800f08e6392c05d81bb01ae1d443b8820881eb015402882f700c503ce0288e3100f206e406f80ab1f31018ea2c93770be61aac07e405580a238c402980631a9a03d40798e39026a38cc0dc80ab00f2054c3b1877b0be217a406f80270032007c012800f251205c402a8f370b0a050a0a9c01f001e02f4806413581f203ec170413180a20d8471840f380a238c41b080f280c7018c2148e0c80c704c40798357004a09d41358062826304c40518fde8263117c06f80a900a238c43a887710262136400784271c8e13847248135093615f209ac45f003e003c05d406380c638e2073c0511c6202ac06f813101ce292a07ac0f306ae0144718802504e60d8471c40f388de03cc79787570852383407a8e3d01921dd207ac00f10c103ce0288e31001e03cc0d98e3501b63ffa079c0511c62037c09740e79e5e000448740d380a2034a02ac47b08ea39242988e4480a3014402a8e45004e111a02ac1b11c9a119400f800f00a202ec05e820f1c7201540798e3300f203d405580df01ce390c09a8f3902a6392209ac1b11c9a119400f800f00a202ec05e820f1c7203cc71980ab01be06f409a40e7836239341078e390bba039a0d8c05101ee03d40138d4d0cd217542f28e4306de039e073801f001e014405d80bd041e38e40798e3301561184a7f81b11c6a010c0338e0c837b015403c815281cf01441078e39061a392a028c0e700a1054e0de80ad0efe43d2073c20f1c7203cc71982f71c9a11bc238846d1c86392472285dd0a62054c70680c51c6a055472384df01ce04ec65641539c6611b472284711c9214c42378e4d0086068c2fb80431c6a38e42378e430bba269c0ee848719b1014622f820f1c7203cc71980ab02a606f40d88e491c6a11fc23d80431c9a390c70685dd00a1054e22f80b3041e38e402a80f31c6601e405580ad0ed21f4c3bf8f891f520edc726815308ea390c2ee83c3002646a413a843b1c7a4e6418f43c388be10220a9c0f31c6601e4055845f041e38e402a80ad0efe0edc72687d31f52037c72290f51c9211ec72185dd02a50ede06f847f08f2050a1b7c4471c890c36007827f050a38f412c8e0c85f33f9c72242f7803e003c05e8fba84c30dbc130420f827203dc07a80251a9a09cc1078e4305c317a42f886b0841f353407b80f5004a09cc1068e4d0baa03cc719820f08d2037c23684711c8a39241e0900508110a463d885ea841f007c00780bb0786007c00780bb017a353407b80f5004a09cc1068e4d08d209ac13a85d501e638cc03c80ab0e82007c00780bb0362036c71a4209801e47a40988e4909b2138c2c18e470b2e18720ddc0dd01ae38f4a8b8e0c815706ec00780ab1c9a0bd471e84551c95050e72490f51c8902ae0dd80df004a082423e847f08f2390c7248e45015609cc1ab81431c6213947098f311cfd050e01281bb015609cc6a680f301ee0dc41b58e3f041e050a0fbc33301e60dac0fb40ab841211f472184791c8a0f0423f8e49037602ac06f80270032007c6a685d508121f443bd948f21ea083407d8e32844f416c7184209803e06ec01380191a9a523c1048669041b179c2f64209804e06ec06f800f01ee03ec25a8e31088e38cc72286690baa17bc721886b026907de8d690cd073506ee00f8025001e38e417f82f105ee393471e8e3b037602ec15c8ffd0f4106ee71c82ff1c9a11e4722847d1c860f0423f8e4905ee38ec17e8e3f0156037c1c88e3321ea1df47d4875e82bf2184721414385f238ea073c64f080a17da003c79d1f221f643a88409000e01a2035c2fb279d018e1428e4a80a30a04033400f80a238e4725828300c6392c0078e0d00a238e40738e3103a638fc035951881cf039c0078e0d008604b40b240e7801e10cc70640638f3a1f64725800f1c1a014471c8433085210bc7238e431c82176c91084df09c6018c724406b8bb6094a031c1d51c61003e72580511c720a1400780c51c6a071c0e281c91c6238cc71f8363028606ec79780051871003e00780511c720a140d780631c86176ca7f82fd1c7e08343c940639e6e391403e80511c720a140318e49001e01ac72380e71f1e178a073c07d00a238e43a887550ee244b471f81d3039e38c41708e3280d7014471c828500c639247ef87510eaa1dc48968e3f03a6073c7188e3309c24444730400f80a238e414280a300c639242338e43001e01aa031c0511c7206bc0ea81d71c6217ec71f400f9f221dc405580511c72039c2ea825b04be003c0318e3106c638fc0e481d71c6a392442d84e10ea5018e05c81d500c63922073c7710146014471c81af02be38fc0738e4903aa17ec718415f8392074c0e781d71c6a38c48888e4910b6118c26c95031c89039e05c806388c63cd4722405180c606bc0af877101ce38f414f829b1c9638340fb879900a2)))) (q (q (ReplayFast.packedGroup 6 0x1638b93f88007000c06d80051c62010c32f400b86520d42002c00301ba010c7068e3d001638e4016878d001e001472184f31c9213bc7238e3d0006036c71a81b70b12027a002ce3d001638e417880431c1a09f400784d9000a1d443e78f910e86096c009840a800b010c7068e3d000a002e00780030086002c72184ef0021002e00781411c7a000c05e80431c1a002c3a895151c6e0804006826a8017003c0a084d90016392402180330baa056a019c4670f9e1032005c0030086002c06d84ec801f000c05e80431c1a002c007814b0066390c01a8e3d00a238e41b5837106d238fc14987650ea21f040538357000602cc0079059088238d40f6858280a300cc7218743006a38f417880431c1a09f40198e430016003c0a58795000602f4033403581ba000a019c4270006010c008c0db02d5001e28385091795001671c827d01923f7a001c0031c86017c00340038016003c00180a9002200cc26c87950295000e0028e390e86000c17880431c1a09f406480668067004402d803508c200cc72240358006001471c82f10086383413e80c90e86018a019c00f1f3d004600180051c72010c00840058006010c70680331c860a4c002403380ba001e007900c800b017472580030192010c706800f017611cc7268291077d000e71e8e4b001e000c0028e3900ba01542378e430bae007c72640058006003c2ec85db1c9a313472140038006016c02e8e311c720014459800300863834002805d1c720a14446805b001e471448986ef1c8e0584a3a852903de3db425540058006017c02e91f50086016c007816102ce14a40f7851b1d9e12aa001c0431c1a0a640288e4d001e000c0038e38800700140288e4d008638340078ff9082e390c23684711c8a39241e091090fb21d6c001922308ad000e0218e0d078244243ec875b0dc6000c0344005801e00d471c8055226e38dc002803302bd01ae7bb826c8067010c706803320c211b4722403580a23934007800781760bfc0218e0d001e117c002806702bd00160218e0d000a001a001c0431c1a002c6a68003006a00cc7208e37244608043b6835706d2089a021c0431c9a016400780d71f75010e72580430bae094a021ce4b085210bc0218e3900d638dc13c887480d710a472184691c9601d42178e41077a10243eb8f89008638e406b8059001e0e2c71e806b1c760a0c3cb406b81760b44244831a8087028446a84291c8611a403a842f1c820ef420487d901ae015c0218e35001e44e471d82fb014611043b580c91c7a3fe489b848904da01ac66f831a814701d413840a1885201d43278059001617dc0508041040200ac2d985f30dc63dfa050c64f085217dc72184691c9601d42178e41077a10247d480d700ae010c71a8059001e38dc0fc806b02ae541405d8e3d09120324337828b111e110417a87d280d7392c03a842f23ba38dc2148e4308d239041de84090fa23e5c06b800f1c76184c0fa8ff908da1224722831b057601aa04fc0c903c101560078f9a80a7082c1b48272805b09f40648f8080230f84706400580b6031471a80c91c7a028c05080bd001e3eec430900b00a639347218e490fae175c7c488290022015472382990dde12fc30b802d000a00cc2db825b1c6e38e4100829b26b2488a02ac0c50541004626f865c800f032471e800f10c2390c05180a11c6200442728e492016017414c8e390bb60d84003825e802338c40648e3d001e218472180a3013e028402a8e49201611c402e8e39061a176c00887730811015671880c91c7a003c4308e4301460154029831300ba176c71c40558faa1f64797875b23d2000c2254053801e02f40648e3d1f76393443080bb1c8611b488483c11c890146007801f81ba3eea005c02700aa390c0298e330016117c23384611c92391421f848d1265003613a8fde8017002c724800d00aa390c0288e31003e003c82e84711c6a02ec0d980d71c1a039c26c84e30285003600f800f017a1d72005c0531c6603ec07c80551c86014471880251a9a13940058e3901a60d5c139826b041a09d4726800d019238f4911829f1c6e392c7068033097d00360298e33001a0e4471d807b00a238c40e080551c86139405580df1495034e00680511c62070402a8e4309ca014c71980ab01be034c7da807b072238ea069c0551c860bdc079400d80aa390c00f800f1c7e034c00680bd1f7603ce72687cb01e9003671f80551c86037c0288e3101a6384c3bc87d9001638e40e084e500a638cc07c80ab004a3ed4006840f0baa03cc1398e4d216e1ca4481400b8262015472181351c9a17740288e310382139405580df01ea002c7da413580a238c40e080551c86139405580df05ee292c079c02700fa0be2031d06929fa103a029c0f3026a39340318e3900a238c40dc80ab001e0bdc0298259204a3832029c1351c9a014471881b900f2015472180530156117c23c847f0ed6391472487d90782139420340f380a238c40318e3906c238f40318e3900aa390c0288e31003e003c0a98e3f01e6117c2b980bb01b638344298e3481e738f406480f282a703240318e3901e60144718801f001e117c05d80d701b638348ed8e3482871654723413580aa390c0318e390bba0144718813506c203d209ac0511c62018c71c836100aa390c23480511c6206e4055807900a61dac3ec87691f12) (q (ReplayFast.packedGroup 6 0x346267bc263054533d616a82ac99e70eac11a835499df2ccc2b88b1c99bb1b0481840c9a59a41bc0644cad86c239ea655d3450aa2153c4c749e1a91e46d24edc9e113d614244ed44ef8a7213ba4a5c64b1296337c8be4c918d521ab42fa4c8f81221934a414c4d989a31443208aba989b18fc31e8a9298732b1455d86351a292eae31f863d14dd2d96a9986ab2141292e13182a8948b0ccc80a40c58a460312233c31108cd28e631b8ea693671adc4d94467875e1c8c11c84672565039e28880e6944f129c3a64a2596a218f45a349a78a3605040b294f5134e01d401284b501de0be49e64a1b8c660f0a159c141056528362b19096938f25cc284896c88cf034423349bf8832216a4a5c94b0b9504ae013801d0255269e0a0816529ea00fc095499f96b60e0c501494ba10609142e9493399be4c8248dc229046e00aa48cc4ad21c9244e0a082f8922303f454b490f80ea273a484c5491295240e771912a91f31ae435d8ae691eb1ae435d89c691df1ab4199932091af38bc0438e6491672f4c32b8bd4914f33fc68293b11a19225660786311839223ea7c8bc68fe71fcc1a4488d996233d2442c10f023e00aa2eec63d0bb9165e06d8596831f0e840c744758d9e11d2230c5ff08c10be637082f890eb1b449c5486f8c5e548a435c5452a49089636482248f3f18dc7a442c78dfa0b1a3ccc39f0f3d19fe2a887988cbf148c32f40dd81ba19fa0d2c55b0349216e288952e88db11b486c47938a1a42d217fc6e90f2506560ca82fe90a712b4a93483f875a4e4241ec6b922e120ee38792b690230ccc9d247db8c6241ca3ecc47f23c50b3631882cc8faf18c448447d58a863d321e8c63107a11f4e37e92428fa31bf477947cd8c7a2d921e7c62f1f0d0f261e483ce8f9718c49e247c78c7a462a3e0c6b524b91eb62a8915a81871bfc06147ab8a9e496a163c6bb058d1cc635d87308f3f18fc44a479d8c62435a3ccc3a120ed1e5e00c8fa28f2b1b0c8cc47938d8e4c423c7c54b21091e3632593368f13092c127820329b503360668ffa8f03469c5fb477f9eb205e23bec0cd23d91dee0248f6886e30dc41e647798d4e489a3bbc12502262a5a2cac5a30c0214142ca47758a960f74284953c8ee7048494547719436183c648476d8a92442c16247698a4642c23b2c4a30d5623e426045938a96164a3b1c3030cf10bd62d182f50bfe4b4c106475f8c8e54fa3aec08b0c9a3c0a3abc6bf22d91d5636486010c7e3f223a9c567294116562ca8e2c8e9f3f3c0c090c48e873f24378868f23391d0639992408cbf047c32ec3f709a5188e31c86728c3b16b4a9085f28c2f1ae48434613aa223f8c26845fb87ca133a2f8c11b02d517be294816a8bdb3dac37845eb8a3e41e22f2c41925dd178e11c94ee8bbb153c84444f588321b8425684f48bb71b6c7a745d98c9a41ea2ebc3a30c761ed22cbc473224d165696985c08b1f08b414d42618d8209822bec105298d063e0828551031d15ce57a855796ae0e0460f45398a72348c32b8d288a73194c32a8d1e8a63339c61144ef9a4e34bc3288d2c89c70aa40fc8272897f18c49de4479a9ce04747ae44758b4e195c2f0446b97b604144bf4469874602042a98ef5059d0a7e182829e88cf0e9c176446387e246fa230c5a3255a40cc8bf40f38caa03ca22fc55b099d03d62a280f488af418c90c44558c0e38aa035c06b06f1112e0e783ba888f44741a6444188721e24311418990061ff4432880b0312163a21fc327107d10ee08c816a886705043a781b927025022207c843081b2084689440b9eba40f408e9012880f141c77b42f58a06019a178c2f505e1100e3568333066245f48df403b8076461c0a3912287c30e8c53b43c38d72432a04cc0cd01310f063298fd8877f0f745d543b781e24bb21c5c5550242134435784af096243c41a8436f864e443441e436988221b9425686c107ee10949c08fe924be3ddc015431ba106090c05543138756090c9b8430d81da05e217fc0ed038a05e217dc26728510be628d8fa085ef32c468642f585063852178ce15050209dc70b42c98bae139a162c5091f910a86012801904990a7e306863b0caa480c917429ba106173a148c51b25550a2e2ad8fee84f3191439b855684c31cdc873425f8c623ca212dc647046e4f2a12cd49127d2420c8be94d084a704f419792a0844f0eac9c48352841f173c2e986ad0e460d4a106c3dd23ed082e1fe91f0841316b477c41f5864e04741a841e188324b820dec68b0d0e154484341bb875e069a0dcc0490082059a0dbc02b021a4d620d9c5cd0e4640f20d8c32724bd05c620c91b882bf0eac85f4157864e525a0a9c51309ed00360068e571ca20af472a41438aca334a09accad0ad63362098ccdd195e33ca088c6a70d5e0dda07cd3610b4e4f5a07ac43921d614e2079c6370bfe168c33991790b81039e256953281bf0eac1968111217d034e1d186410102154c9a540c98c5e528a062c3ef1a1d02ae32585d081531a94353908e814f12a43c040a3886e413a050c60f1441027e282806680d31574268842d2a39019e25283dd0a9e1302031c1d70b0501564cf85510a9a322a028d4c52962322a021c3a90d82412201ac7010d7249fa019c6ad0d4a0dd2016c64b0472473a009cec70955003e0768f7a801b003475b82c51d2d003616482c11d29) (ReplayFast.packedGroup 6 0x3b226fec653117d37ee02081609bf3204c40e8fd89beb04848534df3861e02ea6f0c5411e8d375e0b5816703c6052a464c3af119137560e984fe819f0b9417580cf063d13266da834e8027004c2644dd38026498a488c013122135ce0098d729acb004c6b24d7d802635f23bdc0130ef5246e009891a910b004c442494b8026252a4f0c01313c124ce009893291df004c4774433802610ca3bbc0130eed165e009859688f3004c23c4dd180264dba1b4c01306d10e2e009838a8627004c189429b80260a6a201c0130805089e00982268637004c18d41b7802606da1dbc013076d2a5e0098a96953b004c54e403b802600ea1b7c01306dd007e009801e80cb004c0324dcb80264eba6e4c0132105371e00992888197004c0654dc5802652d26e1c01329cd096600982589b7b004ca184dbb80264b8a41fc013107d36e600993b8887f004c21f4db780264d726dac0132711023e009808e9b67004c9c04c73802631ca6d8c01321e136be009948e9b5b004ca494dab802642326d4c01322f9369e00991269b43004c8924d9b802644a26ccc0131ff9365e00990648b3b004c2ce4d9180263c1a05dc013017533be0098ee68057004c0154a5580263b6a473c0131dbd238e3618a5491bb2cfc8e848d9894a14141d948d78a0644fa469c21523a116e619083508907168c36a848280b301642dc85bd10791a26305870f07ba0624344868b22de48aa467c11921f90b0e2a783dd00ba1a24345916f23ed06262ee9252830315940c481fb1ece1fa40c082c2831306140c494d89193193404882ea917f1d2c31b91c30ce922ee10a8350916f10e467748af8a0a1d32451c7a5042a03fc005489180263d6a2c7c0130b1d221e3808efe90ff0fa422f484d84d23e2a0c6c18d1f911e9634386910e991e5625286168eeb090c325939a8cf7090c17646798c66455a2cdc3530d5e48322cac6570fb512ae35784d4862f1afc325859a859f069c48681a2816f194457940b58e025262057c3af01221934176405f8dfe474a02ec63d0ee9016e2a88d9080b34efc89f40218c7a168c7914017824e0eb49d0951c802702d40098017015e017402c93930041004e02d88e30a5a14ac009405b91464f9c00b88dd00b6234c30280af00ba016401082ab042a0c0c18e8239119e18dc48b8815108219e202dc017015e017c02e805b00b247d401080b505560c7411a88a3016e238c1c0937f115d02de24a8519095502d600b80af00ba0164443831f1c4d005e00b88d300ba017c2fb8059016a366c44340b5802e234c02e805f0bee016433d8e268043017402c82a905e2221a00bc0b70baa2134374805f00ba016405a88af2986005c99686011b920aa415588cf042a0c0c188848f047a53248df8891116e228c45d83d5073e153c43f80210f4a3d2c3f693331c5a03fca3a88be8043224424788b70c82190c1674017816a22bc02e80b70baa213402c8017110e0e141788e2711460c5c7e694e10576090c45f90bd119e236447381210c62195c45d88d707ba153c2ca4017816e02d445794c3109a017402c801700420aa4155831111221e5412894c9117621fc46485290a3612aa464c05f00ba3b1243fc509093223223cac05d00b20aa410a805b06e60ec4a61877900be1e5411e88bf119e239c31f90f710262064771885d1ede464427084df1cf902d642680b500ba01641ab8383110e0aa443f8da11b2d21fe6cc884c859f0b3c04094a510fd36663008d989b43017402d8d9d86be0d7473840b78baa02dc3344d9b8cf60aaa6ccc8cf047a0e044514d978776017402d8cad995a3aa2426c8e30e6614ac42686f49b2b18c47c64d938c5e55026c8c5051c59363e2d185ff0b8129561d28278929b1adc95a4939927229541d1894c927724ec1d08a588cb71ab435486af0cb617e26c3c4250bf136161fa85211e9e1c5438b90dc9b071b7c7ba4d818aba135a6bfc6a50d4e14848474d7d8d7e51e494444c98d824cbc264877a9af716c410085cc99df465486a911a964b431c97c4b1b963633bc5924d798f824be26bbc57110d535d603b807d1c9d355e778830c9aab1b2c3638bea9a9f18345004d4d8ca63a8a69cc3a707250db66aa899c86cb1ba43058d42869714742aa84d6853b33ec68d8d171a2a4404672426f96962fa41c189f2808310bc14e820100820d2c0a7826f1aea355a137c14f053a0804020805904de04e49ac908306c90d2e14e8201069609b21b2cd392a1d0d2e100829d085e355c6bb836d04020a742178d57008201647bf83651a9a0d2c6a7841329cd0db61b685329aeb3534193826a86db01c4244829d00b235d47bf836d04a602ea6bac201053a10bc6ba8d571aef09ac3718d709aeb0a747be4d73910a134a6b8c32706ed35be2548bcc9ad72fac5f38be317ba1954a964d6997be14145e744078d96101a6b2c2f909664b3a6b1c1eb0ab206ea6b0cb51181a0e0c4fc4d5d924225541c1897c9aaf010412785ad2a1d244635589109a9b35341a78723231935569088553185d354e2828509144135460e481ee9a9f1b8c10092090be6404c12785b3075611e26a6c2012026093c1d5834e9a970e0c5ab4d439816307c30789fe81e303c40868aad049d34e67ae87230b95348e07892189a33132478d4d0f95ca0e844b54d0998de34246688503194933e667c8cbd0ad6))) (q (ReplayFast.packedGroup 6 0x2bc40ab8a7b0c7e0e8c070430787420c1a330cbfd00ea050475a851b213e05a45e983b103b2152429d856717e116f629181211c820f943ee43078d8e03842de83070fd6016a32ec0330bcf165c603860913f1093637e86e90d6a4da48638f1e803b00a400e824c8b2f180430789fa896f407c0b0419da89e17ca050c5490a9e2822019c365006602844df865d0eee1984291848f093a165c2219039096e09a42f3819d101205a40b28a55085e0f4c44244b78cba0d94050877702fe073c330849d2072148c4058809288247d454b810f096d202e1b280a10cba1ddc330849d2072148c2cb842902d11dde0bf813d0392148c371816902ca10a4036810f152e17ca32ec0a106ca00cc4df865d091e05fc9cb813d0eee52dc13485e710122954273848a9013148c03683f708691dde209819d2a861abc32f8db28cbb0d94050817f027a197413486e30eee4ddc2f986ab0b66197c4428a9702ee24423bbc365014205fc09e865d04d2148c2098429110a059a32ec6e30bea3244355837d0cbe04e454b44e787ca0f4a25bc6ab0cba2442034c6ab0eee01a2245c6c114aa372a234c585091615ea050c0a106ca122424e8a2b0dc635c409e817e835f1014890417f891211a2097d4b910ed038637e85490ad61ad4427886510e2432477187f50fe206d4070887481430d9401984f101420d5c24c848f0912127405d81af0dd224249d49369191a4be4592858d1016203440487eb0fee3b8c8e5899301c34fdc2528e2d01c2139c274812f1e6205fa170c413096e0b82050c499014236c43078b7b190536c65098507142902869b285050a120282278c6e30832050428d8e4925d20be48e684b509e2510490e8fb904d242e40e58d6500da4d5421a8117030d330615b82e494570ee405d49098d8e24224c9c9f30c1e2f82484c6cb1982183c51541298252393244ac55b0ff31fcc26884cf07d222123f9c55b095e295444283fd09ad19b62da866c8fb31574355877709a119b635585b3110a1342278c6ab09e217ca2f4cf55016a264a2bcc6ab0bd213fa0f0c1e702d1052639087170d0101663bd84d480670d9401982670832078433691f5029201642bc87d88293391c35582670cda10640a4846880670d9424c80328cdb198420b85f688d3127405d4033908e099c3718e6500ea38f41b287f3076200cc13386b5108e01d498f82a906060c4410a808b126e3eac3fc86fd112a12fc336890912e62f3c53b8469177a19141f7855b2905242636386b50a0e38345ee466d92122f7c3368bec921324dc69890c710d1225637e8bfb17c230244ba8a790e5e4e7c96047f9983a22544bf8a830dfe11a42478bc88fe7099c3718375233e0dcc648847d027a016605d8dd11cfd00ce1b28ec50972211c13386e300ea399498f82a906220c5410a8db11c86022c90c80330a0235440b54033862224dc133805915d22bb40198af88dd7154448440598972099c35a92df0dd61fcc37e8ec7094a00cc02c8a77067e1fe2763c96f14e6041431f92be8fe712e45f5897f08d62a0c25287f30c7e1a4c8434e4384ce1b8c8cf8373082e390a762c26717f62f840198c0e9d6f075c05d4eb58a1a12b403a885b21223fa432f94f5082a10440158da104c60aaa756c60118253a561f2802a8223106437281410a360be497491cd022248742f945f183d617c23fcc63f0c2d19b625486e31cf615c435687f886e3154474a43658cda180430583651825014e131805300560f941b8843486cb0d943718267108e01d4732931f0552246c4544ea38dd2350a1b2c3650cd900ce252856b0a0e1b8c3fc86ad00660de41d8812d2a551fe636386e3288217d4202864f09ce1fe48e54e95894a0162742c51300ea53d40f38cee9c931064974857919dd390603a8e411c7e3924742802a9d2719042344e85821a45aa726c115005519b6605866d1c9939fe039931e86df1b8c1338e650d8638fc1b7466d8c2219b44fc4e7b8ae212a41ba8379076204b4083466d9cf619b2275c405025a13aa73ec5510a86269273dc84704ce1b8c03a8e65263e0aa448d8e7989360c72732c33328bd398631c80b48cdb19b460548918ad61ad44484e578c72444a336c61113f20cbc302866d180e1b8c133884700ea0de415481391236022a336cbfb0cda302a728c6eb0dde041425289150fd23b8c3fa82c92395196637e854d0d6a21a48648865105a076c0ee880f10ee472ca7d865920a919b633689749c8b0ec41578d3892730e84577466d8cda18444fc4891a1263914416466d8cda393476c823b02ae0e94361832f0dc6099c1bc879711222a5c1e694408cdb153430289390c7619b4603832f0dc6099c4238379181e01d417d813928d60aa448d8aa29273181460386eb065e1ad43718267269e211c1bc83b100ea04e4154891b1272394272ac6fd228939462a68e5119c620b2728c8771812437c6074e4980ea38fc7244e4f8dc617d472594409c9b18146034e4b882e1992724ce41027200aa723c26721013916336946a8fe7129408287f30985390e09e80ba9c83098c11582a89c7f08ec0fa4e3d9b620aa271dc9970aa226aa71cc3ab064e4d2471bc59d069938d6308862f147538ce1db93e29c631c842674e2f89662a72715c6530c450e2e28f838a8a17142c48c4e1787464f1a709c3af0122157c0d44e0d8ace) (q (ReplayFast.packedGroup 6 0x51c2499c60515e1222e317863b157d17262e48b2c901b18bc31c8c528ccb1bf437f8d208b932c0c5939421167911e65838af308722ca20cfc39f011624ea06cc141009a1b9401980d9047e08b4742807528ea146c0b483b7212a185479540d98282013437280a100661afc3748e8500ea51d428d917702d21ce478880d90c9641ec129819f03dd11be11f822d00550f2e8e793e9047e00aa164ca550eb50136050804d01af20344c4404d806616b40268327014206cc119824701ae1c8c5568dc307960976904846f0cc9035e02680330b5a06cc12382330dc6035c2e5852905920b04086888a809b013430880a115ea0e140264249a1be291c396404d814226245108033009a192c2d680a1049228840248033009a1724050847901ae14a4243849b037240640b5404d9442035c2948033231a0f9c0268db30b5a1b8c05086bf140a09744994a05a31a01342d682499426092230ec1f9085a1872492ca050aa6249251ac54f124518768e787210e2a07e42cf84210c39288601980a1239e1c8c2d6953503f21b8c35f820907ce372c6d98a131b52399407d90cd0731284e1348e4e9327053c3bc40d78142035c40689928cf7192c33d4a098b9e174c3558e309327028406b8989904a27fa466c5cf041e21362d785b10251209e3258932904b18144fd430b848a0c2c2e5480d8c22182460947af98de18443d0cd531b6111e62d685cf0dc601048dc8e4b0be9035e01985ad014211bc06b864b259253dc25087a12411035e019846f0b5a028496487af0e4612843d080db01ae393c904884d0826109c21085cf08f23f540b5446f88de11cc90447af8b5a1b8c8e785cb29ee0fe41f391b904d2092411983a508f1028624c80a0862704a4189475b910a520202cc01908022034a2b86bf0b961aac35280588a77044ca8e44f18a1a1ebc27c4315862208e48bb40a1862a00cc050864304b201d409c810b02c2078c0bf4315814200cc03a8315062208e4156439b8a12141461b43158066100c050864304b20c5403a8f3b027205fc278816702d203b40e4839a89e300cc321817f085a172c3528252862b00cc05080750c86096409c85d30b9a513c2168314892f09b41b940bd94ea0e8c4b840a1806602f40508643092e091c119830b237e0f9c1d28dc2892f17340fa830a859336a46e485ca849b05d44a540a1849a00cca39824d00661ba424780bd0eb6125c045894b021604e412284f10142190c646936927560c2c59284a5237e0f5421884c103b23d7a050c0a1059215242a586091409028629d80a10a9e182462347ef828e01aa126c0330c8609343e4c3f50a462332126c0bd049a125c278c7c909e2141c29d47c98a12141465a86091441125e05e849700651ebe0eb88fc892f100c32184968eb700cc05e86430ba617341fc830a8c2b146c51a424d8eb60f54019824d091e02f42018643092e0e9c4ca86e90d6a4be4646932324ae1bf430a86330fde1fa43f8886510563b8ca388af1070a0e84490475b806609344a58139017a190c40585ca8c2b47ac7168bdc8a7732143048a1489e331ac3048a1288af04f41dc8372849b02f401986430806125c2478937132a1ba497c932324ae18cc126430b901604e46e440bd8066190c8c683e718da02f46c8810d217902f601985ad0c8646343718c6d0582122427880bd1b760bbc499808a85df042c9c142c1884a01048dc4007800e35a205ec0330c86100c37186bf0b5a02f449984f118da097609c8379008207c69978166817b00cc278944518da190c8c683f909121b8c247866b0b6e45ec1248fd708ae07c46bd91b9084a059c09e80bb017a17541ab816b1ea2389c30a8825104e1f247c887af0eb609747ef8e191c1e386c17782c1061513c6019944509e2190c8c685ad0dc6123c20186bf0a02108c8dc82691b5204e499786e927520ddc21883b103b24be437486c726d2431c29d4909a68e0ba2466d4570b961aac2d88d7290171ab4405480d8ba617342008dc890171a944054315855a05a418a8d5090170de46bd826c8ec316c44424497a79a35ec92f4485892e121405d40b3816602e40f743659fd200aa019c365093200ca330c54f13111976319843926cd196602084348b7b15042a48c78859315242a58c2a82af0e84082861680a7141c2848c6a8067055c5fd8157181e197416486c11016055c0198eb50a4601d45f08507065e16f408d9467083a059c1fb86a70962014c5f745bd86ca19742478bbf17c2141c2b585bd119a23441ab8975127219643198c088593055c5fd82c902ae303a164c1570cc22e2c405832f0cba1b245e88be100ea0b24577876112ea041c1d894dd02da52b45f74107894a15ac2a48106859312942b585490d9242f41d280ff11b2245443c87e910ea1fd416447618ad63942083c10721da14ec07f87608cc319841b2480b82ae00cc603480987ca36da3bbd2d30b89055e3008033182e1bbc0ab46618dca094c0bf41578d8e0cbc32e80750c0200cc1ab8bfd0cc22f8c0ab8f6d15e21ddc5e986c10a46046ca33841d02ce0fdc35384b117e2014e0298e7a8eef15ac2a484a50eee20ec406858c8eef1b1c300877701c1055e30080330cba0cbc363866117c62ff435a89771a62055c5e98f5715e20e8418387778c623042183c56b0dfa3c7a0abc6c70c0219740198357060e) (ReplayFast.packedGroup 6 0xe8c53d45978b2e3582698cb950a122dca00bc127075a005c619c34f07ee0f946da4b0180ea3d6408d8523083a12c46eb4aa995522c442a78b00973f44545a44b5da6821524a2a4b2f827e0be22dfc4990b7d10ee03a843a962b046459a45bf811616fa27bc1d703a613da4d0c6e1083240424c8cb151342153c4c84b158aa2154c6194ad792aa15445a44959962a2dbc2a689588b7f16fc568c033155d299e03a81210a4605ac0b381c703dd298e5688a630c62299a568c6350c7e2e7a557c329074a3b645978329074a3b6479d8392949f12fc9cf8c0892770d54195865b082604a2310c9ed26c6472a2dfc5bf288a4b243108499132918862df92c90c42295c8db89370d6a21943f893e507ce0fe41ea94450b5a00cc37486ef268238b43b2893b15d118862df92c9288a00cc3d5803324e216fc63692c9288a0e0410a80331a5600cc37486b50dde4d04a318d248b7f00cc24786210b7e53e42a989428b7f24dc31085bf091e2abc50280330dd22b4457485310dde1ad41838a4e95a301d437084ad08323fa432f829111da3a52527c49915d918861c0862100662552310c48f0c42154c01994f88c430e04019848f07421ad46958aaf10ca1f9c41688770dd248f429894f91a62297c04080d30c4212649e091ca8fab06e412846218c42113a2dfc48f006616fc51a8b5d0faa2bec2a989468fab00cc3d5c381146916fe2df803325e916fe3d589430f562bcc24780330faa2afc2df8033091e1eac57989370f9a53e22dfc48f0f562bcc37f8aef0b7e00cc35a94f9231229423eacad115b6293c1d187d515ad1eae3d5848f00660e044ab896112ca24d4111839f0f991eae1c0848f006634c4377810516aa2d443d58b469a63297c1118b509a571bf437f8bae9a4b04141d087b502ae3d2c9c64d218aa225525aec5510a9e0e044a24a35946a2d742a98958946b15442a78956924b24942a88a3482e31b840b84c83977e154c4ba4a15932e38ec64149299252551450a4941873e0e8c4a04d1d8d961b345c04d03875e4ed2050c21501412426323831108ce4acc11c80d105d91e3648482e48c37119c18882390c361e3266ec4b11b2133663268cdc99a729fc1cf8af499972f142a9897a99231ba42b94c798dd200cc2b94c6b847a4cfa631c511095a156c43f8c47910a4a2a5afc5530a8e2d7a61bd4bd069d30ae1d18a7897171ba46b0493b8dc235f2029c93b00a60e8c4a7498d8aa2153c4c64b398d221302494c5510a9224a2597c44b1e792c9e1d189ba963f44fc1e184a5020a2b5258ac55127092afe1c08aee84771b0c1948ed9217a08ac11d810d14432a5c7194a13806603a2502c03325e51f2632187c892670fd405048ad807a06b2153d325054d22ae233878c90770fac8b042dd861e0b72406c811108e11ba375c6592371185e02280490359135637589470a9a2c421ebc6ad00d50c964068d1d0c6631520a9c14102a507f61fa832481b328240fe84ce80a70ce41cf893a809b0e847aa40339426014c026803301b20382192c51d214628240fec4af096211ba072c54b1f5e21d2070c3f500ea148c17385af095e3d02050c5cf0ba61aac2d785b10e42221426a405380a601340508033142603840728605140a2c4a072ca0516290386019804d140a014c509893300660284026805301c20e747348af481c300cc050804d00a6039455f80e1168503960508ceb0066013402980d907aa0fe41f880e515e62c7c5838505094a2c9a072c23d1075038601980a1009a014c06c94a7157e2c7c282805315e6028452c863501b22c7c2528a13251a00cc0268a2119d60bfc1ab86b501ca12340708b2e81cb2bcc2d388ab115a2a3c583854f0c2e3bec8a3913f007207f407283d706492afe11e8e3f214e043414d4a219672281611e8e3f1077429c0cfc1b3021a3722029c19f0c0a0134050803300a628145e94053833e03640298605009a02840198a0505fe2f8c28284a5107621e4a09864b047209648bb813928a230441d890df182d014e0cf86051426305c0cf86051426199406c804d00a6288428284a50c0a01d4294848d101a2afc565c54f17812afe0ab861712ee03fc0f5816a80a7067c509860501b22afc029850519692afe06c819f14260bfc3028a2106ae2afc40680e117f92afe02682ff0c0a1994510803306ae19242f1888b01c22b2c2a18cd8944318145f1419f814228841cf83a1157e067c5eb4abf809a028401980750a5229fc4bd864b03d60bbc12c419f9442028406c923f009a00cc6378c210672067c325953704b201d409c944f18022f9c1d881069443028450980d914422f5c0508abf167b14145f34abf8142123459e8abf16f7153c5e24b3d81421234594cb0318312afe59480a119d648fc5f38c19094a169c55f4b298142304a593c54f274d2b2e2528505157e44fc2d092c6944302845eb80a101b231bc509804d00662884675923f19a6342c6928d2b094a15242d38abf159618cc2f18c62957f1ad49d94a21809a028406c8c6f247e00cc1ab807514422afc3168a8f04b204e459395370762513a593cb031996041c6814b038c662f1255fcbe701c23002510c04d014200cc32483f127d223bc12c916102721aac3528377076231cc0e780fd021625ec5f392051801284e02680a100662816371826728ca3ef48dc4989865e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2ebc5cb8b830a0e2242029c03300a62e245cd8b6b22d22e42029c0330c2218141fa865328f6188409a94b30e42148c06c403980d20a9c00a9487056a2a3c35a805300722964583894f08f220da01cc3f50d7e00e428684ad015228241038e0c807301a46758033007201a401981fd13d100e61c089ae802b0ad449b8bb30c0a01a41538157002a0af45784015856a01a45478bb302ae00cc5678af912862b9c5798033291646dc30286b5109e3b8c86f881d0ca641f4a3d835906be2ba435a88650fe2213c3fa84a500b64fdc2ba91211df600e40808057077a10242d5801482af0e0403482a709c60af41f98bb30c0a0ad454780331a56258c5d2815717510af6299856882af1ad4424874b0c0a00cc32986770dde1ad44278ee328f6158c40e85130dd24d04692815709461a549b6886f057a2992271c38100662ecc15a8069151e0a9c4aa80331a56138a49ac10527ed138e30280330dde2c7c5a443f3856a24dc27180690a662ecc30282b5151e0a9c019838115e646dc1f985691ae10fce1f98935128314242828b1c87e72c6458883f3161924d635a893516662c6c78f493595da0fcc57444e380d214cc5d98605054e0ad4019895b09c60e844a0893492b72bcc56c8ae315ba0fcc2b48ad489c701a42998bb30c0a0ad454782a70066256c2b48b731a62258c0198d2b00d22a3c35a88650fe234942be821507aa07e42e780d70b6201d4271495b9a562db45ba895f12d2256c1f9896496eb1ad443287f1020a2c7c9fb850916f92db65b78b7916ea0fcc5b64b1f8d6a21943f88b1f020a34941ea93f7042a07e45c04bb3806601a46484b93972615344b04b8587aa45924d7c6b517322ecc5c2941b1732141c5c243e38dc20f8a1f9c65328d50f8e20c829111da0f8c1f9802b027635924cec9af133a153464449af8a9215444d74db996e214145bf4d7d8d961b345c2493b95e20e844bb42b580664bcc15a8033054e337c11c94a7085e4aa215ac033056a4bca46cccdf04d605c22bfc16b01d605a2171c93912e90ad6034802d026d0a9e034813780661ba42b9860b01d101a609b82e3002e00cc2bf806905c60ad424782a685c70b8c502460f8a1a42ca2f3c3f5282d0b8e09b80331602123c2bf831100d204dc323803305c608dc11485e70e4a139a2f3c57f0066191c0348311091e12743c687a71ee50b8e46c82a50f4e0b8c139801b121901a62bf813700d2179c1d5860f045e090452a8dc307ca537a307c6c1006624ec1a645fb87ee012426b45e7940a01a6247806889cf29541e9d1670a4617ec44240698afe04dc273825b00d20f4c15b822904ca0cd410943d39b72295420983e527320f4a273c57f074e122424e8311026e191c3078443046e179c6d39039273229542918165021e221454b841309cd179e11b8a5502ee246c54b841307ca4e5c1e944438622179a09bc48f0886085c09b4cf58826196a4cbd22502e602ea488c0490345110e502857f026e0ebc0198911093a110a488c3110c8e00b411c88d88887110c6be48d9854a1e9c1724443891202ec019857f026e096c18883af02e6110c0e981c92732236410a891102fa0abc16a81a91c620522488c6af0d5a36bc20983d3085e10b40b445f386220ab2221c13702e615fc244825b06220ebc323803329ba0e5c6d686af0d521ab415784130be6193c22183d3085e33d448882ec84b70ebc046825a826f127409b4911842a265a2f3c647264d0ad684e85e6826f12242bf813712122442153c3110c8e0eac15a87a7046a0a9a718c64f132f1ba4074934129f23f049a98fd8922324442bf8137091e01d4a4e86ef042a00cc37480e9268253e47e090ff234d24462bf8771026d23662bf8771862245da307c01b045252ea2cec2d111fd04de019857f026e16749794177874e009c00c8dad02ee02ea2cec94b075638c225acbeb0a0a2f6a09bc4990bce12d42bf8a05075600cc19481370c9e02ec0be82af133e183c194899700661ba46b0826f10ea21dc43c882f11b23f643b841379c6e268419483ab0c8e123c04a82e905da541415b85f70176104c015859d026e05dc48894590be938de1948d9902fa470476c460f80661ba46b0860f13ed12d6502857f074e12d44a58e31848638c40868352896b15fc01983a7140a12d42f349a18482047400548e7865238dc85e44b58a36106425a89a1017512d6361865b11ce08bc1a64145866e12d40a2817701f938fe351865a9c7b106428d89a10d5e38ee09f93eb2465056e0ad82aa9c6710bc9404c7798ee2fea4cbc9970c1e551268ec6c91a39386635f8e188a77190c2ae94c907ea0164355853b1b9104d609a8567250938c6356832b065a386e6d491be9c33190ca524e0f8d6a35c47e091a70cba53e26d8c4a722a5165e04f8be28aff165c24c808a89fb13f42bf84348b2f12642cb45bfaa3626622cbcdb10f9216fc2cb849d1c1e36c2615cc2b12e9383e5338d7d806635f2706c4ad216635cc2088435272e053c8e694368b2f36c42cb94c907ea1aac01994df25e5165e01985bf0dd2165a683c6ff1ee214246834c9d993a14246804dcb964e24826d8c6e9006636c455785309b6300cc6d88aaf126d36c624789950dfa1ba42df80330d6a2abca3194551ae220b443b8fc12762159c8d34d7d81d218046b8cb5307022bc26b4c9771aa7) (ReplayFast.packedGroup 6 0x27141cf89ba81271dd497e401580d200cc0498c910126005400b801100d200cc302947306da0ad466f9537294e16841ea8da902160f8c387870715e22ff45a98bd317e21b341918509094e20f21b6c02d0116156429481eb057a0f8c08582590e2a167c2438c350b090ad6a098af084cb09941528073855201cc18e4137a6ae2b9a049c01700220e7411e820f0699005e01980690126005c20440d7a0f2519c3ec86a71b0d005e0348137002e0ad406b401780d2024c00880170029024e049836c877b3edc5774093842e184430589f90c16024c00a42cf84ca084a06bc0d7059e01a4019808b0812452c09b42cf802201a400a86e9107251fc6a1426b823615740dd42098e1e0e7463a40d786da182c01986e91ac209ac3058093802251fc615404b855e3cca00bd47f10710046008860b01ae338c06b80110c1600cc07480d70096082404980110c1601a435a8121018a485400b8bfb177e2f845f7856528f9005e025812101ae082429180930022184430582cf22d642b400b81c706e3036c0f742cf9466141c51142099eb212b400a865f29be04843b983e50e4a1322091c65310e9024e02580d70022184430580330d6a14742aa8093002a31ec08d8f5928ce07ac16740938aaa0e2c09087731476288c51680c50952282c78085711481012e02580d706da0042025c04b0246085c049404b8246035c00883710a52082402543718c1600cc5c542b58a5208260f5843a8247004406b86050c16301a06bc0d7024651cc00a412381ae048c1fa81f9041208cc52a94de81af0ad406b8123005a0dc4045801486e3048c1de82b5940a00cc09182090766035c767809282470044302812305690b4e59685491625048e15880110c22209206bc06901ae005409182d3057a00b496480330a5207ac03a83e30216096424d94af231d0b4e06b80110c0a0ad60198d708247281406bc1150562035a08ac3f527aa428c4668115095e364206bc06900660ad406b83ad0ab207ac08c81a720a6048c29492c902e254e404b910729190ad6034804b01ad09ae8a5808a802301a463c821705a601a400a82b504d60dc4291812108f201d40088a6684d70ad4034826a856b0ad400a42d385a62eca271cceb18322f14a018bf51842197460942d385a6138c276c12122b9138e03484e303d60b4c0198b150811138e034804b056a09aa167c3f702ca441c16742d38dd200cc03482d30ae50f8e03a81eb0bdd0b4e01982d30a5204642ac81eb075a069c883916b00d21022169c2b500d2138c1c5804b04d50ad6019806905621022107c6ad06560cb46d48c4882470fe430b8123041d09ae7568c0a8477143427a404b802a01a401986b5009654e496483bd151e05c411d8611056a24943da86ef05a508ee0198069002a012c1de840882e30ef410483b302e1012e019804b0dd208ec3058d60847701a423c804b8066024c034804b04d6182c11d8e7d17a108ee294860b19c600cc034804b04761ad43da87ed0fee2f4430580750dde06bc5f0404b80ea14a484d86e108320f8c80e8487293e2a5ca2692cb00961664276426b80d2024c2948ceb047609ac5eb855112f509ae35a87b50fda1fdc13543f383a605a2135c0750dde01a45f38bd7035f4fdc71680ff07aa059c21a812d035d08ee246921481270054019823b077a08241d9809302e309ac0b843b38d860fca049c069002a08ec1de87af0aea18449649539151e024c35a82d3056a1ed2169c3bd13e21fb410483bd0d8600cc374826f094a38b41ea918d03f21c8c11983b319ea370a135c26b04660b4c6bd4209848e08222bac01504760ef4271c06908f300cc204cd4b13fd0ef62d682a7189253941f38db4847700cc37483710c16358400a823b002a0dc41de860b012630245e8860b002a1bfc35a87b50fda2f845fd891501fe42f21dec60b00d20ef471a437180d20dc475143f38cb6104c6da437180d225ec0348bd7002a08ec0348015077a024c637801500d233ac0198d7d0d6a1ed46058be706e2129419083a507650ef6a3f8ab686db182c5094213856e084a15ac7010dfe28ba153c23f0411081e28d936c82af151c613409380d22654049899d2592182c50a410195d2141457340598b9e16bc17340538872469a00ac2b500d20a9c00a8649091a124496483f122c216bc029853f00b2024e4ce8605012615242a889ac812732142a6899880a70a9c00a83f122c216bc2488649056a014c2ad805980b2024ca414053854e0054a77821500d2123496482b50066014c302888b0cca2bc41c089630d6a2dcc6988d2480a708546758af5112e259c02983810d6a2e645bb85091a49014e31a8a68802b0a9c034801500a6332c308810102ae248c4c181fd0a8226120abc5450a96268c0fe89268203154c2a3854d187e07f45034053802a014c02d40d98b7e546c330405b80b6251c2a7894480b715442a98afa80af015c4cd854f1315015e2a885531859014e01987ab002900e64c6836c802b0ad40348a8f054e005401c89370c0a521c1fa80690d6a213c77187fb00a60e0457980570a1a0af448c85c880af184402b8b1b03fa27244ea85711395015ea3d8b0b164621ac59540538c0a0fd4034803300a6143415e8919171e2e545d28b6328422ea2029c6110066014c0fe89dd13be27644f38d7713d9014e019948700a6)) (q (ReplayFast.packedGroup 6 0x17c7e48321292e30aa0c2c0c304ca1e445e88be10c26057c4ba85510a0a1b3400886b50de2215c3f5818527ed10ee3f586b5094a4fdc42580ff0b71030e1c1879104ca184c0af86cd00221ba43ee86210876213442b86f10a0a09bc4b78a7317ce0dbc2a880c317c510ee1c18bd714e227c41b78bd30876030a310c0110dd21f5c42688570de21414310484d902a23723ebc3ab0b4a18c400886b517ae27c41b7823517a6194403a87d7103e21042f089470ce91f5e1f187d68fbb126430947d78b4a1bfc40a884b23a20c8477e418592ea2fbc47187fd0aa22efc4b1818529a90f8e48583e28f233d5c132c61300221ba41328381157e4d0457484a50a0a1f5c44b4265957e0e040af89430dd24bf43098555002201d43cb811f0f22139c49b8a510dd24bf424c91a70ae6151c0618a8b1ae2085413247978a3e48340b581670962079c0a5479182be184c2aa811f09ce1dd61d3890c85971bfc2d285c105961e423a7c3fb109a069466e91f08c27057c3a786cd0706184c269800700221bc442b909d0562248a269c1210a460fd426987dd19ba005a310d47f04dd184e0088613000e1bc442b92df0dfe1ba435a862104de51fc493462180221bc442a88570dfe1ad43108a4f105a0e743ba8c2a8c431bfc37486b5075651fc6b0862113e1184e0908523018a262c42b86f11da633cc533916b0162184c0a587250f2e460a4c5c8150ffa26648ca91d107aa085400b49638dfe20b47aa933a8e9f057c36680110dd20e04a2a894312c61bc442b85f30ae60e0457486cd0de2215c3fe885f101e1bfc2a6862f1f921d3c8d345f38dd24bf403a8381128651542a680110d6a17cc55f848f121253e44668f548be7205437f91d11c2e08542f98a5092ef24844bd845512ed258e5638aec921b0cd415b839902fa0c32469c0290622246c32383a71981057e0af81eb0ab2234c08c83ad034e441c294816491a70e040af86cd00222ba4107c6e925fa083c58080ff26821414252874d0a9e225e246888e8b3720ec6c8889681bf04642ac81eb075a06b429480df02c6123401e40938696024c117859a841f15640f5852902ca441c0d381a30e3212342cf81d5121a00640a5415f8d9a26741c1815f0dfe004437486b5179e2f7ca2a89f7094a04641d6834f06aa0dbc6798c6b064208545fe8a4f17f6169c8ff415f87020e0c4ce80070dfe1b3400886e90de2215c40a87eb02be2694107832b058a18d4319856d01be31ac4dd456da5fa223c2f18a5086574d0415889f0841f1bfc36686e9041e0b14318898b273d083e9a08bd1075a234c1aa415f8d9a267400380110de2215c3f583810dd21c3c0af832b011615b4137820f15d115b648a8e2d01fe0f5406f94a725f90cae366899d000e00443788857105e205419589ad131a47442b68215267e2332195c6cd133a001c00886f110ae0cac4d18be086571ba44ce815f0e1e0e74366800700221bc442b87eb10aa0e0437f86b5122a03fc4c6862112c5057e10b934081bf090c06f815f0d5a0cac6d480aa935b1fac4d2c0ff02320e04573891515d1268e5dc85dd1795267608d899d0a0241e42588ed300ea375a4cdd25328ce0f5440a87fd232a266a4cec11b0d9a004437888570ffa148c6c083d51362266e63d947313332efc5fd8be122d22fba4c6c6e90116262e55f8cf31ac10c4e12183128bcb1b842f248d9805a23624c2c2b71b89260e10a824323a22d424b4cdb50699259e43180ae92471bfc35a892113ee248c4dd4113824a044c6e44965a54a547c10f8a5092c72ba4572809f15cd1d8e3b180ae92c315549f6475594be2d3c5a48b5316a215243aa495fa6d62d6a4aecbb708722f324adc62f1605255e32886228adb18c42b6494f8c662d9a45fc6ff146a20b441fc6350c6629822b6d2a70b4a26c410a83d50c5108f632888be841f08f4325820f0ada20fa4a3c3031399251606f894a816b2d7c4ab80b512b9249e539896f17be248e31a8c689233295415b91b2909b42844268fc28627192ca2b8cdf0ba6100418941298d5e04a2466c08b126d013635d804c8be3147c2f845798d4a15e2161c509058523262838de0838718bc0e14897907636aa448c6371b1d0f161e28d18907716bc41d488b80f235d20d2c4af03491ace35d86b2906f152483f48258dfe451a3b6c5090ed906de0db824e8d071bf48a043bf8c7a0efa07cc65701f106f634181bc858b152416244418c66110212fc6ff04bd1fde0eb8d9e8fb3151462c46099ae230520e1c60903851f5e2a787d68f9b153c3e643c98dba0f223d7c39f14bd18a64648629209d1cde39b9418824f049c8f047aba54e206c34591428eeb188430b466592aa0e8c52f43e187c225ca330ca73074625ba310c5a50c41196e5ff8bd5122a2f92310c4a5297e365230bca71074625b2308c96b074629ba302c97f07462a0a2f7ca7d074625e2130c64704c10dbea3f836f155d172604990a28b7f2cf45eb45ab9e5a30021b7ced9074a3d7411583271eda0dbc6ab93fc8b33234c99f45759dc246d227ac5410a9a2692105c9610a8e2e32094c32b0252082c6da435b8a920d6a23ccb710306258221dc48d26850f8e6b78bca81270fdc1f2812900d32954a40401789ae1c941aa4015895e04a2008c015002e00441ce80330dd2024c00a801100d22b44669861106db) (q (ReplayFast.packedGroup 6 0x1cb41ac87b320524d042538aea86571444256845e8307123c04b40bd926e40a405e4171a5fa0466016861a819b4a6457540bd8dfe1b34374945526822afc31882c4812f0cac04b8383017a0ac44f740bd8022017c066832b112e060c02283ed0d9a2a3c37f80bd07061ad44278ee3109220ac411809709da05c4271842b21be0d7423a82b113f502f604b805f019a0cac44b8183008a1b0c1ce83290562046437085ad1c7a15d435840978dd2225c02f80cd0656060c02283ed151e13b437f80110d6a025c424881907061e442cc836f09fa14bc5df8a6f0fa22f2204bc611017a10e404b4119907218146b481c31b95025e30b86111072181461583dd230901160f58119075a414c0058045012e4684937452f8dfe28745f78c0f0cba301a27ecbd112ba2f6c45991a28657060c27e8897151e0044374832b19ce15cc3299343126e1bfc37486b5229a15ca195c18309fa017c06680110a160fd419544fd8dd2225c02f8f590dfe1f5ca0184fd057b14c415e8e0e89fb017c0668183112e1f5c3748517002214bc8828cd30ca64bf48d3843900ea0af427e86631d951f5e44b805f1eb2060c00894030fae14bc09b9105077a334c32983dd0fa222dc53a432b926e142c1ea832a912f126406645e98b4e195c68944018c6617a21f6c4ed2685060e200909d08020fb40c186ff00221ba435a933d042e4d0c3da8383102e51fc2cccd6113e228744f7440187da060c066805f002210042cc93430dfe1b3437486b511b212644ad8381105a2bd457892fd103e169c32885e1047201d4154c25505511f5e99e86ff0d6a0e043da8ae715ca2bbc40b8a1c87db0fb484e87d68fc751fc20447d787da1c3c0c180110dd251fc1c18d61035a27bc4fa84a7077f42f407f83be87db1f5c0c1805f019a343c1f682e30c961ba446c92fd04b208e403a802525510fb6008849907d91f5e10b85988f232f5c6058a1d17891666066805f0802132632581eb0dd24bf459a810b04b110ae5fc8c2126be305a200c6e9111e03340c1801109322afc1f6c6e9268214c48d3857307ba194c45b41838306033402f850b07aa3d64276801107ea0caa1f0c5530a8a25c2195c38129f22afc4a185531365060e066805f0a160f542aa8f5909da1b040088d0f2522060c1fa82e2851b4a5c57a418387021cdc57a805380a64612066c011030603341f683e127b23104200832b177a2f3c37f86b503161ed41c1881713ee2874158828c8657060c3748401019a0fb49ec801107c214240c5838306560a3459f8a8a880303341f693d900be060c1f08c410a021bfc35a838110921f9420081210ee642cc3928c32880331044a18ae514a202045758439089d0f8649b83e10a123d5c30b43ed8116033606681831eae0e0c0d683d38a1251fc4fb41ada8fe27c2066c183031606b49ec80cd00be0044374838125fa53e403a8fe907a62afc325825887a74bf44d98aeb07aa10e48b29335234503360d681830fba1424928805f074e140437492fd00ea3fa41e990a921662cd40b3872107ca02cc21580cd12360bb21e9c4ad0cbe0e9c48683d3005613342088290835b060c0d6914b07da14241c189f687db452c02f8f59070627c20d6c05f1eb2062c0c1404b8642012a0c5c6e928aa14249a0418380be1bfc366801103161664620879127b21f5c1f68fc90d7e1b34008839d0c22185c37883290562215c42e87eb0ffa208c2008353035a03fc08e810d0c86130c6e48c3d03051006194839d1e7a05b4a6a80bc87db1f5c0c5805f0a2204843b990b30e4a0fb420084c88faf1e449ec859918821bfc3668011119a3f223c8c599011516e67e4879129a516660c5909d0b324f6437f86cd00221ba43eb85b88fbb498457647d78d9a0044378859900be062c46c893b0a36343c42e874b00224bcc11c89091d320d044ab8af48b33062c4a285988f231ad441682c50a9e2ef22dccfc90c66223a2ccc05f03161ba42cc92fc8113366404480ba8b33529c1fc83e719be36f20c5c6ff0d9a00440c58791149e16645fd8bbf0a963f240458c2a8b331b34008859927b216e430883e1254e0b0c10a86170242002a2ccc6cd0b311e460c580110dd217cc310d47f1ac117ce3668b3f254d166600886f110ae20542cc404f80da013a0c5c011031617ca309d2510312343a2f9c6cd0dd2515455f934100ba53e20c5c05f0d9a00447ac93d9031616e637f86b50de23f2442b8963130d062e02f8f590d9a00443748d0f0de2215c42f87e3101e0e04a2a85f3234e250c57a84390b26062c3c740df83d604641d681a7220e037a22ac1eb119d06b600580ff023a04342638dc92579024e2aa851f024207ac1d681ad034e024c01e927a87ff335c2a389aa84cb04840d281291d9d06be6148507184906164a08b0d0a0e2c420afc11b074e2434442405f8dfe1b3400886e902be184c02f87dd030a04541c181af13fe09bc6ae89f10c5e15442828fc9213a2c9a0d7c05f056206120c1c977118a1bfc132818310722c9c22a8d52830b184c0af8011030a06bc979426597ae2f4c22a89f0835f1b3437483812682250c57485510a0a1bc442b88550fd61fd42948075035d0616979861303fa017a061c64907f654cc1ff87f280bf057c37f86cd00221ba4132879101862f846b0897517a21294282836f0aa2301c0c28c0b0c5e) (ReplayFast.packedGroup 6 0x60c08a8d212681045602f805d002204520c1c05f091a024c02f86ff00ba004437481150856060c5a593410d9614147e4418380ba18cc5a3411596961b2c10740e78f5e2b3a049c05300be045404940b58c5e253a049c6e925fa017c0fe805380be039c029805d01262b5c05a80459556011205ac455173d024e29f870b0e1e004435a851f0242135c1ea80930416465440b80c50169024e276848d0125039e029805d0dd2039c0c193410a86469a0c1cf5912aa154c81494f881cf014c02f805d00221ba45a586cb01ce4d042a8820f12a9039e18d89550a8e469a029c05d16a2017c246801100a61ad431886ff10922064073805d0305014e02f81a500a61b0c073805d073a08d40c58665092651fc19489a1217a239c3f18b5b13ae043471781c316a508d602e801116922d1c1df84a71699069602980e70dfe017400886e90d6a13f40d28b7f1ac22dc46dc84a506de1bc45ce88570b4e212c21d8321046a3b3c531866508f1069602980e7034906b67e48b490a0a2d2a0d2c4fd00ba00445a48b4b109a1414929418b88aa2aaa029c0e70dd24d0402f801100a61234a7c405381d21ba41ee85310932014c2b94183968e28745a440e780be0044073812129021abc2768797069e0e74374807507da3582073c05f00ba004407394f90253123402f40e781d20c6c215851f0dd21ad44d983d50a1643945a584a3234e3c042b8853081871bfc297882c80bf0174374805f01ce04a4061895916ba3b3c196859a81870d3497e8523018504a602f805d031604a41c5856c8253039c02e812906b6117a094c18b01ce017c02e80110306048427e81a504ca2e4c95381291175062e073805f00ba1ba45ae94550a9a31ec4aa40e780be0174073818b069a15b402f80e7031606b402e85750022297c31a87c116b506b61d581ac8317039c02e86ff00221ad419583d314c6062c41687b510ae205c1d691d100ba062c52f856d043e1d541b789d688bf01745a443d380ba039c195801116922d3c2848b511db242f410a898301fe1eaa195c0e70716017a0c5c08b0cc9039e02f805d0dfe004437480e7065651540c5934107a605c422f84ab8c6a297a22fcfc90eda1b241ea8d710b5a45820b8c6e925fa1bfc0b8802d0ae635c4317941e87a71ba497e805f0bc62332195c0e700ba1bfc00886e901d2515497e93410c620cac4d982c507aa1b243658d7122ca2d2a195c6e901ce4d040c592fd01d2017c02e801107a6215c378919b0d161b2c6b887cb170a2d2a073c05f00ba1bfc00886e90656039c22f945516961b2c2838fc90c6a18bc2b9817114bd117e1fd855b08be233408d904f27f63faa195c05f00ba1ba4a2a832b0a0e12aa195c0e90c62017c02e86ff0022138c4d98fc907aa1b2c1958b4a89c7017c02e801107a6215c37886cb095740a45a543d3905e20543868b51119a16948ca91d107aa0854314842a80bf01741e9805d095615b4008805d09c6017c41f87c100ba2d6a02fc01100ba017c25584e30b321bfc1d58243123e0d541ea80ff0b822dbc50d8b608b83247c1ea805d00221bfc5a38b490c661db22ccc6ff0dd2515497e94f9268218cc162876d0d920f546b891652915138e02f805d09c615d62ba909d0cc915d64a2808a89c712ac02f805d00221ba4466856d25fa53e401684e31ae2210c42c919a8adb2d3c2848b488a5f343c567804d12a913f636586e904de0dbc68e44ab8956017402f801109a61bfc35a94f90c66219442487e70e96138ca398955234e10e4227808114bd138e37492fd02e200b42b989571ae112ae02f805d28e6117e332831308572b3c1d0895480bf017402f83d3a90a50ca02fc05d0022017c1e943ad80ba00443748d61075a0dbc8cd8b9c80bf3d5c02f43ed82422a2c4d9821507aa53cc1a8872509550f4e5a78b4716a20b0c5a443ada7462dc218dc6e916024bf202fc05d0dfe004435a8b4f168e28945a88acf00be25541d089b310ca21241c283d5100620ac4eb8b4d0872446c76b8b4b22ca257a02fcb4f05862d247ac8b4b2916141c4cd405d80be0c6c02e8383056227f21a6c1210e9d017602f8c09075a293c02e831b14fa0f4c1f6897907162f542a880110d6a238c19483a51832307437e85d70706205c1a689fd042a0dbc87b8c1087db0eb4555805c87a7017c604831b075a293c366801117fe0fb45ea85490a121bc442b808b0bde0f4a1f6c05f18120eb4527805d06360e2e09080c480bb017c5e1831b075a004402e838b17aa153c1ee80450bde3b6410a83eba90e3c921c5c05f07164a0a02ec6cd00222ffc02e8f5717a90f4e28482c5114644ea1d6c05f06360e0ca3f89fc86b320543f583538b821a54262431b80be3f02113c505031102f62528836812f2ff42848bd280bf02f45578097017a0e9c02f81ad848606b408e810d06360fac4b441ad848619341a981ad0d5a53320d6c24306a6089c356926c80bf025c24680bd0dd21884008805f012e02f40c181ad07060f4c2f941ad870606b20c1c55b0ee502f604b805f0022060c1ac83ad091a24dc46286ff0d9a02f407392df03163f221d6c097091a017c7ac818306b2231437f86cd00221ba44669455058a4d021acc09706b20aec22486e9070215b21acc0970c9a017c1d381830dfe1b3400886e90d6a0e042b98abf0b4a14c46fe865310f6)))) (q (q (ReplayFast.packedGroup 6 0x495449d828d2522032472292728afb1ad42be88570de21a1c8854615a87224249e6457d8fd622d22b6c925124511ae1ce835b8e1a495494889891275039e2358af881273f2437886ff10ae2bcc3f589791f96196a01cc1c3126e011435a8039132a039c547856d0a02024c1ad8849109e208c7718007038600444d38475049115b600881c30072039c5478995126e0ab44a040e78072265402281c300224fc4a0b94390b5e0f541fc80e705fe15b44928501005601d48bb81390afe513c0598d9a8adb24dc37888570fd615b42608fc88adb2c1452b8e2d0afa25ba073c6a50d5a1aac28d81411e32269c9e686151b4245da01cc1c30a5212640738039124a01d423a816b0afe04ac0c382e68073039c00881c3008a24dc24c8a8f0dda14a435a89a7290e11d401c8849109e208c771824888eb3c448bb42498dd24be492b8475076209243968385251911d69a6945b04aa158c23a947b1825039e24c8a8f038624dc00894870ada039a4a0c6e91af1248e9a18922924f0e145284925991a14149d549238dd232349d592f924ee38b2089c6ab022654722b4c1410ad21064a90923287af1aac1eb491f864a18bc31c926518bd243632987ae80b724941c2805a9217083c01586af083613fa45fc4ad0a221b940a088fc8d1322fc1c2868891cf192c8e744cb9b5e15746db8a550056132c68148e388e619a245fc8bf14b2190458348d987aa505a467c5231ae522fe31c863b14a5130634884c11ee1071e3708dc68297071c0a548b5967220b23b9c0b302c9033e89c80ce838722d402240d9a9e61c943b9405793e20e0c5a4403981b2264449280390386015a3f1c7e3140122ee12387548bdb1b2c2f648b5a14e067e0fa819e91671c641a748a39146181c63080811591228e62b80811581225e4988a110102270a3bed0510efa058a3f1c7e3183d22366288ce508723452426c10d023a00aa422cdf923a105f60be8178907f2f1c60d843917ed02263238088907320e46178641153d20e631d8639150920de9988c5c8f8f10e43e347e3860a2a023ebc3d529bd1f2e6a78c1e8f671ecc4d48545131d1ece2a9854718850ece11583b28f5f1ad442247ab843e0efa3cbc22b14011ac63588c4a80430f740104791999a34142818ca08eab08cc3a746898d1227043208a0e8e9f372470d46cd808a2802358c5031875166e30389b489eb166c549863915910ffe27a83fe8d1318ec31c89bc8ccb322c1ee8c4a8cc3157c647422b86523b3c1154659a46218c492c46298fda2f64310d3c30989186e6328ca91a4e34bc17a8d0c84570ca4a4b822a8c230fd45044605a762306a2f9c6b71f61177e65f8c95122a33ea2e4c86510921fc440c85c50d2a168c2628c9a87c30f845e345c1998e326c2818cfe8b73171483885a31a3d166e320863b18c1166601583b701d613e22bcc0752551039e35a8fc90de2015c908885710b2039a033c6f110ae1fac40a92a721ee330c6298067192d15d630b85dd0c2115be24c8560813f3154662809f19310c3630b85050cc108ae1d28ed9217a08ac186456d8d921b1c60b452f95964f4a27ec5a30bc1138e2dc885689a318f438843ed87da2a02108c4bb04220c32264c6b714510c369fe82b9061912ee1cc81cf06190ae615c81ce89570f7496a820c89430e4c1dd81cf8726073c1cc42b185622b2431b8aba81b7036c80c42ad80ea22a41564479a2620ab20f6c1ed251e4a521e1c849078644fc40c84ba83db329c93e8ca280df01bc0f68168857b1bf445a4135826a0af222fc70117f111762088e3a88ab02c42b7443b8c6e18f4630442b99260b92207c6370c7a2f12204c52509a21c5c7a74401907230ac30886890c2d0fb61d1897c87c30f745ec43d38c7e18dc53f43c794aa17221dfc6b726250eb6058831c86df2b241d189b686b71bf4683434d8d521abc0eb8dd4865b14341f2841108690cae20983c70cb217e218dc579041d0bde17b863b0c7218dc54642f785ee2ae43208c4e85ef18f431f8a90826b04d4674856519910af609a8d00856318ec31f8d16855332c417b888d0aca3352149c6a90d5e3f1a132ceaf04f63afa11ac41b1c7d03e621c80f8841f4a1c717802a8417133c39085d0837b087c74941ad8af63b320d2c55b08b9062e0c5827b0502388a0c5ce1f05263a7a0c1c18306c20d7473b4183a1f23a920a1c2d11e7504c60a1813082e3284421c8a30826332dc68585710261050e65781430261055e06d84a08253103c311411596f631f2073c70f0802055c4c040df8b4e195c9d884df0bbd030e5e8850517c102d61f08bbb0a8e25aa049c6c90d8e327202fc1bd1f91017636585071f91014ea3a81410dca50a41318ff9076e1852022c05d16aa04a4022805d01262e7a022c05f091a017408a80b5008a030c049805300221ad41588409213a199445f8841133e194c33a8a5f060a275a022c05f00a6030c4a280448187017c24680df00ba030c073811500a61bfc37482bc8187017408a80df00a6017c0088183091a1ad405a80c3103e10ac37488d925fa15cc0b88d71047201d437685a70ca20aa42f0418380be037c2648052822b126402f40df8126017c02e811501be123451a4115822a024c37f805d0022037c27e81830cca12ac0d64183822a427402940df822a014c02f855901bd0456049805d0dd2) (q (ReplayFast.packedGroup 6 0x1bc97c406b937e01aa037c04500420acc03a9475016601bc06fc85b21223fa408f84111b4233dc015406f8042013437481df008a008415981d90c7a00cc2be913d179e2b9c111859314e22f5c1d38442809b008431e804500661ba437e804d00de037c994805d2755037e02285a10c7a1ad437e87b5102e20b4022803301be01745f190f70c2a088c5f3877114e5037e010863d008a00cc3e086b50dfa20b443b881f0d8e2f7c5fe80df17fd01be576805d15d1013635a863d0dfa20b440f804500661f042808141009a12b442d9091080a158c43483b1269a09541128eb522be0c0a026c6fd004218f40228033009a32341ee80fc809b0084022863d00661f044e386b50dfa1ed43f68817105a210417d87a5080e16d41d384430f5d008605a804500de00846fa80330dd24be44bf85a11bea2be424c8c1718423074026884112ad0086010806f1db21ba497c402180de011401986b500421684165c22b0c7a00cc17f82cb15ce2f4c2d1849917ae0f8c5e68701077e0cf451c42cb8c7a1ad42be850515d225bc2558be28043117c5ed802105f6305a037ced900dd054e1ee84c480df02d403785550d8e1bf431e804500661ba435a87c1105a1ed442785011082205c0a9925715160b2c972833d09322bd20a9c04500de168401984990dfa18f435a87b5102e3d2c3e085010aaa054c1ea84cf069612bc0af85970aee29ec33d8a7e8b2f294457987d115e9054e4d98a29182101be022863d268600cc37e86b50f6a205c40585a10b2e0cbc01987c10a02050484f806f076221a42b1815290171ba46468a1d24ad054e48f815286d30da428545978dfa1ad431e882d108212642cb87af97a6512c5eb45978dfa18f435a87b50fda00842cb44078dfa1ad42038a71004229ea203c6fd0c7a1ad43da8f4b0f4a088c203940b077d1e96573802115e1101e37e8105080e2f4a3ccc0810f311db64418ae88e8b1bf43da472d8b46205c41092d721ed1ace2b182bc8d131a241d0839f127d1a264a983a314b919ee35a86fd0cbb20b430ac8412895173e111913c8b271ad472b85930d0e3d0a255c5a30042041425545b58a120f7410689730d2a53b22d0c26722b115f61ee857c80b344f43e0822300b1163e08294e2837b0c140de44dfa55a137c8bf4577844647241df83d50d2e4eec1a5418d9d323a3c7018e63031a2472255c69109550ece19383b283cb16d40f2456d8e0a1e9200dc01b0b1d15a611594e08a5f08ac7bf44f1875619ea271c4af10fd0b866bf8d8483031c040c041078da2041a078c41905c103be07780f089832c949b440d78a46035a241c3a71c7911d637f865c88d712b4278442b8e0241021b4c36910b5101e30086b2864b16b440542cf8d6e120a109c631080d079619a82ce83874c8c5e34115866223ba055c3051d2501ce25487d880e34fac2c1406b8d8212b4372814110b6197c03584111b6501665598a9505862a8201cc03911ce004601c93f3008a00e402781c30dd2495c37f8c6d0d120164371801103f201c41ea88cd01f901c663681eb0c39016601c81f9007231b454781c3126e011400883d52686013c6468569124a15f2027cc6d1dd6099c0394039809e00e402c81130b9d01661fa804f80b2013c0388045294e045202cc04f0a0201c402280ab022a11d403a82b300b104560e186bf124a1b940a083d70b9d02ae0389416809f01c401c8045282e045432583af294e02ac02780cf0d4a39946e4411580e2505c1568045038600440389417191a00e43749257064a0cbc1d492f90d8e4644215885710aa07b44178ee30a9e51c45e04071808a00e403881152a6a1ab435583af284a084a08ad3f128721aac35694251b5101c601c8071011503f63748c8d0eda4da2038c115007201140f285010ab20fe40e181eb01fa36a46e4846b00e2249403a8a4a822b138c0228039075207942ac83f90386518c1ea801103d614a407e8dc908d6158c03882ff0de2215477190d120a6045407f84c080e314a40f5942929ea15dc0388ff889c7386401c44c789c61bc2260c6f110ae1fac26084c7026e3f220f2c3a90ab202c40f281730e8a06a2235c1eb0ab253a42cf4115988a14bc9568114809f023408b804e8427192c12c832f07f236a46e480cf042503f61d4832f02ea042c09c8ee901f910ae42a8ee310ae20bc900947105690d6e2888610861f1bc40f6885710aa0e744178ee306b500e64998038860727ec1c28af083db3f243e0845e81f312b42888d7281934cac57a403980720e9c01c81c301920044022934305fe03e4192830f124a54d42d094a707f2192c35a842b264e0abc181846b0a0a49440f68f71104a1ebc64f446b8ada11ac92a893b17ce4a44328923510dd15b637e86ff199d11ae25a8be7121a2f92187c6f110ae21544178ee308d625047e4872d1ee103e60e180391212032400888d90ad9032600881c3008a00e4197861501921bb428080f9116a0e9c32582592a6a4c9c0a39469061e514448fc415145522d61c286e924ae24844f7804d049103e600881c3008a00e4197861501920c9437680f8849321dc40f824881f32bcc57c8af115ca50a4575825501f10c9659486390c5e2f0a064c32f2686032419289410f822f6c396c57d07aa529a192c6b5064a466c42b88551dc6427c1d8891f1b4a30647aa8bc48193) (ReplayFast.packedGroup 6 0x24c24680930a520a349d5806f00661ba42db81c3044e32342aa849b036e00840f59467023617c40b283f700d2035c1b582b72a6106de33686e30b1e17ec0db8db304d20de41ba94f12881024e146803327561b2c37493690a0e1bc442a87f510ae1fac037809305ae084c646856112ce4b9c48a42d78ab6148c7bc866d09461fcc134877909d65102049c28d00664eac36586e926d2141c3788857102a0b0c16b809300410a36037820d8dc6099c732884712361682057ca8b0f4101be0378499081e0c0c36485a30b6e01bc14685170e0a00cc37484611eb202bc64681c3041a20541244461891a0082207c06f1d0a0a360378499081e4eac037828d091a01bc01986e90386089c6469467085e17c2207c06f051a0bee0f5852900ea05a409e8cee851b0bec037848d0a524eac01986e90b6e070c010840f044e08542c78c8d0aaa17ec273820125f21bf423083d506062b0c1468ccb1e491186851834b13260b9a17dc06f091a008411b822900de0bec067c55509cd01be019806f019e3d6423082c3091e033c019806f1eb2118416185b7015e146c382405380a60aca230c06f03d2033e0378461096e123c230806f096e40a42db864d074e146c4d387050166218c06782ed269a07246cb44b7806616dc16180210a221c12230c61300de11843b8806f08c2184c28d8481134e51d425b82a28ee3146c24089a722ee1d8e6d08762896f098c09586e5046e12da3b1cd9b28b5184e03784610dca008411482370a36269ca3a812b096f3c3c2cc4461a05208f60108225a122216c23d8511117e486c0e5934d008253d2037c03300de1ba49b493ab0a0e0bfc37888551dc6495c97c88750cae0c0a049d25724f24652037c093091e00cc04983110ee2001c9258857102a0bfc26e806f22ee08540c4863d091205fc6dd813d096e03fc06f4189a1ee2f040c48bd2812701bc1d78771000e0bfc01986f110ae217440a874b0126024423086370ec6085448b92a71821024e17f803309ba103c112880a80df024c3b88033091e4b7c309863d00dd024e3b892df000e0bfc01986f110ae21743f5878d0fba0e9c326809312760a3411e92548f1b103c3094771883a01d429187ab004208a411b84e70e421c943b88311093a1e340bf813d02d207240e291b08ee31eac01082150ee21e9232dcd55000e1bc495388570fd6196a0fdc1fb27ee2f72382c1410b1e06e46d99406817b02f4378456189aa061401986e927564da464686cb0de2215c3f593f70fba4be43e0856b051a0d0ca4a8af289ab24a41c284d489bf0ec485d42d78dd200cc26f82c31eda4d241d587390ac20b5c98c456187563db436185610e4d0b0e37481c326d20b0c64644df842604849a442138dd2085401993ab26d2084c92b44dd8e1e1c2c382886889b702e433441e9a8ea0acc08b805383c607a4029446198022f5c05e8be6867b1adc5e987d11796168c19e84df1096136c26e846089bf207c43b84de90d3001c263480b85fe00cc0038ae71013062457247f98e022bfa3e8cbd315862f2a2cbcfc9227a0d142b6422585fe00cc00386f110ae1fac4d18597044e4fdc1a182248b2f2f4c5ed859717ad0a8e11589a700ea1f449a68d9b05451f7696f863715ea25ec5f3893517ad0bee115934300660bec165822485f7343c928822705f51f46372822b28ea399490c4613a686008410a82ff000e184c89e40cb9012032a20ed4670a4610741fb83e5096236dc48d87af84c624623d5c64d0ab60fbc03a8523018a133c271810f0d561abc3f9891b04c60a8ca8394828f4b008410a93d900660894545863d227a1e865f2850717fd1e7603a85f08ee34a44146893b15860bea1f5c3d507d519ee0ba8398815f4a8c05745e5979a15045e745b58f6a50341df4597a32221743a5944a830b1e841c281848b1f00a497b404d809a3a9a2bec63f0f5515de13d90f28a27156c29187f881cf30145ed80e7122a2faa255c56b29ad11d60138e2e80d743dc4818812804300e4010806b177d117e60780330f8237d406143df84c6497a035ced9007200845778c8312ea24e4604838513f2011435a85a1180e2fbc23a8c0e80430114010839d00d640f4687406b80420e74022903d008a0084387803300d60bec1ef87dd2522110e28384078ad63d121efd2910066089c92886c1126e155439b828d24aa169432980cd00e715c403942278d96089a17dcae9074225ba035c021126e01141ce803305f61f74161925124aa01ac221828d2522508406642fb804224dc022803324aa4a4428980cd08720bec92886c10aaa142c39b83d5230a0a3217dc43907ba0f7c45b879d0ac6193c2f2893a81bf2ee45e494e3176d008676c80b501be011401093230b420bfc17d803312d62ef45728bb91782141c8cd88570fd624d45db8523080e2f1431b8fc90e022eea203d17706223a641118a6e81bf0bec0109323008a01d415994750166037c07f93230b4200cc5db8bbd17822eec28486c9144d0bee0109323008a00cc2d08499044b1ad45e48bc1178a1bf431b8655229903f64b58bb715ca2ee41f18105115d01be4b58bb715ca2ee42c78bc8809b0cf41df402180424f6476c8021009a01bc07e8c050a0e2faa07ec045009a01bc31e80fd08be00cc02e8bea81fb0114019863d004201bc5ef86cb19b63f22037c04d0dd2))) (q (ReplayFast.packedGroup 6 0x32a46458c31095631c2034c093093201a204fc13d03c101a6049806900ea025408f8225019d025628f85552902135c25884af07ee246c3d782c880d3024c034811f00ea033c13188a9055501a628f855509ae01d424d83f7013e01a2049c22701ba06dc08f85230f5601d40878311093a024c04a84e729b605fc09e8169032a07248d8410f844e03743d585231ea600dc21d81b7023e043c12493dd04564aec10686b709de33b44278ee305520e9c98c82af04be34a468f92ad1a590926057885b082200aa112c229149506de11381b681bb08942918075018a0fbc81484e301ba0b9a0d2d001034908f62928f16844b514c01b822700ea06dc112823d015e0cb4442423d8b6e08640db8ced0d6e0aa403a93dd045624dc4278ee301ba148c0bf813d02d207642c888a6844b00dc113822b126e16dc10c93dd036e037467686b71092206408f80750a460ab410a82510052089417383d50b710376087811f01b906de03a8523036d019e35b806714522b02113c41d0115086617b90e31899019e35b806714522cea0d8c26726fd06be1cd81ae80df1adc2da40678c7e316a01bc03700ce16dc03781018362025e1d2822b081501be080848d00ce00dc02c8097191a1ba49b485490a1200cc03780e30c7e44f41cf832f15f246441048aea81c7249c4dd4097806e3a1403380e3006e040402c803325be0acca3a851b016603fc15182670ec6123c1e989370dd2086404b81df0b461bf448783be843324dc10c87c10ada017c4bf4219826e2b9c2e78a7084274edc2f241ad82821b94a3a851b0216045c01583b7082213ea0c6cb330a922c62080c5b700ce00dc02c814100661ba45d581010496070c1618c8d0042145c0f5854f07ba059497c80ff0d8e0d6424c8e49049104060338bab0b6e00dc02c8141006602bc071893700424d0c10a8251227a14040dc40e383d200da057c33107bd01668148f5906d208f201bc059006e02bc24680e281fb27c428289f281c735547b6832700ce00cc00386f110ae21543f58ee30fea038c385863f14e229dc5398a83122a15ac252810101fe4c04274835103b204b46fd40e38066019c96f8b3f035902be01b838b00b100de0198067006e03f449286e927561b2c03792a724ad00de07e805900ce00cc1ab8275031a123417f80070de2215c40a87eb0ffa02bc5788aed114a2ba452888a1070e2b9c2d189150c7e1ef410985c3006e0f6c10c873d01c63f3c57540af85fe001c37888570fd61adc05787030c7e29c453b8a7b14e624542d184a5067e212a057c6f110ae205405790f70b860ad45e98bfd0d1e0b12057c0af04464f82109c8151fe60b4c860418d80ce099c25f85a1042a03f402c818d000e00cc92588551dc6215c40a8d55254e170c34a8c1d17fe04045f2418d80ea4c7c2498e78820300cc397856b07621d1c2f640fd80b2123c03380fd126e016401986e90b6e0f4c109824b27561b2c29180c507de138c08082e70e7605640c68507091a4da2080c0590a462254198826902024dfa109c0590a4622547bc82630ef2040609e8c7281fb31ec02c406f8b6e259202cc067006601bc02c80fd1eda12641159343004208545d586b702020c3425a86fd1e4a16fc0d5850507ba2ee20d5c96d14e22edc0d58e92835b4a9c2f7913c8203008410a85b7080244f207ec067175601bc02c8033035a040449b80212686085489e86ed03120b2c07e4189893201d473c931e820300cc03781ad00b2019c0f582130a5201d40b582ef022e037417f81ad00ea07ac294816b01fe12640c485bf020212d406f86fd067a14141ee80f317c5062617f8bab2496215c40a8189015e2b9c2ee8ae481bb01d406e421380de500a06ec6e304ce2a5c98f80dd0be906b637493ab0386089c646405980ce00cc02c8f6d1aaa001c5d58021132a1bc410a913d0aea215a02cc1ad042a019c5d5800700660164466913c80b300cc0d6821500ce1c3c02c41ad80660b0c2d082ff00ce2eac003803309ba1bc442b8815031202bc0d68809026d06b601984dd000e019c5d584c70e861c043fc83dd161d02be1a082230b2e29c202ccbab000e0164554913c80b32eac00380590de61b1c26e406f9eae01bc24c806f0b6e019c109828d004224dc5d58033035a02bc07f82d686574a3457942d78042085449b8bab0d6e02d4a4387b5077e3d2c34b85a306922bc2146c55503d6046c45685f0842701bc1d480210aaa147c2fd80cf0402115c67740af804208541a580b507d501be7ab80af00dd06de0b58167027a0dc2057c067042a2eac01988cd01164f64057913c80df019c03741ad8496067603a88a9263d027e131831d055501be045802080cf06b4246803300de4d241d5903d045e067471c810d036e06b410a8049064e1b0c294821309320bfc2db921500ce12d404f92ae84271b8c54b832a813f474440d87f11026207477185b7242a51c404f8fad02060f020dbc1ad00de0eac81e822f269201241e341ad80de4d2409083ab207a08bc10a80ff0066196c0cec10d00920c9c3618a210ad1035e20a847125d1024e1318fa480df01bc0498e4901260444037409381ae126404940d7851a1ba403792f9275600cc9b485070ad63b94439864f0762067406b8c8c833b00cc36586f110aa1fd437184a5299e17b4202812d0339035e29181ac8127) (q (ReplayFast.packedGroup 6 0x1fc4252815281eb126460f81eb18f63d6413581c311ee05b45fb92570ae203d2110d26b007600dc05184990b6e09220f0c3a9051901be0518499007649ac03780370f9501be0518037007649ac4be92bb25f207845ec82210aa2041437e926b007600dc31b82cb00dd078601b803b24d64be405181e10443126460f41e1814615542948037007649ac4be92bb0dfa18dc24681c30aa6078403790271e4d0786935803700760b2a051d26b014600dc57b40a3814649ac01d8037054600ec93592f90dfa4da413180370d6e23dc16182b510261fa4156822124ae18c483883d528ce01445ec81e1109d0b0e0458263814649ac01d803704c60a8e500926b006e0a8a131c32f007649ac97c803712fa4da42a692bb01461adc47b86d10ad6098c1568603182a1b8c92b863110e20ec496291ac84c71bf435b911f15022804306829504c6307a151c60302223052131ce930545028e935803715ee098c01d926b26d2028c01b92f90dfa495c19782c31dc61fec15a88f70dca427c12983b117ee159c790868b230210e424281c2858718c435b881323a208841a0884f0a8228c215ac32f24d600dc77187fb0e5e0ec47d991ac8547123c0e14263a4d600dc57b808b006e00ec935911f29964da44be854d0585028e935803715ee098c935803705460ad4028926b007600dc1698a01056a2f6460f92f90e72072c60a803b24d64be41a183410c6e4da401b8bf72672129c05181c307ba2a240a940a3a4d600ec2af85d901463c1448988f70af6140c6ff42d3a4d600ec156822105872a2c92b42b5807649ac9b480371eb223dc1618aa505690b0e935803b006e307c1a08a0126d24be4368856b07a2495a15ad26b007600dc60f863705690a8e935803b006e307c16192f90c6e4aec37e82a30597088450042c3807649ac9b4803712fa153460f86372576098c15ac6b7074e4be439c86fd19b220b40e188411c56495a156d26b007600dc50042a380aa020c0374287a41e24f2131d26b006e16dc01d824b04c62d044e98a5b060a087c18c8e9684c749ac01b85b700760926125911f06321f8c74b404d8c7a0132051c4a70a0210b405185a8809b0f740264225a85e2bc20e5c6370395086650190ed13e5072e30686cf0caa1cb44218675050e15da09ec6b7027906de1938d83024222ca0c4c6570e1a0e7403591031089055e1999460824b1ee448b40dda3e63c82059c12507ee5472049c6530da20af2034c6d10ae2150c15e40538d6e18dc0ca403b8076126401b80530076149c60a8c1f00d22f6461180f307ba024a029c0530075019e31f8066812712345e34053841a0622026c6b71e4a1ed41a288170fda0d4a01dc069045600dc02690e30076532c95d8bd918060c4412d820d22ee014c60a82150b4602cc1ee848f01262c22059c70d0eee043a049c5a30e1e1c1c19d8bc717d20f742818218807701a411580930dca050405794750566146c0d680b30ec645dc0dc8d230076072c47e4093809a438c034803701260c441069177042a01445ec81571a1a037467f85a30dfa17cc31e848f1895055e124831100a245dc10a81570c7a3f12097c12f10e9055e35b813d0a06170466a85a30dfa17ca049c04d21c601a41158037044a055c0498b311562343431f82230dfa1adc4248819036e03762478664812700dc034804d0456438c112815704c603740498af681bb438c1ee848f006e2f1a049c22b01ba168c56286b701261bf466a8acd0a06088c09e40938d6e21243da88190fda024c2e24263806e01a402690e3044a055c35b85b70b42085461c8ced109220640db824987ba3f120dbc6b720e21e4409e4157a1c6014206ec549158218fc0ab404d845600dc02680dd015e49ac0d692ba81bb00dc02680dd045649aca658c03041a3054611879f0ad62fa206ed26b183d0136935804c80cf088c1df404d80ce01a411585b7009a050405782b30a3606b4059876301ba1f543b840dd815e06b411594750256146c15986e522ee08dc4838598809b01a4124822b006e098c31b82a301ba2cc467f8cb90bfe129436a805119da168c02640dd84c600dc06e8ced045600dc57b85490c6e1adc43287f10b4617fc1df8037068a06da151c637006e1adc6458c711936014465481958daa19540ca409384460d140494263806e307a124c06700ea083498f83ad18e5089e0418794844b00dc5ec4219894a1b5441e410f98062f6438781e1021e38b459041e1868606de48a8be882af1adc8ba85c1027b0f0c347869122de1712033c069006e49ac1f0806681af1bf432a80e480cf00dc9358067041a01a411580d72576307c60a8c0303d204f206bd26b00d2019c10680d7006e4fd406e8ced1299037601b8c1481af00dc935843b27ea08ac0db80dd1a120acc06b8156836f1bf469741958ad60af209ecbe917b20bd45e3410f9662484c58b40dd8d6e21243da88190fda043c44880dc821f2d049758ca480cf00dc935806907c2019a049c915154d019e034819d006e08ac93594cb27ea01d42db82190d6e024c03380af28ea0acc0d680ff016633b43b189cf0b91019e9fa80670b8234244a686fd19aa34342818ca88127140428d806780ce1bf430d8cd480cf4fd435b806710921ed404988190fda33842ff80dd99364bac59d40cf98ca0f746544093a7ea1adc43283c3101e) (ReplayFast.packedGroup 6 0x38605381fd006d029e01b80a1803a14ac606405d891a32aa01bc01d24d600dc02e80330542038c02f93ab0d96029c3e4848f0142070c32088cd10d1029e01b805d24d60074150805f26d203240708c8d0a92029a070c05d006e49ac9b4801d0542017c9d5850700661b2c37888590d6a0164a3981c3126e398497d40a781c6032431d93692756141c01986cb0de24be43e0839f014d017e28d80e10866004202ec03724d6007402e8c0d0a3610cc02f840318da50e49e6405fa4d600dc02e801d181a098c9338a8101c2070c320805f29961f8c60f8ced10921d2c33b811109dd03861f892c90c921afc37281410a360f5c21985d080bb00dc935801d26d2532c5408c0d00be017420187c924ce2f6424781c30c82028457b88650fe2190c47b8503261a1d9436a8aad1829028637e92f880bf4da49ef854902dd0176935803700ba2f649338a81183e18ec9b48af7299623dc5fb85030aca094a02ed26b006e2a0418c87e3003a30341fa947300b225f40e19003010235646ad80a11d250166291947307ea19245b2855b0bf64c3c0d240518b4e1f6201bc01d00b200dc02881b117f501460288059003a2fec1168bcf000e2f7c78a8037042600cc92588570fd6190c12c813900ea1b2c9fb876501fe29140b081c503da31cca31403780ba08fc02e822d0426014402e8059045a03dc01980071e2a088401b81ec80bb016400e8bfa80b3016402e864327d2051c02c805d0c860144019805f04b2062417f80e1164644142838075045a04e49258bdb031a215c25287eb09861d9407f8a4502c207140f68c7314ad0386028805900ba017c3218259031200cc57493352875017e02c805d0c860144019805f17d6100c12c822d0a0e2f6c379924b094a215c3f587fd01ce1d94a0e8bf902da3d8a02fc05100b20174321840304b20624070821300bd062635f86e304ce16b4408405f80660384003924b00ea04e402f87c103120a34363856b29c6471c9804189880e2f2a02fc137073e082453a405d80ba0164028803324d608440ce8a83220a308431d80af0a3651d40d68c1d031203fc4bf86ff17b6077c02f42118a7e4fb40f492de833b014436386fd00ba016401980f7006e23343e082c50a0206245eb822717a5062625683f527da1e4c84792370e4a1ab4108405d80b2014401986b500ba06245918b430a0e08b4925818d0339062602e805100b203dc01982a30a9a15242a58189065650ec5868949054e2bf2151c6fd00a2016402e803701ee0bfc019822d000e492c7e480a7873a2ba419780a715d50176028805901ee0bfc019805d15062fac8828c210c76141c11686f303d90176028805901ee0a8c2a4822d0b5601745e542a38dfa014402c80f705fe00cc1168007054600dc7e442a3800e492c42a8ee3026e0d0ca718d6a844f1ad432e419d90ae297431d91b7105a022c344418987e20fd455440f78d7e1b8c42392c92376099c2d680f70021017628380330ad63b9432a822d0b790166028805d031202bc0a080590a3606b43ea87710041062600e8033181e2f84283856b2496217c407858d0a96123c5df405d80a200cc00e83bd181e302c37e86c714f218ec162819d0312303c1de822700ba15342a58c7712ea31ec5df405d80ba18ec67c8cbd0a0e3d1202ec6fd0d6a20b402e8cbd0c2a32ea113cab9157a2a8c90b8ab480a301449358c0280a3014411381010363190c9f4814784b2127400c8027028e019415981ad1aa101469358af7044e1aec93581010c86100c12c94cb045a04e40d88ced15020ab402882a319aa32a4905850326190ab631a8c1a854733b44168877182a2fa42b58604844f089c93580f5047f0acc0579475035a3c448bb823f076e241c84b4227a4d6089c57b40f783620dd423780f706cd089e08082a324d62fa408086bb045a49aca658ced284e022c02a82270b82140c6548195832a307a153c11328790a8e37185a1108e099c732846e845b148c0708611108e0a9c2d6822d09150a864fc838515dd0a365f2863514e509ae2d3882484c70d6c2888432844f089c5ec42538e023c7a110c6cb0d9232d20c4c01d00b22f42080d26b01eb007460640a3a29a19cc3478687190d01362b5858d21de4ab201bc8c52855007600e80370dc6094c677403b813e33ba01bc01d0932088200ec04d0d8600749a483ab207a09041178037076e38e498e8568806f013400e83ab207a08549a4926b064e1b0c01d803701461b8c7b68e390b66280460d857b055203d414c829509760f340a194410082389207ac5b309760f34157935b1089028e135804d003a0eac81e8215269249ac19380371eda048402a8c1b151630540c48c22803b01342db8101009a1b0c01d85b704c61b8c05182a1003a03d2131c26304d700dc01d926b1402180c60a426384c608549358037009a3db41f68f5700aa2a2c93580371835098e935804d1eda00dc6fa805507da00ec5008a81043e2a2c60d4249828204041d58e39207a12cc17c8568844349ac01d8037044101be331806e8443308c60f8a010396305207ac0f502423c6c3bd40f5a17a0132051ced9009901be2778ec2809b00dc9358af7014649ac01d80370932307c6a7926b007600dc051806f0932307c31b92f90dfa088407a8bd9091a070c2a783dd009a03cc1a08343182a171c724881b11ee))))) (q (q (q (ReplayFast.packedGroup 6 0x538a002d0a701fe00746158a15000a2adc22f40219eae000a008c6df21c2000c293801d036e28546078c0717f62f846058bd1000f140c026400599f6344468d85df197e345c87d87e8800700442948003003a149c0028021007e001c01c403f8c961b8c8c691cf0b5a337c1fc82c1104e04e4077816680730014008852700060074010803f0072017a01fc499002100e600280110a4e00e40e1801d00420fd404f854f00ba12941ea92f900b6000c02a803f19be36a4136813908620dcc07f83b124ea131201fc003000a0044293801d00420e9c18b4039800a0044293801d0042000c1f8805e80430a846064011800a000c00880210222001e66f864b000e174c2e582450071001e0038da88043000c008864b0042001401f85ad24d64da402e85cb07aa011c964809f00ca070c04a82131c5a15943f487fb10d6495a01fc0030022192c010800519be017c1ea926b26d2011c1fc83e71b52027c032803f021604e4a2c8095098205b41bd405f8c960c2c2e9404787ea044c2e54021808e0444023800500220084001840319be4f32023c0050022008487193690006192c02e87c90806252c032809f02720c948df93f1008e1b8c160837700be4be2023c0050022008487187c900ca027c023805d0006192c4a58139064a46fc1ea8e2d0fd23b8c66f936925f215ac06e83b1092d01769d58be88043000c0088cdf0006004432586bf00421b8c2d691cf231a209c160842d00b9027e6468bd8812b4bec5fb405d827207c2010c0030022192c0028021022a4f32010c00524d6008402e8065a6d206140848be880bb0014935802100b9017e1d8810680bb4be48f9804700b6015492b862f00ba00cc187405d808e499c9b48be925760652010c0110006192c01083f528ae233a02dc303182901560648c1e80731afc35585af0071011e26a8054807f00ac1368e6480731b946d987ef0055001e1368006806f192c2d882310ba100863558cb314a90046002801d05420402002c021093200440f480048023000c0108311000a0504057851b28ea01d48bb8039025608dc90c8065093a0042010c0051d0a000c01b8021006e00cc002801d015e00fca3a82b3035a302c5fd82e3177e00e40ec8bd10a12164a01fc005015e00dc0198003003a318c1069475056606b41ff8c0717f62f4407f81d90d9214243a693010946283201bc003000a00dc0a0864b0472096428d807505ba45dc00894508073216c2088884806f007460685190009001e3728156800b001424c8007000600dc010c239004100de001801d006e2fec2a4854d17a210744ba4037800e00745f0803317f6110c6074007800e001400195370b62529c323831108ce08e417680470b5e00ac35682a5115607dc355944f072250744844007800a438c07a40058006001411c8007004353bc01c40078006001c29380050c9601d411685290bc6529c12c926728da0f5417d813919da32ac95d81670f6a03fc314400780060014325802d047249ac11685e3294e096401c83d52a6e04e4a278c1f17d20ec4a3693f5000e308a008c57f02ce072408581ee800f499c37e91f30a72001c8a288770fd6043a003c6d10e5e499486f8cfc800b0074607801d0006001c0088bd117c2302c002820d180e02845df85050c721a62008c0070aaa00742938003000a107404a811f09ce08a40108c0c800f49ac00e8be117f630345f78033119100162468003041a007400283af012231ec5f08c0717f61b540808033000e02f45e8400580060834935801d07fe1eac5f08c070daa30340198975000e2f44252874d020a2bba001c01d0006001401f805f0541001601b8499000600fc9d586cb003a0a8401980370a52027c99180110ab251cc0f58c8d124a153c252874d0de203fc42a816b02ca1fd401e812d000a510c2744011800600fc04f803701c6032431d86e925f224dc9d580330022249402d87c0802324dc00e82a1002214a435a85550ed20fd47ea80b525f6439426f9308807f00dc29480750075000e02e80a7000600dc070851519da532c54084990a2e050421981eb1eb2307ca7a8bf702ca499c5ec863b007e129c2a180ff021621943f884c507aa0a6a070c05d000600dc293849929962a0497c8be9183e18ec04f81e124ce2f6425281c30a9e2fdc2b8883f110d02662ac811b07f654a202ec037093202643718003006e029c29392f90dfa25f454083190fc6017404f81c30102187480182151ab23a4a02ec003006e149c5408c1f0c761f8c18c92f90dfa25f449b81d900ba027e24680368133000c01b852709324be437e897d150224dc18c87e3183e18ec24681c3200602042a98d59105a2104277867680bb02640e180810aa635644328e930f0a064c1a28af6809f2b244db8e9318c1000e0018e85006d000e0018499006d000e05386bf00061b8c133804f0b5a2032001c0e701c200dc053852724ce532c2948075091a13d402e8cd1194a34bc630920b0a9e1bf43da87ed000615640f5857f04b21c542cf84ef0d65000e6308ca50a9e33442528ac9136e49a480180810005017601b80a70a4e038404f805d17d1027e03a8529013e15640f5857f04b21c542cf84870b09017624680750a520174801926715022f640418c2312fa2f1c25286fd0bae02043f680038006131409583d505cd039e01b852715ed) (ReplayFast.packedGroup 6 0x3664431415f83f60f94256865f1eb214341d38dad1b8a4b0c101815f02fa0b240a28f0d1e1507ee0fd850d09ee07f600183ba82fb05f401541fb8a1a10940fd81c907e507ee21284ad0cbe0f9400183a703f600943bf89e083f712b432f836483ef183c1fb802a83eb16bca1b41f18b46180c2be41358cb251b40739426826304c4303813482fb0814101817d1e7d03c6111812480df1d241a086fd00de03c20f7c53f099e084a0f6c22b03b107a63058c1480cf168c0334139873e04e20f2c6510b4e178441088431b25077e28787170ded02162a28db0805f00bc04241538a9e054a0cfc545033d015e001805683b3000c13741c7800614c20e1c003249906fe2a19446837b009446941b78452079200dc025003506d600194c08367042c5a041b180061e020d6c6e1121506062a181808253181c09441ab8a1611aa072c6fd01c902261d78088833f18cc226419d8dd607e204ac5ad0d7e192c66f8147038e083c1978094809f013c71482811d51065616888e30d01064e2d38678831b43ac435418b8c66453a0c4c00328a906164fb80032a162d3a008c525002105be03a805a816f02dc5a04039807229aa051c2570ce6028c42186850819059ea828f7f05c9055e5158044828f4f6c2e641418b5e174209fc003111d04e632087b482671ccc02d412d8dea016a01cc0391745045635e86c300b5044e0018b588223106437084ff23de0a4c355820e821f10bc0ad410b8dd203f2080c3b1235d03f6001857281df01145ac404d81de23fc76c814301de03f40268ebb1d3e0d744eb80ef009a3aec07e8e9f05fa0d7485e80ff06520ce40c5810b02b2053c7468e7316b606d41da87c31eae3b3c7ce87bf16922b5c09994e307110136026827b217a03bc91280ed065203f44eb8183039a3b3c0bc404da17a3b6402480ef244a23fc1018329067203f475282f3009a0114080404d81fa1ba4087814f009a062c501410f81de03f475281831cda06fc1da87c30f7e0e22026c0ed005603f4497814f039a3f8c0c5937b08ea01343318eb0820328045ac818b029e060a077c0fd2342040476c810901de0994085c29505063a7a077ca0302020ca485e810b029e05340e9921f074a3b3c077410b82163d94366410b8d9a46840808ed926060424a178667009a03f47588e8120463b02084c3a5238202d2080c05b1eca04047ee805b260603f4089814f285e199c085810f02121954088837f16a5042e7ee80fd021627ec32a8eb11d020d844eb4113820e47ec0b241119fba043c32a805b1e2e2bc2087d29315e9042675882770211042e94989d082133a6c9038eb104f63b02083c1c9077504061dd91fb039205a207ec0fd1e2e09c207ed2fd01ef3dfc76c40519a5231840288cf081eb146402d40bd8d9202f205fc045107d021681b80bf010903c635b8637109d03be09f892c81d3000c7bf40e790760fc433040e388723532070c0032605037e254873081bb1bf435b81bc8193000c6b040c38da2194ca1a40bd8dae1b3c5da40b586521282057c003268102ae00180e8814f15ac98388748143000c3b68be88053445c014849e813f3674656409b9486026c10e911f14b5026e51f821d1575025e143920f12a1025611a820e80df19543698ee3100e49941ae84fc80230484008840880d712a42b8842a80cb195c318806a80bf468418f40118d5e1a9c008834e80bb000c979405b80064bf2027c28305323872023c6b1186101060018044807f000c304403b8d760e8442440398446087c570822b13d500ce2928f9523a90076058831e802b08aca8284a080231c647a7400d804a006412840058aba4fb2001c00d000a000c00885ad087e06ca008c0050492000a006c005000615a476c4005800a00440018327001a4f9455683c5217900460018005001a49147b6804701fe048424c8010801b011c00680050dc6000c19386c3003a21341e68015237100761198ed8802b1b8c2d683270d8609a4556932f002a03c412e400d8006011c0868005023a2a5c371800d1c72007420985330bf900760018f6d008e048407f8033002200341d5903d008200ec7b6812101fe14a4008400d8006011c09080ff1eda0014193822b003a0c640198039002214a401f937f029e003201fc09700050036006818a806750bc0024021911a0a72002c0031eda000c002804700b6091c03280050006016c023803f042a0174027802104564d0c17f80330d6a03fc02f84b50dfa03f406f85bf0356141453980ab12dd017e9a1805f0de2215c3f581fa809f000c002805b048e011c0278065821a1d52027c003000a00fc02d805d1fee0854935822b06321f8c33184ef19da01bc6ee8e59009e225c451859a80bf4d0c30b8b050f822f6a02ec00300b60014119822b04da115c639405b808e000c0cf800480ab1ae4749897c809b291c329929a808f42f4001403f8756090c81e4039947e00cc01f4011803a28546068033181e2f84a718bd0800b00140088499003a3034019897517f6303c5f0854d0885001600180110456007451e8005269203fc09080f512ea303c5f0803917a10016001822b002228f400e83190042001485e80ff023a00fc8098e2702ba0994006c0c31819001600e822b14f20c6451e90a703ea03fc002803f1d2244e4006848d013500fe511892b148228fc50b80398aa2)) (q (ReplayFast.packedGroup 6 0x1464295852d17a62f2c1098bcf0df21a9402b8bd10e920d0402940578a562f3c28c8bcb045623e40278bd7033254dc5db8839026e035a027c74117b2015c3a0804e8027515c44285b10b96004c2e640558dc2459420c88ed29d5013e11580ae800300043b5402b800202b200ec2430ba5001e0038275000603dc00e4007800e065c57c86d300fa2bd41c18af7003a0954a178af10c0e0794579401d80fa09d400e8e9101aa0bc200ec007003a0d841ae8257032e09d4015805b15e214642958f1715f22ba457685252a562b9a015c007003a0d8413d828304ea000c0158109217a389c0a78e748057001c00e835d04f60a0c03e8275009e035475e401d80560184713807d04ea000c00e83bb0056018470a8e2704ea01f418c82d105b6001c1c181970006015405a8af680ab00ac03080070532027c13a8e2700fa3fb400e83191c2a065c28c852b03422ba42c18aed15f215ac759402b832e09d402a802b00b614642958af915d22bb42b5857b1d6500ae02a8007000600ac02f844b013d017e02a805f1c4100ae02a8e210056017e0a790bc805701547108007070609d40018e71074a0ca485e8ed91e7e50448da811d021a0574026802b1d124fac22e8eb309c216245f4852b17bd015602f8131000e0e0c14a828f00fa065c13a8af7183e18343038c230192305437e84d300da427496483b317b22a045e38ecf00a904c603e819703863b6414a852b0a3201f40038275000614b4a1786f91e261aa438c834f029e0564026819b003a3fb40848583026239ba0cdc07d000e39ac743835f1d3a1fdc8108ea080bf001c70a8e2700be013c1af8e11033601f40cb8275063200740d081c395ea181c11241a185b6000c11782410a3229246e1419b80be09d47138e1500fa001c1c181970632167457b405f9c4e01f413a800300bd044e6328c3b186243b4625407d8932066c3a080070706300c7ab8bd918461b4c0898c0d04ea000c85e8ed90a5e03fc08e810d00fa305454b81ff03b212942b5850326fa43b203ec329074a308c3018c1b0c6201f2084d1a10211066e13a874100b5044e0038383032e044c3a08af682273b641198113109a42f2089c0271175001e0038041022506661f891610d4a1be2003c0030a5a001c00882750a5614648fe804c800f065c001819915c250bc2968add1eca2b8c56f81cb15b60b8428c852b04262b4c56a800715d9066613a805c8023149400881210d4e1aa461b4197832e06642c3837f00062d6c00193c1285e14b45a985191eca219c5ab81cb0c0e2d4476682e123f9066619c82750a5606120cbc275036906463a08bf482fb175430c417b874607c2052c60711f501f62f4881f104620bc43d947080f72c244a8808114b501e61548eab182901de317873e800300040018077116222941c1822b111101de0008003070222c2000c8e900fa05ec00080a500f6224c1d188e500f201dca07823d11be235432a88c70a8e2a1c0c888c101fe077a0bdc8e500f21e0c3fd85190a5623044658fcf118d01f603c807d02f61e0c3fd8f57117a41ac463417b82f6232c29588e482f72394052807b11260e8c03c80770a9a05ea000c00100f201dc44088a50cfe22f203dc8e902fa232c03c807d00f620d440188c720d614f44728735117a1bdc460407b91b6239403e807b0c56125446a417d8002220403c807d02fa0e8447488c7114a422c400882b11b601f403d90c30c562344a9c88d482fb23a40be889f074e153403c807d00ee229446386bb21162014401878710ca19fc45e88db11ca01f4880863311be0a2c45c417d8a9a239403c807d00ee23a4463908b100a1e1c0bdc19101fe3d82065c6b709a10296000888080131474065400191ca14ac0458001001205cc0f18e12801331cc000c0010012222c0b98f0d001201f403b80011cba01ec729888b0722396c474817b0149002623b844527320f24004417b80fa01dc39484731cbd0296000807700fa222c0b985811cba23a44638567119500264658009117100060008091014a1ccc3af88e902fa22e40bd863d11a105ee0bd88d082fb1ccc323807900fa01ec9cc8e8305aa433c21691bc82f7084c03c807d00ee05ec4828bcf20d60f74479417b918e01e403e8077211620043f2845107ba22f2000c0010e660296048807d00ee232c05287e111be1e3c45c40a5918e1fec03c807d211623a204ec037179d002647488df00fa01dc3c7817d0fc21fec44d4001832e06640cd8091075e1af40bd872705be0004290821306aa1e8a000c2d90002002410984470f450026a1184d6800301f403d8e8b1d7200043d1858b11d61514482400180fa01ec733809d0012000405283390f1505f603e807700f61e3c84c862682cb0ca400a40ab8156070c59b41459fb60bb207cc50d285900de81483a7095a197c0a294770c1e537c390939702ca05f40fa80f9006e07dc0d0878883eb1c841d3841103ea163c0fbc1a105d905f603a832d028a3d64307877501f105960b28415028a51dc38b84ad29be142c81491310dee057a0b2c145052214340a2860f02ca053c21a4165895a051428694df09f61b7402d415f8622016a0a2c1fb07ca12b432f83a7130a0f94256875b07ca311c0af81fb07ca3d642868721099a07dc09d877302760e9c256865f1eb240a42868dad028a1df417681651be6) (q (ReplayFast.packedGroup 6 0x29c031874117ea2fe43298bf280532fe4031802917de00c424a8bf121d212642b1879f17e900c6018800317de2bac031819100c614b45ee8bf917da1b445a686b70dfa00a478b803317e2013c1f18213011100260598008805300a4038c0310a5606c2014c0630e822fb45f989710a9a018c01480710d762fd403b887717f2048c28c8bdc80e300c45754063806206c200dc1050692085403a81f900364aa2018c22b000e27d2017c65323a2205c06a4029800e033411589f480470c14052400f8c8e0e941948399039e002c00782ea80430f7494e401f803e1af4361816e803f000c010849d005211c400f869d0d42008c28d84fb03aa02ea011c021093200a4238856308b6018c038401f803e008c014847b00421a7435186bd0d82352424c849d084e021c75b8d451a6a34fc0188d3b06fa00bc1b182ab13b500c6010801f0e261c6c3b38680804700a423d80210cd6007c389871b093a10843408eb70046377c6ec80c700623f7c3ac87b11e1e21b46d14031852e00c2011c0230041021e01484f303aa11a4010403184ea09f41448dcf120236fa014c0290006008400f87130d7a1c6c361849d093212240c486811fc205fc07b810900e100a634e86a10052036c27c4029804200a40188dff091e10b404a4031805200840188df10842008c6f440318d861af408c402980421af436180290062021c6c5811983e60282043c4211b12008e2478022806300a40108d8d091e10b40118d88805300c4010801f0e261c6c0e0811909c2139400180871bb637bc3cd8dcd00521a02043c48f084e10b40118de280631a743508d47006234d40438d4509f2138408cc6bd0d860282043c021091e10b404340db884e47ba018cd470e3a1c4c35e86c3023a351406d84d9006234cc0a68d370b3e16240c440db823a000c6a3871d0e26036c6998fe32a8e046206dc021023a122407f80db02d50476001871d0e3e1af436086c302a20554699851b220e069c0228082822b0abc12f410b8216338207dc00713fd026e2ff81e88043008400f86bd0d8645dc02d4095804637a2043c0231a8100be00f828504fe34f2010c0210136045410a809501f6378c36180071a82007c6ec80c71fbe1d443e786bf0d7a1b042ea91652a2637ac21a8de50a0214a4109846d031203f405580af0142357c76a8671005e021c1d1813c812b001c010809b1a82007c6ec80c71fbe1d6441481150006109c25e82ab1bce080488b86ef1bda19bc0be809481f7000c00f91f90555026e08a8003003e056c21085332739008608a83d50d7a1b0c0108023091a062402086bd0d861b0405786bf015603f404d8e0b0bfe30548b2939d0142109c2818e0481371af436186c1015e03f400f809522ca4e7405084270a06376c3378e00812b1af42774051808213ba010c01f05560804010864f07aa1af436086c3000609cc21a852922ca140410981890142029c0e340238d7e1af436086c3015602bc1ee813e8043007c15582010006445a00fc1150046025424380b90d7e1af4360848908e203ec639801f273a01040108c1518fe0aa404d84ef0bfe014207dc6bd082e11f402082a909de382204ac0950a52126424d80750e3a1c4c18e8df303ce4e1caa34095812a37446f988a8812b000c05886a30e3e02540e48dd30729025601180fb023201c635f86a30e3e1af436086c3023a028405580af038e140c02086fd00e20e540b98e0702da06c41bd8af716b216ec04a411d8d7a1b0c0c441198d7a1b0c0848188821b010415441098d7a1b0c050856b038d03ee05880752072058407f83b10d821af436180a1015e062487681c68047008c07d80230d3e1a8497881ff165e11fc7cd40fb8d42081a04dc6bd0cc613bc70540238212043435e86c30136305401181c701fa195407d410d8d7a1b0c04d8c15004617fc07e409b8d7a1b0c01f809b02131afc35e86c30155026e0118601013603ee8218e0a8137008c35e86c3021619540e340238d3a1c4c3618023013604b46e8847110c247ba04dc02301ee1a7435081151ba22184238876e8047008c7e9807501ed017602e809a81ef146c0bf88f1287d03d6327814881d320c4070c4a7058d035e32980d5906221e49b983c0815b42740304095a4ce2fa404184a524921a6a044c5a306461a6c1678a390fe20d1c48a4047835e011a03ec701118501e61158a4d043e346a036c0071499015e189805380ae0e9c029864b27d601b4a53831104720bb4238808901a101b602983a727d601b4325809508e23664334814921a60182036c499074e014c02b93eb08b5018618a805a80a7000c08c80f500a5015e19b894a80a7192c02b85cd2a6e03a402b950d00a6017c39986db0bb6108c2fc405faa6e016a029c0572a1a0f9c32581470b9a0e9c029894b1b5e05d41cc819505aa1c5c96e405380ae54341f394c908c6337c24c806100064c0c20f83bb00a6017a030d50d07ce5324231864b028e0e9c66f86bf1b5a44644a58daf00a603ec37340578c961ab42d680571a720184484806d02660652036c0611212179ca77805300b501863568057049a46b202bc0e10d5a16b43528cdf09321afc54d80570e6605fc02fc66901620ee40ab827300f1015e2d686690d4a192c34083110259014e1d3856f2011013e0018b49009e2f5c00389f104562b9c0578bdb285e) (ReplayFast.packedGroup 6 0x3c00e403f806e008600783a70c8e00fc010815f05c9008601f848f0762014c0fc802103fe03240e381f727a100861d3800f091e00fc10a80c900a601fc04a8065071e008412d805a80cb123c01f82150192014c03f800f01663ccc032808d1221025619b867a80ff02ac09f81b10f9a02ba032c029019200fc02980ab0b4a0e9c24c821524ce123c109800f0762191c190832f066a36bc127831105d201fc032809508360d341dd4095805204340ec82070d05008601480c9007e014c055848f09320854109800f074e0ec41cc816d012a008454c814c812b00fc54b8095037a016a010c029021a062401081a680cb169409e80cf0f8d00fe0078003003b0e9c05a4015800e0822007c00f02863b640af800f81920e441578499016600540a28e13015600a42d2800f026604f421c818b106a1f9c4018ed7026e00dc067819e801f02cc1c880151c2605140fc80ab007e08ac06483b1003a07fc007860302e24f4200ec49d003a02e40bf401d8762032401f8015028a02ac1c68391055e0e9c0598a2b0176411c24182d5040e06a407a87da802b00fc064838d056e0abc1d380b307620074055806d093a05fc2448a2b2072005403281ff014a120c32782070fb5029692385f70852104c0624065817a165200ec647003a03442784047800e055a01fc48f0192014c05585a50c624bfc1578499007e06d40d880c9215605fc1dc80be807f032402980ab0b4a0adc1c88499074e02cc1d8803f04b6019416a81a90aba05240bf921d0c9e02e41dc81d30cd204440234065807e096c064805301561694318838d056e0e441578499074e02cc1d8864705da01fc00f821303fa0ee40e981d7054a09cc052802903d2081c08680650c9e05240dd80ff022610e444e818a80cb16943ed87d9027900fe02982b7074e02cc323803f00ca0ee40bf40658c8e059c74880f2807f0b541278049007d003e03286570d9e08543ed82af001d05164a28052816707240fe40478052084c086820703d21f640b780470ea604f2049c00701a9024605080290952081200fc647075e157405980912732413c00f8145012502ce01b8003040e032403080ab0b4a4bfc0a6817d02c203bc0d080b30a960c8c01481f700d5016601681fe8083010402c403d808200f2036c04100d90826020879680f3010403c407b808201ea089c0410225081e0208b86840b0104a444135808204d201cc041007102de02080b683ff010460a40cf8082033a0fdc04117b1025e020809683f3010441b41f7808220fa0fac0410cc907ce02087b283db01041f641e9808231fa0f3c04109e907960208c3883c701041b74171808205c20efc0411899020e020808283b3010415f41cf8082532a0e5c04119d9070e020942683830104a3741b780824ffa0dac04127b906c602092ba835f010432c41ad808223820d3c04118e106960208cd08347010465c41a18082300a0cdc041183d06660208c30832f01045b4419580822a4a0c8c041161106260208c3a82fb01045e34175808231820b7c0411895058e020893082c3010457b415d80822b820acc041146d055e0208a4c82ab0104564415380822a020a8c041159905360208c22828f0104697413d8082319209bc04119a904ce0208d0c826301045da412d80822d1208fc04114d504760208bb0823701044be4119808226e208bc0411421042602089c281ef01044e940f38082280206dc04113d503560208a1e819b0104652401b8d7646241ea801a8193010460d40c5909a058a049c3e9018901665d88bad28422da201fc2e90722068a01ec339036a00f43ce80ae807b14a401e81eb007e384c0b9808e807f02ac19c813f07ba153c01e81c70ab2024c07e8059075e07ac079803f019205cc6b181a91c7a03fc03f84530c41032601e81b5067202ac09f83dd0ab2024c07e8003038e03cc01f81b700ea07ac0b5928101fe045c1db8dbd0052106c0df92d90fd2158c3fd80851835016631b80cc807b0ea402c80ab0a520ce4a02803c80b318b402c82b0807b032401e40cd893203f201ec1eb20a605ac555803c819300a408d80af01fe071c37e86b7094e150c3da87ed02a6123409f40c78dfa221c7f882bc8157032411580aa818b0ff4265406d845601b2019c0a10a5602845ef80c504261534019896e818b028406280031696001c4f980a1018e2fac36980b317ce2f7c1158ae90d7617fc32a8be1229214b435281992a6e2a3c539839f218e0af2063cbdf018e2f8c0598be717d615ec86386550cc63b42063d42f01410316a178be281671d04050c1ed0141007e00f867c814f007c0d640a5803e0c6a04ac01f041d024e00f87368113007c8a84087803e1d7203bc01f04f101c600f8a9c80c7007ca524059803e42ba022c00713ed00c601885211f2a465a018cc7b091a000c022902905524f7c0018b8700b2191432686490e4618b4014870107de156c29180c5023e048426784e325fe025c2518865109e1ed401888031dc614dc0b68dad07623c845a28cd51a5a2ed42d2873080b340a4014870107de156c02093df0552016429180c5023e144c26787750946069421b85351006018c090809725fe2192031c48f0561016600f855b00b241ec056873880630aa468d8d151a2e32fca0080928053018c28c806300520b845fc8bdd009e01c41098bed0a06)))) (q (q (ReplayFast.packedGroup 6 0x14340098127003a03e405581ff0b4600c401b81df095a1f5c01f85f30dfa011a009c013003b03e40ff822b1eb2071c002800301f200dc11580a1007e00c40ef80ab0d6e058437e884f1dc61264a2480290ace4ec40644005806e00c407c81e700e203fc002850b12c20f54055803903fe007411580a1011e02640f0803e8073001407c84ed00b6001442984190dc2155447684e6800b143400286e1083200e41fa819c807301c428684ad000a04848af814f047600dc018801d00aa11c423c401d80e20484009c0f900b5001603880f9006e00c40f3850d000607fc0098005015628f42d1801d024e00fca9d805d0072078c0338655013604240ca8129023d026e14f80798746058a033c03f02ae05440bd811880bb1bf40718d6c807302f405585a30d6e213c1df880700f200e4014805d021a19540f8815480bb344c15e856702b1007607c80ab0d6e017412580a10b8637047ac8819007e2122002c01301f207fc03880ff0a1a00dc0188003095a134c1fa800527da07bc04b87210052007435d80670136085410581410ec1026e1a480070646036a00ec09703ce06cc07b815d0c0e02dc051401380e2143400e93ed0e4202a400940678e0203e401b803103ce1eda00ec22b01f200dc05092ff015607fc03880ff0062079c2868003095a027404783d503de1ed47a5801d021606cc9a8811c803b079c0ff80ab0142023c97f88490e96026c00e86230caa0544033812c8143007c04b409d81f202ac0ff807101fe00dc01881e7011e02647ac803e811f1bf43498151028e03c4096407181f200dc01881e70a1a12b43c990b310a202ac1ea803f00521c04038822b012e023c0ff80998b4617cc4a6810a811f1434256915d22be542411d40718a1a00a438080f9095a214401f90b307aa1e4c01b803103ce07b403880ab03fe28f426440718a1a42cc1fb8003095a10648af8e3f027601c203cc07902a1015e02b813e810f1c84021c14d00521c0402181fb0a861ae4004808700d6213c40e8ee30192018c00184a7003e0ea4047819b01de1b4c86f83b1013207fc2d686e1013a0e4c8668fbe813b007c014804303f6150c03180030192021c004808b00d61c0435c884f1dc6023c1d484a7103a03bc04c81ff0dc2066c53685630d5e0ca419b816106fe03cc1e5841b25710266a38832122e5023e0cd80c3014101ae0048217039d018e00480628087010c00f80090a761ce40f08043003e14ec04c8738803f007c035408d800e036a044c2170259007e10b801e810f002408881e480e70024555406b8012022a020c00902a500f601980c502fa10e425480ef03420c8c36c8565085500b62d286310dfe1adc3da924f0872002e0cb80df0311002601e80bb001601ac00484a30bd50026005806b075200b41c995310d5e0022016c00b006e00f4014817302da022401680ab055e03240d785a5011e010441a882b100621ec7778189027a030c0ba406b80520324035802d0156169401e802902e605b40058089011a1104047817c80d7129c0274065858e065a025c701040e20cc2548032807b002c0f5803c808318940c580f4807b0ea400585590352002c016803d0652007a01ec02d00163ccc16a9047003f00f40b0400b805201cc035814d005a02ac1d480c90016003c912801f008210e40be4041a44a05841cb82af235e169483680ef01d2013a005c19b0cd6021c0a6806b005a02ac06280c90ca601040b784390122446c8d181a3106200dc40b87ed03ea2f3c89981bf042a03fc1a3800b02c101060648653005a02ac2d286b70752159ca10804b031200dc0cc84a700820abc1e782cd0202065a020c5670cd60e5c1cc83b106420cbc34186d30081012ea10866b0dfa12a4368806510ee20bc425804b10dd01ae0d080e102da053401680ab0d6e000c04e81610192169403580878e72021a035c0c90a82159c02086d3064601aca10865314da2a1c43b81890ffa00dca6c819880d705d421c842b00d6129c0d28037019902ee00181730775027600180e102da053405d85410ace032402080e710ee1ff4a6c8fcf013a044a073c56714da066a070c16d091e05f424780c5001e053401680ab075203242d2809d0ffe2004415818b055e23fc1c98161003e0cbc0fd80e101dd027621c908b2616535404e81a280e752a4043402da13a00b4039408d8336194c0a640738052051484e81610192039c08881ff00a205f42d386bb029a01cc046804f006e00ca089c189006e0662088c62d026a051403140bb890212444cb80bb02e6369c709401d832a05d400e8191073e000c0928323032d04364ff865502ad03d60ba86530279038e09e811901020542068c0d113ca2e9c3068b9c81a303443038603174103464ff85ff13c5033e0db81330aca04da062c5410a8a05ba035c6d100d5029628180a4817f1aec09c404d8456013205ac54501c502b63a080ac812b140c04a40b3845627fa053ca97014d0296384818080d31ae403440958a9204ba048c4390ae20632046c5a70d9e1bf40c98439094e20c463392b127a100b6016805a80c30184055401f8112007a03fc86f2206437a032c175027a048c064403f807e07ca02bc22b022d00fe018804f0aa2046a010c439027d00760c882230329003e01080310006008402b80ab0d6e126401f800f021a007c0d88090801f) (q (ReplayFast.packedGroup 6 0x15ec35d8191025a01ec00b8d6722f64f9200bc009000a126406781ff28ba0322005c70100120014064886b0c3e000c0054001801e007c0a980ab003605f40a6811b0002005c11580f301ba12640cd40178156053400d817d0002054c0f681610156088c004811b007e006c0be863d029a1bf435b80d3055e0084055801b02fa18f40a686fd0d6e00fc42787fb0012001401986af00524c542b893752451000608d80090d6e07b437e803f0a46054c8c483d500020584a6f8121002e12c40124001834218f40048005006615ac35b86fd0b22076c0d681dd01ca1b444388301010221943f3844f08ca00ac3e280010fbe46241ec80cb0f521e6421e84a9003a0c8c1da40218d6e1ed47a5851f2902439407f83d500a20d2200ec63f0d6e031c064401b80620026013819b019207ec0118009004e06c4010814d003a006c01c8032804703240a68009006e05f4013803f045603cc00e815300461f4c01640398ca601a401440378192009c0a6801d003600e2004c027006e0ce407e80370672071c0648009003601cc0be8039806600d60488028805b4b240554027829a1bf400a804f004e008400781cf003600cc25284990426235c0d04027802a009c0a9804f091e00b40be4027804e00540b0839f0576053437e804f24ce008401f808310ca1fc400d8033122a12640d04027810e009a016c3dd00c1009e1d48063003e1c543ab40218042009c00381c1033602b4055863d00ad009e010848f01f608ac0b080030042123c2ab40218c5e032200cc1cd038a05a2009c3d50129003e014800300260074007802111fe0abc00c816d008202ac06485a50012053401f817d031620d44018c8129aa009a009c3a700420594194801902da004c02080ab019218c400e800900ee00b40a6811b0342159c018804f014a53640198801100620ac43e8038805b00741d38077008202ac35b801902da002401f80c90c620084016807d019e072c427881d1dc605941948013006a04cc01cd4711bee07fa01ac03f00fa159c036402d8952129c013c033000a013a010c01902da010405580c90c62072c00e8009007e0e9c0b081b10042009c03b9449038e159c01a80ae804f169431886b70f6a071c01384a7015d009e44c80648043058402080ab0192169400e86b7074e0014130803100790066064801d001e01040558009007e0e9c91291af072e05840d882af00320014018802c80330074004803f008202ac0648631001e48940b081b1074e0e5419086b703961c443dd805b0622020c48783488027010405580c9003a003c004803f074e193c0099225072e06c408a40138c9e032400e800f008202ac004803f074e004c0bc8019004e03b46e282af04be42f40d84013816202e40b6801d001e00240bb8179039a136c0e880130dc6007400790da8027193c02080ab019218c40e5801d0d6e002401f83a70026008403b803900260e9c96d40218c9e0e9c96d804101560324004803f0041004e06480410156002401f803b002600860d88021234500ee02080ab019218c40e5801d0d6e002401f83a700ee004c01cc16103625124427872b038d004e1d38009002600fc12080a7029a2a1c019401d829a000c064819b003a001402080ab0b4a06bc0e586b7001200fc1d38043045605840d8811b0076213c3da882b1dc600e402580288087001410380410156169435b8009007e011c424884f103220ac771804302c2455407940478b4a00241d381b101e60ca476c860d01ae085491d401d833601040018047029a02ac00481b1045603cc306832901920e9c00e881711b9011e001819b008202ac06485a5035e072c35b8009007e0e9c15d8849109e1ed4388881910561d2c7718f4b0fda1e1c0a6865310de0abc0218161023645540278039020a0d2410d80f3008e0ec41cb816d031e1eb406083090ced011e35b912b1caa07fc3458207170a1312021c3a704560ca403f86d301190106020909d02c10106001833900a6010402186ad00bd0106064804102c1010e0e580c9001206c40b086bb007e0e9c416884f10ee207402d81c728e2016200ec19b003a03ba020c62f0aad006e00d80290082011c044806b003e010c2a186b901921bfc32483a90222213c40e805d02fa129c35c889902da015202ec01f0086190c0cd4055887202d49f78626808f011c020c005067202bc00d801f008601041cf86bb01161c8401480c90dfe192438a81110a862194401851703d6167c2b1808502f9014634b85f28037000c07780370672001404180370646006c0018339012e00fc02d8153038e1bf4028813f017e3d2c1a48215044602aca1c8c6d0af10146247801b8336000c0a98005006e046c19c809701de0c8c31d86bb067200fc057805b038e041437e87451e960d2410a82230156006ca77813e80731a5c190868d064601fc098402380a2070c06481ff074a0ca4115803f0046035401c86b903fe03240e18051226a040c135404782c208ac0028092806f00540b04025874a0ca479e8013057205e200ec6d301ad004e01283351e7e080c98b4005806e1434002801307ea1e4c9f694c90bce1c9405485af0b62012479d801d0356371200ec0eb0e9d004e009823b095a14348af81d5000a12642448580802703e4009850d024e00dc0f6801c807301e4084401d8026007410a80d8803b) (ReplayFast.packedGroup 4 0x115405880250972008400a800d000a004403a816b00320b9c0ad812b1c260c72012c01b0d4e003c38b8021001600540068023009e00c426784551c650036010800f0e32006c354800d020e00141c987a700ea4a7a006c023115200840008025002245dc006814b002200940dc825104023dca012c0210036003c01180050d4a1c542e595371152043a000d42d0001008e7b2800080433d4c000401f8df6000200ec52d0001006e37c8000802b146400040118006000428c8011000242f407f800b000e00541158521008a086402740118002002c02680110456001c02780330a0627da00bc0071405005600180010a5a000476c90bd00920ec447f8203244a03b400a8da91b92526c789401580020ec476c88ff04563d9410a9505244a50b437c91070d8a005404f8007074a0ca411580b313ce27e401789ec802b00041d89225285a441c78b88ff04563d94a82800b01a2060c00380b313f217fc000822b17c62ff428180111431003e7898000801714ac000400985c20002002cf170003003c00a8009000200c40be400182c2054c0048005006600042248641029a005c29d800b0051005e064819b0012001401980350299002e24c80c5039e1c0400b884f0ff63b8c3da8009000a126406780c52472002ca0a4017801200140008499019e))) (q (ReplayFast.packedGroup 2 0x4e0088001001600cc00680090c96006c00f804f0d4a061400985ca8033001c4fd40178022000400580330012007c0278503030900564e2800713ae01bc4fd400f800e27e2006c0170017009425c800f0e321c5c010800b002a0034011801100ea4a040b580190afe115401384590352061a013c0230016) (q (ReplayFast.packedGroup 1 0x18ec2b5879f001e002400b821311ea0c1a001c0030046004400580050032001c00689ff0caa004c007801f030a00542a08028802b00642ff80070029) (ReplayFast.packedGroup 0 0x7400f8023000a000c000800d001600440038033137600640c2836d13fe)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35896 : (runProg 6 (evenMask 217) (s35896,get4 s35896 0) p35896).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1.H2 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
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
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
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
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2720 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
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
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4261 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4365 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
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
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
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
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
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
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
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
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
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
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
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
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5947 := (m.poolC false [51] [57, 60] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6089 := (m.poolC false [5, 46] [57] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6529 := (m.poolC false [23, 54] [57] 0 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6661 := (m.poolC false [36, 46] [57] 0 0 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h32 h64 h69 h76 h87 h93 h96 h100 h104 h109 h116 h117 h127
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u92 := (R u28 Z1394 28)
  have u29 := (R u93 Z1447 93)
  have u36 := (R u100 Z1818 100)
  have u40 := (R u104 Z2030 104)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s35896 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3738,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u65 Z840 65),(R (R Z5125 u32 32) u96 96),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1758,(R (R Z5635 u32 32) u96 96),Z1758,Z1758⟩,⟨Z2668,(R Z6694 u116 116),Z2668,Z2668⟩⟩,⟨⟨Z267,(R (R Z4071 u32 32) u96 96),Z267,Z267⟩,⟨(R u28 Z978 28),(R (R Z5245 u32 32) u96 96),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R u104 (R u100 Z2057 100) 104),(R (R Z5767 u109 109) u127 127),(R u104 (R u100 Z2057 100) 104),(R u104 (R u100 Z2057 100) 104)⟩,⟨(R Z2926 u116 116),Z7289,(R Z2926 u116 116),(R Z2926 u116 116)⟩⟩,⟨⟨Z447,Z4614,Z447,Z447⟩,⟨(R u7 Z1149 7),Z5366,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2242,(R Z5846 u127 127),Z2242,Z2242⟩,(R u62 (R u57 Z3130 57) 62)⟩,⟨⟨Z655,Z5002,Z655,Z655⟩,⟨(R u28 Z1398 28),Z5476,(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨(R (R Z2451 u109 109) u127 127),Z6166,(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,Z3447⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3787,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z879,Z5158,Z879,Z879⟩,⟨(R u104 (R u100 Z1845 100) 104),(R (R (R Z5651 u32 32) u96 96) u127 127),(R u104 (R u100 Z1845 100) 104),(R u104 (R u100 Z1845 100) 104)⟩,⟨Z2735,(R Z6816 u116 116),Z2735,Z2735⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4261 u32 32) u96 96),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1008,(R Z5276 u127 127),Z1008,Z1008⟩,⟨(R u104 Z2080 104),(R Z5784 u117 117),(R u104 Z2080 104),(R u104 Z2080 104)⟩,⟨(R u121 Z2952 121),Z7585,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u76 Z482 76),(R (R Z4908 u32 32) u96 96),(R u76 Z482 76),(R u76 Z482 76)⟩,⟨Z1235,Z5388,Z1235,Z1235⟩,⟨(R u100 Z2282 100),(R (R Z5865 u117 117) u127 127),(R u100 Z2282 100),(R u100 Z2282 100)⟩,(R u126 Z3207 126)⟩,⟨⟨Z696,(R Z5020 u127 127),Z696,Z696⟩,⟨(R u62 Z1519 62),Z5496,(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨Z2507,Z6302,Z2507,Z2507⟩,Z3519⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3827,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z907,(R Z5182 u127 127),Z907,Z907⟩,⟨(R (R Z1920 u69 69) u117 117),(R (R Z5728 u109 109) u117 117),(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,⟨(R u62 Z2792 62),Z6893,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4435 u32 32) u96 96),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1079,Z5305,Z1079,Z1079⟩,⟨Z2157,(R Z5806 u127 127),Z2157,Z2157⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7729,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u76 Z529 76),Z4937,(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R u28 Z1299 28),Z5415,(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨(R u62 Z2351 62),Z5998,(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3322⟩,⟨⟨(R u7 Z723 7),Z5070,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u1 Z1672 1),(R (R Z5603 u32 32) u96 96),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2581,(R Z6395 u116 116),Z2581,Z2581⟩,Z3606⟩⟩,⟨⟨⟨Z141,Z3866,Z141,Z141⟩,⟨Z943,Z5211,Z943,Z943⟩,⟨(R u7 Z1990 7),Z5750,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2857,Z7031,Z2857,Z2857⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4461 u32 32) u96 96),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1121,Z5325,Z1121,Z1121⟩,⟨Z2196,(R (R Z5822 u109 109) u127 127),Z2196,Z2196⟩,(R u121 Z3058 121)⟩,⟨⟨(R (R u76 Z593 76) u92 92),Z4960,(R (R u76 Z593 76) u92 92),(R (R u76 Z593 76) u92 92)⟩,⟨(R u28 Z1349 28),Z5457,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨(R Z2396 u109 109),Z6074,(R Z2396 u109 109),(R Z2396 u109 109)⟩,Z3382⟩,⟨⟨(R (R Z783 u12 12) u32 32),Z5095,(R (R Z783 u12 12) u32 32),(R (R Z783 u12 12) u32 32)⟩,⟨(R Z1735 u36 36),(R (R Z5619 u32 32) u96 96),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2635,(R Z6594 u116 116),Z2635,Z2635⟩,Z3671⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3758,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u65 Z849 65),Z5141,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1788 u36 36),(R (R (R Z5639 u32 32) u96 96) u117 117),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2675,Z6706,Z2675,Z2675⟩⟩,⟨⟨Z287,(R (R Z4139 u32 32) u96 96),Z287,Z287⟩,⟨Z982,(R Z5260 u109 109),Z982,Z982⟩,⟨(R u104 (R u100 Z2062 100) 104),Z5771,(R u104 (R u100 Z2062 100) 104),(R u104 (R u100 Z2062 100) 104)⟩,⟨(R u57 Z2939 57),(R Z7421 u116 116),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R Z461 u12 12),(R Z4642 u109 109),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R Z1203 u32 32),Z5371,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2254,Z5850,Z2254,Z2254⟩,(R u62 Z3190 62)⟩,⟨⟨Z664,Z5007,Z664,Z664⟩,⟨(R (R u28 (R Z1417 u12 12) 28) u32 32),(R Z5480 u127 127),(R (R u28 (R Z1417 u12 12) 28) u32 32),(R (R u28 (R Z1417 u12 12) 28) u32 32)⟩,⟨Z2461,Z6202,Z2461,Z2461⟩,Z3469⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3799,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z891,Z5163,Z891,Z891⟩,⟨(R u104 (R u100 Z1851 100) 104),Z5710,(R u104 (R u100 Z1851 100) 104),(R u104 (R u100 Z1851 100) 104)⟩,⟨Z2744,(R Z6854 u116 116),Z2744,Z2744⟩⟩,⟨⟨(R u7 Z315 7),Z4286,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R Z1020 u92 92) u116 116),(R (R Z5288 u109 109) u117 117),(R (R Z1020 u92 92) u116 116),(R (R Z1020 u92 92) u116 116)⟩,⟨(R u57 Z2095 57),(R Z5788 u127 127),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2957 121),(R Z7603 u116 116),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z486,Z4914,Z486,Z486⟩,⟨(R u121 (R u93 Z1268 93) 121),(R Z5394 u109 109),(R u121 (R u93 Z1268 93) 121),(R u121 (R u93 Z1268 93) 121)⟩,⟨(R u100 (R u76 Z2286 76) 100),(R Z5869 u117 117),(R u100 (R u76 Z2286 76) 100),(R u100 (R u76 Z2286 76) 100)⟩,Z3231⟩,⟨⟨Z702,(R Z5034 u109 109),Z702,Z702⟩,⟨(R u126 (R u93 Z1536 93) 126),(R Z5502 u127 127),(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨(R u57 Z2524 57),Z6334,(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3534⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3833,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z911,Z5190,Z911,Z911⟩,⟨Z1924,(R Z5734 u117 117),Z1924,Z1924⟩,⟨(R u126 Z2815 126),Z6898,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4442 u32 32) u96 96),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1088,Z5310,Z1088,Z1088⟩,⟨Z2171,(R Z5810 u127 127),Z2171,Z2171⟩,⟨(R u57 Z3020 57),Z7831,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z538,Z4943,Z538,Z538⟩,⟨Z1313,(R (R Z5433 u32 32) u96 96),Z1313,Z1313⟩,⟨(R u62 Z2360 62),(R Z6022 u116 116),(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3333⟩,⟨⟨(R u71 Z739 71),Z5079,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u65 Z1698 65),(R (R (R Z5607 u32 32) u96 96) u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2605,Z6422,Z2605,Z2605⟩,Z3613⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),Z3875,(R (R Z165 u12 12) u36 36),(R (R Z165 u12 12) u36 36)⟩,⟨Z958,Z5219,Z958,Z958⟩,⟨(R u7 Z1996 7),Z5755,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R (R Z2877 u87 87) u117 117) u127 127),Z7160,(R (R (R Z2877 u87 87) u117 117) u127 127),(R (R (R Z2877 u87 87) u117 117) u127 127)⟩⟩,⟨⟨(R u1 Z404 1),(R (R (R Z4467 u32 32) u96 96) u127 127),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1126,(R (R Z5343 u32 32) u96 96),Z1126,Z1126⟩,⟨Z2212,(R (R Z5831 u109 109) u127 127),Z2212,Z2212⟩,Z3071⟩,⟨⟨(R (R u76 Z597 76) u92 92),(R Z4965 u127 127),(R (R u76 Z597 76) u92 92),(R (R u76 Z597 76) u92 92)⟩,⟨Z1381,Z5462,Z1381,Z1381⟩,⟨Z2405,Z6090,Z2405,Z2405⟩,Z3388⟩,⟨⟨(R u76 Z795 76),Z5099,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1743,(R (R Z5623 u32 32) u96 96),Z1743,Z1743⟩,⟨Z2655,Z6618,Z2655,Z2655⟩,Z3707⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3763,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z856 65),Z5146,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u100 Z1793 100),(R (R (R Z5643 u32 32) u96 96) u117 117),(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨Z2684,Z6751,Z2684,Z2684⟩⟩,⟨⟨Z293,(R (R Z4202 u32 32) u96 96),Z293,Z293⟩,⟨Z986,Z5265,Z986,Z986⟩,⟨(R u104 (R u100 Z2069 100) 104),(R Z5775 u117 117),(R u104 (R u100 Z2069 100) 104),(R u104 (R u100 Z2069 100) 104)⟩,⟨(R u57 Z2943 57),Z7490,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨Z472,(R Z4694 u117 117),Z472,Z472⟩,⟨Z1221,Z5375,Z1221,Z1221⟩,⟨(R u76 Z2272 76),Z5855,(R u76 Z2272 76),(R u76 Z2272 76)⟩,(R (R u62 Z3194 62) u64 64)⟩,⟨⟨Z677,(R Z5011 u127 127),Z677,Z677⟩,⟨(R u93 Z1487 93),(R (R Z5487 u109 109) u127 127),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R (R Z2478 u40 40) u64 64),(R Z6226 u116 116),(R (R Z2478 u40 40) u64 64),(R (R Z2478 u40 40) u64 64)⟩,Z3481⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3805,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z897,(R Z5170 u109 109),Z897,Z897⟩,⟨(R u100 Z1859 100),Z5715,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u62 Z2777 62),Z6884,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4319 u32 32) u96 96),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1030,Z5296,Z1030,Z1030⟩,⟨(R u121 Z2119 121),(R Z5794 u109 109),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R u121 Z2964 121) u125 125),Z7629,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R Z515 u12 12),Z4919,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u121 Z1276 121),Z5401,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2310,(R Z5947 u116 116),Z2310,Z2310⟩,(R Z3235 u64 64)⟩,⟨⟨(R u7 Z707 7),Z5040,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1553,Z5506,Z1553,Z1553⟩,⟨(R u121 Z2542 121),Z6354,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3550⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3840,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z915,(R (R Z5195 u32 32) u96 96),Z915,Z915⟩,⟨Z1949,Z5741,Z1949,Z1949⟩,⟨Z2826,(R Z6957 u116 116),Z2826,Z2826⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R (R Z4447 u32 32) u96 96),(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨Z1103,Z5316,Z1103,Z1103⟩,⟨Z2185,Z5814,Z2185,Z2185⟩,⟨(R u57 Z3030 57),(R Z7852 u116 116),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u76 Z576 76),Z4950,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R Z1338 u92 92),(R (R Z5437 u32 32) u96 96),(R Z1338 u92 92),(R Z1338 u92 92)⟩,⟨(R u62 Z2367 62),Z6042,(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3351⟩,⟨⟨(R u71 Z746 71),Z5085,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1704 65),(R (R Z5611 u32 32) u96 96),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2611,Z6446,Z2611,Z2611⟩,Z3644⟩⟩,⟨⟨⟨(R u100 (R u76 Z185 76) 100),Z3879,(R u100 (R u76 Z185 76) 100),(R u100 (R u76 Z185 76) 100)⟩,⟨(R Z968 u87 87),(R (R Z5237 u32 32) u96 96),(R Z968 u87 87),(R Z968 u87 87)⟩,⟨(R u104 (R u71 Z2012 71) 104),Z5759,(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨Z2891,(R Z7225 u116 116),Z2891,Z2891⟩⟩,⟨⟨(R u65 Z422 65),Z4554,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u7 Z1135 7),(R (R Z5347 u32 32) u96 96),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2226,(R Z5835 u109 109),Z2226,Z2226⟩,(R Z3092 u64 64)⟩,⟨⟨(R Z625 u29 29),(R (R (R Z4983 u32 32) u96 96) u109 109),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨Z1387,Z5467,Z1387,Z1387⟩,⟨Z2413,Z6106,Z2413,Z2413⟩,Z3422⟩,⟨⟨Z811,(R (R Z5117 u32 32) u96 96),Z811,Z811⟩,⟨(R u100 Z1750 100),(R (R (R Z5627 u32 32) u96 96) u109 109),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨Z2659,Z6642,Z2659,Z2659⟩,Z3713⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3780,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z871,Z5152,Z871,Z871⟩,⟨(R u100 Z1799 100),(R (R (R Z5647 u32 32) u96 96) u117 117),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R Z2691 u36 36),Z6806,(R Z2691 u36 36),(R Z2691 u36 36)⟩⟩,⟨⟨(R Z297 u69 69),Z4226,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u28 Z990 28),Z5270,(R u28 Z990 28),(R u28 Z990 28)⟩,⟨(R u104 (R u100 Z2073 100) 104),Z5780,(R u104 (R u100 Z2073 100) 104),(R u104 (R u100 Z2073 100) 104)⟩,⟨(R u57 Z2947 57),(R Z7562 u116 116),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u76 Z478 76),(R (R Z4718 u117 117) u127 127),(R u76 Z478 76),(R u76 Z478 76)⟩,⟨(R (R Z1230 u87 87) u96 96),(R Z5381 u127 127),(R (R Z1230 u87 87) u96 96),(R (R Z1230 u87 87) u96 96)⟩,⟨(R u100 Z2276 100),(R Z5861 u127 127),(R u100 Z2276 100),(R u100 Z2276 100)⟩,(R u126 Z3203 126)⟩,⟨⟨Z683,Z5016,Z683,Z683⟩,⟨(R (R u93 Z1498 93) u125 125),Z5491,(R (R u93 Z1498 93) u125 125),(R (R u93 Z1498 93) u125 125)⟩,⟨(R u104 Z2489 104),Z6278,(R u104 Z2489 104),(R u104 Z2489 104)⟩,Z3503⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3818,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z903,Z5178,Z903,Z903⟩,⟨Z1879,Z5720,Z1879,Z1879⟩,⟨(R u62 Z2786 62),Z6888,(R u62 Z2786 62),(R u62 Z2786 62)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4427 u32 32) u96 96),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R (R Z1072 u69 69) u87 87) u117 117),Z5300,(R (R (R Z1072 u69 69) u87 87) u117 117),(R (R (R Z1072 u69 69) u87 87) u117 117)⟩,⟨Z2136,Z5800,Z2136,Z2136⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7674,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u76 Z522 76),Z4931,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1288,Z5409,Z1288,Z1288⟩,⟨Z2319,Z5974,Z2319,Z2319⟩,(R (R Z3315 u96 96) u127 127)⟩,⟨⟨(R u7 Z716 7),(R Z5056 u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u93 Z1591 93),(R (R Z5599 u32 32) u96 96),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2561,Z6378,Z2561,Z2561⟩,Z3568⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3860,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z938,Z5205,Z938,Z938⟩,⟨(R u104 Z1963 104),(R Z5746 u127 127),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨Z2843,Z6991,Z2843,Z2843⟩⟩,⟨⟨(R u71 Z368 71),(R (R (R Z4454 u32 32) u96 96) u117 117),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1112,Z5320,Z1112,Z1112⟩,⟨Z2189,(R Z5818 u109 109),Z2189,Z2189⟩,(R u57 Z3034 57)⟩,⟨⟨(R u76 Z583 76),Z4956,(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R u28 Z1342 28),(R (R Z5441 u32 32) u96 96),(R u28 Z1342 28),(R u28 Z1342 28)⟩,⟨(R u126 Z2390 126),Z6057,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3357⟩,⟨⟨Z758,Z5091,Z758,Z758⟩,⟨Z1718,(R (R Z5615 u32 32) u96 96),Z1718,Z1718⟩,⟨Z2620,Z6502,Z2620,Z2620⟩,Z3651⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3883,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z974,(R (R Z5241 u32 32) u96 96),Z974,Z974⟩,⟨(R u71 Z2019 71),(R Z5763 u109 109),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R Z2904 u40 40) u64 64),Z7262,(R (R Z2904 u40 40) u64 64),(R (R Z2904 u40 40) u64 64)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4590 u109 109),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u7 Z1143 7),(R (R (R Z5351 u32 32) u96 96) u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2238,Z5840,Z2238,Z2238⟩,(R (R Z3121 u92 92) u116 116)⟩,⟨⟨(R (R Z647 u69 69) u109 109),(R (R (R Z4987 u32 32) u96 96) u117 117),(R (R Z647 u69 69) u109 109),(R (R Z647 u69 69) u109 109)⟩,⟨(R Z1391 u92 92),(R Z5472 u127 127),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2434,Z6134,Z2434,Z2434⟩,Z3430⟩,⟨⟨(R u1 Z825 1),(R (R Z5121 u32 32) u96 96),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u100 Z1754 100),(R (R (R (R Z5631 u32 32) u96 96) u109 109) u127 127),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R Z2663 u116 116),Z6662,(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3739,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z843 65),(R (R (R Z5126 u32 32) u96 96) u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1763,(R (R Z5636 u32 32) u96 96),Z1763,Z1763⟩,⟨Z2670,(R Z6695 u116 116),Z2670,Z2670⟩⟩,⟨⟨Z268,Z4086,Z268,Z268⟩,⟨(R u28 Z979 28),(R (R (R Z5246 u32 32) u96 96) u127 127),(R u28 Z979 28),(R u28 Z979 28)⟩,⟨(R u104 Z2058 104),Z5768,(R u104 Z2058 104),(R u104 Z2058 104)⟩,⟨(R u57 Z2933 57),Z7337,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨Z450,(R Z4619 u127 127),Z450,Z450⟩,⟨Z1182,Z5368,Z1182,Z1182⟩,⟨Z2243,(R Z5847 u117 117),Z2243,Z2243⟩,(R u62 Z3181 62)⟩,⟨⟨Z657,(R Z5004 u109 109),Z657,Z657⟩,⟨(R u28 Z1403 28),(R Z5477 u117 117),(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨(R Z2452 u127 127),Z6170,(R Z2452 u127 127),(R Z2452 u127 127)⟩,Z3451⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3789,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z882,Z5159,Z882,Z882⟩,⟨(R u100 Z1846 100),(R (R (R Z5652 u32 32) u96 96) u127 127),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨Z2740,Z6835,Z2740,Z2740⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4262 u32 32) u96 96),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1017 u92 92),Z5279,(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨Z2083,(R (R Z5785 u117 117) u127 127),Z2083,Z2083⟩,⟨(R u121 Z2953 121),(R Z7586 u116 116),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z483,Z4910,Z483,Z483⟩,⟨(R u57 Z1239 57),(R Z5389 u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u100 (R u76 Z2283 76) 100),Z5866,(R u100 (R u76 Z2283 76) 100),(R u100 (R u76 Z2283 76) 100)⟩,(R u126 Z3208 126)⟩,⟨⟨Z699,(R Z5029 u109 109),Z699,Z699⟩,⟨(R u62 Z1520 62),Z5497,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u57 Z2509 57),Z6318,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3527⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3828,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z908,Z5184,Z908,Z908⟩,⟨(R (R (R Z1921 u69 69) u109 109) u117 117),(R Z5730 u109 109),(R (R (R Z1921 u69 69) u109 109) u117 117),(R (R (R Z1921 u69 69) u109 109) u117 117)⟩,⟨(R u126 Z2809 126),Z6894,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u7 Z337 7),(R (R (R Z4437 u32 32) u96 96) u109 109),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1081,(R Z5307 u117 117),Z1081,Z1081⟩,⟨Z2159,(R Z5807 u117 117),Z2159,Z2159⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z7732 u116 116),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z531,(R (R Z4939 u32 32) u96 96),Z531,Z531⟩,⟨(R u28 Z1300 28),(R Z5416 u127 127),(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨(R u62 Z2354 62),Z6002,(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3323⟩,⟨⟨(R u7 Z725 7),Z5071,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1692 65),(R (R (R Z5604 u32 32) u96 96) u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2582,Z6398,Z2582,Z2582⟩,Z3609⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3868,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z945,Z5216,Z945,Z945⟩,⟨(R u7 Z1992 7),(R Z5751 u127 127),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R (R Z2873 u87 87) u117 117) u127 127),(R Z7032 u116 116),(R (R (R Z2873 u87 87) u117 117) u127 127),(R (R (R Z2873 u87 87) u117 117) u127 127)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4462 u32 32) u96 96),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1123,(R Z5326 u127 127),Z1123,Z1123⟩,⟨Z2198,(R (R Z5824 u109 109) u117 117),Z2198,Z2198⟩,(R u121 Z3059 121)⟩,⟨⟨(R u76 Z594 76),Z4961,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1358,Z5459,Z1358,Z1358⟩,⟨Z2401,Z6078,Z2401,Z2401⟩,Z3384⟩,⟨⟨(R u76 Z785 76),Z5096,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R u100 Z1739 100),(R (R Z5620 u32 32) u96 96),(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨Z2637,Z6602,Z2637,Z2637⟩,Z3672⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3759,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u65 Z851 65),Z5142,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1789 u36 36),(R (R Z5640 u32 32) u96 96),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2677,(R Z6710 u116 116),Z2677,Z2677⟩⟩,⟨⟨Z288,Z4150,Z288,Z288⟩,⟨Z983,Z5261,Z983,Z983⟩,⟨(R u104 Z2064 104),Z5772,(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u57 Z2940 57),Z7428,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u76 Z467 76),(R (R Z4646 u109 109) u127 127),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1205,(R Z5372 u127 127),Z1205,Z1205⟩,⟨Z2269,(R Z5851 u127 127),Z2269,Z2269⟩,(R u62 Z3191 62)⟩,⟨⟨Z666,(R Z5008 u117 117),Z666,Z666⟩,⟨(R u93 Z1475 93),(R Z5481 u109 109),(R u93 Z1475 93),(R u93 Z1475 93)⟩,⟨Z2467,Z6206,Z2467,Z2467⟩,Z3470⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3800,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z892,(R Z5164 u127 127),Z892,Z892⟩,⟨(R u100 Z1853 100),Z5712,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨Z2745,Z6866,Z2745,Z2745⟩⟩,⟨⟨(R u7 Z316 7),Z4301,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R Z1021 u92 92) u116 116),(R Z5290 u109 109),(R (R Z1021 u92 92) u116 116),(R (R Z1021 u92 92) u116 116)⟩,⟨(R u57 Z2099 57),(R Z5790 u109 109),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u121 Z2961 121),Z7615,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z491,Z4915,Z491,Z491⟩,⟨(R u121 Z1270 121),(R (R Z5396 u109 109) u127 127),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u76 Z2287 76),(R (R Z5870 u117 117) u127 127),(R u76 Z2287 76),(R u76 Z2287 76)⟩,(R Z3232 u64 64)⟩,⟨⟨Z703,Z5036,Z703,Z703⟩,⟨(R u126 Z1544 126),(R Z5503 u117 117),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u57 Z2525 57),(R Z6342 u116 116),(R u57 Z2525 57),(R u57 Z2525 57)⟩,Z3545⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3835,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z912,(R Z5191 u127 127),Z912,Z912⟩,⟨Z1931,Z5736,Z1931,Z1931⟩,⟨(R u126 Z2816 126),(R Z6899 u116 116),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4443 u32 32) u96 96),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1098,(R Z5311 u127 127),Z1098,Z1098⟩,⟨Z2177,(R Z5811 u117 117),Z2177,Z2177⟩,⟨(R u57 Z3021 57),(R Z7842 u116 116),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z545,Z4945,Z545,Z545⟩,⟨Z1331,(R (R Z5434 u32 32) u96 96),Z1331,Z1331⟩,⟨(R u62 Z2362 62),Z6026,(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3335⟩,⟨⟨(R u71 Z740 71),(R Z5080 u109 109),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u65 Z1700 65),(R (R Z5608 u32 32) u96 96),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2607 u116 116),Z6426,(R Z2607 u116 116),(R Z2607 u116 116)⟩,Z3620⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u36 36),Z3876,(R (R Z166 u12 12) u36 36),(R (R Z166 u12 12) u36 36)⟩,⟨(R Z964 u87 87),Z5220,(R Z964 u87 87),(R Z964 u87 87)⟩,⟨(R u7 Z1997 7),Z5756,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2878,Z7216,Z2878,Z2878⟩⟩,⟨⟨(R u65 Z415 65),Z4527,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1127,(R (R (R Z5344 u32 32) u96 96) u109 109),Z1127,Z1127⟩,⟨Z2213,(R (R Z5832 u109 109) u117 117),Z2213,Z2213⟩,(R u28 Z3080 28)⟩,⟨⟨(R (R u76 Z598 76) u92 92),(R (R Z4980 u32 32) u96 96),(R (R u76 Z598 76) u92 92),(R (R u76 Z598 76) u92 92)⟩,⟨Z1384,(R Z5463 u127 127),Z1384,Z1384⟩,⟨Z2407,(R Z6094 u116 116),Z2407,Z2407⟩,Z3390⟩,⟨⟨(R u76 Z797 76),Z5100,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1744,(R (R (R Z5624 u32 32) u96 96) u127 127),Z1744,Z1744⟩,⟨Z2656,(R Z6622 u116 116),Z2656,Z2656⟩,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3775,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z859,Z5148,Z859,Z859⟩,⟨(R u100 Z1794 100),(R (R Z5644 u32 32) u96 96),(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨(R Z2687 u36 36),Z6761,(R Z2687 u36 36),(R Z2687 u36 36)⟩⟩,⟨⟨(R Z294 u69 69),(R (R Z4203 u32 32) u96 96),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u28 Z987 28),Z5266,(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R u104 Z2070 104),Z5776,(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨(R u57 Z2944 57),(R Z7499 u116 116),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨Z473,Z4702,Z473,Z473⟩,⟨Z1224,Z5377,Z1224,Z1224⟩,⟨(R u100 Z2273 100),(R Z5857 u117 117),(R u100 Z2273 100),(R u100 Z2273 100)⟩,(R u126 Z3200 126)⟩,⟨⟨Z678,(R Z5013 u109 109),Z678,Z678⟩,⟨(R (R u93 Z1495 93) u125 125),Z5488,(R (R u93 Z1495 93) u125 125),(R (R u93 Z1495 93) u125 125)⟩,⟨(R (R Z2480 u40 40) u64 64),Z6234,(R (R Z2480 u40 40) u64 64),(R (R Z2480 u40 40) u64 64)⟩,Z3489⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3806,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z899,Z5172,Z899,Z899⟩,⟨(R u104 (R u100 Z1862 100) 104),(R Z5716 u127 127),(R u104 (R u100 Z1862 100) 104),(R u104 (R u100 Z1862 100) 104)⟩,⟨(R u62 Z2780 62),Z6885,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u71 Z322 71),Z4350,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1044 u29 29),(R Z5297 u127 127),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R u121 Z2123 121),Z5796,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2965,(R Z7630 u116 116),Z2965,Z2965⟩⟩,⟨⟨(R Z518 u12 12),Z4921,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u121 Z1277 121),(R Z5402 u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2313,Z5958,Z2313,Z2313⟩,(R u126 Z3301 126)⟩,⟨⟨(R u7 Z710 7),Z5045,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1571,(R Z5507 u127 127),Z1571,Z1571⟩,⟨(R u121 Z2547 121),Z6366,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3559⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3854,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z916,Z5197,Z916,Z916⟩,⟨(R Z1950 u40 40),(R Z5743 u117 117),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨Z2827,Z6976,Z2827,Z2827⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4450 u32 32) u96 96),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1105,Z5317,Z1105,Z1105⟩,⟨Z2186,(R Z5815 u127 127),Z2186,Z2186⟩,(R u57 Z3031 57)⟩,⟨⟨(R u76 Z577 76),(R Z4951 u127 127),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨Z1339,(R (R Z5438 u32 32) u96 96),Z1339,Z1339⟩,⟨(R u62 Z2368 62),Z6046,(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3352⟩,⟨⟨(R u71 Z748 71),Z5086,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1706,(R (R Z5612 u32 32) u96 96),Z1706,Z1706⟩,⟨(R Z2612 u116 116),Z6462,(R Z2612 u116 116),(R Z2612 u116 116)⟩,Z3645⟩⟩,⟨⟨⟨(R u100 Z186 100),Z3880,(R u100 Z186 100),(R u100 Z186 100)⟩,⟨(R Z969 u87 87),(R (R Z5238 u32 32) u96 96),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R u104 (R u71 Z2013 71) 104),(R Z5760 u127 127),(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨(R (R Z2899 u40 40) u64 64),Z7244,(R (R Z2899 u40 40) u64 64),(R (R Z2899 u40 40) u64 64)⟩⟩,⟨⟨(R u65 Z424 65),Z4562,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u7 Z1137 7),(R (R (R Z5348 u32 32) u96 96) u117 117),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2233,(R (R Z5836 u109 109) u127 127),Z2233,Z2233⟩,(R Z3118 u116 116)⟩,⟨⟨(R u93 Z628 93),(R (R Z4984 u32 32) u96 96),(R u93 Z628 93),(R u93 Z628 93)⟩,⟨(R Z1388 u92 92),Z5468,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2417,Z6110,Z2417,Z2417⟩,Z3425⟩,⟨⟨(R u1 Z814 1),(R (R Z5118 u32 32) u96 96),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u100 Z1751 100),(R (R (R (R Z5628 u32 32) u96 96) u109 109) u117 117),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R Z2660 u116 116),(R Z6646 u116 116),(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z3715⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3782,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z873,(R Z5153 u117 117),Z873,Z873⟩,⟨Z1805,(R (R (R Z5648 u32 32) u96 96) u117 117),Z1805,Z1805⟩,⟨Z2720,Z6807,Z2720,Z2720⟩⟩,⟨⟨(R Z298 u69 69),(R Z4239 u117 117),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z997,Z5272,Z997,Z997⟩,⟨(R u104 (R u100 Z2074 100) 104),Z5781,(R u104 (R u100 Z2074 100) 104),(R u104 (R u100 Z2074 100) 104)⟩,⟨(R u57 Z2948 57),Z7563,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u76 Z479 76),Z4722,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R Z1231 u87 87),(R Z5382 u109 109),(R Z1231 u87 87),(R Z1231 u87 87)⟩,⟨(R u100 (R u76 Z2277 76) 100),(R Z5862 u127 127),(R u100 (R u76 Z2277 76) 100),(R u100 (R u76 Z2277 76) 100)⟩,(R u126 Z3204 126)⟩,⟨⟨Z687,(R Z5017 u117 117),Z687,Z687⟩,⟨(R (R u93 Z1499 93) u125 125),(R Z5493 u127 127),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u104 Z2495 104),(R Z6286 u116 116),(R u104 Z2495 104),(R u104 Z2495 104)⟩,Z3505⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3823,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z904,(R Z5179 u117 117),Z904,Z904⟩,⟨Z1894,Z5723,Z1894,Z1894⟩,⟨(R u62 Z2787 62),Z6889,(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨(R (R u71 (R Z333 u69 69) 71) u87 87),(R (R Z4430 u32 32) u96 96),(R (R u71 (R Z333 u69 69) 71) u87 87),(R (R u71 (R Z333 u69 69) 71) u87 87)⟩,⟨Z1076,Z5301,Z1076,Z1076⟩,⟨Z2145,Z5802,Z2145,Z2145⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7701,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u76 Z523 76),Z4934,(R u76 Z523 76),(R u76 Z523 76)⟩,⟨(R u28 Z1289 28),Z5410,(R u28 Z1289 28),(R u28 Z1289 28)⟩,⟨Z2320,Z5978,Z2320,Z2320⟩,Z3318⟩,⟨⟨(R u7 Z719 7),(R (R Z5060 u32 32) u96 96),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R (R Z1604 u87 87) u96 96) u127 127),(R (R (R Z5600 u32 32) u96 96) u109 109),(R (R (R Z1604 u87 87) u96 96) u127 127),(R (R (R Z1604 u87 87) u96 96) u127 127)⟩,⟨Z2563,Z6386,Z2563,Z2563⟩,Z3570⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3861,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z940,Z5206,Z940,Z940⟩,⟨(R u104 Z1965 104),(R Z5747 u117 117),(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨Z2848,Z7003,Z2848,Z2848⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),(R (R (R Z4455 u32 32) u96 96) u117 117),(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨Z1113,Z5321,Z1113,Z1113⟩,⟨Z2190,(R (R Z5819 u109 109) u117 117),Z2190,Z2190⟩,(R u121 Z3046 121)⟩,⟨⟨(R u76 Z585 76),Z4957,(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R u28 Z1344 28),(R (R (R Z5442 u32 32) u96 96) u127 127),(R u28 Z1344 28),(R u28 Z1344 28)⟩,⟨(R u126 Z2391 126),Z6059,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3359⟩,⟨⟨Z762,Z5092,Z762,Z762⟩,⟨Z1720,(R (R (R Z5616 u32 32) u96 96) u127 127),Z1720,Z1720⟩,⟨Z2623,Z6518,Z2623,Z2623⟩,Z3661⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3884,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u28 Z975 28),(R (R Z5242 u32 32) u96 96),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R u71 Z2021 71),(R (R Z5764 u109 109) u117 117),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u104 Z2914 104),(R Z7263 u116 116),(R u104 Z2914 104),(R u104 Z2914 104)⟩⟩,⟨⟨(R u65 Z431 65),Z4594,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u7 Z1145 7),Z5363,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2239,Z5841,Z2239,Z2239⟩,(R (R Z3123 u92 92) u116 116)⟩,⟨⟨Z652,(R (R Z4988 u32 32) u96 96),Z652,Z652⟩,⟨(R Z1392 u92 92),(R Z5473 u109 109),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R (R Z2448 u109 109) u127 127),Z6138,(R (R Z2448 u109 109) u127 127),(R (R Z2448 u109 109) u127 127)⟩,Z3443⟩,⟨⟨(R u1 Z827 1),(R (R Z5122 u32 32) u96 96),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1755,(R (R Z5632 u32 32) u96 96),Z1755,Z1755⟩,⟨(R Z2664 u116 116),(R Z6666 u116 116),(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3741,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z845 65),Z5138,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1765,(R (R (R Z5637 u32 32) u96 96) u127 127),Z1765,Z1765⟩,⟨Z2671,Z6698,Z2671,Z2671⟩⟩,⟨⟨Z269,Z4126,Z269,Z269⟩,⟨Z980,Z5258,Z980,Z980⟩,⟨(R u104 Z2059 104),Z5769,(R u104 Z2059 104),(R u104 Z2059 104)⟩,⟨(R u57 Z2935 57),Z7392,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨Z459,(R Z4623 u109 109),Z459,Z459⟩,⟨Z1195,(R Z5369 u117 117),Z1195,Z1195⟩,⟨Z2245,(R Z5848 u117 117),Z2245,Z2245⟩,(R u62 Z3182 62)⟩,⟨⟨Z658,Z5005,Z658,Z658⟩,⟨(R u28 Z1409 28),Z5478,(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨(R (R Z2453 u109 109) u127 127),Z6174,(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩,Z3456⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3793,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z885,Z5160,Z885,Z885⟩,⟨(R u100 Z1848 100),Z5708,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2741,Z6836,Z2741,Z2741⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z4263 u32 32) u96 96),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R (R Z1018 u92 92) u116 116),(R Z5281 u117 117),(R (R Z1018 u92 92) u116 116),(R (R Z1018 u92 92) u116 116)⟩,⟨(R u57 Z2086 57),Z5786,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2955 121),Z7601,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z484,Z4911,Z484,Z484⟩,⟨(R Z1256 u29 29),(R Z5390 u109 109),(R Z1256 u29 29),(R Z1256 u29 29)⟩,⟨(R u76 Z2284 76),(R Z5867 u127 127),(R u76 Z2284 76),(R u76 Z2284 76)⟩,(R u126 Z3209 126)⟩,⟨⟨Z700,(R Z5030 u109 109),Z700,Z700⟩,⟨(R u126 (R u93 Z1533 93) 126),(R Z5499 u117 117),(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨(R u57 Z2512 57),Z6322,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3530⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3829,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z909,Z5185,Z909,Z909⟩,⟨(R (R (R Z1922 u69 69) u109 109) u117 117),(R (R Z5731 u109 109) u127 127),(R (R (R Z1922 u69 69) u109 109) u117 117),(R (R (R Z1922 u69 69) u109 109) u117 117)⟩,⟨(R u126 Z2812 126),Z6895,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u7 Z339 7),(R (R (R Z4438 u32 32) u96 96) u109 109),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1082,(R Z5308 u117 117),Z1082,Z1082⟩,⟨Z2161,Z5808,Z2161,Z2161⟩,⟨Z3018,(R Z7828 u116 116),Z3018,Z3018⟩⟩,⟨⟨Z532,Z4941,Z532,Z532⟩,⟨(R u28 Z1302 28),(R Z5417 u127 127),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨(R u62 Z2356 62),Z6014,(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3326⟩,⟨⟨(R u71 Z733 71),(R (R Z5075 u32 32) u96 96),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u65 Z1694 65),(R (R Z5605 u32 32) u96 96),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2585,Z6402,Z2585,Z2585⟩,Z3610⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z3873,(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨Z947,Z5217,Z947,Z947⟩,⟨(R u7 Z1993 7),(R Z5752 u127 127),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R (R Z2875 u87 87) u117 117) u127 127),(R Z7036 u116 116),(R (R (R Z2875 u87 87) u117 117) u127 127),(R (R (R Z2875 u87 87) u117 117) u127 127)⟩⟩,⟨⟨(R u1 Z395 1),(R (R Z4463 u32 32) u96 96),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1124,(R (R Z5341 u32 32) u96 96),Z1124,Z1124⟩,⟨Z2207,(R Z5826 u109 109),Z2207,Z2207⟩,(R u121 Z3060 121)⟩,⟨⟨(R (R u76 Z595 76) u92 92),(R Z4962 u117 117),(R (R u76 Z595 76) u92 92),(R (R u76 Z595 76) u92 92)⟩,⟨Z1378,(R Z5460 u117 117),Z1378,Z1378⟩,⟨Z2402,Z6086,Z2402,Z2402⟩,Z3385⟩,⟨⟨Z788,Z5097,Z788,Z788⟩,⟨(R u100 Z1740 100),(R (R (R Z5621 u32 32) u96 96) u117 117),(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨Z2651,Z6606,Z2651,Z2651⟩,Z3675⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3760,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u65 Z853 65),Z5143,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1790 u36 36),(R (R Z5641 u32 32) u96 96),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨Z2679,Z6713,Z2679,Z2679⟩⟩,⟨⟨Z290,Z4170,Z290,Z290⟩,⟨(R u28 Z984 28),Z5262,(R u28 Z984 28),(R u28 Z984 28)⟩,⟨(R u104 (R u100 Z2067 100) 104),(R Z5773 u127 127),(R u104 (R u100 Z2067 100) 104),(R u104 (R u100 Z2067 100) 104)⟩,⟨(R u57 Z2941 57),Z7440,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u76 Z469 76),(R (R Z4647 u109 109) u127 127),(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R Z1207 u32 32),Z5373,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u100 Z2270 100),(R Z5852 u127 127),(R u100 Z2270 100),(R u100 Z2270 100)⟩,(R u62 Z3192 62)⟩,⟨⟨Z667,Z5009,Z667,Z667⟩,⟨(R u93 Z1484 93),(R Z5482 u109 109),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R (R Z2475 u40 40) u64 64),Z6218,(R (R Z2475 u40 40) u64 64),(R (R Z2475 u40 40) u64 64)⟩,Z3471⟩⟩,⟨⟨⟨Z35,Z3801,Z35,Z35⟩,⟨Z894,(R Z5166 u109 109),Z894,Z894⟩,⟨(R u104 (R u100 Z1855 100) 104),(R Z5713 u117 117),(R u104 (R u100 Z1855 100) 104),(R u104 (R u100 Z1855 100) 104)⟩,⟨Z2772,Z6878,Z2772,Z2772⟩⟩,⟨⟨(R u7 Z317 7),Z4303,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R Z1022 u92 92) u116 116),(R Z5294 u117 117),(R (R Z1022 u92 92) u116 116),(R (R Z1022 u92 92) u116 116)⟩,⟨(R u121 Z2112 121),(R Z5791 u109 109),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z2962 121),Z7627,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z493,Z4916,Z493,Z493⟩,⟨(R u121 Z1271 121),Z5398,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u100 (R u76 Z2288 76) 100),(R (R Z5871 u117 117) u127 127),(R u100 (R u76 Z2288 76) 100),(R u100 (R u76 Z2288 76) 100)⟩,(R Z3233 u64 64)⟩,⟨⟨Z704,Z5037,Z704,Z704⟩,⟨(R u126 Z1545 126),(R Z5504 u117 117),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u121 Z2535 121),Z6346,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3546⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3837,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z913,(R Z5192 u127 127),Z913,Z913⟩,⟨(R Z1945 u40 40),(R Z5739 u117 117),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u126 Z2818 126),Z6900,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4445 u32 32) u96 96),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1101,(R Z5312 u127 127),Z1101,Z1101⟩,⟨Z2180,(R Z5812 u117 117),Z2180,Z2180⟩,⟨(R u57 Z3022 57),(R Z7849 u116 116),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u76 Z573 76),Z4946,(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R Z1336 u92 92),(R (R (R Z5435 u32 32) u96 96) u109 109),(R Z1336 u92 92),(R Z1336 u92 92)⟩,⟨(R u62 Z2364 62),Z6030,(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3337⟩,⟨⟨(R u71 Z742 71),Z5082,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1701 65),(R (R (R Z5609 u32 32) u96 96) u109 109),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2608 u116 116),Z6434,(R Z2608 u116 116),(R Z2608 u116 116)⟩,Z3633⟩⟩,⟨⟨⟨(R u100 (R u76 Z182 76) 100),Z3877,(R u100 (R u76 Z182 76) 100),(R u100 (R u76 Z182 76) 100)⟩,⟨(R Z966 u87 87),(R Z5221 u127 127),(R Z966 u87 87),(R Z966 u87 87)⟩,⟨(R u104 (R u71 Z2007 71) 104),(R Z5757 u117 117),(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨Z2879,Z7223,Z2879,Z2879⟩⟩,⟨⟨(R u65 Z418 65),(R Z4539 u117 117),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1128,(R (R Z5345 u32 32) u96 96),Z1128,Z1128⟩,⟨Z2222,(R (R Z5833 u109 109) u117 117),Z2222,Z2222⟩,(R u28 Z3081 28)⟩,⟨⟨Z599,(R (R Z4981 u32 32) u96 96),Z599,Z599⟩,⟨Z1385,Z5464,Z1385,Z1385⟩,⟨Z2409,(R Z6095 u116 116),Z2409,Z2409⟩,Z3413⟩,⟨⟨(R u76 Z802 76),(R Z5101 u127 127),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z1746,(R (R (R Z5625 u32 32) u96 96) u109 109),Z1746,Z1746⟩,⟨Z2657,Z6626,Z2657,Z2657⟩,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3776,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z864,Z5150,Z864,Z864⟩,⟨(R u100 Z1796 100),(R (R Z5645 u32 32) u96 96),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R Z2689 u36 36),Z6793,(R Z2689 u36 36),(R Z2689 u36 36)⟩⟩,⟨⟨(R Z295 u69 69),Z4211,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u28 Z988 28),(R Z5267 u127 127),(R u28 Z988 28),(R u28 Z988 28)⟩,⟨(R u104 Z2071 104),Z5777,(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨(R u57 Z2945 57),(R Z7510 u116 116),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z476,(R Z4711 u117 117),Z476,Z476⟩,⟨Z1227,Z5379,Z1227,Z1227⟩,⟨Z2274,(R Z5858 u117 117),Z2274,Z2274⟩,(R u126 Z3201 126)⟩,⟨⟨Z679,Z5014,Z679,Z679⟩,⟨(R (R u93 Z1496 93) u125 125),Z5489,(R (R u93 Z1496 93) u125 125),(R (R u93 Z1496 93) u125 125)⟩,⟨(R u104 Z2485 104),Z6238,(R u104 Z2485 104),(R u104 Z2485 104)⟩,Z3493⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3808,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z901,Z5173,Z901,Z901⟩,⟨(R (R u100 Z1868 100) u116 116),(R Z5717 u109 109),(R (R u100 Z1868 100) u116 116),(R (R u100 Z1868 100) u116 116)⟩,⟨(R u62 Z2781 62),Z6886,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4365 u127 127),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1046,Z5298,Z1046,Z1046⟩,⟨(R u121 Z2125 121),Z5797,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7631,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z519,Z4922,Z519,Z519⟩,⟨(R u121 (R u93 Z1279 93) 121),Z5405,(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨Z2316,Z5962,Z2316,Z2316⟩,(R u126 Z3302 126)⟩,⟨⟨(R u7 Z713 7),Z5049,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R Z1574 u29 29) u32 32),(R Z5508 u127 127),(R (R Z1574 u29 29) u32 32),(R (R Z1574 u29 29) u32 32)⟩,⟨(R u121 Z2548 121),Z6370,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3560⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3858,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z917,Z5202,Z917,Z917⟩,⟨(R u104 Z1951 104),Z5744,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨Z2830,(R Z6980 u116 116),Z2830,Z2830⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4451 u32 32) u96 96),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1108,Z5318,Z1108,Z1108⟩,⟨Z2187,(R Z5816 u127 127),Z2187,Z2187⟩,(R u57 Z3032 57)⟩,⟨⟨(R u76 Z579 76),(R (R Z4953 u32 32) u96 96),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R Z1340 u92 92),(R (R (R Z5439 u32 32) u96 96) u117 117),(R Z1340 u92 92),(R Z1340 u92 92)⟩,⟨(R u126 Z2386 126),Z6050,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3353⟩,⟨⟨(R u71 Z749 71),(R Z5087 u127 127),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1712,(R (R (R Z5613 u32 32) u96 96) u117 117),Z1712,Z1712⟩,⟨Z2613,Z6470,Z2613,Z2613⟩,Z3647⟩⟩,⟨⟨⟨(R u100 (R u76 Z187 76) 100),Z3881,(R u100 (R u76 Z187 76) 100),(R u100 (R u76 Z187 76) 100)⟩,⟨Z970,(R (R (R Z5239 u32 32) u96 96) u109 109),Z970,Z970⟩,⟨(R u71 Z2016 71),(R Z5761 u109 109),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R Z2900 u64 64),(R Z7246 u116 116),(R Z2900 u64 64),(R Z2900 u64 64)⟩⟩,⟨⟨(R u65 Z427 65),Z4566,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u7 Z1139 7),(R (R Z5349 u32 32) u96 96),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2236,(R (R Z5837 u109 109) u127 127),Z2236,Z2236⟩,(R (R Z3119 u92 92) u116 116)⟩,⟨⟨(R u93 Z631 93),(R (R Z4985 u32 32) u96 96),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨(R Z1389 u92 92),(R Z5469 u117 117),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2418,Z6118,Z2418,Z2418⟩,Z3427⟩,⟨⟨(R u1 Z817 1),(R (R (R Z5119 u32 32) u96 96) u109 109),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u100 Z1752 100),(R (R (R Z5629 u32 32) u96 96) u109 109),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R Z2661 u116 116),Z6650,(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3784,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z875,Z5154,Z875,Z875⟩,⟨Z1808,(R (R (R (R Z5649 u32 32) u96 96) u117 117) u127 127),Z1808,Z1808⟩,⟨Z2722,Z6809,Z2722,Z2722⟩⟩,⟨⟨(R u7 Z302 7),Z4243,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z999,(R Z5273 u117 117),Z999,Z999⟩,⟨(R u104 (R u100 Z2075 100) 104),(R Z5782 u127 127),(R u104 (R u100 Z2075 100) 104),(R u104 (R u100 Z2075 100) 104)⟩,⟨(R u121 Z2949 121),Z7579,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u76 Z480 76),Z4904,(R u76 Z480 76),(R u76 Z480 76)⟩,⟨(R (R Z1232 u87 87) u96 96),Z5383,(R (R Z1232 u87 87) u96 96),(R (R Z1232 u87 87) u96 96)⟩,⟨(R u100 Z2279 100),(R Z5863 u117 117),(R u100 Z2279 100),(R u100 Z2279 100)⟩,(R u126 Z3205 126)⟩,⟨⟨Z689,Z5018,Z689,Z689⟩,⟨Z1500,Z5494,Z1500,Z1500⟩,⟨(R u104 Z2500 104),Z6294,(R u104 Z2500 104),(R u104 Z2500 104)⟩,Z3506⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3824,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z905,Z5180,Z905,Z905⟩,⟨Z1897,(R Z5724 u127 127),Z1897,Z1897⟩,⟨(R u62 Z2789 62),Z6890,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨Z334,(R (R Z4431 u32 32) u96 96),Z334,Z334⟩,⟨Z1077,(R Z5302 u127 127),Z1077,Z1077⟩,⟨Z2149,Z5804,Z2149,Z2149⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7703 u116 116),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u76 Z525 76),Z4935,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R u28 Z1290 28),(R Z5411 u127 127),(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨Z2321,Z5986,Z2321,Z2321⟩,Z3319⟩,⟨⟨(R u7 Z720 7),Z5062,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u1 Z1663 1),(R (R Z5601 u32 32) u96 96),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2572,Z6390,Z2572,Z2572⟩,Z3582⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3862,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z941,(R Z5207 u127 127),Z941,Z941⟩,⟨Z1975,(R Z5748 u117 117),Z1975,Z1975⟩,⟨Z2849,Z7024,Z2849,Z2849⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R (R Z4458 u32 32) u96 96),(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨Z1114,Z5322,Z1114,Z1114⟩,⟨Z2191,(R Z5820 u109 109),Z2191,Z2191⟩,(R u121 Z3047 121)⟩,⟨⟨(R u76 Z587 76),(R Z4958 u109 109),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R u28 Z1346 28),Z5454,(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨(R u126 Z2393 126),Z6066,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3372⟩,⟨⟨Z773,Z5093,Z773,Z773⟩,⟨Z1729,(R (R (R Z5617 u32 32) u96 96) u109 109),Z1729,Z1729⟩,⟨Z2632,Z6529,Z2632,Z2632⟩,Z3668⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3885,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z976,(R (R (R Z5243 u32 32) u96 96) u117 117),Z976,Z976⟩,⟨(R u71 Z2022 71),(R Z5765 u109 109),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u104 Z2920 104),(R Z7276 u116 116),(R u104 Z2920 104),(R u104 Z2920 104)⟩⟩,⟨⟨Z436,(R Z4606 u117 117),Z436,Z436⟩,⟨(R u7 Z1146 7),Z5364,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2240,(R Z5843 u117 117),Z2240,Z2240⟩,(R u62 (R u57 Z3125 57) 62)⟩,⟨⟨Z653,(R (R Z4989 u32 32) u96 96),Z653,Z653⟩,⟨Z1393,Z5474,Z1393,Z1393⟩,⟨(R Z2449 u109 109),Z6154,(R Z2449 u109 109),(R Z2449 u109 109)⟩,Z3445⟩,⟨⟨(R u1 Z828 1),(R (R (R Z5123 u32 32) u96 96) u117 117),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1756,(R (R Z5633 u32 32) u96 96),Z1756,Z1756⟩,⟨Z2665,Z6670,Z2665,Z2665⟩,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3756,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z847 65),(R Z5140 u109 109),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1787 u36 36),(R (R Z5638 u32 32) u96 96),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2673,(R Z6702 u116 116),Z2673,Z2673⟩⟩,⟨⟨Z270,(R (R Z4138 u32 32) u96 96),Z270,Z270⟩,⟨(R u28 Z981 28),Z5259,(R u28 Z981 28),(R u28 Z981 28)⟩,⟨(R u104 (R u100 Z2061 100) 104),(R Z5770 u117 117),(R u104 (R u100 Z2061 100) 104),(R u104 (R u100 Z2061 100) 104)⟩,⟨(R u57 Z2938 57),Z7412,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨Z460,(R (R Z4635 u109 109) u117 117),Z460,Z460⟩,⟨Z1198,Z5370,Z1198,Z1198⟩,⟨Z2248,(R (R Z5849 u117 117) u127 127),Z2248,Z2248⟩,(R u62 Z3183 62)⟩,⟨⟨Z663,Z5006,Z663,Z663⟩,⟨(R (R u28 (R Z1415 u12 12) 28) u32 32),Z5479,(R (R u28 (R Z1415 u12 12) 28) u32 32),(R (R u28 (R Z1415 u12 12) 28) u32 32)⟩,⟨Z2454,Z6178,Z2454,Z2454⟩,Z3458⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3795,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z887,Z5162,Z887,Z887⟩,⟨(R u104 (R u100 Z1849 100) 104),(R Z5709 u109 109),(R u104 (R u100 Z1849 100) 104),(R u104 (R u100 Z1849 100) 104)⟩,⟨Z2743,(R Z6837 u116 116),Z2743,Z2743⟩⟩,⟨⟨(R u7 Z309 7),Z4278,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R Z1019 u116 116),Z5283,(R Z1019 u116 116),(R Z1019 u116 116)⟩,⟨(R u57 Z2089 57),(R Z5787 u127 127),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2956 121),Z7602,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z485,(R Z4913 u109 109),Z485,Z485⟩,⟨(R u121 Z1265 121),(R Z5392 u109 109),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u100 Z2285 100),(R Z5868 u127 127),(R u100 Z2285 100),(R u100 Z2285 100)⟩,(R u126 (R Z3210 u125 125) 126)⟩,⟨⟨Z701,(R Z5031 u109 109),Z701,Z701⟩,⟨(R u126 (R u93 Z1535 93) 126),Z5500,(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨(R u57 Z2518 57),Z6326,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3531⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3830,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z910,(R Z5187 u117 117),Z910,Z910⟩,⟨(R (R (R Z1923 u69 69) u109 109) u117 117),Z5733,(R (R (R Z1923 u69 69) u109 109) u117 117),(R (R (R Z1923 u69 69) u109 109) u117 117)⟩,⟨(R u126 Z2813 126),Z6897,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u7 Z340 7),(R (R (R Z4439 u32 32) u96 96) u109 109),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1087,(R (R Z5309 u117 117) u127 127),Z1087,Z1087⟩,⟨Z2162,Z5809,Z2162,Z2162⟩,⟨(R u57 Z3019 57),(R Z7830 u116 116),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z535,Z4942,Z535,Z535⟩,⟨Z1305,(R (R Z5432 u32 32) u96 96),Z1305,Z1305⟩,⟨(R u62 Z2358 62),Z6018,(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3327⟩,⟨⟨(R u71 Z736 71),Z5078,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u65 Z1695 65),(R (R Z5606 u32 32) u96 96),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2586,Z6418,Z2586,Z2586⟩,Z3611⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3874,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z952,(R Z5218 u117 117),Z952,Z952⟩,⟨(R u7 Z1995 7),Z5754,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R Z2876 u87 87) u127 127),Z7112,(R (R Z2876 u87 87) u127 127),(R (R Z2876 u87 87) u127 127)⟩⟩,⟨⟨(R u1 Z398 1),(R (R (R Z4466 u32 32) u96 96) u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1125,(R (R Z5342 u32 32) u96 96),Z1125,Z1125⟩,⟨Z2210,(R Z5830 u109 109),Z2210,Z2210⟩,(R Z3069 u127 127)⟩,⟨⟨(R (R u76 Z596 76) u92 92),Z4963,(R (R u76 Z596 76) u92 92),(R (R u76 Z596 76) u92 92)⟩,⟨Z1379,Z5461,Z1379,Z1379⟩,⟨Z2404,Z6089,Z2404,Z2404⟩,Z3386⟩,⟨⟨(R u76 Z791 76),(R Z5098 u117 117),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R u100 Z1741 100),(R (R Z5622 u32 32) u96 96),(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨Z2652,Z6614,Z2652,Z2652⟩,Z3677⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3762,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z854 65),Z5145,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1791,(R (R (R Z5642 u32 32) u96 96) u127 127),Z1791,Z1791⟩,⟨Z2681,Z6718,Z2681,Z2681⟩⟩,⟨⟨Z291,Z4179,Z291,Z291⟩,⟨(R u28 Z985 28),(R Z5264 u117 117),(R u28 Z985 28),(R u28 Z985 28)⟩,⟨(R u104 (R u100 Z2068 100) 104),Z5774,(R u104 (R u100 Z2068 100) 104),(R u104 (R u100 Z2068 100) 104)⟩,⟨(R u57 Z2942 57),(R Z7484 u116 116),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u76 Z470 76),Z4666,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1220,(R Z5374 u109 109),Z1220,Z1220⟩,⟨Z2271,Z5854,Z2271,Z2271⟩,(R u62 Z3193 62)⟩,⟨⟨Z675,Z5010,Z675,Z675⟩,⟨(R u93 Z1485 93),(R Z5483 u109 109),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R Z2477 u64 64),Z6222,(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3472⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3803,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z895,(R (R Z5168 u109 109) u117 117),Z895,Z895⟩,⟨(R u104 (R u100 Z1857 100) 104),Z5714,(R u104 (R u100 Z1857 100) 104),(R u104 (R u100 Z1857 100) 104)⟩,⟨(R u62 Z2774 62),(R Z6883 u116 116),(R u62 Z2774 62),(R u62 Z2774 62)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4318 u32 32) u96 96),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1023,Z5295,Z1023,Z1023⟩,⟨(R u121 Z2117 121),(R Z5793 u109 109),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z2963 121),(R Z7628 u116 116),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R Z514 u12 12),Z4918,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u121 (R u93 Z1274 93) 121),Z5400,(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨Z2304,(R Z5872 u127 127),Z2304,Z2304⟩,(R Z3234 u64 64)⟩,⟨⟨Z705,Z5039,Z705,Z705⟩,⟨(R u126 Z1546 126),(R (R Z5505 u117 117) u127 127),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u121 Z2541 121),Z6350,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3547⟩⟩,⟨⟨⟨Z87,Z3839,Z87,Z87⟩,⟨Z914,Z5193,Z914,Z914⟩,⟨(R Z1948 u40 40),Z5740,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨Z2825,Z6926,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4446 u32 32) u96 96),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1102,(R (R Z5314 u32 32) u96 96),Z1102,Z1102⟩,⟨Z2183,(R (R Z5813 u117 117) u127 127),Z2183,Z2183⟩,⟨(R u57 Z3029 57),(R Z7851 u116 116),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u76 Z574 76),Z4949,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R Z1337 u92 92),(R (R Z5436 u32 32) u96 96),(R Z1337 u92 92),(R Z1337 u92 92)⟩,⟨(R u62 Z2365 62),Z6038,(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3341⟩,⟨⟨(R u71 Z745 71),Z5083,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1703 65),(R (R Z5610 u32 32) u96 96),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2610 u116 116),(R Z6442 u116 116),(R Z2610 u116 116),(R Z2610 u116 116)⟩,Z3642⟩⟩,⟨⟨⟨(R u76 Z184 76),Z3878,(R u76 Z184 76),(R u76 Z184 76)⟩,⟨Z967,(R (R Z5236 u32 32) u96 96),Z967,Z967⟩,⟨(R u104 (R u71 Z2010 71) 104),Z5758,(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨Z2885,Z7224,Z2885,Z2885⟩⟩,⟨⟨(R u65 Z421 65),Z4543,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u7 Z1132 7),(R (R Z5346 u32 32) u96 96),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2224,(R (R (R Z5834 u109 109) u117 117) u127 127),Z2224,Z2224⟩,(R u28 Z3091 28)⟩,⟨⟨(R Z620 u29 29),(R (R Z4982 u32 32) u96 96),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨Z1386,Z5466,Z1386,Z1386⟩,⟨Z2411,Z6098,Z2411,Z2411⟩,Z3417⟩,⟨⟨(R Z808 u96 96),(R (R Z5116 u32 32) u96 96),(R Z808 u96 96),(R Z808 u96 96)⟩,⟨(R u100 Z1749 100),(R (R (R Z5626 u32 32) u96 96) u109 109),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨Z2658,Z6638,Z2658,Z2658⟩,Z3712⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3778,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z869,Z5151,Z869,Z869⟩,⟨(R u100 Z1797 100),(R (R (R Z5646 u32 32) u96 96) u127 127),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R Z2690 u36 36),(R Z6804 u116 116),(R Z2690 u36 36),(R Z2690 u36 36)⟩⟩,⟨⟨(R Z296 u69 69),Z4214,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z989,Z5268,Z989,Z989⟩,⟨(R u104 Z2072 104),(R Z5779 u117 117),(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨(R u57 Z2946 57),(R Z7520 u116 116),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u76 Z477 76),(R Z4715 u117 117),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R (R Z1229 u87 87) u96 96),Z5380,(R (R Z1229 u87 87) u96 96),(R (R Z1229 u87 87) u96 96)⟩,⟨(R u76 Z2275 76),Z5860,(R u76 Z2275 76),(R u76 Z2275 76)⟩,(R u126 Z3202 126)⟩,⟨⟨Z680,Z5015,Z680,Z680⟩,⟨(R (R u93 Z1497 93) u125 125),(R Z5490 u117 117),(R (R u93 Z1497 93) u125 125),(R (R u93 Z1497 93) u125 125)⟩,⟨Z2487,Z6262,Z2487,Z2487⟩,Z3498⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3809,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z902,Z5176,Z902,Z902⟩,⟨Z1871,Z5718,Z1871,Z1871⟩,⟨(R u62 Z2783 62),Z6887,(R u62 Z2783 62),(R u62 Z2783 62)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4426 u32 32) u96 96),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u93 Z1054 93),(R Z5299 u117 117),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R Z2131 u109 109),Z5799,(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7641 u116 116),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u76 Z520 76),(R (R Z4924 u32 32) u96 96),(R u76 Z520 76),(R u76 Z520 76)⟩,⟨(R u121 (R u93 Z1280 93) 121),Z5406,(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨Z2318,Z5970,Z2318,Z2318⟩,(R u126 Z3304 126)⟩,⟨⟨(R u7 Z714 7),Z5054,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1578 u32 32),(R (R Z5598 u32 32) u96 96),(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨Z2560,Z6374,Z2560,Z2560⟩,Z3566⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3859,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z926,(R Z5204 u117 117),Z926,Z926⟩,⟨(R u104 Z1954 104),Z5745,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨Z2836,(R Z6990 u116 116),Z2836,Z2836⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R (R (R Z4453 u32 32) u96 96) u117 117),(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨Z1109,(R Z5319 u109 109),Z1109,Z1109⟩,⟨Z2188,(R Z5817 u109 109),Z2188,Z2188⟩,(R u57 Z3033 57)⟩,⟨⟨(R u76 Z581 76),Z4955,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1341,(R (R Z5440 u32 32) u96 96),Z1341,Z1341⟩,⟨(R u126 Z2388 126),Z6054,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3355⟩,⟨⟨(R u71 Z751 71),(R (R Z5089 u32 32) u96 96),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1717,(R (R Z5614 u32 32) u96 96),Z1717,Z1717⟩,⟨Z2619,Z6478,Z2619,Z2619⟩,Z3649⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3882,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u28 Z972 28),(R (R Z5240 u32 32) u96 96),(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R u71 Z2018 71),(R Z5762 u109 109),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R Z2902 u40 40) u64 64),Z7261,(R (R Z2902 u40 40) u64 64),(R (R Z2902 u40 40) u64 64)⟩⟩,⟨⟨(R u65 Z428 65),Z4582,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u7 Z1141 7),(R (R Z5350 u32 32) u96 96),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2237,Z5838,Z2237,Z2237⟩,(R Z3120 u92 92)⟩,⟨⟨(R u93 Z637 93),(R (R Z4986 u32 32) u96 96),(R u93 Z637 93),(R u93 Z637 93)⟩,⟨(R Z1390 u92 92),Z5470,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2432,Z6122,Z2432,Z2432⟩,Z3428⟩,⟨⟨(R u1 Z823 1),(R (R Z5120 u32 32) u96 96),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u100 Z1753 100),(R (R (R Z5630 u32 32) u96 96) u109 109),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R Z2662 u116 116),Z6661,(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3786,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z877,Z5155,Z877,Z877⟩,⟨Z1817,(R (R Z5650 u32 32) u96 96),Z1817,Z1817⟩,⟨Z2731,Z6814,Z2731,Z2731⟩⟩,⟨⟨(R u7 Z304 7),Z4247,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1002,Z5274,Z1002,Z1002⟩,⟨(R u104 Z2076 104),(R Z5783 u117 117),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u121 Z2951 121),Z7584,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u76 Z481 76),Z4905,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R (R Z1233 u87 87) u96 96),Z5387,(R (R Z1233 u87 87) u96 96),(R (R Z1233 u87 87) u96 96)⟩,⟨(R u76 Z2281 76),(R Z5864 u117 117),(R u76 Z2281 76),(R u76 Z2281 76)⟩,(R u126 Z3206 126)⟩,⟨⟨Z691,Z5019,Z691,Z691⟩,⟨(R u62 Z1518 62),(R Z5495 u117 117),(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨Z2503,Z6298,Z2503,Z2503⟩,Z3517⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3826,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z906,Z5181,Z906,Z906⟩,⟨(R (R Z1919 u69 69) u109 109),(R Z5725 u109 109),(R (R Z1919 u69 69) u109 109),(R (R Z1919 u69 69) u109 109)⟩,⟨(R u62 Z2790 62),Z6892,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4434 u32 32) u96 96),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1078,(R Z5303 u117 117),Z1078,Z1078⟩,⟨Z2151,Z5805,Z2151,Z2151⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7728 u116 116),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u76 Z526 76),(R Z4936 u127 127),(R u76 Z526 76),(R u76 Z526 76)⟩,⟨(R u28 Z1291 28),(R (R Z5414 u117 117) u127 127),(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2348,Z5994,Z2348,Z2348⟩,Z3321⟩,⟨⟨(R u7 Z722 7),Z5067,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u1 Z1666 1),(R (R Z5602 u32 32) u96 96),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2576,(R Z6394 u116 116),Z2576,Z2576⟩,Z3583⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3863,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z942,(R (R Z5209 u32 32) u96 96),Z942,Z942⟩,⟨Z1977,(R (R Z5749 u117 117) u127 127),Z1977,Z1977⟩,⟨Z2850,Z7026,Z2850,Z2850⟩⟩,⟨⟨Z387,(R (R Z4459 u32 32) u96 96),Z387,Z387⟩,⟨Z1119,Z5324,Z1119,Z1119⟩,⟨Z2194,(R Z5821 u109 109),Z2194,Z2194⟩,(R u121 Z3048 121)⟩,⟨⟨(R u76 Z590 76),Z4959,(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R u28 Z1347 28),(R Z5456 u109 109),(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨(R u126 Z2394 126),Z6070,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3375⟩,⟨⟨(R (R Z779 u12 12) u32 32),(R Z5094 u109 109),(R (R Z779 u12 12) u32 32),(R (R Z779 u12 12) u32 32)⟩,⟨Z1730,(R (R Z5618 u32 32) u96 96),Z1730,Z1730⟩,⟨Z2634,Z6570,Z2634,Z2634⟩,Z3670⟩⟩,⟨⟨⟨Z247,(R (R Z4070 u32 32) u96 96),Z247,Z247⟩,⟨Z977,(R (R Z5244 u32 32) u96 96),Z977,Z977⟩,⟨(R u71 Z2023 71),(R Z5766 u109 109),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u104 Z2924 104),Z7287,(R u104 Z2924 104),(R u104 Z2924 104)⟩⟩,⟨⟨Z440,(R Z4607 u117 117),Z440,Z440⟩,⟨(R u7 Z1148 7),(R Z5365 u109 109),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2241,Z5845,Z2241,Z2241⟩,(R u62 (R u57 Z3129 57) 62)⟩,⟨⟨Z654,(R (R (R Z4990 u32 32) u96 96) u127 127),Z654,Z654⟩,⟨(R u28 Z1396 28),Z5475,(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨(R (R Z2450 u109 109) u127 127),Z6158,(R (R Z2450 u109 109) u127 127),(R (R Z2450 u109 109) u127 127)⟩,Z3446⟩,⟨⟨Z833,(R (R Z5124 u32 32) u96 96),Z833,Z833⟩,⟨Z1757,(R (R (R Z5634 u32 32) u96 96) u117 117),Z1757,Z1757⟩,⟨Z2667,Z6690,Z2667,Z2667⟩,Z3737⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35896 ok35896)
