import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1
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
private def s37118 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178841) (lf 1071931485487693832) (lf 57349)) (node (lf 12013887651) (lf 1026920777309929496) (lf 1071975465952804952) (lf 12013887651)) (node (lf 55530505183301) (lf 1026920779055136822) (lf 55530505183301) (lf 55530505183301)) (node (lf 134155788124324) (lf 1103483073842315286) (lf 134155788124324) (lf 134155788124324))) (node (node (lf 109960357789828) (lf 136348502523928) (lf 6494001592850987663380) (lf 109960357789828)) (node (lf 96218878664867) (lf 6641602571436743295004) (lf 96218878664867) (lf 96218878664867)) (node (lf 58829979607107) (lf 1080980466318344256) (lf 58829979607107) (lf 58829979607107)) (node (lf 62129856716849) (lf 1130514568553513002) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1812111379) (lf 109960223064128) (lf 6789149501329412243482) (lf 1812111379)) (node (lf 1466419) (lf 7822230229749414133804) (lf 1466419) (lf 1466419)) (node (lf 1744981) (lf 9150566957436944203852) (lf 1744981) (lf 1744981)) (node (lf 1810621) (lf 16442523728) (lf 1810621) (lf 1810621))) (node (node (lf 50031738724379) (lf 1117018060974129252) (lf 91264834388006) (lf 50031738724379)) (node (lf 66524816023607) (lf 8412634130898297126964) (lf 66524816023607) (lf 66524816023607)) (node (lf 1117012018962530504) (lf 1103472077786349576) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 3260711) (lf 738665110377365512) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1204359) (lf 3457381) (lf 8781316788803793485836) (lf 1204359)) (node (lf 810742502000967812) (lf 125351036977176) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 117111478853765) (lf 8456241210) (lf 117111478853765) (lf 117111478853765)) (node (lf 1108016365720846502) (lf 1130507970409906202) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 80999653353768227677749252) (lf 963864884028997643) (lf 855765300040679444) (lf 80999653353768227677749252)) (node (lf 103915728511147) (lf 819740902544556060) (lf 103915728511147) (lf 103915728511147)) (node (lf 44535388921869) (lf 1035953265466703936) (lf 44535388921869) (lf 44535388921869)) (node (lf 2007267) (lf 134701986414640) (lf 2007267) (lf 2007267))) (node (node (lf 83418980732527781374738436) (lf 136347495432203) (lf 747687705076613156) (lf 83418980732527781374738436)) (node (lf 1387139475112755220) (lf 963864884029161516) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 9003002018649834406084) (lf 1026937271729553492) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3227907) (lf 6124949611188743929864) (lf 3227907) (lf 3227907))) (node (node (lf 156132597514260) (lf 136347898544135) (lf 7969849220534656024624) (lf 156132597514260)) (node (lf 136351858475188) (lf 9150566944242804670516) (lf 136351858475188) (lf 136351858475188)) (node (lf 14832853205) (lf 1130522262853320712) (lf 14832853205) (lf 14832853205)) (node (lf 3424565) (lf 6494019600652427411464) (lf 3424565) (lf 3424565)))) (node (node (node (lf 2483134469) (lf 3391859) (lf 6494001588452941152268) (lf 2483134469)) (node (lf 3288653861) (lf 1026932871938015256) (lf 3288653861) (lf 3288653861)) (node (lf 98531217821735768226848774) (lf 117656200593466) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 7047258185) (lf 1103486373316771876) (lf 7047258185) (lf 7047258185))) (node (node (lf 647215) (lf 100064886734902) (lf 7969687076654419230742) (lf 647215)) (node (lf 4228259887) (lf 8412616103305648078876) (lf 4228259887) (lf 4228259887)) (node (lf 7449747535) (lf 7896125307828606435400) (lf 7449747535) (lf 7449747535)) (node (lf 2007253) (lf 1103512762938409016) (lf 2007253) (lf 2007253))) (node (node (lf 30238247673875) (lf 981896878281670732) (lf 882795693897973796) (lf 30238247673875)) (node (lf 34638307680295) (lf 981879285223211052) (lf 34638307680295) (lf 34638307680295)) (node (lf 122610110881943) (lf 1035945570495938646) (lf 122610110881943) (lf 122610110881943)) (node (lf 3293453) (lf 7010429355525432049672) (lf 3293453) (lf 3293453))) (node (node (lf 103914386137229) (lf 1080949679992307736) (lf 909828286778523704) (lf 103914386137229)) (node (lf 35738356244535) (lf 963870381587251254) (lf 35738356244535) (lf 35738356244535)) (node (lf 105785658223678075989245982) (lf 1130511268005314572) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3350935) (lf 828737103596027912) (lf 3350935) (lf 3350935)))) (node (node (node (lf 73735) (lf 98965375057944) (lf 8781559983183671934988) (lf 73735)) (node (lf 3825606665) (lf 1117010363385823256) (lf 3825606665) (lf 3825606665)) (node (lf 48933166948361) (lf 963880277192015936) (lf 48933166948361) (lf 48933166948361)) (node (lf 69826572574767) (lf 1103483074916057126) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 7600842271574581133446) (lf 116557292929082) (lf 855766397270605846) (lf 7600842271574581133446)) (node (lf 16040452263) (lf 963856090620674076) (lf 16040452263) (lf 16040452263)) (node (lf 12396716465226540187664) (lf 9150611991234194735176) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 16577781943) (lf 134703328591940) (lf 16577781943) (lf 16577781943))) (node (node (lf 7896026205551422750854) (lf 1035945568885194763) (lf 7010591501604692099110) (lf 7896026205551422750854)) (node (lf 100617327796375) (lf 98964502691892) (lf 100617327796375) (lf 100617327796375)) (node (lf 66526426865737) (lf 1035953267077333092) (lf 66526426865737) (lf 66526426865737)) (node (lf 3326231) (lf 8191029983444245594120) (lf 3326231) (lf 3326231))) (node (node (lf 12819095703) (lf 98960341893144) (lf 107757508804676) (lf 12819095703)) (node (lf 105015575691422) (lf 1080963973643763766) (lf 105015575691422) (lf 105015575691422)) (node (lf 15369789635) (lf 1103483073708097556) (lf 15369789635) (lf 15369789635)) (node (lf 3244363) (lf 909801896486158344) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 155655) (lf 3473755) (lf 6124985642184786214924) (lf 155655)) (node (lf 55528894275619) (lf 1116992771199516696) (lf 55528894275619) (lf 55528894275619)) (node (lf 97926681079912863791333380) (lf 1080963974583681078) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 57731273252903) (lf 137998776270870) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 106507) (lf 85766202163211) (lf 6494019607249497178132) (lf 106507)) (node (lf 94569476931722) (lf 774704906270769180) (lf 94569476931722) (lf 94569476931722)) (node (lf 99740291233317385788735498) (lf 1026938369496236096) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16175186096) (lf 138000118644778) (lf 16175186096) (lf 16175186096))) (node (node (lf 12013707411) (lf 117657073008704) (lf 8191102050933888303130) (lf 12013707411)) (node (lf 3959873587) (lf 819749694074175532) (lf 3959873587) (lf 3959873587)) (node (lf 1531272257522515988) (lf 9150666036628746534988) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 8523604031) (lf 1130525566756962392) (lf 8523604031) (lf 8523604031))) (node (node (lf 85232590831888008332066826) (lf 1080990363466727526) (lf 8781559997477323096102) (lf 85232590831888008332066826)) (node (lf 4362543157) (lf 8043735278220454035508) (lf 4362543157) (lf 4362543157)) (node (lf 1558297154224275530) (lf 1103478674856214536) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3522857) (lf 8191093033839028895752) (lf 3522857) (lf 3522857)))) (node (node (node (lf 1335435) (lf 3408231) (lf 7231799293808627335180) (lf 1335435)) (node (lf 8412526040113556504708) (lf 136347495432216) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 125907840311429) (lf 1035937872303685690) (lf 125907840311429) (lf 125907840311429)) (node (lf 7047274597) (lf 137999044706330) (lf 7047274597) (lf 7047274597))) (node (node (lf 81000834017453136196747268) (lf 819754097288069172) (lf 7969876226739257507860) (lf 81000834017453136196747268)) (node (lf 103915728511141) (lf 1116978477548388380) (lf 103915728511141) (lf 103915728511141)) (node (lf 112713566560397) (lf 125352782102592) (lf 112713566560397) (lf 112713566560397)) (node (lf 2023651) (lf 1130507972423172152) (lf 2023651) (lf 2023651))) (node (node (lf 117110136283283) (lf 9329164352) (lf 6789194542823244169252) (lf 117110136283283)) (node (lf 103916265447573) (lf 94565114052652) (lf 103916265447573) (lf 103916265447573)) (node (lf 9003002018649834291348) (lf 1035944470984310868) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3350935) (lf 7231754255613330292744) (lf 3350935) (lf 3350935))) (node (node (lf 10537361557) (lf 774704900767711256) (lf 7969903263730184568880) (lf 10537361557)) (node (lf 16644513972) (lf 1026919679543509044) (lf 16644513972) (lf 16644513972)) (node (lf 1810637) (lf 1130534357481406472) (lf 1810637) (lf 1810637)) (node (lf 3359031) (lf 7453250292487068925960) (lf 3359031) (lf 3359031)))) (node (node (node (lf 4630814725) (lf 3375481) (lf 7453250294686092181516) (lf 4630814725)) (node (lf 3825606695) (lf 963886874261880856) (lf 3825606695) (lf 3825606695)) (node (lf 48933166964805) (lf 1080983764853276730) (lf 48933166964805) (lf 48933166964805)) (node (lf 8121032777) (lf 137999715713060) (lf 8121032777) (lf 8121032777))) (node (node (lf 1302673) (lf 981884783653765174) (lf 6789149499130388987926) (lf 1302673)) (node (lf 7449468971) (lf 900805695837372444) (lf 7449468971) (lf 7449468971)) (node (lf 6375989319) (lf 7896161336625625464904) (lf 6375989319) (lf 6375989319)) (node (lf 8121147495) (lf 1130514569895690302) (lf 8121147495) (lf 8121147495))) (node (node (lf 47832447000599) (lf 1026937272333533268) (lf 972867685371740196) (lf 47832447000599)) (node (lf 93696104730989123407855654) (lf 1080958476085968940) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 999917878962176150) (lf 1117010363788755030) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 3244303) (lf 666607517010395144) (lf 3244303) (lf 3244303))) (node (node (lf 4228112411) (lf 94561892663320) (lf 1071957873766760504) (lf 4228112411)) (node (lf 34638576148527) (lf 100062672142390) (lf 34638576148527) (lf 34638576148527)) (node (lf 14967038111) (lf 1130522263121756172) (lf 14967038111) (lf 14967038111)) (node (lf 3195205) (lf 855758700689211400) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1122439) (lf 109960223064088) (lf 6124994653782087483412) (lf 1122439)) (node (lf 10920940896786848202788) (lf 119855223881752) (lf 10920940896786848202788) (lf 10920940896786848202788)) (node (lf 57729796874249) (lf 109958276907072) (lf 57729796874249) (lf 57729796874249)) (node (lf 110621361578709332299202606) (lf 137999849930790) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 5435957261) (lf 119855827861562) (lf 882787995034877974) (lf 5435957261)) (node (lf 7583703085) (lf 8855419025868775440412) (lf 7583703085) (lf 7583703085)) (node (lf 5704933395) (lf 9150620998433449492552) (lf 5704933395) (lf 5704933395)) (node (lf 8121032761) (lf 16844980294) (lf 8121032761) (lf 8121032761))) (node (node (lf 31337759301641) (lf 117656200593419) (lf 828753596270444582) (lf 31337759301641)) (node (lf 9076653869361651925158) (lf 963869282075672628) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12691760790363645214744) (lf 1117019159479009382) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 3195163) (lf 6272586614173472079880) (lf 3195163) (lf 3195163))) (node (node (lf 1286289) (lf 1026919677798285336) (lf 972885277557784644) (lf 1286289)) (node (lf 1441187619047669808) (lf 900819989488533558) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1035953273856082082) (lf 134700107169812) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3178833) (lf 74773770584072) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 548899) (lf 3211615) (lf 7010429357724455305228) (lf 548899)) (node (lf 55528894341157) (lf 119852807700504) (lf 55528894341157) (lf 55528894341157)) (node (lf 125907571876035) (lf 116553870213178) (lf 125907571876035) (lf 125907571876035)) (node (lf 108203214782563847118798918) (lf 137998776467478) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 1155211) (lf 1035913685262712860) (lf 792714905257377812) (lf 1155211)) (node (lf 26941055131661) (lf 8412526031313100505116) (lf 26941055131661) (lf 26941055131661)) (node (lf 981897982156300482) (lf 1117010363385823296) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 974931) (lf 1103489672657010736) (lf 974931) (lf 974931))) (node (node (lf 14161207443) (lf 125353654517824) (lf 7969849208440028119066) (lf 14161207443)) (node (lf 12282388643) (lf 918828887084318764) (lf 12282388643) (lf 12282388643)) (node (lf 119311307530437) (lf 9150548947436481200212) (lf 119311307530437) (lf 119311307530437)) (node (lf 1040449) (lf 138003608305758) (lf 1040449) (lf 1040449))) (node (node (lf 120407060603027) (lf 126453166358630) (lf 792726999885283370) (lf 120407060603027)) (node (lf 8120639541) (lf 9150539922645040398388) (lf 8120639541) (lf 8120639541)) (node (lf 12765570287405265141786) (lf 1130507969201946632) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3309867) (lf 6494001586253917896712) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1597603) (lf 3391851) (lf 6125012663782550487052) (lf 1597603)) (node (lf 88859811120685952352403462) (lf 963880277192015896) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8412634141899923931268) (lf 1035940071326974010) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 66527500755017) (lf 1130534358689366042) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 112711552966797) (lf 954862082686615563) (lf 81370840350740) (lf 112711552966797)) (node (lf 846773498580123812) (lf 963856087936139292) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 112713499443340) (lf 126452293746752) (lf 112713499443340) (lf 112713499443340)) (node (lf 2056403) (lf 1130514569493037112) (lf 2056403) (lf 2056403))) (node (node (lf 117110136283269) (lf 1026930675263766600) (lf 792723701350400036) (lf 117110136283269)) (node (lf 9002857885867424759956) (lf 7822320301741961707564) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 52232775721031) (lf 9150666041026793046100) (lf 52232775721031) (lf 52232775721031)) (node (lf 3211529) (lf 7969624018563054534664) (lf 3211529) (lf 3211529))) (node (node (lf 86322065875085) (lf 900805692213133336) (lf 855785088968278072) (lf 86322065875085)) (node (lf 1414164371814629402) (lf 98964503085108) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 14832738461) (lf 1130488178260787212) (lf 14832738461) (lf 14832738461)) (node (lf 3359035) (lf 7010555456314998652936) (lf 3359035) (lf 3359035)))) (node (node (node (lf 13221568645) (lf 3539321) (lf 8781442889593360089100) (lf 13221568645)) (node (lf 7046897703) (lf 116555346771992) (lf 7046897703) (lf 7046897703)) (node (lf 57729796874311) (lf 1080990361923141690) (lf 57729796874311) (lf 57729796874311)) (node (lf 1630363545428901930) (lf 137999715794980) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 1433739) (lf 1035927979182309430) (lf 747680008495218710) (lf 1433739)) (node (lf 11879702699) (lf 8043735265026314502172) (lf 11879702699) (lf 11879702699)) (node (lf 16040714443) (lf 9150539933640156676168) (lf 16040714443) (lf 16040714443)) (node (lf 8523800663) (lf 1103512763341062206) (lf 8523800663) (lf 8523800663))) (node (node (lf 84023517546408279781031942) (lf 116555346771979) (lf 765703200816054310) (lf 84023517546408279781031942)) (node (lf 101717107957927) (lf 1116987274044571692) (lf 101717107957927) (lf 101717107957927)) (node (lf 1108007568553951382) (lf 8855473103149164445786) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3178773) (lf 6124994647185017716744) (lf 3178773) (lf 3178773))) (node (node (lf 6375858207) (lf 963864884028997656) (lf 882809987549134910) (lf 6375858207)) (node (lf 96111964126363120197550110) (lf 900819985864589366) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1827033) (lf 1130485979774369812) (lf 1827033) (lf 1827033)) (node (lf 3211591) (lf 855758702970912776) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1677795333) (lf 116553869885451) (lf 675621313334919188) (lf 1677795333)) (node (lf 58826892337187) (lf 1080990361923141656) (lf 58826892337187) (lf 58826892337187)) (node (lf 14497161412) (lf 954875276826345536) (lf 14497161412) (lf 14497161412)) (node (lf 131957436235950) (lf 134701315325990) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 9731940489) (lf 126453166161978) (lf 82468741365782) (lf 9731940489)) (node (lf 132503030849709) (lf 1026906485403975708) (lf 132503030849709) (lf 132503030849709)) (node (lf 14295916739) (lf 109959619362888) (lf 14295916739) (lf 14295916739)) (node (lf 136905708437688) (lf 16845176902) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 48929945329673) (lf 1080983764853276683) (lf 8781478932684030279718) (lf 48929945329673)) (node (lf 9076653868811560468630) (lf 98963160563764) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 136903762043093) (lf 131949851967594) (lf 136903762043093) (lf 136903762043093)) (node (lf 3326235) (lf 693629114774667272) (lf 3326235) (lf 3326235))) (node (node (lf 2886000675) (lf 1116991671687872536) (lf 118753162035270) (lf 2886000675)) (node (lf 5033746499) (lf 9150539923744552026166) (lf 5033746499) (lf 5033746499)) (node (lf 1603338648727339044) (lf 137998642249748) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3375445) (lf 8191264170624869285896) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 1204357) (lf 3514795) (lf 666609716033650700) (lf 1204357)) (node (lf 99517413499013) (lf 112155286831128) (lf 99517413499013) (lf 99517413499013)) (node (lf 117111747322053) (lf 126450682822714) (lf 117111747322053) (lf 117111747322053)) (node (lf 1108016365720846502) (lf 1130494776270176282) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 1155085) (lf 94561892663307) (lf 828743700665794580) (lf 1155085)) (node (lf 1351106279510458380) (lf 810733703289798684) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 981896882577490058) (lf 119853881704512) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 679987) (lf 134701986218032) (lf 679987) (lf 679987))) (node (node (lf 46731190542357) (lf 7114063883) (lf 972862187813601306) (lf 46731190542357)) (node (lf 1387139475112869924) (lf 94566456180780) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 121510599237829) (lf 981901275455766612) (lf 121510599237829) (lf 121510599237829)) (node (lf 3162371) (lf 5460866824533992112136) (lf 3162371) (lf 3162371))) (node (node (lf 981870491076804746) (lf 9329164394) (lf 1071950177185087530) (lf 981870491076804746)) (node (lf 66524816023577) (lf 963869284760207412) (lf 66524816023577) (lf 66524816023577)) (node (lf 9224371956933029675162) (lf 137997836664840) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3522861) (lf 7453232278088559411208) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1409359877) (lf 3285391) (lf 8781343810401557757964) (lf 1409359877)) (node (lf 1035923583015338118) (lf 109959619084312) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 56630687899719) (lf 1117009263874179130) (lf 56630687899719) (lf 56630687899719)) (node (lf 62129454227529) (lf 1103478676735262756) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 7527046286980976582794) (lf 1080962874132037643) (lf 81370840432660) (lf 7527046286980976582794)) (node (lf 846773498580074636) (lf 1116978477548437532) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1695823) (lf 1117024657037197376) (lf 1695823) (lf 1695823)) (node (lf 1728691) (lf 1103503966845255736) (lf 1728691) (lf 1728691))) (node (node (lf 954862087049461892) (lf 1080973871060746312) (lf 828752498369429540) (lf 954862087049461892)) (node (lf 1499191) (lf 8855392013067104190508) (lf 1499191) (lf 1499191)) (node (lf 52232641372183) (lf 981902373625217110) (lf 52232641372183) (lf 52232641372183)) (node (lf 3178765) (lf 6051198663690790535176) (lf 3178765) (lf 3178765))) (node (node (lf 12684861589) (lf 981870486713761816) (lf 882806687403638840) (lf 12684861589)) (node (lf 12685058205) (lf 100059853570102) (lf 12685058205) (lf 12685058205)) (node (lf 12913288357382577635406) (lf 1103478675124649996) (lf 12913288357382577635406) (lf 12913288357382577635406)) (node (lf 3506491) (lf 8781442887394336833544) (lf 3506491) (lf 3506491)))) (node (node (node (lf 11074183301) (lf 3383707) (lf 7969849200743446724620) (lf 11074183301)) (node (lf 7046832165) (lf 1026938369496236056) (lf 7046832165) (lf 7046832165)) (node (lf 57729259986953) (lf 131949851967546) (lf 57729259986953) (lf 57729259986953)) (node (lf 62129856929895) (lf 134701181108260) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1695879) (lf 9328656442) (lf 7010591492808599076886) (lf 1695879)) (node (lf 11745452199) (lf 8855392004271011168284) (lf 11745452199) (lf 11745452199)) (node (lf 12396716465226540220488) (lf 9150566955237920948296) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 16712130791) (lf 134703328395332) (lf 16712130791) (lf 16712130791))) (node (node (lf 819742003734659206) (lf 116556688949259) (lf 8781415882289246978086) (lf 819742003734659206)) (node (lf 101717107859607) (lf 98960341942324) (lf 101717107859607) (lf 101717107859607)) (node (lf 48934106603545) (lf 1080983765792981082) (lf 48934106603545) (lf 48934106603545)) (node (lf 3211543) (lf 675614715594063880) (lf 3211543) (lf 3211543))) (node (node (lf 1826975) (lf 1116987273641295896) (lf 104460584615998) (lf 1826975)) (node (lf 105015575691422) (lf 981884780365217846) (lf 105015575691422) (lf 105015575691422)) (node (lf 6913040483) (lf 1130494775867523092) (lf 6913040483) (lf 6913040483)) (node (lf 3342663) (lf 882780299124572168) (lf 3342663) (lf 3342663)))) (node (node (node (lf 79791760533807327459983364) (lf 125351036649483) (lf 6493992585651732906004) (lf 79791760533807327459983364)) (node (lf 90067113590792198824411146) (lf 8456585240) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 118760746287240) (lf 981901273039798336) (lf 118760746287240) (lf 118760746287240)) (node (lf 1974385) (lf 1130504672948715562) (lf 1974385) (lf 1974385))) (node (node (lf 11879456905) (lf 136348770959418) (lf 82470352060438) (lf 11879456905)) (node (lf 1080961229026328720) (lf 85770363551772) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 14430134419) (lf 8412670172889455689804) (lf 14430134419) (lf 14430134419)) (node (lf 2056413) (lf 138002266128458) (lf 2056413) (lf 2056413))) (node (node (lf 10330573028832560971784) (lf 119855828156506) (lf 8191210143922015158310) (lf 10330573028832560971784)) (node (lf 31339772813337) (lf 7822320306140008218676) (lf 31339772813337) (lf 31339772813337)) (node (lf 14564368585) (lf 1130480481410842632) (lf 14564368585) (lf 14564368585)) (node (lf 3490077) (lf 6272631650169745866760) (lf 3490077) (lf 3490077))) (node (node (lf 15235063971) (lf 900819985864507416) (lf 122052770775110) (lf 15235063971)) (node (lf 14161633475) (lf 981884782781349942) (lf 14161633475) (lf 14161633475)) (node (lf 125909316706469) (lf 1130493676490096662) (lf 125909316706469) (lf 125909316706469)) (node (lf 3490133) (lf 74773770665992) (lf 3490133) (lf 3490133)))))) (node (node (node (node (node (lf 155653) (lf 3227993) (lf 5534689831825006821388) (lf 155653)) (node (lf 15235113123) (lf 1035927976698888216) (lf 15235113123) (lf 15235113123)) (node (lf 55531042054213) (lf 8855473083357955145782) (lf 55531042054213) (lf 55531042054213)) (node (lf 1892455) (lf 1130507970141470742) (lf 1892455) (lf 1892455))) (node (node (lf 109960827576454) (lf 9060728856) (lf 6789149498030877360148) (lf 109960827576454)) (node (lf 783720904639398026) (lf 774704902110019612) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 99739700883462732043010058) (lf 1117009263874179136) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 62129454063665) (lf 138000118448170) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1812127763) (lf 116553870213131) (lf 7010510430214329516058) (lf 1812127763)) (node (lf 3691421747) (lf 8855247897879028072492) (lf 3691421747) (lf 3691421747)) (node (lf 46734814781461) (lf 981896877409255500) (lf 46734814781461) (lf 46734814781461)) (node (lf 137455329837244) (lf 16845176912) (lf 137455329837244) (lf 137455329837244))) (node (node (lf 50031738740763) (lf 1117018061242564708) (lf 91266445000742) (lf 50031738740763)) (node (lf 3825655833) (lf 9150503893848021368884) (lf 3825655833) (lf 3825655833)) (node (lf 1794139) (lf 1130493675550572552) (lf 1794139) (lf 1794139)) (node (lf 3309863) (lf 7453223270889304653832) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1335431) (lf 3506533) (lf 6051207673089068548108) (lf 1335431)) (node (lf 1026919682631049378) (lf 126450682822680) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 125907571875973) (lf 954873077803057210) (lf 125907571875973) (lf 125907571875973)) (node (lf 62129454243941) (lf 1130511268944838682) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 81000833945388945089052676) (lf 981879282806915083) (lf 882786895523250196) (lf 81000833945388945089052676)) (node (lf 97318390292621) (lf 85766202408988) (lf 97318390292621) (lf 97318390292621)) (node (lf 42336231399437) (lf 125351439925312) (lf 42336231399437) (lf 42336231399437)) (node (lf 2007251) (lf 138000521297968) (lf 2007251) (lf 2007251))) (node (node (lf 83418980840614172431630340) (lf 136348770959424) (lf 8781397866791225835556) (lf 83418980840614172431630340)) (node (lf 101716973740197) (lf 981879282807078956) (lf 101716973740197) (lf 101716973740197)) (node (lf 9003002018649834406036) (lf 1035944469642133588) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3252619) (lf 6272523563778688778248) (lf 3252619) (lf 3252619))) (node (node (lf 156132597514252) (lf 136348502573176) (lf 855780693203468336) (lf 156132597514252)) (node (lf 136351858475188) (lf 981883683269722164) (lf 136351858475188) (lf 136351858475188)) (node (lf 14832853197) (lf 1130525561388253192) (lf 14832853197) (lf 14832853197)) (node (lf 3473717) (lf 7010528434717234380808) (lf 3473717) (lf 3473717)))) (node (node (node (lf 4630618117) (lf 3473779) (lf 6789149493632830849036) (lf 4630618117)) (node (lf 3825524773) (lf 1035940071326973976) (lf 3825524773) (lf 3825524773)) (node (lf 98531217821735768159698950) (lf 1026940568519524410) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 66528037642313) (lf 1130507971080994852) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 81605370723245044590002182) (lf 100064618348598) (lf 8191048005539336503318) (lf 81605370723245044590002182)) (node (lf 7449485359) (lf 8486403079600620503068) (lf 7449485359) (lf 7449485359)) (node (lf 5302214727) (lf 8486421118188385828936) (lf 5302214727) (lf 5302214727)) (node (lf 2007221) (lf 1130534360702631992) (lf 2007221) (lf 2007221))) (node (node (lf 47830433718291) (lf 1117004867103031372) (lf 90165322760228) (lf 47830433718291)) (node (lf 34638307581975) (lf 8855464070661142249516) (lf 34638307581975) (lf 34638307581975)) (node (lf 135804250415255) (lf 117656200757334) (lf 135804250415255) (lf 135804250415255)) (node (lf 3326221) (lf 7231790284410349322248) (lf 3326221) (lf 3326221))) (node (node (lf 8117414155484147122316) (lf 1116978477548142616) (lf 972878680488017976) (lf 8117414155484147122316)) (node (lf 35738356244511) (lf 981884780365168694) (lf 35738356244511) (lf 35738356244511)) (node (lf 14967070935) (lf 137998105100300) (lf 14967070935) (lf 14967070935)) (node (lf 3440961) (lf 7969822176946659196936) (lf 3440961) (lf 3440961)))) (node (node (node (lf 188423) (lf 100064618266648) (lf 972854491232206860) (lf 188423)) (node (lf 7046897713) (lf 117656200593432) (lf 7046897713) (lf 7046897713)) (node (lf 57729259970569) (lf 981894675969933376) (lf 57729259970569) (lf 57729259970569)) (node (lf 69826438324327) (lf 1130504672680280102) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 1187857) (lf 116553870163979) (lf 7969849206241004863510) (lf 1187857)) (node (lf 16040583343) (lf 8412697168098940895260) (lf 16040583343) (lf 16040583343)) (node (lf 1728595) (lf 1026930674659786824) (lf 1728595) (lf 1728595)) (node (lf 16577650871) (lf 1130534361507938372) (lf 16577650871) (lf 16577650871))) (node (node (lf 13745439023113) (lf 1035945571368353878) (lf 7231952430489609371686) (lf 13745439023113)) (node (lf 105015642742935) (lf 900818886352961588) (lf 105015642742935) (lf 105015642742935)) (node (lf 48933972287513) (lf 9150666049822886068324) (lf 48933972287513) (lf 48933972287513)) (node (lf 3408153) (lf 675614717875765256) (lf 3408153) (lf 3408153))) (node (node (lf 14966579351) (lf 900818886352863256) (lf 972885277557702724) (lf 14966579351)) (node (lf 105015575691422) (lf 1116992771199598646) (lf 105015575691422) (lf 105015575691422)) (node (lf 15369789603) (lf 1130507970007253012) (lf 15369789603) (lf 15369789603)) (node (lf 3293515) (lf 74772159971336) (lf 3293515) (lf 3293515))))) (node (node (node (node (lf 548871) (lf 3490139) (lf 6272559594774731063308) (lf 548871)) (node (lf 3557138469) (lf 100064014286872) (lf 3557138469) (lf 3557138469)) (node (lf 97926681115943860034904068) (lf 1116992771602710582) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 61029808365639) (lf 1103500666028621846) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 221195) (lf 954848891969896476) (lf 7010555462912068419604) (lf 221195)) (node (lf 95668988559498) (lf 810733699129049116) (lf 95668988559498) (lf 95668988559498)) (node (lf 113813212455107) (lf 1035945568885194816) (lf 113813212455107) (lf 113813212455107)) (node (lf 16175186096) (lf 1130534359763107882) (lf 16175186096) (lf 16175186096))) (node (node (lf 14161191059) (lf 119852807749643) (lf 7969786158045244817434) (lf 14161191059)) (node (lf 12282405043) (lf 819749694476828716) (lf 12282405043) (lf 12282405043)) (node (lf 12544182333624451366932) (lf 1117004866230616140) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 69826438225983) (lf 134704670769240) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 85232590957989897477251082) (lf 1080990363735162982) (lf 999890383721447462) (lf 85232590957989897477251082)) (node (lf 35737953542169) (lf 8412670159695316156468) (lf 35737953542169) (lf 35737953542169)) (node (lf 1558297154224275482) (lf 1130500272620437512) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3162411) (lf 738665112659066888) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1597579) (lf 3457383) (lf 7453160222693544607756) (lf 1597579)) (node (lf 1026919682631049348) (lf 8456241176) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 125908377182341) (lf 1117002666804314170) (lf 125908377182341) (lf 125908377182341)) (node (lf 66528037642343) (lf 1130522264061280282) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 95118293049477) (lf 98960341893131) (lf 882786897804951572) (lf 95118293049477)) (node (lf 97318390243469) (lf 85770363158556) (lf 97318390243469) (lf 97318390243469)) (node (lf 121509793849485) (lf 126450951569472) (lf 121509793849485) (lf 121509793849485)) (node (lf 2023635) (lf 1103489673193881656) (lf 2023635) (lf 2023635))) (node (node (lf 99516339626117) (lf 918844284475113544) (lf 7010555471708161441828) (lf 99516339626117)) (node (lf 101716973625493) (lf 1080958476085624876) (lf 101716973625493) (lf 101716973625493)) (node (lf 1761367) (lf 1080980466318524500) (lf 1761367) (lf 1761367)) (node (lf 3547567) (lf 630578719320277000) (lf 3547567) (lf 3547567))) (node (node (lf 10537361549) (lf 810733698323546136) (lf 972874282441506864) (lf 10537361549)) (node (lf 34638576115739) (lf 9150620987438333214772) (lf 34638576115739) (lf 34638576115739)) (node (lf 1810589) (lf 1103463281961631756) (lf 1810589) (lf 1810589)) (node (lf 3408183) (lf 8191120055436793167880) (lf 3408183) (lf 3408183)))) (node (node (node (lf 9463472261) (lf 3408249) (lf 765688909446594572) (lf 9463472261)) (node (lf 3288653833) (lf 981901273039798296) (lf 3288653833) (lf 3288653833)) (node (lf 57729259987013) (lf 119855223881786) (lf 57729259987013) (lf 57729259987013)) (node (lf 61030076604459) (lf 1103492970386636836) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1433745) (lf 1026920779659116598) (lf 7010510428015306260502) (lf 1433745)) (node (lf 4228243495) (lf 8412634117704157593628) (lf 4228243495) (lf 4228243495)) (node (lf 7449731143) (lf 8412670170690432434248) (lf 7449731143) (lf 7449731143)) (node (lf 8121147479) (lf 138001460625470) (lf 8121147479) (lf 8121147479))) (node (node (lf 84022336846697872777953286) (lf 1026937269984591883) (lf 1071946878650482724) (lf 84022336846697872777953286)) (node (lf 93696104730989123407855638) (lf 94566456573996) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9076798002144061571222) (lf 9150612001129799385178) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3260687) (lf 7969660047360073564168) (lf 3260687) (lf 3260687))) (node (node (lf 6375596059) (lf 94562295316504) (lf 882809985267433534) (lf 6375596059)) (node (lf 69823216705591) (lf 1080963973643714614) (lf 69823216705591) (lf 69823216705591)) (node (lf 1004422578034032798) (lf 1130525561656688652) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3227973) (lf 7453340364479616499720) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1237127) (lf 109960491499544) (lf 6789077440436839301140) (lf 1237127)) (node (lf 10920940896786177097736) (lf 1080989262411497496) (lf 10920940896786177097736) (lf 10920940896786177097736)) (node (lf 57730333745161) (lf 1080973869248479296) (lf 57730333745161) (lf 57730333745161)) (node (lf 132507192058063) (lf 1130514568285077542) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 3288473609) (lf 119856096297018) (lf 7453367393773962166294) (lf 3288473609)) (node (lf 62126769446957) (lf 9150566931048665137180) (lf 62126769446957) (lf 62126769446957)) (node (lf 6107619411) (lf 1035937873914544200) (lf 6107619411) (lf 6107619411)) (node (lf 13872496543862660726840) (lf 138003205521478) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 48929945346057) (lf 1026940568519524363) (lf 7969822193439333613606) (lf 48929945346057)) (node (lf 9076653869361651925142) (lf 981883680853590068) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12691900403601495359512) (lf 9150666050922397696102) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 3244315) (lf 7231817306008113594376) (lf 3244315) (lf 3244315))) (node (node (lf 10604478608) (lf 1035926877187244056) (lf 999906875724660804) (lf 10604478608)) (node (lf 1597507) (lf 8412634131997808754742) (lf 1597507) (lf 1597507)) (node (lf 1876069) (lf 137998642053140) (lf 1876069) (lf 1876069)) (node (lf 3211601) (lf 1071931485487415304) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3277151) (lf 7231790286609372577804) (lf 77978150488493595035746308)) (node (lf 99517413499043) (lf 7114014744) (lf 99517413499043) (lf 99517413499043)) (node (lf 117111747289283) (lf 117653516058682) (lf 117111747289283) (lf 117111747289283)) (node (lf 108203214782563847118798886) (lf 1130534358420930582) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 1269899) (lf 1116978478823964700) (lf 7010591491709087449108) (lf 1269899)) (node (lf 24741897609229) (lf 810733701947621404) (lf 24741897609229) (lf 24741897609229)) (node (lf 8043708269824413548682) (lf 117656200593472) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 974899) (lf 1130511270421233712) (lf 974899) (lf 974899))) (node (node (lf 7748434236364146507923) (lf 126452897726528) (lf 8191210137324945391642) (lf 7748434236364146507923)) (node (lf 12282388627) (lf 981879282807029804) (lf 12282388627) (lf 12282388627)) (node (lf 119311307530389) (lf 963886876946251860) (lf 119311307530389) (lf 119311307530389)) (node (lf 991345) (lf 1130534363252768862) (lf 991345) (lf 991345))) (node (node (lf 711654513434574986) (lf 131948912394251) (lf 8781442906086034505770) (lf 711654513434574986)) (node (lf 66524279119897) (lf 954862085505450036) (lf 66524279119897) (lf 66524279119897)) (node (lf 122610245066955) (lf 1103489669972656136) (lf 122610245066955) (lf 122610245066955)) (node (lf 3375405) (lf 6789149491433807593480) (lf 3375405) (lf 3375405)))) (node (node (node (lf 7158066364012550996100) (lf 3441003) (lf 6272586616372495335436) (lf 7158066364012550996100)) (node (lf 127005875298467) (lf 1026930672914726936) (lf 127005875298467) (lf 127005875298467)) (node (lf 8412670170696942895236) (lf 112157300195386) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 8121032807) (lf 1130494776941264932) (lf 8121032807) (lf 8121032807))) (node (node (lf 6346382602072256233604) (lf 954862086377865268) (lf 909808493958610964) (lf 6346382602072256233604)) (node (lf 792728653582860428) (lf 981870486714056732) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 120960038027404) (lf 131948912394304) (lf 120960038027404) (lf 120960038027404)) (node (lf 2056371) (lf 134702523088952) (lf 2056371) (lf 2056371))) (node (node (lf 810733704834072708) (lf 1035937874518523976) (lf 8781442902787499622436) (lf 810733704834072708)) (node (lf 9002839869819446395028) (lf 900814491930394668) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 48934106488855) (lf 1080980467258097748) (lf 48934106488855) (lf 48934106488855)) (node (lf 3227913) (lf 8190984947447971807240) (lf 3227913) (lf 3227913))) (node (node (lf 103914386186381) (lf 918820090991050776) (lf 855785089639366712) (lf 103914386186381)) (node (lf 1414164371814563866) (lf 9150666023434607001652) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 1826911) (lf 1130493675819008012) (lf 1826911) (lf 1826911)) (node (lf 3391803) (lf 792708305905909768) (lf 3391803) (lf 3391803)))) (node (node (node (lf 10000375941) (lf 3187075) (lf 7453313345080875483148) (lf 10000375941)) (node (lf 7046750217) (lf 1080980466318344216) (lf 7046750217) (lf 7046750217)) (node (lf 44535120453641) (lf 126452293746746) (lf 44535120453641) (lf 44535120453641)) (node (lf 1630361895557480490) (lf 1103500666968145956) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 1695883) (lf 100064887128118) (lf 6494019608349008805910) (lf 1695883)) (node (lf 11879702695) (lf 8412670146501176623132) (lf 11879702695) (lf 11879702695)) (node (lf 16040845519) (lf 954873080621727816) (lf 16040845519) (lf 16040845519)) (node (lf 7986798679) (lf 1130534361105285182) (lf 7986798679) (lf 7986798679))) (node (node (lf 100615985488019) (lf 1080980466318344203) (lf 7453250308979743342630) (lf 100615985488019)) (node (lf 101717107957911) (lf 819754092523339828) (lf 101717107957911) (lf 101717107957911)) (node (lf 1777753) (lf 1035947769519194202) (lf 1777753) (lf 1777753)) (node (lf 3195157) (lf 6272568599774962565128) (lf 3195157) (lf 3195157))) (node (node (lf 1302683) (lf 981879282806915096) (lf 104458973921342) (lf 1302683)) (node (lf 96114251527134608856825886) (lf 918834384642506806) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 1810649) (lf 1130488178797658132) (lf 1810649) (lf 1810649)) (node (lf 3227975) (lf 8781505937789120135176) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1677860873) (lf 116557561364504) (lf 7969669061156398088212) (lf 1677860873)) (node (lf 58827831877675) (lf 1117019159478976536) (lf 58827831877675) (lf 58827831877675)) (node (lf 118760746287240) (lf 1117004865827602496) (lf 118760746287240) (lf 118760746287240)) (node (lf 1080995317645164718) (lf 137999850209318) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 1187981) (lf 9329000506) (lf 82470351978518) (lf 1187981)) (node (lf 132503030833297) (lf 1035913683316555804) (lf 132503030833297) (lf 132503030833297)) (node (lf 14295916691) (lf 9150666034429723279432) (lf 14295916691) (lf 14295916691)) (node (lf 1121531563521802424) (lf 138004682096710) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 48932092846101) (lf 1080983766665396314) (lf 855775193363628070) (lf 48932092846101)) (node (lf 1515577) (lf 1080962874132135988) (lf 1515577) (lf 1515577)) (node (lf 14564384969) (lf 136347898544234) (lf 14564384969) (lf 14564384969)) (node (lf 3375389) (lf 7969687068957837836296) (lf 3375389) (lf 3375389))) (node (node (lf 11208532131) (lf 98964502642712) (lf 122052099571782) (lf 11208532131)) (node (lf 13624713411) (lf 954863185017077814) (lf 13624713411) (lf 13624713411)) (node (lf 13134550210374361710628) (lf 1103512760522489876) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3391829) (lf 909801898499457032) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 1335429) (lf 3375461) (lf 7969660049559096819724) (lf 1335429)) (node (lf 125906229502117) (lf 116553870213144) (lf 125906229502117) (lf 125906229502117)) (node (lf 125907840344261) (lf 7114063930) (lf 125907840344261) (lf 125907840344261)) (node (lf 130857387704486) (lf 1130496975293464602) (lf 130857387704486) (lf 130857387704486))) (node (node (lf 42333143965709) (lf 94567328596012) (lf 7969822183543728963604) (lf 42333143965709)) (node (lf 1351104630041640972) (lf 819740897981153308) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 981897982089117834) (lf 1080983764853276736) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1666396739890462770) (lf 138000521101360) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 46732801155093) (lf 9329000512) (lf 972862188887408666) (lf 46732801155093)) (node (lf 1387139475112869908) (lf 900814488306450476) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 121510599237781) (lf 8486529211176512684116) (lf 121510599237781) (lf 121510599237781)) (node (lf 3187075) (lf 5534653800828964536328) (lf 3187075) (lf 3187075))) (node (node (lf 981871590588432522) (lf 1117024658043895920) (lf 972870984980430890) (lf 981871590588432522)) (node (lf 8120639513) (lf 8412697181293080428596) (lf 8120639513) (lf 8120639513)) (node (lf 9224371956933029609626) (lf 1130514566271811592) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3309873) (lf 747672310303211528) (lf 3309873) (lf 3309873)))) (node (node (node (lf 2483101701) (lf 3309935) (lf 6493992581253686394892) (lf 2483101701)) (node (lf 1035927981061849222) (lf 954875276826345496) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 56630687883331) (lf 116556688949306) (lf 56630687883331) (lf 56630687883331)) (node (lf 7584161893) (lf 1130500274499485732) (lf 7584161893) (lf 7584161893))) (node (node (lf 7527046286980775231620) (lf 98965107228724) (lf 972858890352525332) (lf 7527046286980775231620)) (node (lf 1433647) (lf 85770363207708) (lf 1433647) (lf 1433647)) (node (lf 5436465227) (lf 131949851967552) (lf 5436465227) (lf 5436465227)) (node (lf 9224480056518695862450) (lf 1130525564609478712) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 7822230220957683957892) (lf 1117002668079775816) (lf 7231979450987862016036) (lf 7822230220957683957892)) (node (lf 34638441930791) (lf 954857687458938924) (lf 34638441930791) (lf 34638441930791)) (node (lf 103367511432038939215151174) (lf 9150566962934502342742) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3195149) (lf 6124985639985762959368) (lf 3195149) (lf 3195149))) (node (node (lf 14832345237) (lf 1026906483658555416) (lf 101160439038008) (lf 14832345237)) (node (lf 12684992669) (lf 900819985864540214) (lf 12684992669) (lf 12684992669)) (node (lf 12913148743045081579550) (lf 1130500272888872972) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3522875) (lf 7010591485112017682440) (lf 3522875) (lf 3522875)))) (node (node (node (lf 13221666949) (lf 9059893259) (lf 972854491232124940) (lf 13221666949)) (node (lf 3825508361) (lf 1035945568885194776) (lf 3825508361) (lf 3825508361)) (node (lf 48933703852101) (lf 136347898544186) (lf 48933703852101) (lf 48933703852101)) (node (lf 69826572574827) (lf 1130534359360454692) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 1433759) (lf 109955995090955) (lf 828744800177422358) (lf 1433759)) (node (lf 12819226795) (lf 9150539909450900865052) (lf 12819226795) (lf 12819226795)) (node (lf 12396576851988690042896) (lf 981894678385999944) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 16712130775) (lf 138001863278660) (lf 16712130775) (lf 16712130775))) (node (node (lf 963857191810515078) (lf 981902375571374166) (lf 6789194543922755797030) (lf 963857191810515078)) (node (lf 135802102669479) (lf 954862082686664756) (lf 135802102669479) (lf 135802102669479)) (node (lf 66526426882121) (lf 1117012562812010586) (lf 66526426882121) (lf 66526426882121)) (node (lf 3227927) (lf 7453160220494521352200) (lf 3227927) (lf 3227927))) (node (node (lf 10671579287) (lf 94566456066072) (lf 972881980096708670) (lf 10671579287)) (node (lf 12819284142) (lf 1026920777310011446) (lf 12819284142) (lf 12819284142)) (node (lf 7181475939) (lf 1130496974890811412) (lf 7181475939) (lf 7181475939)) (node (lf 3457353) (lf 7969876220142187741192) (lf 3457353) (lf 3457353)))) (node (node (node (lf 79174032212100) (lf 126452897726488) (lf 6789140490831622602772) (lf 79174032212100)) (node (lf 90068884478223274941366282) (lf 1117024657037197336) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1663051) (lf 1026937269984591936) (lf 1663051) (lf 1663051)) (node (lf 62129856913489) (lf 1130507971483648042) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1450129) (lf 9060728890) (lf 972859989864153110) (lf 1450129)) (node (lf 1080961229026328720) (lf 1080949680932519964) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 14698569923) (lf 8486457149184428113996) (lf 14698569923) (lf 14698569923)) (node (lf 2056381) (lf 1130534361910591562) (lf 2056381) (lf 2056381))) (node (node (lf 1269787) (lf 119855223881739) (lf 855775195645329446) (lf 1269787)) (node (lf 66524279136309) (lf 8412616116499787612212) (lf 66524279136309) (lf 66524279136309)) (node (lf 16711885013) (lf 1130484879457419272) (lf 16711885013) (lf 16711885013)) (node (lf 3522845) (lf 6493992579054663139336) (lf 3522845) (lf 3522845))) (node (node (lf 11476983971) (lf 954863182198259736) (lf 972888577166475338) (lf 11476983971)) (node (lf 15235375299) (lf 8486529194683838267446) (lf 15235375299) (lf 15235375299)) (node (lf 134155788370116) (lf 1130494776001740822) (lf 134155788370116) (lf 134155788370116)) (node (lf 3539285) (lf 972852293282758664) (lf 3539285) (lf 3539285)))))) (node (node (node (node (node (lf 286725) (lf 3359067) (lf 5682263784414951669772) (lf 286725)) (node (lf 8338730055520019054755) (lf 100062672109592) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 55531042086981) (lf 1035927978309894198) (lf 55531042086981) (lf 55531042086981)) (node (lf 61029942616135) (lf 137998776188950) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 109960827576452) (lf 8455913483) (lf 7010510426915794632724) (lf 109960827576452)) (node (lf 783720904639398026) (lf 7527046286976412385308) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 99740291179273090748661770) (lf 116556688949312) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1974510) (lf 1130522265135022122) (lf 1974510) (lf 1974510))) (node (node (lf 10134659219) (lf 117656804573248) (lf 747682205236772890) (lf 10134659219)) (node (lf 3959857203) (lf 9150395803058917769260) (lf 3959857203) (lf 3959857203)) (node (lf 48933972254741) (lf 8486529206778466173004) (lf 48933972254741) (lf 48933972254741)) (node (lf 8523735135) (lf 138004682096720) (lf 8523735135) (lf 8523735135))) (node (node (lf 50031738707987) (lf 125353654730852) (lf 1071947978161831974) (lf 50031738707987)) (node (lf 8120639543) (lf 918833288486420532) (lf 8120639543) (lf 8120639543)) (node (lf 52232909905947) (lf 1130494775062216712) (lf 52232909905947) (lf 52232909905947)) (node (lf 3408169) (lf 738665111048454152) (lf 3408169) (lf 3408169)))) (node (node (node (lf 1597575) (lf 3539301) (lf 6272568601973985820684) (lf 1597575)) (node (lf 1026915284114751620) (lf 7114063896) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 125908377247941) (lf 963880277192015930) (lf 125908377247941) (lf 125908377247941)) (node (lf 66527500755045) (lf 137999044624410) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 81000834017446539126980612) (lf 1116987274916986924) (lf 7453367392674450538516) (lf 81000834017446539126980612)) (node (lf 95119232770189) (lf 918820090991296540) (lf 95119232770189) (lf 95119232770189)) (node (lf 44535388872717) (lf 1080989262411497536) (lf 44535388872717) (lf 44535388872717)) (node (lf 2007219) (lf 1130534360165761072) (lf 2007219) (lf 2007219))) (node (node (lf 99516339626131) (lf 9060728896) (lf 6494019616045590200356) (lf 99516339626131)) (node (lf 101716973740181) (lf 1026915279751872556) (lf 101716973740181) (lf 101716973740181)) (node (lf 9002984002601856041108) (lf 8855473099850629562452) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3260675) (lf 6493884492663606050824) (lf 3260675) (lf 3260675))) (node (node (lf 1279038238836817932) (lf 136347898544139) (lf 8781505959779352690736) (lf 1279038238836817932)) (node (lf 136351858475188) (lf 8855464075059188760628) (lf 136351858475188) (lf 136351858475188)) (node (lf 14832853149) (lf 134699302060040) (lf 14832853149) (lf 14832853149)) (node (lf 3506485) (lf 7231889363602151653384) (lf 3506485) (lf 3506485)))) (node (node (node (lf 2483200005) (lf 3506547) (lf 747674508655378444) (lf 2483200005)) (node (lf 2617548809) (lf 1117004865827602456) (lf 2617548809) (lf 2617548809)) (node (lf 1646665) (lf 1035947767908483130) (lf 1646665) (lf 1646665)) (node (lf 8121098345) (lf 1130511269615927332) (lf 8121098345) (lf 8121098345))) (node (node (lf 1187979) (lf 900819990092513334) (lf 6272631657866327261206) (lf 1187979)) (node (lf 3154468903) (lf 8855337961075482624028) (lf 3154468903) (lf 3154468903)) (node (lf 6375989323) (lf 9150503904843137646664) (lf 6375989323) (lf 6375989323)) (node (lf 2023543) (lf 1130511271360757822) (lf 2023543) (lf 2023543))) (node (node (lf 30238650343447) (lf 963886877550231636) (lf 972867685371658276) (lf 30238650343447)) (node (lf 65425170161703) (lf 9150611975841031946284) (lf 65425170161703) (lf 65425170161703)) (node (lf 122609976631447) (lf 9150666042126304673878) (lf 122609976631447) (lf 122609976631447)) (node (lf 3162383) (lf 666607516339306504) (lf 3162383) (lf 3162383))) (node (node (lf 1302559) (lf 85770362912792) (lf 101162049732664) (lf 1302559)) (node (lf 69823350956091) (lf 1026920777309962294) (lf 69823350956091) (lf 69823350956091)) (node (lf 14967070927) (lf 1130514566540247052) (lf 14967070927) (lf 14967070927)) (node (lf 3547567) (lf 828737105206640648) (lf 3547567) (lf 3547567)))) (node (node (node (lf 319495) (lf 3892510731) (lf 1071933684510752780) (lf 319495)) (node (lf 7046832137) (lf 119853881704472) (lf 7046832137) (lf 7046832137)) (node (lf 57730333810761) (lf 1026930672914726976) (lf 57730333810761) (lf 57730333810761)) (node (lf 69826438291535) (lf 1130507971215212582) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 1140957193) (lf 117656804573242) (lf 8191210135125922136086) (lf 1140957193)) (node (lf 1450033) (lf 8486484144393913319452) (lf 1450033) (lf 1450033)) (node (lf 5839167571) (lf 1035937872572366920) (lf 5839167571) (lf 5839167571)) (node (lf 2039929) (lf 138002265882694) (lf 2039929) (lf 2039929))) (node (node (lf 31337759301653) (lf 117654858416139) (lf 828753595599355942) (lf 31337759301653)) (node (lf 135802505322647) (lf 918833285130879028) (lf 135802505322647) (lf 135802505322647)) (node (lf 66526426865689) (lf 1080989263351119972) (lf 66526426865689) (lf 66526426865689)) (node (lf 3522841) (lf 6051225685288554807304) (lf 3522841) (lf 3522841))) (node (node (lf 14966841503) (lf 918833285130780696) (lf 999906875724578884) (lf 14966841503)) (node (lf 35738356228145) (lf 100064014368822) (lf 35738356228145) (lf 35738356228145)) (node (lf 15504007363) (lf 137998641971220) (lf 15504007363) (lf 15504007363)) (node (lf 3391821) (lf 972852292208869384) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 286739) (lf 3539291) (lf 6493920523659648335884) (lf 286739)) (node (lf 6778363941) (lf 4295442456) (lf 6778363941) (lf 6778363941)) (node (lf 112713432342723) (lf 109955995140154) (lf 112713432342723) (lf 112713432342723)) (node (lf 65428391780423) (lf 1130525562327777302) (lf 65428391780423) (lf 65428391780423))) (node (node (lf 352267) (lf 954848892238331932) (lf 792714903646765076) (lf 352267)) (node (lf 1417261) (lf 7379508363183486566428) (lf 1417261) (lf 1417261)) (node (lf 120410416455883) (lf 117654858416192) (lf 120410416455883) (lf 120410416455883)) (node (lf 1974448) (lf 1103483075587145776) (lf 1974448) (lf 1974448))) (node (node (lf 10403111059) (lf 119856096297024) (lf 828747000811290650) (lf 10403111059)) (node (lf 12148170915) (lf 819749698637578284) (lf 12148170915) (lf 12148170915)) (node (lf 1531270608053633044) (lf 8412679184486756958292) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 1040505) (lf 138003205652568) (lf 1040505) (lf 1040505))) (node (node (lf 85232590957989897410068490) (lf 1117019160754192486) (lf 1071947978162110502) (lf 85232590957989897410068490)) (node (lf 66524816023605) (lf 954862084163272756) (lf 66524816023605) (lf 66524816023605)) (node (lf 1558297154224209946) (lf 1103483072902791176) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3195179) (lf 8781388844198808289288) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1335443) (lf 3539303) (lf 675616915288408076) (lf 1335443)) (node (lf 6912532515) (lf 918844280247222296) (lf 6912532515) (lf 6912532515)) (node (lf 8412670172896167502018) (lf 109959619084346) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 62129454243913) (lf 1130525562596212762) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 112710479093893) (lf 98965375156276) (lf 81369229738004) (lf 112710479093893)) (node (lf 103915728511117) (lf 900805692213428252) (lf 103915728511117) (lf 103915728511117)) (node (lf 120960038027460) (lf 1080990361923141696) (lf 120960038027460) (lf 120960038027460)) (node (lf 2023603) (lf 134702523007032) (lf 2023603) (lf 2023603))) (node (node (lf 117108525670533) (lf 963880280748900424) (lf 792723699068698660) (lf 117108525670533)) (node (lf 103915996881045) (lf 1116987273641459756) (lf 103915996881045) (lf 103915996881045)) (node (lf 48934106587207) (lf 1117009263874359380) (lf 48934106587207) (lf 48934106587207)) (node (lf 3383707) (lf 7453115184498247565320) (lf 3383707) (lf 3383707))) (node (node (lf 12684861595) (lf 85765799510040) (lf 972874283515314224) (lf 12684861595)) (node (lf 34638576050203) (lf 1035926878798266420) (lf 34638576050203) (lf 34638576050203)) (node (lf 14832804045) (lf 1130484879725854732) (lf 14832804045) (lf 14832804045)) (node (lf 3424567) (lf 765686710423339016) (lf 3424567) (lf 3424567)))) (node (node (node (lf 10000343173) (lf 3449251) (lf 7969786150348663422988) (lf 10000343173)) (node (lf 7046832167) (lf 1026937269984591896) (lf 7046832167) (lf 7046832167)) (node (lf 40136939708425) (lf 125352782102586) (lf 40136939708425) (lf 40136939708425)) (node (lf 1630363545429098570) (lf 1130514568150859812) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 1695889) (lf 1026920779927552054) (lf 747680006213517334) (lf 1695889)) (node (lf 7449468967) (lf 918820093004709916) (lf 7449468967) (lf 7449468967)) (node (lf 7449862223) (lf 8486457146985404858440) (lf 7449862223) (lf 7449862223)) (node (lf 8121147447) (lf 1130525565012131902) (lf 8121147447) (lf 8121147447))) (node (node (lf 84023517438318590189256710) (lf 1026937272601968724) (lf 6789167522324991524902) (lf 84023517438318590189256710)) (node (lf 93696104703966975552176150) (lf 9150666019036560490540) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1108004270019068054) (lf 1026940570264436826) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 3293455) (lf 8191020976244990836744) (lf 3293455) (lf 3293455))) (node (node (lf 4228112407) (lf 900814488306286616) (lf 882809985938522174) (lf 4228112407)) (node (lf 69823216705583) (lf 1116992771199549494) (lf 69823216705583) (lf 69823216705583)) (node (lf 14967087321) (lf 134699570495500) (lf 14967087321) (lf 14967087321)) (node (lf 3342661) (lf 855758701360300040) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1368199) (lf 112159246352408) (lf 7010438369321756573716) (lf 1368199)) (node (lf 10920940896786848186376) (lf 1117018059967332376) (lf 10920940896786848186376) (lf 10920940896786848186376)) (node (lf 99135754527523827993837576) (lf 1117002666804314176) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 132507192058031) (lf 137999850012710) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 5435957257) (lf 125353654517818) (lf 882787995705966614) (lf 5435957257)) (node (lf 7583834161) (lf 981870489130188828) (lf 7583834161) (lf 7583834161)) (node (lf 14430150867) (lf 1080973869248757832) (lf 14430150867) (lf 14430150867)) (node (lf 136905775325369) (lf 138003608223814) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 48932092846103) (lf 1035947770123173978) (lf 8191183122324250886182) (lf 48932092846103)) (node (lf 9076626847213796245654) (lf 1026919677798383668) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14564384981) (lf 1117019159881777254) (lf 14564384981) (lf 14564384981)) (node (lf 3277083) (lf 693629114103578632) (lf 3277083) (lf 3277083))) (node (node (lf 1335331) (lf 98963160465432) (lf 107759119499332) (lf 1335331)) (node (lf 4765294659) (lf 918834387998048310) (lf 4765294659) (lf 4765294659)) (node (lf 57731139018789) (lf 1130525562193559572) (lf 57731139018789) (lf 57731139018789)) (node (lf 3244369) (lf 909801896888844296) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 1106053) (lf 3318163) (lf 666609715362562060) (lf 1106053)) (node (lf 125905692565667) (lf 8456192024) (lf 125905692565667) (lf 125905692565667)) (node (lf 125907840311491) (lf 119852807749690) (lf 125907840311491) (lf 125907840311491)) (node (lf 108203214755541699262988326) (lf 1103472078994309146) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 1400971) (lf 85770362912779) (lf 7231952420594004721684) (lf 1400971)) (node (lf 26941055082509) (lf 8855247889082935050268) (lf 26941055082509) (lf 26941055082509)) (node (lf 927853687049044106) (lf 1026940568519524416) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 811091) (lf 138000521019440) (lf 811091) (lf 811091))) (node (node (lf 1220629) (lf 126450682822667) (lf 972862187813519386) (lf 1220629)) (node (lf 1482805) (lf 94565114003500) (lf 1482805) (lf 1482805)) (node (lf 121510330785941) (lf 8855419056655101018196) (lf 121510330785941) (lf 121510330785941)) (node (lf 991297) (lf 134706147213416) (lf 991297) (lf 991297))) (node (node (lf 8043492070650799079562) (lf 136348770959466) (lf 828755796904312874) (lf 8043492070650799079562)) (node (lf 4362543129) (lf 8043744285419708792884) (lf 4362543129) (lf 4362543129)) (node (lf 122610245001371) (lf 1130511267736879112) (lf 122610245001371) (lf 122610245001371)) (node (lf 3457325) (lf 7010510420318724866056) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1089541) (lf 3457387) (lf 693631313126834188) (lf 1089541)) (node (lf 127005875364007) (lf 1080973869248479256) (lf 127005875364007) (lf 127005875364007)) (node (lf 8412670172895966150788) (lf 1117004865827602490) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7047274569) (lf 1103475378200330276) (lf 7047274569) (lf 7047274569))) (node (node (lf 7526974222789667537028) (lf 1026919677798285323) (lf 7969903248337021779988) (lf 7526974222789667537028)) (node (lf 846773498580123788) (lf 1026906483658850332) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 990904631520952460) (lf 136347495776320) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1859795) (lf 1103500668310323256) (lf 1859795) (lf 1859795))) (node (node (lf 954848892909928580) (lf 1035937874786959432) (lf 7010591500505180471332) (lf 954848892909928580)) (node (lf 9002857884217955877012) (lf 8043699245025388494892) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 52232641470535) (lf 1117009264277127252) (lf 52232641470535) (lf 52232641470535)) (node (lf 3260681) (lf 630578721601978376) (lf 3260681) (lf 3260681))) (node (node (lf 121506572230797) (lf 954848888546885656) (lf 855785091249979448) (lf 121506572230797)) (node (lf 1414162721943142426) (lf 1080962875072053300) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 69825364451415) (lf 1130494775330652172) (lf 69825364451415) (lf 69825364451415)) (node (lf 3440955) (lf 7969786148149640167432) (lf 3440955) (lf 3440955)))) (node (node (node (lf 11074117765) (lf 3219847) (lf 828739304229896204) (lf 11074117765)) (node (lf 3825606693) (lf 1117009263874179096) (lf 3825606693) (lf 3825606693)) (node (lf 57730333745223) (lf 131948912394298) (lf 57730333745223) (lf 57730333745223)) (node (lf 13355938164155175485482) (lf 1103503965503078436) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 1302663) (lf 100064014286859) (lf 7969786155846221561878) (lf 1302663)) (node (lf 12819243183) (lf 8486457122796149047324) (lf 12819243183) (lf 12819243183)) (node (lf 130856783569098) (lf 9150548940839411433544) (lf 130856783569098) (lf 130856783569098)) (node (lf 7986798647) (lf 134703328313412) (lf 7986798647) (lf 7986798647))) (node (node (lf 118209782145171) (lf 1117009264881107028) (lf 8191120071929467584550) (lf 118209782145171)) (node (lf 105015777091751) (lf 8043600170231632674868) (lf 105015777091751) (lf 105015777091751)) (node (lf 48934106603593) (lf 1080983764853407834) (lf 48934106603593) (lf 48934106603593)) (node (lf 3227925) (lf 6789077433839769534472) (lf 3227925) (lf 3227925))) (node (node (lf 1302679) (lf 1026915279751708696) (lf 104460584534078) (lf 1302679)) (node (lf 96114251527134608588390430) (lf 954863182198341686) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 14899970264) (lf 1103472078591655956) (lf 14899970264) (lf 14899970264)) (node (lf 3260743) (lf 882780298453483528) (lf 3260743) (lf 3260743)))) (node (node (node (lf 40133852274697) (lf 117656804573208) (lf 7969687075554907602964) (lf 40133852274697)) (node (lf 58827831894059) (lf 126452293746712) (lf 58827831894059) (lf 58827831894059)) (node (lf 13490487432) (lf 112158642372672) (lf 13490487432) (lf 13490487432)) (node (lf 131957436039342) (lf 1130534359494672422) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 11879456909) (lf 131948912001031) (lf 909809593470238742) (lf 11879456909)) (node (lf 97318457409680) (lf 8855473069064303984668) (lf 97318457409680) (lf 97318457409680)) (node (lf 14698602707) (lf 1080973870188331080) (lf 14698602707) (lf 14698602707)) (node (lf 136905573990584) (lf 138002265931850) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 48932092846089) (lf 1117012563684425818) (lf 7453340380972290916390) (lf 48932092846089)) (node (lf 35737953558581) (lf 1116991671687970868) (lf 35737953558581) (lf 35737953558581)) (node (lf 16711885015) (lf 1117024657439916144) (lf 16711885015) (lf 16711885015)) (node (lf 3391773) (lf 8191047997842755108872) (lf 3391773) (lf 3391773))) (node (node (lf 11476967587) (lf 100059450884120) (lf 6979977286) (lf 11476967587)) (node (lf 14161584323) (lf 8043744286519220420662) (lf 14161584323) (lf 14161584323)) (node (lf 1603336999258325028) (lf 1130534358286712852) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3424597) (lf 972852292208951304) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 1597573) (lf 3391845) (lf 8191020978444014092300) (lf 1597573)) (node (lf 125905692565637) (lf 117653516058648) (lf 125905692565637) (lf 125905692565637)) (node (lf 112713432342661) (lf 131948912050234) (lf 112713432342661) (lf 112713432342661)) (node (lf 135255434215590) (lf 1130500273828397082) (lf 135255434215590) (lf 135255434215590))) (node (node (lf 42333143932933) (lf 94562295316491) (lf 828743702276407316) (lf 42333143932933)) (node (lf 1351106279510409228) (lf 819740898383806492) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 1679437) (lf 1117012562409111616) (lf 1679437) (lf 1679437)) (node (lf 2023669) (lf 1103500667773452336) (lf 2023669) (lf 2023669))) (node (node (lf 46732801187861) (lf 131948912050187) (lf 6494001601647080685604) (lf 46732801187861)) (node (lf 11363446580124630417428) (lf 918828887084367916) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 119311307415701) (lf 8855464092651374805076) (lf 119311307415701) (lf 119311307415701)) (node (lf 3195139) (lf 5682227753418909384712) (lf 3195139) (lf 3195139))) (node (node (lf 1286173) (lf 1117024658312331376) (lf 7010591507102250238000) (lf 1286173)) (node (lf 136901614297269) (lf 8486484157588052852788) (lf 136901614297269) (lf 136901614297269)) (node (lf 9224362949183415074970) (lf 134699301863432) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3375413) (lf 747672311913824264) (lf 3375413) (lf 3375413)))) (node (node (node (lf 4630585349) (lf 3482023) (lf 738667311682322444) (lf 4630585349)) (node (lf 1035927981531652230) (lf 963882476215304216) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 98530627489893313900199942) (lf 981902372551442490) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 66527500738633) (lf 1103483074781839396) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 253969) (lf 98964502642699) (lf 6125012669280108625942) (lf 253969)) (node (lf 3288719403) (lf 7527172387765978988572) (lf 3288719403) (lf 3288719403)) (node (lf 5436465223) (lf 136347898544192) (lf 5436465223) (lf 5436465223)) (node (lf 2040053) (lf 134702523285560) (lf 2040053) (lf 2040053))) (node (node (lf 954862087519248516) (lf 109960223506504) (lf 7969849213937586257956) (lf 954862087519248516)) (node (lf 34638441930775) (lf 8855401020266358947884) (lf 34638441930775) (lf 34638441930775)) (node (lf 103367511405016791359471638) (lf 981902374967394390) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3244301) (lf 6493920521460625080328) (lf 3244301) (lf 3244301))) (node (node (lf 12684861581) (lf 1035913683047514136) (lf 101162049650744) (lf 12684861581)) (node (lf 103915929829532) (lf 918834384642457654) (lf 103915929829532) (lf 103915929829532)) (node (lf 12913288357382577569822) (lf 1103483073171226636) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3277119) (lf 7231952413996934955016) (lf 3277119) (lf 3277119)))) (node (node (node (lf 13221798021) (lf 85771235328024) (lf 76972793839628) (lf 13221798021)) (node (lf 7046897701) (lf 117654858416152) (lf 7046897701) (lf 7046897701)) (node (lf 57729796874309) (lf 918844280247222336) (lf 57729796874309) (lf 57729796874309)) (node (lf 69826572574823) (lf 1130496976098770982) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 1695903) (lf 109960491499578) (lf 7969822184643240591382) (lf 1695903)) (node (lf 16040452267) (lf 954848891365916700) (lf 16040452267) (lf 16040452267)) (node (lf 101553901283135817486237712) (lf 8486529204579442917448) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 16712130743) (lf 1130522266879852612) (lf 16712130743) (lf 16712130743))) (node (node (lf 963870385950048390) (lf 981902375839809622) (lf 792724798580326438) (lf 963870385950048390)) (node (lf 135802102669463) (lf 98963160514612) (lf 135802102669463) (lf 135802102669463)) (node (lf 48934106505241) (lf 8855473108646722584676) (lf 48934106505241) (lf 48934106505241)) (node (lf 3277079) (lf 675614716265152520) (lf 3277079) (lf 3277079))) (node (node (lf 12819095707) (lf 819754091852234776) (lf 8781623061066245931070) (lf 12819095707)) (node (lf 12819284126) (lf 1035927976698970166) (lf 12819284126) (lf 12819284126)) (node (lf 7181492323) (lf 1103478675661520916) (lf 7181492323) (lf 7181492323)) (node (lf 3162443) (lf 8191237149027105013768) (lf 3162443) (lf 3162443)))) (node (node (node (lf 900799099506311300) (lf 126453166161944) (lf 7010501419716539875348) (lf 900799099506311300)) (node (lf 90068884532267570048622602) (lf 131949851967512) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 50032947060803) (lf 1035944469373550656) (lf 50032947060803) (lf 50032947060803)) (node (lf 62129856913457) (lf 1130511270018580522) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1204243) (lf 8456192011) (lf 6493992588950267789338) (lf 1204243)) (node (lf 131953275027600) (lf 1116978477951549468) (lf 131953275027600) (lf 131953275027600)) (node (lf 14698569875) (lf 9150539935839179931724) (lf 14698569875) (lf 14698569875)) (node (lf 2007261) (lf 138003205521488) (lf 2007261) (lf 2007261))) (node (node (lf 32437673631771) (lf 119856096591962) (lf 8781505954281794551846) (lf 32437673631771)) (node (lf 4362543159) (lf 9150485879449511854132) (lf 4362543159) (lf 4362543159)) (node (lf 136903762026697) (lf 1130485978969063432) (lf 136903762026697) (lf 136903762026697)) (node (lf 3211559) (lf 6789140484234552836104) (lf 3211559) (lf 3211559))) (node (node (lf 12013854883) (lf 963870381587218456) (lf 118754235842640) (lf 12013854883)) (node (lf 1613893) (lf 8855464076158700388406) (lf 1613893) (lf 1613893)) (node (lf 134155788370084) (lf 1130496975025029142) (lf 134155788370084) (lf 134155788370084)) (node (lf 3359063) (lf 8781623031379431981064) (lf 3359063) (lf 3359063)))))) (node (node (node (node (node (lf 548869) (lf 3440987) (lf 6051198665889813790732) (lf 548869)) (node (lf 1351717) (lf 1080963973643681816) (lf 1351717) (lf 1351717)) (node (lf 97926090784102505085681668) (lf 100064014712886) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 61029942616103) (lf 1130514567211335702) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 1138699) (lf 810733704162213916) (lf 747678908983590932) (lf 1138699)) (node (lf 95669055742090) (lf 7822194192156302082076) (lf 95669055742090) (lf 95669055742090)) (node (lf 99740291233317385855918090) (lf 981902372551442496) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 16175186096) (lf 1130525563669954602) (lf 16175186096) (lf 16175186096))) (node (node (lf 10403094675) (lf 117653516058635) (lf 7453232287984164061210) (lf 10403094675)) (node (lf 3557187619) (lf 810742499382820908) (lf 3557187619) (lf 3557187619)) (node (lf 1531272257522516036) (lf 9150611993433217990732) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 8523735103) (lf 1103503968992739416) (lf 8523735103) (lf 8523735103))) (node (node (lf 85231410240267290920763402) (lf 126453166194790) (lf 909818391173873702) (lf 85231410240267290920763402)) (node (lf 66524279136281) (lf 7896161325630509187124) (lf 66524279136281) (lf 66524279136281)) (node (lf 52232909840411) (lf 1130496974085505032) (lf 52232909840411) (lf 52232909840411)) (node (lf 3457321) (lf 7969732104954111623176) (lf 3457321) (lf 3457321)))) (node (node (node (lf 1204363) (lf 3359079) (lf 6493929530858903093260) (lf 1204363)) (node (lf 1026919682161262724) (lf 131948912050200) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 117111747289221) (lf 981894675969933370) (lf 117111747289221) (lf 117111747289221)) (node (lf 57731273498697) (lf 1130514567479771162) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 81000834017453136398098442) (lf 94566456066059) (lf 882786896194338836) (lf 81000834017453136398098442)) (node (lf 103915460059277) (lf 954848888547131420) (lf 103915460059277) (lf 103915460059277)) (node (lf 1495237412451287052) (lf 1117018059967332416) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 2056439) (lf 1103486374658949176) (lf 2056439) (lf 2056439))) (node (node (lf 117108525670547) (lf 8456241163) (lf 765702103586127908) (lf 117108525670547)) (node (lf 103916265447589) (lf 1035922479140831276) (lf 103916265447589) (lf 103916265447589)) (node (lf 9003002017000365523092) (lf 9150621005030519259220) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3318163) (lf 7010393326728413020168) (lf 3318163) (lf 3318163))) (node (node (lf 156132597465100) (lf 136348771008632) (lf 96764003139632) (lf 156132597465100)) (node (lf 16644513974) (lf 9150611980239078457396) (lf 16644513974) (lf 16644513974)) (node (lf 1810645) (lf 137997836943368) (lf 1810645) (lf 1810645)) (node (lf 3522869) (lf 765686708141637640) (lf 3522869) (lf 3522869)))) (node (node (node (lf 4630683653) (lf 3252619) (lf 747674510937079820) (lf 4630683653)) (node (lf 7046750245) (lf 112158642372632) (lf 7046750245) (lf 7046750245)) (node (lf 44535120453701) (lf 119853881704506) (lf 44535120453701) (lf 44535120453701)) (node (lf 7584161865) (lf 134701180829732) (lf 7584161865) (lf 7584161865))) (node (node (lf 1187975) (lf 963870384875814966) (lf 6493992586751244533782) (lf 1187975)) (node (lf 4228243499) (lf 9150485866255372320796) (lf 4228243499) (lf 4228243499)) (node (lf 7449731147) (lf 918844283602698312) (lf 7449731147) (lf 7449731147)) (node (lf 8523817079) (lf 138001460543550) (lf 8523817079) (lf 8523817079))) (node (node (lf 47830836387863) (lf 981901276059746388) (lf 90166933372964) (lf 47830836387863)) (node (lf 93694038668630720082395158) (lf 1026915281496997932) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1108007568621101266) (lf 1080981566769725526) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 3211535) (lf 7453151213295266594824) (lf 3211535) (lf 3211535))) (node (node (lf 2080595991) (lf 810742494416699416) (lf 972878681561825336) (lf 2080595991)) (node (lf 69823350956087) (lf 1035927976698921014) (lf 69823350956087) (lf 69823350956087)) (node (lf 14967038159) (lf 137998105182220) (lf 14967038159) (lf 14967038159)) (node (lf 3178821) (lf 7231979435594699227144) (lf 3178821) (lf 3178821)))) (node (node (node (lf 581639) (lf 4295163915) (lf 972854492306014220) (lf 581639)) (node (lf 7046897673) (lf 1117012562409111576) (lf 7046897673) (lf 7046897673)) (node (lf 48933703852041) (lf 1035937872303685696) (lf 48933703852041) (lf 48933703852041)) (node (lf 110621361578709332567638062) (lf 1130511269750145062) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 3288473613) (lf 117653516009483) (lf 855766399552307222) (lf 3288473613)) (node (lf 4362477613) (lf 981870487788011548) (lf 4362477613) (lf 4362477613)) (node (lf 6107603027) (lf 8855473093253559795784) (lf 6107603027) (lf 6107603027)) (node (lf 8121032793) (lf 16442327110) (lf 8121032793) (lf 8121032793))) (node (node (lf 48929945346069) (lf 1117010364392734806) (lf 7453313359374526644262) (lf 48929945346069)) (node (lf 7010591510958326464662) (lf 954862082686713908) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 66526426767385) (lf 1117018060370149476) (lf 66526426767385) (lf 66526426767385)) (node (lf 3162395) (lf 6125012661583527231496) (lf 3162395) (lf 3162395))) (node (node (lf 1302685) (lf 981883680853491736) (lf 107759119417412) (lf 1302685)) (node (lf 4362592305) (lf 7527172402059630149686) (lf 4362592305) (lf 4362592305)) (node (lf 15504007331) (lf 1130514567077117972) (lf 15504007331) (lf 15504007331)) (node (lf 3490125) (lf 999873890375745544) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 548883) (lf 3162463) (lf 6789068428839538032652) (lf 548883)) (node (lf 6778429477) (lf 116553870163992) (lf 6778429477) (lf 6778429477)) (node (lf 117111478853827) (lf 112155286831162) (lf 117111478853827) (lf 117111478853827)) (node (lf 61029808136231) (lf 134700241584150) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 614411) (lf 963856091224653852) (lf 7969786154746709934100) (lf 614411)) (node (lf 26941055131685) (lf 8043591149838238384156) (lf 26941055131685) (lf 26941055131685)) (node (lf 120410282221763) (lf 1080981565829988416) (lf 120410282221763) (lf 120410282221763)) (node (lf 974947) (lf 1130507971886301232) (lf 974947) (lf 974947))) (node (node (lf 12013723795) (lf 125351036977163) (lf 855768596293861402) (lf 12013723795)) (node (lf 12148170899) (lf 94562295431212) (lf 12148170899) (lf 12148170899)) (node (lf 1531272257522401300) (lf 8855401042256591503444) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 1040497) (lf 1103512765085892696) (lf 1040497) (lf 1040497))) (node (node (lf 87421711769747) (lf 126452293746699) (lf 7010555475006696325162) (lf 87421711769747)) (node (lf 3825639449) (lf 8855392017465150701620) (lf 3825639449) (lf 3825639449)) (node (lf 1558295504352788506) (lf 1130504670667014152) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3244331) (lf 6272640657369000624136) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1597587) (lf 3359083) (lf 7969669056758351577100) (lf 1597587)) (node (lf 6912663591) (lf 954873077803057176) (lf 6912663591) (lf 6912663591)) (node (lf 7822338331541218279556) (lf 981896874993221690) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7584161895) (lf 137999044902938) (lf 7584161895) (lf 7584161895))) (node (node (lf 112711552835717) (lf 900818886352863243) (lf 972858889278636052) (lf 112711552835717)) (node (lf 103915460010125) (lf 954848888547180572) (lf 103915460010125) (lf 103915460010125)) (node (lf 990904631520952460) (lf 1117019159478976576) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 2056419) (lf 138001057890360) (lf 2056419) (lf 2056419))) (node (node (lf 117110136348821) (lf 981894679258415176) (lf 7453277329477995986980) (lf 117110136348821)) (node (lf 9002857885867424759972) (lf 94566456229932) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 48934106587159) (lf 116556689129556) (lf 48934106587159) (lf 48934106587159)) (node (lf 3178761) (lf 630578719991365640) (lf 3178761) (lf 3178761))) (node (node (lf 14832345243) (lf 85766202163224) (lf 1071953475720249392) (lf 14832345243)) (node (lf 1414164371814629418) (lf 1116991671688314932) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 14832803997) (lf 1130485979237498892) (lf 14832803997) (lf 14832803997)) (node (lf 3522871) (lf 6789194527430081380360) (lf 3522871) (lf 3522871)))) (node (node (node (lf 11074084997) (lf 3473785) (lf 792710507210866700) (lf 11074084997)) (node (lf 3825524745) (lf 1035944469373550616) (lf 3825524745) (lf 3825524745)) (node (lf 48933703852103) (lf 126450951569466) (lf 48933703852103) (lf 48933703852103)) (node (lf 1630363545429098538) (lf 134701180911652) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 1302667) (lf 1035927978913873974) (lf 7969741119849947774998) (lf 1302667)) (node (lf 7449600047) (lf 9150503880653881835548) (lf 7449600047) (lf 7449600047)) (node (lf 14966972619) (lf 954873079279550536) (lf 14966972619) (lf 14966972619)) (node (lf 8523800679) (lf 138001460822078) (lf 8523800679) (lf 8523800679))) (node (node (lf 84023517546404981246148614) (lf 1035944471588290644) (lf 7010528451209908797478) (lf 84023517546404981246148614)) (node (lf 93696104730989123407757334) (lf 1080958477025542188) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1108007568621101206) (lf 1035947768177016922) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 3326223) (lf 666607518621007880) (lf 3326223) (lf 3326223))) (node (node (lf 6375596055) (lf 954857684640038936) (lf 7969876249829001691198) (lf 6375596055)) (node (lf 69823216672815) (lf 100064014319670) (lf 69823216672815) (lf 69823216672815)) (node (lf 1827037) (lf 1130534357749841932) (lf 1827037) (lf 1827037)) (node (lf 3162439) (lf 7969849198544423469064) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1122313) (lf 116557292929048) (lf 675621312663830548) (lf 1122313)) (node (lf 1400875) (lf 125352782102552) (lf 1400875) (lf 1400875)) (node (lf 119310502109321) (lf 109959619084352) (lf 119310502109321) (lf 119310502109321)) (node (lf 131957436235982) (lf 1130525563401519142) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 5436219409) (lf 126452897726522) (lf 882787997316579350) (lf 5436219409)) (node (lf 91882494649641645491191824) (lf 9150611967044938924060) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 14698586323) (lf 1117002666804592712) (lf 14698586323) (lf 14698586323)) (node (lf 136905708437720) (lf 16442523718) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 31337759285257) (lf 119853881704459) (lf 828753597881057318) (lf 31337759285257)) (node (lf 9076653869361651826838) (lf 1035926877187342388) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 119311441764553) (lf 1117024657037197418) (lf 119311441764553) (lf 119311441764553)) (node (lf 3293467) (lf 7453178234893030866952) (lf 3293467) (lf 3293467))) (node (node (lf 2885984291) (lf 1080962874132037656) (lf 1071967769371164742) (lf 2885984291)) (node (lf 5033730115) (lf 7896161326730020814902) (lf 5033730115) (lf 5033730115)) (node (lf 1603338648727339076) (lf 134700107366420) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3342673) (lf 7969903241739952013320) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 1138821) (lf 3342687) (lf 7453151215494289850380) (lf 1138821)) (node (lf 125906229436579) (lf 109955995140120) (lf 125906229436579) (lf 125906229436579)) (node (lf 125908377182403) (lf 125351036977210) (lf 125908377182403) (lf 125908377182403)) (node (lf 135255904018658) (lf 1130493676758532122) (lf 135255904018658) (lf 135255904018658))) (node (node (lf 1663115) (lf 810742494416699403) (lf 828743699994705940) (lf 1663115)) (node (lf 1351106279510458404) (lf 9150395794262824747036) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 981897982156300426) (lf 1035947767908483136) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 811059) (lf 1130514568956166192) (lf 811059) (lf 811059))) (node (node (lf 29139004497941) (lf 126453166161984) (lf 7969903251635556663322) (lf 29139004497941)) (node (lf 31339638464533) (lf 1116987273641410604) (lf 31339638464533) (lf 31339638464533)) (node (lf 117112149942421) (lf 9150566961834990714964) (lf 117112149942421) (lf 117112149942421)) (node (lf 925761) (lf 138004682096744) (lf 925761) (lf 925761))) (node (node (lf 981871590655615114) (lf 9060728938) (lf 7231979454286396899370) (lf 981871590655615114)) (node (lf 8120705081) (lf 9150548929844295155764) (lf 8120705081) (lf 8120705081)) (node (lf 9224371956933029675210) (lf 134699301781512) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3506477) (lf 747672309632122888) (lf 3506477) (lf 3506477)))) (node (node (node (lf 872488965) (lf 3506539) (lf 7969687071156861091852) (lf 872488965)) (node (lf 819750800901554310) (lf 1117002666804314136) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 8412670172896167501956) (lf 112158642372666) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 66528037642341) (lf 1130496975964553252) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 7527046280383705464964) (lf 1035926879402246196) (lf 972858889278717972) (lf 7527046280383705464964)) (node (lf 846771849111306380) (lf 1035913683047809052) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 120960037978252) (lf 8456585280) (lf 120960037978252) (lf 120960037978252)) (node (lf 1859763) (lf 1130522266074546232) (lf 1859763) (lf 1859763))) (node (node (lf 954862087519248530) (lf 1080973870792310856) (lf 7969822192339821985828) (lf 954862087519248530)) (node (lf 9002857885867424645268) (lf 8855355984270085161004) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 47834326425623) (lf 8486484176279750525014) (lf 47834326425623) (lf 47834326425623)) (node (lf 3326217) (lf 5534689829625983565832) (lf 3326217) (lf 3326217))) (node (node (lf 10537312397) (lf 963856087935844376) (lf 882806686732550200) (lf 10537312397)) (node (lf 12685058221) (lf 1116991672091082804) (lf 12685058221) (lf 12685058221)) (node (lf 69825364451407) (lf 1130496974353940492) (lf 69825364451407) (lf 69825364451407)) (node (lf 3473723) (lf 792708308187611144) (lf 3473723) (lf 3473723)))) (node (node (node (lf 13221601413) (lf 3416479) (lf 7231979437793722482700) (lf 13221601413)) (node (lf 3288637449) (lf 116556688949272) (lf 3288637449) (lf 3288637449)) (node (lf 48933166964745) (lf 8456585274) (lf 48933166964745) (lf 48933166964745)) (node (lf 1957999) (lf 1130525563267301412) (lf 1957999) (lf 1957999))) (node (node (lf 1433735) (lf 4295442443) (lf 792716004769005590) (lf 1433735)) (node (lf 16040468655) (lf 954848890023739420) (lf 16040468655) (lf 16040468655)) (node (lf 62127843418185) (lf 963880279876485192) (lf 62127843418185) (lf 62127843418185)) (node (lf 7986667575) (lf 138001863196740) (lf 7986667575) (lf 7986667575))) (node (node (lf 118209782210711) (lf 1117009265149542484) (lf 765703203097755686) (lf 118209782210711)) (node (lf 105015777091735) (lf 819754096684089396) (lf 105015777091735) (lf 105015777091735)) (node (lf 66526426882133) (lf 119855224012890) (lf 66526426882133) (lf 66526426882133)) (node (lf 3162391) (lf 7010438362724686807048) (lf 3162391) (lf 3162391))) (node (node (lf 1564831) (lf 1035922479140667416) (lf 972881979022901310) (lf 1564831)) (node (lf 96114251522628260181950494) (lf 963870381587300406) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 1859683) (lf 1130493676355878932) (lf 1859683) (lf 1859683)) (node (lf 3293511) (lf 7453367386077380771848) (lf 3293511) (lf 3293511)))) (node (node (node (lf 4899151881) (lf 117657073008664) (lf 6272631656766815633428) (lf 4899151881)) (node (lf 58827831861283) (lf 136347495776280) (lf 58827831861283) (lf 58827831861283)) (node (lf 14497161352) (lf 963886874261880896) (lf 14497161352) (lf 14497161352)) (node (lf 131407076245678) (lf 1130500274902138922) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1187977) (lf 131948912001035) (lf 972859988790345750) (lf 1187977)) (node (lf 131953275027628) (lf 1035913684658733084) (lf 131953275027628) (lf 131953275027628)) (node (lf 14430134467) (lf 1117002667207360584) (lf 14430134467) (lf 14430134467)) (node (lf 2056411) (lf 1130525565817438282) (lf 2056411) (lf 2056411))) (node (node (lf 10330573028832560988180) (lf 119855223881735) (lf 7969849215037097885734) (lf 10330573028832560988180)) (node (lf 3825655861) (lf 98964502741044) (lf 3825655861) (lf 3825655861)) (node (lf 136903762043081) (lf 1103458883646619656) (lf 136903762043081) (lf 136903762043081)) (node (lf 3440925) (lf 6125057697579801018376) (lf 3440925) (lf 3440925))) (node (node (lf 12013838499) (lf 100059853537304) (lf 118754235842630) (lf 12013838499)) (node (lf 15235326147) (lf 963870384271835190) (lf 15235326147) (lf 15235326147)) (node (lf 1603338648727093284) (lf 1130488178931875862) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3473749) (lf 999873890375827464) (lf 3473749) (lf 3473749))))) (node (node (node (node (lf 1138823) (lf 3424613) (lf 666609717644263436) (lf 1138823)) (node (lf 125906229436549) (lf 119852807749656) (lf 125906229436549) (lf 125906229436549)) (node (lf 125908377215173) (lf 136347495432250) (lf 125908377215173) (lf 125908377215173)) (node (lf 135255904018598) (lf 1130504671874973722) (lf 135255904018598) (lf 135255904018598))) (node (node (lf 42334217805837) (lf 954857684640038923) (lf 7969849205141493235732) (lf 42334217805837)) (node (lf 97318390292645) (lf 7822239228152575868956) (lf 97318390292645) (lf 97318390292645)) (node (lf 44535388921925) (lf 119855223881792) (lf 44535388921925) (lf 44535388921925)) (node (lf 2056437) (lf 1130525564072607792) (lf 2056437) (lf 2056437))) (node (node (lf 83417800140907063963435012) (lf 136348502523968) (lf 6789149506826970382372) (lf 83417800140907063963435012)) (node (lf 1387137825643986964) (lf 954857684640202796) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 121510330671253) (lf 9150611997831264501844) (lf 121510330671253) (lf 121510330671253)) (node (lf 3219847) (lf 6051162634893771505672) (lf 3219847) (lf 3219847))) (node (node (lf 15944730714125) (lf 131949851967495) (lf 828759095439196208) (lf 15944730714125)) (node (lf 12416630964) (lf 8855419039062914973748) (lf 12416630964) (lf 12416630964)) (node (lf 1810651) (lf 137997836746760) (lf 1810651) (lf 1810651)) (node (lf 3391797) (lf 8781397851398063046664) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1409392645) (lf 3359091) (lf 6272640659568023879692) (lf 1409392645)) (node (lf 8486322024707295297670) (lf 981896874993221656) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 98531217785703672605851654) (lf 117654858416186) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 8121032805) (lf 1130504672546062372) (lf 8121032805) (lf 8121032805))) (node (node (lf 647199) (lf 98965375664180) (lf 7010456384819777716246) (lf 647199)) (node (lf 3288719399) (lf 7822320292945868685340) (lf 3288719399) (lf 3288719399)) (node (lf 6376005711) (lf 7822338331533634011208) (lf 6376005711) (lf 6376005711)) (node (lf 2007269) (lf 138001058168888) (lf 2007269) (lf 2007269))) (node (node (lf 1237015) (lf 963882479503720524) (lf 855774096133701668) (lf 1237015)) (node (lf 31339772698647) (lf 963864886713696300) (lf 31339772698647) (lf 31339772698647)) (node (lf 119311441748119) (lf 9150621006130030886998) (lf 119311441748119) (lf 119311441748119)) (node (lf 3260685) (lf 6789068426640514777096) (lf 3260685) (lf 3260685))) (node (node (lf 14832345229) (lf 85769020735512) (lf 1071957873766481976) (lf 14832345229)) (node (lf 1564735) (lf 954863182198292534) (lf 1564735) (lf 1564735)) (node (lf 12913288357382309134366) (lf 1130507969470382092) (lf 12913288357382309134366) (lf 12913288357382309134366)) (node (lf 3309887) (lf 828737102924939272) (lf 3309887) (lf 3309887)))) (node (node (node (lf 1105927) (lf 94560952975371) (lf 909804095912099852) (lf 1105927)) (node (lf 7046733833) (lf 1080981565829988376) (lf 7046733833) (lf 7046733833)) (node (lf 44535120437257) (lf 954873077803057216) (lf 44535120437257) (lf 44535120437257)) (node (lf 62129856897071) (lf 1130500274633703462) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 1695919) (lf 112159514787898) (lf 828744801788035094) (lf 1695919)) (node (lf 12819226791) (lf 8043744272225569259548) (lf 12819226791) (lf 12819226791)) (node (lf 12396716465226540220432) (lf 8855464086054305038408) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 16577781975) (lf 1130525565414785092) (lf 16577781975) (lf 16577781975))) (node (node (lf 963870386419851398) (lf 1035945571099918422) (lf 792724800862027814) (lf 963870386419851398)) (node (lf 105015642841239) (lf 1116991671687921716) (lf 105015642841239) (lf 105015642841239)) (node (lf 66526426882073) (lf 9150621013826612281444) (lf 66526426882073) (lf 66526426882073)) (node (lf 3293463) (lf 7969669054559328321544) (lf 3293463) (lf 3293463))) (node (node (lf 14966579355) (lf 98959939239960) (lf 1071961172301643838) (lf 14966579355)) (node (lf 12819218590) (lf 100062672191542) (lf 12819218590) (lf 12819218590)) (node (lf 15504023779) (lf 1130500273425743892) (lf 15504023779) (lf 15504023779)) (node (lf 3195211) (lf 882780300735184904) (lf 3195211) (lf 3195211)))) (node (node (node (lf 900799099506311300) (lf 131948911722507) (lf 738671708118220820) (lf 900799099506311300)) (node (lf 90068884532267569981440010) (lf 136347898544152) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 58829979623499) (lf 116555346772032) (lf 58829979623499) (lf 58829979623499)) (node (lf 7584211025) (lf 138000118366250) (lf 7584211025) (lf 7584211025))) (node (node (lf 1543675923) (lf 9329164346) (lf 6272640667264605274138) (lf 1543675923)) (node (lf 131953275011216) (lf 810742495222071340) (lf 131953275011216) (lf 131953275011216)) (node (lf 8043744303020015894674) (lf 954875279644983372) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2007229) (lf 138003608223824) (lf 2007229) (lf 2007229))) (node (node (lf 50029725442067) (lf 1035953267949748324) (lf 909818389160575014) (lf 50029725442067)) (node (lf 35737953558553) (lf 900818889976905780) (lf 35737953558553) (lf 35737953558553)) (node (lf 16711885001) (lf 1130488177992351752) (lf 16711885001) (lf 16711885001)) (node (lf 3227943) (lf 7010501413119470108680) (lf 3227943) (lf 3227943))) (node (node (lf 15235080355) (lf 981884780365135896) (lf 122052770775120) (lf 15235080355)) (node (lf 46734412161093) (lf 9150611981338590085174) (lf 46734412161093) (lf 46734412161093)) (node (lf 1099004218327990436) (lf 1130500273559961622) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3408215) (lf 999873891047030792) (lf 3408215) (lf 3408215)))))))
set_option maxRecDepth 524288 in
private def p37118 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4a329aec68d0ce94a5e03581e1252d1c7e38f935985c64a8238fc71f038a1c8c034935924f24d6e00c927aa6b307149a5d22f263203dc0f54727860a4d12391c24b0e451c7e172871e8ccb1c9c032874b0f02030c33282308f17214c3c553438e2a2cba99dd34b267636da96fc44509c11c8e1268da68e3f2d2494f934303ae4a8406581eb0e3e13042658ee88e3f0f6c19c92a105b6037c068806505861bdc38f849b25c600bc95292e501861d24391877f0496361c6cc929583e2183c118471f8e3e092c6cd471f833a0f6c19c92a105b6037c0eb92950586023c96f92c925c6092c6be8d7f0206019437b80c3269a1d1c125852b0e3e35fc2e58769242e062296fc08f033a075c03282c326a6030c3a387490e3e1c8c3c6875b26b237f497c92df03524d5a9acc08f058607c4325824b04f60a446bc53579bfa376c6c3935582c6052a9a9c0eb01ce35e29a7c2410496360a9a5c295052238da9a1c06903ae03dc0f5807b2632006493c5301908e1cca5a4d29525c24c04998929f0dee37ec9a181c5038e3864950809324f24b2406f82db005e4b0c6da86891cda397424d82910d0239ac3258b48a603021c045808d1c3239740ee9300a6874b846fd9343253e4d3c16181d72542037c1ed833926964d329a8c64b1cd54d3e2608e6ca69b018c06192ef02a14d2e9a48e68a68703f40819342a6931bdc29585390b9639ba9a3c0ef01854d1618c926907611ec642c87b0a6874a9470c534181ba0f8a99fccb5267b1c3465b52df811e1bdc96f8e1b01861d1c3a4871f0e461da43ad818902a2161c29585cb1d0d4cee1478db2a67339ac99bc60f1dc94cd642a873aa66738643078e24a66303bc736532f8be24a6e34d929b10351c163828d56a65b0154059532b8efa4ca642a878ca64f196c6a953258186028c991c74510a61ce2990c057016d4c7e048804b01654c76629865b189d2bd637b8d5118a2060457a531b80d601f498cc6fb0df24c5e025804d03854c5626384cb1dc94c4e3ec872981861ca43a753118e464c3e3a480c2a61b030c21f87492617211c3e9530980ca019c7345307899e172a982c1ed05154c0e1f8853908854c0693c82db25ff00b414552fd8c960fc42c38488a523024c94852fb8eb6052a97cc0fd02064a9470d529d81ee4a72177c2ef0982367a97bc04d00f54bd602692428f371e6c06152f3908e1d6a978ccbb1966198c65652ef8eb6211c3a4479b8e961c9e91f814a85df0b0c9718d9f01861a043a682ef0e4e1e6a976c1c703963832975c6af0d4e4ba630b8238a5cf192c70352e58116023470d52e381de03ac6cf52e185be4a8296fce1b038e37f296ec091036e4a323abc8530ead4b6e036807aa51f4a3c39752d98a7205423b6c8390ed94b5e0eb80e0a5ab39146c1844d1c914b4e3018442a5a30d541ed52cf838e052a966c2df06d94b2e1258e74a59306ac95552c7a55e4b0a962c8550ed14b0e37d82b50572025416d92bca583032406583dea57f0ae495ec1f505154aee77d92b989763c1290fc49d0dee12a47798ee31e0a019c25e83ed088e4ad478984cf0b9614ac90f52b790a61f3a95ac4bd00ce072c38dc0c30e8a1c6c3f484daa5671da4958c8550e8d4abe0eb92ad85aa0f7a955c6f72553024c0cb52a781e201ea952c1dd24f14a8e0828158a543075c1ef475390aa1d4a94fc1d707be032c06b82df05aa39d4752824b048236a472d929d809e01ea94dc859107d08ae04a822aa47b025c91e5299809601ea418c85710614a5e1ab8158a5231bdc948422b85b60a1a111c223003608aa94ac35707b54a4e0499291821a066a947c8530e894a3602980b2a51713247795289a50a396a943c0c901960f8a942c1f3046d4a0e03682df03e608e2940c6af0d3e013c02885fea4ff007493ec031044149ee07b807aa4f31bdc1eec09303350f6e1ee80db07b549de171867701ba0f7a3d7c6c1083216b4290472b8e561eba934d2690f6149d636085710de507f60fe81ff0d7549ce35e857d0ddd49c60c081a08f3f215c3cf526f8d860c2c198526d83ee00ca935c6bd09da15c409785228f5321643d4526990b21e72933c4e70a1149962d18702869705241a552638eee1fd642687f4900b201442c8772a4c31af4378472d8e5a20142c4525f8fe2497642c8804a4b703ec17a52598d7a1bba92bc53b0fe21ff642c87fca4ab1ddc3d0c84d0f4117ee35f85faa4a71554928c4e50a0d493e00c802f085d493603480f900f5492e0828132a49349247fa84511fc949269228ff908aa3f8a923c133005a089a922c465089e3fa2921c06901ee01f2000c0070006000425e844f0a6610f40a692418faa48fe41c875c83f3034c06c803283ef07dc0fc86baa47b133c24d523b865604ca91cc0f703aa07aa91bc6850d1a0b5c91ac4d301c113fe08584fea46716a425952318976137a917c0f7245b01a403d522b81ee01a4237807c901f214c4075229820a04d2913c5a9096d1bd62bf86f4a44b1af437a522380d203e403f522181f60bf290fc43d243b136c90dc7cf2433214c3f4454f8a9e1aac2a452179b36161c6d15215843e085c01952138b6248461dd8702a41f16c4381520d85ba0a1a141c1fb0505207642b881ca41716a4381520988fe163a903c6b50d56187430b82e1046d481627884f30065480e117837d04d1) (ReplayFast.packedGroup 6 0x38fa9d0c7d308794e7e1d68e8aa70f126c74b47cb908e1f2a9c1c7c10fb14e0604882a3050d4c8e99180c2a5670eb406192b3030d4dd606184e124321d129b8c2d70d094d7e73b83ad1d1d4cb604a8b8ca54b03d417a4e3f812a0a7c1444bb180c20394050807916974c0439e4b29875a09e24f6c0fb13d929e60368a649427077495649ed83a649e4010802d2522024c35986a7255e27b41b84727811a09e20cbc1970e4e246c0388b4b2522024c37d86b30d4e074c93c92c900424b1c1b88b8d056a03ec4f6c2d305fa038411c89978cd61ece35786a70c2d1c9e0cb80710126074c93c92c9005a2d720cbc727165201c4948891b0d661a9c0cb836b1c7e4abc1308e3a832f01c49488b290e4e37e404986f703a6065c0d48dd702c60dcc34f86fb0d6601c404986f703a6065c0d48335142627b2393c72700e2024c48d86fb0d3e1bdc35989971696088453c81d3032e06a4198839d0f652d2e94886b30d4e00b40f992a506e129e63868726932f024c37b801903a6066a393c0710126246c37d869f0dee1acc0e9819703521c9c5d88331073a4dc2393c07103a649e401692c9132e315c59492910126246c35986a7062a29e45a58b5d0e4e4d7c1b547278df61acc35786a706e61c9c1df8371171a0ad407d82d301c208e417e866b0c2d29e60e99279003200b404986f7032e06a4948828d044237e46eb816314f1374e16982f49653081c03880930df61a7c37b86b303a6065c93c92c9035200b419a8a5d04162d745a5871116512d7637d82b9056e2b5e168828a94bb2ec43888b708f671c4465a408190ae1eca038c0811ba64e0c03893751c3901c60408dd300e22896034938680e335fc0388b5d12360d649cf4071a65a4abc56b807100e6388451280811ba64e0416980fb05fa0bd433c828d14ba07ac2e8819d036e38a47168db1097e138404480a11a871fbc61fc7c10e8529766fb86a70d6207647168e250aa214e46468c3f078a350a512c0811ba6246c03b8ad705aa0f7c0f081e51c5a4e7c1aa8e1914ba0914512539f9c3e099c7174ad795ae3882996d32d1c5d1d063c888150e814e7670b939b81ea0aac17a532d8102374c34f86a704ce097c3778e1f144b385c378c32b07510c5e04880f505564cb2040c1150df61a7c3598081062e0cc43784317862e385c5128d7f2733013c9174a25862e385c48d939914f21c44512539980c2045437d86f902c601dc03981711bee38ac1ab81d506b2388470c82cb0496387407d81eb0ba2070c7168e2901220aac02a81d1097e0bfc17a80b70cf20b4424e84dd25ca1ca639487ee81030c549cd8e1f07524e640408d7ea7370e241c78a24a7330c5c48d83731426058c6fb835916bb38641298e2e942729e45098a25078a1c9a18bc11512361bec34f86b3040e0cd45ae83171c3e0ea40408d7f048a386496883591c4237dc0b18ad794f2284c1e28a248103045437c869f0d6201a49cc8ad70a46149c2be805101014e6603486fb0df2070c98c92a696bb1a7c37d81150d66081c19a891b16ba2ec45b886f1078a38841aa8e19048e38ba5c6c1fb05b20a2a549cad713da2e3408c8a9295af4e6408b811b15ad4e66528811d137d1bc670f869f0d4e27b41cd86f1175d4e5e706870b1c254e5616982368f0f20f43c3539388a64a3e061928f00f14e3641c874aa70735fc9bfc06927194dd61328e2ea6cf01ac082934583aa0562532c2d32509246e48d8c072705281612b8e169237246c5e48a0526fe0f6c1cf8ea8940b246c37d869f0d662814197833114ca4d9c7104a6591e62992502ca0506560f6c9ca4a0592361bec34f86b3066a0f6c9c78de326ea284a48dca0517be2814184891b040e0f6c9c98373272e4d145b85397a7264e3c1958de326ea28929c9cea9070628929b3d2af03ae0f8c16f935f26ce38729afc1d7255e1bec34f86b326be4a949648331005a0064961822096932d2472f491b940a1bec34f86b32726246c19a53958d661bec34f83350dee38847218093020e066493c812b01aa032403d8d9104be3b3a48dc3db123629947105393940a1a7c35783db16e2390c10785fd19454dfe1c1837713d94dd69ca8163009e3642532c6f726e928169bf83db140a3aa49c7813f1c421a9c35883a7272e16cc52e81490e224e4c6a14a5d8b661bdc35386b114f229942da939314b94e5e04986f71d9a077c0cd8019020e378c9ca871114f14e560b1922f1b214e4e2ba854a940b0df41ca8a04a7231d34061538f9c424a44701538d809a49ea3f9c8570fe54e2e182831aa7130c141d8538781f24bda9bec28b1cf5301e603937d18ad4e163408c54a707301c60d53819c32388435986a71bee0dc41a18bc9180f301c1e083cb196d301e60383c517bd4dfe3888c06a6fb0f1c5e4537b860a0c629bbc09326ed4de60ee83e2a6ef0a24143802d01b649e29bac1d3020e066a9b9c1d325914dc665b936f8e2a35ca948c1db25214dae04986f726d54db604986f7006e00e46df8de326d7041c0d88198a5bb03cc96e53699c36192c713471fa5c21c7c12482631ce51c7e970871f1cc6093475f53679c32092470f5217a42e35fa9b2c4d326b94be675d82631e214b660318e871cfe4be40e792d8a6c70fc4009536183c20d5c1f14e3384ae38ca38fc2e50e3e4d645a4535f820e4a92946c0c9019e)) (q (ReplayFast.packedGroup 6 0x4edc18b8a6527de373c19c93c98e160f5a946c6b10d4e154404c819f27de37d41ea8dd09b83035406d80c9038a01d40e9932d25ca0f449c383cf276e018406193eb03aa0764a0393f30e92211c3e9874710aa1e3406e80cf0df21bdc974940b27f24f249fd92d5051a4a346e093f709654b560e98075265a4b9413c827d03de396c72b864b25a9502e06a80db00ea0f441e7932d25d2032437d809928130adc17a54078d621a9c2a88e8b1bfa0f5474353eba70e0f3c03a81d301ba036c06a80cf0dee4fac24d93bb07e6388aa02c70b0b79500e24e8496a803114c0b18078a7ff127426d53fd82c605329e4cdfd1b5e37e494681ef27914fee06e80c9019e1bdc24b80b51b8a161c6e553f980ea4cb41e793b7270e0f440e992e5038a032406d80d500b6014c6db93f31b814fde1f9849aa5d31abc35381f325d14fd606480db05e94fce03080c30e92211c3e9874710aa1e3422683ed087e180c11c81ed274b4e9413c53f1803608e29f7ce0d1bda372c081819f030d4fb629c8e06a7d701d499681d327d3065c9f3d3691c614f8e3258488a79f07140ea81d91bfa3a1c29c870b0b0e17029dbc2c7276d4eee3a488470fa60fac0188061089a4ebc21f53b3867208da9c3c3cf099613240ec8f12879f0f3c26484bd03b23bfa1e7c0dd01b619d433c86770c0601d40e9932d25ca071406780610dee4e1c1e78e891e060b1c22980c327661d2426e8847093a1f4c24b843f07e23be21e7d38701ba036c33a86790cee180c0e98075265a4b940e280cf00c21bdc22c93b327760f3c220843f0a720fac1f8849b03aa381a1e7d2e5038a037406786f70fa61f5442388390e921d7406182c71c363a0c0ea84dd1bfa12740818539092e054474083cf0792161c62553bb80c2033c06e81c500ea4cb40e992e501b619dc301938708b24ecc33a867903b2138477f53b38dee1fb43f788470f821f4c3a7843f01860fac1f882c72753126c7405387a70e075c767538781ba036c33a86790cee180c030845925a6075c76581d51c0614e4945d28b08814b4e0ec81d71d994a2e3e7928990a61fa42704a05a6021fb21e8c3d1140a075c7474a0587a2281474a84c903b23a7a502c3d1140a3a52942c64b0e0e315a751c2c7075a003c008818d090209fa502c1d300ea4cb497283d11cee0b1c0e2806101861d2442387d301ba033c37b8ea308b2281421f83eb07e24e1a502c0dd01b6180c30293ba8e0b00c411b43d58a721c2c62043d181ba036c9ae81d300ea4cb497280610dee4b849ed83d103b238847698e7b1d9a075470181030e0a4b4a1e8d3cf00ea4cb497093db25124f8c0ec807525c24cb49ed93cf2512074c97281c500c2030c3a588390f7a0f5438593a91d0e0eb41e88339250a095c72b43d583a601d499692e525c24f6c0e2806101861d2c41c87bd279e0f5419c83d3140a095c9d94a0583a601d41d6928514094a260e98075265a4b940e28061273e0764789928b01861d2c41c87bd07a2095c94453cf80c2074c03a92e1265a4f6c1f393cea7c713349f153e5851e2c629f1c4cb03b23bb29e7d32d25ca1bdc0ec8e211da639ec76681d51c06040c969864b0b0e1c446ab52d3838a4f3c0618749108e1f4c96983391d8e4f8629c934ca5f7211c97d52bba62a4aea9efcecd03c6380a9eec74501854f6e9dc82c11cf501d60ea8074a7b311a427053d788a613829e7c4c91d8d4f369e682cd059e39929e6ce7505963b4a9d8c6f71cf63a0438585871aa516de30793b080eb01d42db8dfaa78703b470447058b0e192c38245b784a6384203ad3c30b6e4f3c09f86b30d4e0efc1b881d304a638bc1a182cb03b24f3403a93c503024f560f38a9c80eb1bdc03a8bc2a7a7036c9e8c6770d5e1a9c30e45b78b6e4f3e9e180db04a64a84767484190ae210434d45b7a78604fc35986a7077e0dc42db81d9279b094c78853cb83e20eb49e4c28d04f14ea60ec8e2c8b6f0d0c9d482cb027e1a9c35885b30b6e4f241e285b50aa22f029e4c1d3279214e471253c98b6604fc35386b10aa22fda2dbd3a900ea0f140c081e7154101d6081808b0b6604fc0e286a70d622f3c2db85b5269a2f042a5857313ea01d45dd53c3827e074c06e80db019e1bdc35986a70d62386495081d906e2399473793c3278e161c735849b1cd215440188539051639741d68bc1078e31029e3c6f727520f041e38c4aa787076473780db027e4a8473286b30d4e0dc40e98e1901ba033c37b93c31cba0a2c018849b1cd6161c9e2c6f717b2327c1e58c14a787076473780db027e4a8473281d31c321bdc35386b1075a308460a85b50aa2304a9e0c24b04a63a8a91dc05924754df606d80cf03da07c49be53bf8c0619da9dece8b1c7e396a9ddc6771d494e769ce8e1ca7730b1c15e8e8ea6d700dc01c8db526d637629dbc2cf1d154ed6764833d1d614b5606e80cf00c201bc37b8e4d093639241f583f30a724b5421e53b3a65a4a1471b52d381ba036c06a80cf0dee3b2424d8ec700620fac29c92d3047d4a1606d80d525094a2619c80db01aa4a229d8c44d087d4ebe3018238a75b19e417e53ab899a4a2a9d4c6f717f20f145e153a784a63b3a9d2c28d05e9306e74783431bfd301e6038c1aa563004c06192b10e391e4640a8790a57b38ec73b809525794e8e16b8676a73f4e7c7184e3f83ea) (q (ReplayFast.packedGroup 6 0x125c24d8eed093a0fac1f98edf089a3bfc99084bd01da19d433b86790c06137490d9418830b4ad40c2932185ae0b8474f824b1cdd061695a8eff00ea0614a058e87264207249d453218cee180c95a8ef728363b349908eed282f12ec03083f1282d506e33b8603097603b40458061058e030c3a3874910aa211c3b4878d0fa63a8c776941980c2505e229843ea8174ad404a8e56830b4ad477b8eff00ea06149d453219dee12ec076808b00c21f4c423874901860af4a054185a56a3bb422983f1019a034c25d80ed030a022c03081c91cae3a1c16380c30e8a1d1c3a4885310aa211c3f4878d0fa610fc30186710cf2137424e847f093e128413e8edf1b960a349904e57971a0a2c73781f5048a395a749c06109924c44749541581d603946dd4e9380c21f4c21f844d1cce092c74953fb892e12749c352b5a56a0b8416b82bb01be03442c386f727be125c24e93faa8271fa426e53fba7f65046736940f84963a6a9fdd38727f339a49f7c24b1d294f7e74b92fd849639aa95ac0750df21bdc9ef8675256a025c24b92fd09354ad69ef8675256a161c76492af0d194f7e95a93f90b0e072c0458075097213447728ec927de3bd41f192e901da0ce40818539269a0af49ef53f98b0e01d49fc93d907be39ea9fcc07527ef0f7c76452b580ea1be437b92b5012e134424b849b0cea4bf601283f327ee038295ad2b5058e4fe42c381cb030a022c03092e91dea040c07684bf01861d143a3874910a6215442387e90ed21e343e98187281e3bd425f80ed01a603640668ee508a64d8c97e8278a56b161c37b93bb256a025c268802509354fe6035818500ea1be437b92b5058e4fec9fc53f7a7ee12da9fcc5870396022c0308ef501da12fc061874510a61fa49fc940f8cea19e4772940d897e03b49eb53f98116161c77a80ed0396018425f80c30e92211c3e9874710aa1e343b4874510a61fa4035807501a60334772845326c609e497e818701fa003c9e7c43d275f14ac0ad536380c207b400881f1087e4ebc73552fd833a1be414692fd016602e402b84aca5fb3bd425f8dc5013e136a95ac58727764f6497e8e7e830b060c0c292b5279e0b8c9b18ecca79f01d49b193a987be3b329acc02501c14ad69d4808b0dee4d6404b84d1092e12749e782bb05c63b2c95a8ec6a79f4d6404b86f709a2125c37c849b07e612dc01293f8a6b34ea42c393591d914ea62c386f7075a4f3c011801f004a035c06c828b2751502e9578e9ea6c7022c1d68e87012a2e3416e93d9051639bc77b81ed03ea0b2c72b803b1dfe018407684bb01861d1c42a871d26c63bb2a03c2e307bd4fee04b84d1092e126c07083f301e612da9fcc0750cea03849fbc0f50d194fbe03a8ec905c64d841f18eb106c6093c73553eb81e603829efd2af1d2d4f3e2c383ad279e39fc77293d9812a0b7414580310dee134424d53cf875a4bf62c380750df21bdc9dd809709a2125c24d849d00620fcc25b92fd01e64e1c07093c385ba3a0a9ddce81012a2e3416e8dd0a72f187433b538781164ad6076845325694bf615d82c101c20a2c07a8e769ba30a2c73581f5079f0914726407583a60f3c0768e2900ea0f3c0768ee88e0b3c4c29c8e1280eb1ac40ec86a703aa15440eb83cf01da01d499693c31d061c1437b8ecb1dfe0eb4612c53918791c1603a932d079e03b474181d71d960eb40ea83cf01ba4f0c35881d90d4e154407680e5019e01bc37b8eff1b8e3c0c2c3853908b23bd46128497095211d21e7c1d3079e38941e781d300ea4cb497281c500c21c140ea81d703b24b546e880c30e8e21543b48e051cfe3b1c0818ef1875a0632382c3cf03a601d499692e5038a037406d80d5019e01840eb81d91d8e4b546e880c30e9620e43de8ef10e094a161d69284a5d338342c38e068e0b4cb473f83ad0dee3bcc77685870e163b941eb849b06721c12778c1d300ea4cb497280db01ba0f3c0eb92d5038a01840ec8dd101861d1442987e9019e1bdc33a86791de23bb477484690b0e1374a018ee4a5ab4b541638ec6a5ab4cb473f528da76e4b526e8ceed097e3ba21e8c6750cf23bc49ec8ee8879f074c03a932d25ca071403083cf270e0f447188e1b27d60b2406143d1a51a0f441e78075265a1bdc35386b103ae07649698e7b1da6374470185510a723b2432585871a714b5673d82c91da54a361e89387079e074c03a932d25ca0714030813f03c24f7c73d8ed30592030c3a388550fbe374497e8ec89ba3074c03a932d25ca4e1c0e2806107a20f3c7698e7b0592030c06e80db01aa033c37b8daf89364eec1f98ec487a34e1c1e781d300ea4cb497281c501b6035403093b701861d1c3a4874b10aa211c41c87690f1a1f4c40993eb03aa07646e083d1251a061ca03800d0202040c13c8dd1051a4ba496e8df9052636ba946c1d903aa01d499681d301ba033c03086f7273e0eb49e78e831bfa3a1c74084530a72126c1f5843c9b834b9437b8dc11896063408193969b834e7c1d68dfd1d0e1c2c29c85c087a306740e98075265a4b949c381c500c20f3c9db80c327d607640ea874b10721ef43a488470fa61d1c42a878d0ed20f4406a8181280e370494693f727de4fe4146827925aa07bc6fc53f981ba032406786f90dee02cc05c801d00ae126c25653ef8d621a9c2a893ef1b9e0f546d753f7a65a) (ReplayFast.packedGroup 6 0x28423e817f82fe004a053c18511f6029c2db83d314ca03b4769d2e11d952996053818511f616dc1e9860d05924eac0e5808b00c2030c3a287490e9a214c42388150fd21f4c41d8a6525c23a3c7638ecb0ccf3b4c34093fb0ccd29960c293ab014e23ec2db83d314ca18329fdc4530b0a1964270458588a6025c37b858494cb022c0e582c914ca3b7e9578eca94cb4c84030867f81861d1442987e908a619fc27043d38396022c1d68a6505a64fec53282d3058e4eac03080c3283e1d143a4874b0e16214c42388390fd21f4c3de83d294cb29940768f050e1601cc50a4a65858e09bc9d5806101861d143a4874b10a6211c41c87e90fa61ef4532941f0e160f4e1e994210d123b7c74d542198ae1bdc04b93ab0d12316432c86811d2a114c2c2c58528314ffe9ff8498a83f4eac163806101861d2c41c87bd0e92211c3e9874510a61fa47798ea51e0a3b4c34483d31dbf0bb462c4a65a7560184061874d102a20ec3a588390f7a01b4a0f870b07ae0ce476f806d0df619a433c82fd01ea299415b82f6a83f4eac03080c30e9620e43de8749108e1f4c3a288530fd201b47798f051da60f5c19c8e931dbf180c11e4e9380c2030c3a488470fa61d1442987e9012e1bdca0c940d07d619e424d8e79819a0bf22dbc0a711f6061473c8edf0b6e03ac0768ecb05aa3a6a2dbc18511f6029c73c8edf0c1a025c37b80df09360fcc1f582bb2756072c045806101861d2442387d30b6e0b549fc8e930c1e507672f8b4904c2398a2dbc1850c1a01847638e650b6e3b1276fc0970dee037c24d83f307d60aec35386af0c424eac0e5808b00c20eb476f80c301da3ba4782870b18a6502e3078e6c9dbf0aec35386af0c42072c3a588390f7a3b7c38583d718a608bc734921f8c0a39ca76fc74b10721ef43a488470fa61a9c35786212756018473a8ef31dc63b7c22685b5087939e673c921f26b303ac0768ecb255e3a6a90fc0a7030a39e430682c92756072c045806101861d24423877f243e4fe49ac93ab0116072c30682c900c2030c3a288530fd219fca06521f830a4eac04581cb014e39e430682c900c2030c3a488470efe1f4c3a288530fd223eca05941d0116072c16480610186487c9c3541d9da64c82a05d3591dd1487e90f9320a70f4abc732521f8e9a205441d82c90c1e487a9acc2c900ea01847368ecb03e2183c1f1833904614c869578ec69cf3061435388fb0d5e188405381cb01160eb416393210e16314c9ac80ed1cf14d6638593ab00c2030c3a2874b10a620e43f487bd26b20f5a9b0c3f301ea12da9acc70b0d4e1abc3108c5327564d8430793591cd94d861178e68a6b3315c32c93d6a6434c840768f04a64339d416386a70d5e18849d5806101861d143a4874b10a6211c41c87e90fa61ef477993ab1dbe3b4c7825311a6b2126a769c06108a63b4a76fcc53045e0f5a769c0970dee16d457cc43d0b0b136c1f5849d0931029e053858510874cb49708e7a8b0b029c2c2884305b60b4457ace6504963a3a421c585030a029c30688fb1dbe210c9e682c3059a4abc72f48438dee025c1458031093212740fa8287051a1a9c35786212756072c045806101861d1442987390fd24ea499084a9270202c43448af910862bd426f8e799cda183c77448438cb6197498e818115e5183694f8ed28b0b029c0c293ab0396022c0308e8b1cba39ec16685851dbe4c443064585830a3a2c72e82cd1cfe23ec04b86f701be125c24e85848c1b1d6c03a83e306724b641278dfd26c239e2053c8fb012e1bdc05380df0576125c24e8843265a1832421c8fb012e1bdc05380df093600c442182d1270e0a229fdc0eb01da3a6a9c3c1850d4e1bdc47d86af0c42025c24d83f3092e4ad43858af98df212dc34480b115f2060462b8c530cb2316295ace751ae3092c752484391f6025c37b80a701be125c24e82bb0c1b39fc2c2d3871d05029e47d81851dbe029c9968e7f265a4edc04b85850b0e1bdc74183ab019a4fea1d5d32d1d063a2c38583ab0c161a2495a8e768c171a1417e43aba65a3a0c22993ab0116072c03093b701861d3440a883b0e8a214c3f48e8b0e160eac90f86030c16183434d8843107a20d4a0586891cee1a043298d70a81701b404b86f7047200c424c849d05fa19e426e521f8cfe19a276fc0eb01ca03b47418e9b2702371a053c185077e4f3435386f711f61abc31080972756072c045806101861d1442987391dbe1c2c90f828705160a3401881f509321274053818118ae314c32c8c590d124e0499093a9806e0292053c49d051a0184061874510a61ce435386af0c42029c990938101621a2457ccafb15f2196457b53219b6a09146d9521f8e1606149d5808b03960efc9e6806101861d3440a883b1cfe397430786690cfe3a0a76fc097011601d437b8e8b050e0a2c146803103ea126472d849d243e00ec0528dce9ba3181477c48fb830a161c47d8dd11d023b7c76482df05aa4f7a76fc5871dea3bec1d6870b1dbe0b4c9904edf8b0e3bec38583ad0d5e1a9c310933918a537460688b8d05a24f7a47dc5871dea03b40c28efb2756072c04580611dbe374474082c901861d2c41c87bd11f54c863448e97256b1a0462c48fb80ea4fdc16481cb075a1c2c47f88fb07a6038407d83e71d2d374604a8b8d1ba13b7e26a81858dee4ad40c2809709a2)))) (q (q (ReplayFast.packedGroup 6 0x192c47d541f9b8e299474153ef88fa03b407280eb014e399c77a8e9b1b8e29949428e8291f71abc35394211cd911f6053807508fa133c47d941f27de3be4774940f89824f5c77953ef814e133c734940f0b6e4fbaa0fc8fb014e01d423e84cf099612f47828edd05c23be49ae4edd899e16dca084edb88ae113476e48fb8dee029c03a847d099e172c295809709360fcc1f58497093a23ec16381c90116018406187450e92214c42387e90fa63b6c76b8ee92783117c26d4ef9812e1bdc24d83f3004a125c16980e101ea489a76dc061171a10f42268eda88fb11f4a0f8ee508fa507ca12447d91f611f477c92851dc93be623e88fb058e022c0e4806101861d1442987e9014e374477992311df23b92918c2e126ca0f4616983d09df3029c47d82c70116072403080c30e8e21543c683ad1cd207c413f847f1de64f0416b8ef8830b072404581849df30184061874510a61fa477c9230a77b0d0c460523184a63c0a77ccdd1246219e433a8ef29ba3134c779447d91f60b1c04581c900c2030c3a488470fa6029c03a86f708fa4a1477c85cb0a564d8c6e88440a6c7114c77a4ef991f60b1c04581c900c2030c3a388550f1a11f49428ef900da195c3a488470fa60eb406f8ef508a64d8c13c828d277a3a5c34486810e0e31629dec4530116072403080c30e8a214c3f480cd01be0be477ec67909c13be623e88fb250a39ac1298ef888fb029c23e8efd277a3bec9f8c4d327af0b849ae53bd91f60b1c04581c900c2030c3a488470fa61d1c42a878d0ed2029c03a86f71d464fc406f82e10b9614ac9de843c9dfb11f49ef88fb058e022c0e4806101861d2442387d30e8e21543c687690e8a214c3f483ad014e01d437b8ea32852399c2e5852b087a115c2e88efc88fb23ec163808b03920184061874510a61fa4053847d05a64fc477d84d30cea19e49eb8ef4a7e301b447d82c70116072403080c30e92211c3e9874710aa1e343b4874510a61fa41d680a700ea1bdc751931508a6505c5c6843d0c06127423f84a10a564fc4479827d0b960a3406684d3016e373a23ec0a70d5e1a9ca158efb09a611f2a15c8fb058e022c0e4806101861d2442387d30e8e21543c687690e8a214c3f483ad014e3a8ca14931505ae3c12a14c07500c21bdc2298b8d087a11fc295827f0b9607c42698e74a62b01d403086f71cce172c29584430c0619dc7824e6789a63c125c6c45309b523ee0e480a7011623ec5c68e6727b24c54a07cef309823ba298ac4cb097a3c12733ce7f097a3a0a5c6c6f700ea133c2e5852b012e126c1f983eb00620efc0309315171a4f6414593cd05a2030c3a488470fa64ad49fc8061087a110c226860f1ccd4c5637b84cf012e126c1f983eb092e127473f8e7d285211343e788530fd2136c74148fb91f64c5447d82cf0392029c045806101861d143a48853108e1fa43e9940f265a3a0473f93ada65a0fc4a1493ad1d0639dc34093d6a85301d403086f70b9614ac21e84531d054eb6169932d019a3a0c22993ad09c1503e47d82cf0392029c6b8803b27f20b3c0e4817fa7be022c03080c30e92211c3e980750dee0fc40bf8e5f281e037c2e5852b087a114c736540f812a0a2c0fa8e3282ff01840618749108e1f4c3079417281d00ee04a808b00c2030c1688e3f14ca0a1c145828d03da05fc01d8ee487a703ec070403b8e8e215438e874510a61ce404580611c92370c01d83d282ff022c03080c30e8e215438e874510a61ce4a14803b048a39ac6da83f102fd50a63a388550e3a1d144298739011601847268db307e200dc0bfc17f014135c6167808b039201840618749108e1f4c7408e5d1cfe183ca0b8e8291f7029c47d8e8b012a2e3473a93971ae14ef62298f04a72f3a2c04a8b8d1cea09149de48fb89a64e5c99682e10cea39fca13867911f63a243e7845910a61fa42708e82a72f1ef49e19397284f507c772942589763ba2a0fc4c3097a3bd29e1c2c10596397a9cbc7bd0392022c03080c30e92211c3e993f911f71bdc03a84d30b9614ac03093bb07e2110c21e860308a64f0c33b47bd89a616de35786a708fb0b5c9cb418582060d0c9a640a7830a029c23e85b707ae3b3447d941e87af1ef404581c9075a0f5a3dec0ed1dfd0f5e1eb87bd1d3d23be340868918b2198c62a47bd84ca3c421ebd4251e263bb426582c900c2030c3a488470fa61dfc477806d0e9620e43de874710aa1e341698eff284e50643018239047a07b419c827f0cc60f5aa13c2d3012e1bdc1f5849b019a182a477cf1305923bb4265807500c21abc3538e6f0c4207c4307823111de110419c83430a56057c70645b7814e11f47438097171a39bca1385b6a84b50947765427812e0b4472b542588a63bfa23ec185014e3c4c35786a71dee11f407580e51d3e372c9578ecd14ca3a1c32583ad1dda185c7888605189d508e7378f130d5e1a9c77694218c424e063078c4e94cb0b449c0447d814e3bdc23e8ecd14ca507e9708e6e94cb029c47dd2af0b6d11f60c280a71e2611f499692851d0d11f60c280a71e26131c04581c900c20b3c061874710aa1e34737847d1d0e192c1d681f104fd11f60538e6f030a3c4c263808b0392018416780c308fa16de1258e9e88fb02543a388550e3a1d144298739014e022c03082d127020a1c1458dcb051a07b401b83d3a752) (ReplayFast.packedGroup 6 0x3ec0f553ff8dee1abc3538eed1de618843858d531896355c4bc8659075a356473f93cb85a24eee04a828726b30bcc0704ea388763a8c7634f11a7c6120c73d84a114ca36fa751c43b0076018475187d89daf1c2c2e047d980761bdc7768e691de61c2c62583ad0fb13a8e0e484b901be034c04584d11dca39a416580c30e8a1d1c42988550e721da43c687df1c92120c0038ea31caf39fc53282871b860a340524e4985960334069808b093a127c2508ed71b86299402b8e7f279602da6e0c1c901163a8c3ecce7f048a38fc724443b8076022c03086f70d5e1a9c25e84530fb216dc9e6862108763b34732860d0396395a21dc7d90b6e4f3422984bd0076022c0bd807500c21bdc0e480c30e8e1d243a58855108e20e43b487d3102637e429580fb0876025c24d8025005e0384168815b1b8110ee3a488470fa61d1c42a87df0d4e1abc31084bd0076022c21d94191e224ce4307848325134f8c2508e5d14ca36d2788c749108e1f4c25e803b0d4e1abc310843b28323bf673a8ed38c123c5a21dc6f707e210ec77b8efb0e16354a6fcc43d08820fac1f8940b26723bea3ecc453097a00ec04580610dee1abc35387d91d9a39940e58df90c1a4f343108e578c1e030c6a98d4f0e8a384632d92889bf312f401d808b00c2134476483f11bf2505c3048ece9bf31f443e98855108e1f7c3a48483018612841628af99b7e299473d47d988a612f4045807500c207243ec93cd09aa030c3a288530fd22be42958df901b2034c37b815b005e4ffa6fcc08b03920184061874b1072204c3a388550ed2037c069803b02f6370472b8e3f0a7237e41228dfa95f31d2442387d30e8a214c3f480d308a612f403086f715f11f660e480df01b2034c25e808b00ea01843ec852b1c22030c16382cb1cde397429c828b1bf600b40ad4e1189a2037c22984bd0e8a1d1c3a4885310aa211c3f487690fa611f4a0c8c3f8c0623be77e86708fb313440e480df01a6114c25e808b00c223bc06182c705964eec72e83f114ca0a1c21e8db5051a1f642508c3f275123be03087470e92215442387690fa611f421e44918922182473785391bf5124678885391c2111f60e4803b0116003c1f8818d075a4eea01dc47d26b200ec9708490807700ec24892af27f1124601d847d1d8d0b3606192ef0299029e171935c807711f42488ed309220b3401d847d014e022c03088ef0c1a132c33f8c310fa6211c3a480c303061a9c35786211cda1a243078c32a63b0fac1f8940b1de923be248803b08fa4f441718eca89230b3437b80a700ea00ec2e5852b08fa022c03084bd08a612449968c510c1a4b8473d8e8f05921a0427087ed0fde211c3e087d30e9e1104061818311dd314617094288923114c25e82cd0dee029c03a803b0b9614ac23e808b00c250ac3068c3118a2060c06193ef0921314635386af0c42314498e542b88a60184a1482e315e90b3623e82cd1dbd1ece1b183e2859b0b3403a803b1df211f43d9847d00c200ec05386f700ea172c29582cd05a6114ca14860d097a022c1f8843d0f9e1f4c42988470fd21d2427084db094211fca1580c3030623cca16c0fb284150ae99682c90cc236dc4cc80f5284150a625e86750cee19e4945c60325150b3623e82cd1dbd19fe26586f700ea172c29580610cfe0fac1f8940b26724d8c220540b8dee4e1e04b849a8cff132c37b80750b9614ac030940b08850b3623e803b0b6e1834166860f270d0b36030803b014e1bdc03a85cb0a5611f42db860d08a619fc24884cb0d4e1abc310808b059a4c76265931d2515124626586f70e8a1d2442988470fd21f4c26d843d088212741f58491267119fe229847d007616dc30684cb0d4e1abc31086f7014e01d42e5852b011601841f8843d0f9e1f4c42988470fd21d2427084db08fe19fc166c18301860b349c3467f8cf2315c32e8c32807711f401d8ec70cfe4fde74a92e12643092c734467f88fa4c8401dc47d00763b2c33f8e9b25c231561258e6c8cff11f476f803b88fa029c269860d099e12e4045806108a600ec164867f0d124fdc9708ec91d1e192c3408c5503064dd29fbc0a709a619fc344847d0c1a00ec16484cf0972022c03086af0d4e18849ef864b27de030c0c18c3318ae197462a53ef8e92211c3e9874510a61fa422994170c1e397c421c68109c119fe23e80a7099e19fc3d9d2af1d9119fe33f847d014e134c306803b0c96315c3d98c4f0cba1a1462a467f8972022c23e80a709a6183401d82c900c2060c33f403b88fa210c05384d300761a2423e860d099e12e435786a70c4230a40bf81831866314630788ef1cbd30ce98e8c5082ff05fc618c2c3059a397a614ce7711f7092c72e403b88fa00ec9968c28807711f405384d30c1a133c06f80750d5e1a9c310803b27ee23ec9f7847d255e36fa47dc6f9013212842598c33186e198c618403b88fa12e40458183030223ec3f5803b27df2994614d2af1cf500ee23e80a709a6183426784b91b6e00ec6da48fb88fa029c269860d099e12e47408e6b00770b3401d47eb806e1284051873b10aa1fac5c6447d88fa03b477480a708fa03940768dc7012203ac74d941f075a038c03a806f0dee1abc35393ef284216dc47d8f050c42125c73684a90ba2183c76d84731851508603682d301c14fbe05384cf27dd23ee2db8ef51e0a)) (q (ReplayFast.packedGroup 6 0x3ba21e8c6f7075a1c2c625417da55e05841e782d3265a00ec045807500c205f44be928d01861d1c3a48855108e1f7c3e98ecb07a231441eb8ef90a6a4d8c1f8873326290f460458061079e4cb4169816102fa25f494680c300761bdc1e883ad18961c2c782497d80c219dc74186031d964c7478182c708b24c320bec161079e4cb4045806102fa23bc94680c31d961d1c42a87df02c223bc1e7932d0076022c75183d7099e399c3998ef491df134c77f417d82c20f3c996803b02f90f463a58839102600eca02939682fb1bdc7658e111d0505861e782d300da00ec04580750dee05841e881c9255e03ec0708091012e23ac7638dbf1d9205f43f543d1a55e05841e7808b00c223bc96a80c30e8a214c3f483d112fa3b1c996803b00ea1bdc7798ef91cfe0eb46238ae78c963b924bed2311dd90f460458061079e23bc96a80c30e8a214c3f483d112fa3b1a1e8c16107a20f3a477c161079e4cb401d808b00ea01842298ae711de4a34061874710aa1f7c6288e7b0c1a1ccc77c8ec898a31d2442387d30e8e21543ef8769079e4cb401d808b00ea018437b83d70b9614ac77c843d0a6a003c77843d78076022c7898e8707ae1ccc77b48ef88a60f3c169932d184e23bc7664c2788a601d403086f70b9614ac62848ef807601bc37b8e8728360eb44778ef695cf05841e782d3265a01b401d808b00c21bdc573928d01861d1c42a87df12fa39ec30687331d92025c6d7497d82c20f3c169932d00da00ec0bd80750dee03ec07088eb12fa1c2c9cf4ae782c20f3c169806d007601d437c86f715ce03ec0708091012e36fc2598ec9128312844a04ae7879e0b4c0b086770c0601b401d808b00ea018437b80fb01c2025c475897d08fa0f3406148ef91d6309c24b849b081a11d20b0d2af02c11cce1f893e2875710f400783f102a2381a0b0c1611d8e0f3c99688ef02c200ec37b8ef31cfe0eb46238c4b0cb61a14624416191de0f3c996803b011601d403086f708a60eac0e481c712da39ec3068e03099e3b241f8864b1e22311c3f0817d108e1fac57387d30e6636fc0db81611bc63aa401c816f00f10eae1e7932d11de4a3401d808b00c2030c1d5874710aa1f7c76b8ecd0c1a133c76483f11e213b5e1e7932d11de4a34045806101861d1c42a878d0ed20eac06682d300763a8c1d6818d001a4e92751d32d1d0e133c29ac749108e1f4c3a288530fd24cb49cb93ad1d010eae22988ef01a60f3c169806d0076022c03a806101861d2442387d30756183429a81611d523a8c301823903e6096c7214ea380c2030c3a488470fa61d14429872f08a601b4a0c825b07d6001c1f68e4300f23b140f9805d02de00cc0828de28a6b16cc37b86a70d62154470185391a7211043318d3c8757022c03080c30e8e21543b485b309aa114c06680d3079e0b4c036803b0dee0eac1d68c4b27e6309c0c5818d0e163b8c0ce80fd02020fcc6fa849900b6106409a43ab8e9620e4409847b079e0b4c01d93971dae14d41d5416185a601b41ac9395047a00b430181610a561102477c3cf265a00ec37b84d312da23bc6b8cec71cfe3844776496d8392072c76648ef89a203341e782d3265a01b4045806111de030c17e866b047207cc4b682c71d9e097c721496d9d12097c71b48ef879e114c169867f8e8a11f442986030fd223ba23ec749108e1f4c3a388550ed2505ca0c847d1d910f3e95783cf1d960f3c33f84b90b6e1f6677484cb1e0919fe3ec83cf12da072404580610b6e4f340618749108e1f4c782867f1dd125b601d86f70d5e1a9c2698e671dd239b4310860f188a354c1e28c968fb30f3c73687d90b6e00ec03a86f70d5e1a9c31093ff1d46183c4b68d4f188a354c1d6870b0cb63a1c9e58d508fb335c49e687d900761bdc35786a70c424a247378e750e16487c6a952898392022c03080c30e92211c3bf80df01a600ec37b8ea30c1e31146a983ad07961c2c743930504613a8e01d86f71e264e5c708c3ad0e12312a6b8c1c9079e022c03084d11dea39b477483f10596030c3a488470fa610ec21f84591e0510ee3048f02879f35c41e78e65087600ec03a86f71d46172c2db852b0c1a3b1c37b86af0d4e114c5c6860f0c421f3c6a98e111a9d3a8e01d808b09a6133c763860d1d92183c1f894171e22395e3e88e4990aa1f7a1e7c3cf1ae312e425e84c10b6e3bca1e7c43b079e16dc9e68d709bf3025416880e09ae31bdc03a85cb0a5616dc04581c900c2030c3a488470fa62e343a388550fbe1e343b4874510a61fa47348ef3030a38142a08eeb08ce136c24e8d711dca370604b84969ae300ec0458dc109424f8c6e18a651cfd2e3603084531bf10f3e0e4843b0076022c03084d3099e4f3406187450e8e214c42a87e90fbe0f3c7348e6b1cea0fc49448b8c879f022c0e4806101861d1c42a87df0f1a1d144298739099e037c069803b079e114c6e88ee51c92121c241864b000e395a1e7c08b03920184061874710aa1f7c3c687690d4e134c3578621099e036401d83cf1dca39246e08482879f022c0e4806101861d2442387d30e8e21543b4803b00ea1bdc1e783ad031a311407e800f0206183c21e93af1c250f3e04581c900c2030c3a488470fa64e5c6b8860f1c7e505c1e7443b88763a8c7635431897e3bb2751cea3087600ec03a85b727fd50be03b8a68a853) (q (ReplayFast.packedGroup 6 0x41c29c93fd1bcd10ee0be808d058e00ec269818b09720184061874710aa1c7426880d305ae12044218e6d08763bd2240c08d0076065c03a80610dee38947348ee5033607c424080fd020e004c01c8de4908700ec269818b09a212e406980750dee11f47138ef71cd61f66948819b1c0e03f41a193e082fb0b5c01d807510861f649968e831c3605f4049942d0076386c9488dfd0dee024c03a819b020e376c0b18039032e018426884d30e663a1c41488fb890223a6229853900f210f495b872e8cff00ec03a86f71c4239ec049867e8fb316dc42182d70076034c26884d30fb220a4399818b059610ea421c0e501da507a21dc08f09720b5c01d806101861d2442387d308fa38a4477843b25224c0c7044829807601d437b8e250cfe39fa3ecc03b00ea1bdc70c867f1cb91cce01d80750dee389c740867fa5fe066a23ec03b032e11fc0bf418b839a074470692911c5905fe047845300c2029c06186030e8a19c442986792825029e030808f2626505a01dc0a701d603b474d92af00750586732860d0dee1abc35386211d8e183c6a74073a58a1f4201dc0a701da03940758e9b1d96507c1d680a700761bdc0398a10814f062c0538ee902c205fc25c93d7014e130c2648ef51dba3bfa1ebd3c72789062e0bf80a70fb105fe0b0847d03160f5c970817e87af062c171897c8317029c765867f0316029c0b0803b075a1bdc6258c470d120f5c782467f8cfe4cb40538e828317029c399808b00c211f40b0867f265a4f6c061874710aa1e343b488291d96029c0b0803b01161bdc1d688eb031a062c0068101033a09e41468291051e37ac6e38e5127ae016406680b290534cb474147b3a6a239d2399c1c91d9519fe23e80a718a911f605381611d35029e0b080a7097212f4a078e95097a4c821d5c3ad06862f0a0bfc26104962d2473140a7814e05849fb847d014e0eac763932d02c205fc34480a700761bdc7798e7f0d020eb462445358dee1a043858d5888fb05840538e9482ff029c0b0807508fa0b8c1f18e9502fe0d541308eae88fb029c0b0803b0dee0eac99693d709a635c21e7c84110510eae053817fa642058474a40a782c200ec37b86af0d4e029c344817f25c24a7c31083cf0a6a397c30793271a9d05fe0b080a70d1205fc229803b00ea018437b83ab265a19fc23e81c912da18342e58681079e14ac945447d814e0eac996928d00760584344867f02fe114c04580610dee030c3a2874710a621543f487df08fa183473d86810e6625cc26e94031d9111f605383ab265a4a34045806101861d1c42a878d0ed21d1442987e900760584344867f08a611f41d687b288fb210c74543ab82c2029c344817f0076022c03086af0d4e4f3431083ab0186072430683cf1d1d0eae35386af0c421a2403a86f70e92211c3e98b8d0a56172c1d592cb079f1a0429a43ab8d4e1abc31086f71d1e397c7528e9f06c71c2c3078d52814f05fc0b080a702c205fc9eb80750dee0d8c0e4896d0b9614aca15436388a60584045806106c64ee4061874710aa1da43c683ab079e0eb41258e64879f058434687b28757022c03081612772030c3a488470fa61d1c42a876904de00ec03a86f726be23a40c680fd001e040c21e93af1bfd0d8e0b0836307564f0c15f8e6487570d8c0bf808b00c2030c47d93d905ba4efc23e436382c23a3c73b93d905ba0f3a0bfc16100761bdc0bf932d06c64b84344867f075607244b6860d1cf6133c3408ec90c9635521d5c03b02c205fc996836325c21a2433f928d08a6022c03080c30e8a1d1c3a4885310aa211c3f487690f1a1f4c1d587b3075a210c30647b38076022c37b818d1892003417482788cff1bdc9af8ea5188e312c1ebc65b18910eae34486f71cf639dc74586811ab2355438586631d0e505c2678e8086c705fc06f807509a60d8c4b687b325d90d8e26884d302fe4cb406f845302c200ec03a80610dee1a9c35883d707c60ce41aa83630aa219fc1d582bd0efe34e413a8c3c8757114c0b0808b00c2030c3a488470fa61d6c1d5877f1862098475d4c31987e4fb23bfce9f0a7237fa33fce871d0237f41f892d90a721d849c1843c87af134406f81610116018433f93b907ad19fe268817f265a037c0b0808b00c239ec73b82c107af030c23e86030d1a19c20bfc16100761bdc35786a707ae1a24310817f0392072c30685350d02397c74f867f0c1e133c6a7864b27bd14d637b8d591aaa198c6a8417f82c20f5c29a80df011601d403080c302fe1d24423877f18620f8c94f8339252a5072618c16107ae14d40bf826f0116018406186a70d5e1884344803b186231441258e6f1cca39d426783ad27de4ce46194c518d4e1abc31086f71cbe4d7c752860f188930c60b0803b1862092c73283d11ce930c674783d11d4914d69e68c31253d05fe0b080df01a60f5c614828b0062022c03080c30e8a214c3f4853518a213540bf92ca98a3114c37b8499093a137434092b487af037c03a84d307ae0f7c4b64c3f8116018457ac0c30e92211c3e9874510a61fa42298c3f282d0f5e06f807507be0f5a4bec07507bd19fe06f85359cbe091495e43d789a2037c0b08af5079f114c0b0808b00c24f0c33f80c282c301d41e7816102fa3ba40be84b909863be477a417d897212f425d8ef91dc905860b0817d03923b7a0bec17d02c2) (ReplayFast.packedGroup 6 0x4f340bf803b00ea018437b818b014e025c24d802f07d60fcc93c8e231c6238b4999844d09961c2c21f898f0fa6211c3a484810185029e353817d0d5e18849e6817f0076065c03a86b30d624aec0538ae7252211f41b8855105a210ec0468b490c964ce477b8e070e161e6a5a4c6f7012601d40cd80fd252200ec0c58e130e0a39d41a1934d0e37039447440a782fa4aec01d818b279a05fc0cb807500c21bdc35986a701da029c0499291033611f41b880fd020e0b4421d871b011a030c3a488470fa61d6c5c687330a724b9a053c0ed257600ec7188e191c4e183c053447d8dee11f2414c03b27d105fe0bf882901be03640be8ae70dee034c03a819b005a4baa573c03b1c5120a60bf8a1110523ba2508c0df01a600ec0cb80750dee399c2678e291dea066c325802d05163a0a414c6a702fa1abc310817f00761ac47828e291cda3bfc30792910e1638242a8879b8a72350221dc6a70d5e188474387d9087505fe25c80d901a605f401d807500c21bdc076817f1052062c3cd932d276e0f34948819b005a03f40838e7f1c0a3794046816301864e543a4833925f51e6e01d817f1052062c0be93cd0f3520a606f80d30076065c6e884cf15ce20a23cdc0ed0972037c069807500c21bdc1e69291033600b407e8107051639fc7348e051bca02341a181630f3525ce25c803b032e0184332808d01861d24423875b0e66192c7358e0711de379a399c0611c2637d44778e748ccb12e406f80d300c201bc3998e5d1bfa023c1a180c325de4d5a1e6c03b1c4905fe06f80d901a605f401d819700ea1bdc1e69291033600b4083828b276e161411c860302fe133c4a084d588a603b425c80df01a6018405387331c0e379c046803902c64a3a0bfc17d079a161406c86f701a601d40cd802d01be08e430184d50076062c06f80d30dee01d41e6819b005a0a2c9db80ed097201840bf80df01a61bdc03a83cd033600b414593b701da12e401d818b0d624a44353855109aa3a2c7438dfd0e1614e44b48e928b0b037c06986f700ea066c016828b020e03f4948803b032e1acc35383710b0a133c3328941839a384c70387b38c9637f2332d3b701da12e401d819700c219943ec808d01861d24423875b0f6601843078e131bea23be1a193548ccb1a9c357862101da12e406f80d300c2029c77d8e6b0e66381c6f381f1011a19922c2d2910d661a9c1b880df01a61bdc03a819b005a0a2c08380fd005e03b425c803b0316135424c849d0b0a1c6a474d2c91b9d1c6e01d818b0d4e1abc31093b700c23c4c7438e6f1c1a37b4046860f03e219961a181630cca30122c2d3b708a603b403085850fb2023438d47d99d16183c72e45858d4e1abc31093b701da018421d817f811a05fa21dce8b1cba37f4385834318090f3607684b90076065c0308e31059e0f3499692e526d2133c0c580c30e8a1d2442988470fd21f4c9fd43cd807638c40cb8e1908764da426783cc887700ec1e9ce3f048a385a1e6c03b1c62386430786a70d5e188416780ed097201840c584d51c5a1c2c4c7817f81861d143a48853108e1fa43e9858482fb00ec03a86f705ae12040be8e211d96024c0cd802107a600ec9c78e210dee024c03a819b020e378c0b1936d00c212e426884d31d923b3476383f111d105f616b803b00ea1bdc0bf8a1102fe05f401d843b079a16da21dc6f90dee024c04880971b6212cc4a08e26879b01d4a16417f82fa120401d80750dee1a9c35880d309721344269818b0fb205fc71488ef1dea4a440cd808f1c12154407e85391a7a30f41e6843a8fb300ec269818b09720364069848105ae01d403086f71052389404682c72522066c0618e0501fa041c3a48de5108e058c3ad814b12e60d0c734417f8076134c0c584d10972034c0be848105ae01d437b86a70d6205fc3998e271dee023416392910336381c2a880fd0a7234f461e843b87964d320bfc43b265a00ec269818b09720364069848105ae01d403086f702fe4a440cd802d01fa041c11c8603282e029c3ea82c710723a1c6fe8ddb0eba124629c93fc82ff10ec996803b09a6062c25c848105ae0b9470d82c702fe12846d88e2f04be4e7221dc03b09a6062c26884b901a6120416b80750dee10ec73587331c4e3bdc165808d0fb110ee01d84d3031612e406982d700ea1bdc21d9291033600b41458491058e23ee1658e5c89230fc404784530902018405380c30e92211c3e98491087910ee01d84d3031612e42408e190596029c3048e2e82fb120416b803b00ea1bdc0be8e211d96024c0cd802107a600ec9c78e210dee024c03a819b020e378c0b1936d032e018425c84d109a63b2476688fb1d8d05f624082d7007601d437b843b02fa2846714847d8126066c01083d282fb120421d803b00ea05f423e8e25012650b223ec481087616da0bec2d7090210ec33a867902fa0b1c046803b00c21bdc25e84530b6e309c0c580c308fa1d1442987e9281a13747168ef7093a024c24b4481807601d407280ed1b8e4b24714443b8076134c0c584d109720364069817d058e023416b807500c21bdc0618749108e1d6c21d8973090238a447792910336382407e810712fb14e49fe8dea92e700ec03a80610dee3894948819b1c0a00b407e81071bca058c0a583392729120601d807500c21bdc23e8e271dee4a440cd8e0701fa))))) (q (q (q (ReplayFast.packedGroup 6 0x3ae9d380bf814e00ec03a80610dee05f404b817f00da4cb426a834101d602f405f818b099e172ca0584970eba14ac1f583f3093a4a442a08e1d1c4a38c476d843d1c521f3c90c84e881d71bdc04b803b00ea01841a28ef31d2a389473f80eb03360234017849b093212e424e80c31dd21d1434088530fd2137a1a2c6f7012e01d403086a70d620f4c1e692ab03361ccc01780fd020e126c24c84b9099e12742a883d5090214d4061808d01120d1229ac0610e8a1d2442988470fd21d6c2748e0912fa3bfa274c45309231a0426e448180c23a2c7098df51e0a023401c816327250f560ce803b032e3a7c6ff877f1bbe39dc7528e9b0e160f5401c8163011a114c1398bb1167e02c46dd43cd807601d403086f71c3a37dc9728e3101d6132c06187450e921d344298847102a1fa43e9883b079a502c1f583f31c46113421e852b0a72172c71643d3807601d403092911c3a4b9471880eb0996030c3a287490e9a214c42388150fd21f4c41d83cd281600bc1f583f31c4611349e743cd807638c42658e1d01d6133c71486891c5a199c29a434189a24f5a0bfc0a727f2029c0be817f0dee025c03a86b30d4e1ac423e929103360dc4017849b0b0a133c7048e6d1e0a3bfc2a883430e1614e45fb417f807601d4268940b005e49e40bf417d86823b940be83cd265a029c01d81970cca0d0401d8197265a0f4c3258e7e87a7099478b43cd86820f3494883d3039a38121e9c0a706820f4c97e8e9487a705f49e680a706820f341e98481098e4ae2240d377051a023c37b809300ea066c08380fd25560674399929100c2030c3a2874910a6211c39c875b0902092c9b580a11b6a0a94719448180c237fc6ef88ef1cbd0f4e1e984e8868305f4053803b032e1204996882925221ccc4a088290dee024c03a819b020e4a449db92bb00c212441a08e811c0e379c046803902c6030c3a288530e5e4d8c03c43418dee01d494886a70d621d2c9db8061011e030c3a288530e5e00ec0cb92910dee024c03a819b020e4aac0ce8a1106821fac32588e8892320a437b809300ea066c08380fd25224aec01d819700c21c6c04780c30e92211c3ad87810922192c38293fd1be912460308ddb09223a1a3c0c7b31c251c6e0308e811c0e379c77b808d02c614e416646659d2e39dc3258ea4890305f4053803b08fa4a44240818b0eba16145084481814e05f49e6847d0dee024c03a819b020e03f401686a725221ccc35884810e9605f49e680a708fa024c94887330dee01d40cd802d01fa041c24092bb00c21e040618749108e1d6c38d817d014e4f3423e92910dee024c03a819b01fa1ccc95d824b0cc91e0635886a70aa21abc310808f1df6381c77b93390a722582332ce97183637fc3bf808f2699120606f828b12e505f6053817d27ae029c2408e5f04ca39ca240c4810496029c74a448182fa029c9eb817d09024a443ae80a70e664f4416e866527bd1d7601d80750dee1a9c358818b0e9710ec2e5473380ea4b24a0a466587e2130c04793c30dee024c03a819b020e03f4948806101861d1c3a48855108e1c743ad8c290cca1c6e6fd8dd926924ff2332c6f7012601d40cd810701fa01840f880130072092c6ef448182fa029c9eb80a708fb00ec0bfce1d049638620bec0a7007601d403086f701a6036406f84b909a612040c5817d2522066c01680fd020e0a2c26a817f1d2a3b947028de5011e058c0618749108e1d6c125814b276639a20bfc0a701be034c37b807502fa066c016828b09aa041c948803b09a6062c06c817f0472180c23e44d5a7724f6c73b447d89aa3c0c1328e9a868312040308ddb1bfa3a0c01c940082ff029ca0880a7278600ec269818b0902037c06986f700ea05f40cd802d05164a4407e81070cca023435986a706e2210c1eb417d8076134c0c584810972037c0308e1d1c4e38a471282c1011e2bd2053c03b032e01d403086f702fa029c710938f0c1a024c0cd936d005e041c6f1816302fe0234164864b1d92126c76384b9099e12047658ecd08a6073c947417f814e19fc1688e7a814f05f403a86f90dee05fc053932d05a611f44148097092e126c9b09420814f05fc01d80750dee029c1a0809709363894017819a8683029c0be93cd02fe00ec0cb807500c21bdc35986a7079a024c948819b08fa0dc407e810705a20d042e5852b09d21c6c3258e6b1c0e379c0f8834302c6053c3ae88390f024cdc118471ba5223a046fe81cd07a513a673a82531e2d0d0616886f7012601d40cd810701fa4a4401d819700c2062c1a083d31cfe3bb47358e071bce07c4385834302c62f3c0a582730eba2c3441c82f10f02302432c823087a71bdc04980750336041c07e92910076065c030808f098e192c72e8ddb1bfa058c1a1814b0eba20e43a580c301ca0d169648db6868300ec0c586f7012601d40cd810701fa4a440308e8b1e261ccc04693ab0eba20e43a5871b0185029e0be93cd02fe00ec03a80610dee029c2e5852b07a6025c24b849b093a00c401783eb07e649e47118e311c324ccc01e844d0996110c3e787d10fae214c42a88150f8e1c743c18409080e2b5c01d81970bb601849728e1b03e24a540098253048a0d141a084e9265d0f4e0bf86f700ea029c2e5817d0d4e1ac41e99291087717442a643d3807638641e98828814f1a9c0be86af0c42) (ReplayFast.packedGroup 6 0x39c13c878d10aa1d1c0618ef5097a3b920b0c0a702c20f4c72e83ad06c6397c72e8e6d0df61be415a84b31b6a12841488b1087a7029c0b0834106c60f4a1eac4bb268d0f4e26986f70b9614ac2e8806527861bec37c82b509660f541d683d31d36371c1488b15162611fc58843d380ca072404584bb07d636ec6e480ef01861d2442383d31b850fae25d83ad01ee019403481c9011603a425080c316221d14148829310a638ec3f4804f09b6111403e43d589a61bdc2e5852b278607240458e771b6e3a0c74280e70976030c3a48e7f108e0f4e1f8844f27410d061b18340875704040c34363809601a495343418df61be437b82b509660d8c1d6834107563a6c77f82910b0e2c4a1a0c6fb056a1bdc6dd8dcb0b0e0d0458943ab8dee12845888c2f0522161c74f43638df60ad437b8e771b6e3a1c741858709422cd41a0d399267505869e181c9011600ec6c28d9f1b0e362c03280ef09760eb40f880c30e8e21543b4878d04f20a34148828f1af2360c048805525ba03cc6bd80b3020206740c340a7814e38bc70c803b1afe091c70b814b809e493205fc6f717922f0c23f8bbc814f022c05380dd261216dc95d80bf1d9239943068ec726fa0fc430781d51c06040c0a5864b1cf62be471f8e430082004c38e88550fa24c0c969414b81ba16dc0b0858703b23b3205fc6a7014e03742db86af0c421acc0a58e6b1df64ce40ea80be8297029c0ec80a701ba16dc06480db01aa033c0a5836302fe0eac14540bf86e2381c1a18bc7180a0f145ee40a7817e00ec0538d7e817f02fc01d8d91014f029c04a82d107a60a2a05fc08b039202fc95d9309014e0254168828b050e0a345328e3f06820f4e07c83d286c71a9c357862100761bdc6c28da91b32485c1b18da2817f029c04a82d1051600ec1ea80cd017e0f4c6bf40bf814e0f54066809505a20a2c01d80bf07a636421eac09505a20a2c01193bb0ce902fe04580bf014e02541688287051a299471f9309284e0d042db80cd012a0b441e9828a868300ec1a08d9a87a7008c1d5c01b00f50d0601d8d851b3e360c6bc82cb008212840748231a6460292053c6af0d4e029c05f807103923b247328e7b0c1a192c3108ec702c2183c0c18c4e817f02fc71087bd031502fe3de896c814f0d0405f80710d4e00ec3578621014e36447648e651d8e183403480f90c1e192c1188160814f1a9c05f86af0c420d0403886b3014e0dc41d683ab1cd6381c77d933906862f1a1d5c341017e01c435986a7014e0dc41d543cd95360f1c55143ab875a0eac35386af0c420f3473a83d18c96301a1e6c3431c0a384c3c0938087571a9c357862117922f1c3258e751da63bca1a0c0bf0d661a9c05383711cf639746fe83431d161abc3538e7f0c421f643838c04817f1acc35380a706e202fc7108e191bee0d0c35386b10f7a38942a88e2d0a721c245fb40bf814e0d0405f4345875a230447f83c711b10d0616b86b30d4e0dc437b86b10b6e1ef42a88341068a3b247328ec71d9a380c29c858717ea08bc69b866b24410d1635886a70f7a15441d683d725d20d147358ee51dee0d0c29c8bc0868b1ac435385510df24ba42c38e6f1dda0d0c5e48bc108fe14cc5de8f09096612b4025922a86831acc353837100761bdc6c28d7d1b22485c1d540bf8d661a9c1b88e7b1d0239746fe83431bfa1bdc35386b10f7a39fc2a88e870a72161c5fa40a7817e029c03880eb00d6065e0cb92388463313c0c08af3263201ea0a5c3ad0296192c62b870b2845052e35386af0c423bcc7898587029501c69f3807082971bdc1d683d11dfa3112075c03b0d5e1a9c6c28d911b3636a41d6864b0c424e046cc40a78b6e03ec01d86a70d62134c05380eb1afd029e26980fb00761a9c358814b014e03ac6d1414b81f600ec35386b11b3603ae0be8547247215cc98d40a7897202fc05392e50b0e03ac42a877d1022052c0be852b0b75065e98c927a82fb01ac9ad815a8297161c98484b900d600ec6c28d9903e216ec295815f067208c43048da681d7161c25c806b0fbe05f40a58ecb1d8e0fc424184a101d636fa0bec58700761bdc7088d908297161c37b8e10817f4b9405f803b1b0e3a0474584c71cba019403580a702fa030c0a58e8282ff3a1c74586af0d4e39fc31087d9276105f601d8d871d16131c72e806501f201ac3a488470fa639fc1f887d9087e110c222852b00fa00640ad408580a2021205fc06b0b6e3a0474184bb1cba019401d8d87014e4b9426980bf0186052e0748db701d7012c95340bf9d0239fc1f88e1b1d0e161c25d803b1b0e4b943a388550fbe120c24f84a11cfa36dc02892a6814f029c16382c51cc9029e47d8e7a80eb037c950403b814e4b8401d809700ea1bdc075819b005e126c06f814a8077029c01d807505be0f7a01dc03b032e02fc053814b05b60b8c332929f1852192c97e414ba542029a075c47d017f4abc053c03b00ea018437b80a7017e3884747938f01264a440cd8733005a00bc07e810701d63b2424d84991d8e037c25c84d1099e127433f828b251a1834766808d039e14d406140eb807602fc9c78e210dee024c03a819b020e378c0b180fd004200b40538733032e023c0758e65265a39ec26a864b0c1a0b840be814b039e4fc4766414b80c2052c061417d89863b1a0a5c0610e92211c3ad93b30295)) (q (ReplayFast.packedGroup 6 0x1ac0ad46018d7e18022ffc6bf0bfd14a636085288a4b1b0429245218d821482293c6c10a4d01fe034807e86631b0c19843378d860cda197c6c3065d1bce35e86f2832b024c0ca41938126064a0ccc09303311d1e23d80708e8b025456b473b897a50c20c5c1c903151cce36c92588e37013c911470580a248aa377c03b1b5119fe01d8da28ccf00ec6d046658076367a306c03b1b3516f601d8d988b6f00ec6ca45858076363a2bbc03b1b1514d601d8d8689d300ec6c244d58076360a24dc03b1af9125e01d8d7a88fb00ec6bc43eb807635fa1eac03b1b210f4e01d8da6832f06dc0cb42af855e1c0a1e8cf47033e3cb2177c06b254509e63d1819b907a1e520cbc0f303d505860359344817f15dc36d86ee814f012c03592a680f720543df4071a55e00d2032c8530ecd00d60328035012600ec37b81d30336008400c927b1b36364404781d3255606a40ce92c9252200ec6c58d7d26a635e46bd82c100c6073401f807101421cec42a874707aa367a038c03b051a0a449bb8d8680cb0194036803501261bdc0e9819b005a27b49ca40658dee00d404981d30336006401080fb25221acc35383710076019403d8d9080cb1bdc04981d30336006401092c902f6246c94880fb00f60f5c01d86f91b0a366c6be834308fe12cc05f8bd2806b019499681611c4e01c41708e2500ce130c0538e1d007635fc710806d0d661a9c01a8e1f032e0dac11b81f304aa385a01ac03b1afe03dc9968e1b058e4b94036939900f6385c00c803500960144147847d1b62388c6fb80e70946073411840a782c2019401d80a71afd05860b0806505de3a3c01d8d9101ee4cb473d8ec900da1bec37c939900f6390c158804d00964c64028828f1bc636fc13c8ec485df00ec6c880a781ee4cb403686fb014d058617783ad02c20194996806d0d661a9c1e9849b032e0dac26a849709d20f441f58e0689d33b0c70983e5067a2ee226ac2e10d661a9c1b583d726ca4ba426a8e9707d73ac49da83ea89ab161c97c8e9e893703dc37d869f0d661a9c9cc808300f6013419a83a90afe1bba23ec06d03aa0d640ac43d385de0eb40b08065265a00ec37d86f71b1611f424d8c1505ce0f945898d8f056207cc1e9449b80764fc490b447d8076362c6cd8da90d1211f21e9c03b1b320b8403686f70d4e1ac411b835926ca35f490b8da30aa23092177c16100ca01b4996803b1b0e03dc7408e770df61be49cc807b05620134025931900a2376c6db933b1cfa09e625a819f09462a120b0c065265a01b437d80fb02c209e41e980a785de029c07d8dd287a700ec6cd92851b5109e607d8065265a01b401d8d872532019401d932d1b0e0bbc07d82d30df650220b0c0fb00ca01b401d816107a6366a0b0c06501f601b413c816107a74a6407d82d3265a1bec9cc9408875707540704341806210d2177c06d253905861d681610076366417783f1007636646cf8da708a2019c1d682c701f60b4c99692e50d3e1bdc35782f527360a346c185fd03de2ca43c788470fa610fc301867709a6485c3148c4285df00ec6cf80fb0df21bdc6bc84b30942237c617921703b2134ca10427980ca4cb401d86f91b0e3a0c13c804d009e012c98c928100a2376c71b84b31b6e39f4250819f1d1217b4565427980764cb46c380fb25b505fe0f9822482c3130ca1240eb88a24c32053d299056d019603280a71c32387401d8d7f2732090470b40c3812a4832032c0a700ca3994747803b1b224e641208e4280fb01a4027807e80cb022c053803b03924f0c0b080eb03b201f46cd8e6b1d2e3bec77a8065098203bc34080c30e8a214c3f480f700d207ac98c83aa80fb029c0b080eb03b209e41e9817f098e1a249e181c9011600ec17783411b0a4cc4736806901ee1a040f5931900fa111427087ef0f821d3c1ea88f5078a267a1a0c08b0392029c9e1816101d6076413c83d302fe4d2c03284c725c6030c3a488470fa600ec6cf8065098e36641f8860f087e17442278da085df0d0417740bf817e0f145f643d3814e0584075849b07a50f461d683d089371a240ec8279269611f213cd3c30392022c7528e751e0a019425d80ef01861d1c42a87690f1a09e401d83411b510eae96f807c84f300ec6d480f70392022c745939f03e209e414682911b9e4c7c96e819d075637d2177c0950076361403282ef051a0a240fa934e88fb00ec6c38d9f075a192c9c240eb82c2029c01d80eb1b363bec77b870b068200ec6cd939909a903ae0b080a7007613a424d80eb08fa368c1a0c0f700d202549cc834100f511f626393c303921bdc35986a70b0e1c2c1eb897906e207540cb808b007611f407981eb033a06dc6bd85bd0202205c0c487c10ee111f637b897726a611f224dc17f093513a601d8da91d4a39d49cc82411cb513567268e970df63a0415883ad27c905fe04a803b1b1603dc9cc817f0683006c0258b5d051105fe01d922d1b1503ae0b080a702fe0d04075449b80760d046c544978cca4d7c6034481812a1bec95f828688fb16f4061938d10250f4e73b92851d49058637d80a702c2025416e8287051607d415c802300360f4c95382dd012a0a2c0fa803b269e36121e9c03b254e362a0b0c16101ba4f4a0b0c0a727860724045803b02c2366c7358e8100ca07c41d6836307a50fae1f28bb887a73a0474b8dc50522) (q (ReplayFast.packedGroup 6 0x67c82c4e0d81021eaa704c097012613d42ce4b4b806e01e45a587d69c0f1c344944e058db61bca701c2d903f608e26ffc2d31bf537f602b80b68403080410186ba9bf707cc11c448989860fc42218e57091137de08182cc9beb09946ed916e9bdb03d415180b69bd703ec96b4de781f637960ec80e09bc700bc6e192050269376e6ed8fb7049e457a6efd055007e42726edc263049209847ce4dd98e2a32c26e9c63d0c6e339a315c62b0c62189466f4dd19b9e37443878711197137466ba87171979373e389870d0e2a32ea5e4c5ab0ada13b45e44b8d8bb617d247ac05d06c91d06250849f20250d3e36d857524b10d1e1a38693069d1c9e3939065098e417a0c1c29103051c9e25d88f484ff016409c418381421d043934011838e040c0c3400b898e192c16480e90942028c39c878b0f7e1214243800b00222e340c1827e902f011c40b4dcb81fe040c80242cd80c60b326e4c05d0065371e0f782930e4d370e2f28dbf8dc21aea6ddc0cd019619d26dac4cb0c0a10fa6d8c30b07720cc26d7c6dd073a1bca17fc56d0ae610ba17bc2ff01960bda5d9cbb30c8a18ec5d34bb3976618fc5d24da98bb217c26d3c77f1035368e2ec932e9b43169c3814d9f8b4e14826cdc6dd24c1366627a8598827b041c0c94137827a006409b4d95811602240d14d918d6a17ea6c7c4ef0f5d362e2e284949b0f13bc2904d858af635426c1c7a1271535fe2f788338f9a20ca21bc31f0d2e17d210ac5e3042a17f2216c42d003a10da6bec057095235ee1f9842e9af3496435485fc9ae31e9c18c4d558d6e17fa6a8c5a109de148a6a7c7f3103a17bc34a85068b2316d42c843b3878a0eca69cc21b066934de371855098af1b8c1b54c5589da1492628c6b50bfa17ec02e83f5085d313e276852298930c2c1994c478f021e4a622c4250bfd310e934938a8ca3196c3284c3f8fea1ed261ec41f0bf530ce2f18032986304b42934c2f8bc617840194c2985e24d62613c1e903ce0382612c12f06690bae1758298983704740d24c078f621dca5fac30507692f3e047808d131f176c3294915922a1c444c74bc9825e148a5e1c4e70b1d2ec616d9378971b023c26387c096bb02449f54b49803208821e7c3cf0c252cfe02b80b4966b37049c383f3244d2ca61958059044d2c5659481c716292ca659490bf039e444a594c1cd039207448614b15839607248724b13a66a1f4257acaf51f620b3c7dc4b1180c614e43ef924102a12be636186bf044d2bd616182c11fa52bce02580b495cf04340b04ad783b604340c94acb89ea167c2e185969537041c0e981a903252a1611183b904460894186833094cb03a402184a5014928462f486ba93db16bc381499f855a1c0a4bec08d058e4aca4bcc13512ef0ee419749738b5212b24b6c7f9085d25860de870292830b5417a491b89ce162247dc30b065d09e613c829691eb130483048ef804e0562474c03708be129403c88df9696028a46cc1e302b1230600b922e90b30b5c17a43ab80d60eaa42bc0db03d521562ec85f490a70b24987484d83ae07aa423c3bb056d20ee0f2883a908b04d409e8109065d210e2b784ed0f5d20fe1f6843c907b017421743658ff210ca1afc36506be1aea41dc2e3246920e618283ae906b1294051482f8b5a148a009c14d247e004a415c031086120a60fb8224904f1af43814821829a1d5c3a8481f8a72054240cc02d0451205e2828120902b16b4381481387da10fa405c1bd0165200e0de81bf0e051fe61fb83f50d751fbe026922c8fd70dbc0ad47e9809e48b21b7c6e306d10d9e1b386ad06dd08c604482308fcf023459442cb81da4f020c2c2cb03091f9603392948fbf131498147dd81122ec23edc059248d1f6625e94188faf02249d447d388ce491237ac6bd0de901e60308078830f022c0c340a581120292054c089015109ee046827a8313022c0c4418d8116063221fc067087d028604480a0890b023c242443d80ce10f2221c06708851106033844082a3018c0a8414d80c605320a7c063029d120e0478482890f023c24340a38112028a13fc08d04fd1226047848884fb023413e40bf8d7a02fa3e7c06b25ed1eb642687ac8f9b213440f47c990ae1f923bac8570ee91c8642387208f8b211c4014755908e1d523e0c85327b91c6642987188f7f214c3ee47bb8f8a1eea3d3c7c50f4d1e663e287988f131f143c4477b8f8a1dea3b2c7c50ec91ef640c880a8f6720643fc479b90321f9a3bcc8190ef11e5641e88348f1f20f4415478d907a1f6a3c1c83d10411c9642c87248f032164417477f90b2209a3bec7c1102d1dc63e087ee8ed31f043e64767902a20ea3aec83910251c7642a871c8eb721543e4469b908a1a6a392c83f0d35004e39280128e431c84009471d8e3a004a38cc71900251d3e0818063259d1d3603693948e9716bc93547498db649d2249c097092502ee04880ba816f024405b45fd8d7e17f2199c6c306650cd63618334846f01b411b4495812e125224cc097093108fe036823e847701b411d423980da08e211ec06d04790a2e04a828a850b02541424287812a0a1a141c09505050a2604a82888a471b0429145998dee16622cdc6f70b35167637b859c8b2f1bdc2cb415980d605620afc06b02bd020e0348082816b024405a40b3812202ca05cc09101710576035815c82b7) (ReplayFast.packedGroup 6 0x9400a802310b6174c2e88fe7039e12fc94486ed0af63fa48f5886d24d610cc24e8efb03d621ec0de83bb0c5a3cac14280e91f4e0b14394528980d23efc93dcd970b7a49d606a80c70e064a6c0f5526b80d2365c2de920b10db21bc2228069004a0054436842f07fe3f523bec6b50a4d0bfe3be82ff23d701a48f58fd51fc611747f451eb80d247ac7a18fdea3d7112c2238feca36f01b436f861c92cf0afc4b34f4388a249aa4b3c2c51f411df64b3846308be1df48fa49678efa0bfc45bd1eb23c11df622c8453089a47b417fcf43116e1114012801525121df4217851d24f601a42228025002a10bc28e806b1e6e3d3c29c82ff0af619244b3477d8efa3d0c22280250042005493a851d086604e419585fd0d5e46da93ad289253a49d40348f48933f035c063899f05e94a76944806908a611447a747298e52137a944c06925124a0694090aca51301a42de8f43088a1474944529b87720ea284bc7fb0f4e0c823becf4300d21df428e8f3f212e114c84c477d80d216147a184450efa4a6c84c477da53a111403484531e7e01a42c292888b7f1d843be85bea53b01a42c28f43088a425c94dc025002a46dc21750a388a611648e24f43a53611140128021002a16a42d585a7085e3d0c09a929c9e87008400a813500d23d0c7a2846121453d0e22b84491e854a760348f4b215e1134854529b916e16cc2ea528d87a61c0a945c0d901ae0094a0592a100694a16034928f250948d60108015076e48d245bd28b251a22dc947529984220c8494ace5f0bed4a3e22b845908a647f2946c8b708d64a2e45b806924923fa40349285a4923fec0349249089e3fe291ac3bb0265479601280150d821afc21951b78a3a48d245bd1e5236e11140348025002a4a2c45b867f1fee111c9428fdc916f46dc8f2928b251a1734947844700d20f4c0348da5116e3f7a948c7470c1922de28e88b70e054a3e8db91e525164a347f6c0691ff13cbe7f684a31e5d4a362228069004a0054228844b1fb21994942528ba3ca46dc2228069004a00542de8fe3251611749428fd4a51747940348fe8a3cb4794226845f0ba247ca8f2d1b70ba247928f5c46923cd479601d8445004a00548f28453250a47aa8f2c025002a4794942c51d25094a260128015250b48d4217446b88d6119c23491f688d747c423591f4a36f46dc856806925033d1423490b0a36f46dc93dc45324eb116485c51b780d246dc7a4526b88963f62923c5df0bf9491635a86a90a9940b68168f9ca46b008400a8139026a48c63618f169107220438688828c3f1e7c190461b8c3e1aa430d522b8b5a313a911c0b1096d487e72b8482a4330fc42415217841e4dea85fd0bf1f7d48360348fbf08a23f128dbc0691e9e11447a2511380d601a47b184511eb1439621c8fe8a18717642f750bf88a6117c8db414582ca3d620a0c14502824ac2589cb1301453ffe22984511ffd419636c8efa9ae335c46d450618606083c2ec8da90daa4a6a82fc6dd0de522de0108015026a0ee409c4891916e3c5c448502d84823eda814c45921f13ee6036845904a646027a3c24d1ef53c5e1dc920e9e2716943814f1182364e2c3d287b31c853c268488f3d04a64202782ce2f27153c0e43d8869087221d277fc24b048a44a277ec21b1aaa0cba77dc06d1df3177c30e4ef7802a008c11383b70449388637f8e209deb48b400d82368e6b1cd43ea8453087a001c03c4ef387da112421e4edd8b5e14824d5c04b1db91f9e4e189af071a26aa3b7c0cd019619da39fc4a9030f0fcc24941838202067c0c4400d83fa08da001c3ad05221cfc0c38003001a060a39fc76f0eda1e4439f87e7000a0282778c58703193bb60e882cf2791060e15e81829dd3071c08181509dcb03cc0d580b29dc70fec35d4edf8a3a11da76ec0f100fd3b6e2b985d49daf13441fd849497171e5432648098f2a2022548c7810f3929360ad837093d327a452689bb02362b4a526c117023a29324f4c9e9152204645c54ed380d6056c01380e09d9b01b411c802901c1201640281a29d9713b4764c6e30d753b1e36e9258863b100c28787f70ff61e0c3d385f50d2e0c72761c4031d77176c2f746918d221a4c71d4eaf89ea1542752c4010c7a17ba751c5df0bf53a7e3cd88229af717f42fd805d1af53a6e37185469aff176c6bf864c9d2f0c3c09483349d2b00cc9028523024e07aa749c3bb01620ad2747c411084600ca745c20d05ce0a7205dc05701753a268a691670c9645c2743c62f13193a162ed85f11ae335c44124e838122025410d82b69d03465482a8291233d39fe08c8e429cfb08342fb4e7b9cf640b424f90289cf7128425190ec9cef0b143e04e758db24982739c029046d39be2ba8e049cdb16a4714469b8d3639ae3d985069cd316c42594e678af21482732c5f11cbf1e0c3d14e5d8606045c18d4e5b86060c6a728c6df0a991d9e2d3856d189d19a63348767272138a604b8091096522ce106888d8bb617c21f1c0d1019e025c1f18034910f176c139864e90e715c4430c6db24b1217604b80930b4238a236bc6d710ba218408e887290bb046408b88b28daf2174443811b11190d2e36b834a9c8713942ac85089c7f176c139847f0ca538ee2848e33863638be3d387fa9c5313bc2ce48ef819e23ba710caf9056d38763c185ee9c2708346d44e11a13e)))) (q (q (ReplayFast.packedGroup 6 0x4a6e38b8d468cab1774331865499db100c9294945928a33b2947c3751cb54a262149285843a17fa6c1c3731b0549ee3d0831aa4eb4924935c70f0e2e2dda924cbb50e222dca911c1d301c1484684b850ea41b1c3464151eb8e1a32a2851c70d13e53d0e3868b7680070b040014df580de37d24bec1c912f9048e02381228e6b03b439a4eff81ee020a588c1cf16213bd61278efe9de30b4c77a4ecb88b23d0a733c1cb1de138c63608eca9ba718946e9483581d220d26f5c2d51bd51646275859091d303a447447e585921f923efc0670fbd1f7601b87dc9c4f169c733486d83be21b2712c5b12445386e0ea815a8faf03943eb4e198116023c7138e25011a386c9968e1927b238c435786a72145479637b8199005e4aa406e938703ba00d2741c3b71d050a0e16c8282a393370424a84ef07e6149a8dbc08b011a2fd28c1c4d305ba0382889c0f3016d428e3078621122940a63878717124d3fb6108829a9f7315e42ea4f9b83e608da79bc11b1c853c5e74d93669e0715bc2904efd8d564962709c6291c253b96169823c9dab18a41068e7784d636a4708c81d0f09048e28281229bef00b400c8226901703cc4054ce583e608ea5bdc6b70c392bce35c836c958347048e4864b2329267e2028b8c92cf384488849618b4e148a4afc6d30d961b446b6495b82e63cda321c6390c5a190c6af494f88a60b124a3c94519d6196467849458cba196c672493f8dc2177c30b446b88d64922472c8e516c60e4c50b48e5871a0e644f147d388d63fe43e98ffa91c32dec665811d158111ae947846a916f191c3228ce08c6f188c31c863719d118ae670862b19b903c60788af2912307d4112488f8b3e13bc2cc488b8bce00ca441c04908ba17b42044875876e3bf20d7c1af0b3e0652437c0fb03d60bd4338c5ab24210d4e082835302b119be33780df0ce10bfe16080ef0d064dd2153c0570165017e7a5816920e50086035806900be00848898f5c8043008402f806b08a640a202fc021054e1134229845900be47b2166c5ad0a4d0afe351869d0aa10a9e02f91ea82a306ac05a40d989ce141a02fc05f088a0b3415f802105fe04540a881631fda21bc06c806d00d23e6c30487670ba2257c29c8ff681b3058c222886f0af6146494591e5004a005438180d90862177c77d85fd0dc20c9c1d140d9888a47940b1886f0a324a2c381851101b2035406380250ba207ac15381ad246616649c3486fa51647940128015086610bc43785df1df646dc376858090df01b40348fed10de18247cd486f929e046c08c889082a30b34441857b057e0b3444186ed088a0084012801508663bec2ba8f0280bf017c16684450042114422991e500d23cd494582a680bf008416682ff022a017c0a887670ba221bc228845300d23fcc7ff84a10a7224fa437c0992465054617f8021057e0b3402f80e9007e114c22291e501fe036403480250af617447ff853902a2125202fc03f00bd054601280d92816127406a80c700d2174490581eb033a06b478b80a307461cf419c92f31dd205440e78f7480bf11148f28453004a036404c886f28160054217849d01d2022422884bd01ae0354063806d00d2017c0118f9d0ba2482c7ff81cf03d606741dd80a3050a1ce473b8fac90df11140128015246610ba436c5950329216e11085fe904311348f642cda50a008215fc069057e48347e042bfa14600820dac1cf0a720532010c021036a01b415f91830496469a15fc4691f7106d60da82be858b22dc22f846323e90afe23585d300d216f406b80d5018e07ac38183bb24b50a9e06a80c703d6174c4b041b5888a479476a84631ddd051e00a8023064e0882010c06905fe3efc0a3806900423f940358f590ba23f9c0e7885b036a16ac034927a836b0354436402180d201ac7ac8445004a00540b381b50a0214147ea842f057e16a40348d970b7a1c0c03480d500420b1415381931ed90a9e034806b1eb203fc0a687590ea64cd40128015085e12740368f97018e022c1668f2b1afa02cc7f08fe3054e0ab425d8fb312ce03bc6fb42cd81fe00fc0cf80a9023e0a3418a83bc857f11140da8501004a005403485051faa10bc24e806b1eb2059c07f811501ae06742d882bf1e5600fc1668f6d0386071c1dd814d0eb24cd405180e724e90b360348d970b7a06b438142bf888a009400a842f0b6201b40348f9700d63d646cb85bd1afa02c47f08fe3011e12ec4cf8fb3057e03bc16681c71dca3db20dac06900d63d640b38553022a0354010894510423cac4458f6d032a06d44378c4f10e9222e034806b1eb2059c08a894510423cac2a980c7002a49ac05a888b111e256c0c088e4911f48ac4a3818111c1222e447922b111549ae034806b1eb2059c2a9811510de21d42d78c4e904301a40358f5901fe4a247b681c7104249aa944c0d500420f7293ad25b1f6525162a9806b1aa225142e1854e828f01a47f181470fa63f92935c03f033e0482436c0c703d50b16034806b1eb2035401081c71eda06b40c9414780d20bfc0358f591f7e365c2de82c5028e174c93a885b80d23f8c2e88fe7097e174c0368f971b2e16f422280d701aa031c02f8025002a008c2bd91eb085e1c0c24e81eb033a06f41dd8f2b050a022401f80e901463e9c73b8738858b01a47f1806d1f2e01ac7ac8fbf088a035c06a80c700be) (ReplayFast.packedGroup 6 0x32442ac8a28a93f12cc6c7cb35091648f2524c5610ace2922595cd8f0e221c3c5954d8f969e1c5c59744af9b1e12ba51aca350e1e28e2a4ecd1114aa1574668549b946e15545305499869e374294ad295063152461c78a0891b3153446c85469d4b176c75244af8b5610643d7852909e216ac2ea81b7247a12baa12c26f292111ce9bf8472a41350949044d3f8d9e34faa4bcb75072a27c26c5cd8b0b395256a229302a9271c445db549188f6194aa47c5db0c994c462689310a91b189c6b5548b90961baaa44c2d507c1521e1819432a90b15cc2385467880a519aa41c39f24c152063888b32863b046c18e4e2f9c5e0362a3fccf50e2231aaa3ec34f241951ee596871116a133de67b871118d9510ea2180d8a8f30e7c73754778dba4d82a3ad2ed053951ce6a994718db24d82a37c0cd0b9551b638887171ab151ae64f94698e1e326aa33c4031989345663c87171a29519627384eb1a21518e0108900a8c316bc2915445a88a0c62a2fc6df0d76222e2f2888aa8bb4f3c019545b8826149aa2cc05d0862515e0188224a8ab1a642c55453871232f29f9d3e927e60e545ba545180ba0892a27c56f189d513627b8dc2a897350c26d4e3b89ce38eaa12d42517195036a06879ca8930c0c1bc9368a88f4b944cf4e3b8236158c71d54459cbe2e32a21d2e517191cb6396881a9cd710142728e6b133d4e4e08d9392a623025c98854418ae2313a40cc059103150fe1078b06a87b16c4413543b880633faa1cc6dd286f0e7493053ed87124fb2a1ac5db0c9d4bb63cc882490834bb4420543384223a1276ac22f1da9184e11786129dc7134477193869013202432654318fde11caa16c50d25ca3aeaa15c6271b51509e1068b22a84b497440d5423a5ca17daa0fc3a706610036170800ca83b046c719469b89ca1a6aa0dc4f724295066088815ca82b133c6e0541389ee1aeaa08c47b07fa12b2a07c7530fa1503692e858aa81304ac10f8334a7530c0c10593a8a80b444ca01c05703854da608d9368a80307cc30e53ff899e12529fec3ff24a54fee2ef85fea7f3046c51b5113a226070a92fc47f24bd4a7600d8031085d36fe35f85df1b7d0e069fc838125394fe61cb8b528a934d9c2a453f7946e0e2c63653f3a7d227744f0838113e14fae0108868a7d30e449f593e8a7e30e5c5bb53ef812602440e153ed871e0ddc4fb53eb871a0dd41c58a08a7d30ddc5f153e785a20a129f2c6bf0e054f8e21283f309294bb6271869925da149a9f0c3f309314f7e02980b2a7bb397c6d453db871232d29e9c2d30d0d4f46017801d02654f3e37085e70d754f3635a86ab279902b62d680ad084e12da9e6c2330c414efe06e93bea7970ff429353c9822a06929e3c3f3278b016c21853c398ea027c59753c18dbe1aea9bed37d17194efe06681eaa777168427793b980ba016429342699c2209a29dac66d184d4ece38a8b90a7631e0c70953af9d7639ae73588229a77139469d53ad823629a29c7d38f1a154d0e9a18b50a757046c28453a986ee0c629d3cd670e22329a9d2c05d0865353e2028d4ea747033406f82f4a74303cc059539f823227ca9cec69d0d42185a98ed37126394e5e2d485d4a72b34843888c7a9de303e477853938ac60c729c8c711135d38ce719850ea71f1c5463a5333a666208a9c6c5dd0e4b0c0c36a8724a70b18a41179120a53b0e1c4f04c338bba198c94e44298c0217f42148c32a7030c0c18c537d9cbe0c829b8d3710d194de69d1868ca6eb4dd434288590d194dd607d868ca6df1b841b64e9b89ea3a6a9b6c0fb10ae0bd29b5c11b13614da67198f36a6cb1fec3b28178a6c705240bbc7fb0eca05da99cd33916ed3a7e2538e9f0be94d862bf9258a6bf195c326535b894e3a7c75d5359a66e12529abc37324c14d56372920ca6a72a643888a8aa6a31254771c3f91dc54d3e3729302a697491c30d868b127e29e29a4c207248d4d1e3d287790341216e42d849509a21a1242dc031003a216a99bc0df019a4cda9a2c5dd0cc6193299fcb6d0e222ea299dc09f094d4cde17a92b490b70fec1f9885aa6634cc495fc715257d2ade41188250f4e1ecc99b831e869b0d3455b53398cc62dba99bc6990a194cce3d9850ea6632bf43888ab89a1731cc3888d0aa65f083c6d45327880a4942990c6df0c2d4c7e238805108ed4c762688676a6370b8c3444f179e2e153a98ac6df0c4130c62d6842718614c3698487110e1a3272984cc9f0e2a356a906d3050e224832982cc850e2a34d2981d33f0e224dba97ed2fd25ff1c547a152fd976e1c445ba52fb805a00bc14580df270d4b6e06d80dd25b54be60ee83dea5ef00bc00e8138a5df007411352ed822a0c6a975c41b1c494ba61d48e3ca5cf1434972c7b310454b8e26882dd25b54b7e01f82308407080c0fa85fca5b70a2c0189386a5b31ad43548546a5ab106c75152d390961e7c3f9831b0d321422695c5df259d348e6918d2aa59f1b6430b4d238cba348a673c65b0cc6339a1a6c22f06994b2e32d86631a494b2608e811b13891f4e27c86ba88d711ac3e9525f89ce2f0c92f8506a57f1c3455d52bd89f2055469b52bb823a046c4d752b98d3a1c0a95ac4d10d114ace388871518b54aae5fa926926f532069558c850e1e3202955c7110e2e34ca953c6591a514a8e63b929f8e22344a94ec4390c21)) (q (ReplayFast.packedGroup 6 0xe3c13cc5ab0a86154c13c8ea3248e017493e92e10772085c097852327de1aac77d9204a5c309e4751927d248e01742ef85430aa61afc11081f325c2187435581b912c149f613c8ea3248e150c2a985ab03e21afc93e83b91d46491c02e85df0d7e527c689842f1af64a2c4cb80350056309c1ed82e3127d51be1858dc2a4fb154c93e949f0d1a4dc437d81e710dd09e613c83b90a86154c2d581f10d7e51bca4fcd130dee527c2ea546f84f20ee435f8d130d661bdca0491ff24864cde01a8d3f92821c7a13cd33704f234fc99bc5430e1a1c54637856714550a5e1398296a5c3344c97086b11b3d36662e18d98a5c3506c970454383e2150c73692330d1a4dc499b94ab184d150e35f85430772344c37b91ff006a21464a0868c8d371c3438a8a2a8a87150c751924700ba088401180290d0a19aca37454383e2150c9139233082a4cdca059231296e21422a1c6bf0b561a6c1dc8d130dee47fc2a1469b8d3621464288279997a2d445db8c5b0fca0b9c105827929e5214638a94c310a11a6e2d586bf0d3652dc1dc812f1a2653dc37b849900e25362a5bc70d1a7f52dc98192fd0e2232bc60f85dd0cc6333e13994f310b72a44327469ba976333c35f86f71a260ee442d8acb0e1a34fc98192fd241a1c446578c1f19221774182869a8e3f1c7c2bb4ccfa97647fc35f870d199e0ee468980351282536a8ffcdc1274647fa2a1c6bf0a8653bc34454f98e2a530aa37d371184d2146658946f0d921e9c42886eaa9771c343888c8318da0ffc6394ccfa5fa1c445968c83183e52ec6678c9ca9ef105c2788526a9df250401a8702a977082c5ba4e3b812e38ea584c3c7078a2c22a56c0c501a20bd2a55c0c701ae0bd2a37cb77165e082ca5d4191832252aaa32c273075d506e0289242a7e3076c0ad532b85ce09b293ec05d24fa10ba4a0d2c1128121663b78858906b010c41a521b83ea0a221c8c70d0721017e02f816f02ca3d7a5a4c02d169138ee1f9803287230e449f84e2f860a38ea6bec0ff02990b6e16d828a999f38bc9bd4c23a81600d21fcc3f9092507c635f8d7d03e216bc99583b9025e149c3588d1296630db41b481e102b51cee35f82bd09b31afc3e9941a83e335f44d586790d7e07c499583b91a261abc35985ff2812085c1448535036e19942db849709b2199c22d85051846333c1398b3089b319942db81e90ba2160405b873b0a5612742de83ed088e10f490d84d8a76b0324a37532b9afa1afc99585ff0d5e200a69fc95f1a7d4cae0f88d7d00aa08842f185faa5c30ea42c24ec9877253da5d7c2df04711fae9ff8546831f063c0ea81128fcb53bc5a8460d98b60f0460542bd86163b22152c7eb06cd07c66be8ea313561afc14683bb01622ebc2d58d130d5e1bdc2ff8499054a0aac2a1860d006a14d42bb86ef07b64b8415e864b067213a42de81f10fca4cac13d52b58b4a13f40c88d8b0b4a52b42cc8495032207e269dd4651a76345a5d7c0b1077635f475189ab0d7e17842ff821b054a0aac2d58d130dee14d41d4858528a647fc2a1860d0dde192c3868baea3ff4ad46e04d7d81221afc6be92470b5647fc15582af0d0e4a2c4cb93b4a97352e484f54f7a42a5354a7b54d18dc2532435d4bcd979a5342a7bc12506612eee1e28bbaa9eb00e403c54bb96ee4dec61053e38e2a52ea9edcc2104e632da77ad3e31efa3bd488f4bafa7b62ebaa79c20b26f553c61b681110d7553be6b9827318b535f66be91ff8d1a03d49b882f4a3f347e47ff91fea9db11442348fbe8fa71b8c3e954eb8bfa1adc19754e98bfa1adc2f085e3066a539e0928032a9bb0e9c19754d5861a0c3c01954cd8772105ca6a54c98622539a2a1d4d70e0514fe2a1853f0d750e3ea29870d071d52de3888b2ca7c75334a5b4d7da9920aaca6e8d7d256a4f8aa73c3130065539633b868aa9c7468c7e8824b22f553867b185391fd1537e1708238a9bb1afc1dd94c90556536e68994d98d0e535e93b8034a9ab04bc99c54d38b0a1c0aa68cc1f07962f8aa64c05701625322a67c337066a0c2c1d353399d2e0cd4186803296e34ce45b854cd84ae09047c954cb825e0cdaa64c3bb0d7e17f435785e113da10baa50d2250dba0e7aa4dd49b2941531e7e2919f049645baa62c6e309f20c4c35d54c3996218d463754c18b5e481401981270a4552fe0588e68a8a75304a5f9453176d53065158cbd07262ddaa5fc38d27e12f061e283c7178152e6a5c90e2a97b0f0450a54bb9456046c64254b982c63f3aa5bd15b1dea3ebaa4bc05b085e04e418587f8871f525c1c4838f145152d6a5a837d072a2822a5acbe3070628a2a59cc1107962f525e6c3c7078a2f3269bc1571a6d376e6ed826704c609447c854b18b56209a084c10902161aeaa51d4a322b6094c7d754af8b6212d2a56c5a50b2d302660483c118b152ae27e8598a95317240ab8550a94f1b246a054a3849a09947c953f387024fca689c5ab0e050e061c883808aab344ca5185630aaa298a689cd1314ae157466954a5a94e52942b185551439529e63b8c5f0aba286aa50d4a11905526ea4d85572936159450e54a5942e156463054a399ae156451c4a7d85a20be2513ca270e2e1c4453e4a27944e1c3c515549d8abe294aa4dcc770abe286a66ad49d2936158c2ac8cd49b1f363c9194d459a6229ec2ac8d44a943) (q (ReplayFast.packedGroup 6 0x175268ec6bd0d8216025d3c4531ddd29ee3868c9292ab06745d9482da84218620a7c0ff029d1cae34b83188d471cac41642a1a56e20020b9c2a10d4605cc35e86c30d3f0ea475e42a18d7a1b0c68e8a61071e1af436189f10d82295408e89c30a0a25542a986c30d7a27c435f8a6d041e220434f8a7b03ce0a8234fc6bd2a850a8637e86ff0d3e2e9caab86bf0d821b0c7558e3d044637dc02e8227006210d415084329a3b1b0c68e90a29a4f1c3451c4d1d8d821c349f14d11a56e1f1a686d21d2a31332e2548434976703a4a8c84a116252eae0e68d7c807b03b401e4ba78dfa171c2ea4b978d7a1b043618cd116fa0474563495795b6046c54b4955822a1bf437f86c10d8625524a6c7111a91252682286848d471a8c4a486bd0d82343468849498d7e1af43618949172e046c53049498c7e159452c46a38aa6252435f86bd0d862534314863f0c8218ec5d38bab0d462ecc08d8a7a8d471a7435086170d46151c269854d03c619b4aaf895697571af43618a7302362eaa5d3c6bd0d864fe45be4a338cda1a1a4a6c55312921afc35e894d0ac61584536494d8aa6252435f86bd0d8625345d3811b14d925362a989490aca1afc51985531299255e03581150dfa1bfc36086c301c225569f786d6929b11dc98f922e92931afc350869d0d7a1b043518955129a347c4a486330c92191468d8ccb2ac234724aac6a10d3a1af436086a30c5218fc320863b1a4e25544ab8cd11a6255862a686170a8e078c269866d01c2557e34680f908ed343635f86c10c7e3432a8ac0472a2955763708370876b0c1413983b48c271b543095379a5c63b9434350dfa2de437c1a191b493db1b041dd89eca287083c1bb83031d093e167c28457228520ae00d882aa30b00c411b5181861a0cba8afc21b248d45762d684250a411f4e3e98032a08b134c9bc4349845e0c241a44b27964e32ac1398c18a05b41148168f8aa08b4114125824522614116890825722bd00168c0918522ba0014822555ba99e0ea2aacc4350af210c2aabc703104e555636183a8aaa70184aa94b3985da2ce2aa9c06300ce3d623c5c5af0f15554661183f300691cb627385db080a17bc23f872caa9f1d9c2d3856d2a9b016c2905257a4a2139492b43af87960c241d7554b8b5e149a781c4ed1e0555268d8860922c1551e36183310df61aeaaa2c70d1455550e3878a7eaa8332c460c83cb17b954fe16f823685bb0b741455511875a30e28cfc6d5045e5442120d5412a8654fc8cf824122dd550eaa18259048e456aaa1d129049a447aaa0d54104c60974128911caa8354fc121825522bd3bd66ed8ef4aa7f44c48908249227154ee2d68528a3df10042f751898af649628bfd1ef22fe18148c451ef8c12181c8f75539aa7654e2a9ec20b041a2e9aa9dc6330c7e19146ae5539aa72358c3178d5eaa7318a431d8d6aaa6f19046b14e739ce60382823c24b208d1f6e19587daaa6b0d6c0fe5533805610c2020c03700823e2aa98c103029954be0818188aa5b42e422990b0aa5710c40178132aa5347941f555278a6615a2a92c03700f141be229906eaa430064a9043b186120ec2a91c1e302bd54860178430aa3f547c8b283432361547e19f833d22e51da63b48742aa3b013c2fd822685b30eeca5841fb83f60b6411b53f1821a4fc2a37c04d02714f661f993fea6cb04140ae52e385c208f2114c05d04513ee62d38fb8a4cb04642874811825e36c21fdc6b50b3216741fd93fe8fc74d942874493899e124a3c8c6c328dd16ee2dd8189258a20423c5d2050a41121e27c854c854330a47498e2501620eec20e82b903ea00ca13ed23d0a8d09ee02e8e3a8017074c0c940058c960b0c26384a100160a440038005090a09ec3c887e280171284148864b058603bc263800b014a1ce43c587bf04fa060424341b183620652143d3d925c60a1c35186fd0b310a1e16e84d125c60a2c14380310542499424a54a78312529c03c4883893e220a779c4c91de5546e25e85331de5546626183f10879545e086886c903f073c40f551587da11242828406aa2718946d4551186120f041a4550f8d821aec2898334aa1b1df42ff550b883e3a8aa84c20105151cd625e8734a95f02c4a575409877250226ccc59f1b3106462d281909b0f16846c35507820a386a6f1c0311bc505060318140807b117c01e8078aa0b016c9278134aa07045c9c55501809a01faa7fc11d271553f61db8702a9f7016c2175255a4e249549c5526389ce0464284926324e14de616b8de6a1bb4de43424fc380be426c7e1816321b912d60488097096953be0aa854ca9b705541b647d3a9921f4aa6cc66b2641534e2f084170bf5000e073800298d3319c3318c68a99b1c4449149298e1a24a2a61c6b70d520daa494c715125124b62af85671259529e962873093eb139c2864279878a27d20f2c1e507bd080e370861c83e307c413c83bb294e086c10154bb88565332a5bc4990069529e1c783a904f20eec0f886bf0b56080c10e924329a5527e0e983dca827016c09c460d8c1a32f2970d161048a3eea101c2b7040634fa8ffc5e30bf93b26371941292bf257ca534d3f856e0ae4178828a8a87087c764427983e209e41b9854307721afc68986b30dee4a2ca048331065e490c09282171a7e00d48ff8e3b244d49f61cd838513ed3bee1cd8a2a8a87) (ReplayFast.packedGroup 6 0x1b649ab409b85260a4483c40878d5a1adc30b403ba21e1824881401f88b20b12002c0050076034406784830d7a08fc00f886f0122025415a401f803e1b74a1b80c501a20bd4133825f04ca018404b8091010e005c04a80290126088404d9129225e43f4896903b224a08e41ac835509860fc422c80e50c06431c895843f038e0b1c989423f84be099400f86dd01a2031400b80950052024c930839d047e0d0c17a8221013643f48928355075a44aa1a1c0cf018a170211fc0cf018a170412f826500c2034406280970122021c00b80950052024c17a8221013643f4896903b224a44bc1ac835509860fc40728037218e44ac47981c70206226c16382712561053606780c503d5026e06880c5002e00a417a822100e5007e00f80970052024c0a6809b047e0d0c90387330b9a167211fc6030c6a18bc04d83d101a6034433b93610d0a24e20a6c0970126166c00f80cf01a603140688e7304a605341f08097012a024c11f90ff22a6453c2c388eb121a0f04464423f803e033c06980c501a239cc129814d11de024c1f08b1500c2025c0488087047e441c8829031217a440c262845901ca14e416393132a3108fe47780d1019e0f84129801f01a603147398097068a45d486591730b0e14e422c892f017e25720a6c0d1019e0f8404a809322aa45e41a2910880e7094c132825f22390016039868d047e00a4068823900e60534069867309621b744609361000a262c3238934800b00142e58f9e800b02543ae809722fe024404986070c0a0014882475d8eba181c30291508ebb466430491588b9718247f5407380e61afc06880cf012e2304948886e847f01cc0a6823f0906177c10186e10d7e034c06880cf005649841aa8c2310dd08fe46080cf018a024404a9247047e0ad42e0c3bb03d508fe00b809500520884a1c899511f222941398fa105ce248a0a6c073029a034c06880cf003e03147398ef90db2120a0a6c0731182034c068814d0cee08fc3be44b19d0e267213ac8cd04ea3c7c1478f2484eb0a441498f7a847f03440698677005208fc4b1860904e912263568b7a890753344d343d1812e024c355859f0b3901ce46083d100e603440678483131a264447883df122e0f1436e80d1002e00a4a1b8239044e3e541238f7e890701cc43e86090c5203440678029130a23b41ef8911078a08e47ca44439e8e3dda1e8c073029a21f21a1c9910e22245a13ac0d1005208fc067809501263e3c7b383e1068a3e520a6c0d1005208fc06783e1029a234c4c3899911e618241e58f94829b23bc0688029047e034c04a8677029a09d413b860911a226441e588f084ef3e3c3258f9e84eb3e8c3258fd2829b0344014823f012e3f2c7ad8f9922fe0d0c46840739eb201ca0a0c3f10986112c251921f087d03ae276856d0a99027628e843280e7180c43e80970122021c04a8093127622b44778141013a2c540398f1b1ea63d847ad82c709920fc47ae806701d203aa04ec141013621740a68275012a025c7d480911e4600ac00b9471086602747d242758136217404b80910056005c04983ad1e3a3dbca3884331ed602762588ecb0139053604d885d0056005ca3884331d96237204dc0d3019e0d3c2e540738db222b473a88ef0282180c0488027012a024c0398f331eea3eac1d682c701361f4499492c51b8e00447c4819d033e48ec7a6409b812e3fc41f884c30056005c21f8445089605347ee40738db2180c04b802b002e025404984c90a7201cc7b78fa9075a0b1c04d844308820fb42228fd7029b4624219409b8126025c7b780951f52024479687d126524b146e380111f0606743ed83d080e7180c04880930fbe1f44962807301363c741d681031ccd01ce3ef87d50eba48fc29c84c9039a02540498f690206161c77480730796170204dc6030fbe4c2c26481cd00ce021c04982c701364c3c0748f708283025c7e580911e4e1b64015801728e246242198ecb1f8e12c404ec4a31255026e0e3810307e2130c29c858716221f7c24487d10faa4b14724923f1cce0624241814d04ea09dc04d809d028122b636c92610d7a0e744c188ff115a23b4320947111b922b600b8029044e025404983c5122225fc45648ff802e00a411380950126261447f88bf12ff083c4bf4983802e00a41138f7f01a600ac61180d1019e09644378fb092ff3d941d68f789277260c3208fe1127501ce04a80931ed23d4c7d587df00e6399a2cdc59f0b3523367918f79052a3e8243ec87d119a034406783df12fd3d6606880cf07bd25fe0498f6d012a3e9c7e483ad11f1233636c92610122365c2de80d1019e005c04a8029119a0e741138f8112fe21bc159497fa95a09647d948cd81a200a411b8f9701263db404a8fa7019e009c0ac83d91eb23f241d693bc90fb21f4a10862912fe034400b802904723e5c123822f1f0223341ce8226a84318a44c14fe18056005c73684772ab211d24bfd26101a6034401486dd0cee08fc4b1cfeb0c0e3e5a43ec98d10fa25fc3208477126921f64bf80d1019e009c00b80290c8208e449a8f97017e0944123815b12c621f47df8f811eb205243768227286e23423bec0951f4e025c7f08feb0c96265469589868b8b16b4212877d1889123624685c50b2d4a162159284a7f30adc07a80b4974f36945d38f00a7c71c4453f50a381ee01f2698c5730b86)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2a04804481f83fa08e2409c05124591d7e26882d713510d6e25e844710250a7e9c384950b4616620ebc311279a4f3a0e2c4c1059e4c3a0c6c4bb09b506163b884da809340540248b0e80f7111c41f4049a03212f403d90090092074c0ec81d71e32401480e901101da14e40c2407b961e036c0c6833902063c6403d80771622074c0ec8dfb1b9640743019015103e14e42648761270611020c6c0c901b608dc00d81f3245a2c4478c407ba03e3c640e280db1b5a36ac0ec825f04ce099480e9007201e40347cd835906aa0d4419c835b200640440e9925b200a372c14f874f20161d643af83ad258a01ec733818d1dda405c2c18ee320412c46803825f203d2c3e0ea900296170edc9374a878cf613821f7c4bb07de1212081d015203e4e64803810320312a06169886e809340240248a812019012680f9019009240524d4c06901f20382441c7f91b91182e0f1815a82fb07540be42878032490a081c25f04b23c6480680499616406c38290130296401c024860b00d20014822901d05ae0fb454384bd00ce36b46d5886f03a6075480290030116040c29c843d0fa21d6c38e888303de405c143900a8c1703dc4d4900d0296401c123900905a6182a585c0f70aa62c242388082961301449174b0181de1a0c2704a8788a6113c2238f1920361c148094a81849a407a4f2d01f1353099412c8f192732401a21dc43b0aa126764ce8fdb08a647a24cec447089a3fd24ccc32f24de264602c8134871b0e344c88393071631ca4c8cb6507322e0a4c6cc851842327c9318aba9317550462983c11809261e6008ca9078231324c2c98517b60f2c60b4985878e0f145e24983aa820f1c1e28bc692ff25fc5858b0f07962cba4bfcb09161a0f0458c495d84f252f4515427984f2282a306cbcd0c1924e640180b2925f0324916491192220a4c14790269223408c14890c691ff230452b476ba992315a3a0c1570dc6152a21fc43f0e822a1c08d8a808e83045c08c8b00887f273c4d4811d138d0e3652289e5071a28621a0c741214d05ce0b990b3094640620b9c4a5093e405a012c02512221af436183a90ed61bf435f86c10d86118c6f0814b1c7a05cc75a870506c610fc1a08ebd1d6612dc2f684a519f2290408d8b8082e71dac2318de111fe05cc2958e1b1c0214cc756476b91fe1daa486c3ed1b69238635f86c303e6089a3b5c6c10d8651ba231c6bd0d860e3a1f1c40509ca50b2012c0250d7a1b0c1d4838f12710bc62998172804b118c012843f0ed60094116829f121a1afc36183e311fe0bcc178828d0cf224bc47084a506831af4361834091c303b435e86c10d862d2c3eb874307520e3c13f88e0925f03b435f86bd0d821b0c02e8435093a2d2c3eb874307520e3ca0988e1925e1dc40b184dd1c0212e41d5476b8d7a1b0c1d4838f1d6510fe35e86c307520e3c6de434187520e3c755422d8d7a1b0c1d4838f1c7900964c28983055601bc47f86c10d860bcc17886791c8e114c3428e59004a11d411683411baa04ee029813a86831afc36086c3172e18fc470422d8556391c1788983130a12f41518e3500c206740d581b71c2a3754080897d12fd009622984bd05560a8c71a808d01221afc360805712ba392c1f8843f068210d459f8025033a06ac0db90451c2a375472a81010072161c0e5822d0ed6062221fc6c10d86127405884dd02761fb46ea9301007210fa4aec0570d7e1b044ae49858556393a4c1c2ab01da393a4bfd2a11c81258e02d813a92bb0fcc66543418d7e1b0400d8340927702441f182b691ff23fc36186bd071e0ea435f8df71c7a24e612f8ebc926b1af436183a127e63ad2497c6bd0d860ea41c78de0925703b423384e1140a01e247fc01905e648b4488443f8d7a1b0c03c816f04be4ba2116c0610d7a1b0c98593010e4210fc03c822d0c0605bc11c83a91cc123ce6a184dc88c70bcc22288f308c63c0476c8ee708b202146ce44638d7a1b0c1d488ff08c61af4361838f1d7923fe47f89118d7a1b0c1d4838f1b192436018801d1c4123fe22282f3010523ce22288f308ba117c3be8da491e7111447989ab174e11442348d9691e7111437e86bf0dfe1b0417982f111fe10b447984b3056e0fcc219801b051523fe2228ee108d2020c6c948f38dfa1afc360842d00ba12cc1f9843291e3003c21e48ed91da44e48b788ef848a3f12476c8ed04a6091c7be48eda23e097c7c9425d84ba44841338f7684bb096c12e8f9c91d723ac4768f25049a3c82476c25304ca4102475d04f208e3cd246ecddb2946531a13cc27913ed2306964939f1531110e12382531f190d0e78483431e9e092c84343438686093479d4073a05a2304039844291a726bc38889c48aab155438894a491a30f1c5dd48cd97e630ec1e08c84919331045fb83c119252306816825904be091c7c848ad96fe1c445b1487d94721c4450b484788a6111c7ef48098efa1a323efc0f901091df607c80828ebb006c01884328ce73fdc22c91f28b9b13b49e045cb825e0ee42d793ee8a1313942ab85088b83139c08c85088b37025c04880950126027c824903308fe06044794589883e364471344b58b5a109425a44c5883e3c0a258c091012a211a1f1c0170052089a1e8c57912c100164948004868b11fc40485888687094c1329080858b0e741f180d1018a0bd41db8826847f) (ReplayFast.packedGroup 6 0x1c5452a4a978716045c38a8c3924aa345a4f8d3b313e21c545af49f18e2a2e8493189f087331c242ba83bb076e0e6438a8a9687330edc2ba83bb07321c242b68bc51c5e1c5456d4e2f9c5e1c545754e2f9c5e1c545544e2f935e2a8e38a8956935f3c1493347098ada15cc2ba8bc507760edc3848eaf15660e645578aa3151626bc7178aac9d5f15d497e856d0aea48342ba930d023a15d493387fb0f4e3084a29938a8e130eec1db9331241a4bf4986870d023a139c60f926703021fc492e87b10b161c249c44bc587760edc5e285c31f063e249988573071e39cc6cc817b0b86483497e811d1d5e30849c58d6f8f4a1de46b74eaf95ae1c347be86e31d5d3e2638085d49f072f141db838f0e2a39cc6cc817b07762f141db895725fa4cc43888c5b268e4e2a4abcf8312ae046408b8b909efb04dc1ed83a3179a424c7be8f8394aa270c08e89f09efb424c56b90d902c6002c1438fba9ef3045c47f4f7587820ec27b8c3c507822a825e2c3bb0a971b6c27a8d990b8615d42a547e7860a2f121ccc7e71ee22a5c1cc8a8a9ee31f9c1c9838b15713dbe63e866318fd3dae08e8a1a9ed33da4553811b13593da608e8117141d152e56b854a930f02bc0994985930a261a7b3ca9b1b313d9635686a50d661ae4a8441938326167229dc4eb0b6a14ea423c451108d173636085cc9ec30df48cf4df5805a37d2257c579095d000e0e4800292bf092c4af4f5d898648621f7c49f07dd01ee25e807a8bcb1b7c2f2495b876e256a3afc0970ebd3d6e2d6945a891b167c2464f5581ca5492779c5311de51b1e37286c698a706dc6294f5389da553a7a6c1db25253d1e35386af0c3a19ba6f1c02b1bc5136618584d89e7f493ca4b4f3b877253a2799c31329e137d600c92b492bf0b946fa42bd8d860af2363c6c712bd335637194a8946328c466a4f2786224f3a792c0f3167d054607981509e4301649364f1f838e54c278ec05707e612a42184b7b8b2a48f2579c6ab15e519a60e8870b0cd12676335934a88c311844ce8457089e11247ec446196f63c74230845b1fc53c768f084671fa92dee5bd91e29e3742fc8dd4749825a049c44541e38ae2078c3a443498daa0d2278cc5af1e053c260cd829c904f0eec4134205846608121a5c30906953bb670e8cec9dd313b42a44da18d82368270ece1d0fed2dee5bd91f09dcf1bdc27793bb10513b661968136958718bc5614d6f823a06826b5c42d0866015c9194d699ab6060457e465b8cb635ac3318d6e8cb7196c32e8d688cb335b46ba86591ae53ad615281589d0f082c1068ba49993179c1454a49876e086ca674a319462156c5244a319462157c2b28cc8946328bc2ab8a30929325243464dd58b5a148204ec05b013924466ea8911204939ce27787670ada170c78b4e678bbe4f0209cc05b0a3a493c09c4ccba7ba0c8216fc36b06da0b7c40f4c078292438a379c39d11f514560c083c124e2301c1d845138d561ac42898515104e0ca43794c4f8af648922a3c5d918010d4ea408b1a83c713b4627852100b610c401783f707e6151c2a681e3252e05641a980351c611cee185873a8ed31e14135472b897a1372203c043080e1da405145f1842220743cf872b0be12436033890c84bb09746654e5f873618fc1c28a009cab2f941c18a2a9c9f1adc18983111d1e17ea725c11702362aba723c3052529390620d86009ae318946b84199899e2b620c9c1930332077c2cb4e359fb212847eb4e159cf643aa6f2c3b92961378602d92f70865375604c8911218a0a548694b1381d200dc58994169ba7374c4fc837d142d374e1ca838317a1372e00d802d0269215e06588569b9300b4018929d085210ca6e3c12b024a222a6dec05b06c936d6195827e9b5b047490842a1899214c421e82a10ad136ae1e083cb18dd365e02c805503853636202942c8d470d2435186128f230c2c3c8945c9a7330bc10d85fe99f30edc10d933898a703cc5a5c053016923b63808b4b1aaa0cd2321c6c324c20c8c35d463d8d86535461186ba8c632f045eb425d91da094412e462b8c56190c629863d0c623572629c64318a6358a665c8ed04ba093c1218f8a98a717ac321948c978f083c5e38320921b24342659312989b00b400c8224988351d42f844438b5a209a122c443231a452c12290008887110c7cf825f224530961db94d50669300620285ee884f109c1664bf782560cd25fac30b065e315c10c815500652f1e72f85f28bcb179430b43ada36a46541d6910c978b083c7424bbb8dca4c325c7c3b71a712b661f99386952b2b6408c811b15292b6656c8117171d2e5e5cb8ad1022e2e225cbc11902362a3a148c097099e3792147c291209e40f4147904a97032e0483890db02de3d725c0cb811e9205a484c4b8182ca058c7e0405f9f86017c5c0906b02e23d525c0c16b02ce3cfa5bfc0db04712dee4ce845f1fc9040e036810296c713b48ae4b4b882e10ac28f933896331b0ca7e4b15883254ea588c3b918492c3e3aa8120875f09cc1d74a818aae4c9a4f2c17b17e9256e10c8131066905b635b86a906d1017e02f816d02ea256a4aec4bf03a21f0231bc2e325ad06c608381b084f309e44ae83c707962832148c29123220a4c8984291852a0a44893462b8c56374c31b8cf2820707cc441404993ca403480f81031e3201246d68dab04a6)) (q (ReplayFast.packedGroup 6 0xbb45a640a58976128426d8d43014931062bc85a70a5130e61e58c1c8fa73b243e944fd8dee1aec27dc4fd09f600ca605cc0b17fe0e5c5ed4c0b870a0df46534bcd9cf6385481584a521e92f163888d46977307cc0bf8227172f0edc19842fb81f60bea5bac1d90ba92d8628e813696b72d6c7dd81651e812d6e0b1816921252bd683690d902de3d5a115c28304560da22abc55729392aae04a918285ff330c67d84031a09038e17f80e315552056360881495b70cfc8734ad9841a50fa4f7ca95138204744f7409b81360122551c0552741196e9208f1e8cb3196c32c4a979eba395ca8c42a78b521a3425980f5054d087610e82151d1d29fe173820d1881292e2029333180127c60ef84cf24f200bca0542a789660a9c25648ff841e23fc31493dc93cf4f448e449dfa48e0aa434649af81ba07aa4d1c4d1030d259e31385d923dd23fe1c492168faf3dd47068f608f43077c9544741a51e49a47ba472791a230b2384c0172a650e665568117142d0c062688ad881830eec1db83010e4e030438a81150ece4bf43888d35023a2bf2060c0c106021c241e083090e4e2f141dd83b70e82524c1ba831b0f3a1ec41cc83b08e831c5418040c18602030439387110e2a302a393c0c1076e51e2330c7110e2a268a0d0c5c90e810306060855303421ccc3848bc507760edc38085d50fae1984075c6e31ea61d9c92580ea834323fc3eb87010182154c1db83bb02aa1e843b385d50e122f14393834f03411c9e1db83bb02aa1e843b3872691ff03042a9854f0b9223fa4b1cf4102d641b247fd4990dc603042a9854f0a9a171c35c88d306e223fc16982f31d9923fe036868905c237ec5ae8e030565234e1ef88bf85aa4c6a393c34f117d198645f81a0843b08742fd41a18b66514c0d089c515ba159457e41a1834229a452b866113e506860d085651ab61c9c5db41a19726068468c48c1918223fc56e8117172522fe18083bb076e2a8a384c34f0e111f5e38883008f4304dc7a981328e134acc180c3010fae1e8437d86ff076e0eec384834f0ece3d4c45f93e886031bec38487a10fae0c0437f83b707762f141a78767022a3d4c18d879d0f620f344b18ab911a632724b1c31b0f4a1de43868abb24e2327a180c30106060c147188bb891a732f40c09389179a22fea6281328faf1c243b38f5307760edc92580c10aa649123d0c3b7069e1ca67a18b748e1303042a987091f111c9e0c08d6f29fd0876617821d0c011c260608bc507760edc2d98709143e31e42b2834f19391c26a3e870911a62aea384c7090e4e28342b2834f183d1c9e27381810b1620343bd834f0e1a255c938470989ce28ac4608c2116ee15940c08cbd0b1639bc6c188068cc30604273940d2715137e23b9462834306040d043e79c0e248a079c0d1299203ca1e6cc1f07871c3461043998e2235a217fc0e30799000e0cf800281c73dc40718aba8583493c4b140f38dc64b343b540e387962a72060cbc507760edc380828d073203cc7a98767026648d49e8802d004e041408380c12182018c28a8f530baa44642e485c710ae3a545ae83df1bce038c07b90372222442c7b982c1039a00dc1f39117030e127411884bd222903061dd828d076e2f141cc80f30ece48d442b870107863d4c09981050baa171c2e48b5d07be00b49e880271d2a03dc6f3894901822cd439440c181c636ec23d87a101160304831902f1e62419c82690590e4e018c23482fe81831c240608af5117e12843eb87430ee2136c26f84690cc2480245fd1d7058246aa394d1a91fde09948fd47098f421ca425d87088f4307240e390e28e1343dc7fa81c70e111ca604587091fea3d7c7da8ffb0942018c34187288e13018401b83e7235609948fe40f387861c241cc8bc507760edc09b89af0b92171c079806b0f4242bc03383bb255241d4035828d10ae07ac91c8b5d07be42dc07180fb1e96259c02484bd211e00dc0e482c107ce08c445f90b48f430eec95483b7026e215c5ae87a107be259a4c6cb97149604744f340f3877626bc2e480f3258207aa079cbc5077626bc2e492a90b8e0edc09b83c30e120e6414681eb01c603dc07980fb12ce26343d0c7a1078a277c08b8f6a93bf2dac4f0926316cd1e863d08f6913bd263683a9073211e42dc7a580490392018c160803707ce42d445f8231097a42ba45fc49d094a061c85443e789420f9a3d0c11702322d6a1e1c3990e020f0c2ea451589da367a1f3c4bb04610f0e3848bc5076e0eec1cc83c30b9207ac07b80f301f60f9c6108715069e316a0d0c1a10eee1dcc3d0925d28aa0c6a1f3c5c910ae0f7c95483e7193e28ac0c08117131a3dcc0d090751ea61ddc92587a1218205a49c543e78a2a04dc7bc896707ce423a28ac5152222060438a834f1ab514563b381150a2a22ee439930c8a2b0c140c0927122161ddc1f2927a87871c241cc8bc50a560eec1db89af0b6617242e392a916ee2e8c45f89f316c222f445d926303022e4c7a9876710ae07ac09981152496379c1ef911901c603f428a92712182442c888877305820f0c92e934d097616324d7c3991f111c261dd83b726a62f141dd83b70e12234e3868711069e2ae2384c8d315da2aac55d838b0e122b7443993308e1323044d743998e121c44384856d0aea2f141db839913e22a5c38a8a7f18b6498c6ad4a97952e) (q (ReplayFast.packedGroup 6 0x30ba7c1d0a328361802684c6a906da0dac6848bae9efb1c34a7c4f7b87520db2469c6f92816234c34684b305564fd27bcc71523d53dce342931d054d2d762078b5c9ee3167c3814f6b806200741124ed38c7e1c347694f69911e133c0834ed38c66358266ec63f0c923372083c4ef0b42064c083859c82a71b841b4836b046a054c7694dc992b637227b0c6c10d761be42914f5f8d821bdc27786ba9ea34a4438f4f3b8d82241466f4f3380360edc10c83351e63014c69f4f2f8c7e2d1a796c3631e53030415b493d803a24f2790c477263e48b2782c70d0e2a18fc6544e7b826239ea77bc5af0d6a1d242914eed856238d415a4ec9804a4fd2757d54d0a453a6e4a493969d2b35bc2934e8f8b863a6a73dc1290065395e11982029c9f04141b64e3b9e662cc26f3cdab19ed152627685488a2b15b428a45498ece15b42a44a398aca28e26e3c12f1b8e25826d5c70d0e2a31ba4a7c94f0162379a468c5a916311c9e3938bd10e4e36ac60647278e4e0f044688be893cf279c9ff4e3580aa089a66ec63319b9201602e89048b1f20142c74e2f89da353a70ac273131d381e0898427006537e61db852706fe13cc2788219042600ca6f5c1d502bd379e2d78d510a4613cc6f14a978b0e2a5a26fc4df1e5e127c2528f2c9bc7527c0e1494f8b5e3544291852909e613c4a4f894e9bab0bf41594dc9842624124a7c94f086122061dd88809b8f0ee409786b9283d36ee465936a9b07372c19a40b981ea02e26a3c09f14fd2aae1068e1305ce20943c48d46802b00545554cf3802a33ca27ec01509f913ee00a84fa8fa700543e94d6f802a3c8210ec015043903ce00a80f28e9300543a44949802a252267cc01519f135a600a8e4e984b00546124d39802a34e2148c0150521357e00a8dc897eb00545fa488b802a222a6a7c01528bd338600a8dc691db0054476463d802a18f23c8c0150f21220e00a888284f7005413d4637802a18da3b5c0150ed5337e00a94d0985f0054617478b802a1e2a61fc015208930a600a8f3a984f005471d44d9802a13622a1c0150a851cee00a873a96bb0054a604af9802a535256dc0152975278e00a933893370054a644429802a10a24c4c0151d1d260600a8df8927b00546f14937802a37aa499c015185124c600a8b5c924b0054613483b802a20ea48fc015246d244e00a921481c300540704033802a00ca482c0152409240600a9206919f3cdc1c590969197047408c89e28047208c3d9802290f721ec4cf48c79a9e522a1c9c1810fad0dee1c9837b13f123160c085c1187e0ec2454c87b1119202e02b880a910302c415b487b99be2092434ccd128ce3382431c4131ba9198600a812b29cd1916082815a89bf38d479443bf843653aa1bfc3bf06690d160978b110d72552a19fc12f16221ae4291402180420cd219dc5650232292a17ac11920d1051e20185d91dd9035e172809f0539035636c9188818f195c1a2406d8c524182034c6292185008e2ac925080431ae44b04015818e035c01082f500460cec036806900e600541128147251603540f585ab27c901ae8c4857b0d562582010c0d700d64a2c06a8021004a21ba035c68d00434a2c06b80d5018e01b4034801500460bf40398af900423bdc68981ea80430cec1b9802100d624dc036806901ae031c17e807304360b661d49477073d01ae036806901ae031c17e8073067601ac10d83a92516035406382d903d501ae26f82ed00da01a406b80c705fa01cc19f833b251603540118b291dee0d0c1bf806b0c8a07aca58898086ff01a406b80c705fa01b41a1833f06760dcc010806b0c7618a431f8937131251c44cd406b80d601a47db816321ad0cfe19d837327d60dfc19d837327d6137c2bf833e877f1ae42934389825e34d205ec0bd00f10dfe0348476867f1c54440433d825e0ee4aa586b906610cee19d866109bd0cee6cd86f501ae03541f084df00da01ac1bf802107120cec480833d08b2547c870433d80da01ac0348f95067e3d5a19dc02100da01ac03483bf067a0cec7a8845921990e2626f80d701aa0f841bf802110c601b403488cb0712097446e88a9043652aa1bfc86300da231449e8931078e41941bf890090c701b443188c5127a0f1c48092610db20dfe499954906fe21a2431c02124c21b6436d8863119e0dfc43d4863804201ac0348627120a0efc463843921e63fa40b48862920b24048ea8439118d09261248f7a877f0efc036806b21be0cf419d90d09187169c2ea44df9186137a480c06d00d6437c56d917a91871c3449244df89be035c06a806d00d6247c6af9463120239bc4828d690db21b741f08913118610e4a8f90e1067643326b4c4df24c2247a6afc91f0dea137e49283731abe518c034857f09bd357e386891e929f016ca014847908e357c3208ce8908f18d43148ce09043211c7fc882123e9021e8ab824f1f59003635b86ad0d661ae430e800d010d211e4a788471fd1351e31492029a87496435485fe9a6b16bc2944c3d8d5230f2284c1190a1134262f181f30bf933ce049922299bf1e6414b48b799e618fc45b864919bd33ce684953719e5342631d88b695131c345444d05a48e10ca67dc4a50086111c1f6835b1a2210222c9c59507b90fe62c984cf07f12d3e5a782e71975132e265844087df192c1f74b4d9a1218ec68344bb85ce) (ReplayFast.packedGroup 6 0x368435885850a4e389c97a4b8b88fe2e2c3fb4c719b4215b475b4a9598e211fc63c49ef93de2a545294dbb8e1a31d246cc6ad11b12a0e72d89cb022e2a0a69ccb6d06f22ad2558ce830bfa1adc5584cdd919636ec5464c4594464e344f04c299bd643ea558d409185118ce3618632907b28745b483791561063e0ae815f021e063a2e2cc45096a20f42e24847876e3a5c69c85ff0d6e256a26cc6b109b11b4666e88468a771b4429d4d4f8052353a214c415085104f609e85578b96155a586c5cb161938ce2e58eca86f30de472e433f8b5e0cfa17dc2d505f537d60178df4882b178420a4e0989e23d6a6d6c6d52631360e37d874585721d1415b46d58032479437d86f90dee012c0268de28d471b543514bf5876e2fd20f1c6db03c51e46361879093330c2c4cc45bb839616ea26cc6b509b1357e3608ee6962712845894d4f8036357a69cce831a71150e2a186609a1f2204a1294ae95b71c34153413d8b962b6a083c107092a037409e8f6899ff0b7430d4c558806100451d4c378b5a2c625ccce6d1d352e163358e268ac315842b38a5696af1c3458acdab0ace156c5314a898d8613b43b38f530252353a1a2c5cb068a2b8458849a98772532a4cec16321f5261e37b8e0909ea353a4b0c6e50aa6258451847af840e0cac9e585f68dcf00d40cc8550884f1ae47ad830d1cf6109c57c434b87960d2a335c421081e39ec48283d08c9316bc5ab4557825e0d14aa5821f1e7510360ae936509e625821f0c5571a1e159452f43a5883216b43d78b1509e6261c25b40d78dca374406b86490b123c121d0c56f18a90d8620f860081af0e94324836101ae389420e840d25d60eec02f86e5000a0e8457c94dd04260e9c12943a180be0f6c54486e507020e841dfcea91d4e19c21d2c0d7077e0f841d28ed287c3035c1df915f0d860d8402f86e507b62a244d48671074e3aa21dfc36101ae192402f80050cd61afc10e802f1bea12641df80df01ba0f8401a8670877f0efc86e466b9da60efe372805f01ae0e841c083610c9200141df86bf043a267401784950d1a3ac433843bf81ae1a3401286e500be0e841c0836115120f6c7548670874b017c37283b7074e0efa1b0c3a506c219ac34243a581ae3c1402f86e5074e262c86e8ea3248e0ff410386e707020e924c5c3b7077d0e9637283a49307260c4c5400d8d4a003252cc62514b12d5e097944e81af035c59dc68d10b21a12586c12f07720cf41988ae18842103c57c4aa198ea0f0461b4a33a7b62cba06bc0d7000a3c144ce9371124926a602f8e5e91b31ae418788d88cc30ee44bb833702562be2129c3b90cc22be419840d78c923c1496a80050e1a017c06b9247042e3a8c05d899d24361a34519937127ea26a4372871526060a9c6108b2f04e63c8c129903e8cd3060492f44cd899a19a2544c05f151126461978331189a2642544c63f130929e61868d828dd3500448043a594f24832110c7150e1a2f9206bc649074a542c96a8ea3248e0ff42118207044207cc797805f01ae1ba41c28a890e1a2c1a544ca890e1a2cea544ca89060638ca374c70d1619035e37483850e1a1b9c06b8a99170a2e4c5cc868d013e49441728f090fed035e9d487a30f4a066c3d980d715ba494457040d79b5a33fc06b868c8dd3017c38686e90dce2fcc5508dad16ad3cbe36f8ef8874b0e943868f2e874b088c324805f0dca1c3437486e70c7e2ea410583a5226e15e44f4813720f53df63fc84348a93170c2a44e338dce04747194f3b842e2412765c5af025e53dc19f852309e6244a74ac1071aa110962ef84249c5f105c1868e7a9bb31b04717401f803e3b2c7ea845d1fc535a6a768fc108b246ea693cb2519460ebc60b46498c9236aa66bc71119ad29e697e8dad2661064e2cf8192946729e45198236994b1c446524d09820a182a67cc5df000a17ec30e823302a5314635f85f91f1d277e1dd93e4882b10542fd49af821204d249fc11106d524ce27c8f9482a7105c0a94425884a17ea469c9050a41017e02f8dce907b17842f18e7a82db036c06482f882a7177c2158f3a80bf0d84782805f0d1a4dd41798005043a1a146b486e5248e26748af939902da0ea431b81528c670ee468943618e1a18cc6ec42c1a6e2496a153c71527864afa0b6c57308ed017e78286e5000a07c402f85a729a60a9c4cd9375042a2414160868d0d0a0bcc03f838f075226bc2c28da11b7e537c0b642c19cf633e20b6c00512660aa40b685fc854f00642158f8929a61afc00285fb0d6a1abc3548e94834313b42b681a083c311642288f4880bf1b9478281f1054e13f402f8f7c82db05b40f08d0880bf3c146288ea30bbe457c1608d7b0d1a3c1449f866b248e4e6400282a9126e1b8477c80351b7e4f941a883610ba611ac02f8d2689fb1afc342868d09fa4c7491994d7055a482a27ec6850d7e3a8c923866b13be105490588d318450a9e3728f0503e23df435f80051d46491c02e82a7005e0fd41f9927f0f224e647d142a79d46491c02e85df0dc21afc002861d107a266c11986850d1a0a9c27e866b062e2cd27d1cf5100693e860f28c569f3f262461785fa9f3708e4a6f93d29d631d1c7584f978dc219b411a86189f2b1b8ca77483d8bf620f42fe4f8f8a221aea0eec1dd280d3e3637184ed1ec1342635b8d089f13001430085fd0856)))) (q (q (ReplayFast.packedGroup 6 0x1bdc7b84c45a7c628a2612d0a325ea0cd2330d0ef088e43ca129c66104260864129443ba6ce10ea4f1c6f90dee00d4aa889e29817100c7de4af9a9a6244a562c8b707a5267685d899d1ff52b0e5618ac494a729ac2018a5295832e3c10d8ab58d6e17f249ac51d2a09000e8d6911b2336476c85d800320cd113655a8935089a117c8e94ab5a39a3f1c22991ca955f132425f8fe2868305cc1a090a491db00bc219437f91da0dfa402caaf085a1c24415812f067e20142914aaf8b5e16c42164a85902a10c2541c5e30bfd24d67e484471f990cde19b809707e61822422ca831f25208641088448c132be449a417582ea45ac0b590c882eb05d40b490ce8c0f2a143038609237d2a168b2860522e12a0e8b2845322d12a0602d89ae94973e1c8a484532289292602d8432810f021c56049e7a23e410c149914c93c712dc6e0464b88662344a2b4251805e007409a4087810e094213bc64b04f509464f1825104ed192e1f982170865021e133824f010e46343259186928f098412d824f223921d601c8037009120864a3887484ef09dc7cc401f803e20820b7c16f02d241ba19bc05b00ba0cda4f1cff31f5a192c80046e98d6a1aac37449a98cca16dc22385bc931f4bd48518336928b1ae4292493b9ad23f148e28453237924d673d8330925b1c3c537488f823221de20193331d8521d66738cf490d7037c9a04849865e0cc402c92288f0b1e141364845928a33c2420c6230bb2292a41ecc2f133638c22adc92d10ee156c43545298b524e5c4b98b75260d11ce2d384730a511b5e40e88311d765044a4746cd9b1e4e5a110c4ef04420fcc2ce469b9b86222c66f466b8d2a143215bc09501220ada2c4c0951275152637b8f12895f14a43808334874b1c04a86437fa9ee0dfc21589e2870f086c74183b710ea0cbc208842315f10e0623f933a854f084c6124021988219ac1098020844313bc6c5888e814b4d3c11087152a8a0e9438a95450e2a0a9c05285670abe154c2d38381098a36aa1c0cc61083e36446cf42a78e2a02942b3855f070e0e042a980d70dca1c346d58fb903b212bc6e38857277e24c46498515108615249f0930d054e31d423f83a720a512be38686e525fa3de4a438b2e87031a6c1c083a5814a15949aa43818e2a169c1c38381095e1b943868b190dee47941d392bf261a30840c08e1e8747086c20f884687031a6c37283a3070212bc05280d7074a1c542b2813716ce2abc08b909c874b1c540528567074a16246d543a58b4e1b0405285670abe12bc2a980d71b560e947dc8b7510ae4efc4f383d9006a1c0c0608b6922863222257c7152a8a02943728565095e48322e6cc6b0e1e31ba257c0a50ace1b946f384af0d8219c47dc83db0dee505401a40a58e2a0292284c21513510296052933c8733083c9c040a5814a08821c2c3190d261baa1a6c5df0b99085619e85cb082e150a052cdcf0dca0e9c2848935014a4dd41db8e830436292443a832f1c5e2112052c9350a12035c0528715069a1b341c286eb10961e7c10a92fe869b0e1437283a70e2a1b343758849109e1e3c425879f1e860e64420834d26924e021ccce5b06f34aec7258a1a869b1ea40608e5b107a0e641a68c4514461a5411784390c290d36181837902920d3210ad3a91505029649a8509070a1b941d380d70b121a349b88137213a1b5c92d91c50d1a3afc22286bf051a085415482ab043a482c9f28ddf20aa00bc2cf80e9014a12648e04935926a0e14372898e926b142437283a701ae0e0449a868d26e252b49d18924926b1afc75f867091df04b40938c2e842b491c4778215047523be8e38601227245bc38288ee8b8308bc5b745098d9a1b9406b893518161bac42580810a121c5454245099502035c49a85090e2a1702422c3b7299e29e479888448b830edc36686e518161bac42587f3074e2ad4510884118f6170464a8b658dee167c58c48418b4e368472e88411d6d2c767128c27297d2a166938ca8935326a4097833d00ba2a12540c5090dca24d4605898f874e035c75f8632926b1c5449a86cd01ae0e14375884b103a20c44468ebb07fa2c74540897308f6263c3868a32963b1b341c286eb1096207444686e5074e3aec1fe8b651b562c7491383631e36111c2268fc096cb15e48e34b1d9b563a941068b1c926b14241db89350d9a1b941d380d7070a1bac425881d111a081ca67832f0d660c3469f8053108a2d9461b80b496cb032c1798f65056124d6284838512692a061068b1f118e2c7249ac0d70dca1b341dc86eb10962074446820729ba1acc31945098e2a1422420c7050b09142606b86cd07021bac425879f103a1b941d38935108222342848a81026e083c54589e116ce046484e4a8181ae1b34375884b103a1e7c5b280c118e1210669c8a208a13035c36683810dd6212c3cf8935107a1fcc40e888d1082083c54589e10a122d9a420c0d70d9a0e04375884b103a3aec1fe85db0dca169c97e879f0606210249ac0d70d9a0e04375884b103a1e7c5b28a810dca0e9c1c08f790d9a1bac425881d0f3e2d941dd888d18e224d42b9820f1b563b0c5b34935926a3adc3384b6596ca2c949d48b6c96cb223457fc20f041a2bfa540c0d70d9a0e04375884b10621fcc40e86e5074e3de42d583bb0bb6223475d820707fa343c72e820f16d22d945408b669cbb) (ReplayFast.packedGroup 6 0x4a0c1b648ef824a2c72467c2db265a0da2463c1551f424af233bc0db01ba19da3c5cb5d0f15218e35392b88fd700c49774745815e10ca20cc41908e50cee32b8684845320ac11440eb81d60cec7bc428b85161d121cbc70d072d0cee386839706751f26202850c86770cec38a8dba8677029402f86e50f920cec3f593031d7620943cc86e50b4e4afc3868715014a0c2c6108863076e2d9458c8335261a4dfc0c0952890c71c3438a8adb14662cbc423c20d05350a7614e82e585ca1a3241ec09f1d150cee37280a500be1c5438692bf241a0cec51547eb87fa10046d584738af211ca3e4c715014a4bfc02f870d18421f9c65b4775880233323b7c5231d5e54ac29046d58236233a1ccc56d1d1d0a9e00d82a686ef0ddc1cc41d78bce075a363c4f110c51a4661e92728a4f48b46d68363009e006c6c186fb0d66013419a86f90d6201442938dd7087e0a2471b8e450dee007425b84991c9a36cc25186d51c2e067c5668273154919a67048e068c9b0eec4a744cd859e13322f1c44b121917160ce898c894f083c5814391880a10046694361880a17da05cc0b90d190b7e38989ee83f3167c69840eba48e0d84075419182aa0b7a075c6e51ba203ac2d580d70dca07c42fe86010822108c2eb85e30d0a437432b84d303f217540c88edb0aa61b1c375884b1b8620c4326930281d703ac1b0c0bb07210a2e029828a81d717142538361014a02ec0758b568b8b1c342e280bb01ae1b1c375884b0f3e1c546108b771456540c55d45c5894e029405d80ea894f02ec1c884a68acb1c3464244a79a8a035c05d86e525fa483425392be8ac31ad4477954a885710ac20b883c820f3a546a88d8707e6041a102c5af003204b46f141d786220812061c2890186075a28fc22f1a51129e08e869125a61baa07cc0f90571087631887270872260a05dc0bb15620872110c6e30d7615341ab8034843b2ad405d8dcf076e0cd4372821d0b8a390479980a5026a042c11084a6843b02ec6e783b7066a3a0c7998561005a00c46e58a83043a041c97a93e10a3d15861458d3e8a3f36849488c530571129e05d83b7066a373c92386bf1e66129c53c8d3f051618041b184a92416535c94886888517341c5a580cb0515129e05280bb076e1afc1d188470a3a4bd4333851e8443154c7ca8a308177491c05d83b90dca02941859409066a04946e781f10bfa47fc7cf94ad1d5230ba05dd2470c02088420d80bb01ae47fc144870d0e2a2b6c519904a844318043868221014a0c2c6e784a7066a3dcca8244a78442373c2b08f730dca129c1fe8aa915961c54998920d261a4c0c63a86691841158637285810e022ef442b925b0edd129e2b08a3919a508863869247072e088428a80a506160e5c1108e4b026204a42ff830b0d5230bc75880cf1eb22932110d247014a107ca0d84170b8a035c11086e309da129c2a98f950aca1fac99b45658856105c41e80cf1d6d129e27680a5083e506c21584170ada06847ca86671d6e20f2110c3fd094e041c37283fd094e13bc36394cf0e0208844b0817b0dd61b942b244a7962a1b1c375884b0f92370c38a8adb094e31d21cbc3971df51596998884b0eea2b6c0d1451f8616147c19a433b8676159434788c68b33167c2cc4ed3a5c244d2766c2e7231d3b2e1cb8a20827b2c4409e8d5e9c67313405bce331bc6015405b4ea9819e3aa275bd4ad1d53031406880d31d9a3aa23c8c7f91d3513ee27d87909d6307fc61780d1047137560488d3f1ba93aa691680729bab025404880c501a23752015c029005617a2753c6c31051396e1b1814b056912ee25d8cb90976396a74dc1f7142138ce6cb9112842b172c0978df90842103c1538032827b04f410a8e330aae0c8c6284e5f872e49f272ec09f08fe3a7a034c7ab103a01a272dc2e91659351e11d8ce5230118264ad83b7065e084c3044aa987e64d62454c8a9155130d62ed820d05ce22a46a38c349c970e9419a42f5845e052417a4d2f9bc634bca02467d8cfa0a5a6b2c88b2a1d329638b8d6490d332944344e2f8cae35fa70fc4052411377e1fe8e26979b139c5e64dc7882e39ea28fc51f0e0503d604d9076816702cc07a876e9a8b1c3438a8d449b871b943868715261a4c0c23f8c749b231ad46c894c315ae182c2cc4d91a5f207942cc4d8f825204c436180330ff2234a6a2ca2b0aca32122a2c5450ba934be02b80b69a471454906476f8ede1a2267fd52d1e9d300627688631cf648aa5e5c5790b4e2ef21e3c3c5078e2f2a5e6c40525ce300226fd32d19fd0d061a084df02c62f321f0c3e11a89303e28e8a48922324440b1827497a71b0c44183328e371c6c3464a4984a229225decb7503d5234e09888d296b72d6c1e583c7181d2d6e5de83c517a502de05b8de28c7318e43138a7095eb2d6c57a4cf5a32e44ec1499056816f02dc06483dc99cf34bc9658d2297831c9c41091dc9193232467391cb08ba474a464d1d519ea4762318c8c90c620f2c5e08c129a5f34cc9538d2e8ce719cc2348fff1fcd35b665787111ad9362e7e891d908a64752683d3f9056132966c58d071a3d2efe3878ca4919b2334a5983c5078e2efa683c3ff0806341a6c5c401080633f26b4c8a504e623e269cc5d31631349e8ed91a1049a45da687c905170933d622391d099cf114422591cc98e31c5c3888cf498d7)) (q (ReplayFast.packedGroup 6 0xe5465341ff87363b2a04dc30b0d861b7412a8261013604a455d8b3111f607fc37d85130d750986185833316162b32124c423082209244c44253883e15842fd41918d7e1ad435785e10dc6266c0c880328493055410c80f3047108663718ab4840b24fc35d4193883e389a0bfc67323f104ae00c802f02aa13e4102876a824b309c2594087810e040e1cb8645090502ce9069303154a342a043cb150616191436183970bd60dcc04386e10166040c408825b077236c42d58125025633844c3817f04a6084c27b944d19aa233c1ee8e5b0a6a0fac0c9823506d20b8c31041938b560f7c492803507aa171c24583f32a223b6ca3385b682ff36c4670812b04b61b84185817f26de0da40ab83df05c64c52081c0b3162a0dcc0818337076e23ec10c8b0b0616212412880f3118e2662081c0b3010e1b8458a830b0c8a0e5c2f5837304ce264437d870116ae040c1038ed90492015402e819309ea170c6cc8ad70aa1064e0c98a77096e2dfc202899f10464cc4986879b07010926370830b0d862ee4414826126dd040e1cb8645162a0dcc2f5830b010e02cc133899116ae1c0462481150492014c02d8f67096e29dc10681930206139c986424986e6021c3708b150bd60c2c059826704560922133c6e106161d9c54484ed1ea615b41cc86fb26fe23ec7b5817f04fa3d441b440b3810e1b8458a8645072e17ac1b980b31022096c6d881250256251c1038213022a13ec69d8a7711de040e13381928167021c3708b1506160dcc0598b0b076e253c11a810310924a841b54103962a02cc1b983b711f6086418580871616253c9cc8233046a19141cb86c30bd618240948d0f127a13ec562952902062dfc13a85b7080225e213ac51d2a0e199c2de894d0a66126a081c41312e6489c245939b27ae1a22059c645072e2c5404386e106161b0c2f5837316ae02cc4c886fb14ee08340c98275189a2cc4081817f00aa489c5bf899f104620944a693310f661e6473f883d145109d61cb8645162a17ac0c98b57041a29dc1b986e10616264411587010df61b0c6248115129e08d4124801900a6016c13a8d910d76138c913826684eb064c53b8d3b096e099e5528b7e84932c541b98c490bd60c2c4c886fb072e19145ab86e10d8625844d7810529864b044a0922d27be09d4133828e8167021c58a830b0bd60dcc059926f11f6253c098817e8167169c322839716ae021c3708b1506161b0c2f583730df608ac0598207065a31346af8b31020605fc6208055096e29dc5bf82490c8228dc1ca8c6c84932234998930d103630d43c08e3f183d02ce18586c31892075c49e8e7a810f2c5432286c3072e0dcc04380b304b636c40958207049229cc33883d301ee149a124c6e3162a0c2c32283970bd60dcc124817f06d249dc121c9410d1102ce1b98b15010e1b8c18586c30bd6090c48689910df61c040598f6b1d360984579928318ad098635a830b0d8614fc2a240b38bd60e5c32282490dc602ca124d539117d090e1b98b15010e0cdc04383990ada3d4c276876706e62c54371830b0bd6090c47d8f6b1d4e05fc13e836926fe3d42121c373162a021c2b687670b4e1b8c18586fb065a4dfc7188d8f03fe0da44a0824281670e5c3228b57041a2c5418583731892372c7cd841d06d201344a08248810f191458a86c3072e17ac1b9808710220ee46d88255022a1a9c539920b14ee02cc5bf419394aa0e5464140b3a41a0f8c4a640878c8a0e5c1528a730c8a0e5c58a811506161b0c1b98087076e23ec109809b0d4e2d949058da11a7629dc5bf8d8d2419021e3228397162a0c2c36185eb06e602cc47d8059189a3dac9bf817f11222cc4353920b14ee376c9d18859092a021a059c5eb072e191458a88bf06e60cb4059825504a2372c3558f9b083a006402d8053244e064a059cb5714ee083419688bf02624dfc0598f731f1640f45bf8261013e22a245fc4bb05ee2c7220ec3970c8a2d5c1068b1506e625840828367258225049168248854b2c5418586450bd60dcc1998b0b189a374415281f308390a9615288bf175d064e5ab8a771166208c3cd8b7f26b2064c906930d266210141c04bafa5420a9615281d506cd2dfe522839518e529ce3148a7296bb0c2c428836894ef32d41ca8a7694e732bc1ca8a7296af2cb41ca89d8963b19bc58e494f8dc2253a58ec659235d2c56322838e96071c444f042558616095458583b70136084c47d4adb85da0b9c58144a7841a129a12ac30b128e09541998acd989a2aee59892831bf60dac06d815a928f0c2c12d8db1025604940bf8b308c8b1b749ab425b861625da12acdcb0137026c5d78e4f1661026e1b5836916fe1912024c04901360a548444243848609264a382491eed090e12a824304b63e424e3c20d041e271a55ac31329b504b609684212a9521de08d887695631ad435c8e3a95532074a154aa5a88e1f22541c6d30c4e3b0c6d38c32905f25247dc4431905e10c42924a4d885a007a4a6c94d192128e61c8943a8eeb17ac17f84050ee926361008d0692f32b1c66c81811855258618589791891253e9b78105166113ee37b84fa840b03cc1ef81e51a6d02ae0558204866f0edc47d8213161606842b685151b4230046298337006a4ab4961441da9be37fc34440af815e1074913490d8dc60edc185832f04262c2c128884917ea) (q (ReplayFast.packedGroup 6 0x1e0c3d3884f0dd61c543498aff06324bf2056c0ad1862075c2d78e29015a30c405286c119be104c70484b7038220520ebc3d3249a1a32056c5af0d8217ac35886b9015a38a405289050466075c771862083af02b42d78e29120a1ac436094bf0186075c9188222855f09cc14b8c4728690a2620f855684eb0f6c01a425b8422215211bc6bf241507fe223872a82bb1d5c95b8539099223c40da40db82ba057c00c892e8077036c01d40c994c61c3c52f403b81920bf2005c3a700761b6400586af07b600d4967861d09a20b848c2940a80170e9c6f2800a801b0034098d13f2346095c7e8400d84b63ec412f912a80170e9c098803b001607fc2ef806b001907fe36c86e90c8500360058323074e00ec36c86c311ea09d400583270d86482c10381ff18d6154c39383410e22338c6788cd30512510c66d400b80160e9c098806a801700ec005808324861df406580cd003608dc9ae861a801700ec00683a7007609d416286d90d860abc6a787f91202002a157c01f055d0b1636c86011df2353c11b82e11a550abe01d800d055d002e15293bf0ba2002c14f8d6a855f08140988335076e0aba098c3a71bca04c212dc25904ca3dfa098d2f5065600ec1d381310052005c01380d1026a08dc399851b058a01ca098c32906560c941d3803b0db209d412d82e31d2e04c46b242e3981e0b8c97a801e84b70cac12d93fa85c70814361920b181e29e42a992f505c61a2c336823700e50b8e53c86d90e9a187439383db14f21b0c635937105160d0466492a506a633d4388828884eb0e9c399803a84ab037c73c420598e2173201dc03b0d661bec61283db07aa08742de403b84ea00ec10293bf10ae174c58c936d29c9081612a8327074e081436182e3061e110c17a9458861f482c21642e384aa0cac85184611bd61c9c1ed8336852711a42288fc884ab0cb4102829307720e9ca1e8eff149a0952149c2e304aa00ec1db8343040a23445264255807609541db8293066a0d0c187815d07b61c9c58c85d3066d0d0e1b1808305e60ae21a0cbd1142e303462f8aad118a318a19bc87d02e305c4a5c429384aa1b0c338832d04a209545b284ff074e0edc53c8325040a1b0c14986ed14210a4e196820525ea2924149432d84aa0bd62d38b1885c700ec157d36d0d1905c64b1817102ce3d5a12ac3a71bca00ec404937904a90a266718391198d09569b68072848b16bc6fc403b84ea00ea115c99d02ce05c47b1403b840a08ac171803b283609141448254854b0064476425587b633fc12a8d8a851301ac1d34245a83608ee607846a845700ec102823b085a08ac02e864a8457506c6a7822a847708141d3823b0fb601aa11dc3a700d6081401d941b06522054415822b8cde208411d8244807708141158289054a00ec0ffd0a3003d00ee19187db074e1bb46f5803b146a23448518ce50d86174c9df82af26a207fa01dd0a319ca0bdc6268a3515461c9c1ed800b11d6538c1a18ac3033e046401d8ccc854b3bfc15242e38c8e18d43208d5c854b08ac152885704790a9669c82f700e50a261d3857b045708ac1d38289214611841528ce50e4e0f6c42b92211a4e31c4a5242a59dfa1492144c2891dfe0a4e230855505250a264a284ae84570cac194828904550a4e1ed872723b644f412f8fce85132344629885724420ae2115c32b074e08ac6cf82678d564622115c2f725ea372c13342058c6608ac102828904b62b0459d4289874e08ac6bc821b167508ae11582759bca0e9a115c2050456096c560820504560e9c37686c30af609d4193821f0646482c4b6427585ee506c6a78267847601ca12dc6c30652482c49a425581c609e408c88cc845708ac102941b074e01ac2aa846b07b619bc5e0422b865635e41d34205845608147c18b3b003e2084337820505ee180467283db0e4e477c8be824d23490926482852484570cac3004205971e086c6aa41ff86822f9c55e8cbf19860bd4660412b80c2019c7df41038d562ac205dd165099245b2029c10300a5021ea5680951246269c47c88a500b20f1476640599ad22652029c373162a081402980870d5e09d413080591d4653641524059962a081404386b10dc60dcc18586af2a8e09d437d88fb00b24984130922f05ee15dc25d805f07a5021e0298205162a021c2ef873b0bf9014e1b98b15040a021c02986af0df623ec10b80bb049217ea05dc08706e62c54130820503fe014c18586e304561bec47d8059245e02ec6cd82170df204ac0f889991b8e15b446941918e1619fa05dc2f70cde14d42bb86ef01760f9438f83d4817728cc593865d25e1014e1b98b15010e098410286e30176014c8ff8f9b16b902ee0ff805904a9014e1b98b15040a021c13082f703fe1b0c47d825b01761c041338b5709760b8c2628dcb049217fc14486590cde0644899919300a60a4c82842e38dc61804095842908563cfa133c373040a1b8c9304255842e064439d41ff86161b0c1998331042e087c37d81910fa5021e10286e3010e0dcc93081fe840b2c541b9825504ce09d41308ea3040a265c152c8512aa1081612a86e104ea177c58a830b0d86099c9238ea3042e3e5c1b988832542081213ac087162a50e40ff426786e6095437092611ba1095658a837304aa191413093751ba109861db821b11f5095658a808706e6026c0ffc1ff14da) (ReplayFast.packedGroup 6 0x564013886b126d09060b692af2086010c8b1824107ea0674841803f043214ac0ea8eb5062245bc8b284511766459c613827b00a20972209c2d709a20eaa1fac1d508ca07aa18bcf93006e016c2958e6307ea0fdc1f982bd22ce4594422895524950906021916300b608640b690431cc645bc002805f062e00c41fa83f707e60af48b391650482492ca0984a108a238143c5841319890c5e02d92af062d0fbe234916e84830414215416da2de119402191631026528a027c0e911e6028a021c4650086111422f80831f25010e8218e611cc6010c027816d019e0344437416d89823e4c252816d051a29943a18771059505b6957916109823e4c03084a501d20224232936d033a20d439c87430f7e1dc426e867905f205b415d82d105ae1f044ae914d22e207340e4916d07de43248809167021a164a027c4950087410c26480170032013c88f916f0bda09048b284a500860fb467d84090c0e1f1c61f92b722da01ec29c852b09e7386c86444e38ec605e2260c4c1097e45c461f916c899311949164407894a101a16ec49d01d50286044828505ba0a348b880a1059e4c8a25dc4a5289620d2257d2b700f6459224dc5d122d512567c9895f22b5122e382916a890714ac03d44818a565462232c0fb22b603dc4af8f9288c319ec8b7443788ca45ba20dc86d220110566f88def0e0509a61348e1284df070c13789e488231b6436f858086df4efc42b8cf30756044a18bc99b06dd0956357928904aa10542fe85fb0836104418b89ab0d1a15dc33283d30d0651fc22885bc88231bec208807f0fbe032c24082b488231bdc35786a707a63e8c9c385bd0cca134422886850c2e20843774255816239a420880df0d7e0eec27e82551d261204907441187761afc2a48b3484a74b6c93c41f184a607c21d8c7b30cd505de0bb8e7e871b014c190437b80a627f41be8a1c82e717540b9838d08220dec3998daf07620dcc91243b18e4e16ac2cf843718c631bc5568c67181a2f440c083bd1c1a0ec221bc5ab086e1c4456444378b3e1c445f48cdb19d60e4c616437b86f610441c68cf6882311dc9cc85d50e0205cc77f937f066a1ab49b094ce871b111477f846a86f717542d5939701d60dec6d5939908ed0dee222849a82e70e341bd817308c2104437285d50b56230c47281370752426a208c173118635121c6c5d508c216ac9cb8173093603aa1bdc8c30baa16ac230837b151a232c5bc437b99ba2afc08b8a2e82e7122c208820708c217542cf85ab11864e5c0b985eb10d20dec21b8acf1a0233f4273811d0a1a1fec3d3838d064110de1bd88c3272e11840b985eb10d2104410385d50b56255c21b84830f921a5455b85f48907120c41287a706420c7c029830317e1120e5c68d2c886f1fdc3fd87830f4e10da1bdc1730822081c2ea859f11864e5c5d08b8317220dec2738aa514b905ce208846102e6126c5be437b918617542d5895682e7230c208820708c217542cf85ab272e120c4ab841108c2230c25793971186175423084bb0822081c2d58495198a2b1c09b837b06421e943bc81a7013209140b94495a72e230c2ea859f08c212ec264841107fe12543fd92670ac62912264cd171a020ffc66c44bb882211842ea859f0b56230c25d8d1715d6336408e84950ff6143c2b18a668977230c20884610baa16ac4ab84950ff627d4257ccd10937428c2354495840e1e9c190831f00a60c0ca48448390d22bbc6a58d1f09ce047428687fb0f4e0c8418f805306062ffa208d397118617542d584610906122c1c783a90821122ea509258890735e49cb88c308c217542cf85ab0cae1a3430085fd07fa1f7c2eb92d908d634ec5be8cc5158e334466c8cef023a2e2c28644618d1a03ec79044438b2a124a215c51d282510a6214842b0cc243e2215c44b08a243b2214d0f321e2117487444238afe11da07ac9110093012407a441d811a214a208c137085a03ac434895721290f961f2953d041e2c121f2d53d16890f8e1f2801d07c600bc018841d08224a4220ec01d07c610742bb872309d110761f2801d07c600bc018953f006a104661389a887cb00741f183db0e4e0f521f1c9ab00fe033494389e286f7014c1bd93f687bf014c6e943998f3e1fcc1cc43dd8dba46221e8c39d00150ef61e583488737335c630439986361a649d5439184e6216c9c5436b8db250e41b543818dc250da1b5c00b24c10d4e22982c486831c44671433794963e14233844f1f010cb64ee837d13c10c960dc83bc85eb12f427042e3873e1b741d442c590ea01e2122c6851dae13442fd81870d1a17f49b886bf18d60aa492d423387720edc9b641d780ce023c261930e8383014c72f94b4816f1acc37d83348157035c05286e1015502b62d78d5128c234d42798d2e8157070405685af0bd61b9405583b9299e075c6268d5f016d075e37281c101560ee405294cf0616172c2d786c1042609144ad890528c21c1494640ab83ae070405280530dca0ea41dd86c10ce231ac358858501560f4492141d783ae1b9405280530bd6088c1d49138838306e40e041d78e2a2bfa0e0c12f0dca02941d486c100a616bc75f8702815b1b0405686f709de217461880a50382337c209848f12e502b605681c18d6a175c35786b7186239b477b8749059a0ff44f68553014a014c36085eb0dca20a458885ef104a))))) (q (q (q (ReplayFast.packedGroup 6 0x13c7c9810b22ce12841f781ba8217013c7c9800f22d203a401b9083007e0264016800722ca21141a981bb0e5e12743ab85d122da06d48648e1b27e204442cc93e0809f1c14007d16922c6003c2239164801f45a48b188350e7a1d54985802d006e420c01f800f0a06042c08f9165106a1cf43e5930b0e7212940448067009e0fb403d835b08121c6436982090c460c1c6d1410b806e420c07f8101219244049f8848322c9003e41a873d0eaa03a401f8407001e0482082d16901d200dc841803f005a04148b5810b22c6116c2828835080e1cf40078b0e8217041401b9083007e45a48b284bd22d619e401684651256204c7c9404f897a013a082d1650cf245a401b9083007e12f40829163009f1294223804e820b0414232846f0109041633c916901d200b47c988451eaa1cdc3b882f522c903967308e6308ca12a46fe8b3f0182344a003c3f30a56025c016846501120394222846f22ca3e4c095916922de03b47aa84bd000e1cbc3f692b7087a1104007860702161344864854122da04ec1d540e5a2d203940828f9281cb03a40729165097a00dc841803f07e614ac016873500f21db439787310e6e4adc99a8771087a003c08590c90a8245b409a91010396067c0c180a30b0612749f041358a560fcc8b280e501d200b401b9083007e01e439b8771097a1cbc95b843d001e042c86481db0a8245b40338089012e119409a84d101c204ee31b82bb12ba458209ad165097a14ac0168037210600fc07480790e5e4adc220860722dd042e0168735247e12f404b80372106119478f8bab036a44048b0916d0522110c41d82d5093a45c4248915a820b119404240e5a2ca113c2458844814303fc29c85bf0369018e779940f102d01362e8916c806f45940269163030a45ac01b802d0892018c28085a70a42042c05090c90a66549c40092b70eae0574a8c8f1f22da106c8b340a180c6169c02681850a42042c28a850122c60fb48b58449005a0a840504063806e119473180e500c6410c9ef813521920414468813a826b11940c2916b009a458c2248533026a50c41cd4135830a45ac299813f00c6410c0269163005a153c2e185c9036244040b3916881cb119401b8b4b2086018e8b4818522d601348b18449006e119425e815b01d2039426d8f930fda1f3c985951b219101368b49165030a45ac01b802d08ca113c02687ed260205648b3806320863d5409a406389522d2a026d16500c605b40c2916b089e12f40268f9301da136c24e847729f505b601b825082b306148b5844f261605b4a8c4063a2ca06148b5844f097a00dc232815907e61b1c8b38b3f208603a425084db0fda018c985848082b30714031c50122ca06148b5844f097a00b40ac839b0ad21bd420f880122de4adc0318440838b145c2809165030a45ac22784bd005a14ac2b488010f8a4adc3f6951922ce3c5c2e184cf09261cfc24e904301d2136a0d4c46122e1061623287ef1f2645940d49169108a12f407680e522c614740c2849d09b6001c3f6418581ca458c0768037005a119459f94fb20860fcc7aa91670e6e12840c241a9a2ca45a42bc8037026e094422284650fde3e4c25e80ed01ca458c02d916f000e1fb426d84e11602127433c867b22b610d48b882d7070e0be2072c037005a056c01e8a05059500de01b81b7208500de9bf8f93006e07148b1819d005a06a488080e521924d9ca838d9922d20c5c42281bb093a128424c916681cb3e4c8b480e522dd00460e3802d0eae01943e0874f00220aec1e4833907b24582072c1c7006e0394016846903763d5424e84a10e5e1cdc8b380650ee254bc2c18187134612e45439170838b0714072937f1f2507160ce8465038a54048b49165088a12f425d41c5833a00b47c988e922d106ee7aa80e511bd06e66458629191105d626980e082db14ac0ac404d809a1322003d16f1f2600b498593011eaa01e4821800711ba09743ec860705ae4e6a0b3c65b00f5056e232849d094a2d2c82141598a6214cc8b68d09219104d63f78f928143182c8b6406394b22982016d16900c611940f5802d06c645940ea90c903b245b429c8063005a398c7c9884502ea058c8418c5325ba234409b85790ada0e6a031c02d037a06fc7308e630e05010e02584c8805b410c03181d3220207648b6916502b6211401690c90a7202848b3804322c63e4c0ba81632106147402d80dd1cc2398c0ac813504a2042c14f415b8086458c23288128143128454b4063805a43240b690430142056c8b5817502ce3e4c84192f522de1114031948922c1018e8b28533000a130403180e9011207340dc916d187e45c430381c52616132a0dcd16501d202240dc875f22ce128468641b9a2e2181c33d84cc82b7010c8b1802d219211947308e630e0a3e4c0b1908303d605660dc81bb0e0502869578366805b05b401682411f26056442291652a0e420c82193f12202067c0ea815b004e130401f815f08ca45bc02f80a122ce104c303861b1b3633a2120c1d502b600642644159888a459401695072106410c9f89101033e05b40ea815b004e130401f815f08ca45bc02f80a122ce104c303861b0dea35b2050c4a1162618bc027402da0860754120816d02b2009c26080e922ca019c0ea82ef210600fc5739101033e056407e802d062245840e4897d229a0b44050431183aa) (ReplayFast.packedGroup 6 0x1fc43fe853d02d2050ca708f2b155e3f8c7b680e904c625f47d989811f4d013e1b986f51dfd01365018375144501160298429119205944c189850c4e0112025c3db04f22322022d0b92162111c38290aa80871c445da403f845e000201ecb0313e500e6029832c806f16c41dd80b104de2202016d3ed0659007654293a4802716a42d580ea80230ee45fb400f8a3e2fca004c0cb05ae20b2003c0c127c900060008011033a002482181bd037e06ac2228845262e490a000c011033a002482191690002001c0768012800f001c8b3800f22ca54649c18737002206740049043000200dc841802d29ea004e0538f9280230fd4000400f801e14ac000803708ca386c0138111021e0dba007c52b0002001c8b38037210600b40ce800f1f2600e4008804f27e244042e8916d22d221140e5858701da529a008d16b0a5600040ea80371cc2398c008815f0206417ca308a30802311dc007c52b02fa00068b290c90022003c00080372106432407f800722ce45941f884c300ce023c00e951900261d6472493351eba12142c1803d22da161c8808043033a06ac821803f0146039c054871d22b60a340f6827127ce4532021c1d3088a0a1c0ca403da2ca001c8b390c900020074a8c85d122d2113c8b54013800e459c8b290c900020074a8c844507e2130c0078037210603fc033808f005a11940a781b51e3e2eac19c916d2202458403e911f008a004c24287e10e4207bc5d8914c80271194049883b000e004a00ec037210603fc003916707e2130c01684650fa21f54724923f090a053c0da8f1f17560ce48b6910122c2024c41d801397623a22007d0c922ca001c8b38037210600b47c98039002621140079518802743248b280118a7245b4299849a800343240009168801f1f549c1923f0e6e02f46be4001893a00dc84180ff000e459c8b283f100ce023c01684650942127c821916300ae3c946fe8151033a44040e3800f01da03bc7c9915b0e0a0a8c155916b229a447c299800103de004a007c1c7006e420c07f9165000e459c007875925e64b140eb81890576161c8b681d91262134c8b882c30592456c151914c801f071c01b908301fe001c8b391650986019c047802d1afa06d4299916d22d607643828f93108a00e403c80110e5d001e8b49165005a001c8b180431f2600f439b87710e5e4adc98080ed00c2012c00e9043001e0d6c02a90c91c364fc40ea80192202022c03181cb0099018e25e800722c6025c232930f057603842689171083a197c161914d03fe456c24e8dec80ab003c025804f005a001c8b180431f2600f43978757036a0132027c037210603f407f84f28097001c8b1802d00961cbc01e80431f25012e2958007095e458a021c01d0086410a00ec00722c60074295916522d203a4252807b097a111c90e401d806e420c042800f27e243242e8916d006e420c07f800722c600b48b49165088e12f40da85390ec24e0c41f4007801e00dc841802d003a410c003916522d20024074819f22021c147c98845058a1cbc9f890c902ba013200ec00f00ae119425480b51bfa0fcc73185ab13be5562007c04f2086003c025801d22da45ac01b908308ca45942988055016a1274254916922c601ec688951480ab00748b6916b22ca14c405d8037210602848808101009e410c016819d00c6458c07284a90b76160c8b789a30c0e186c52d400f803a45b423d800f22d1007600e804f20860154058846503b207aa02ac0372106013c821801d0952458c8b4849d0142440408084651cc2398c49c8037210645ac282804708b600b402580551f26447c01e87310eb61d4c205820f02450076032801d27fd01969ec916307f2133c01b908301424404080804f208645ac01684651cc2398c05a819d102e1d4403281bf1b8237d41fd85830312071c0e490c922c20d7c0b040a1814245b42ca81df01e2067495440f1a2d245ac0279043014245b426785950e7e458c01b9083005a03c486480ff102e1d4495b951b22c903c6050916d0b2a3d32050c04f208606ac027904308f645a400785b301e212ac2ea400f9f2603b40074085a202067c004404fa2d645948b4844f22ca45ac01b908322d200240ce819f2202013c8648037210600b4042916d0b2a1e82042c533097a073c0ae80a110021c342b5404f83a6545c08681af0ba9003e8b59167006e420c7c98039005a45a423384bf00f224ac39792b7010a013c0074085a2ce13440d4404fa2d645a47c98467097e00b401b9083007201e439b877109b612740c385831f2645ac8b48467006e420c016803900f21cbc40784bf12564594298870f0b71003e8b18ef322c9002608588dd021621140858085051a3e4c007811f00ba00dc841804f0202440404980ff2192002407e810522d203a401f802d08ca06ec7aa849d09424c048b383f3184e110c0fa916d229a12fc20982fb22e245840e8841c823f003c5848105023e02167c9802d108a1f72027c00f020a45a401b9083007e00b4027916b010a0fcc21b810b1f2606ec7aa87dd093a1cc43a981210a02047c02e8477085d047e146809908ca3bd453e89e682172c240074085809e45ac0079169006e420c01f802d08ca459c250810b1f26047c2228084823f00dc841803f22d2459c25080e901461d0c3b8818c8217119c0dd404fa2d200dc841803f005a)) (q (ReplayFast.packedGroup 6 0x65c79441ab8dee06ac1f9827c8357161494b8034800f169c003856d0df21314357928504aa1bdc0c7805309da1b0429093e10353088492185848267006409941958bd23a6c00d898c832315c43719258831f1acc07cc0c11b4101fe4d580f900fd063620783a081e7129c5a140618ae624ca00cc1550dc6121c2b9802f0032027449940198032490c27c8155062600bc37180530d7e063407982190b0a018440f418d82aa1b8c0c68b61090d06361ce818980ca3742049c0050122025404983ad1d02226a0c3c9e9041a10fa0bac1d902e906160f98e3483073b94158417d826e09fc5a48df704aa484a0bcc6291ced05ce2b1817882df512453a416d823200f20b4c20f25f9059e3888c8a82cb0c6c52e40ff873a4d8407f416381ee2ef201fc383007d0586117814682bf0e749b085750015057602e88288007024c04a80911eb252b4001415b941a1c4450a415980de3b520a8c5d906ee083c3148e64828f18a4173820d04d1050e6a38000805b21f4016834f13a2050c4eb8627087217ac18a820f0446451a0a1c02d00720c5443e86d92312273c20189c70c82391c4e4402d862a00b435e85eb062a051c2d3857b02a2050c338864d0d6214849e2941b0fd6083c26a41438b4e17ac0a8857b062a050a0a8c57b1731051e35e85eb062a051c1dd86710a9216ac0a880b11c4a0a946f08de282a317ac43e8c55085a3bfc2db4147828e21f20a7c7111181051e320820f028e0c147428a51041e100c7234147941e26b4201811d028b083c1908bc707621e920a1c2670edd01ae08a806a827f0d3c1e8413d820239d204dc39d013500862bc802082771bdc12941358b5e0852095c5e71cad048e01482a68243014c9f4411fa6e64b1c37b949f003248bc1ea802f1846037c06681d3006a4c4437789f10321043e18588d880430edc010410d8dc233e2085c6f7027904162b1888e8207017413b4101873a51c407fc34f001503c61ed80f081fb1d2c4f6800b0a1103c637b83e3296d03b61a08c6481cb428c1a140e1a6f23e72023c2110bb60c14139937b255651143d1879d008e066c3ca87b11fda0a5c32786531072039c0cf84a3059e131c0e4932481bb0c14108937b0f461e743ca87b1110e1c1ca3240c9a1ae3edc0b19090817b26aca0d84b68177083c17385f10f0902e61078aa8816b425c28540a986f22a2a051c57d074e2c32050c2e30de9021667692e512cd01ee9818d0b08fe4c32038c5dd199d019603286bf00e2174c346937100f6496c15487032542091401a407b80e24dc434685d300ca496c154825527c901c603286bf00f2173c4a4868d012e01c438182a9295901e60b9868480cb1a1434685fd248e1abc16b86bf0cee21ba031cb1716a20f1459640618d7e399a02ac711009f2b645a3820b175101361d48368809704645e64045a6ca50640c7403980a60dcc0268397007228241a786f5244a313c93086d9141627f44fc855313f61aac35486c5140610e4022925724a61c3c2d985b50fee281c4ff878d0f1e012c50086270bb211b412786148097167c2cb8d7b091a4372022c3fd080617ec5004039872e013402283730072270c1a786f5189e498436c89c5136e26c44da89bd009626ec54189be8097013402283970072270c1b992610096018436c89c50e1e3dcc4e0404b809a011401c8373072e270c37a89b124c21b644de834f136e10e436286a90d56313c4da92250aa627144d993fd07fe1fdc92b87830b6616d44b389b900aa26ea01cc04d06e6013c0e0834f0dea489462792610db2154c35586a90d8a00e45168a43148e28f451d804b00c60ff42fd4063809a28b421c8a3b24ae16cc2da8055147d012e5208627028d00e60e0837324c21a9c36c8c4f0dea0134022805300c62344030804b026e0f6c13c803906ea0de450b8a210c4e428201cc04d0071012e02589ea80c707041b992610db201340228f73144d013e0e0804f093a01341b986f5189e0184216806310fa0dcc37a868d0efa007a031c04f00c20dcc93086d9189e1bd41a7804d093a0f7c064842d00c629c45358a53087218e48f34063893a135c4968c550c7247b2030c373009a262c016404f893a0e5c0268373009e27641a786f5244a313c93086d913b627444e68553139e1aac35486c513ae4ff421c83ff0fee495c3c185b30b6a259c4e989d500ab167c6bd8596809f027c027871103821274026804500a60dcc1a786f524c21b641bd8a231ba6289c21c863501724172027c37d00a63952026c04d069e0702026c04506e6070437a8c4f24c21b64362838300a60f7c1ca8bd717aa2a745f28bdd009a39fc3fb878f18662f7a026c63517b9012e029804c805b014c0164045808a013c0e04045809607041b992610db21aa402a80dd00a60d3c0af92250dea033406f83df00c21c14022406180a60dcc11e88dc809707041b992610d4e037435e80df10dd0116029801f009601f4a8085ff00890156029886a809f014c1ed8373009e1bd41a780531bd6015413c80611ba501561b9804f24c2489437a8c4f08220d3c029805517022bd431889830e4e10e40b781451e8901561b9834f0dea313c912855324c2104402781e703d217440ce86c5022a06dc54d83df00a605fc0308055130501866c5829323a611647e64055803e0ff4aa980530c62233427284390a16) (q (ReplayFast.packedGroup 6 0x336c2018641020e2bb466d8a6900ee043c216914121463f7a087c5b1246202f41e94023a8da040401183fd0d1a15fca1c8bf90e6611e46a9937902964e12011c0bf1a7a15fc3998d530bb218a453480230be5041e08084030c82041ca1185530806499453441078c821ccc6d78d5317f21764117837d0be620943c4942f04d504065d1930d0202041c66d84030c824eb40a24107841e02fc69e86d514d10406029837517f1033ea368c9e809b36d41958818804300842d98fb8804306042c1804d076e033c08093b500421fbc1f58da0820306041db8e2d1b41033e06280cf0b9607aa02cc3a30512040442e84b5114a224c4ba894300b2166a080c41f020204a40c984f112261802080c41f0202085c10f8579049104061d2837e811f19f41c8408da6f62a4471f408b9c4a52fc1808684811318a49974037822a00da03ec6a70d5e0f4c7a380d70c3219643774015802a1c5400a870d124d00560469029123a04ec0468015120615ec03e889d00ca1ccc4878915031a4bb47094015811a0404045808910ce04640d287730eee1fd400a813b011e49745e1890b1cfe152c483408d80fa0654044808d05ce0a6408087970ef23652080c01511121c4444a407d820e0054045808f011204044bd889500fa2564273858e80fb04ec0808015112a041c4bd818f0116023c04485a700fa25a4275858e8203055c045808f020220dc3de810f17861644388813b002a063c48181ab120d043e08387111215040609d81070116023c0468101021e194432a8191122a019439989710af62f0c4a9410f8116023c4b78bc30b2216344a889650b66043a0c8c08b011e02345e7865512d624545e186d90321040609d80150116023c044808d101a1dec0cc81a9179e195448a86d91cea06948c4810113d1066640687bb00ca066448c871713250666032808f011a19440cc41ab8b4e01f20abc0150e222222083c107035623f2083c1ab002a22540d58927027600540c781af0af6361408a8157117a234408341578116055c3a0805311a906be0d5813b002a25642a58969035e1ed43fa8e7f110906be09d81ab124e022c8db8f75117a50e446a41ab827600540c7808b01121c44444859f1632235c45591b70f721de460d8903279236120d4c71112310666045808d11ee0ecc48e4191a312252a00ac0150277248438889a4802b00541dd94b1011e022404686f71c3206446db813b1b8906469b98e18802b022404680151c324ddc9b98db6802b37940c894710afe52c448a85ab0d7a022c044808d0baa2dd40f48803035a40cc00a8283207240c43079034832f15fc4a48078832306a40c888ab115e225c0448197116a1ccc48a85d90c4e29fa0cbc0650e2e22e20c8c1a9032252c20cac711114d06460cc8039011602340ca8197113e064447141978b560c94a204195832e00e40ca81b1035606bc473855d11b506c6045808f114222648db81570f7204543de8d851146164445341af83561ccc46d88e70116022448a843920b606cc88a41ab811602340c841a98af606640ca88b0833306644558711117906660cb80390236055c46b871111f9065e044808d10ce217c43291b70f6e066c7f682eb10f2019443f4195811602344818871113e238c1c5819184164aaa09dd2fb0275063e8f28e18831b0224046884682af310c8db4155a7322672099c2330d19009e013802f0c123132051c12f0772028c056412d80be014c37583850d1e399207ccde91bba1a046f9407f8b4e01fc06080070ada2d8c28a8e7327c209d49f2407f8a2a15b407c8e73272e066403f410f8ece15b40038ee881f31d9c0158515278e01fe00380c104ea368203ec0c1102a00ac9f281e2805700ac07c404d8c920534026821309da2e12026c0c1009a001c2b78861074d01362b7810f065d00ae00388430dee1be478193e104e9001e27686e3031e0644015804d108615bc28a840f000e1abc37b8f61093200d403f86e3250601f4378836c80fb0174371805300f901fe02e86e300a6394403ec155245e06aa003c02b0d82063c003804d0a2a1b8c27681f70ade1e447288155110603143f48476809b1b0427686e3031e001c015804d032201843c8851480c31b4485183d2809b169c02686c10dc600ac27681f7000e4ee458c8226809b014c015818f000e0134851858500622ca43b3404d89da1be49dc86af00a61b0428a804d281615b40d4404d8dee1abc3718053019a01f42c2861d06aa0d64373402b800e063c37184ed0d8206340268029012200ac6c186ba809b063403f81331e32103c276812d00c2049c32481910dc6014c3608033009a380c0fe83a91e5a1612026c07f026619240c8818f0dc63dec03f81331e3219240c8818f02ae1b8c1d4804d25824ab44098ef4831b01fc0998f19081e13b40968061024e06340958032831b12c4099c07f00c215bc421818f018213b42d385211d5e103c09988fb032a38c40c681970bce37520cac6e301821bdc1458d0727c20a0401a81e506ae15420c6c843000e063c37180c109da1b040ca8e3080c315bc4218007031e1b8c06084ed0d82513c0c683a11f1a518437c842100c20adc6ec819480ff1d9c03f85150dc613b428e854c832f13b43608e310d361d2400c407f81820adc0c786e300a613b4360815502ae145428e805b00fe06ac3fc80330402) (ReplayFast.packedGroup 6 0x1c0d080ab0ada1d9c7a9851501c22cbc95f92a9003201040c0888b16ee38ac15e40358e2a017c3868dcf00ca32a437280350dc601943618003061615cca428b991e1a4c7c7be4041842204b2013cc93004e28aa01ad2fd041e04b2017c7150785009e365855f0dd5005600a8046803b00542f14011969e0ba41768b2e8007000ca1c8de680073bfc00f800328360044370801d004e0d6477c40278bbe1b8418586c300a616146df87f90222009c1998db1029a244a013c30b0d861fe413080530a2e2a042a18f59295a024a00ec0110dc2506c18586c300a604ac01785850ff2007400281a9006a2f4c01388f4805f00441c0812b0dc2000c185835904061abc1fb802f0082021a017c011005e1b0c185800306b2018410186b50d5e0fdc04e86e102ba01d2030c0110702374200ed1bd1f8a115c8e3809d06662e5ca284011802250e46e840118022506c361943900ca1b441e9801d077204bc187401da836019411d401180ca50e4a0d800306161b0c36883d3034a0d743fc801d274a10cc216833500220edc7b9401d800606941ae943906161d9ca0d86d107a61b0c3fc93f100c20ee458885af1b2e0072030d41b08d6506c36883d30a322c647b995211c35010602e8327003900d636187f91cf636f2001c003034a0e74a0d830b0d8601cc370812b006a0f4c3fc8087012e0cd41dc80612aba0a0c031880b0081018ea0d8003006a0c2c0d2839d00e61b8409583d3010e1b0c3fc809700fa0bda020c28f01a2032403b95531ec63f4479a8f4f1f5a073403182c70082039c11582dd04621744557817e81a3056c4e589db078a04c204bc05b1a0a2c440a68e7a810f1b0c3fc83b722be556c6de82b71cf500d600280730dc2000c0d2839d06161b0c04383b916220044aad8d0519c20fcc3fc820325a200d2043c08700e6000ca0d92470475021e0d2839d00e6000c92388b700fb0c2c03ac133066901ce03e8003005e01d428e80b70a220694361953500060c2c01780750a3a0cd4a0d823300e501f6001830b005e01d428e83351622506c1198857047201ca03ac02f000606941ce941b0616353c2c086e303320f4c03e8371047201d419a83b910ad01f61858075066a4b041dc884c80eb0e742c086e306161b0c1948dbd046e3cfa030d2c1109900bea0d846a8007506c23581a5073a000c37183270b0214644314003834a0e74a0d830b0d86000c01785f9043601d41aa80610d7649dc121807c80c300bc03a8f5928360694001839d00c213640d54075a8360694001839d005e01842fc830b06e237ec06880df2aa206ba030c2170bf20174185841700c20dc46fd80d101be241431e4061842e0cac1ce830b0d863d641aa8af9120a044c35d91e503e201f2017c003034a0e7419386c30616018447a805d0ff22a12001c05d28360c2c3618003005e0a941b281031f4500be00181a5064e0174195941b2aa60c2c0178087051a084c06a807504f63c741f99521022610c424e8b7b012e557469c849718460f5423e8665265a12e4268818b276e03a496f409785b6284c15a408780ba04ac1124075834a0c9c001802f00ba0cac18586c30426021ca908883111600d41aa92c100ea18dc310408786160354334808706aa205435781dd0c41021e01a8814805f017401480971eb21c241128035186d000e0d2832b073a0c2c2fc82170436080c30b8355005e3d7c21289a3006a054c1a68c51021a021c2ad8002805f17e410182350c2e00bc06980650ce900be0d285f904060d5430b821706161b0c0178883020600d2017c1a50bf2080c1aa802f036200d42688c22836317e40d2839d283606be39d81ab8b0211aa0d4c6c30ff20ccc4bb805b1cf626bc01985df05490696a0d80531275066602f86351ad9065600881ea832730e465d41918e22033a0c7d1a70efa3fa20c1c5632839055e01c831c828f1e0c04441078196033449240239776356c01180cf010b46241718c4e8047327c0118cdb1a32041c0428d4c81c32eec6ad86dd00464d8466d40cf9776356ca1c80cf177604f46ad40cf819e2d041db80e1020307ec672818281c32fe46a9822f193e312c1ed83c10e2e35648bd86290201033e5fc80e1193e2eec6ad80cf027a354c1178147020301946a640e1870629a206ac95b1209008e984803901c2008c09e8ba314d2040406a8d1902360d3c69e84e5248e081c75183fd0169035606a80e08047353464f80e10db2008c8c48d1881c350bc067818f1682055c6a68d530c6a1114534819117f20e0c11780b917460edc07280e0817308bc31a80b9041e1da20c8c1571a9a50e45d1820f28722e8c0ab8d4d1aa618d40c887a30f0622346ab419180a64dec625418f82ae35346a98635041a384c412878914d2063c5fc805304da0b9c64f418f87063b520c6c03904d9055e5348077088a3e0c1a78d530c6a439469e413b82360e62080ca690ace15746ad834f1a790216032946c8047041c9868023040e51b4106810116820edc3798cdb080614042f5813b1a060d3c69e836b010a354a09dc8d107b61acc1eb83e31e6610cc7624107a61a02fc09d810707fa1014681857f0a5104ee986862928e5041e98680bf1a7a139409d85070fee1e0c08390c31aa504ee98680bf1a7a15645344107817e34f427287330aa64ebc6ab4023a61a14042f581010046)))) (q (q (ReplayFast.packedGroup 6 0x2a3c5aa8149012a15ec206809100ca1ccc5cd8b9d0c4e43ea04ac039171217140bb4091802e2e7c00b834f172a2d540a4855d24b230a436c862d173901be01c8b890b8a05ca014c11702362b42012c641105e012a00ec20f02ad005e014809128e200940678017012a00740488029007206445ec8c97284e08bc0bc806f08450256a1c8090803b007404880290afe1a341798f2081232eec0c88c9c805300a49864063807208349954029804a033c00b80cf00c600a4048804b03222acc0238105193102460258025019e190400b40298af6026a012c065003b033c0c89468802f1c4464a400980524dfc00e80170122002437e86bf0dfe1af4343939d2a723bbc70782f10829007636184630122002434386bf0d7a02ac37e86ff00521b0c360937f06c6118c04880090d0e005c35f86a10d3a1af4990861927e20f8406d9399038603e41ac8e3d0572061a00bc09100121a1c00e8009002e025401486bf0d421bfc361846f004a547405a8222804b00a42378091004a029c78a402581220092053c02900123a847808681014e39647708f0100123a8437e86ff096e0ae46e684a5052a2cda00bc091005201bc35f86bd13564e743158eef2146005a00ec01d0012025674e8f0b00524e6412c8e52803b174400e809100121a2435f86bd1dde4e74a9c401d81220afc9ce801d1e1e382c7838f0b0a721814030401d80520afc68e846f08c6025404880091d82380475c8eb31d7a3aac74682c3039e03bc00e40b583ea396a048c091012b1af4aaa409188c63acc048804b1d7a114475640919d7a00247468eb3012200a435f86bd0d0602542378eab273238f42f680d71ac502560048e8d000a00a437e85d501ee05d4170824d000100a6014809180121a32028c711008d00a602880290d421a7430e40518052002435f86bd2a723694750824b1ce100a60148da500a200a45d3804b08ea024412b8e5880a300a40048ea08053002437e86bf0dfe1b0c0288e99012a07cc048818504463a4425b8db900523bb204ac00900a2362412f8e3881230174470405184ca367400486fd0d7e1bfc36182591b0207cc47081850446017425b8d771dda364c014c1fb094a017c06940258d7e1a8434e86bd0c2e54e200bc04b0dfa1afc3608f011b4a111c770842d054a353c0288124801300240488017012a00a471094ac80131af436183a900121af4361838f01ae3af2004c0d10d7a03ec35f86c3004a00241f2402581f60384004c02505fa0094350869d0d7a1b0c06f82d300120ea405a40e18d861afc111822c81a71afc35e8b4c81a33b2401d40b58d3a1a9435e82d505ae0da430686591da102aea9c869e814318341ed83a7077d022e37b808a813b248c65e870f105e32e2025cde7015639bc04e804b06d60282055c09d027e379a04ec09d01a6303204ec0b50e2222b404e80ab1bce1b6443e80d126f61e943d9834f23120e6c79b8c5e81a71c4405a40d1840e083c92380ec813b02d4025809c816b012c6758de70db202d4a418de6816b379c1a7804b19d60e6c45680b518de03b4107839b1bce21f436e91890daa334a05acde710fa1b7402988ad248e3a8c399820723120ff42a98cd30236139405a40ab847e379a025c04b00ca0812025c60301da17640688003007218a4393804b0e222f446068c690d45012e068800300960f6c39380ed0c5200e43018c6f17d231c40b0822f166602ac9bc88d1076e0d0c274404b81da03443148039000617643018de701a6331c6378be918e205841178b33076e2d94080802310fa03942748de51b422b240258cd281a703b406886290072000c2ec86030e1e1c44a3f8c5d17a208bc0698da910361ea41de8c0c81a7000c6f38207041a2c6c1db8b6506860404631887d09d236846f2804700962ab2068c0ed115a034c38880d10072022441287a726f63032068c0d11159034e4568c6f01da23fc61640d1841e03b2064c0391e2102ae0018ce522f50286675809d8e22319a04dd259244a1b6c1e8409799fe0784940409380ca2db2043c717008d01f677f893a80eb08346b340638e22287a030c1671a81011e640801380ca31ec0238c7d00c6320c312806100ea2f54003884b106201f4103820f00262d9c5b28c8518fe3dbc9a286d7152901f60318c8300ea2f54003884b103a019463d80472a2631f203ac06319060ce405240639436019463d804718fa18a4030834f18ee018c5b2809b190a31e45ea93790b6a08bc0a4918b2a464342031c34f00ca31ec5b3820f00c601ce050936080c731dc50d806518f6011c63e862918be01dc21c91470e363fa2030c03900ca31ec58f806116ce011c63e8e13104a1e9ca798c1080c3019458f8c7b008e31f464280391c26206c3d4806100062f541de8c1080c300e4032935519062c7c63d804718fa51dc2bf8bd502b211da023c0470aca320a023c7331cea1b640af8b6726c2317c0328c7b290619041078c7f28722d9c01c806518f6223441287a726f63042020d0a32289009e2e08b52803301946e7400780be014c00387150e1a009a003cdcf0e2a1c3449480191a8a019465486e300be014c36084ed000e1d9c28a8b2f022a0ff494c8b77000604a40978843081e2f2c96e93bf01d635bc01ad2c113c500666e7806500be014c3868715195224a401786eb0d9232c401a8e7309da) (q (ReplayFast.packedGroup 6 0x4fa0a6d20d09ce02ca099c1150ece04cc90641438ece045428a83fd09da1b7c981843b00a64df209fc5d904b6206c41287250f4e0e340814133823604b2098cdd1026208340924131840e030415b857300f21a342e482f3123d02062738e1e806f1e7c0408036800f001c9d3408f800e023a050c00701410276003809c80eb001c03a4059800e016203dc00700f504b60038c448253001c6b64125800e51ea059c0070165048e003894c8227001c6854111800e1832086c0070fc9042e00389a68213001c4d04107800e31ca082c00716bd040e0038be28203001c59640f9800e32f2075c00718b503360038d48815f001c5db40a5800e2ae2048c00715f9017e2778012806b09348da402f85ce2f82011c03902b64dec01e4019819a00d2003c0191ef20e5c052805f000e212c40e802f004603ac103888d269d008e07c80230d6227b40484023814a02bc048805f000e212c40e8023020200bc07582071bbe17da080c5af068a1ebc40840af800e212c3cf881d00be0244017810701d6042408a80af1dba0ff475d81010bdd02be082820f012200bc08380eb0212049c2158007109620740578a5d1d4a040a084c105012200bc08380eb000e212c40e805f2a960ff475d820f14b9041e003884b103a017c08380ae820b02bc02f8007109620740824107840e04162fb83fd01221004081ce270095040634b816481230294372920d00be001c425881d0122081c1b080af8e2a00bc6dd409181f200bc07583bb00be02bc47d80eb096218cc1e98107012102be07c802f01d60eec37280d1075216141b18dad249a0ae203ec4b30e8a12b2017c103062a1b941d4802f00fa012a017c0f9015e040c0528007109602043cf8037005d02be08180a5000e212c3cf80af02024e2c389870d18b1040620c80af02060c5416f40af8832040c18a80a5000e212c40e805f01f21b9405783a9020a3aec34683fd249a04042c280ce820b0c54549820f0c3d040e05292ff0046001c425881d00be4d3c75d83fd08ea0d8c9134101a44e0ab434640fd877216bc0858b11025e38ca07dc5cb015903e605280071096207402f87150e1a2cbc4598cb681df0ce45ad8aa0815b15e405640ed87fe012a018c0310245039e08c8e7f0ab24d8a056c3b9025e0e2419f9461015a20145708dc881170edc04580ce81bf0f6c22640d784220c8202ec42d00ba0a942d4812480db1c5c035c03901ce037c644806b16d250e409e8c9317ae018406b8b2100da1eac1de8c1281af035c64780e700d62da4a1c8bd7027a01841178909076e050c0cb83d080d7037c644806b01ce1b643999471191a46242a9804b01ca011c43b8a1c81d3004c37b80b8806f4dec9c58207006d01b640e820d1c2601b403040238006008a073ca7b19210396320804a80db01b440e888d191901b60368b690c7e04f4648406d80721e7c107937b182501ae644820f007201840358c911ae20c0c5eb800710962074044406b83723224107803900d6004c07281151b0a011c08d8a1c80d73224036804700d632240dc820f00720396665806080db0184107803909ce01b45eb86dd143a4e4c9b0804a81c351c403040df80ca323c06bc70f19250026004817c81ab002447a40c38012030a069c00918d503460048670819f002490540b98012484a05ac00906c902ae0048f26814f00243fc409b80121c0a047cd7518b62edc6b38b51011e35ca04bc3510911023e2ed938b0f46066c1828211011e50ca04ac0150721024637287ef0fd203ac1d483b92ab501ce2d18012805328e4025402380961b941d381c100f9007635c80d480270244009806528d5004e9868091192a008c00e8bd9012a012c0098a1f0136011c2018563014e10b460a83db0796473c03985751646025c01440a7812a012c04880470806287c011801d17b2004c60a83db06120f2c0538b6b0072060a053c5b1246202f41ea4029812a012c2b1809100522daa04dc091192a007404a930d002622ec04d83b9025e03f41e886b30661026e0488a1f012a012c03b8039003a2f649868b6b073e02e473a8c96812f024450f809500964c3400983b900720f444c7833d00ee302c023401da61a0f749868091012a012c50f8077012e325c0018b6b008e158c00e8c9500ca326c011865d013615d477f866f1ff9026e0488c97012a012c50f80770c6a321c77f90e4812f002498680910136011c04b8c9500ca326c04a804b0c8e177c0018b6b0dba287c03b811b1dfe0f4c7a7810904fe504c9fd409b87ba4c3204bc095000602445b5804b261a1ccc2a98a1f003a02140234095a61a004c2bf81e91e4101ce00483bb0b5619c443183db26c23bfc1ea406f8db204f4a41404187fa1004239804a8017000c00540298422055a009c0130122287a00bc4030095004e009804b261a005c0394013a61a0d3c009809515ca2acc2228adf087200a4571806515d218b403b82ed031d00a6014801315be1574222809515ca10e4037862700ee083c0208fe8812b00a439940138026005c0424013802e04dc03781170052111403b8097012a158c0488012812f005c09b806f022e00a42228077012a158c68a40959dfe3d2a048c711004500a600b857b026e01bc0148097088a3bfa037c017151e0d3c5ca80910af62e2473f87fb0eca01dc03740919d8e005c1a78b950aba) (ReplayFast.packedGroup 6 0x5400c841901024bf42e5812f084e002c5cb40218032106400a92fd003b02040cc401582420084015801d2686042418a80072606005403d808e803b1c4400e402ba5660072010c0b1244e006420c812d0102007438880cd02be004c06885bd0e0a3baa00ec0190832004c040806b01f20f34090801d006e04b43ff815f0a7603a200ec121079a0c1407c8019010201ac1f384190b5a004c0038101042204b418c815f0f461e743c187a90f621ff41a5853b020604cc02f8c31003a0ff41668127004202ac019930302ae06441da40218062001a00ec3cd020208440154013803a01e4009802107760c540e08019000e37442c48067018e044a033c01d062a004c01083bb1ba216240e080790162489c1fe802480b305a4015402180f2008400c805908324e3c00e8007024a08440e0937b0f461e540cd830500ce4c0c08685db288a3a1404a8e15011a3fb4302814080b300741828007024a08440e09303288a059c742403182521b446d4402180420492015c0e51c8d008600e81c1000e0374981401da5fa00840928019002604bc2e58031003a51842bc80130006070405040218032020497e802b02520084091402b8032004c97e828d0a120204005801908320d140518c4d0dc20162010c0190026057420c80fa802700e403c80c5002600ac1db800700324cc40898041013236840c091e51c4654a4010941a818b3744015800700324bf406283e7020e0f34063c0410049031697e8dd10056001c00c92b302261c44020810b004b001c00c8169004a391a009c125266200ac08980070032010404f802b000e006410680c70b4e017c062847b002605ec0d187770f9a2e3498140c7800e0064020819f2605031604f8019008206bc74f402b9ba201d40928075000e083498180190832039444688250f1200ac07c81ad00c500ae9818007041a006420c80e5111a206c3d887110056000c0d8810280574cc4981800725fa00ac03d408b8222000c0578729078a041203ac075000e006420c80e480eb01e403a92fd000e04c49814075803210642d6800302220f6c7678b1880b3006402c8419068a04d4586832301f900666e880750116011c1e680190e51022e906807525fa4acc00cc305024200640c3812280d301a406b407580ea4834981808b013304cc09f8b188117019400385db0116044c00c812308fe026499387f70f2a4d7c34240998ab204b2045c01902461394468808b0d6604cc9988f33013203e41e685b50302162c40380c50fea390c096409982664acc0c0922f2a5101d604c81250e220b9c032800700ea4acc981833b055d02660d2810101d608341e6930303660264913923307fa11ec0638b8c8367040410683cd04e60a6c3c987810676221a0d7c5db260503ae0d7938f01f24d0c98280eb05ce0194003807510f64c0a0d8c3cd02020ebc98141af824a00640918711022648340329303000e526c1068e6a835b01dc0964187a6d204b20bcc18702f206147e04187830e3f120d5c14b0669006600c81a4810321cc04041a99e9242e40bc90ac834f00e41904081831221cc04041a580ca001a048c0af022e02420d0c5bd030a19920cfc5db024a08340898e5d266105a60b480068333002c284419182f6004a0a1c05f0286148a0c7d53926c21b740c78c030c762fea0c7c62f0c522ff20c5c71114e9061e0c191c48097111c025418588a2012a0c1c453009505fe22b804a82fb11a4025417988b2012a0bbc455009501de03b804a82eb18d4025417388ba012a0b3c44b009505962b1804a82c31124025415f8aba012a0aec43900950566323804a802716740094157891e004a0a9c5c3002505362d2801282871684009413f8b3e004a099c6f7002503ee02c80fa80e300e4038413180721f9a06fc6ed02bd035e01c834880b31a4402c40d380721a8a05dc0390175033e01c8ed2818f20cc70a40b796de328460c87e7195502ce200804a803f007c02540818032001a03fc46b009501ee108937d01ae0ff43d192270336026414e402b822e04b200ccdd10056006402585eb01664c0c5c688230f3602dc00980c7019e044c03d8081241a145403f8767024a4bd499d833726622f241144081816600ac5c688230bb63a7c06387b31036497448d89f5010216cc0cf85d50b564cc2067d303016e004c06380b30056006402586cd019e4834a2185630259033e03f92dd0ecd031e059802b0aa615b4a21920c816f02cc0159303171a206c3c086f71b322b2c23d948f0cae02dc0678687035a074ca1440b7803239cc90685c30b3e00ac02585eb085a17542a9812d03820c7497e80031dfe044406f40b38032012c1fe84031a4501e695983cc80573744103820d024a05a406080d3002601fc90684e70032012c20193030c8250b408a80b7066a033c186811300f634fc04c935a803337442f5857303f2004c00c920d09ce2e64089802b025211c49818079263e10d42ed85b3018e1792015cdd100324834098857303f2004c5cc8113005602cc2d985d50b564cc4062c119025902ce314872d260500ae90684e7173202ca00cc1330056106428a87670c9204940898c53022a4cc45e5809f018a00640d38ae10eee2a243e68e13025104ce6e881f9002615cc09892fd02662e640a6802b0a2a050c09283fd0252096c41287a706420c7ca2986990e22))) (q (ReplayFast.packedGroup 6 0x4c00c8067008e009403580c918390066387801880cf1c4400c405b81ca016a00cc02500ce006403540678026320438b929b0192316200ccc210026032402340138032169c03380130a4100663558018806300c45df8ca8814f064c5f0400b80160172052cadb16e5027e0078aa6813345ec7728ce50019025e38886630cba0cec659408d80ca15640b280911679014603b80508107154c04e403980d613ac27280470af2050c9b2803923ee14bc87940398a6e14b487d401d86720022009c0130b4e148c355809c80274dfc009400b80160072001c039000501fe01c80b680fb00e4073404d809a007202ec0b30039015e057801c806f0b8c00e403380721f8a00fc0990039006e195801c80273b7c97a807e80130e7c00e4005803a020c04680a31dfe007c0598013000a017401980a50186007404680a31dfe020c059805f0026007c01980a5012e035405a8057000a017400d809f054a386c004868d0151006e16082f6800b007404680a30166017c0098eff003e00240418033014a025c06a8005016a015c21683fd014e04ac2e98857003627a401b843f00fa11ec26f82b324421a147178a92800b0014063818502fa3d12063cf4f030642c202ec75d085a02e4058805d1b0502a651380f51655020e02f801d00ca023405980130146015451380650aa6320401c80a880ab019493a404b808e0b9c59c40498e1e0042018c7111949006e00e813705c60a34018804b018e015417b82e7051a028c03b8f3d1356490c04190a30092006c065828480ab0074146806504460b8c05180c7009600c409b82e700ee015483c877d1e71031e02582e7007a082c018828d026e0334111936d20f1012e00e803105c6011c025803d00f2031c51080cd80ca289a063c08b00b501e616c801c8097007409b803100960e7c105803b00720c843d287b3008e059493380791c8601aa025c01d05c60e7c063803b00ee3d3c025941b2155031e05180808063053c01840c5801e2b72056c14d015902a603b800280630de4054816d008d007600e80a11dfe00e400e80a1006102fe74380f2812703bc5ad8bec807f003c56a4009a5ee04e4004803e8017024c00582e2817b233400b8984800f065c00340bb827a001a037c06f000d02ce07f8006815f037c00340ad904e001a055cd43000d0296a41800681474d8400340a18afe001a04fc575000d027692c800681331bb400340958dba001a049c6db000d023636c8006807751dc003402fa8e2001a002c0052172024c846803b000e023401793610afe1ab436e847700ea0e7a002c007217200140cb808c8127099412c8f49273241fa048c0bf000d023e003834f01c1023685c90ad035205dc0b390b70e0a429a045c00726c20392043c00f15a502160078a9e810305645b980e5012501ee01583da80eb48bc07b9399032900be01c80070dea00bc8e191bb02fe05847e0941b237100be01791b9238a059c8dd402f8e0a00bc7e040678af6001a02fc733000d0006005800080a701dc7e8405182ca3f3a009c085000d003e003801300a22fcc0078b93010e34cc032806f00ce3482007c007002601445f9807500be14ac02380010016295ca388149001e23341a387ad0f861c5c1f482e51a6500b600380010016086c2bf8d7880273204003947700ca00ac029805f008e4e540a780e5008e01445c98a570026001c107802d0c3e057c03b84e280bf017c04380470e2234840328d3280bf017c023929f000e00041ce80470aea01e43888007008e2fcc3998d29072630ea02fc00700be4a8c2ba80511726230410783210e661e8c0a38d2880f3001c2ba813f02a6175202fc007008e0dcc02980011cde017a03ac3730002014c0238bf306ea2e4a033c1511a51017e5f78375170d016e01c80170289012e02590b102e642b2025c167009642e202cc0e51cf9010677f8f8a807f016c682403782b203944f7806513d100d685082651e8100c60bc8030806706841e940319f7e00be0bc91bd02fa46ea001c11b0276138a000c0070dea00040158eff007209e403b8003130a03947e24003800e0004015827900ee00e477f800300ca086c03782f712fe33944c18faf007e0ba4017400180560f6c001802b0002052c01c8fbb006246cc0be91b480631bd4003402ba872001a000c003000e00e48ce806f19ca00d40004003800e1bd4003813d000e000c1ed8eff1cde00c40678ee5005500c677f8003043a09e401c80771f7d00ae01c8fbb226a095c8ce4025869e001a010c62913090076912800680334624003401580ee0632003c189003a1c4400c80071ba2042c417401380ee02ea003c01325fa00746e887110216001c00a8113016600840e0801300490086959801c802700640098081062a000c04583db0072002c8d8401d8032005400e802b0b4e008400180f11631008601c80210057027400c40218e5200540838007016601641e6401d80420f3400c80150382001c08083e7003a1ca41088305020e001c00c804129290076056801c804304040038015020e0064052809f041a01049818b8d104a1e6414d82730799005603a8019083216b40408015062a00e4001812d001602f404583db00ee3eea00ac125260607040968015000e00ac0528729022e0082015c711260607040968015000e02bc9a18091004301ec6e840158042) (q (ReplayFast.packedGroup 6 0x360048a250355002e3888005003a002c006803b011e05bc602400b8012002c9178dad0c65002e002801d14ea00ac6028af700fa02440304009803600160078009000200dc002802b00ca002c00a80131442288c0ad8a2b002227da009c0370016004c00ac065000a3bfc0158983004209e402380771fbe00e400a80e30082009200ac10f00090026004800b81760012004c00500f63bfc01580090016260c1ea8015246200d200ac0050056002400589830316004e002807b1dfe015c028400b800a00ac005801302ea023400c8a2680270194002802b02ea1c4400a8017002601940ba8711002a001403d8eff00560f54918801902b627145058aab0fae276c0c0807316310066002807b1dfe014a00ac00500f63bfc015898500a629ba009c27900ee0594009810f01c5004e08c80328017001403d8eff005600f405483d500ca48c4022800b002600c4008c0970021002600f802301520194002802b007a1c4400a8019001200a40344023803e00040028eff0056019401c8023004209e402380771fbd008e0328039000a01ec0ba8023002e4742011c175000a01ec77f802b004608bc04c40238072001403d8eff005628045f5807701da3f1a00fc0050056260c03d8eff007e007c016806500ee008c01c80431f8d00fe002802b130601ec77f800100ca00e401f8fc700ee062a01fc0ed007d00160138005000e000c02487110039012600380030316003408d805b0006358438880068027004c0434047802602f2022c013010900a600980288087004c3ba40418026292201fc01305fd00f600988cc8073004c21640378026011a01ac013007d00c6009809e805b004c52740238026346a00fc0131a4900760098d288033004c5f9401580263482004c0131875001e0028003001e32b4004800701ca01fa003c917000d003e33c80008013000c0028ca0800700740098009008e0064006802717b602540018a208013009c004800f002a006400f871115e1007e068803b02ea3bfc1e9400f801e00640138030801f004c3888065033a003c00c800d006e29bc001c0830046000a00ac0130032003400f8009012a00040328b4714de3484654804f02360b9c0d387a30f0e028c0ba8014803f1c440138019001a2c9404b8c1700e2328a00cc0130032011c388800d0032007a011c0a300ed007e009804711fe30ea00cc01f001a006408d8a2b11fe056a00fc01f001a006408d820f00461c443d193b11395007e00f8019022a0eec01685b1017202c408f81c2805b003400c811b041e18a401187110f4628643c18546803f003400c811d02364e4200cc00d0112003410788250f4e069a006c00d24d60064032804280334cfc009800500f203940168b93175a005c2ec801f007a059470e8013172603649328018803f004c03c802d1726005c0068b07003e039402c8e1100c500b6388800c8033006454c401f80ee00f2006c00d005e0034013801f16d900360068b6d004f0194000400d8102003457f85eb044600f403b8040801b0154006402582323d3a00fcb6f0c5217645bb80970d9e028404e8091012a2d4c0138039079e0c245ac400da4ea004c5b68a5d00f2039402380171d76208c3d98b77003e017c5b78b710019007e00980470aa6036400c8a8b24ca00f200cc133015900360098b6d01ca011c00b8d7f1d76208c3d9881b0efe176c36786130c222d4c0ae80950d1a01ac04e803d0e8e03042a99265013603640a68a8a8017004c0624001944e029c03d80190002029c015808d01520464071800d022a0ee40158025017601740058983003e1ab4022862f02aa0cd200cc00d000202a408c80a700560454012805d003e1ab400c8deb02e10066005806b0056036c871814927aa01d2006c717014e003402e86a70c65003600080a902321c4457d400b8026011c2ac806a8003029c00580a7005600340008025017600b400c8025006a01242ac806c8093004c1ed88cd0cde339c8ef4035802618ec317806f0ab2346a00cc0a70002017435388d1004a00b405080bb00560f6c0068019213e476c9b2818f180e01ba00cc013119a260c4c288410125003600c927500560f6c046800d005602341ed80351de228940a590a1210a091c83e40358016006e0508476802318a42ec80d28003006401a800100360292000c013006a004417b80012122013489880bf003700ac01a83db011a006a000c03500220064000802b012a022c5d24001804a00d417b80110012000405d80a1031e02ac012806700d500d60088035014e00ac17b8025014200bc024804b031e01bc055c14901521564847936521a902a60098c8080df18bc047404ba12246b49b290d702d64dfc7db40358016029a008c0a70016004c17b803500960244054804700d61564055801100de0284658862f235902ae387804a81531c5c02540a7803249d201ac019005649d200dc2f7001b00349bf908b214209649cc907c801b003400d80352115023604680a680cf00945e2404b8026009403380a1005e00ec1ed804b008e32ec5f0806b195a025c0c9822f0ab2477497191768097019c01d804b011b0f1c604404b8026019c01d80a305ee00dc1ed80a9011a006c025908a811b019c050803b01460bdc01b83db0152006c84f908b05ce0232054c0a101562c2400640678032009400092488033) (ReplayFast.packedGroup 1 0x40048003004e001a001c005005e002c00180010013001405080a300121a34356800c80131c041dc81630011)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37118 : (runProg 6 (evenMask 217) (s37118,get4 s37118 0) p37118).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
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
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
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
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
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
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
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
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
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
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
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
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2886 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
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
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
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
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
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
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4725 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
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
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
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
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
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
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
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
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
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
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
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
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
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
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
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
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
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
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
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
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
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
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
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
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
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
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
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
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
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
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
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
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h20 h64 h76 h80 h84 h93 h96 h99 h104 h112 h116 h117 h118 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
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
  have good : Claims4 f s37118 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3725,(R Z6883 u116 116),(R u1 Z3 1)⟩,⟨(R u65 Z854 65),(R Z4807 u76 76),(R Z7851 u116 116),(R u65 Z854 65)⟩,⟨Z1724,(R Z5498 u127 127),Z1724,Z1724⟩,⟨(R (R Z2612 u116 116) u118 118),Z6194,(R (R Z2612 u116 116) u118 118),(R (R Z2612 u116 116) u118 118)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),(R Z4042 u76 76),Z7096,(R (R Z191 u76 76) u84 84)⟩,⟨Z1050,Z4921,Z1050,Z1050⟩,⟨Z1888,(R Z5614 u96 96),Z1888,Z1888⟩,⟨Z2888,Z6472,Z2888,Z2888⟩⟩,⟨⟨(R u1 Z392 1),(R Z4422 u96 96),Z7322,(R u1 Z392 1)⟩,⟨Z1235,Z5198,Z1235,Z1235⟩,⟨Z2136,Z5730,Z2136,Z2136⟩,⟨(R u126 Z3209 126),(R (R Z6682 u104 104) u116 116),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z609,Z4686,(R (R Z7613 u99 99) u104 104),Z609⟩,⟨Z1401,Z5367,Z1401,Z1401⟩,⟨(R Z2292 u76 76),Z5974,(R Z2292 u76 76),(R Z2292 u76 76)⟩,⟨Z3503,(R Z6799 u99 99),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3780,Z6900,(R u65 Z25 65)⟩,⟨(R Z911 u84 84),(R (R Z4832 u76 76) u96 96),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨Z1753,(R (R (R Z5520 u93 93) u96 96) u127 127),Z1753,Z1753⟩,⟨(R Z2665 u99 99),Z6260,(R Z2665 u99 99),(R Z2665 u99 99)⟩⟩,⟨⟨Z268,Z4219,(R Z7143 u116 116),Z268⟩,⟨Z1104,(R Z4965 u127 127),Z1104,Z1104⟩,⟨Z1928,(R Z5638 u96 96),Z1928,Z1928⟩,⟨(R u121 Z2951 121),(R Z6526 u116 116),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z462,(R Z4463 u96 96),(R Z7499 u116 116),Z462⟩,⟨(R (R Z1314 u30 30) u58 58),(R Z5238 u96 96),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨Z2183,(R Z5778 u127 127),Z2183,Z2183⟩,⟨Z3321,Z6718,Z3321,Z3321⟩⟩,⟨⟨(R (R (R Z675 u16 16) u30 30) u46 46),(R Z4729 u127 127),Z7701,(R (R (R Z675 u16 16) u30 30) u46 46)⟩,⟨(R (R Z1442 u84 84) u96 96),Z5395,(R (R Z1442 u84 84) u96 96),(R (R Z1442 u84 84) u96 96)⟩,⟨(R u126 Z2380 126),Z6016,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3566,Z6818,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3835,Z6960,(R u1 Z41 1)⟩,⟨(R u20 Z971 20),(R Z4853 u76 76),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1790,(R (R Z5558 u93 93) u127 127),Z1790,Z1790⟩,⟨(R u20 Z2682 20),Z6366,(R u20 Z2682 20),(R u20 Z2682 20)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4316 u93 93),Z7184,(R u7 Z316 7)⟩,⟨(R u7 Z1137 7),Z4996,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1987 7),Z5654,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6566,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z496,Z4524,(R Z7544 u116 116),Z496⟩,⟨Z1352,(R Z5291 u127 127),Z1352,Z1352⟩,⟨Z2222,(R Z5810 u127 127),Z2222,Z2222⟩,⟨Z3378,Z6739,Z3378,Z3378⟩⟩,⟨⟨Z695,(R Z4748 u76 76),(R Z7757 u116 116),Z695⟩,⟨Z1554,(R Z5422 u93 93),Z1554,Z1554⟩,⟨Z2427,Z6072,Z2427,Z2427⟩,⟨Z3613,(R Z6843 u104 104),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z3988 u76 76),Z7026,(R u7 (R u1 Z89 1) 7)⟩,⟨(R u20 Z987 20),(R Z4874 u76 76),(R u20 Z987 20),(R u20 Z987 20)⟩,⟨Z1833,(R Z5589 u96 96),Z1833,Z1833⟩,⟨Z2834,Z6410,Z2834,Z2834⟩⟩,⟨⟨(R u71 Z333 71),(R Z4382 u93 93),(R Z7258 u99 99),(R u71 Z333 71)⟩,⟨(R u71 Z1174 71),(R Z5028 u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2055 u48 48),Z5696,(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R u121 Z3059 121),(R Z6622 u116 116),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z545,Z4603,Z7588,Z545⟩,⟨Z1381,(R (R Z5339 u93 93) u127 127),Z1381,Z1381⟩,⟨Z2256,(R Z5856 u127 127),Z2256,Z2256⟩,⟨Z3430,Z6761,Z3430,Z3430⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z4786 u76 76) u96 96),(R (R Z7798 u99 99) u104 104),(R u71 Z748 71)⟩,⟨(R (R Z1604 u96 96) u127 127),(R Z5440 u96 96),(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨(R u121 Z2541 121),Z6130,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3665,(R Z6863 u99 99),Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3738,Z6888,(R u1 Z9 1)⟩,⟨Z873,(R Z4811 u76 76),Z873,Z873⟩,⟨Z1735,(R Z5507 u127 127),Z1735,Z1735⟩,⟨Z2623,(R Z6216 u104 104),Z2623,Z2623⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4071 u96 96),Z7107,(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1074 u93 93) u117 117),(R Z4936 u127 127),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨Z1897,(R Z5619 u96 96),Z1897,Z1897⟩,⟨(R (R (R Z2928 u104 104) u118 118) u128 128),(R Z6488 u116 116),(R (R (R Z2928 u104 104) u118 118) u128 128),(R (R (R Z2928 u104 104) u118 118) u128 128)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4436 u96 96),Z7329,(R u65 Z421 65)⟩,⟨(R u57 Z1248 57),(R Z5208 u93 93),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2159 u46 46) u58 58),Z5750,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u64 Z3221 64),Z6692,(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨Z621,Z4698,Z7622,Z621⟩,⟨(R u20 Z1405 20),Z5374,(R u20 Z1405 20),(R u20 Z1405 20)⟩,⟨(R (R Z2316 u46 46) u61 61),Z5986,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3515,Z6803,Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3786,Z6909,(R u65 Z29 65)⟩,⟨Z915,(R (R Z4836 u76 76) u96 96),Z915,Z915⟩,⟨Z1757,(R Z5527 u93 93),Z1757,Z1757⟩,⟨(R u20 Z2670 20),(R Z6276 u104 104),(R u20 Z2670 20),(R u20 Z2670 20)⟩⟩,⟨⟨Z272,Z4254,Z7148,Z272⟩,⟨Z1113,(R Z4977 u93 93),Z1113,Z1113⟩,⟨Z1957,(R (R Z5642 u96 96) u127 127),Z1957,Z1957⟩,⟨(R u121 Z2955 121),Z6536,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z476,(R (R Z4468 u96 96) u127 127),Z7512,Z476⟩,⟨Z1326,(R (R Z5243 u96 96) u117 117),Z1326,Z1326⟩,⟨Z2188,(R Z5782 u127 127),Z2188,Z2188⟩,⟨Z3328,Z6723,Z3328,Z3328⟩⟩,⟨⟨(R u80 Z679 80),(R Z4734 u76 76),Z7719,(R u80 Z679 80)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u96 96),(R Z5407 u127 127),(R (R (R Z1446 u76 76) u84 84) u96 96),(R (R (R Z1446 u76 76) u84 84) u96 96)⟩,⟨(R u126 (R u112 Z2388 112) 126),Z6028,(R u126 (R u112 Z2388 112) 126),(R u126 (R u112 Z2388 112) 126)⟩,⟨Z3572,Z6823,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3858,Z6976,(R u1 Z45 1)⟩,⟨(R u20 Z975 20),(R Z4859 u76 76),(R u20 Z975 20),(R u20 Z975 20)⟩,⟨Z1820,(R Z5563 u93 93),Z1820,Z1820⟩,⟨(R u20 Z2686 20),(R Z6376 u99 99),(R u20 Z2686 20),(R u20 Z2686 20)⟩⟩,⟨⟨(R u71 Z320 71),Z4340,Z7217,(R u71 Z320 71)⟩,⟨(R u7 Z1145 7),(R Z5001 u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u7 Z1995 7),Z5663,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z3020 57),Z6580,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z503,Z4566,(R Z7557 u104 104),Z503⟩,⟨Z1363,(R Z5307 u117 117),Z1363,Z1363⟩,⟨(R Z2237 u99 99),(R Z5816 u127 127),(R Z2237 u99 99),(R Z2237 u99 99)⟩,⟨Z3385,(R Z6743 u104 104),Z3385,Z3385⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4770 u76 76) u93 93),(R Z7768 u116 116),(R u7 Z719 7)⟩,⟨Z1564,(R (R Z5427 u93 93) u117 117),Z1564,Z1564⟩,⟨(R u112 Z2434 112),Z6088,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3633,(R Z6849 u99 99),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4002 u76 76),Z7040,(R u71 (R u65 Z115 65) 71)⟩,⟨(R u20 Z992 20),(R (R Z4882 u76 76) u127 127),(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1837,(R (R Z5594 u96 96) u117 117),Z1837,Z1837⟩,⟨Z2850,(R Z6424 u99 99),Z2850,Z2850⟩⟩,⟨⟨(R u7 Z338 7),(R Z4390 u93 93),(R Z7265 u99 99),(R u7 Z338 7)⟩,⟨(R u20 Z1195 20),Z5033,(R u20 Z1195 20),(R u20 Z1195 20)⟩,⟨(R u57 Z2093 57),Z5700,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u64 Z3089 64),(R (R Z6636 u99 99) u104 104),(R u64 Z3089 64),(R u64 Z3089 64)⟩⟩,⟨⟨Z554,(R Z4619 u127 127),(R Z7592 u104 104),Z554⟩,⟨Z1389,(R Z5343 u96 96),Z1389,Z1389⟩,⟨(R Z2264 u48 48),(R Z5864 u117 117),(R Z2264 u48 48),(R Z2264 u48 48)⟩,⟨Z3443,Z6767,Z3443,Z3443⟩⟩,⟨⟨(R u112 (R u80 Z799 80) 112),(R Z4793 u76 76),(R Z7808 u104 104),(R u112 (R u80 Z799 80) 112)⟩,⟨(R (R Z1627 u16 16) u30 30),(R Z5453 u127 127),(R (R Z1627 u16 16) u30 30),(R (R Z1627 u16 16) u30 30)⟩,⟨(R Z2556 u117 117),(R Z6150 u104 104),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3689,(R (R Z6867 u99 99) u116 116),Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3752,Z6892,(R u1 Z17 1)⟩,⟨Z882,(R (R Z4818 u76 76) u93 93),Z882,Z882⟩,⟨Z1741,(R (R Z5511 u93 93) u96 96),Z1741,Z1741⟩,⟨Z2634,(R Z6228 u116 116),Z2634,Z2634⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4102,(R Z7126 u116 116),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1079,Z4946,Z1079,Z1079⟩,⟨(R Z1918 u117 117),(R Z5623 u96 96),(R Z1918 u117 117),(R Z1918 u117 117)⟩,⟨(R u57 Z2940 57),Z6502,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4448 u96 96),Z7366,(R u65 Z428 65)⟩,⟨(R u121 Z1276 121),(R Z5224 u93 93),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2164,Z5759,Z2164,Z2164⟩,⟨(R u64 (R u62 Z3268 62) 64),(R Z6704 u116 116),(R u64 (R u62 Z3268 62) 64),(R u64 (R u62 Z3268 62) 64)⟩⟩,⟨⟨Z632,(R Z4708 u127 127),(R Z7641 u116 116),Z632⟩,⟨(R u20 Z1409 20),Z5380,(R u20 Z1409 20),(R u20 Z1409 20)⟩,⟨(R Z2321 u61 61),Z5996,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3524,Z6807,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3803,Z6919,(R u65 Z33 65)⟩,⟨Z943,(R Z4840 u76 76),Z943,Z943⟩,⟨Z1761,(R Z5537 u93 93),Z1761,Z1761⟩,⟨Z2674,Z6292,Z2674,Z2674⟩⟩,⟨⟨Z293,Z4275,(R (R Z7156 u99 99) u116 116),Z293⟩,⟨(R Z1124 u118 118),(R Z4982 u96 96),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R (R Z1973 u104 104) u118 118),(R (R Z5646 u96 96) u127 127),(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,⟨(R u121 Z2959 121),Z6548,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z486,Z4490,(R Z7520 u116 116),Z486⟩,⟨Z1337,Z5248,Z1337,Z1337⟩,⟨Z2194,Z5786,Z2194,Z2194⟩,⟨Z3352,Z6727,Z3352,Z3352⟩⟩,⟨⟨Z683,(R Z4739 u76 76),(R Z7734 u99 99),Z683⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z5414 u117 117) u127 127),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u126 Z2394 126),Z6040,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3589,Z6830,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3864,Z6991,(R u65 Z65 65)⟩,⟨(R u20 Z979 20),(R (R Z4864 u76 76) u117 117),(R u20 Z979 20),(R u20 Z979 20)⟩,⟨Z1824,(R Z5578 u93 93),Z1824,Z1824⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z6384 u104 104),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z325 71),Z4352,(R Z7225 u116 116),(R u71 Z325 71)⟩,⟨(R u71 Z1158 71),Z5013,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2019 71),Z5670,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z3030 57),Z6598,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z519,(R Z4575 u117 117),(R Z7571 u99 99),Z519⟩,⟨Z1369,(R Z5312 u127 127),Z1369,Z1369⟩,⟨(R Z2241 u99 99),Z5829,(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z3412,Z6751,Z3412,Z3412⟩⟩,⟨⟨(R u7 Z725 7),(R Z4775 u76 76),(R Z7774 u116 116),(R u7 Z725 7)⟩,⟨Z1574,(R Z5431 u96 96),Z1574,Z1574⟩,⟨(R u112 (R u80 Z2487 80) 112),Z6104,(R u112 (R u80 Z2487 80) 112),(R u112 (R u80 Z2487 80) 112)⟩,⟨Z3644,(R Z6854 u116 116),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u20 Z155 20),(R Z4011 u76 76),(R Z7048 u104 104),(R u20 Z155 20)⟩,⟨Z1030,(R Z4895 u76 76),Z1030,Z1030⟩,⟨(R (R (R Z1865 u99 99) u104 104) u116 116),(R Z5598 u96 96),(R (R (R Z1865 u99 99) u104 104) u116 116),(R (R (R Z1865 u99 99) u104 104) u116 116)⟩,⟨(R (R Z2873 u117 117) u127 127),(R Z6442 u116 116),(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4404 u93 93),(R (R Z7273 u99 99) u104 104),(R u71 Z361 71)⟩,⟨Z1212,(R Z5046 u127 127),Z1212,Z1212⟩,⟨(R u121 Z2117 121),(R (R Z5704 u117 117) u127 127),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R Z3119 u116 116) u128 128),(R (R Z6648 u99 99) u116 116),(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨Z561,Z4639,Z7596,Z561⟩,⟨Z1393,(R (R Z5348 u96 96) u117 117),Z1393,Z1393⟩,⟨Z2271,(R (R Z5870 u117 117) u127 127),Z2271,Z2271⟩,⟨Z3449,(R Z6774 u104 104),Z3449,Z3449⟩⟩,⟨⟨(R u1 Z823 1),(R Z4797 u76 76),(R (R Z7823 u99 99) u104 104),(R u1 Z823 1)⟩,⟨(R u1 Z1672 1),Z5471,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2582 u54 54) u58 58),(R Z6164 u116 116),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3707,Z6871,Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3763,(R Z6896 u104 104),(R u65 Z21 65)⟩,⟨Z907,(R (R Z4827 u76 76) u96 96),Z907,Z907⟩,⟨Z1749,(R (R Z5516 u93 93) u96 96),Z1749,Z1749⟩,⟨(R Z2661 u116 116),Z6244,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨Z247,(R Z4199 u93 93),(R Z7132 u104 104),Z247⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z4951 u127 127),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R Z1922 u117 117),(R (R Z5628 u96 96) u117 117),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u57 Z2947 57),(R Z6514 u104 104),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z453,(R (R Z4455 u96 96) u117 117),(R Z7388 u104 104),Z453⟩,⟨(R (R Z1310 u30 30) u58 58),(R (R Z5234 u93 93) u127 127),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨Z2173,(R Z5767 u127 127),Z2173,Z2173⟩,⟨Z3317,Z6713,Z3317,Z3317⟩⟩,⟨⟨(R Z650 u93 93),(R (R Z4720 u117 117) u127 127),(R Z7672 u99 99),(R Z650 u93 93)⟩,⟨Z1413,(R Z5389 u127 127),Z1413,Z1413⟩,⟨Z2344,(R Z6004 u99 99),Z2344,Z2344⟩,⟨Z3534,Z6812,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3823,Z6931,(R u1 Z37 1)⟩,⟨(R Z966 u84 84),(R (R Z4848 u76 76) u127 127),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1773,(R Z5549 u93 93),Z1773,Z1773⟩,⟨Z2678,Z6358,Z2678,Z2678⟩⟩,⟨⟨Z297,Z4303,(R (R Z7165 u104 104) u116 116),Z297⟩,⟨(R Z1128 u118 118),(R Z4989 u96 96),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z1977,(R Z5650 u96 96),Z1977,Z1977⟩,⟨(R u121 Z2963 121),Z6558,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R Z490 u76 76),Z4504,(R Z7529 u116 116),(R Z490 u76 76)⟩,⟨Z1341,Z5274,Z1341,Z1341⟩,⟨Z2207,(R Z5792 u117 117),Z2207,Z2207⟩,⟨Z3372,Z6734,Z3372,Z3372⟩⟩,⟨⟨(R u80 Z690 80),(R Z4743 u76 76),(R Z7743 u104 104),(R u80 Z690 80)⟩,⟨(R u126 Z1545 126),(R (R Z5418 u93 93) u96 96),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R Z2422 u48 48),Z6058,(R Z2422 u48 48),(R Z2422 u48 48)⟩,⟨Z3595,Z6838,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3881,Z7005,(R u65 Z69 65)⟩,⟨(R u20 Z983 20),(R Z4870 u76 76),(R u20 Z983 20),(R u20 Z983 20)⟩,⟨Z1828,(R (R Z5585 u93 93) u127 127),Z1828,Z1828⟩,⟨Z2826,(R Z6394 u116 116),Z2826,Z2826⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4372 u93 93) u96 96),Z7248,(R u71 Z329 71)⟩,⟨(R u71 Z1167 71),Z5018,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2051 u48 48),Z5685,(R Z2051 u48 48),(R Z2051 u48 48)⟩,⟨(R u121 Z3046 121),(R Z6610 u104 104),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R Z540 u76 76),(R Z4587 u127 127),Z7577,(R Z540 u76 76)⟩,⟨Z1375,(R (R Z5327 u93 93) u96 96),Z1375,Z1375⟩,⟨Z2246,(R Z5836 u127 127),Z2246,Z2246⟩,⟨Z3424,(R Z6757 u99 99),Z3424,Z3424⟩⟩,⟨⟨(R u80 (R u71 Z740 71) 80),(R Z4782 u76 76),(R (R Z7789 u104 104) u116 116),(R u80 (R u71 Z740 71) 80)⟩,⟨(R (R Z1600 u93 93) u96 96),(R Z5435 u96 96),(R (R Z1600 u93 93) u96 96),(R (R Z1600 u93 93) u96 96)⟩,⟨(R u57 Z2509 57),Z6120,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3651,(R Z6858 u104 104),Z3651,Z3651⟩⟩⟩,⟨⟨⟨Z163,(R Z4027 u76 76),Z7084,Z163⟩,⟨Z1044,(R (R (R Z4900 u76 76) u117 117) u127 127),Z1044,Z1044⟩,⟨(R (R Z1870 u104 104) u116 116),(R Z5609 u96 96),(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨Z2878,Z6456,Z2878,Z2878⟩⟩,⟨⟨(R u71 Z366 71),(R Z4416 u93 93),(R (R Z7285 u104 104) u116 116),(R u71 Z366 71)⟩,⟨(R Z1231 u84 84),(R (R Z5053 u117 117) u127 127),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R u121 Z2125 121),Z5711,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u126 Z3198 126),(R Z6668 u116 116),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R Z572 u16 16),(R Z4646 u127 127),Z7602,(R Z572 u16 16)⟩,⟨Z1397,Z5353,Z1397,Z1397⟩,⟨(R u112 Z2279 112),Z5956,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3456,Z6794,Z3456,Z3456⟩⟩,⟨⟨(R u65 Z847 65),(R Z4801 u76 76),(R (R Z7830 u99 99) u116 116),(R u65 Z847 65)⟩,⟨(R u65 Z1703 65),(R Z5487 u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2596,Z6180,Z2596,Z2596⟩,⟨Z3713,(R (R Z6876 u104 104) u116 116),Z3713,Z3713⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3727,Z6884,(R u1 Z5 1)⟩,⟨(R u65 Z856 65),(R Z4808 u76 76),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1726,Z5500,Z1726,Z1726⟩,⟨Z2613,Z6200,Z2613,Z2613⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),(R (R Z4046 u76 76) u127 127),Z7097,(R (R Z192 u76 76) u84 84)⟩,⟨(R Z1070 u93 93),(R Z4924 u96 96),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z1893,(R Z5615 u96 96),Z1893,Z1893⟩,⟨Z2897,(R Z6476 u104 104),Z2897,Z2897⟩⟩,⟨⟨(R u1 Z398 1),(R Z4431 u96 96),Z7323,(R u1 Z398 1)⟩,⟨(R u57 Z1239 57),Z5205,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2145,(R Z5731 u127 127),Z2145,Z2145⟩,⟨(R (R u126 (R Z3210 u118 118) 126) u128 128),(R (R Z6684 u104 104) u116 116),(R (R u126 (R Z3210 u118 118) 126) u128 128),(R (R u126 (R Z3210 u118 118) 126) u128 128)⟩⟩,⟨⟨Z615,Z4688,(R (R Z7616 u99 99) u116 116),Z615⟩,⟨(R u20 Z1402 20),Z5371,(R u20 Z1402 20),(R u20 Z1402 20)⟩,⟨Z2295,Z5976,Z2295,Z2295⟩,⟨Z3505,Z6800,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3782,Z6903,(R u65 Z26 65)⟩,⟨(R Z912 u84 84),(R (R Z4833 u76 76) u96 96),(R Z912 u84 84),(R Z912 u84 84)⟩,⟨Z1754,(R Z5522 u93 93),Z1754,Z1754⟩,⟨Z2667,Z6264,Z2667,Z2667⟩⟩,⟨⟨Z269,Z4223,(R Z7145 u99 99),Z269⟩,⟨Z1105,(R (R Z4966 u93 93) u96 96),Z1105,Z1105⟩,⟨Z1931,(R (R Z5639 u96 96) u117 117),Z1931,Z1931⟩,⟨(R u121 Z2952 121),(R Z6528 u116 116),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z464,(R Z4464 u96 96),Z7500,Z464⟩,⟨Z1316,(R Z5239 u96 96),Z1316,Z1316⟩,⟨Z2185,(R Z5779 u117 117),Z2185,Z2185⟩,⟨Z3322,Z6719,Z3322,Z3322⟩⟩,⟨⟨(R (R (R Z676 u16 16) u30 30) u46 46),(R Z4730 u127 127),(R Z7703 u116 116),(R (R (R Z676 u16 16) u30 30) u46 46)⟩,⟨(R (R Z1443 u76 76) u96 96),(R Z5396 u127 127),(R (R Z1443 u76 76) u96 96),(R (R Z1443 u76 76) u96 96)⟩,⟨(R u126 Z2382 126),Z6020,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3568,Z6820,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3839,Z6961,(R u1 Z42 1)⟩,⟨(R u20 Z972 20),(R Z4854 u76 76),(R u20 Z972 20),(R u20 Z972 20)⟩,⟨Z1791,(R Z5560 u93 93),Z1791,Z1791⟩,⟨Z2683,Z6368,Z2683,Z2683⟩⟩,⟨⟨(R u7 Z317 7),(R Z4318 u96 96),Z7185,(R u7 Z317 7)⟩,⟨(R u7 Z1139 7),Z4997,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1990 7),Z5658,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6568,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z497,Z4548,(R (R Z7547 u99 99) u104 104),Z497⟩,⟨Z1358,Z5300,Z1358,Z1358⟩,⟨Z2225,(R (R Z5813 u117 117) u127 127),Z2225,Z2225⟩,⟨Z3380,Z6740,Z3380,Z3380⟩⟩,⟨⟨Z703,(R Z4749 u76 76),(R Z7759 u104 104),Z703⟩,⟨Z1556,(R Z5423 u93 93),Z1556,Z1556⟩,⟨(R u112 Z2428 112),(R Z6076 u99 99),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3616,Z6844,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z3990 u76 76),(R Z7027 u104 104),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u20 Z988 20),(R (R Z4875 u76 76) u127 127),(R u20 Z988 20),(R u20 Z988 20)⟩,⟨Z1834,(R Z5590 u96 96),Z1834,Z1834⟩,⟨Z2836,Z6412,Z2836,Z2836⟩⟩,⟨⟨Z334,(R Z4383 u93 93),Z7261,Z334⟩,⟨(R u71 Z1175 71),Z5030,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2083,(R Z5697 u127 127),Z2083,Z2083⟩,⟨(R u121 Z3060 121),Z6628,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z548,Z4604,Z7589,Z548⟩,⟨Z1384,(R Z5340 u96 96),Z1384,Z1384⟩,⟨Z2257,Z5860,Z2257,Z2257⟩,⟨Z3433,(R Z6762 u116 116),Z3433,Z3433⟩⟩,⟨⟨(R u71 Z749 71),(R Z4787 u76 76),(R Z7799 u99 99),(R u71 Z749 71)⟩,⟨(R (R Z1605 u93 93) u127 127),(R Z5441 u96 96),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R u121 Z2542 121),Z6136,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3668,(R (R Z6864 u99 99) u104 104),Z3668,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3739,Z6889,(R u1 Z11 1)⟩,⟨(R u20 Z875 20),(R (R Z4812 u76 76) u127 127),(R u20 Z875 20),(R u20 Z875 20)⟩,⟨Z1738,(R Z5508 u127 127),Z1738,Z1738⟩,⟨Z2625,Z6218,Z2625,Z2625⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4082,Z7119,(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z1075 u93 93) u117 117),(R Z4939 u96 96),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨Z1898,(R Z5620 u96 96),Z1898,Z1898⟩,⟨(R (R (R Z2929 u104 104) u116 116) u128 128),Z6492,(R (R (R Z2929 u104 104) u116 116) u128 128),(R (R (R Z2929 u104 104) u116 116) u128 128)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4439 u96 96),Z7349,(R u65 Z422 65)⟩,⟨(R u121 Z1265 121),(R Z5209 u96 96),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R Z2160 u58 58),(R Z5752 u127 127),(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨Z3231,(R Z6694 u116 116),Z3231,Z3231⟩⟩,⟨⟨Z623,Z4700,(R Z7630 u116 116),Z623⟩,⟨Z1406,Z5376,Z1406,Z1406⟩,⟨(R (R Z2318 u46 46) u61 61),Z5988,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3517,(R Z6804 u116 116),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3789,Z6911,(R u65 Z30 65)⟩,⟨(R Z916 u84 84),(R (R (R Z4837 u76 76) u96 96) u127 127),(R Z916 u84 84),(R Z916 u84 84)⟩,⟨Z1758,(R Z5530 u93 93),Z1758,Z1758⟩,⟨Z2671,Z6280,Z2671,Z2671⟩⟩,⟨⟨Z290,(R Z4263 u96 96),(R Z7150 u116 116),Z290⟩,⟨Z1114,(R (R Z4978 u93 93) u127 127),Z1114,Z1114⟩,⟨Z1959,(R (R Z5643 u96 96) u117 117),Z1959,Z1959⟩,⟨(R u121 Z2956 121),Z6538,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z483,Z4472,Z7513,Z483⟩,⟨Z1328,(R Z5244 u96 96),Z1328,Z1328⟩,⟨Z2189,(R Z5783 u117 117),Z2189,Z2189⟩,⟨Z3339,(R Z6724 u99 99),Z3339,Z3339⟩⟩,⟨⟨(R u80 Z680 80),(R Z4735 u76 76),(R Z7723 u104 104),(R u80 Z680 80)⟩,⟨Z1459,Z5410,Z1459,Z1459⟩,⟨(R u126 (R u112 Z2390 112) 126),Z6030,(R u126 (R u112 Z2390 112) 126),(R u126 (R u112 Z2390 112) 126)⟩,⟨Z3574,Z6826,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3859,(R Z6980 u116 116),(R u65 Z62 65)⟩,⟨(R u20 Z976 20),(R Z4860 u76 76),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z1821,(R (R Z5565 u93 93) u127 127),Z1821,Z1821⟩,⟨Z2735,Z6378,Z2735,Z2735⟩⟩,⟨⟨(R u71 Z321 71),Z4346,Z7218,(R u71 Z321 71)⟩,⟨(R u7 Z1146 7),Z5006,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u7 Z1996 7),Z5666,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z3021 57),(R Z6584 u104 104),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z514,Z4567,(R Z7566 u116 116),Z514⟩,⟨Z1364,(R (R Z5309 u117 117) u127 127),Z1364,Z1364⟩,⟨Z2238,Z5826,Z2238,Z2238⟩,⟨Z3386,Z6744,Z3386,Z3386⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4771 u76 76) u96 96),(R Z7769 u99 99),(R u7 Z720 7)⟩,⟨Z1566,(R Z5428 u93 93),Z1566,Z1566⟩,⟨(R Z2453 u127 127),Z6092,(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3635,Z6850,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4004 u76 76),Z7043,(R u71 (R u65 Z125 65) 71)⟩,⟨(R u20 Z994 20),(R Z4891 u76 76),(R u20 Z994 20),(R u20 Z994 20)⟩,⟨Z1838,(R Z5595 u96 96),Z1838,Z1838⟩,⟨Z2857,Z6428,Z2857,Z2857⟩⟩,⟨⟨(R u7 Z340 7),(R Z4392 u93 93),Z7266,(R u7 Z340 7)⟩,⟨Z1197,Z5034,Z1197,Z1197⟩,⟨(R u57 Z2095 57),(R Z5701 u127 127),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R Z3095 u58 58),(R Z6640 u99 99),(R Z3095 u58 58),(R Z3095 u58 58)⟩⟩,⟨⟨Z555,Z4627,Z7593,Z555⟩,⟨Z1390,(R Z5344 u96 96),Z1390,Z1390⟩,⟨(R Z2267 u48 48),Z5866,(R Z2267 u48 48),(R Z2267 u48 48)⟩,⟨Z3445,Z6771,Z3445,Z3445⟩⟩,⟨⟨(R (R u80 (R Z805 u76 76) 80) u96 96),(R Z4794 u76 76),(R Z7809 u104 104),(R (R u80 (R Z805 u76 76) 80) u96 96)⟩,⟨Z1659,Z5458,Z1659,Z1659⟩,⟨Z2560,(R Z6152 u104 104),Z2560,Z2560⟩,⟨Z3690,(R Z6868 u99 99),Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3754,Z6893,(R u1 Z18 1)⟩,⟨Z895,(R (R (R Z4822 u76 76) u93 93) u117 117),Z895,Z895⟩,⟨Z1743,(R (R Z5512 u93 93) u96 96),Z1743,Z1743⟩,⟨Z2635,Z6232,Z2635,Z2635⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4116,Z7128,(R u71 (R u65 Z231 65) 71)⟩,⟨Z1082,(R Z4948 u117 117),Z1082,Z1082⟩,⟨Z1919,(R (R Z5624 u96 96) u127 127),Z1919,Z1919⟩,⟨(R u57 Z2941 57),Z6504,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z436,(R Z4450 u96 96),Z7367,Z436⟩,⟨(R u121 Z1277 121),(R Z5227 u93 93),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2166,(R Z5760 u127 127),Z2166,Z2166⟩,⟨(R u64 (R u62 Z3275 62) 64),Z6708,(R u64 (R u62 Z3275 62) 64),(R u64 (R u62 Z3275 62) 64)⟩⟩,⟨⟨(R Z646 u93 93),(R Z4711 u117 117),Z7642,(R Z646 u93 93)⟩,⟨Z1410,(R Z5381 u127 127),Z1410,Z1410⟩,⟨Z2332,Z5998,Z2332,Z2332⟩,⟨Z3527,Z6808,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3805,Z6920,(R u65 Z34 65)⟩,⟨Z958,(R Z4843 u76 76),Z958,Z958⟩,⟨Z1762,(R (R Z5538 u93 93) u117 117),Z1762,Z1762⟩,⟨(R u20 Z2675 20),Z6352,(R u20 Z2675 20),(R u20 Z2675 20)⟩⟩,⟨⟨Z294,Z4276,(R Z7158 u104 104),Z294⟩,⟨(R Z1125 u118 118),(R Z4983 u96 96),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R (R Z1974 u104 104) u118 118),(R (R Z5647 u96 96) u117 117),(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,⟨(R u121 Z2960 121),(R Z6550 u104 104),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R Z487 u76 76),Z4494,Z7521,(R Z487 u76 76)⟩,⟨Z1338,(R Z5257 u127 127),Z1338,Z1338⟩,⟨Z2198,(R Z5787 u127 127),Z2198,Z2198⟩,⟨Z3353,Z6728,Z3353,Z3353⟩⟩,⟨⟨Z686,(R Z4740 u76 76),(R Z7736 u104 104),Z686⟩,⟨(R (R Z1471 u30 30) u61 61),Z5415,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2401,Z6048,Z2401,Z2401⟩,⟨Z3591,(R Z6832 u99 99),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3866,Z6995,(R u65 Z66 65)⟩,⟨(R u20 Z980 20),(R Z4865 u76 76),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z1825,(R (R Z5580 u93 93) u127 127),Z1825,Z1825⟩,⟨(R (R Z2744 u54 54) u61 61),Z6386,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4356 u117 117),Z7227,(R u71 Z326 71)⟩,⟨(R u71 Z1161 71),Z5015,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u71 Z2023 71),(R Z5671 u127 127),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z3032 57),Z6600,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z531,Z4579,Z7572,Z531⟩,⟨Z1370,(R Z5314 u96 96),Z1370,Z1370⟩,⟨Z2242,(R Z5831 u127 127),Z2242,Z2242⟩,⟨Z3413,Z6752,Z3413,Z3413⟩⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R Z4776 u76 76),(R (R Z7777 u99 99) u104 104),(R u80 (R u71 Z733 71) 80)⟩,⟨Z1577,(R Z5432 u96 96),Z1577,Z1577⟩,⟨(R u112 (R u80 Z2493 80) 112),Z6108,(R u112 (R u80 Z2493 80) 112),(R u112 (R u80 Z2493 80) 112)⟩,⟨Z3645,Z6855,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),(R Z4012 u76 76),Z7049,(R u20 Z158 20)⟩,⟨Z1032,(R Z4896 u76 76),Z1032,Z1032⟩,⟨(R (R Z1866 u99 99) u104 104),(R Z5606 u96 96),(R (R Z1866 u99 99) u104 104),(R (R Z1866 u99 99) u104 104)⟩,⟨(R Z2874 u117 117),(R Z6444 u116 116),(R Z2874 u117 117),(R Z2874 u117 117)⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R (R Z4408 u93 93) u117 117),(R (R Z7276 u99 99) u116 116),(R u80 (R u71 Z362 71) 80)⟩,⟨Z1224,(R Z5047 u117 117),Z1224,Z1224⟩,⟨(R u121 Z2119 121),Z5705,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R Z3120 u128 128),(R Z6652 u99 99),(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨Z562,Z4640,(R Z7598 u99 99),Z562⟩,⟨Z1394,(R Z5349 u96 96),Z1394,Z1394⟩,⟨(R u112 Z2273 112),(R (R Z5871 u117 117) u127 127),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3451,Z6775,Z3451,Z3451⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4798 u76 76) u127 127),(R (R Z7824 u99 99) u104 104),(R u65 Z840 65)⟩,⟨(R u65 Z1692 65),(R Z5472 u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2584 u58 58),Z6166,(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3708,(R Z6872 u116 116),Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3775,Z6897,(R u65 Z22 65)⟩,⟨Z908,(R (R Z4828 u76 76) u96 96),Z908,Z908⟩,⟨Z1750,(R (R (R Z5517 u93 93) u96 96) u117 117),Z1750,Z1750⟩,⟨(R (R Z2662 u99 99) u116 116),Z6248,(R (R Z2662 u99 99) u116 116),(R (R Z2662 u99 99) u116 116)⟩⟩,⟨⟨Z262,(R Z4200 u93 93),Z7133,Z262⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z4952 u93 93),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R Z1923 u117 117),(R Z5629 u96 96),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z6516 u104 104),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z456,(R (R Z4456 u96 96) u117 117),(R Z7393 u116 116),Z456⟩,⟨(R (R Z1311 u30 30) u58 58),(R Z5235 u96 96),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨Z2175,Z5774,Z2175,Z2175⟩,⟨Z3318,Z6714,Z3318,Z3318⟩⟩,⟨⟨(R Z651 u93 93),Z4722,(R Z7683 u116 116),(R Z651 u93 93)⟩,⟨(R u20 Z1414 20),Z5391,(R u20 Z1414 20),(R u20 Z1414 20)⟩,⟨Z2345,Z6008,Z2345,Z2345⟩,⟨Z3550,(R Z6813 u104 104),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3824,Z6948,(R u1 Z38 1)⟩,⟨(R Z967 u84 84),(R Z4849 u76 76),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1779,(R (R Z5550 u93 93) u127 127),Z1779,Z1779⟩,⟨(R u20 Z2679 20),Z6360,(R u20 Z2679 20),(R u20 Z2679 20)⟩⟩,⟨⟨Z298,(R Z4310 u127 127),(R Z7168 u116 116),Z298⟩,⟨Z1129,(R (R Z4990 u96 96) u127 127),Z1129,Z1129⟩,⟨(R u7 Z1981 7),(R (R Z5651 u96 96) u127 127),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2964 121),Z6560,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z491,Z4508,Z7531,Z491⟩,⟨Z1346,(R Z5276 u127 127),Z1346,Z1346⟩,⟨Z2210,Z5794,Z2210,Z2210⟩,⟨Z3373,Z6735,Z3373,Z3373⟩⟩,⟨⟨(R u80 Z691 80),(R Z4745 u76 76),(R (R Z7749 u99 99) u104 104),(R u80 Z691 80)⟩,⟨(R u126 Z1546 126),(R Z5419 u93 93),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R Z2423 u48 48),Z6060,(R Z2423 u48 48),(R Z2423 u48 48)⟩,⟨Z3596,Z6839,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z3895 u76 76),(R Z7018 u99 99),(R u65 Z70 65)⟩,⟨(R u20 Z984 20),(R Z4871 u76 76),(R u20 Z984 20),(R u20 Z984 20)⟩,⟨Z1829,(R (R Z5586 u93 93) u127 127),Z1829,Z1829⟩,⟨Z2827,Z6400,Z2827,Z2827⟩⟩,⟨⟨(R u71 Z330 71),(R Z4375 u93 93),(R Z7252 u104 104),(R u71 Z330 71)⟩,⟨(R u71 Z1169 71),Z5019,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2052 u48 48),(R Z5686 u127 127),(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u121 Z3047 121),(R Z6612 u104 104),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R Z541 u76 76),Z4590,Z7578,(R Z541 u76 76)⟩,⟨Z1376,(R Z5330 u93 93),Z1376,Z1376⟩,⟨Z2250,(R Z5837 u127 127),Z2250,Z2250⟩,⟨Z3425,Z6758,Z3425,Z3425⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4783 u76 76) u127 127),(R Z7792 u116 116),(R u71 Z742 71)⟩,⟨(R (R (R Z1601 u93 93) u96 96) u127 127),(R Z5437 u96 96),(R (R (R Z1601 u93 93) u96 96) u127 127),(R (R (R Z1601 u93 93) u96 96) u127 127)⟩,⟨(R u57 Z2512 57),Z6124,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3656,Z6859,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z4030 u76 76),Z7085,(R (R Z188 u76 76) u84 84)⟩,⟨Z1046,(R Z4901 u76 76),Z1046,Z1046⟩,⟨Z1871,(R Z5611 u96 96),Z1871,Z1871⟩,⟨Z2884,Z6460,Z2884,Z2884⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R (R Z4418 u93 93) u127 127),(R Z7288 u116 116),(R u80 (R u71 Z368 71) 80)⟩,⟨(R Z1232 u96 96),(R Z5055 u127 127),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R u121 Z2126 121),Z5712,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z3199 126),Z6672,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z599,(R Z4647 u127 127),(R Z7603 u116 116),Z599⟩,⟨Z1398,Z5357,Z1398,Z1398⟩,⟨(R u112 Z2280 112),Z5960,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3458,Z6795,Z3458,Z3458⟩⟩,⟨⟨(R u65 Z849 65),(R Z4803 u76 76),(R Z7838 u116 116),(R u65 Z849 65)⟩,⟨(R u65 Z1704 65),Z5494,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2607 u116 116) u118 118),Z6184,(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩,⟨Z3715,(R Z6879 u116 116),Z3715,Z3715⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3733,Z6885,(R u1 Z6 1)⟩,⟨Z859,(R (R Z4809 u76 76) u117 117),Z859,Z859⟩,⟨Z1729,(R Z5502 u127 127),Z1729,Z1729⟩,⟨Z2619,(R Z6208 u99 99),Z2619,Z2619⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),(R (R Z4047 u76 76) u127 127),Z7098,(R (R Z193 u76 76) u84 84)⟩,⟨(R Z1072 u117 117),Z4926,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1894,(R (R Z5616 u96 96) u127 127),Z1894,Z1894⟩,⟨(R (R (R (R Z2925 u104 104) u116 116) u118 118) u128 128),Z6480,(R (R (R (R Z2925 u104 104) u116 116) u118 118) u128 128),(R (R (R (R Z2925 u104 104) u116 116) u118 118) u128 128)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4434 u96 96),(R Z7325 u99 99),(R u65 Z415 65)⟩,⟨(R u57 Z1242 57),Z5206,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2151,Z5738,Z2151,Z2151⟩,⟨(R u64 Z3219 64),(R Z6688 u104 104),(R u64 Z3219 64),(R u64 Z3219 64)⟩⟩,⟨⟨Z618,(R Z4692 u127 127),(R Z7617 u99 99),Z618⟩,⟨(R u20 Z1403 20),(R Z5372 u127 127),(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨Z2308,Z5980,Z2308,Z2308⟩,⟨Z3509,(R Z6801 u104 104),Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3783,Z6905,(R u65 Z27 65)⟩,⟨(R Z913 u84 84),(R (R (R Z4834 u76 76) u96 96) u117 117),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1755,(R Z5523 u93 93),Z1755,Z1755⟩,⟨Z2668,(R Z6268 u99 99),Z2668,Z2668⟩⟩,⟨⟨Z270,Z4248,Z7146,Z270⟩,⟨Z1108,(R Z4968 u93 93),Z1108,Z1108⟩,⟨Z1937,(R Z5640 u96 96),Z1937,Z1937⟩,⟨(R u121 Z2953 121),Z6532,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z472,(R (R Z4466 u96 96) u127 127),Z7501,Z472⟩,⟨Z1317,(R Z5241 u96 96),Z1317,Z1317⟩,⟨Z2186,Z5780,Z2186,Z2186⟩,⟨Z3323,Z6720,Z3323,Z3323⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4731 u127 127),Z7704,(R (R Z677 u30 30) u46 46)⟩,⟨(R (R Z1444 u76 76) u84 84),Z5405,(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨(R u126 Z2384 126),(R Z6022 u116 116),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3569,Z6821,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3840,(R Z6964 u99 99),(R u1 Z43 1)⟩,⟨(R u20 Z973 20),(R Z4857 u76 76),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1818,(R Z5561 u93 93),Z1818,Z1818⟩,⟨(R u20 Z2684 20),Z6372,(R u20 Z2684 20),(R u20 Z2684 20)⟩⟩,⟨⟨(R u71 Z318 71),Z4322,Z7203,(R u71 Z318 71)⟩,⟨(R u7 Z1141 7),Z4999,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1992 7),Z5661,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3018,Z6572,Z3018,Z3018⟩⟩,⟨⟨Z499,Z4554,(R Z7548 u99 99),Z499⟩,⟨Z1359,Z5301,Z1359,Z1359⟩,⟨Z2228,Z5814,Z2228,Z2228⟩,⟨Z3382,(R Z6741 u99 99),Z3382,Z3382⟩⟩,⟨⟨Z705,(R (R Z4750 u76 76) u127 127),(R (R Z7761 u104 104) u116 116),Z705⟩,⟨Z1557,(R Z5425 u93 93),Z1557,Z1557⟩,⟨(R u112 Z2429 112),Z6080,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3620,(R Z6846 u116 116),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z3995 u76 76) u93 93),(R Z7030 u104 104),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u20 Z989 20),(R (R Z4879 u76 76) u117 117),(R u20 Z989 20),(R u20 Z989 20)⟩,⟨Z1835,(R Z5592 u96 96),Z1835,Z1835⟩,⟨Z2842,Z6416,Z2842,Z2842⟩⟩,⟨⟨(R u7 Z335 7),(R Z4386 u93 93),Z7262,(R u7 Z335 7)⟩,⟨Z1182,Z5031,Z1182,Z1182⟩,⟨(R u57 Z2086 57),(R Z5698 u117 117),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3071,(R Z6632 u99 99),Z3071,Z3071⟩⟩,⟨⟨Z549,(R Z4607 u117 117),(R Z7590 u99 99),Z549⟩,⟨Z1386,(R Z5341 u96 96),Z1386,Z1386⟩,⟨Z2258,(R Z5861 u127 127),Z2258,Z2258⟩,⟨Z3439,Z6765,Z3439,Z3439⟩⟩,⟨⟨(R u71 Z751 71),(R Z4788 u76 76),(R Z7800 u99 99),(R u71 Z751 71)⟩,⟨Z1611,(R (R Z5442 u96 96) u127 127),Z1611,Z1611⟩,⟨(R u121 Z2547 121),(R Z6144 u99 99),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3672,(R Z6865 u99 99),Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3741,Z6890,(R u1 Z15 1)⟩,⟨(R u20 Z877 20),(R (R (R Z4813 u76 76) u93 93) u96 96),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1739,(R (R Z5509 u93 93) u96 96),Z1739,Z1739⟩,⟨Z2630,Z6224,Z2630,Z2630⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4084,(R Z7123 u104 104),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1076,Z4940,Z1076,Z1076⟩,⟨Z1899,(R (R Z5621 u96 96) u117 117),Z1899,Z1899⟩,⟨(R (R (R (R Z2930 u104 104) u116 116) u118 118) u128 128),Z6494,(R (R (R (R Z2930 u104 104) u116 116) u118 118) u128 128),(R (R (R (R Z2930 u104 104) u116 116) u118 118) u128 128)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4440 u96 96),(R Z7360 u116 116),(R u65 Z424 65)⟩,⟨(R u121 Z1270 121),(R Z5221 u127 127),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R Z2161 u46 46) u58 58),Z5755,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u64 (R u62 Z3265 62) 64),(R Z6696 u116 116),(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩⟩,⟨⟨Z625,Z4704,(R Z7632 u116 116),Z625⟩,⟨Z1407,(R Z5378 u117 117),Z1407,Z1407⟩,⟨(R (R Z2319 u46 46) u61 61),Z5990,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3519,Z6805,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3792,(R Z6912 u104 104),(R u65 Z31 65)⟩,⟨(R u20 Z921 20),(R Z4838 u76 76),(R u20 Z921 20),(R u20 Z921 20)⟩,⟨Z1759,(R (R Z5531 u93 93) u127 127),Z1759,Z1759⟩,⟨Z2672,Z6284,Z2672,Z2672⟩⟩,⟨⟨Z291,(R Z4264 u96 96),(R (R Z7153 u99 99) u104 104),Z291⟩,⟨Z1116,(R Z4979 u96 96),Z1116,Z1116⟩,⟨(R (R Z1971 u104 104) u118 118),(R Z5644 u96 96),(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨(R u121 Z2957 121),(R Z6542 u99 99),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z484,Z4480,(R Z7515 u99 99),Z484⟩,⟨Z1331,(R Z5245 u96 96),Z1331,Z1331⟩,⟨Z2191,(R Z5784 u117 117),Z2191,Z2191⟩,⟨Z3341,Z6725,Z3341,Z3341⟩⟩,⟨⟨(R u80 Z681 80),(R (R Z4737 u76 76) u93 93),(R Z7728 u116 116),(R u80 Z681 80)⟩,⟨Z1461,(R Z5411 u127 127),Z1461,Z1461⟩,⟨(R u126 Z2391 126),Z6032,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3575,(R Z6827 u116 116),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3861,Z6988,(R u65 Z63 65)⟩,⟨(R u20 Z977 20),(R Z4862 u76 76),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨Z1822,(R (R Z5576 u93 93) u127 127),Z1822,Z1822⟩,⟨(R (R Z2740 u54 54) u61 61),Z6380,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z322 71),Z4348,(R Z7220 u99 99),(R u71 Z322 71)⟩,⟨(R u7 Z1148 7),(R Z5008 u117 117),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u7 Z1997 7),Z5667,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z3022 57),Z6592,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z515,Z4568,Z7568,Z515⟩,⟨Z1365,Z5310,Z1365,Z1365⟩,⟨(R Z2239 u99 99),(R Z5827 u127 127),(R Z2239 u99 99),(R Z2239 u99 99)⟩,⟨Z3388,Z6745,Z3388,Z3388⟩⟩,⟨⟨(R u7 Z722 7),(R Z4772 u76 76),(R Z7771 u104 104),(R u7 Z722 7)⟩,⟨Z1568,(R Z5429 u93 93),Z1568,Z1568⟩,⟨(R u112 Z2481 112),(R Z6094 u116 116),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3641,(R Z6851 u104 104),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4006 u76 76),Z7044,(R u71 (R u65 Z126 65) 71)⟩,⟨(R u20 Z996 20),(R Z4892 u76 76),(R u20 Z996 20),(R u20 Z996 20)⟩,⟨Z1842,(R Z5596 u96 96),Z1842,Z1842⟩,⟨Z2858,(R Z6432 u104 104),Z2858,Z2858⟩⟩,⟨⟨(R u7 Z341 7),(R Z4400 u93 93),(R Z7267 u104 104),(R u7 Z341 7)⟩,⟨(R u20 Z1200 20),(R Z5035 u127 127),(R u20 Z1200 20),(R u20 Z1200 20)⟩,⟨(R u121 Z2112 121),(R Z5702 u117 117),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3107,(R Z6644 u99 99),Z3107,Z3107⟩⟩,⟨⟨Z556,Z4630,Z7594,Z556⟩,⟨Z1391,(R Z5346 u96 96),Z1391,Z1391⟩,⟨(R u112 Z2269 112),(R Z5868 u127 127),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3446,(R Z6772 u99 99),Z3446,Z3446⟩⟩,⟨⟨Z811,(R (R Z4795 u76 76) u117 117),(R (R Z7810 u104 104) u116 116),Z811⟩,⟨(R u1 Z1663 1),(R Z5463 u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2576,Z6160,Z2576,Z2576⟩,⟨Z3691,(R Z6869 u104 104),Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3756,(R Z6894 u99 99),(R u65 Z19 65)⟩,⟨Z897,(R (R (R Z4825 u76 76) u93 93) u127 127),Z897,Z897⟩,⟨Z1744,(R (R Z5513 u93 93) u96 96),Z1744,Z1744⟩,⟨Z2637,Z6238,Z2637,Z2637⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4119 u127 127),Z7129,(R u71 (R u65 Z232 65) 71)⟩,⟨Z1088,Z4949,Z1088,Z1088⟩,⟨(R Z1920 u117 117),(R Z5626 u96 96),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u57 Z2945 57),(R Z6508 u99 99),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z440,(R Z4451 u96 96),(R Z7379 u99 99),Z440⟩,⟨Z1288,(R (R Z5231 u93 93) u117 117),Z1288,Z1288⟩,⟨Z2169,Z5765,Z2169,Z2169⟩,⟨(R u64 (R u62 Z3277 62) 64),(R Z6710 u116 116),(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩⟩,⟨⟨Z647,(R Z4716 u117 117),(R Z7650 u116 116),Z647⟩,⟨(R u20 Z1411 20),Z5382,(R u20 Z1411 20),(R u20 Z1411 20)⟩,⟨Z2336,Z6000,Z2336,Z2336⟩,⟨Z3531,Z6809,Z3531,Z3531⟩⟩⟩,⟨⟨⟨Z35,Z3806,(R Z6925 u99 99),Z35⟩,⟨Z961,(R Z4846 u76 76),Z961,Z961⟩,⟨Z1763,(R Z5540 u93 93),Z1763,Z1763⟩,⟨(R u20 Z2676 20),Z6354,(R u20 Z2676 20),(R u20 Z2676 20)⟩⟩,⟨⟨Z295,Z4291,Z7159,Z295⟩,⟨(R Z1126 u118 118),(R Z4985 u96 96),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R Z1975 u118 118),(R (R Z5648 u96 96) u117 117),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u121 Z2961 121),Z6554,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R Z488 u76 76),Z4496,Z7522,(R Z488 u76 76)⟩,⟨Z1339,Z5260,Z1339,Z1339⟩,⟨Z2200,(R Z5788 u127 127),Z2200,Z2200⟩,⟨Z3355,(R Z6729 u116 116),Z3355,Z3355⟩⟩,⟨⟨Z687,(R Z4741 u76 76),(R Z7739 u116 116),Z687⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5416 u127 127),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2413,Z6052,Z2413,Z2413⟩,⟨Z3593,Z6835,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3868,(R Z6999 u116 116),(R u65 Z67 65)⟩,⟨(R u20 Z981 20),(R Z4866 u76 76),(R u20 Z981 20),(R u20 Z981 20)⟩,⟨Z1826,(R (R Z5581 u93 93) u117 117),Z1826,Z1826⟩,⟨(R Z2745 u61 61),Z6390,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4367 u127 127),Z7244,(R u71 Z327 71)⟩,⟨(R u71 Z1163 71),Z5016,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R Z2024 u99 99) u104 104),Z5678,(R (R Z2024 u99 99) u104 104),(R (R Z2024 u99 99) u104 104)⟩,⟨(R u57 Z3033 57),(R Z6602 u99 99),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z535,Z4582,Z7575,Z535⟩,⟨Z1372,Z5319,Z1372,Z1372⟩,⟨Z2244,(R Z5832 u117 117),Z2244,Z2244⟩,⟨Z3415,Z6754,Z3415,Z3415⟩⟩,⟨⟨(R u80 (R u71 Z736 71) 80),(R Z4778 u76 76),(R (R Z7780 u99 99) u116 116),(R u80 (R u71 Z736 71) 80)⟩,⟨Z1578,(R Z5433 u96 96),Z1578,Z1578⟩,⟨(R (R u112 (R Z2501 u104 104) 112) u128 128),Z6114,(R (R u112 (R Z2501 u104 104) 112) u128 128),(R (R u112 (R Z2501 u104 104) 112) u128 128)⟩,⟨Z3647,(R Z6856 u99 99),Z3647,Z3647⟩⟩⟩,⟨⟨⟨Z159,(R Z4014 u76 76),Z7064,Z159⟩,⟨Z1038,(R (R Z4897 u76 76) u127 127),Z1038,Z1038⟩,⟨(R (R (R Z1867 u99 99) u104 104) u116 116),(R (R Z5607 u96 96) u127 127),(R (R (R Z1867 u99 99) u104 104) u116 116),(R (R (R Z1867 u99 99) u104 104) u116 116)⟩,⟨(R (R Z2875 u117 117) u127 127),Z6448,(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4409 u93 93),(R Z7278 u104 104),(R u71 Z363 71)⟩,⟨(R (R Z1229 u84 84) u96 96),Z5048,(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨(R u121 Z2121 121),(R Z5706 u127 127),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R (R Z3123 u116 116) u128 128),(R Z6656 u104 104),(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩⟩,⟨⟨Z566,Z4644,Z7599,Z566⟩,⟨Z1395,(R Z5350 u96 96),Z1395,Z1395⟩,⟨(R u112 Z2274 112),(R Z5872 u127 127),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3452,Z6776,Z3452,Z3452⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4799 u76 76) u93 93),(R (R (R Z7825 u99 99) u104 104) u116 116),(R u65 Z843 65)⟩,⟨(R u65 Z1694 65),Z5473,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6168,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3710,(R Z6874 u104 104),Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3776,Z6898,(R u65 Z23 65)⟩,⟨Z909,(R (R Z4829 u76 76) u96 96),Z909,Z909⟩,⟨Z1751,(R (R Z5518 u93 93) u96 96),Z1751,Z1751⟩,⟨(R (R Z2663 u99 99) u116 116),Z6252,(R (R Z2663 u99 99) u116 116),(R (R Z2663 u99 99) u116 116)⟩⟩,⟨⟨Z265,(R Z4203 u96 96),(R Z7135 u116 116),Z265⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z4953 u96 96),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1924,(R Z5630 u96 96),Z1924,Z1924⟩,⟨(R u121 Z2949 121),Z6518,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z459,(R Z4459 u96 96),Z7490,Z459⟩,⟨(R Z1312 u58 58),(R Z5236 u96 96),(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨Z2177,Z5776,Z2177,Z2177⟩,⟨Z3319,Z6715,Z3319,Z3319⟩⟩,⟨⟨Z652,Z4724,Z7688,Z652⟩,⟨Z1424,Z5392,Z1424,Z1424⟩,⟨Z2346,(R Z6010 u104 104),Z2346,Z2346⟩,⟨Z3563,(R Z6816 u116 116),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3830,(R Z6957 u116 116),(R u1 Z39 1)⟩,⟨(R Z968 u84 84),(R Z4850 u76 76),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1787,(R Z5551 u93 93),Z1787,Z1787⟩,⟨Z2680,Z6362,Z2680,Z2680⟩⟩,⟨⟨(R u7 Z304 7),(R Z4311 u127 127),Z7175,(R u7 Z304 7)⟩,⟨(R u7 Z1132 7),Z4991,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1984 7),(R (R Z5652 u96 96) u127 127),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6562 u116 116),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R Z492 u76 76),(R Z4510 u127 127),Z7535,(R Z492 u76 76)⟩,⟨Z1347,Z5282,Z1347,Z1347⟩,⟨Z2213,(R Z5795 u127 127),Z2213,Z2213⟩,⟨Z3375,Z6737,Z3375,Z3375⟩⟩,⟨⟨(R u80 Z692 80),(R Z4746 u76 76),(R (R Z7752 u99 99) u116 116),(R u80 Z692 80)⟩,⟨(R (R Z1547 u93 93) u96 96),(R Z5420 u93 93),(R (R Z1547 u93 93) u96 96),(R (R Z1547 u93 93) u96 96)⟩,⟨(R Z2425 u48 48),Z6062,(R Z2425 u48 48),(R Z2425 u48 48)⟩,⟨Z3610,Z6840,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z3976 u76 76),(R (R Z7020 u99 99) u116 116),(R u65 Z71 65)⟩,⟨(R u20 Z985 20),(R (R Z4872 u76 76) u117 117),(R u20 Z985 20),(R u20 Z985 20)⟩,⟨Z1830,(R Z5587 u96 96),Z1830,Z1830⟩,⟨Z2830,Z6404,Z2830,Z2830⟩⟩,⟨⟨(R u71 Z331 71),(R Z4376 u93 93),Z7253,(R u71 Z331 71)⟩,⟨(R u71 Z1171 71),(R Z5020 u127 127),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2053,Z5693,Z2053,Z2053⟩,⟨(R u121 Z3048 121),Z6616,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R Z543 u76 76),Z4592,(R Z7581 u99 99),(R Z543 u76 76)⟩,⟨Z1377,(R (R Z5336 u93 93) u117 117),Z1377,Z1377⟩,⟨Z2251,Z5854,Z2251,Z2251⟩,⟨Z3427,(R Z6759 u104 104),Z3427,Z3427⟩⟩,⟨⟨(R u71 Z745 71),(R Z4784 u76 76),Z7793,(R u71 Z745 71)⟩,⟨(R (R (R Z1602 u93 93) u96 96) u127 127),(R Z5438 u96 96),(R (R (R Z1602 u93 93) u96 96) u127 127),(R (R (R Z1602 u93 93) u96 96) u127 127)⟩,⟨(R u57 Z2518 57),Z6126,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3661,Z6860,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),(R Z4032 u76 76),Z7086,(R Z189 u76 76)⟩,⟨Z1047,(R (R Z4902 u76 76) u127 127),Z1047,Z1047⟩,⟨Z1876,(R Z5612 u96 96),Z1876,Z1876⟩,⟨Z2885,Z6464,Z2885,Z2885⟩⟩,⟨⟨Z387,(R (R Z4419 u93 93) u127 127),Z7309,Z387⟩,⟨(R (R Z1233 u84 84) u96 96),(R Z5056 u127 127),(R (R Z1233 u84 84) u96 96),(R (R Z1233 u84 84) u96 96)⟩,⟨(R u121 Z2128 121),Z5715,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 Z3205 126),(R Z6676 u104 104),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z602,(R Z4648 u127 127),Z7604,Z602⟩,⟨(R u20 Z1399 20),Z5361,(R u20 Z1399 20),(R u20 Z1399 20)⟩,⟨Z2282,Z5964,Z2282,Z2282⟩,⟨Z3500,Z6796,Z3500,Z3500⟩⟩,⟨⟨(R u65 Z851 65),(R Z4804 u76 76),(R (R Z7844 u104 104) u116 116),(R u65 Z851 65)⟩,⟨Z1712,Z5496,Z1712,Z1712⟩,⟨(R (R Z2608 u116 116) u118 118),Z6188,(R (R Z2608 u116 116) u118 118),(R (R Z2608 u116 116) u118 118)⟩,⟨Z3716,Z6880,Z3716,Z3716⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3737,Z6887,(R u1 Z7 1)⟩,⟨Z864,(R Z4810 u76 76),Z864,Z864⟩,⟨Z1734,(R (R Z5505 u117 117) u127 127),Z1734,Z1734⟩,⟨Z2620,Z6212,Z2620,Z2620⟩⟩,⟨⟨Z194,Z4060,(R Z7105 u116 116),Z194⟩,⟨(R (R Z1073 u93 93) u117 117),Z4927,(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨Z1895,(R Z5617 u96 96),Z1895,Z1895⟩,⟨(R (R (R Z2926 u116 116) u118 118) u128 128),Z6484,(R (R (R Z2926 u116 116) u118 118) u128 128),(R (R (R Z2926 u116 116) u118 118) u128 128)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4435 u96 96),Z7326,(R u65 Z418 65)⟩,⟨(R u57 Z1244 57),(R Z5207 u127 127),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R (R Z2157 u46 46) u58 58),Z5741,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u64 Z3220 64),Z6690,(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨Z620,(R Z4696 u117 117),(R Z7621 u116 116),Z620⟩,⟨Z1404,Z5373,Z1404,Z1404⟩,⟨Z2310,Z5984,Z2310,Z2310⟩,⟨Z3512,Z6802,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3784,Z6906,(R u65 Z28 65)⟩,⟨(R Z914 u84 84),(R (R Z4835 u76 76) u96 96),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z1756,(R Z5524 u93 93),Z1756,Z1756⟩,⟨Z2669,Z6272,Z2669,Z2669⟩⟩,⟨⟨Z271,(R Z4251 u127 127),(R Z7147 u104 104),Z271⟩,⟨Z1110,(R Z4969 u93 93),Z1110,Z1110⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5641 u96 96),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u121 Z2954 121),Z6534,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z473,(R (R Z4467 u96 96) u127 127),(R Z7510 u116 116),Z473⟩,⟨Z1325,(R Z5242 u96 96),Z1325,Z1325⟩,⟨Z2187,Z5781,Z2187,Z2187⟩,⟨Z3326,Z6722,Z3326,Z3326⟩⟩,⟨⟨(R (R (R Z678 u16 16) u30 30) u46 46),(R Z4732 u127 127),(R (R Z7716 u99 99) u116 116),(R (R (R Z678 u16 16) u30 30) u46 46)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u96 96),Z5406,(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R (R Z1445 u76 76) u84 84) u96 96)⟩,⟨(R u126 (R u112 Z2386 112) 126),(R Z6024 u116 116),(R u126 (R u112 Z2386 112) 126),(R u126 (R u112 Z2386 112) 126)⟩,⟨Z3570,(R Z6822 u99 99),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3854,(R Z6969 u116 116),(R u1 Z44 1)⟩,⟨(R u20 Z974 20),(R (R Z4858 u76 76) u127 127),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z1819,(R (R Z5562 u93 93) u117 117),Z1819,Z1819⟩,⟨(R u20 Z2685 20),(R Z6374 u99 99),(R u20 Z2685 20),(R u20 Z2685 20)⟩⟩,⟨⟨(R u71 Z319 71),Z4334,Z7204,(R u71 Z319 71)⟩,⟨(R u7 Z1143 7),Z5000,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1993 7),(R Z5662 u127 127),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z3019 57),(R Z6576 u99 99),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z500,Z4558,(R (R Z7550 u99 99) u116 116),Z500⟩,⟨Z1362,(R Z5302 u127 127),Z1362,Z1362⟩,⟨(R Z2236 u99 99),(R Z5815 u127 127),(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨Z3384,Z6742,Z3384,Z3384⟩⟩,⟨⟨(R u7 Z716 7),(R Z4768 u76 76),(R Z7764 u116 116),(R u7 Z716 7)⟩,⟨Z1560,(R Z5426 u93 93),Z1560,Z1560⟩,⟨(R u112 Z2432 112),(R Z6084 u104 104),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3632,Z6848,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z3999 u76 76) u96 96),(R Z7032 u116 116),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u20 Z990 20),(R Z4881 u76 76),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z1836,(R Z5593 u96 96),Z1836,Z1836⟩,⟨Z2849,Z6420,Z2849,Z2849⟩⟩,⟨⟨(R u7 Z337 7),(R Z4387 u93 93),(R Z7263 u116 116),(R u7 Z337 7)⟩,⟨(R u20 Z1193 20),(R Z5032 u117 117),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R u57 Z2089 57),Z5699,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u64 Z3088 64),(R (R Z6634 u99 99) u104 104),(R u64 Z3088 64),(R u64 Z3088 64)⟩⟩,⟨⟨Z550,Z4614,Z7591,Z550⟩,⟨Z1388,(R Z5342 u96 96),Z1388,Z1388⟩,⟨Z2262,(R Z5862 u127 127),Z2262,Z2262⟩,⟨Z3441,Z6766,Z3441,Z3441⟩⟩,⟨⟨(R u112 (R u80 Z788 80) 112),(R Z4791 u76 76),(R (R Z7801 u99 99) u116 116),(R u112 (R u80 Z788 80) 112)⟩,⟨(R u64 Z1615 64),Z5443,(R u64 Z1615 64),(R u64 Z1615 64)⟩,⟨(R u121 Z2548 121),Z6148,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3677,(R Z6866 u99 99),Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3750,Z6891,(R u1 Z16 1)⟩,⟨(R u20 Z879 20),(R (R Z4816 u76 76) u93 93),(R u20 Z879 20),(R u20 Z879 20)⟩,⟨Z1740,(R (R Z5510 u93 93) u96 96),Z1740,Z1740⟩,⟨Z2632,(R Z6226 u116 116),Z2632,Z2632⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4086,Z7124,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1077,Z4944,Z1077,Z1077⟩,⟨Z1902,(R Z5622 u96 96),Z1902,Z1902⟩,⟨(R u57 Z2939 57),Z6500,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4447 u96 96),(R Z7363 u99 99),(R u65 Z427 65)⟩,⟨(R u121 Z1271 121),(R (R Z5222 u93 93) u96 96),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R Z2162 u46 46) u58 58),Z5758,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u64 (R u62 Z3266 62) 64),Z6698,(R u64 (R u62 Z3266 62) 64),(R u64 (R u62 Z3266 62) 64)⟩⟩,⟨⟨Z626,(R Z4707 u127 127),Z7634,Z626⟩,⟨(R u20 Z1408 20),Z5379,(R u20 Z1408 20),(R u20 Z1408 20)⟩,⟨(R (R Z2320 u46 46) u61 61),Z5992,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3521,Z6806,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3801,Z6913,(R u65 Z32 65)⟩,⟨(R u20 Z926 20),(R Z4839 u76 76),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1760,(R Z5534 u93 93),Z1760,Z1760⟩,⟨(R u20 Z2673 20),(R Z6288 u116 116),(R u20 Z2673 20),(R u20 Z2673 20)⟩⟩,⟨⟨Z292,Z4267,(R Z7154 u99 99),Z292⟩,⟨Z1119,(R Z4981 u96 96),Z1119,Z1119⟩,⟨(R Z1972 u104 104),(R Z5645 u96 96),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u121 Z2958 121),(R Z6544 u99 99),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z485,Z4484,Z7516,Z485⟩,⟨Z1336,(R (R Z5246 u96 96) u127 127),Z1336,Z1336⟩,⟨Z2193,(R (R Z5785 u117 117) u127 127),Z2193,Z2193⟩,⟨Z3351,(R Z6726 u104 104),Z3351,Z3351⟩⟩,⟨⟨(R u80 Z682 80),(R (R Z4738 u76 76) u96 96),(R Z7732 u116 116),(R u80 Z682 80)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5413 u117 117),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u126 Z2393 126),Z6036,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3579,Z6829,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3862,(R Z6990 u116 116),(R u65 Z64 65)⟩,⟨(R u20 Z978 20),(R Z4863 u76 76),(R u20 Z978 20),(R u20 Z978 20)⟩,⟨Z1823,(R (R Z5577 u93 93) u117 117),Z1823,Z1823⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z6382 u104 104),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z324 71),Z4350,Z7223,(R u71 Z324 71)⟩,⟨(R u7 Z1149 7),Z5010,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2018 71),(R Z5668 u117 117),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z3029 57),(R Z6596 u116 116),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z517,Z4570,Z7569,Z517⟩,⟨Z1366,(R Z5311 u127 127),Z1366,Z1366⟩,⟨(R Z2240 u99 99),(R Z5828 u117 117),(R Z2240 u99 99),(R Z2240 u99 99)⟩,⟨Z3390,(R Z6746 u116 116),Z3390,Z3390⟩⟩,⟨⟨(R u7 Z723 7),(R Z4774 u76 76),Z7772,(R u7 Z723 7)⟩,⟨Z1571,(R (R Z5430 u93 93) u127 127),Z1571,Z1571⟩,⟨(R u112 (R u80 Z2484 80) 112),Z6100,(R u112 (R u80 Z2484 80) 112),(R u112 (R u80 Z2484 80) 112)⟩,⟨Z3642,Z6852,Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z141,(R Z4010 u76 76),(R Z7046 u99 99),Z141⟩,⟨Z1023,(R (R Z4893 u76 76) u127 127),Z1023,Z1023⟩,⟨Z1859,(R (R Z5597 u96 96) u127 127),Z1859,Z1859⟩,⟨(R (R Z2872 u117 117) u127 127),Z6440,(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4402 u93 93),(R Z7270 u116 116),(R u7 Z344 7)⟩,⟨Z1206,Z5045,Z1206,Z1206⟩,⟨(R u121 Z2115 121),(R Z5703 u117 117),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R Z3118 u116 116) u128 128),(R (R Z6646 u99 99) u116 116),(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨Z560,(R Z4635 u117 117),(R Z7595 u116 116),Z560⟩,⟨Z1392,(R Z5347 u96 96),Z1392,Z1392⟩,⟨Z2270,(R Z5869 u117 117),Z2270,Z2270⟩,⟨Z3447,Z6773,Z3447,Z3447⟩⟩,⟨⟨(R u1 Z817 1),(R Z4796 u76 76),(R Z7822 u99 99),(R u1 Z817 1)⟩,⟨(R u1 Z1666 1),Z5464,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2581 u54 54) u58 58),(R Z6162 u116 116),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3696,Z6870,Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3757,Z6895,(R u65 Z20 65)⟩,⟨Z899,(R (R Z4826 u76 76) u96 96),Z899,Z899⟩,⟨Z1746,(R (R Z5515 u93 93) u96 96),Z1746,Z1746⟩,⟨(R (R Z2660 u99 99) u116 116),Z6240,(R (R Z2660 u99 99) u116 116),(R (R Z2660 u99 99) u116 116)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4191,(R Z7130 u99 99),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R Z1098 u30 30) u54 54),Z4950,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R Z1921 u117 117),(R Z5627 u96 96),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u57 Z2946 57),Z6512,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z452,(R Z4452 u96 96),Z7384,Z452⟩,⟨Z1302,(R Z5233 u93 93),Z1302,Z1302⟩,⟨Z2171,Z5766,Z2171,Z2171⟩,⟨(R u64 (R u62 Z3279 62) 64),(R Z6712 u116 116),(R u64 (R u62 Z3279 62) 64),(R u64 (R u62 Z3279 62) 64)⟩⟩,⟨⟨(R Z649 u93 93),(R (R Z4718 u117 117) u127 127),Z7652,(R Z649 u93 93)⟩,⟨(R u20 Z1412 20),Z5388,(R u20 Z1412 20),(R u20 Z1412 20)⟩,⟨Z2342,(R Z6002 u99 99),Z2342,Z2342⟩,⟨Z3533,(R Z6811 u99 99),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3808,Z6928,(R u1 Z36 1)⟩,⟨(R Z964 u84 84),(R Z4847 u76 76),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1764,(R (R Z5541 u93 93) u127 127),Z1764,Z1764⟩,⟨Z2677,Z6356,Z2677,Z2677⟩⟩,⟨⟨Z296,Z4294,(R Z7163 u104 104),Z296⟩,⟨(R Z1127 u118 118),(R Z4986 u96 96),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R (R Z1976 u104 104) u118 118),(R (R (R Z5649 u96 96) u117 117) u127 127),(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,⟨(R u121 Z2962 121),Z6556,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R Z489 u76 76),Z4502,Z7527,(R Z489 u76 76)⟩,⟨Z1340,Z5265,Z1340,Z1340⟩,⟨Z2204,Z5791,Z2204,Z2204⟩,⟨Z3359,Z6731,Z3359,Z3359⟩⟩,⟨⟨(R u80 Z689 80),(R Z4742 u76 76),(R Z7741 u99 99),(R u80 Z689 80)⟩,⟨(R u126 Z1544 126),(R Z5417 u127 127),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2415,Z6056,Z2415,Z2415⟩,⟨Z3594,(R Z6837 u116 116),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3875,Z7001,(R u65 Z68 65)⟩,⟨(R u20 Z982 20),(R (R Z4867 u76 76) u127 127),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z1827,(R (R (R Z5583 u93 93) u117 117) u127 127),Z1827,Z1827⟩,⟨Z2825,Z6392,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4371 u93 93) u96 96),(R Z7246 u116 116),(R u71 Z328 71)⟩,⟨(R u71 Z1165 71),(R Z5017 u117 117),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2042,(R Z5679 u127 127),Z2042,Z2042⟩,⟨(R u57 Z3034 57),(R Z6604 u99 99),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z538,Z4584,(R Z7576 u116 116),Z538⟩,⟨Z1373,(R Z5326 u127 127),Z1373,Z1373⟩,⟨Z2245,(R (R Z5834 u117 117) u127 127),Z2245,Z2245⟩,⟨Z3422,Z6755,Z3422,Z3422⟩⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R Z4779 u76 76),(R Z7787 u104 104),(R u80 (R u71 Z739 71) 80)⟩,⟨Z1579,(R Z5434 u96 96),Z1579,Z1579⟩,⟨Z2507,Z6116,Z2507,Z2507⟩,⟨Z3649,Z6857,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),(R Z4016 u76 76),Z7083,(R u20 Z161 20)⟩,⟨Z1041,(R (R Z4899 u76 76) u117 117),Z1041,Z1041⟩,⟨(R (R (R Z1869 u99 99) u104 104) u116 116),(R Z5608 u96 96),(R (R (R Z1869 u99 99) u104 104) u116 116),(R (R (R Z1869 u99 99) u104 104) u116 116)⟩,⟨(R (R Z2877 u117 117) u127 127),Z6452,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),(R Z4411 u93 93),(R Z7283 u104 104),(R u80 (R u71 Z365 71) 80)⟩,⟨(R (R Z1230 u84 84) u96 96),(R Z5050 u127 127),(R (R Z1230 u84 84) u96 96),(R (R Z1230 u84 84) u96 96)⟩,⟨(R u121 Z2123 121),(R Z5707 u127 127),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6664,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R Z569 u16 16),(R Z4645 u127 127),Z7601,(R Z569 u16 16)⟩,⟨(R u20 Z1396 20),(R (R Z5351 u96 96) u127 127),(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨Z2276,Z5954,Z2276,Z2276⟩,⟨Z3454,Z6793,Z3454,Z3454⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4800 u76 76) u96 96),(R (R Z7828 u99 99) u116 116),(R u65 Z845 65)⟩,⟨(R u65 Z1695 65),(R Z5480 u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2586 u54 54) u58 58),Z6172,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3712,(R Z6875 u104 104),Z3712,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3778,(R Z6899 u116 116),(R u65 Z24 65)⟩,⟨Z910,(R (R Z4830 u76 76) u96 96),Z910,Z910⟩,⟨Z1752,(R (R Z5519 u93 93) u96 96),Z1752,Z1752⟩,⟨(R (R Z2664 u99 99) u116 116),Z6256,(R (R Z2664 u99 99) u116 116),(R (R Z2664 u99 99) u116 116)⟩⟩,⟨⟨Z267,Z4215,Z7141,Z267⟩,⟨Z1103,Z4956,Z1103,Z1103⟩,⟨Z1925,(R (R Z5631 u96 96) u127 127),Z1925,Z1925⟩,⟨(R u121 Z2950 121),Z6524,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z461,(R Z4462 u96 96),Z7491,Z461⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z5237 u96 96),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2180,Z5777,Z2180,Z2180⟩,⟨Z3320,Z6717,Z3320,Z3320⟩⟩,⟨⟨Z657,(R Z4725 u127 127),(R Z7695 u116 116),Z657⟩,⟨(R (R (R Z1441 u76 76) u84 84) u96 96),Z5394,(R (R (R Z1441 u76 76) u84 84) u96 96),(R (R (R Z1441 u76 76) u84 84) u96 96)⟩,⟨(R u126 (R u112 Z2377 112) 126),(R Z6012 u104 104),(R u126 (R u112 Z2377 112) 126),(R u126 (R u112 Z2377 112) 126)⟩,⟨Z3564,Z6817,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3833,Z6959,(R u1 Z40 1)⟩,⟨Z969,(R Z4851 u76 76),Z969,Z969⟩,⟨Z1788,(R (R Z5555 u93 93) u117 117),Z1788,Z1788⟩,⟨(R u20 Z2681 20),Z6364,(R u20 Z2681 20),(R u20 Z2681 20)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4312 u127 127),Z7179,(R u7 Z315 7)⟩,⟨(R u7 Z1135 7),Z4992,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1986 7),Z5653,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6564 u116 116),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z493,Z4518,(R Z7537 u116 116),Z493⟩,⟨Z1349,(R Z5284 u127 127),Z1349,Z1349⟩,⟨Z2219,Z5809,Z2219,Z2219⟩,⟨Z3376,Z6738,Z3376,Z3376⟩⟩,⟨⟨(R u80 Z693 80),(R (R Z4747 u76 76) u117 117),(R Z7753 u99 99),(R u80 Z693 80)⟩,⟨Z1553,(R Z5421 u93 93),Z1553,Z1553⟩,⟨(R Z2426 u48 48),Z6068,(R Z2426 u48 48),(R Z2426 u48 48)⟩,⟨Z3611,(R Z6841 u99 99),Z3611,Z3611⟩⟩⟩,⟨⟨⟨Z88,(R Z3983 u76 76),(R Z7022 u104 104),Z88⟩,⟨(R u20 Z986 20),(R Z4873 u76 76),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨Z1831,(R Z5588 u96 96),Z1831,Z1831⟩,⟨Z2832,Z6408,Z2832,Z2832⟩⟩,⟨⟨(R u71 Z332 71),(R Z4380 u93 93),(R Z7255 u116 116),(R u71 Z332 71)⟩,⟨(R u71 Z1172 71),Z5021,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2054 u48 48),Z5695,(R Z2054 u48 48),(R Z2054 u48 48)⟩,⟨(R u121 Z3058 121),Z6620,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R Z544 u76 76),Z4602,(R Z7586 u116 116),(R Z544 u76 76)⟩,⟨Z1379,(R Z5338 u93 93),Z1379,Z1379⟩,⟨Z2252,Z5855,Z2252,Z2252⟩,⟨Z3428,Z6760,Z3428,Z3428⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z4785 u76 76) u93 93),(R Z7796 u116 116),(R u71 Z746 71)⟩,⟨(R (R (R Z1603 u93 93) u96 96) u127 127),(R (R Z5439 u96 96) u117 117),(R (R (R Z1603 u93 93) u96 96) u127 127),(R (R (R Z1603 u93 93) u96 96) u127 127)⟩,⟨(R u121 Z2535 121),Z6128,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3663,(R Z6861 u116 116),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z4039 u76 76),(R Z7090 u104 104),(R Z190 u84 84)⟩,⟨Z1049,(R (R Z4903 u76 76) u127 127),Z1049,Z1049⟩,⟨Z1879,(R (R Z5613 u96 96) u117 117),Z1879,Z1879⟩,⟨(R u64 Z2886 64),(R Z6468 u99 99),(R u64 Z2886 64),(R u64 Z2886 64)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4420 u93 93) u127 127),Z7320,(R u1 Z389 1)⟩,⟨(R (R Z1234 u84 84) u96 96),(R Z5195 u96 96),(R (R Z1234 u84 84) u96 96),(R (R Z1234 u84 84) u96 96)⟩,⟨Z2131,(R Z5716 u127 127),Z2131,Z2131⟩,⟨(R u126 Z3206 126),(R Z6680 u104 104),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z606,Z4676,(R Z7612 u99 99),Z606⟩,⟨Z1400,(R Z5362 u127 127),Z1400,Z1400⟩,⟨(R u112 Z2285 112),Z5968,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3501,Z6797,Z3501,Z3501⟩⟩,⟨⟨(R u65 Z853 65),(R Z4805 u76 76),(R (R Z7846 u104 104) u116 116),(R u65 Z853 65)⟩,⟨Z1723,Z5497,Z1723,Z1723⟩,⟨(R Z2611 u118 118),Z6192,(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3718,(R Z6881 u116 116),Z3718,Z3718⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37118 ok37118)
