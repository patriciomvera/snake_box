import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s41627 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3506477) (lf 1044926379995037734) (lf 90117)) (node (lf 6375596055) (lf 963864884028997672) (lf 6375596055) (lf 6375596055)) (node (lf 96111964126363120197550110) (lf 128657893703776) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 12913153249393756520526) (lf 6789068428839538032652) (lf 12913153249393756520526) (lf 12913153249393756520526))) (node (node (lf 614411) (lf 3490139) (lf 999910174259544138) (lf 614411)) (node (lf 10847144912193109426215) (lf 102266124582956) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 6912925769) (lf 1130514567211335702) (lf 6912925769) (lf 6912925769)) (node (lf 6913024039) (lf 7231817312605183361044) (lf 6913024039) (lf 6913024039))) (node (node (lf 1543675923) (lf 1008900880973791243) (lf 1543675923) (lf 1543675923)) (node (lf 4228259887) (lf 1080963973643763766) (lf 4228259887) (lf 4228259887)) (node (lf 1495237412451287052) (lf 138000521101360) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 7584211025) (lf 855766398478565398) (lf 7584211025) (lf 7584211025))) (node (node (lf 50029859676187) (lf 1080989263955099748) (lf 50029859676187) (lf 50029859676187)) (node (lf 846777897163456660) (lf 1080983764853276736) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 120960574963908) (lf 693629115311538184) (lf 120960574963908) (lf 120960574963908)) (node (lf 3178761) (lf 7453232293481722200100) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1138823) (lf 3359035) (lf 7010591507102250238000) (lf 1138823)) (node (lf 10625612834976808796176) (lf 1008906378532012072) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 4362592289) (lf 1130493675550572552) (lf 4362592289) (lf 4362592289)) (node (lf 1004422578034032798) (lf 6125012663782550487052) (lf 1004422578034032798) (lf 1004422578034032798))) (node (node (lf 6346382602072256233604) (lf 3408231) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 57728185999399) (lf 11543560236) (lf 57728185999399) (lf 57728185999399)) (node (lf 7047028745) (lf 137999044771866) (lf 7047028745) (lf 7047028745)) (node (lf 13282160193960348811304) (lf 6789149498030877360148) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 10182981046450943836164) (lf 1080963975187660854) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 35737416622121) (lf 12214648886) (lf 35737416622121) (lf 35737416622121)) (node (lf 663631) (lf 138001863278660) (lf 663631) (lf 663631)) (node (lf 679987) (lf 6789149501329412243482) (lf 679987) (lf 679987))) (node (node (lf 120409073885339) (lf 1026906483658653724) (lf 120409073885339) (lf 120409073885339)) (node (lf 101717107859607) (lf 8412679177889687191624) (lf 101717107859607) (lf 101717107859607)) (node (lf 135804653068439) (lf 747672310840082440) (lf 135804653068439) (lf 135804653068439)) (node (lf 3293455) (lf 792723700276658212) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1409392645) (lf 3211591) (lf 999895880608448560) (lf 1409392645)) (node (lf 11208532131) (lf 954873077803057192) (lf 11208532131) (lf 11208532131)) (node (lf 46734412161093) (lf 1130491476795719692) (lf 46734412161093) (lf 46734412161093)) (node (lf 15101296800) (lf 6789140486433576091660) (lf 15101296800) (lf 15101296800))) (node (node (lf 1302673) (lf 3359091) (lf 1302673) (lf 1302673)) (node (lf 89464347826477860678565896) (lf 1080962874132135988) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 15570903176) (lf 1130494776941264932) (lf 15570903176) (lf 15570903176)) (node (lf 1126030764498763978) (lf 909808493958610964) (lf 1126030764498763978) (lf 1126030764498763978))) (node (node (lf 7822230220957683957892) (lf 125353654517824) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 131953275027600) (lf 116560715481146) (lf 131953275027600) (lf 131953275027600)) (node (lf 101553310987325458780586000) (lf 5460866824533992112136) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 7986667575) (lf 6125057710773940551712) (lf 7986667575) (lf 7986667575))) (node (node (lf 1279038238836817932) (lf 8043618171436002656284) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 35737953558569) (lf 131955086458956) (lf 35737953558569) (lf 35737953558569)) (node (lf 52232909905947) (lf 7010591485112017682440) (lf 52232909905947) (lf 52232909905947)) (node (lf 3326235) (lf 999889283538616356) (lf 3326235) (lf 3326235)))) (node (node (node (lf 7231862348606289805445) (lf 3244369) (lf 1071957873766629432) (lf 7231862348606289805445)) (node (lf 99517413499013) (lf 14630469672) (lf 99517413499013) (lf 99517413499013)) (node (lf 125908377215173) (lf 1130500273425743892) (lf 125908377215173) (lf 125908377215173)) (node (lf 1603338648727093284) (lf 828739302619283468) (lf 1603338648727093284) (lf 1603338648727093284))) (node (node (lf 3288473613) (lf 94560953106443) (lf 3288473613) (lf 3288473613)) (node (lf 103915728511141) (lf 131953475846196) (lf 103915728511141) (lf 103915728511141)) (node (lf 120410416439491) (lf 1130525563401519142) (lf 120410416439491) (lf 120410416439491)) (node (lf 61030076833871) (lf 7453232285785140805654) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 12416376981) (lf 117656804704342) (lf 12416376981) (lf 12416376981)) (node (lf 1482805) (lf 1008916274136809536) (lf 1482805) (lf 1482805)) (node (lf 14698602707) (lf 8559955857719852957704) (lf 14698602707) (lf 14698602707)) (node (lf 1941725) (lf 828750297735561248) (lf 1941725) (lf 1941725))) (node (node (lf 121506572181645) (lf 8265123215508996046876) (lf 121506572181645) (lf 121506572181645)) (node (lf 9224227824150620029082) (lf 8855464093750886432854) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 9224371956933029609626) (lf 909801896888844296) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3211559) (lf 7010591501604692099110) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 155659) (lf 3309873) (lf 1071947978161979430) (lf 155659)) (node (lf 12819112095) (lf 11543085096) (lf 12819112095) (lf 12819112095)) (node (lf 105015911309487) (lf 15301656676) (lf 105015911309487) (lf 105015911309487)) (node (lf 12913148743045081579550) (lf 666609716033650700) (lf 12913148743045081579550) (lf 12913148743045081579550))) (node (node (lf 1155085) (lf 3244383) (lf 127550328864848) (lf 1155085)) (node (lf 95668720124038) (lf 11543248940) (lf 95668720124038) (lf 95668720124038)) (node (lf 1468229559387799624) (lf 1130531059885998102) (lf 1468229559387799624) (lf 1468229559387799624)) (node (lf 108203214782563847118798886) (lf 6125039689778361270292) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 10403094675) (lf 11543085067) (lf 10403094675) (lf 10403094675)) (node (lf 7449468971) (lf 8265096208204882935862) (lf 7449468971) (lf 7449468971)) (node (lf 121509793849485) (lf 1130507972423172152) (lf 121509793849485) (lf 121509793849485)) (node (lf 62129454063665) (lf 6051252716781923729434) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 50029859659795) (lf 131950455947366) (lf 50029859659795) (lf 50029859659795)) (node (lf 34638441930775) (lf 1080987063388209216) (lf 34638441930775) (lf 34638441930775)) (node (lf 120960574849172) (lf 6493992579054663139336) (lf 120960574849172) (lf 120960574849172)) (node (lf 3293449) (lf 792723697592254500) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1204363) (lf 3506491) (lf 828759094365454384) (lf 1204363)) (node (lf 10625756967207516209168) (lf 981886979388424232) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 565315) (lf 1130504670667014152) (lf 565315) (lf 565315)) (node (lf 6510338129) (lf 7231817308207136849932) (lf 6510338129) (lf 6510338129))) (node (node (lf 7527046286980775231620) (lf 3359083) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 57727649128485) (lf 819754092523339828) (lf 57727649128485) (lf 57727649128485)) (node (lf 57730333745221) (lf 1130493677161185312) (lf 57730333745221) (lf 57730333745221)) (node (lf 16175145161) (lf 81369229508628) (lf 16175145161) (lf 16175145161))) (node (node (lf 14295408787) (lf 12214951990) (lf 14295408787) (lf 14295408787)) (node (lf 62126769446957) (lf 954865381221597242) (lf 62126769446957) (lf 62126769446957)) (node (lf 6375989323) (lf 138002265997386) (lf 6375989323) (lf 6375989323)) (node (lf 2023635) (lf 792718200034115610) (lf 2023635) (lf 2023635))) (node (node (lf 6862900449933387776138) (lf 8412490002516081475612) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 135802505322663) (lf 125357748158536) (lf 135802505322663) (lf 135802505322663)) (node (lf 135254360342678) (lf 828737101985300488) (lf 135254360342678) (lf 135254360342678)) (node (lf 3227925) (lf 828752496758816804) (lf 3227925) (lf 3227925)))) (node (node (node (lf 4630683653) (lf 3342663) (lf 7453340390867895566392) (lf 4630683653)) (node (lf 15235080355) (lf 13422362664) (lf 15235080355) (lf 15235080355)) (node (lf 55531042021381) (lf 1130500272888872972) (lf 55531042021381) (lf 55531042021381)) (node (lf 7181492323) (lf 8560027917512914272268) (lf 7181492323) (lf 7181492323))) (node (node (lf 1433739) (lf 3539315) (lf 1433739) (lf 1433739)) (node (lf 90068884478223274941366282) (lf 116560312827956) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 58829979623499) (lf 1130514568150859812) (lf 58829979623499) (lf 58829979623499)) (node (lf 15906726061) (lf 1071938082557263892) (lf 15906726061) (lf 15906726061))) (node (node (lf 1252047979033059346) (lf 1138752) (lf 1252047979033059346) (lf 1252047979033059346)) (node (lf 3959857203) (lf 8412697184591615311930) (lf 3959857203) (lf 3959857203)) (node (lf 1728595) (lf 6051162634893771505672) (lf 1728595) (lf 1728595)) (node (lf 16577798329) (lf 738678305187987488) (lf 16577798329) (lf 16577798329))) (node (node (lf 103914654638235) (lf 1008892084880932892) (lf 103914654638235) (lf 103914654638235)) (node (lf 1515703) (lf 1008922871609426004) (lf 1515703) (lf 1515703)) (node (lf 1558297154224209946) (lf 828737104132898824) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3490077) (lf 1044925280483475492) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1122313) (lf 3375445) (lf 104459510874174) (lf 1122313)) (node (lf 810742502000967812) (lf 15301640232) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 117111747289221) (lf 137998642118676) (lf 117111747289221) (lf 117111747289221)) (node (lf 130307766132901) (lf 882782498147827724) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 5435957257) (lf 116557292929064) (lf 5435957257) (lf 5435957257)) (node (lf 130304007577741) (lf 7896044233139708969014) (lf 130304007577741) (lf 130304007577741)) (node (lf 8043708269824413548682) (lf 138001057775658) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 13503521126143666798638) (lf 792716001010860054) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 10805747849) (lf 1008926172627337306) (lf 10805747849) (lf 10805747849)) (node (lf 11363446580124630417428) (lf 13690830912) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 14698569875) (lf 675614713715015688) (lf 14698569875) (lf 14698569875)) (node (lf 925793) (lf 8191210140623480274976) (lf 925793) (lf 925793))) (node (node (lf 8117414157133615939724) (lf 1008892085283848220) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 12685107381) (lf 131955757547606) (lf 12685107381) (lf 12685107381)) (node (lf 14832853205) (lf 1044909887320621064) (lf 14832853205) (lf 14832853205)) (node (lf 3326247) (lf 828753596807315494) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 548883) (lf 3424565) (lf 101160438923306) (lf 548883)) (node (lf 14966579355) (lf 1008905279020367912) (lf 14966579355) (lf 14966579355)) (node (lf 105015844192414) (lf 15704342630) (lf 105015844192414) (lf 105015844192414)) (node (lf 123710025162911) (lf 8781316788803793485836) (lf 123710025162911) (lf 123710025162911))) (node (node (lf 81000834017446539126980612) (lf 3514795) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 26940786663461) (lf 8412679162496524402732) (lf 26940786663461) (lf 26940786663461)) (node (lf 5973286981) (lf 1130494776270176282) (lf 5973286981) (lf 5973286981)) (node (lf 57731273498665) (lf 720657310145576980) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 12013723795) (lf 1080962874132037643) (lf 12013723795) (lf 12013723795)) (node (lf 11879702695) (lf 8412679167994082541622) (lf 11879702695) (lf 11879702695)) (node (lf 1062970472097464516) (lf 1130534360702631992) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 132507057856689) (lf 7231844337501482516506) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 85232590831888008332066826) (lf 15704612970) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 65425170161703) (lf 1080989262411497536) (lf 65425170161703) (lf 65425170161703)) (node (lf 6376071255) (lf 8560027915313891016712) (lf 6376071255) (lf 6376071255)) (node (lf 3244301) (lf 909817289648717860) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1597587) (lf 3309887) (lf 7231979457584931782704) (lf 1597587)) (node (lf 15100813469) (lf 109955995140136) (lf 15100813469) (lf 15100813469)) (node (lf 13624713411) (lf 137997836746760) (lf 13624713411) (lf 13624713411)) (node (lf 53332287299617) (lf 6125039685380314759180) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 253963) (lf 3506539) (lf 253963) (lf 253963)) (node (lf 31339370061833) (lf 100067638165556) (lf 31339370061833) (lf 31339370061833)) (node (lf 48933703852041) (lf 1130504672277626912) (lf 48933703852041) (lf 48933703852041)) (node (lf 58830516477995) (lf 8560081965106489327636) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 12147990677) (lf 981886982677020730) (lf 12147990677) (lf 12147990677)) (node (lf 91882494649641645491191824) (lf 102261427011642) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 7449862223) (lf 138003608223824) (lf 7449862223) (lf 7449862223)) (node (lf 2056371) (lf 7010591495007622332442) (lf 2056371) (lf 2056371))) (node (node (lf 8043618172539877081226) (lf 8264952078723155656732) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 9076653869361651925158) (lf 116561923440716) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 48934106603593) (lf 6789194527430081380360) (lf 48934106603593) (lf 48934106603593)) (node (lf 3227927) (lf 855774095059959844) (lf 3227927) (lf 3227927)))) (node (node (node (lf 11074084997) (lf 3342667) (lf 8781505964177399201848) (lf 11074084997)) (node (lf 55528357437477) (lf 1008922871206674472) (lf 55528357437477) (lf 55528357437477)) (node (lf 117111478853827) (lf 1130525561656688652) (lf 117111478853827) (lf 117111478853827)) (node (lf 15772442819) (lf 747674509863337996) (lf 15772442819) (lf 15772442819))) (node (node (lf 1695879) (lf 3219847) (lf 1695879) (lf 1695879)) (node (lf 26941055131685) (lf 119858847760436) (lf 26941055131685) (lf 26941055131685)) (node (lf 99740291179273090748661770) (lf 137999849701414) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 15906676941) (lf 720658409657204758) (lf 15906676941) (lf 15906676941))) (node (node (lf 12282159251) (lf 13690830859) (lf 12282159251) (lf 12282159251)) (node (lf 12148170915) (lf 123157785346106) (lf 12148170915) (lf 12148170915)) (node (lf 5704933395) (lf 5534689829625983565832) (lf 5704933395) (lf 5704933395)) (node (lf 16510681272) (lf 6789149504627947126816) (lf 16510681272) (lf 16510681272))) (node (node (lf 121506572230805) (lf 7822320292945868685340) (lf 121506572230805) (lf 121506572230805)) (node (lf 34638576115739) (lf 131955623329876) (lf 34638576115739) (lf 34638576115739)) (node (lf 121510733439179) (lf 855758701360300040) (lf 121510733439179) (lf 121510733439179)) (node (lf 3244321) (lf 91264834158630) (lf 3244321) (lf 3244321)))) (node (node (node (lf 9740205152083120300036) (lf 3539285) (lf 1044939574134636606) (lf 9740205152083120300036)) (node (lf 8412526040113556504708) (lf 16107044904) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 7822338331541218279556) (lf 1130491477466808342) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1062977070778040484) (lf 999876089399148556) (lf 1062977070778040484) (lf 1062977070778040484))) (node (node (lf 9731940489) (lf 9060532264) (lf 9731940489) (lf 9731940489)) (node (lf 1062952877965025444) (lf 8855274924974350483510) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 8634058124478159274122) (lf 16844980266) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 131957436268750) (lf 792716003695263766) (lf 131957436268750) (lf 131957436268750))) (node (node (lf 828750302433935496) (lf 14630469643) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 99517816152213) (lf 1080980466318344256) (lf 99517816152213) (lf 99517816152213)) (node (lf 48933972254741) (lf 675614716265152520) (lf 48933972254741) (lf 48933972254741)) (node (lf 3187075) (lf 87966836457504) (lf 3187075) (lf 3187075))) (node (node (lf 2214846491) (lf 125354795368476) (lf 2214846491) (lf 2214846491)) (node (lf 12685058205) (lf 1053962166686498906) (lf 12685058205) (lf 12685058205)) (node (lf 15101305037) (lf 1071931485487562760) (lf 15101305037) (lf 15101305037)) (node (lf 3162411) (lf 7453340380972290916390) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 1138821) (lf 3359031) (lf 111056580591658) (lf 1138821)) (node (lf 8191210140627843104918) (lf 900819985864507432) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 35738356228145) (lf 1130484879457419272) (lf 35738356228145) (lf 35738356228145)) (node (lf 8265145767599913156766) (lf 6493929530858903093260) (lf 8265145767599913156766) (lf 8265145767599913156766))) (node (node (lf 112711552868493) (lf 3457381) (lf 112711552868493) (lf 112711552868493)) (node (lf 31339370061863) (lf 8412724198492798189612) (lf 31339370061863) (lf 31339370061863)) (node (lf 7047094345) (lf 1130507970409906202) (lf 7047094345) (lf 7047094345)) (node (lf 57731139051561) (lf 738671708655091732) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 7748434236364146507923) (lf 954863182198259723) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16040452263) (lf 123157516910646) (lf 16040452263) (lf 16040452263)) (node (lf 8707854107422429315212) (lf 138001460691006) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 132507124957360) (lf 738675004102967322) (lf 132507124957360) (lf 132507124957360))) (node (node (lf 87421711769747) (lf 810733698323644444) (lf 87421711769747) (lf 87421711769747)) (node (lf 101717107957927) (lf 1080992560946430016) (lf 101717107957927) (lf 101717107957927)) (node (lf 5839151127) (lf 7010510420318724866056) (lf 5839151127) (lf 5839151127)) (node (lf 3162383) (lf 7010555471708161441828) (lf 3162383) (lf 3162383)))) (node (node (node (lf 872488965) (lf 3195205) (lf 909823887121399856) (lf 872488965)) (node (lf 2617548835) (lf 123151745286184) (lf 2617548835) (lf 2617548835)) (node (lf 15235375299) (lf 1130534357481406472) (lf 15235375299) (lf 15235375299)) (node (lf 15101313244) (lf 720652912099065868) (lf 15101313244) (lf 15101313244))) (node (node (lf 647199) (lf 3285391) (lf 647199) (lf 647199)) (node (lf 89462576903014139050622984) (lf 981883680853590068) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 15570903236) (lf 137999447425056) (lf 15570903236) (lf 15570903236)) (node (lf 9224444023324234498250) (lf 855765298966937620) (lf 9224444023324234498250) (lf 9224444023324234498250))) (node (node (lf 14295670933) (lf 12483354682) (lf 14295670933) (lf 14295670933)) (node (lf 97318457409680) (lf 900822186901176378) (lf 97318457409680) (lf 97318457409680)) (node (lf 130856783569098) (lf 138004682096728) (lf 130856783569098) (lf 130856783569098)) (node (lf 1126035161941164210) (lf 8560145018799807512602) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 15944730714125) (lf 8264961085922410414108) (lf 15944730714125) (lf 15944730714125)) (node (lf 9076653868811560468630) (lf 123158993305676) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1549287205854937160) (lf 792708306576998408) (lf 1549287205854937160) (lf 1549287205854937160)) (node (lf 3162395) (lf 8560172045895129923620) (lf 3162395) (lf 3162395)))) (node (node (node (lf 13221601413) (lf 3490125) (lf 999900278654894136) (lf 13221601413)) (node (lf 88255274378863047984037892) (lf 1008923970718318632) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 125908377182403) (lf 1130491477332590612) (lf 125908377182403) (lf 125908377182403)) (node (lf 1603338648727339076) (lf 6789194529629104635916) (lf 1603338648727339076) (lf 1603338648727339076))) (node (node (lf 7600842271574581133446) (lf 1080949681536499740) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 11068262641749675245580) (lf 125356405981236) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 120410416455883) (lf 1130511269750145062) (lf 120410416455883) (lf 120410416455883)) (node (lf 1957999) (lf 738672807629848598) (lf 1957999) (lf 1957999))) (node (node (lf 14429905047) (lf 1080980466318344203) (lf 14429905047) (lf 14429905047)) (node (lf 12282388627) (lf 12483084346) (lf 12282388627) (lf 12282388627)) (node (lf 14430150867) (lf 6124985639985762959368) (lf 14430150867) (lf 14430150867)) (node (lf 2056379) (lf 6789194540624220913696) (lf 2056379) (lf 2056379))) (node (node (lf 103914654638229) (lf 8265096193911231774748) (lf 103914654638229) (lf 103914654638229)) (node (lf 1414162721943142426) (lf 119861129461846) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 122610245001371) (lf 8781505937789120135176) (lf 122610245001371) (lf 122610245001371)) (node (lf 3195173) (lf 792724799251415078) (lf 3195173) (lf 3195173)))) (node (node (node (lf 900799099506311300) (lf 3342681) (lf 999906875724660804) (lf 900799099506311300)) (node (lf 56628540153895) (lf 98967589650476) (lf 56628540153895) (lf 56628540153895)) (node (lf 8412670172896167501956) (lf 1130500273559961622) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 7449944167) (lf 675621313871790100) (lf 7449944167) (lf 7449944167))) (node (node (lf 11879456905) (lf 327691) (lf 11879456905) (lf 11879456905)) (node (lf 8707709976289488437388) (lf 981884780365217846) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 42336231399437) (lf 138004682096682) (lf 42336231399437) (lf 42336231399437)) (node (lf 131957436039342) (lf 828744800714293270) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 101165808402568) (lf 1080987063388209163) (lf 101165808402568) (lf 101165808402568)) (node (lf 846777897163571364) (lf 14362001472) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 1531272257522401300) (lf 6051225685288554807304) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3260675) (lf 1071944679627096096) (lf 3260675) (lf 3260675))) (node (node (lf 2080595991) (lf 128653330300956) (lf 2080595991) (lf 2080595991)) (node (lf 35738356244535) (lf 128657491050586) (lf 35738356244535) (lf 35738356244535)) (node (lf 14832738461) (lf 6051198665889813790732) (lf 14832738461) (lf 14832738461)) (node (lf 3309867) (lf 8781505954281794551846) (lf 3309867) (lf 3309867)))))) (node (node (node (node (node (lf 155653) (lf 3522861) (lf 1071947978161913894) (lf 155653)) (node (lf 6375858207) (lf 1008900880973791272) (lf 6375858207) (lf 6375858207)) (node (lf 11732417495893935505438) (lf 131956428636256) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 105784551419033653416149022) (lf 7010429357724455305228) (lf 105784551419033653416149022) (lf 105784551419033653416149022))) (node (node (lf 1155211) (lf 3539291) (lf 1071967769371213898) (lf 1155211)) (node (lf 10847144912193109418018) (lf 963864884029161516) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 6912925763) (lf 137998776270870) (lf 6912925763) (lf 6912925763)) (node (lf 7986864231) (lf 693635711844433940) (lf 7986864231) (lf 7986864231))) (node (node (lf 1812111379) (lf 1026915279751708683) (lf 1812111379) (lf 1812111379)) (node (lf 7449485359) (lf 12214337590) (lf 7449485359) (lf 7449485359)) (node (lf 121509793849541) (lf 138000521166896) (lf 121509793849541) (lf 121509793849541)) (node (lf 62129856716849) (lf 8191210135125922136086) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 32437539397651) (lf 1080989262411497483) (lf 32437539397651) (lf 32437539397651)) (node (lf 1499191) (lf 14630469696) (lf 1499191) (lf 1499191)) (node (lf 120960574963860) (lf 720650712538939400) (lf 120960574963860) (lf 120960574963860)) (node (lf 3211529) (lf 747687703466000420) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1204359) (lf 3391803) (lf 7231952435987167510576) (lf 1204359)) (node (lf 10625756950164884652048) (lf 12214255656) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 35737953509409) (lf 1130494775062216712) (lf 35737953509409) (lf 35737953509409)) (node (lf 1843297) (lf 693631311247785996) (lf 1843297) (lf 1843297))) (node (node (lf 7526974222789667537028) (lf 3457383) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 57727112241161) (lf 128654404042796) (lf 57727112241161) (lf 57727112241161)) (node (lf 48933703852101) (lf 1130525562596212762) (lf 48933703852101) (lf 48933703852101)) (node (lf 16175145189) (lf 747678907372978196) (lf 16175145189) (lf 16175145189))) (node (node (lf 10182981059645083369476) (lf 1080963973643681803) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 62126769446959) (lf 128655075131446) (lf 62126769446959) (lf 62126769446959)) (node (lf 6376005711) (lf 1130525565414785092) (lf 6376005711) (lf 6376005711)) (node (lf 1666396739890462770) (lf 7010510430214329516058) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 120407194820755) (lf 10469310492) (lf 120407194820755) (lf 120407194820755)) (node (lf 135802102669479) (lf 117661166649416) (lf 135802102669479) (lf 135802102669479)) (node (lf 135254830145746) (lf 8560036922513145774088) (lf 135254830145746) (lf 135254830145746)) (node (lf 3326223) (lf 8191147092427720228900) (lf 3326223) (lf 3326223)))) (node (node (node (lf 2483134469) (lf 3227975) (lf 1044931877553242160) (lf 2483134469)) (node (lf 12013838499) (lf 981894675969933352) (lf 12013838499) (lf 12013838499)) (node (lf 55530505183301) (lf 1130493675819008012) (lf 55530505183301) (lf 55530505183301)) (node (lf 1859683) (lf 7010501415318493364236) (lf 1859683) (lf 1859683))) (node (node (lf 1433745) (lf 3391859) (lf 1433745) (lf 1433745)) (node (lf 58827831877675) (lf 12080119860) (lf 58827831877675) (lf 58827831877675)) (node (lf 127556839309448) (lf 137999715483684) (lf 127556839309448) (lf 127556839309448)) (node (lf 16175177963) (lf 81369766690836) (lf 16175177963) (lf 16175177963))) (node (node (lf 1237015) (lf 128649974513675) (lf 1237015) (lf 1237015)) (node (lf 131953275011216) (lf 8265105217603160948794) (lf 131953275011216) (lf 131953275011216)) (node (lf 101553901283135817486237712) (lf 5534653800828964536328) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 2023639) (lf 738678302637850656) (lf 2023639) (lf 2023639))) (node (node (lf 1279039888305586188) (lf 102265050841116) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 35737953542185) (lf 117661971955796) (lf 35737953542185) (lf 35737953542185)) (node (lf 52232909840411) (lf 7231952413996934955016) (lf 52232909840411) (lf 52232909840411)) (node (lf 3375389) (lf 1044925280483409956) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1122439) (lf 3260753) (lf 882809985938522174) (lf 1122439)) (node (lf 125906229502117) (lf 1026943867054456872) (lf 125906229502117) (lf 125906229502117)) (node (lf 117111478853765) (lf 1130507970007253012) (lf 117111478853765) (lf 117111478853765)) (node (lf 128108474425541) (lf 828739303156154380) (lf 128108474425541) (lf 128108474425541))) (node (node (lf 5435957261) (lf 94567328481320) (lf 5435957261) (lf 5435957261)) (node (lf 97318390243469) (lf 837769590544482358) (lf 97318390243469) (lf 97318390243469)) (node (lf 129207314800843) (lf 1130531060959739942) (lf 129207314800843) (lf 129207314800843)) (node (lf 61030076833839) (lf 747680006884605974) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 10805764233) (lf 1053959967663112203) (lf 10805764233) (lf 10805764233)) (node (lf 31339638464533) (lf 13422362688) (lf 31339638464533) (lf 31339638464533)) (node (lf 14430134467) (lf 5682272789415183171592) (lf 14430134467) (lf 14430134467)) (node (lf 1941693) (lf 828750298272432160) (lf 1941693) (lf 1941693))) (node (node (lf 6936696433977169445004) (lf 8634058096983858167836) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1126004373065261210) (lf 125358687682646) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 9224362949183415074970) (lf 909801897425715208) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3227943) (lf 7231952430489609371686) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 286731) (lf 3326257) (lf 828759092217905194) (lf 286731)) (node (lf 14966595743) (lf 98960341893160) (lf 14966595743) (lf 14966595743)) (node (lf 105015911309471) (lf 128658162139236) (lf 105015911309471) (lf 105015911309471)) (node (lf 123710025195735) (lf 666609716570521612) (lf 123710025195735) (lf 123710025195735))) (node (node (lf 42334217805837) (lf 3277151) (lf 130849266401360) (lf 42334217805837)) (node (lf 100066766635142) (lf 109962706092076) (lf 100066766635142) (lf 100066766635142)) (node (lf 1468229559387799618) (lf 1130534358420930582) (lf 1468229559387799618) (lf 1468229559387799618)) (node (lf 1908841) (lf 7010483405318030360596) (lf 1908841) (lf 1908841))) (node (node (lf 12013707411) (lf 11543863340) (lf 12013707411) (lf 12013707411)) (node (lf 4228243495) (lf 116560447045686) (lf 4228243495) (lf 4228243495)) (node (lf 130305886871693) (lf 1130514569493037112) (lf 130305886871693) (lf 130305886871693)) (node (lf 132507192107241) (lf 6125039693076896153626) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 50031738740763) (lf 835595) (lf 50031738740763) (lf 50031738740763)) (node (lf 31339772698647) (lf 15033172032) (lf 31339772698647) (lf 31339772698647)) (node (lf 1761367) (lf 6789140484234552836104) (lf 1761367) (lf 1761367)) (node (lf 3326217) (lf 828752495148089380) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1335435) (lf 3162431) (lf 8191183127821809025072) (lf 1335435)) (node (lf 10805829789) (lf 1008908577555300392) (lf 10805829789) (lf 10805829789)) (node (lf 5033730115) (lf 1130507969201946632) (lf 5033730115) (lf 5033730115)) (node (lf 53332689952801) (lf 693631313797922828) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 139275) (lf 3391851) (lf 139275) (lf 139275)) (node (lf 31338833158153) (lf 8043600170231632674868) (lf 31338833158153) (lf 31338833158153)) (node (lf 48933166948361) (lf 1130494776672829472) (lf 48933166948361) (lf 48933166948361)) (node (lf 131957033566408) (lf 7010555462912068419604) (lf 131957033566408) (lf 131957033566408))) (node (node (lf 99516339626131) (lf 102263641604154) (lf 99516339626131) (lf 99516339626131)) (node (lf 62126769446953) (lf 963872580610555962) (lf 62126769446953) (lf 62126769446953)) (node (lf 7449731147) (lf 1130525565817438282) (lf 7449731147) (lf 7449731147)) (node (lf 2023603) (lf 882790193923702810) (lf 2023603) (lf 2023603))) (node (node (lf 8043492070650799079562) (lf 774704904660156444) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 135802505322647) (lf 13422608456) (lf 135802505322647) (lf 135802505322647)) (node (lf 135254830145686) (lf 909801896485928968) (lf 135254830145686) (lf 135254830145686)) (node (lf 3326229) (lf 828752497295687716) (lf 3326229) (lf 3326229)))) (node (node (node (lf 4630814725) (lf 3162443) (lf 855785089639366712) (lf 4630814725)) (node (lf 1017911383462019235) (lf 954875276826345512) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 97926090784102505085681668) (lf 1130507969470382092) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15772459235) (lf 6789149493632830849036) (lf 15772459235) (lf 15772459235))) (node (node (lf 1695883) (lf 3252619) (lf 1695883) (lf 1695883)) (node (lf 90068884532267570048622602) (lf 8412679166894570913844) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 58829979639883) (lf 1130525563267301412) (lf 58829979639883) (lf 58829979639883)) (node (lf 16175177957) (lf 6789095455934860443670) (lf 16175177957) (lf 16175177957))) (node (node (lf 1252047979033116695) (lf 13422878792) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 3959873587) (lf 8634058113476532584506) (lf 3959873587) (lf 3959873587)) (node (lf 5839167571) (lf 7010393326728413020168) (lf 5839167571) (lf 5839167571)) (node (lf 2015464) (lf 738678305724858400) (lf 2015464) (lf 2015464))) (node (node (lf 121506840682651) (lf 1026906483658850332) (lf 121506840682651) (lf 121506840682651)) (node (lf 1515701) (lf 123159530176596) (lf 1515701) (lf 1515701)) (node (lf 1558295504352788506) (lf 8560117987306438590472) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3522845) (lf 1071946878650351652) (lf 3522845) (lf 3522845)))) (node (node (node (lf 40134926016521) (lf 3424597) (lf 999903577189777470) (lf 40134926016521)) (node (lf 1026919682631049378) (lf 835624) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 125907840311429) (lf 1130525562193559572) (lf 125907840311429) (lf 125907840311429)) (node (lf 128108474179749) (lf 882782498684698636) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 3288604689) (lf 117656804573224) (lf 3288604689) (lf 3288604689)) (node (lf 103915460010125) (lf 8043618185729653817398) (lf 103915460010125) (lf 103915460010125)) (node (lf 8634004080183119200394) (lf 138001460477994) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 13503521126143398363182) (lf 6789194535126662774806) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 12416458901) (lf 1053962166686400523) (lf 12416458901) (lf 12416458901)) (node (lf 1387137825643986964) (lf 963886874261880896) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 8043744303020015894674) (lf 6493929528659879837704) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 925761) (lf 882793493264105504) (lf 925761) (lf 925761))) (node (node (lf 8117414155484147122316) (lf 8855446047466539712540) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12685107373) (lf 1008926170144309338) (lf 12685107373) (lf 12685107373)) (node (lf 14832853197) (lf 1071931485487497224) (lf 14832853197) (lf 14832853197)) (node (lf 3408169) (lf 8191183122324250886182) (lf 3408169) (lf 3408169))))) (node (node (node (node (lf 548899) (lf 3473717) (lf 104459510726698) (lf 548899)) (node (lf 12819095703) (lf 1080962874132037672) (lf 12819095703) (lf 12819095703)) (node (lf 105015844126878) (lf 16107044966) (lf 105015844126878) (lf 105015844126878)) (node (lf 122610245099727) (lf 6051207673089068548108) (lf 122610245099727) (lf 122610245099727))) (node (node (lf 81000834017453136398098442) (lf 3375461) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 31338833174565) (lf 8855401020266358947884) (lf 31338833174565) (lf 31338833174565)) (node (lf 7047028805) (lf 137999044395034) (lf 7047028805) (lf 7047028805)) (node (lf 62129454243881) (lf 6125057704176870785044) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 14161207443) (lf 12080021515) (lf 14161207443) (lf 14161207443)) (node (lf 12819243183) (lf 117659958689846) (lf 12819243183) (lf 12819243183)) (node (lf 990904631520952460) (lf 1130511271360757822) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 132507124990184) (lf 720660608143589402) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 85232590957989897477251082) (lf 16107233392) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 93696104730989123407855654) (lf 15301640256) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 52232775720983) (lf 747672307753074696) (lf 52232775720983) (lf 52232775720983)) (node (lf 3260685) (lf 90165322530852) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1597603) (lf 3350935) (lf 855780692129726512) (lf 1597603)) (node (lf 15100813457) (lf 116553870213160) (lf 15100813457) (lf 15100813457)) (node (lf 14161584323) (lf 137997836812296) (lf 14161584323) (lf 14161584323)) (node (lf 6510288929) (lf 7010483400919983849484) (lf 6510288929) (lf 6510288929))) (node (node (lf 385035) (lf 3539307) (lf 385035) (lf 385035)) (node (lf 57728186064937) (lf 837768491032854580) (lf 57728186064937) (lf 57728186064937)) (node (lf 57729796874249) (lf 1130507970812559392) (lf 57729796874249) (lf 57729796874249)) (node (lf 1630363545429098570) (lf 828743700665794580) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 14295474325) (lf 1026922976333217803) (lf 14295474325) (lf 14295474325)) (node (lf 91882494649641645491159056) (lf 1053944574500143162) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 14966972619) (lf 138004279394384) (lf 14966972619) (lf 14966972619)) (node (lf 1859795) (lf 828746999200677914) (lf 1859795) (lf 1859795))) (node (node (lf 1286173) (lf 8412526031313100505116) (lf 1286173) (lf 1286173)) (node (lf 9076653869361651925142) (lf 117661435084876) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 53332287348809) (lf 7010555456314998652936) (lf 53332287348809) (lf 53332287348809)) (node (lf 3277079) (lf 7453367401470543560740) (lf 3277079) (lf 3277079)))) (node (node (node (lf 13221568645) (lf 3375437) (lf 882806687403638840) (lf 13221568645)) (node (lf 55528894308389) (lf 1026937269984591912) (lf 55528894308389) (lf 55528894308389)) (node (lf 125907571876035) (lf 1130534357749841932) (lf 125907571876035) (lf 125907571876035)) (node (lf 15772442787) (lf 828739301008556044) (lf 15772442787) (lf 15772442787))) (node (node (lf 1433759) (lf 3416479) (lf 1433759) (lf 1433759)) (node (lf 26941055131661) (lf 8412724202890844700724) (lf 26941055131661) (lf 26941055131661)) (node (lf 99740291233317385855918090) (lf 1130500274633703462) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 15906676909) (lf 6125057705276382412822) (lf 15906676909) (lf 15906676909))) (node (node (lf 14429642899) (lf 1008922871206674443) (lf 14429642899) (lf 14429642899)) (node (lf 12148170899) (lf 125356808634426) (lf 12148170899) (lf 12148170899)) (node (lf 6107619411) (lf 5682263782215928414216) (lf 6107619411) (lf 6107619411)) (node (lf 1900728) (lf 747685504442744864) (lf 1900728) (lf 1900728))) (node (node (lf 103914386186381) (lf 109961632350236) (lf 103914386186381) (lf 103914386186381)) (node (lf 34638576050203) (lf 8265123247394833252438) (lf 34638576050203) (lf 34638576050203)) (node (lf 121510733373595) (lf 855758701897170952) (lf 121510733373595) (lf 121510733373595)) (node (lf 3277089) (lf 6789194543922755797030) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1188989886728896521) (lf 3178841) (lf 1071961172301512766) (lf 1188989886728896521)) (node (lf 1026919682631049348) (lf 810742495222071340) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 8412634141899923931268) (lf 1130493676490096662) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1044961022799544484) (lf 6051207677487115059220) (lf 1044961022799544484) (lf 1044961022799544484))) (node (node (lf 10805715085) (lf 131950455947304) (lf 10805715085) (lf 10805715085)) (node (lf 1062946280693858444) (lf 102266795671606) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1679437) (lf 16845045802) (lf 1679437) (lf 1679437)) (node (lf 131957436268718) (lf 8191147084731138834454) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 87970997764232) (lf 14630871130) (lf 87970997764232) (lf 87970997764232)) (node (lf 103916265447589) (lf 14227767360) (lf 103916265447589) (lf 103916265447589)) (node (lf 1531272257522516036) (lf 675614716802023432) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3195139) (lf 1044923081460154400) (lf 3195139) (lf 3195139))) (node (node (lf 2214846487) (lf 1053928081826037788) (lf 2214846487) (lf 2214846487)) (node (lf 12684992669) (lf 1080983764853375066) (lf 12684992669) (lf 12684992669)) (node (lf 15101304989) (lf 5534689831825006821388) (lf 15101304989) (lf 15101304989)) (node (lf 3195179) (lf 855775194034716710) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 1204357) (lf 3408183) (lf 999910174259494954) (lf 1204357)) (node (lf 1318945) (lf 918834384642424872) (lf 1318945) (lf 1318945)) (node (lf 35738356228129) (lf 1130485978969063432) (lf 35738356228129) (lf 35738356228129)) (node (lf 1008928926708973726) (lf 675616915288408076) (lf 1008928926708973726) (lf 1008928926708973726))) (node (node (lf 112710479093893) (lf 3506533) (lf 112710479093893) (lf 112710479093893)) (node (lf 26940786663433) (lf 123156845821996) (lf 26940786663433) (lf 26940786663433)) (node (lf 5436416009) (lf 1130511268944838682) (lf 5436416009) (lf 5436416009)) (node (lf 62129453998121) (lf 8191093040436098662420) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 1220629) (lf 963870384875814966) (lf 1220629) (lf 1220629)) (node (lf 16040583343) (lf 8855464076158700388406) (lf 16040583343) (lf 16040583343)) (node (lf 1062970472097415308) (lf 1130525565012131902) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 132506990739632) (lf 6789140494130157486106) (lf 132506990739632) (lf 132506990739632))) (node (node (lf 120407194837147) (lf 819740897712603164) (lf 120407194837147) (lf 120407194837147)) (node (lf 105015777091751) (lf 15704342592) (lf 105015777091751) (lf 105015777091751)) (node (lf 7986733143) (lf 7231871349203642138632) (lf 7986733143) (lf 7986733143)) (node (lf 3211535) (lf 7231916400593078714404) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1409359877) (lf 3227973) (lf 96762929479728) (lf 1409359877)) (node (lf 2885984291) (lf 125351036977192) (lf 2885984291) (lf 2885984291)) (node (lf 1017928978064244931) (lf 1130484879725854732) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 123709958095008) (lf 6125057699778824273932) (lf 123709958095008) (lf 123709958095008))) (node (node (lf 9961593105864873607178) (lf 3309935) (lf 9961593105864873607178) (lf 9961593105864873607178)) (node (lf 89464347826477860678582308) (lf 1008905279020466228) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 13490487432) (lf 1130525562998865952) (lf 13490487432) (lf 13490487432)) (node (lf 1126030764565946594) (lf 882786896194338836) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 99516339626117) (lf 12482723851) (lf 99516339626117) (lf 99516339626117)) (node (lf 131953275027628) (lf 109963645616186) (lf 131953275027628) (lf 131953275027628)) (node (lf 53331750395977) (lf 1130531064717836382) (lf 53331750395977) (lf 53331750395977)) (node (lf 2023543) (lf 8781505947684724785178) (lf 2023543) (lf 2023543))) (node (node (lf 18143888187405) (lf 100066027552796) (lf 18143888187405) (lf 18143888187405)) (node (lf 1515577) (lf 125358016593996) (lf 1515577) (lf 1515577)) (node (lf 1549291054346977352) (lf 792708307113869320) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 3195163) (lf 8781532974780047196196) (lf 3195163) (lf 3195163)))) (node (node (node (lf 11074183301) (lf 3539277) (lf 1044936275599687736) (lf 11074183301)) (node (lf 99517413499043) (lf 1080981565829988392) (lf 99517413499043) (lf 99517413499043)) (node (lf 117111747322053) (lf 1130493676355878932) (lf 117111747322053) (lf 117111747322053)) (node (lf 1603338648727339044) (lf 7010555458514021908492) (lf 1603338648727339044) (lf 1603338648727339044))) (node (node (lf 1187857) (lf 1080949679992307723) (lf 1187857) (lf 1187857)) (node (lf 1351106279510458380) (lf 1080962874132447284) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 120410282221763) (lf 1130514568285077542) (lf 120410282221763) (lf 120410282221763)) (node (lf 62129856929895) (lf 6494001593950499291158) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 7896026205551422750854) (lf 14228185172) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12550824099) (lf 8855491099955487916090) (lf 12550824099) (lf 12550824099)) (node (lf 14698586323) (lf 6493920521460625080328) (lf 14698586323) (lf 14698586323)) (node (lf 2056429) (lf 792721500716531744) (lf 2056429) (lf 2056429))) (node (node (lf 103914654638221) (lf 116558702215196) (lf 103914654638221) (lf 103914654638221)) (node (lf 105016045559963) (lf 8412724221582542372950) (lf 105016045559963) (lf 105016045559963)) (node (lf 120410684874907) (lf 882780299124572168) (lf 120410684874907) (lf 120410684874907)) (node (lf 3227941) (lf 792724799788285990) (lf 3227941) (lf 3227941)))) (node (node (node (lf 106507) (lf 3359067) (lf 1044942872669454404) (lf 106507)) (node (lf 10846928735012546469922) (lf 100067101294636) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 5302198339) (lf 1130504671606538262) (lf 5302198339) (lf 5302198339)) (node (lf 61029942616103) (lf 6051225691885624573972) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 11879587985) (lf 1138728) (lf 11879587985) (lf 11879587985)) (node (lf 1433647) (lf 1008906378532094006) (lf 1433647) (lf 1433647)) (node (lf 44535388872717) (lf 1130507971886301232) (lf 44535388872717) (lf 44535388872717)) (node (lf 131407344681134) (lf 8191183113528157863958) (lf 131407344681134) (lf 131407344681134))) (node (node (lf 101165808386184) (lf 15033491552) (lf 101165808386184) (lf 101165808386184)) (node (lf 846777897163571348) (lf 1008926169741606976) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 121510330785989) (lf 693629112224530440) (lf 121510330785989) (lf 121510330785989)) (node (lf 3285391) (lf 8560289137286418513952) (lf 3285391) (lf 3285391))) (node (node (lf 4228112411) (lf 131951865233436) (lf 4228112411) (lf 4228112411)) (node (lf 35738356244527) (lf 131956025983066) (lf 35738356244527) (lf 35738356244527)) (node (lf 8265136760400524181660) (lf 6124985642184786214924) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3326251) (lf 882796791798988838) (lf 3326251) (lf 3326251)))))) (node (node (node (node (node (lf 286725) (lf 3178801) (lf 999890383050309670) (lf 286725)) (node (lf 10805829787) (lf 1026915279751708712) (lf 10805829787) (lf 10805829787)) (node (lf 11732417495893667069982) (lf 1053967664244637796) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 12913153249393756454942) (lf 7231790286609372577804) (lf 12913153249393756454942) (lf 12913153249393756454942))) (node (node (lf 1269899) (lf 3162463) (lf 999910174259609674) (lf 1269899)) (node (lf 100617059360931) (lf 1008900880973955116) (lf 100617059360931) (lf 100617059360931)) (node (lf 1468220762757857346) (lf 137998776336406) (lf 1468220762757857346) (lf 1468220762757857346)) (node (lf 7449927719) (lf 693635712381304852) (lf 7449927719) (lf 7449927719))) (node (node (lf 1812127763) (lf 1053936877918584843) (lf 1812127763) (lf 1812127763)) (node (lf 3154468903) (lf 109963377180726) (lf 3154468903) (lf 3154468903)) (node (lf 130305886871749) (lf 1130525564072607792) (lf 130305886871749) (lf 130305886871749)) (node (lf 7584161873) (lf 882787995705966614) (lf 7584161873) (lf 7584161873))) (node (node (lf 50029725442067) (lf 15301640203) (lf 50029725442067) (lf 50029725442067)) (node (lf 31339772796967) (lf 1026943867054456896) (lf 31339772796967) (lf 31339772796967)) (node (lf 117112082825364) (lf 720650713075810312) (lf 117112082825364) (lf 117112082825364)) (node (lf 3227913) (lf 747687704002871332) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1335431) (lf 3440955) (lf 7453313364872084783152) (lf 1335431)) (node (lf 87046201075363972919820304) (lf 102258876825640) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 4362477601) (lf 137997836435464) (lf 4362477601) (lf 4362477601)) (node (lf 53332690018385) (lf 6789095450437302304780) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 7527046280383705464964) (lf 3228009) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 31339370061861) (lf 131952938975276) (lf 31339370061861) (lf 31339370061861)) (node (lf 57729796874309) (lf 1130531060154433562) (lf 57729796874309) (lf 57729796874309)) (node (lf 132506789388489) (lf 747678907909849108) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 10537312403) (lf 12214919222) (lf 10537312403) (lf 10537312403)) (node (lf 35737416605737) (lf 131953610063926) (lf 35737416605737) (lf 35737416605737)) (node (lf 7449747535) (lf 1130534361507938372) (lf 7449747535) (lf 7449747535)) (node (lf 2056439) (lf 747682205907861530) (lf 2056439) (lf 2056439))) (node (node (lf 120409073901723) (lf 6641602571436743295004) (lf 120409073901723) (lf 120409073901723)) (node (lf 100617327796375) (lf 119860189937736) (lf 100617327796375) (lf 100617327796375)) (node (lf 122060220809366) (lf 8781397851398063046664) (lf 122060220809366) (lf 122060220809366)) (node (lf 3178773) (lf 8560081973902582349860) (lf 3178773) (lf 3178773)))) (node (node (node (lf 4630618117) (lf 3260743) (lf 1071953475720118320) (lf 4630618117)) (node (lf 15235063971) (lf 1026930672914726952) (lf 15235063971) (lf 15235063971)) (node (lf 55531042054213) (lf 1130494775330652172) (lf 55531042054213) (lf 55531042054213)) (node (lf 6913040483) (lf 738667310608580620) (lf 6913040483) (lf 6913040483))) (node (node (lf 1695889) (lf 3473779) (lf 1695889) (lf 1695889)) (node (lf 58827831894059) (lf 109963242962996) (lf 58827831894059) (lf 58827831894059)) (node (lf 1663051) (lf 1130507971080994852) (lf 1663051) (lf 1663051)) (node (lf 15906726117) (lf 999880487445594132) (lf 15906726117) (lf 15906726117))) (node (node (lf 1252030385236402194) (lf 1105984) (lf 1252030385236402194) (lf 1252030385236402194)) (node (lf 1466419) (lf 117660227125306) (lf 1466419) (lf 1466419)) (node (lf 101553901350691461298487312) (lf 5682227753418909384712) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 2023607) (lf 6493992592248802672672) (lf 2023607) (lf 2023607))) (node (node (lf 88521223397525) (lf 900805692213428252) (lf 88521223397525) (lf 88521223397525)) (node (lf 1405154423445291048) (lf 8265123246295321624660) (lf 1405154423445291048) (lf 1405154423445291048)) (node (lf 1558297154224275530) (lf 7453313342881852227592) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3440925) (lf 1071946878650286116) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1237127) (lf 3293521) (lf 882809986475393086) (lf 1237127)) (node (lf 125905692565637) (lf 15033172008) (lf 125905692565637) (lf 125905692565637)) (node (lf 125907571875973) (lf 1130514567077117972) (lf 125907571875973) (lf 125907571875973)) (node (lf 125909316706469) (lf 855760900920426508) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 2214731785) (lf 98965106622504) (lf 2214731785) (lf 2214731785)) (node (lf 130304007577765) (lf 7379535399074901999670) (lf 130304007577765) (lf 130304007577765)) (node (lf 129207314768067) (lf 1130534359494672422) (lf 129207314768067) (lf 129207314768067)) (node (lf 13503521126143666995278) (lf 747680007421476886) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 12416458903) (lf 14362001419) (lf 12416458903) (lf 12416458903)) (node (lf 1387139475112869924) (lf 1008918473160097856) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 14430134419) (lf 6051207670890045292552) (lf 14430134419) (lf 14430134419)) (node (lf 1810621) (lf 855771895499833376) (lf 1810621) (lf 1810621))) (node (node (lf 8117288054694580748428) (lf 119857237147676) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1126003273486450842) (lf 14362132566) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 9224371956382669815962) (lf 74772696924168) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3260711) (lf 7453313359374526644262) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 548875) (lf 3375413) (lf 855780690384781354) (lf 548875)) (node (lf 10671579287) (lf 900818886352863272) (lf 10671579287) (lf 10671579287)) (node (lf 860289795624386718) (lf 131956697071716) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 123710025195727) (lf 8191020978444014092300) (lf 123710025195727) (lf 123710025195727))) (node (node (lf 80999653353768227677749252) (lf 3318163) (lf 1044957166320730192) (lf 80999653353768227677749252)) (node (lf 100067236438150) (lf 112161729380396) (lf 100067236438150) (lf 100067236438150)) (node (lf 1646665) (lf 1130491477735243802) (lf 1646665) (lf 1646665)) (node (lf 62129454243941) (lf 7231844334202947633172) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 14161191059) (lf 1026919677798285323) (lf 14161191059) (lf 14161191059)) (node (lf 7449468967) (lf 8043744286519220420662) (lf 7449468967) (lf 7449468967)) (node (lf 121509793800333) (lf 138001057972280) (lf 121509793800333) (lf 121509793800333)) (node (lf 132507192107185) (lf 720660605593452570) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 50031738707987) (lf 1138790) (lf 50031738707987) (lf 50031738707987)) (node (lf 34638307680295) (lf 125351171489856) (lf 34638307680295) (lf 34638307680295)) (node (lf 5973401683) (lf 738665111048454152) (lf 5973401683) (lf 5973401683)) (node (lf 3178765) (lf 855774093314965540) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1597579) (lf 3244351) (lf 8560118009296671146032) (lf 1597579)) (node (lf 15100813471) (lf 1080966172666970152) (lf 15100813471) (lf 15100813471)) (node (lf 614467) (lf 1130511267736879112) (lf 614467) (lf 614467)) (node (lf 6510338081) (lf 693631314334793740) (lf 6510338081) (lf 6510338081))) (node (node (lf 253969) (lf 3441003) (lf 253969) (lf 253969)) (node (lf 57728185999397) (lf 8264961099116549947444) (lf 57728185999397) (lf 57728185999397)) (node (lf 57729259970569) (lf 137999447048224) (lf 57729259970569) (lf 57729259970569)) (node (lf 1925227) (lf 792714903646765076) (lf 1925227) (lf 1925227))) (node (node (lf 117110136283283) (lf 102263910039610) (lf 117110136283283) (lf 117110136283283)) (node (lf 91880723694654925561987088) (lf 981886979388473402) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 778319) (lf 1130534361910591562) (lf 778319) (lf 778319)) (node (lf 2056419) (lf 909811792090578970) (lf 2056419) (lf 2056419))) (node (node (lf 8043618172539944263818) (lf 94568469331996) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 135801968320663) (lf 128656283091016) (lf 135801968320663) (lf 135801968320663)) (node (lf 1108007568553951382) (lf 74772159741960) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3162391) (lf 8781478931584518651940) (lf 3162391) (lf 3162391)))) (node (node (node (lf 9463472261) (lf 3195211) (lf 855785090176237624) (lf 9463472261)) (node (lf 1351717) (lf 1026932871938015272) (lf 1351717) (lf 1351717)) (node (lf 97926681079912863791333380) (lf 1130514566540247052) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15369789635) (lf 7010510422517748121612) (lf 15369789635) (lf 15369789635))) (node (node (lf 1302663) (lf 3449251) (lf 1302663) (lf 1302663)) (node (lf 90068884532267569981440010) (lf 117659824472116) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 58829979607107) (lf 1130531060825522212) (lf 58829979607107) (lf 58829979607107)) (node (lf 16175177933) (lf 7010456384819777716246) (lf 16175177933) (lf 16175177933))) (node (node (lf 10256777044239291965458) (lf 1053954470104891403) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 12282405043) (lf 8855419042361449857082) (lf 12282405043) (lf 12282405043)) (node (lf 6107603027) (lf 630578719991365640) (lf 6107603027) (lf 6107603027)) (node (lf 16510681272) (lf 8191093047033168429088) (lf 16510681272) (lf 16510681272))) (node (node (lf 86322065875085) (lf 1080949679992602652) (lf 86322065875085) (lf 86322065875085)) (node (lf 1531963) (lf 125358553464916) (lf 1531963) (lf 1531963)) (node (lf 122610379350219) (lf 8781478916191355863048) (lf 122610379350219) (lf 122610379350219)) (node (lf 3178785) (lf 792724797103882278) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1188972292932182020) (lf 3473749) (lf 1044939574134571070) (lf 1188972292932182020)) (node (lf 1026915284114751620) (lf 1080992560946429992) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 125908377182341) (lf 1130534358286712852) (lf 125908377182341) (lf 125908377182341)) (node (lf 130307497435301) (lf 76971720179724) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 5436088337) (lf 125353386082344) (lf 5436088337) (lf 5436088337)) (node (lf 130303739076749) (lf 837769593094619190) (lf 130303739076749) (lf 130303739076749)) (node (lf 8634058124478226456714) (lf 138001863180330) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 132507192090831) (lf 7010555464011580047382) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 12416360585) (lf 1080983764853276683) (lf 12416360585) (lf 12416360585)) (node (lf 1387139475112755220) (lf 981901273039798336) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 1744981) (lf 7010438362724686807048) (lf 1744981) (lf 1744981)) (node (lf 794689) (lf 882793493800976416) (lf 794689) (lf 794689))) (node (node (lf 8117414157133615890572) (lf 123155772080156) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 12685107357) (lf 123159932829786) (lf 12685107357) (lf 12685107357)) (node (lf 14832853149) (lf 999873890375893000) (lf 14832853149) (lf 14832853149)) (node (lf 3457321) (lf 8560118003799113007142) (lf 3457321) (lf 3457321))))) (node (node (node (node (lf 9518817198302440800260) (lf 3506485) (lf 1071961172301299754) (lf 9518817198302440800260)) (node (lf 14966579351) (lf 12080021544) (lf 14966579351) (lf 14966579351)) (node (lf 105015575691422) (lf 131957099724906) (lf 105015575691422) (lf 105015575691422)) (node (lf 122610245099679) (lf 6124994649384040972300) (lf 122610245099679) (lf 122610245099679))) (node (node (lf 112709673787525) (lf 3391845) (lf 112709673787525) (lf 112709673787525)) (node (lf 22542605918217) (lf 117659287601196) (lf 22542605918217) (lf 22542605918217)) (node (lf 4899512329) (lf 1130500273828397082) (lf 4899512329) (lf 4899512329)) (node (lf 57731273269289) (lf 6493992585651732906004) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 12013756563) (lf 12080734260) (lf 12013756563) (lf 12013756563)) (node (lf 16040468655) (lf 8265123229802647207990) (lf 16040468655) (lf 16040468655)) (node (lf 1062962225558880396) (lf 1130514569895690302) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1085498367919587504) (lf 720660608680460314) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 85232590957988797898440714) (lf 16107044875) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 93696104730989123407855638) (lf 131948912361536) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 5973401623) (lf 6494001586253917896712) (lf 5973401623) (lf 5973401623)) (node (lf 3293453) (lf 999889283538305060) (lf 3293453) (lf 3293453)))) (node (node (node (lf 7158066364012550996100) (lf 3547567) (lf 882802289357127728) (lf 7158066364012550996100)) (node (lf 1008894837821505680) (lf 117653516058664) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 15235326147) (lf 1130525561388253192) (lf 15235326147) (lf 15235326147)) (node (lf 6510223393) (lf 7231844329804901122060) (lf 6510223393) (lf 6510223393))) (node (node (lf 647179) (lf 3162479) (lf 647179) (lf 647179)) (node (lf 57727649128457) (lf 8264979113515059462196) (lf 57727649128457) (lf 57727649128457)) (node (lf 57730333745161) (lf 1130514567882424352) (lf 57730333745161) (lf 57730333745161)) (node (lf 1630361895557480490) (lf 7231979442191768993812) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 12147925125) (lf 1053944576715079738) (lf 12147925125) (lf 12147925125)) (node (lf 132503030849709) (lf 1080966172667019322) (lf 132503030849709) (lf 132503030849709)) (node (lf 16040714443) (lf 138004682096720) (lf 16040714443) (lf 16040714443)) (node (lf 1859763) (lf 8191183115727181119514) (lf 1859763) (lf 1859763))) (node (node (lf 18143888236565) (lf 98966515908636) (lf 18143888236565) (lf 18143888236565)) (node (lf 9076626847213796245654) (lf 119860458373196) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 53332287332425) (lf 7231916385199915925512) (lf 53332287332425) (lf 53332287332425)) (node (lf 3293463) (lf 882795692287361060) (lf 3293463) (lf 3293463)))) (node (node (node (lf 10000375941) (lf 3440973) (lf 882806687940509752) (lf 10000375941)) (node (lf 55528894341157) (lf 14227767336) (lf 55528894341157) (lf 55528894341157)) (node (lf 117111747289283) (lf 1130485979774369812) (lf 117111747289283) (lf 117111747289283)) (node (lf 1876069) (lf 909804095509184524) (lf 1876069) (lf 1876069))) (node (node (lf 1695903) (lf 3383707) (lf 1695903) (lf 1695903)) (node (lf 24741897609229) (lf 1008905279423381556) (lf 24741897609229) (lf 24741897609229)) (node (lf 99740291233317385788735498) (lf 1130504672680280102) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 15906480301) (lf 738672805079711766) (lf 15906480301) (lf 15906480301))) (node (node (lf 12282224791) (lf 1053958868151468043) (lf 12282224791) (lf 12282224791)) (node (lf 12550856883) (lf 1053944574500454458) (lf 12550856883) (lf 12550856883)) (node (lf 6107586627) (lf 5903624711100845686792) (lf 6107586627) (lf 6107586627)) (node (lf 2056427) (lf 747685504979615776) (lf 2056427) (lf 2056427))) (node (node (lf 121506572230797) (lf 8633995046589074866204) (lf 121506572230797) (lf 121506572230797)) (node (lf 1414164371814629418) (lf 981902373356781654) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 122610245066955) (lf 8191210127429340741640) (lf 122610245066955) (lf 122610245066955)) (node (lf 3326241) (lf 7010555472807673069606) (lf 3326241) (lf 3326241)))) (node (node (node (lf 13490004101) (lf 3227993) (lf 8560289153779092930622) (lf 13490004101)) (node (lf 1368103) (lf 7896017206044386557996) (lf 1368103) (lf 1368103)) (node (lf 8412670170696942895236) (lf 1130494776001740822) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1062975421309026468) (lf 6493929535256949604372) (lf 1062975421309026468) (lf 1062975421309026468))) (node (node (lf 11879456909) (lf 131948911853579) (lf 11879456909) (lf 11879456909)) (node (lf 1062952877965025420) (lf 900819985864589366) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 44535388921925) (lf 138003608223786) (lf 44535388921925) (lf 44535388921925)) (node (lf 1080995317913600174) (lf 7453313350578433622038) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 101165808402580) (lf 1026943867054456843) (lf 101165808402580) (lf 101165808402580)) (node (lf 101716973625493) (lf 1008923970718318656) (lf 101716973625493) (lf 101716973625493)) (node (lf 1531272257522515988) (lf 8781325793804024987656) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3227907) (lf 999887084515426336) (lf 3227907) (lf 3227907))) (node (node (lf 4228128799) (lf 10469818396) (lf 4228128799) (lf 4228128799)) (node (lf 851282596235411612) (lf 14630568026) (lf 851282596235411612) (lf 851282596235411612)) (node (lf 14832804045) (lf 5682263784414951669772) (lf 14832804045) (lf 14832804045)) (node (lf 3244331) (lf 855775194571587622) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 1335429) (lf 3424567) (lf 1044946171204288554) (lf 1335429)) (node (lf 35736342749213) (lf 963870381587218472) (lf 35736342749213) (lf 35736342749213)) (node (lf 35738356162593) (lf 1130488177992351752) (lf 35738356162593) (lf 35738356162593)) (node (lf 1008928926708908190) (lf 675616915825278988) (lf 1008928926708908190) (lf 1008928926708908190))) (node (node (lf 112711552835717) (lf 3539301) (lf 112711552835717) (lf 112711552835717)) (node (lf 57727649128487) (lf 8855464070661142249516) (lf 57727649128487) (lf 57727649128487)) (node (lf 7047159881) (lf 1130514567479771162) (lf 7047159881) (lf 7047159881)) (node (lf 13282160193960349040712) (lf 8560027921910960783380) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 46732801187861) (lf 1008906378532012043) (lf 46732801187861) (lf 46732801187861)) (node (lf 1071961176731410598) (lf 125356540198966) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 1695823) (lf 1130531062570352702) (lf 1695823) (lf 1695823)) (node (lf 811091) (lf 738675006653104154) (lf 811091) (lf 811091))) (node (node (lf 102814874558611) (lf 900805692213231644) (lf 102814874558611) (lf 102814874558611)) (node (lf 105015777091735) (lf 16107044928) (lf 105015777091735) (lf 105015777091735)) (node (lf 6376054807) (lf 7453232278088559411208) (lf 6376054807) (lf 6376054807)) (node (lf 3244303) (lf 7453277329477995986980) (lf 3244303) (lf 3244303)))) (node (node (node (lf 2483101701) (lf 3342661) (lf 999895880608383024) (lf 2483101701)) (node (lf 2886000675) (lf 524328) (lf 2886000675) (lf 2886000675)) (node (lf 1613893) (lf 1130485979237498892) (lf 1613893) (lf 1613893)) (node (lf 123709958095008) (lf 738667307521572876) (lf 123709958095008) (lf 123709958095008))) (node (node (lf 1187979) (lf 3342703) (lf 1187979) (lf 1187979)) (node (lf 89464347826474012186542088) (lf 1026919677798383668) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 127556839309448) (lf 1130531060557086752) (lf 127556839309448) (lf 127556839309448)) (node (lf 1126030764565946570) (lf 882786896731209748) (lf 1126030764565946570) (lf 1126030764565946570))) (node (node (lf 117110136348821) (lf 12483387450) (lf 117110136348821) (lf 117110136348821)) (node (lf 1080961229026328720) (lf 8043699252721969889338) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 62127843418185) (lf 1130534363252768862) (lf 62127843418185) (lf 62127843418185)) (node (lf 7986798679) (lf 84668301574170) (lf 7986798679) (lf 7986798679))) (node (node (lf 1279039888305635348) (lf 837755296893321244) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 35737953558581) (lf 13691043916) (lf 35737953558581) (lf 35737953558581)) (node (lf 1549291054346960968) (lf 8560081958509419560968) (lf 1549291054346960968) (lf 1549291054346960968)) (node (lf 3244315) (lf 8191264186018032074788) (lf 3244315) (lf 3244315)))) (node (node (node (lf 13221666949) (lf 3178833) (lf 1071957873766563896) (lf 13221666949)) (node (lf 125905692565667) (lf 14362001448) (lf 125905692565667) (lf 125905692565667)) (node (lf 125907840344261) (lf 1130494775867523092) (lf 125907840344261) (lf 125907840344261)) (node (lf 13134550210374361710628) (lf 792710505600253964) (lf 13134550210374361710628) (lf 13134550210374361710628))) (node (node (lf 1140957193) (lf 10469212171) (lf 1140957193) (lf 1140957193)) (node (lf 1351104630041640972) (lf 12080431156) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 129206375243971) (lf 137999850012710) (lf 129206375243971) (lf 129206375243971)) (node (lf 62129856929871) (lf 6789149499130388987926) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 10805764245) (lf 14227767307) (lf 10805764245) (lf 10805764245)) (node (lf 12550824083) (lf 128655343566906) (lf 12550824083) (lf 12550824083)) (node (lf 14295916739) (lf 666607517010395144) (lf 14295916739) (lf 14295916739)) (node (lf 2056413) (lf 792721501253402656) (lf 2056413) (lf 2056413))) (node (node (lf 121506840682637) (lf 8265105201110486532124) (lf 121506840682637) (lf 121506840682637)) (node (lf 105015911276699) (lf 1008923971121053782) (lf 105015911276699) (lf 105015911276699)) (node (lf 9224371956933029675210) (lf 882780299661443080) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3309861) (lf 8560081975002093977638) (lf 3309861) (lf 3309861)))) (node (node (node (lf 221195) (lf 3440987) (lf 999906875724726340) (lf 221195)) (node (lf 10847144907794660253730) (lf 837764092986343468) (lf 10847144907794660253730) (lf 10847144907794660253730)) (node (lf 5839118409) (lf 1130507970141470742) (lf 5839118409) (lf 5839118409)) (node (lf 7047274535) (lf 6125012668180596998164) (lf 7047274535) (lf 7047274535))) (node (node (lf 792721505079361672) (lf 837764092583575563) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 3288719403) (lf 1026920777310011446) (lf 3288719403) (lf 3288719403)) (node (lf 1495239061920104516) (lf 1130511270421233712) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 1974385) (lf 8781478923887937257494) (lf 1974385) (lf 1974385))) (node (node (lf 1269787) (lf 15033171979) (lf 1269787) (lf 1269787)) (node (lf 828761849185206420) (lf 1026940568519524416) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 117112149942421) (lf 7010456377123196321800) (lf 117112149942421) (lf 117112149942421)) (node (lf 3318163) (lf 6494001601647080685604) (lf 3318163) (lf 3318163))) (node (node (lf 6375596059) (lf 94562295316520) (lf 6375596059) (lf 6375596059)) (node (lf 35738356244511) (lf 125359358771296) (lf 35738356244511) (lf 35738356244511)) (node (lf 1826911) (lf 666609713483513868) (lf 1826911) (lf 1826911)) (node (lf 3375405) (lf 91265371340838) (lf 3375405) (lf 3375405)))))) (node (node (node (node (node (lf 548869) (lf 3244337) (lf 1044926379995103270) (lf 548869)) (node (lf 10805829783) (lf 1053936877918584872) (lf 10805829783) (lf 10805829783)) (node (lf 11732412989545260630046) (lf 1080989262411513956) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 12913153249393488019486) (lf 7453151215494289850380) (lf 12913153249393488019486) (lf 12913153249393488019486))) (node (node (lf 1663115) (lf 3211615) (lf 122052099637328) (lf 1663115)) (node (lf 819750800901554310) (lf 1026915279751872556) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1468229558850879554) (lf 1130525562327777302) (lf 1468229558850879554) (lf 1468229558850879554)) (node (lf 7986798631) (lf 6051252713483388846100) (lf 7986798631) (lf 7986798631))) (node (node (lf 10134659219) (lf 1080958476085461003) (lf 10134659219) (lf 10134659219)) (node (lf 4228243499) (lf 112162400469046) (lf 4228243499) (lf 4228243499)) (node (lf 112713566560397) (lf 1130534360165761072) (lf 112713566560397) (lf 112713566560397)) (node (lf 7584161841) (lf 82469278318614) (lf 7584161841) (lf 7584161841))) (node (node (lf 50031738724379) (lf 15301959780) (lf 50031738724379) (lf 50031738724379)) (node (lf 34638441930791) (lf 123152148201536) (lf 34638441930791) (lf 34638441930791)) (node (lf 990909030104334484) (lf 6125057697579801018376) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 3260681) (lf 8560036937906308562980) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1597575) (lf 3473723) (lf 828759093828583472) (lf 1597575)) (node (lf 10625756967207516225552) (lf 963872580610506792) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 1597507) (lf 1130500272620437512) (lf 1597507) (lf 1597507)) (node (lf 53332690018337) (lf 7010456379322219577356) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 7527046286980976582794) (lf 3309929) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 26940786647049) (lf 6863008549512073887796) (lf 26940786647049) (lf 26940786647049)) (node (lf 44535120437257) (lf 1130534358689366042) (lf 44535120437257) (lf 44535120437257)) (node (lf 15638241481) (lf 8560036929110215540756) (lf 15638241481) (lf 15638241481))) (node (node (lf 12147925139) (lf 12214255627) (lf 12147925139) (lf 12147925139)) (node (lf 62125695672361) (lf 900822184887844922) (lf 62125695672361) (lf 62125695672361)) (node (lf 647243) (lf 138002265931850) (lf 647243) (lf 647243)) (node (lf 2023651) (lf 747682206444732442) (lf 2023651) (lf 2023651))) (node (node (lf 120409073868947) (lf 6715389547731715719196) (lf 120409073868947) (lf 120409073868947)) (node (lf 105015642742935) (lf 123158724870216) (lf 105015642742935) (lf 105015642742935)) (node (lf 1108007568553951382) (lf 792708304429465608) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3195157) (lf 7010591500505180471332) (lf 3195157) (lf 3195157)))) (node (node (node (lf 2483200005) (lf 3293511) (lf 7231979461982978293816) (lf 2483200005)) (node (lf 12013854883) (lf 1053952271081603112) (lf 12013854883) (lf 12013854883)) (node (lf 55531042086981) (lf 137998104870924) (lf 55531042086981) (lf 55531042086981)) (node (lf 7181475939) (lf 8191093036038052151308) (lf 7181475939) (lf 7181475939))) (node (node (lf 1302667) (lf 3506547) (lf 1302667) (lf 1302667)) (node (lf 90067113590792198824411146) (lf 112162266251316) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 58829040083011) (lf 1130511269615927332) (lf 58829040083011) (lf 58829040083011)) (node (lf 15906726093) (lf 1044916484390387732) (lf 15906726093) (lf 15906726093))) (node (node (lf 1252047977422446610) (lf 524299) (lf 1252047977422446610) (lf 1252047977422446610)) (node (lf 3691421747) (lf 8265123232001670463546) (lf 3691421747) (lf 3691421747)) (node (lf 101553901350691461298454544) (lf 5903588682303826657288) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 16577650871) (lf 6789140497428692369440) (lf 16577650871) (lf 16577650871))) (node (node (lf 88521223397517) (lf 981870486714056732) (lf 88521223397517) (lf 88521223397517)) (node (lf 12416639157) (lf 119860995244116) (lf 12416639157) (lf 12416639157)) (node (lf 1558297154224275482) (lf 828737103596027912) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3473693) (lf 999889283538681892) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1368199) (lf 3342673) (lf 909831584239665214) (lf 1368199)) (node (lf 125906229436549) (lf 1080989262411497512) (lf 125906229436549) (lf 125906229436549)) (node (lf 125908377247941) (lf 137998642053140) (lf 125908377247941) (lf 125908377247941)) (node (lf 130307766132933) (lf 8560145011103226118156) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 3288473609) (lf 112155286634507) (lf 3288473609) (lf 3288473609)) (node (lf 103915728511117) (lf 7527109351664846848054) (lf 103915728511117) (lf 103915728511117)) (node (lf 8634058124478226456770) (lf 138000520839210) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 110620845065368920025317422) (lf 8191102048734865047574) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 12416376969) (lf 1008926169741606923) (lf 12416376969) (lf 12416376969)) (node (lf 1387139475112869908) (lf 1080976068271767616) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 14698569923) (lf 6124994647185017716744) (lf 14698569923) (lf 14698569923)) (node (lf 137454792966332) (lf 855771896036704288) (lf 137454792966332) (lf 137454792966332))) (node (node (lf 8117414157133615939732) (lf 8412724189696705167388) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1126004372998078618) (lf 128657222615126) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 15101305051) (lf 999873890375827464) (lf 15101305051) (lf 15101305051)) (node (lf 3309863) (lf 828753596270444582) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 286739) (lf 3391797) (lf 909823886718533674) (lf 286739)) (node (lf 12819095707) (lf 963869282075574312) (lf 12819095707) (lf 12819095707)) (node (lf 105015844192430) (lf 1080992560946430054) (lf 105015844192430) (lf 105015844192430)) (node (lf 123710025162959) (lf 8559955859918876213260) (lf 123710025162959) (lf 123710025162959))) (node (node (lf 81000833945388945089052676) (lf 3342687) (lf 1044957166320730200) (lf 81000833945388945089052676)) (node (lf 819750800901554310) (lf 116559775957036) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 5436416069) (lf 1130493676758532122) (lf 5436416069) (lf 5436416069)) (node (lf 57731273498697) (lf 720657309608706068) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 10403111059) (lf 1080962875676033076) (lf 10403111059) (lf 10403111059)) (node (lf 7449600047) (lf 8265105215404137693238) (lf 7449600047) (lf 7449600047)) (node (lf 130305886822541) (lf 138001058037816) (lf 130305886822541) (lf 130305886822541)) (node (lf 132507192074417) (lf 7010483408616565243930) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 85231410240267290920763402) (lf 1080992560946429963) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 34638307581975) (lf 1053967664244621376) (lf 34638307581975) (lf 34638307581975)) (node (lf 48934106587159) (lf 738665111585325064) (lf 48934106587159) (lf 48934106587159)) (node (lf 3195149) (lf 882795691481841700) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1335443) (lf 3277119) (lf 8781478938181588418608) (lf 1335443)) (node (lf 10805813393) (lf 12482723880) (lf 10805813393) (lf 10805813393)) (node (lf 680003) (lf 1130514566271811592) (lf 680003) (lf 680003)) (node (lf 6510288977) (lf 6051252709085342334988) (lf 6510288977) (lf 6510288977))) (node (node (lf 647185) (lf 3457387) (lf 647185) (lf 647185)) (node (lf 57727112224777) (lf 8855256909476329340980) (lf 57727112224777) (lf 57727112224777)) (node (lf 57730333810761) (lf 1130500274231050272) (lf 57730333810761) (lf 57730333810761)) (node (lf 61030076604459) (lf 792714904183635988) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 10537312389) (lf 918836587893719098) (lf 10537312389) (lf 10537312389)) (node (lf 91882494582086001678942224) (lf 1008908577555349562) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 909391) (lf 16845045840) (lf 909391) (lf 909391)) (node (lf 2056403) (lf 84667764391962) (lf 2056403) (lf 2056403))) (node (node (lf 8043618171440365453450) (lf 810733699129049116) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 7010591510958326464662) (lf 131954818023496) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 53332287348821) (lf 74772696612872) (lf 53332287348821) (lf 53332287348821)) (node (lf 3211543) (lf 855774094523088932) (lf 3211543) (lf 3211543)))) (node (node (node (lf 10000343173) (lf 3244363) (lf 8191210153817619808312) (lf 10000343173)) (node (lf 29140078370853) (lf 13690830888) (lf 29140078370853) (lf 29140078370853)) (node (lf 112713432342723) (lf 137998105182220) (lf 112713432342723) (lf 112713432342723)) (node (lf 15369789603) (lf 747674509326467084) (lf 15369789603) (lf 15369789603))) (node (node (lf 1433735) (lf 3187075) (lf 1433735) (lf 1433735)) (node (lf 1417261) (lf 8265123228703135580212) (lf 1417261) (lf 1417261)) (node (lf 99739700883462732043010058) (lf 1130534359360454692) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16175177901) (lf 720658409120333846) (lf 16175177901) (lf 16175177901))) (node (node (lf 10671546515) (lf 1080976068271767563) (lf 10671546515) (lf 10671546515)) (node (lf 12550840499) (lf 119859250413626) (lf 12550840499) (lf 12550840499)) (node (lf 5704933443) (lf 630578720528236552) (lf 5704933443) (lf 5704933443)) (node (lf 2015416) (lf 8560027928508030550048) (lf 2015416) (lf 2015416))) (node (node (lf 103914386186389) (lf 10469507100) (lf 103914386186389) (lf 103914386186389)) (node (lf 34638576115755) (lf 14227914836) (lf 34638576115755) (lf 34638576115755)) (node (lf 122610379350171) (lf 7231979435594699227144) (lf 122610379350171) (lf 122610379350171)) (node (lf 3211553) (lf 828753594659717158) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1188989885118226436) (lf 3490133) (lf 999903577189843006) (lf 1188989885118226436)) (node (lf 1026919682161262724) (lf 15704342568) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 8412670172896167502018) (lf 1130488178931875862) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1062977070778040516) (lf 999876089399083020) (lf 1062977070778040516) (lf 1062977070778040516))) (node (node (lf 5436219409) (lf 125351036780555) (lf 5436219409) (lf 5436219409)) (node (lf 846773498580074636) (lf 8633913996089433210934) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 8634058123378647646346) (lf 138002265882666) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 132507192090799) (lf 792716003158392854) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 12416458889) (lf 1080983766665396314) (lf 12416458889) (lf 12416458889)) (node (lf 101716973740197) (lf 1008922871206674496) (lf 101716973740197) (lf 101716973740197)) (node (lf 46734814781461) (lf 7453160220494521352200) (lf 46734814781461) (lf 46734814781461)) (node (lf 3162371) (lf 8191237162221244547104) (lf 3162371) (lf 3162371))) (node (node (lf 1302559) (lf 8855464061865049227292) (lf 1302559) (lf 1302559)) (node (lf 12685058221) (lf 125358956118106) (lf 12685058221) (lf 12685058221)) (node (lf 15101305045) (lf 1044909887320686600) (lf 15101305045) (lf 15101305045)) (node (lf 3522857) (lf 8781478932684030279718) (lf 3522857) (lf 3522857))))) (node (node (node (node (lf 1106053) (lf 3522869) (lf 111056043720746) (lf 1106053)) (node (lf 14966841503) (lf 100059853537320) (lf 14966841503) (lf 14966841503)) (node (lf 860289795624386718) (lf 1130480481410842632) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 1008928926708973774) (lf 675616912738271244) (lf 1008928926708973774) (lf 1008928926708973774))) (node (node (lf 95118293082253) (lf 3424613) (lf 95118293082253) (lf 95118293082253)) (node (lf 57727112241189) (lf 119858310889516) (lf 57727112241189) (lf 57727112241189)) (node (lf 5973352521) (lf 1130504671874973722) (lf 5973352521) (lf 5973352521)) (node (lf 62129454227497) (lf 738671708118220820) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 14161240211) (lf 100059853537291) (lf 14161240211) (lf 14161240211)) (node (lf 12819226791) (lf 119858981978166) (lf 12819226791) (lf 12819226791)) (node (lf 1062970472097464460) (lf 138001460625470) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 132507124990128) (lf 6125057707475405668378) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 85232590957989897410068490) (lf 774704900767809564) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 93696104703966975552176150) (lf 835648) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 6376054867) (lf 6789149491433807593480) (lf 6376054867) (lf 6376054867)) (node (lf 3326221) (lf 6789194542823244169252) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1089541) (lf 3178821) (lf 882802289893998640) (lf 1089541)) (node (lf 1335331) (lf 119852807749672) (lf 1335331) (lf 1335331)) (node (lf 14161633475) (lf 1130531058946473992) (lf 14161633475) (lf 14161633475)) (node (lf 123710025212065) (lf 720652911562194956) (lf 123710025212065) (lf 123710025212065))) (node (node (lf 385055) (lf 3244399) (lf 385055) (lf 385055)) (node (lf 57728185999369) (lf 102266661453876) (lf 57728185999369) (lf 57728185999369)) (node (lf 128106595131529) (lf 137999447359520) (lf 128106595131529) (lf 128106595131529)) (node (lf 131407411962059) (lf 855765298430066708) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 14295408773) (lf 1080966172666970123) (lf 14295408773) (lf 14295408773)) (node (lf 132503030833297) (lf 12482773050) (lf 132503030833297) (lf 132503030833297)) (node (lf 16040845519) (lf 138003608223832) (lf 16040845519) (lf 16040845519)) (node (lf 1728691) (lf 855768597501820954) (lf 1728691) (lf 1728691))) (node (node (lf 18143888236557) (lf 819740898383806492) (lf 18143888236557) (lf 18143888236557)) (node (lf 9076653869361651826838) (lf 8634085144969901506636) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12691792317210438565960) (lf 7453277314084833198088) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 3326231) (lf 8191237164420267802660) (lf 3326231) (lf 3326231)))) (node (node (node (lf 11074117765) (lf 3457357) (lf 101160975990840) (lf 11074117765)) (node (lf 88253503491431971867082756) (lf 981902372551442472) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 125907840311491) (lf 1130488178797658132) (lf 125907840311491) (lf 125907840311491)) (node (lf 57731139018789) (lf 999876089398771724) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 1695919) (lf 85770966990876) (lf 1695919) (lf 1695919)) (node (lf 26941055082509) (lf 123157382692916) (lf 26941055082509) (lf 26941055082509)) (node (lf 113813212455107) (lf 1130507971215212582) (lf 113813212455107) (lf 113813212455107)) (node (lf 8855504637150434525356) (lf 6493992586751244533782) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 14429708439) (lf 1080980467862077524) (lf 14429708439) (lf 14429708439)) (node (lf 12282388643) (lf 1080966172667330618) (lf 12282388643) (lf 12282388643)) (node (lf 6107586579) (lf 6051198663690790535176) (lf 6107586579) (lf 6107586579)) (node (lf 2056411) (lf 909815090625462304) (lf 2056411) (lf 2056411))) (node (node (lf 88521223348365) (lf 112160655638556) (lf 88521223348365) (lf 88521223348365)) (node (lf 1414164371814629402) (lf 8634058128869695373398) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 122610245066907) (lf 8560145008904202862600) (lf 122610245066907) (lf 122610245066907)) (node (lf 3359011) (lf 7453277330577507614758) (lf 3359011) (lf 3359011)))) (node (node (node (lf 13490069641) (lf 3277145) (lf 107758045757508) (lf 13490069641)) (node (lf 30239321546787) (lf 8264952087519248678956) (lf 30239321546787) (lf 30239321546787)) (node (lf 8412670172895966150788) (lf 137998775959574) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1062977070777794724) (lf 675621313334919188) (lf 1062977070777794724) (lf 1062977070777794724))) (node (node (lf 10805715081) (lf 1105960) (lf 10805715081) (lf 10805715081)) (node (lf 1062952877763625100) (lf 918834384642506806) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 44535388921869) (lf 138004279394346) (lf 44535388921869) (lf 44535388921869)) (node (lf 1080995317913600174) (lf 828744800177422358) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 101165137297544) (lf 1053965465221333003) (lf 101165137297544) (lf 101165137297544)) (node (lf 103915996881045) (lf 1080981565829988416) (lf 103915996881045) (lf 103915996881045)) (node (lf 1531270608053633044) (lf 5903651732698609958920) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3252619) (lf 1044923081460219936) (lf 3252619) (lf 3252619))) (node (node (lf 6375612447) (lf 8855491083462813499420) (lf 6375612447) (lf 6375612447)) (node (lf 1564735) (lf 8855491117547673960538) (lf 1564735) (lf 1564735)) (node (lf 14832803997) (lf 5903624713299868942348) (lf 14832803997) (lf 14832803997)) (node (lf 3260715) (lf 8191210143922015158310) (lf 3260715) (lf 3260715))))) (node (node (node (node (lf 1597573) (lf 3277113) (lf 5906235434) (lf 1597573)) (node (lf 53330676293661) (lf 981884780365135912) (lf 53330676293661) (lf 53330676293661)) (node (lf 4362592305) (lf 1130491476527284232) (lf 4362592305) (lf 4362592305)) (node (lf 1008928926440472734) (lf 6051225687487578062860) (lf 1008928926440472734) (lf 1008928926440472734))) (node (node (lf 112711552966797) (lf 3359079) (lf 112711552966797) (lf 112711552966797)) (node (lf 31338833174537) (lf 125355869110316) (lf 31338833174537) (lf 31338833174537)) (node (lf 5973286921) (lf 137999044706330) (lf 5973286921) (lf 5973286921)) (node (lf 108807456308923179341512744) (lf 6494001592850987663380) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 10182836931262867980292) (lf 1026920777309929483) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 1450033) (lf 1053942375477198902) (lf 1450033) (lf 1450033)) (node (lf 5436465227) (lf 1130534361105285182) (lf 5436465227) (lf 5436465227)) (node (lf 811059) (lf 8560027925209495666714) (lf 811059) (lf 811059))) (node (node (lf 120407060603027) (lf 1008892084880736284) (lf 120407060603027) (lf 120407060603027)) (node (lf 135802505339063) (lf 8265105225299742343240) (lf 135802505339063) (lf 135802505339063)) (node (lf 122609976631447) (lf 747672310303211528) (lf 122609976631447) (lf 122609976631447)) (node (lf 3260687) (lf 792723699739787300) (lf 3260687) (lf 3260687)))) (node (node (node (lf 4630585349) (lf 3162439) (lf 1071953475720052784) (lf 4630585349)) (node (lf 87650737709102135901454371) (lf 918844280247222312) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 42336097181763) (lf 1130488178260787212) (lf 42336097181763) (lf 42336097181763)) (node (lf 15101313184) (lf 6493992581253686394892) (lf 15101313184) (lf 15101313184))) (node (node (lf 1187975) (lf 3482023) (lf 1187975) (lf 1187975)) (node (lf 89464347826477860678582280) (lf 98962892128308) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 127556839309448) (lf 1130534359092019232) (lf 127556839309448) (lf 127556839309448)) (node (lf 1126029664987136202) (lf 8191237155624174780436) (lf 1126029664987136202) (lf 1126029664987136202))) (node (node (lf 117110136283269) (lf 112155286831115) (lf 117110136283269) (lf 117110136283269)) (node (lf 1080961229026328720) (lf 112162668904506) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 62128917192777) (lf 1130534363923857512) (lf 62128917192777) (lf 62128917192777)) (node (lf 7986798647) (lf 999883785980543002) (lf 7986798647) (lf 7986798647))) (node (node (lf 1279039888305635340) (lf 7527109337371195686940) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 31339772813353) (lf 128656551526476) (lf 31339772813353) (lf 31339772813353)) (node (lf 1794139) (lf 8781442887394336833544) (lf 1794139) (lf 1794139)) (node (lf 3277083) (lf 90165859713060) (lf 3277083) (lf 3277083)))) (node (node (node (lf 13221798021) (lf 3211601) (lf 1044936275599753272) (lf 13221798021)) (node (lf 125906229436579) (lf 1008926169741606952) (lf 125906229436579) (lf 125906229436579)) (node (lf 112713432342661) (lf 137998641741844) (lf 112713432342661) (lf 112713432342661)) (node (lf 1603336999258325028) (lf 7010591487311040937996) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 2214731789) (lf 10470121500) (lf 2214731789) (lf 2214731789)) (node (lf 1351106279510409228) (lf 128654940913716) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 129207314784459) (lf 137999850078246) (lf 129207314784459) (lf 129207314784459)) (node (lf 62129856897071) (lf 7010510428015306260502) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 10134659209) (lf 1008923970718318603) (lf 10134659209) (lf 10134659209)) (node (lf 6863008549520194945170) (lf 131953878499386) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 14295916691) (lf 666607517547266056) (lf 14295916691) (lf 14295916691)) (node (lf 2056381) (lf 7010591498306157215776) (lf 2056381) (lf 2056381))) (node (node (lf 103914386137229) (lf 117658213859356) (lf 103914386137229) (lf 103914386137229)) (node (lf 1126004373065261234) (lf 123159664394326) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 9224371956933029675162) (lf 8560172030501967134728) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3162407) (lf 8781442903887011250214) (lf 3162407) (lf 3162407)))) (node (node (node (lf 352267) (lf 3473755) (lf 1044942872669519940) (lf 352267)) (node (lf 10847144912192706764834) (lf 8043618180232095678508) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 6912860233) (lf 1130511268676403222) (lf 6912860233) (lf 6912860233)) (node (lf 7449927779) (lf 7010456383720266088468) (lf 7449927779) (lf 7449927779))) (node (node (lf 1204243) (lf 918828887084204043) (lf 1204243) (lf 1204243)) (node (lf 3288719399) (lf 100062403756086) (lf 3288719399) (lf 3288719399)) (node (lf 1495239061920104460) (lf 1130514568956166192) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 62129856913489) (lf 7453340372176197894166) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 32437673631771) (lf 1053967664244621323) (lf 32437673631771) (lf 32437673631771)) (node (lf 846776247694688404) (lf 119853613269056) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 121510330671253) (lf 693629114774667272) (lf 121510330671253) (lf 121510330671253)) (node (lf 3350935) (lf 6789149506826970382372) (lf 3350935) (lf 3350935))) (node (node (lf 4228112407) (lf 954857684640038952) (lf 4228112407) (lf 4228112407)) (node (lf 35738356211759) (lf 15033221216) (lf 35738356211759) (lf 35738356211759)) (node (lf 53332690034775) (lf 6493920523659648335884) (lf 53332690034775) (lf 53332690034775)) (node (lf 3457325) (lf 999890383050244134) (lf 3457325) (lf 3457325)))))))
set_option maxRecDepth 524288 in
private def p41627 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1abc64e524399220a6464b461b8c363072920c59d247f0414909523d85fa0bfc668515d99ea45748d1c201234548ee3ac821324730e7420b523781e247c289ac0c1018e44d291ac7550de61bec37e851d066148ce1ba8268a4630c6c8af522f996a07cc64051038692440a902d20518de07c46384c57828a04140808c56a45b03ac65b522b859245ee05d917b0fe51fc646787f0a33708f48cd5229847a489e3428282a44b1a14140522391961f8a910c14518ed487e07380e1182d48763e8921b91961e128c7c29b231d48460759211195548663578cdaa42f06cc11052158a4a3372909c0bb23860532908c0e702de308a907c7570b1616743108ce0a41b03bc05d510386ca440c1eb520b91aa2082904c4310a35481e07580e7183d48160f981f91919480e3428cdaa40323443c7513fa27e0cba8ffc685192147f632d914d8e46453444951fb8db62fe28fcc057014147de8f691f0a3eb23443f951c1a3821f8a5abc18b16ad47ce02c80a4a3e3020c02680a0a3df1d645ac51ed8ebe1d740b1916aa3d71d7c3ae91bb809a013c0f5477f90921df605d877f0f451dc63ef87e70ee21df43c0884723751dde3bb91e98f3a02ea5f9d1b306061d643ab91b5192633c4612852f0e062fcc5ab818b23cf02ec3cc879d0ee21ddc3c08843237746ec03851e58176121c3ce91e39196210a8f0c7e7111a211a607c07f06061d643ab875523c214943818c0f17e62d5c161832f100a1dc43cc87df017647740c58c90a3c31d5c66e91dd0a5e1f9c3be8847090e1224216858b1a4e477e2998620a3bb08f413e51db8eb21cc439291d9876a103a8ebc42d0b3a122a8eac685090d474e3ac9198a3a3464465751cf8d5e10b42e184d4a277021489d515d81fe04148ae8c92a39b16740a54a2d94da0b0c51651cb80da000c0a24331866202ea8e4c1050ef5471e8e180ba8ef71dec05d51c591961ec28e1c7b12383232c3ce477b8ef61e7a8dfc0e91a010cc63d0833110131df440451bd83f207f464351bb800e121a8dcc303228146de3578c80a36b01f403f8c92a36703bc0738c30a363020c0eb9134a35f233c3d651ad807a03948d5c06d235302ec89ed13d0f01469e0828531234b02ec3ce87770f62468e2ce814ca3430c5c033839b050d467e45c87be998f331c24a8c20a33b083c2095139a27232fa3bdc77b0f6605128cdc2ff0eb202ec3ce8777081e1f8c1c1827aa3330e0c2075197850e0e0c0a25153a2a61f7a8cac15f18d9464e0fc8144a323071c8b3518f807601b28c6c8cf0fbd462e46887baa3131d7c3ad82f4a30f1d6489451859a5a460e28f8d34a303233c41f517f8a4207f405d87990f3a1dc43bb885d108615042ff8484a2fb1eec8bdc8d10f3545e63cd80baa2ef08243ac91758626104a8b9c77122e31f34111516f80fe0bf421180eb22d9452e8a587a0a2db088405d913d0f9945ae0af81e6a2d30c5c20951678eb21d5c8b2c085035944de89b81b70106314a8b1c0c1067145863ac82090825457e3ac8412a2bb083c890515b800601b28acc7b311721f928abc14500da45563d69153919e1e028a8c7cf229f23443d3514d91aa2302866c0872199452e13d91498efa1f9a455c8d31155450e3f380bb0efa1e8289dc7590eae450a139d13b1a6909ae135801d04e5451e0429142a28b08f413d5143821e06c28a0c32d227f02ec402913d919e1e6289dc0ef065a20143b887990a4202ea89cc0ed1a6944de0d981b5036e31b4629913580aa0282899d12b199d44c63ac912f8182030c20b512d80ce0c5c895c241050d44963ac9125081d44a606080c30825449e24d8d34a24b1c9484c5123803e00cc13451218eb21d5c88fc085036110463ac840f8822034c207511d8eb21d5418d86fb01aa104a88dc45b223317d42c05103a206208288bc24704921ce288ac1870379203e469880ea227035c30f5111a19e00d254ec32b1539443e1f681312219206646a8818a21b0d3c885c3cb06f544263548712a20f1564882c5f70266160a881c8d5101944061a7813906f543fe2a68574a1fb0d1c13c8392a1f71f14435c8cd10d521ee43d88d50f8543e64408891105143de46a887aa1eb03ec19c50f38d521d2a1f1c75907c543c63e28811919a2042877c70f0e95155e2a685570896005441b88cf0edd43b633787610b0143ae2d8854b0ae543a600d803108e1439e12190e0a1cb439424c8de4a1cb125c24e8de8a1c71f7c467880487cb1d641f583e4a1c31d641f250df8182031430e482b919e20aa86ec0070006148424b8595090a051c86dc84521b322e43d950d787d20d3c1bc50d58b42185a869c20b0c39434606580d10069433e12182450e71433629984f0a1971c4c38d8315219314dc06c50c7821a15aa862c5f10a2d430e28f8544910b233c44250c18be2146a85fca8907d62cda85ec3412177034c11a50b98eaa1d645ae50b780c603e403c50b580c642ce25b8078a16303ec1a050af8a8242b641f90ab919e2172854c12704b600d22d5c3150df116962d587290b49429e3ae86408c3730bc2e18c348c2f186c06a8616a14b099c12f8034a1471b5439790a18bf20fcc3b3509f8bf21d9a44ac8d3112942762f88766a13713242e5509987921d3a84bc117035542562ae855f00690f561a583f907a9424e2ff85530b89424613c83c10575) (ReplayFast.packedGroup 6 0x1fc18380bb0f3a232c42192fb19b61abc97ec6fb19c94bee13b852d25ce035406387570eaa13c421384310b3a121424a8cd8a5f30c3c67c52f799d60e2467452f5883a0cca979cd150712342a978d12b19854bbe06a80d3019a031c3ab875525da3452895c0d3019a44aa263c383098d44ce1c180d3019a44ca976c4f100660a3a975c495090d4b9e89d827718ea31dc0be927f01aa034c06680c70eae1d548e08c8b0d5e4b9664092df89e200cc14452db84820a2296bc62b0a8d495637e8340a383035406989178eaa1bea263c0d3019a0a3213bc17d24fe0814108820f227607bc06387570e621c943ac8275077209dc8e08c7118fa321c072830b0a5a245c96b9255017630f43cc879b0072233c468878d0ee631dc11e84c7035e06cc04682c315e5245e89d820f238231f4185820518e2039413b87310e4a09d41dc817d24fe31e414d841d122e4b6a8e0c20500d2470496f92e381ca481c65752dfa38209dc89d820f0e621c9413a83b902fa49fc102821103de035406992df053634146578ce7259222e497292e8a5bf09dc0f792df0616455a913d1451959455e8e5888d0fce09ec007800522ad472e3c487b52395470691382772276083c398872504ea0ee45114281a3820a0296fc2772276083c398872504ea0ee410282110eae49246598d1b01ca01b43c388b925ca2c5a913c17d24fe083c14a82a325be034c0608341040a0a5415192d304ee44ec10787310e4a09d41dc817d24fe08440f780d525c601fc11e92c911724ba497592e7244e4a0c66552eb840a084465e92e51a7a1c3c69d4cbd997a1c3c65f52e98eae2c5a973c20525a605f493f80d5042209dc89d820f0e621c9413a83b925c608f403f80c70eba1d5c3ad87550d5e489c9048d2aa44f0c2c13b81ef0a6202ec3ce88cb0fc6489a972c7d30f6607bc06387570eb205140a580ff0bfe06bc0d98222a5c71d746568cf519e218f43158b18a5c322e441752d381ca03a465b52bf83de031c3ab8759028a088407f92d284ef05f493f820f04ee0e3c95f829b052a0a8c67d92df998a347496ecceb01aa030406980c70eba1d5c3ad875506824a0c3878d1f0d5e3454904c4ed241213c213bc17d24fe0814107913b18e231f4072830b04ee4b3414d841d128e4b6e89d820518e2083c63e841d0422321c29681ef0eb2450463b82c3166d09de89d9255187a00e41088c870a5a083c63e830b040a31c407281ef01a64b5c05d879b11a21dcc3cc88cf0f021e340be927f0182031c3ab875900da09dc26381af0366023496cc2cf0671131e89d820518e2035406387570eaa00c407f810909e2005462a8c81098e06ec0475255a2760844643852d041e31f4185820518e203940f792d701761e644678781248e315401d806d052a31cc92a91f8a5af01fc63b52bf840a083c1c79249196603940368781119e1e643d692bf25ab0c1467552d3836606ba95fc20f0422346c0f792bf18c60404968c59d028d4b3e29480baa57f083c1028cb301ca084468d81ef248e312c03d92bea59b33ec1c78c78a4ab44ec92a8c72a5930c1411e807f0eaa1e7c3f280bb05061b8437d92c8a59707cc8b3875f0eae1d6404281b102121d7410d81ed01ea03fc0d98305047a01fc0a287ad0f66233c45c87cd0f3e1f9411180bb0506188c3ab8759010a06c4011851d0dc2036430e8315259314b469e52c7820a07e403f83d3071e4b160c792a1258747143de47f9911a1fe2960c70f0de54afe29680baa57b0c5437d52b9a572329a95dc4f119914ae61e98cf89077232c41d52b78e1e42c2424c83310914ad617d80f519a20c2467292b38e1e0d028bec3d3017645f40c752b18176151c8558798a55f0c54389524b81ca0374655924b1889315e3ab875918ae051404280ff035d4ab667383d319f54aae07a8338a553487411052a784824682952c0dd2549316e01c803b18b630ec8fc8c60a54b023403792a3a4361e42950c10502894a7e1e982c6a53b154c2ff85c6a537019c938529980fe0b1a0d6c0850ebe1d743ab875906220ce406080f5035a4a5e890810903d94a56192832717314a4e1e3837aa5230c4419c482391a6208a947c0e503e608840a291c50fa14a3645c87f6a5171d743ab9280a513219c41987968f2b1fe44468794a50f00e401e8c3f250b323c941c0f505c60ce2940c6410c2d49fe93e83c9104147e604180f505c647e293ec7250e9d1df63be8866a4f70c44143527990261fb645f87eca4ef1c9439785a2a4eb126c89ec0bb227a01ba939c01b009a07b40d74821a4ae2082938c311225549b61538c8ea4d308c432052558ebe1d7406980c1040a495419c4821904242e292ac2e303d92086410875517352086934872d0eb61d543ac840f24da342492a834b07ae208446a880d07962b7c1b2824d04a6302c33886a324a549be3b68c00a4db1c94935c3bb0e9d49a63aa8a6ea4cf1e8405d5265993244ec63e526386920d9a930c34907ad497e2788d14a4af495c85c525b8eaa1d6492d525d8e062d6a92dd257166549668a28c92a4af1d5492a83f9173549563aa8b22a4a71dac60a525186920d92927cd150a56347a926c1090361492e1029190a277083489d5247810a1d5c3ac9246a49302143ab8759007200ec6258c63248f04240e681aea36303cc8d847a78f4e23443c152459926)) (q (ReplayFast.packedGroup 6 0x330614a803d00d91b8616280e504ee07bc6609233199a1b8464c8cfb020a4a8494787ad036606dc46791db18961e0403791f9007a3312370c1ef198248cc66682c501ca0c2c8ab82a30dc2492c13b80d3236a07bc0608c95194a324c19e823d0e1e327c6538525017647fc3ce922305051b8691981ef198203941859157052a3334162821b04ee1d7c3ae924b192a323c17181e90dc1492e082928f247b06cc3705233998209dc16281ef1922335c95087b1119620b4668830707a61002660c2c5198209dc6488cd719a20f4c904c759166d333e90d88068f7b041403e87bd031d33066678277071e326403e80e5028607bc06080c723b6345c9048037007200f401f8c4b198a344c05080a323f20b3c28392cd1a2a0a6c17f851f22810b16072814304ee07bc06080c70eb20b141c1840f19820e3c64c807d199e476c68b9209006e00e401e803f1896331468980a323f2141c9668d1505360bfc28f9215a35201ca904c2771932041410d8143043203940f7875d0eae01bc3c088cf0f5a051c2c5928099c708f46754ccf8eb20e0c207838f01ca07bc0d98ce304461f444658785199e476e24d8d1699c71d641c1840f071e34643188d16999f1d7c3ae821b04ee07a40d987590706103c1c78c99028608642fe80e500de01cc01e829b24964b323dec7570f7a1eec46588d10f621f3c664c1470446331e2c586230c2d33063ac82c50706103c072821b04ee07bc3af875d1922335c03e810507f233040d981e7031e04cc3de87bb1682337c46588d10f621f3c0a385af0445330610d875d0eb2270c10f864116a10b16072827703de030406982c50dc2324403e92a10f5a1ecc46788b90f1a1e043cf8cc701763324660803d00da0abc1538ce319a60ce495a82cf199e3112664c0e5199201b401c8c4523f248f46694cc984ee324403e80e50182034c1908cd323f20ce462282cf0072333a663c0d501a61d5490a92fc8dc3039413b81ef01aa030406980c70eba1d5c3ad8755199233343708c9524fe324c182915705460d04652870f194e482492246e183de3334072807d25421ecc45c879f0dc2331a666c0e505360bfc8ab46e183de4a843d988b90f5a233c3c68cc901ca03540698755199a1b848ed91568dc3039406080d305460ce41a082cf24661b841868cf90e1e33da919c07d000a311c667c1b701191b863cf807d03de02ec3f280d501a61d5c3aa875905061bec67c86e117f22d740c389f8999b07bc95087b311721fdc3f2879f00fa039406a80c101a61d5411e830501760a0c19c86fb059e0b2416392c90dc20f4c10b8d1e999303940f780c101a6332403e92a10f6622e43cf87e50fee48cc14d82950546331c19c834125060b3c6618ccd047a0c1438782c901760a0c3708cce998f07bc06a80d30eaa339c18280bb0a5e1bec68342c5843609dc3af875d03d20b14664807d0ebe1d7410d827703d207bc66492a124660a5414d87b111961ef408281b3198e06440c785c32496341410b92aca497034c9418ccb1986085c9638cc4a46703940f780d501a61d548ab830523b70c3437d8cf89993039413b81ef1992455c1828c92999309dc069829b052a3362663c1b301ca09dc0f78757198e22e43d987d32542052c111858b0c46185c2ce8ca2998f1d7c3ae821b04ee07a40d980e5028607bc0698787199201b414d829519b2331c08292c499b34a1464a4cc98f3e1d7c3ae821b04ee07a407281ef01aa031c3ab8755007e332427685071a42148467683050175332601e80d31992476c14d8cd8a3b703940f791570616449468a4cc78ebe1d7413b81e903ce034c034806d00de0a6c14a8cc7199233669418cfe998f015406a80d3018e1d5c3aa84ed09e2141c663809f00664a0c91991db25590b163af875d043609dc0f481b301ca050c0f780d5018e1d5c3aa8c9100fa041495087ad0f661ec446788b911961e043cf87bd031e06441628cdb09da141c66e8cd907f7126c01f806e858b01f40f787310e4a170c67082170772335c92b83fb099602ea13bc21104ee0b149258ce0858b4b9c102821122764bec263852d0589131e3ae87250e5e01fc656859d0b5a18f4678862b12bd0b1697d92e7040a084489d82c5195a1d74392872f0c7a33c42d6862b0b3a2f7a162d301098e4b9c10781ef058a000c9248145060e471a162c0d3019a031c3ab8759058a06bc8e6c02f05110b161028069058a4b8c10782c525fe06cc263817d24fe07bc05d879f257e22e48e6882f05a60b0c2038cfaa5ff0c1c17e8cfa858b06cc97d92e702fa49fc1028211041e44ec0f7875d0e4a1d6439792ff26024afc05d8307058a32cc31e8d170b5a18ac2ce8b42a57f131c973820503de1e643ce88cf11961f343d8814502024c0c95f876d04454c0e620924718b14c0610292d2a5ff06cc10291cd059e06b28e6c0dd25f6131c97381ef011a1e4446587b123994bee26392e7040a084410781ef0182034c06387570eb2346c65d8cf501ca01fc18392fb01761e643ce88cf11961e343e687b1257e051420e80ff0006040468281af18d60ce40d99247059e023462852fb8422148469844c7898e08441c1827719c233d40be927f01aa034c06680c70eae1d541438033238213c469e86af1a55131e13b84c72497334413b852d041e335c925817d24fe07bc06a80d30eaa) (q (ReplayFast.packedGroup 6 0x4b140f780bb0f3e22e4417925b080a0e0c2018799119e1e04139913323724bc492fc03d054e01b28dcc277058a46d40f783d324fe0b0c895926d237144ce13b82c5236a07bc65f8cf92572082c69e852d01761e643cf88cf11722014417840122660a9c168832ca4b709dc1628273224a4b1420f91b50eae1d545fcccbd1966326468f8ceb1a36081c63e810517f228b60f7852d25de0e0c8d2482d99d609dc8da80d5018e1d5c3aa803d0476005416484270d5e497a139c2c501aa034c063875f0eae1d6c3aa92dd0dee44949628a2d25c609cc20e84230656347c6758d09105a00cc12084f105e234543578a06905b0b1413b8c99236a07bc06980cd050e0e0c1d08c7d0a5e4722139d2dd058a03543aa80d30dee44943af8a2d25c64b1413b91b503de1d6c3ac92c724b6329c67c8a7d05e2090413982c504ee4ae465381ef01a6033415882871a220e0c1d0840119164a04416525b84ee0b148da81ef01aa034c06680c70eae1d549739141054e4ba414392f124b600cc12086af25754ba613b91b503de4b9c05d879f117220bc1c18404a58f09dc16291b503de326468f92e7017645043ce82a705624b1a973c7550dba2e6a971c327065228f2516d2dd224a4b8c5ce87550eb210741928a2d19d54b8e06a875501a64b7437b9125258a2e7420e8d1f0a5e108c20e827719320b148da81ef227e02ec153879d258f331496388cb225631f43d8838325414b763ad91c10e2d46162979184a59b346c10a8c7ca5931e6405d4a7d883a0f4c53e52c7998a34241d0912aa58b4bfc1808ceaa57f0f4c3158b2ea51f46d46499227847a450a8d3c49b0a8d31fe1e98b46858b035406987550df60b141098c7f1a4b3494186830f19ad3496672830b1a3d31fe8d382c5040e084c9138c7f19ca32fc68f8d3d19f209dc653807d03de14b405d879b11a21fcc3dd80d50182031c3ab875507a608f416382cf226e063c0c980110b8634b427684f109e610c4692849522fe34d263fd1a7058a084c913827718fe338468d8ca319ea0f4c2978cf5047a09dc651807d03de035406387570eaa02ec3cd879d11a2232c3f98843059a1abc69584f1084e10c434292eb1a4531fe29891a704ee07bc06a80c70eae1d5463f927f236a491405d84f10f3a47fc21384311196326c42192ea98ff0b141038c7f195a14c48d381ef00fa02ec3ce88cb108631fc947879f1172222c95f85c319dd4afe0f786050c5633c295ac75719de170c5fa528f81aa031c3ab875509e2109c2188ced247a334263fd1a718fd48f634292ea98ff031c06a87570eaa0b1410982070a6207bc03e80bb0f3e22e44178c7f09e2109c3ce88cb108648f46558cb70936475291ed227058a081c3ae863d0eaa031c3ab80d5042614c40f7807d01761e7c45c882f18fe13b42798799119e21743ac923d07a62d645a8862b24971a1466e523d9a2e18ac24d854098ff07bc3ab875518fe48cc5fc8d14a4670f4c210840298ff1d5c3aa875918fe32ca8d3c2c5040e4b4a63fccb507a61abc2e18b4a858b0b1463f8c76a287450c13e4c7f858a03540698755234e0b1463a8305244e321c296827718de1d5c3aa8c7f19022fe62e186af17f131fe919827718de01f40f780d5018e1d5c3aa84f1084e10c43428c7f007e125424388411086211c46888cb111a1dcc3ce87e7002a02ec13e810301ca0a7c62a8c7102d631ea913c2c504ee1cc43928759042e08541dc8c7d18de31d49138c7707a648f413c8af2a47b0b1410a827718de085c63e8c7707a647ba913c2c5042a31d410b8c7d041631c406a80d30eaa489c8d3923304ee31bc03e830b01ca07bc91e87e7111a1e8429780baa47b0c2c3ac827b07f228ba913c2c5042a31d4919821718fa0c2c06a80d30eaa489c13e86fb0d0a322a919c23d18ed489e10a82c504ee31bc63a821718fa0c2c0f787e3119620b463b83d30805469e37d8c8aa2c30f4c63b4ce38a3e320a469c0d30df51fde3578cea858b0b1413b80d30fee32f44698c9922c2323265ec20b042e32ca469c07d0fee48cc16281ef0182034c3ac923d11a60a6c14a82a319c645842078caf195a0e0c1a092d3060a469c65e4ce383de03040698ce319f6331468e833906824a0c38792dd059e33ac6258d1f060a0374298922a91a7034c16287f7247a48cc91392d519c601f40f780d501a61d5468b80e90a4602ec3ce88cb0fc609f437d86851a3d230e46988c30e45489e91982c501a61d648b0840f0706489c1828caca44f07bc91387e7111a1ed4950523d9a36458465d47f7a4660b140a182770e621c941fb838f077248f492587f7144601f418581ef0182034c14d8295054634146658d3b06720d04941870f059e33d46288d3d1a6208f41e980dd0a4a45ec16347f780fa0e3c18581ef0182034c10592a10f6622e43f287f7244e0a6c6578cad067208f41e99285859e0b1a940c8cb0f624a82925cca30416323291ec38f0b3a17f40a187250e5e16b45895233858a050c13b80d30e4a1d643978c91195645841058cd719c216b42ce8cd107a62d128edc7570eb24ba41fc8b4e999b1d5c5c146e187a62cda162c7590dc2466416286e1199a085c6708277192203940f792a10f5a233c3e682270c5633728e9c2cf226933368e9821701ca09dc0f780d501a6492c93f8c93259222e43e9923d0441) (ReplayFast.packedGroup 6 0x342c1c183a719b60c1411e829f229602ea969c3d3197b170c0c1875d0eae1d6c3aa8cef010e14d427684f109e6109c218851b197a4b1e678925b80fa45fe074849b22fd32f617d830101b203d467342778f3a486c038418384ee060c0748cbd193d473e2c58146a33334f42ce8c8aa26b1cbc39285ad0eae31dc67a8cc98b3a2f6265ec72f197a082c39282070b5a08240c180e919e2320c68b83d31a6210163ac8404997b4b4c0c14c738eda2e0a621c3d3032d2f5e0c88193020a0f4c63e4a2d800e01ba416c7a301751ef61e982c58eaa1d648994273990e170c640418da5ce44d20c1d2eb188647043ab87550eb206340c1827316960b1410b8ceb1a3e20b43578d1484e706340c18a2d188607bc13982c5042e32f43de8c7c858b06345168cc884e70634516818504e6085c664418d945a310c8e087570e4a1d54397821b0412082c92d8ceb1a3e20b463e85ad0b3a345435785c317ad060e0c18a2d18864b1c8e08277236a07bc0c682c50176466463942c5945a310c13b91b503de1e643cd88cf11a21f343dd8191020a31f46388217190e088c3158c82831b060c5168c43258e470413b91b503de063416280bb1992466610b913599d60c2468f4cc984ee31ce8928218858b310c0f787570f321e7446788cb0f9a1ec416285fd042e32f466492cc858b1e7446587b1145a09dc0f7875904320b148cc92a0858b28b416280d501a6033406387570eaa321c2e192e4945b310c96391c104ee46d40f7814304264b346758d1f061202ec3cd88d1109a20b48e78d14905b0b1406a80d3019a031c3ab875525bd060e62191c104ee0b148da87570e4a1d543978187030620b410d82070412082c92d8c7d0b5a33ac68f859d06122f5c3578a2c905b4494139c1b318864b1c8e0827304ee46d40f78ceb1a3e32cc18481b5036e02ec6318c4b0f3647e489a88d1198a0b3c3b987f31059310e96391c104e609dc16291b503de03341fb92e701761e6c3ce879f11a2232c45c87bb0fe6210c44592eb1886081c105930b26024ba40c79305001e040c08282c718aa0b3c97891b118e60b5461e52e98416081c06a80c70eae1d541e992e919e231dc67a8cef09361674278842709094c2e3ab8759169e0f4c63b8cf50b3a1822980d2eb030e033406980c103de0b1413b91b504e64b1c8e092e725d6310c103820b26024c1639787250b5a1d6463b840519e94bc6398872524e205ac1d952eba3820b1406a80d3019a031c3ab875525be4bc2621c277236a4b1c0f791c125ce02ec3cf88b911161e7446587b10f32233c3e68c43260a33c4656930b25d633d43158604a60b310c13b91b5258e07bc8e092e701761e6c46887f30f760f4c982818ea617310c13b91b5258e07bc8e092e701761e7446587b10f32233c42e87cd01aa031c3ab875519e232b424d92eb19ea170c3158cef0a824c2627984eca50b32b40da8c5e9887310c13b91b5258e07bc8e092e701761e6c46887f30f764a141e98197260b003c16382cf26094a160d98277236a4b1c0f791c125ce02ec3cc88cf0f0209cc6788cad093606dc62391f91986474e01e806e988706cc13b91b5258e07bc8e092e701761e6c46887f304e60c7c0c39309261a4a14002803d18b6330c62191d3058d4a1613b91b5258e07bc8e092e701761e644678781250a188c9858cb72627126c037530f89e61502985c277236a4b1c0f791c125ce02ec3cc88cf0f9a1084113528584ee46d48e092e7258e07bc05d879b11a21fcc0c3879d11964c24986818503661ec43ab930b042a185c2c59285261e051c638530f836a051c62a528584ee46d40f7814718ee30f4639913504764a12986c1b7195a32a411d82d5058d4c2e8e092c704ee46d40f792e70176061c984818503661e6c46887f30ee60fdc06a80cd018e1d743ab875b0eaa1cbc10c930b036a06dc9898107261a4c3c98a858108aa13c401a8517046e44d400a82cf085a0b1c6775315820e1d7c398814102c20de2989c75918ce31ac988c62b16a14c3e06a80c1018e1d5c3aa84ed014631342e18c50a61b0b148e092e7258e09cc13b91b503de030406980cd00aa4c04623530b858a470497392c704e609dc8da81ef0182034c066930119594c26162930781a6033496d530584e64c0e06080d306714c0605d879b11a21fcc144823725fb4b6416352fb803a0a2297cc72f0bfa1c942d687570eb22d3c5a285c30b3a3202978c27725df49fc9228ca6a5db1abc26a52eb84ee324c0f7821518ee4a843de83f904414ba60f78207041631dc67a859d0b861822973c30725f14b7664d803f092a01ba963d1c10a5e148469a52bb820a051a940c4f119dd49b631592b0a4b732f468d820919752fe690d886084e709cc5fc912519f546e60a390db09112fe61398bf90a5e470468351338d5e2d72895c30707a600440098197099a0b325fcc277236a09cc673830703de02ec3cf88b9105e1e7446587b104ee09cc64a82c519ce0f4c0f780d501a60334063875f0eb62fe465791331a0a085463c8105028a1ef41c181b3036a06dc6308c4922560bc489a513399ce0c1c1e987570eaa1d645a784070b860e0c9768cfe97f31c943ac872f040e082c63c85ad1a0a10162ce8b4484e747041398277058a46d43ab8755224a4b145fc925b224a4b1413991330a5e09dc16291b5224a)))) (q (q (ReplayFast.packedGroup 6 0x14b40fe807d01761e643ce87a1119e232c446885d108622ec5ae912519f6345c91ec7030cfe1ba25aec0210a5a170420f868300d62d743bb467f810e1d5c3aa849b24761b6c33f523b8936021c3ab875524ed2d760c1831100fa07f4184875916ba104c68b4b5d81761e64467885d0f3a232c42180870eae1d5424d87010cff151c2a185ff09e6121421384ee80d707f403e83d300d60c4433f806b06220c1c29680bb24b61e643ce879f119e232c45c885d108620bc5ae406ba47603a406e808700ce313c3aa875700d21d641448a2f006601ac2778b3b0a0e12ea91dc30724752d762018b5d0eb61d6438b923d1a012d763aa875916ba1d5c043852d0eb61c5c5af86db093649de8bf8489084e17fc98784eea4b714b418380bb0f3e22e4417875b0eb2341c38b8403247b2d7c1958a2ea47714b405d879f117220bc0338407880e0e0c1464d1f818a0d02341c5c1083e00843418d1f2476039c0748d170626340291dc021083e17043418d1f010e1d5c3aa80d709e210c421382fb0a5a07f403e80bb0f3a232c421912500421ddc66b923d1a25347e04387570eaa035c278842709da13cc17d852d03fa01f43ac83d31a3e02ec0748d3524962d6268fc2fb03fa1d643cf88b9105e101c5ac925b145e09e466e46838d06347c919c0e501ce03a468b8d01233745dc65b4d1f804214b403e81fd0b821a0c3bb830901761e7446587e31a3e01f40fe83090176466c912c1830eb246fe2098cd6a3371e8444688bb06121a1498e51698706105a68fc30903061d6466e8d17047a1a1420b838305051a0e01085c103fa01f43ac83d3060e1a0c5ac8d1f01d2492a68fc52d01761e64467885d1a3d457621880f50a35347e3ac8b590a5a1a1466e87550eb22d7436d849b0a8e17fc93b8b448d071a0c0748d348d073394183852d01761e7c45c882f0eb22d642038279145d17060c187590b821a0c8b48cea8eef449468f46838b82008429681fd00fa33e46688ceb061a457498d87770d0545760108cf919a20c3420f80870eae1d5406b84ed09e213cc21392c68d071f8c3d8830d03061d6420b8383244a457414f8c77247633a233fc0e7237d170620f80870eae1d542e080d709e2109c27684f305f64b1a2e0c41f00424c6c8cd92e7010e17042e187570eaa33c41e880c526290f46678849b0a5a01f40fe92e701761e64467885d19f21d6c3ac83d1263e1c5c9198ce687a333c424d852d00fa07f497380bb0f42223445d8799119e217467c875b0eaa0f4498e867f0d061c8c46288bf115e4c7c38b8ce70e061ad460a531f80ce021c3ab8755051200cc27784f306821bf42a1531d8e021baa98dc0e919e1466e010919b19f14c4601c8090a3370084296807d03fa0fdc69280bb0f42223445d8cd10d0a1bac3808cf09a4705941d84b3f9a5a1d64691441f8042170c29681fd00fa349c074841f05f602ec3cf88b9105e33bc59f8d15062e0c4c66d8cff0536466a59fc5c31a4e34b43ad875907a62cfc1889300967f170c59f8d2c9a47480c5ac441f8b86349c07480211a5a14b40fe807d1a4633bc18480bb0f3e22e4417841ea6031c5c67f92338e062d7a49ccd270eba1d6431e93111969107e0c18759197a0c240fe875907a648cc49e8939080632d406c80fb083e33fa691c0210a712cfe1e981fd0612101c2e18cdb24660e3c1c38cb504e6059468540218eae1d5459f8021010e14d427884311a4600fc24a93011a614c6690d87f4a60301f40748521122e0bec18a8319063634146708d1b053607ec13b4021967e34ac03e87551a6203a428f802101ae0bec18a8319063634146708d1b053607ec98040218042245a98bc51f085a45fe24d848680432cfc6958d3103061d648bf8b3f09360314065851f01d2008403e875503f633d418380bb0f321e6c46788d110ba1fcc37986fd0a8613cc26484f509ee0b2c6918c5123e70b3c8f9530581ce03746244b3f967e0c6c17d80d70192170c3ab8755260a345468b931589da13c4279842724b54c1659f8319062a0bec06b80c90b8607f403e87570eaa4c1427684f109e6109c218925b19ba3404690829b01ce14b401f849504ef09dc05d530d90ba150a982c7551a4e33fc66d80e90a460a6c980c0bb0f32233c378880525f31bf420f8332967f1d5459f86faa5e3126c8a5c4951a412cfe0108b3f25d6170c0fe807d0a6a452c97c52eb83061d642098cea997b104c68a4b3f8eaa4b9465e830725d6170c0fe802100fa1d541398d27020a03a429180bb0f3623443dd87f3031e1bec06580d1018a48c459f82c6997b170c3ab875519de32f40438535004e13c253ec2d314f94bae03280210eaa32f418392e50eaa1bec03e85c31a4e03a40fe852301761e6c46887f30f761e64467878100ca032c062849b24620b1c59f818f2503000c0375231846e08f41448cda967f06cc3ae875b059e2cfc05080a700b2144259fc75d0eb61d6428b8c4d01162cfa010c021246145fe2098d1a8043008403e87570eaa4a04043853509da13c4279842725d60bec18d917f1a2d4bae3aa92e525014b4e8928d16a50300842e181830eb2345418d84128043170c3ab875507a64b4c010802701a24a02918d2eb1a36060c91852eb87a633d2974c1830825452e693852322954b9629a86faa297060c3ac8d151a4e0c6c91d80e9082e) (q (ReplayFast.packedGroup 6 0x4cac98a514b8eaa0c24623899101ea4c5285cc2c50fbe008403e92c70eee14bc85c91c92296210c465879d017607c4993919b19654c9e8bb8d16a29714bc3ab81830c42162c8a58427085a492c90192310911492e3ab8755244b021c27851c9861a33728a5c52f0eae060c310858b2496122a85cc7df058a4b1c3bb852f0eae00840c1861d0c4618842c5807d093642e4273914b0d0a46fc66b830922ee02ec0f88caaa2970b140108757030618842c5861d0c461f7c9638777093642e4273852f00fa452c8f751bf8d0a33428b4c489215a151a273c52f0eae1d543cc879d119e232c42e88430a82121424484f3084e139c90150b989361f7c16292c70eee14bc3ab80210306187431186210b1601f42168485107e210c46788cb10ba1e742a084c92172452e0c580bb05f60c3491242c5858a1f7c68b875901ae4ba2162c7df004214dc3bb85330eb61d548a582c50e2e449468a8cfb0d5e1c0c60a4c0f830633fc66d92030536303a65ec79d1196210c3cc88cf10ba126c3ab842d262e1214342858b19a6185c381912a858b1f7c01085370eee452c18485330a3a035c03e817d03061d648b482c51a2a105c8bb83a7070648148e48c80858b32f43ef80210a6e1ddc162914a997b008429980d70fbe060c3ac8cbd0a3a01f43ef80210a6e1ddc8a58309031602ec3ce88cb10861e64467885d09361d5c21684850b16185c31187010a8d45a63ef8021229614cc06b81830eb245a465e80210a6e1f7c3bb80d703061d543ac86af16aa1a148df51698fbe008429b877722960c24299851d01ae01f40c18759031602ec3ce88cb10861f8c912823d0d0a4c5c14191691a294c863428b5d19a54bae181830d19a52fce0348ce719a20a6c3428bf2a2971f7c06b92ea998f00e421684f7011e1e443c788cb11a2210c42f8cc69a5f0e3c59cc6af15dd1f7e3ef80dd01d2313c04180e71a0233c41e980db030601a43ab87550eb234bc98a92c7229634d42768cdd0a0e1a1497884bb16714c56033831101b134be01085331a5d452e9638d219a4e34d43578d209a5f1f7c0748021263a349c3de8cf09a431d543ac841f19b91f7e8a580211a5e14cc98a87550a5e148469a9327010e1d5c3aa853309e210c421392c7060e01f466e8d011a4208f414d803f092a01c43c088cf0ede1f7c00a9145020604141c38c6719060584686514b8eae00840c18d2f0a6618842c580870eaa13c4218842709da13cc98a830703f601f405d87990f3a233c465885d1086452a980c4a70a814be604387570eaa13c4218802709da1d6c18880d901ea43028a5ccc722961212697d3211a5d496e20e8b32a24f07ec03e925a9a5f4c54183807d03f602ec3ce88cb10861e6c46887f30f32233c42e83d30042060c3ab8d2f0f7a449c310861d0b16188c91884850912004c16686db0a8e349a918c49b1a4d449e98a830700fa07ec05d879b11a21fcc69787bd224e019c36c83d30eb61d6406b8d2724620b1c1679301234f031406b8338a257188c2a351279a5e1b6498a83d30f7a2cfa697c0210eaa34bc8938d2d0a6e4c9a893d315060e01f40fd80bb0f3a232c421879b11a21fcc3dd802103061d5c895932d01ae0c64310858b224e1212697d1a7262a0c1c03e81fb01761e64467880500421d546978d2d19b633fc29b829b25f21bc2697d315060e01f40fd80bb0f3a232c421879b11a21fcc3dd8799119e21741e9802103061d5c8959333263a18842c58485093e34ba8d3d315060e01f40fd80bb0f32233c42e802103061d5c3aa933506224cb469685370dee187437e8d270c46469a996c067262a0c1c03e81fb01761e7446588430f3623443f987bb0f32233c42e83d30042060c3ab87550eb244ac996849b198e121427984c909ee162c97d89350596188416780c50a6e0294629533580421d5499a8d2d0a6e4af299ad315060e01f40fd80bb0f3a232c421879b11a21fcc3dd8799119e21741e9802122564ccc99683151a694cce0c187570936331c24284c90b160b34310823d0a6e3392996c755263a1bec69a531d8a6e34d2663c757093612146638540a62b008498e93150a4233c298ac757030614cc30e8623010e1d542788431084e13b42798ced262a125441f88cf10ba1504678531da63a14bc98e830f03f6008403e80bb0f321e7446788cb10ba210c996932f99de1d5c2169315265e33c4673870309364cc62a38cc709094c560c187570c42162c98a532f862210b43ab80c519e2126c242858b0c2e188c92a8546a65b4ca498e532b81f61902994c30f00fa07ec05d879d1196210c6778cd10d0a4c5c678531d804233e43aa8537263a4c9e18c86faa63b4c3c98f932126394c9614d9323871e455a990c5270a42349a98fc3010616334a98ec1fb00fa02ec3ce88cb10861d5c0c185370c42162c677842d262b121424d8cf0a61f14dc963c7552579496e082806b871e484a010c02100d6496c20391251a351a0e9508c86880f1a0c03e81fb07a634f42038d051a622d763ad87590e061c5c5af440796ba34f4297830901761e6446787810f3a232c42192c700ce1e7c45c882f0622101a963cd3d0a5e33843429277945a121a92dc06b19e92d7624d8d308d0703a469845c199c234f43aa8759083f1a145aa406b8042107c2e0868300d648cc2e08021083e1a0c03587770612) (ReplayFast.packedGroup 6 0x346c5a5861d25f23452203c79d1196210c3cd88d10f76316c010807d03061d5c20386210c3a162c97c84850c1200446214407880e33d248bcc5b0622245a5e9c3d118b60c44033802100fa1d5c3aa8bd3031a02ec3cd88d1109a348c67587771696345404392de9a470f4462d831100ce00840c187571a4603ec4b980d89a471e7c45c888b00421d5c3ac8b4f0c0a0f4c3158cac97a7316c188891707a3316c18881830eb2104c1e84b4b885a4bb24f1cc5b03060c448af47858eae1d645a746838e5e1c942d6875d0c7a1d5c6568c770c5616745e943d18d06316c188802100fa060c3ab87550eb2126c1e881fb22964cb467587770a66345421686af1a462d2c427817f1196331c4f187851896075c6318cc5807601ba1e8c683031a008403e80bb07a21e6c468884d198a346c3bb85331a2a10b46914cc598b61a0c0c6807d01761e6c46887f30f760f440628311004233141e98197001e4bf2662ccf50a6618263ce88cb10861e64467885d265e33e21e8c49b0d06316c1888067004201f405d8799119e1e041e88609266e34241448241198a00f41558070945b02ec3ce88cb10861e644678781093628b48bf46098bfa1d5c392872f0b5a332463e43d180fa02ec3cd88d10f761e6446787810bfa14e424d80c500424a143cf88b91116131462d8311004218242cb83d0a66f0c4403383a105191a0e29b8683265b07ec0fe8d1aa6571d7410d862b0c7a4caa67bc8cf0f0201ca341c68318b60c443aa86f30e1e00843ab8cf7266a34749968d08a66b0084999c7570eb24b4a67bc7550de61c3c010875719d233dc996c2b714c11a0e29a8537018a316c1888067004201f4392872f0d0602ec1a0870f051a0a241d082410b5a4cb43ab9335060e31f468e933319894cd63ab8cf718ee330c999c59d055e295a5ebccb3060e32b2341c68318b6126c1888067004201f40c187550f321e6c3ce88cf11a2232c42e87bb0f621bcc14686fd07060e842a38623266608d40d992a117ae31da999ccb3197631c42ce87de8d07008403e875d043618f434180bb265618ac996cd1b060e33d2995c75717d91a0e62d849b0622019c3aa87990f3a233c465885d0f621bcc14686fd07060e8496b868298b7060c3ac917518b50a0614080baa6530c148a253278c56089a62dcc5b264e345a902c777240a335a993cc5b264300843ab8759169e0f4c67852d387a62d3a699c7550cfa1bcc3878d3298b714849698cd718b6008499092c70eee48163ab9204a643008403e85370a661ddc68a8685085a4c5c691930b90824bae468884ca5a7148462d92d3258e34943ab81830c42162c963807d03f602ec3ce88cb1086317296ac08709d9317624d8c5ca5a7316c29b8d25093614dc299807d03f602ec3cd88d10f761e64467878100424a149948cf8a50b0f4c940d281032d47ee05d8799119e1e040388005228534e619b80d89a474bb46754c7f8c52181262dc0210eae316c9638c7f250a335a63fcc5b258e349424d8521004201f40c187570e621c943aa81fb01761e743cf88cb1172210c4458c5d0b1631fc69c808709e2009c018930b1a46056a69cc79d1196210c3cd88d1109a1484010807d23f645fc69c92030d0a4bb46684d399a7a164469c51fb8eae120c5fa4c7f8a42126c963879d1196210c3cd88d1109a1e64467885d0f0200843ab875518fe4b4c04384ed09e213cc213854323f645fa969c49b0a42008403e8a2d22fe480c34284d519c232ac36d92d698ff1d7431e80210eae1d6469e8cbf19f218ac63f4c5d890a1224213842d2496480c6964c5b80421d5c62d8d1b19ae07f462e92858eee48163428bf498bb035c290807d0eaa14d468a8c5d262e19f4379870f1a39317642188cb0f3a4b5405d4c5b8936148418f807d03f64a1469280bb0f321e6c3ce88cf11a2232c3c087bb10864b4c2c592eb18b605740378007007645fc636868518b9316e068802102fa060c3af875d0e621c94902815b0762058403781e7007a316a975c07d03f602ec3cf88b91116008498552d38f3a232c4218799119e1e0424d852109cd4a1606b849b004201a43ab87550de61c3c2608ba4a47f0c1c919c30b19a11f7e3cd879d11a2232c3dd88430fbe1212644cc890cfa33842ce8c74991334ec2ce8c88a40b07ec03e80ff020e065c0c883d325091f7e0fd802100fa0044216819707a633ba010c7df2466008249ac0bb2386051a010c7df00424b4a3d1c0bb0f321e7446788cb0f02210c273c06f058b001c2424021926a1d5c0108183058a187431187df00fa148424d84e7197a1ddc8928ceb19f60c24381854710ce20cc3d180bb03162d7265ec319122d139e24d8521126a1d5c0108183058a187431186210b161f7c03e91c90eee4bac902818b017632f42735205a64247ba8e4c49b0a42245c18d91c9090a109c216924b1a2947263aa883f119e21742a390a78dfa1bc249ac7570042060c162861d0fbe24d499390a6a29705f43ac81f1240a32cc85cc3a7082d24d685c831103061d5c01082c50c3a4be4310858b0fbe01f43ac8521122e1ddc49a8d1519de45dc20b8309196a0e0c1d381f1247e320249ac7df058a00843ab81830c42162c30e862321720c4424d89170eee148403e875d0eaa1d642168485107e210c46788cb10ba1e742a084f70992452c05d818b126a))) (q (ReplayFast.packedGroup 6 0x1a14664406ba5ce126c074802124fe2d34699807f01761e643ce88cf1196217442185410cfe17fc645806b19c934ce8df8cf8969b4b9c0748cd900fe2d3266cccd118ee33261c78b20991303a428e802124fe329c18791b5248a14cc5f88ca301761e643ce879f119e232c45c885d1086222c33f8c7e969b02ec3cc879d119e232c42e88432475133601081830ebe1d743ab8759062a310c2668c991a2e02148b381b1004604248a5802124ca3264924851d0a6a14dc68a8d1b085a34ca266d2c7099a00843ab87250e5e14dc5a68c9f07a244ec6448c82969b008429b8535099a1d5c392872f169a3274695913b190232262d68cc8969b322406880cb062a060c3ab8759169a30fe8e681b0969b020424d80210a6e2fc428e8c43062a0c7c3aa8c93060e2d3405d84f70f3230fc37988cf0e1e1e04652928719b20abc0384c89804214dc5f885350a3a032c62181830eae1d646448cdb19de3274695830b00fe42e2644c0210a6e2fc428e919b227648fc21680810936310c18a87550efe02ec3ce86f311961c3c4218c890909466e010853717e2147462183150eaa3244185877f0cfa1bcc607c70f1949133662183150042060c3af875d0eae1d646078c991a2e02148b381b1004604248a5802124ca3264924927f0a3a14d429b8d15099a346a8bbc08522ce06c401181092297452c06c4c0f8eaa0c546218c0f0df5310e010818301ca03740748cb7189e464464f4c0f804214dc5f885350a3a032c621830700fe0c540c187570eb202ec3ce88cb0f62303c64f83d1227606c48bb8c82981f00840c187570eb2303c64e8d2b227606c4640917781fe4b428afc0210a6e2fc429a851d0196060c3ab8759181e32746958cdb217344ec0d88c8101fe0e3c8d24c438042060c3af875d0eae1d6498d8c4319e2324c290808522ce06c408490b9262a452e07a80fb03d942e60108c93227631dc3ab8759010a060c0d8810918be00ec93f85350a6e33bc67a84cd899a34ce24d859d1a4701bc666c48518b746043c04c43a58e4c6c01085350a6e33446778bf10616020428e8315004202ec3ce88cb1086303c64f83d11a6644ec8eb8c82981f008493f84c916992fc60ff8203190e44ec6514b4d8102126c3aa80bb0f321bcc46786fd26191dfe040877f262d008601080e701d234045a6802101d203948cd4bd399ae1ddc3ab87550d0a2fc25a6c02101d24c8468b496f883a2cb248bd1db19991f7e2978d06804344940108d17266a1f7a426d21919c91f7e67880218a4200820bfc8c311410086892817f0eb6245c38b8021181e1f7c0fd89e30eed1f7e48b818d004205fc3ad8717181e1f7c24d807d0eae1d5405d87990f36233c468885d109a2d343bb8ceb0e062d2c4b78543261234525a6c917031a01f405d879b11a21fcc3dd8799119e1e04010817f0eb61c5c607849b17a60f4c5a64bd38eae2f4a4f1c70313c5245e3ef8755122e2fce18d86fa922f1f7c65e81830eae245c0fd932d0c4218742c586232391245e24d817f00fa245c97f80bb0f321e6c46788d10f021eec5f98c4307a6335c14d80729887008403e928097e701f40bf92ff01761e6c46887bb0f32233c3c08021255a4a0248bc17f122e2fcc98f82ff19ad2fce48b87df093601f405d879d11961f8c3cd88d10f761e6446788050f0200843aa8cd119d60a6c0388003000a1bc40cb827b0dfa0fe4199491782fe339a3efc17f00421d5c3ad87550fbe449438b8c0f122e07ec996877719d614cc3818d150d5e2fda48bc02102fe1f7c892875b0e2e303c0c6849b00fa1d5c05d87990f36233c46887810f761fcc5f98b4d07a6245c3bb4b4d804201f43ab8759032e2d34001800f00e20c9c1634c0f8eae1d649568b4e97e71d6c38b875719ce2f4e67c89178e062fea3efc91701ae060c3ac85370fbe4cb485c91bc8fbf035c0c1875908261f7a498cd050b3a31e23efc5350a6e245c06280d701a2032c24d817f004201f43aa87df25fe02ec3cc879b119e234442e87bb0de64bec37e85470a8613cc4988d2b1a3613dc1e98c51032606cc05149318c4a4cd468c47df8a6a14dc24d817f00fa33ac67a87df19cd245e24d817f004205f43ab875b0eaa245c38b893103f607f43bb89e30e06334c6828ce70d0a14cc5f886af181d278e3ab8bfa9263449448b8931093605fc4f1802117a62fcc9998cd697e701f405d879b11a21eec3cc88cf0f0200840be829b23f601c434280030eee4ae40cb4bd3a66633ea4f1d1251a4924c60bf817d0936245c3ad871717e633e248bc0d703061d6429b891708264cb248bc75901ae060c209853702fe00843ab8759122e33846828d1b053633d41e98a28922f126c498891692d318a42a349318a6a031406b80cb093605fc03e875525fe02ec3cc88cf10ba1bcc37e8543266a13cc66b8d1519f613dc27a829b227e312c8f98d12922f14d40bf807d19ce33ac3efc30101761f7c203c59119e505fe0c18c5b02fe148428e85270a5a1d5c6988d2725f218720bfcc5b062205fc3ac92e887a314dc698417f82fe345c01087570eb24b4c678817f98b60c44033802100fa060c3ab875907a2101c0fd914b22ee03ec99680d90106021c4988c4b1a2a05fc66346098c5625a2203c9e307a2316c010807d03061d5c24d8bd3122e063405d879b11a221342038ceb0eee) (q (ReplayFast.packedGroup 6 0x10163aa8757010e060c39287590e5e33243d091670362310c01880ff021213c4277851d0a6613cc2d684051936320c05d807f00f631dc67a8c472322131a641c7990f3a233c465885d0f62333464192d11a61333624d8ca18e06150a64dccf918da34d403f803b24e910160d9802124fe341463c893118c2339c6808405007601fc24d82c3254a2a5404f8c488f4300840c18757192a31bc8da8ca701ce14bc05d87990f3a1e8446788cb111a217442188bb1942492c213843119361254242858b0b3a18846514cc9804244ec64a91b5194e039c29780bb0f321e743d088cf119622343c0885d108622ec650924b08624b72650c021194e14bc64a80e70eb614cc64f8717194648f44f147738a6a32f2035c75707220e34010818300d602b405c8bf10a6618849258c550b16109c218913b1936325464892f1007e0a6c666807080d70e341c8931f0ee61d543ab808703061cc439287590e5e328489d81b1077200c4278806b0a66320c66e8d310b5a0e3c663c59d1625328698f87730042329c64a8c9123fe14bc073829b251d1dce01081830a6a492c01884312242326c64a8c91236a00fc24a80e7053601c43c088cf0f3202ec2908c9e899b14ac8c1439187220e34010927f233644ec621848b226a466c3ab8759010a060c0d8810925ce46143b984cd19de319403f803b01761e644678781246201ba266c7570eb202140c181b101fe44ec973802124fe02045a680bb0f3a232c3d884cd239e1882266d2e7010202ec3cc88cf0f9a1e04010927f0eae1d640428183036204248b381b3234a133466386af2172322620e82208ee7466c3ab8759010a060c0d880ff22764614010927f0ee6020405d879d11961ec45a68c890d5e46640a34c89a5a233d25a6cb4d19151dce6778c811a5601fc2ce8934891733fc67386af1a0d0e461c88cbd0722122c89d8c55071a310c98f877319fe336c9928c8098ab00840c187570e4a1cbc4268bf09887060c07280e723a24c123b9c42d0a4e020498f87570eb202140c181b101fe44ec05d87990f361e7446788d111961e043b987b10fc6310c62a8c75241e051a62ac7570eb202140c181b1021203fc89d823d002a00ec6308c5505360e3c8a24c438eae1d640428183036204246738c5f231e3342426c5a90c41122e1c88021193a32f42168527071a008464a80e719220a6c2458ca10eae060c310858b093e12143f3ccf7107d122e0108c910536324c29380810602039c93f87570eaa1d645f880bb0f32233c378880510ba1bf41978c9f0586126c2a184c9169d0e461c6875901ae032c3ab8183072206c401780d10512122a33fd2ff258a339a266cc4318be33c401d931289171d64065875703060e341c881b1021203fc89d80210a6e2fc4621851d263e322403f80bb0f32233c3c0848b18863374633918f1a01122e1c6931f004214dc5f88c430eb2035c065875703060e440d8913b01fe322403f87310e4a0ee48af89168723008429b8bf11886147406b8755192a327464f8ca30602020424d80bb0f321bcc46786fd10ba151c3128ca0871b008493f81830eae1d543ac84cd071a32649328777010a06c49248031072201fc18486af1a2a13c428e85331886345c68d849b040244f21c8cceb071b13340c1875d0eae1d6c3aa884d071a0c448bb919b010e13b4278915d26290e362668d25109a00840c187570eaa19fc310858b1992021c27684f109e600c421384312242326c6538c9123fe00fc24a852f091620fc4208847119e234444688370ee61f9c226844b004249fc32391b5192608f48ee9229002a0a8c14a8391071a15448fe4cc9909a1d5c0c1867f0c421334392872f233644ec2d44c5d871e4b2a33fc4cd1a4a213401081830eae1d545f8867f010e13c401884270862448464d8ca723fe125429784871316210c465879d188602ea33fc725099a3494010927f0e621cbc8c2867f237a44ec1dc85ad19b201fc62e86af240634ac8a58c8098bb1d5c3ac8085030606c407f913b00422fc4645919919ca0e3c90980e501ba42e233fc4cd230a00845f88d25109a49fc0c187570e621c943ac80e92386021489d81b1077203fc66c867f00fe02ec3ce88cb10861ec462e8cc90b3a46da8e1c0e9230a00846538c91193a1a143bf51778ebe1d743ab875922ed466e01092ee909b1334010884d234a2fc48cd92e701a246f489d87570eb2032c0c181b1005e03fc8d2851d24f60e0c6218d31190633c42ce91bf80fe484a8dec021193d466e426919b234b008493f931d0a66349c3578cf0a3371c94266884d00421cbc69a8c9f19ba34c4342913b190616b48a5c59d17c933666998cd89993322c6648ce4991314746778cd118ee02041c780bb23864882426c0d701a2032c26681830eae1d6464481b1005e0a24035c75901961d5c0c181b101fe44ec010927f0e621c941dc806b0a66213489ac1ff191632045a6c6af18ed213697380e90a3a008493f8b4d1a6601fc05d879d11961ec44268685191633261c78144969b03a428e877f19b6024e6648c8080d744ec398872507721d643aa80cb0eae060c0d892e701fe00c48b381b3093603a428e802124fe2fc429c84ef09e619fc035913500fe02ec3cc88cf0f1a21742a185410c561e141618093169a1b6c85cccbf2322314a5a6c75717e919fe69e8ce1190e) (ReplayFast.packedGroup 6 0x7a40c1875f0eb60bd43ae87570eb218f44ea83d30b82170c4e08b3d168e2cb453f808b043e31024eac75d0c7a339c6238cad19ea33c427b841d0c562d924dfd31f03f601f40108c231862309461380ef0a3e0f4c11e80bb0f3623443dd87f3058e0b3c16982d1182e30840418057137e46c40798c190142040c0d9818e937f0f4c3ae875709da060e29b8c828127060c04991c125dd213668b8d150ebe1d743ad87551896145c0f484f7036e27523fbc62b17d917063ac8c51197634c40db84f7137d13b63ae863d00421d5c3ac861b186a30c460f83d18c562d1a049c18301aa4b1c0498d150eee1fdc1e88c7d0e621c941dc8cd701aa4b1c3bb8685004230ac3af875d0eaa1d645e98b55163e170c0c3838b1a3627cc684820b083f05b40f343d181aa4b1c3bb8143259a170c3fb8bd281271c940c180d5258e1cc41e88cdb1a5a480c20f83b90125107e693875d040e085465a863d1a5618ac5ff43d1830603549638d250e4a07bc398884d077213b410585c107a2107c3de8cd0883f0e3c8b0841e87a31d543ac83d107a62ce22e0d18500fa00843ae87570eb61d543ac8c3919ca322c69a8cbf25720e3c08280ed15de2bac5769213099219f42408ae71a7e2b9425b851089db21340c180d5258e1704276484d83060354963821518aa13b62768cf487231674071921283071d543ac818307224bbc0fd8d1519ae33ac3bb86af17a61a140c58b5487230e4464c930f17e10e46987932c8307295c1c892ef0e621c940c183b900421d54397884d1856345466b877718fa1a143578bd3163e170c1c58d1b1a1205bc2d4928a909b1c941c88a5725de1cc40c183b90eb20f4c4268cdb190234b4901838f15d9213652b839125de1cc439281830772170457487570e4a1cbc4264ae987a62ba43ab875919362c345754c9b883e3394621c6af24ad107e3aa8759071e322c5a6841e97ab1ef46724b0d818a03443ae875b0eaa1d645778aed0d5e13246728ae70cfa145c2888d3f009a42ca574c0210eaa1d646118c1b1a5e30e22e0c3d30e621c941dc89170b86170469e4a5787221cc439281830772336467543d19a662c821c8c7310e4a060c1dc839119323244637838f0e4a1cbc98785ad198e328a1c8c18307221cc439283b90eae1cbc98785ad07a2345466b8d1b18fa16742e18b0d14ae09e45ea43d18e5e1c9498785ad0eb20f4c48b827307a2336c695838f0b3a2ba259fcc75070e31ea1e8c72f0e4a16b43ac82730b8633841c78ae90b2a34da1c8c7310e4a0ee46758cef19a231dc1c78c770eae1c94397930f0b5a33d42ce85c31619060e1c8818325de310c1e8816307a21d7c3ae87550eb22cfc68a8cd70eee481434286af16aa061c8b589f2967f0f4c59f875d0eae3154641c6410c3931561e987550eb244cc3d08d3c9887060c1c883d102c60e440c18c431a2a0f4c59f4c43830646d41c883d1071a1d543ac8c4319ae1ddc34286af17a62d540c391ed13e5310e1e98d2107a61ef428e80c519ca32fc11e80ed01761e6c46887bb0fe60b1c1679137031e040c8ca45c18d5e17021e8c0210eaa1d646118c2b185e30e41e986af083d060e963818300420f440b18c1c87a314dc0c1802118860f440b18c34988700840b18c2e87a3060c1c881630b8600843ab875925a630aa0c1c38d07a2327c64680ed03064b1a1e8d2c707220e3429b8183107e303c3d08cbb01da0f42607cd2701da32d241fcd1701da32ca3d0c5c3266518260108c1f01da30c21c8c021184a058c1c844ed9a664ad21c8c391236a32b46778cf90a560e3427680bb09e303b467844ed99f214ac3ce88cb108610b46998cf1090e125c6794391804230940b18cf1062a008461280f9192633bc032838d0eba1d5c65680ed03064c3c06c863d19ea170c304438d871a0c1c1828cd6871b48cc67541838a6e14740628315236a02ec3cc88cf10ba060c1c88383071a49fc64c8c9d193e323465189170c56132492a8544880f336c1c38d0a871b147405d879b11a21fcc3dd8799119e217429b80c5062a0d0419c86fd0e1e0b3c1c683d31a2e32cc68d8d1d09324b5a1c8c51d01761e7446587e3018a0c541c88c91047a0a0c33e8c0f06810e4628e80bb0f3a232c3f1879b11a21fcc3dd8537018a0c541a083390e1e0b3c1c683d319ae347411e867d05050e36163800f047a065c66d85c319c1060e3cf88b9111614746778c9319e233d465685c30c56101c3014021a24a0082035c51f193d008601081830eae1d543ac838d00d6326467d9265010a44ec0d88c43006203fc1c88d1509e213bc28e85350a6613cc675818d0eee346c03f8201190602ea1c8c02100d6499464c87570eb202140c181b101fe008c017838d188649fc040839119ae33ac33f86af0eee0c6429384050402346c263c5371979101605d879d11961ec48cb439181020084035926519321d5c3ac8085030606c40848c6322ce06cc1c68c43249233ec8c7878311a21e3c1c881f31966345c8c88c4b09ee023a1c8c38d00d633ec010926519321d5c3ac8085030606c40848c631886463c3c088cf0f5a1e6417f808101fe02ec0a3851d0a52162c3108d1a80d70e3401081830eae1d541c8808700d619fc3b98405015a02e45f885330c42492c2768c550b16109c21884f32276325465392f1090a327c41f90ab1999))))) (q (q (q (ReplayFast.packedGroup 6 0x18f468d85c30fed064e0498759032633fc65a8cef083a1b820c9c06b0126064c163918509e20cc40fd875d0eae1c9439786410c2e16a40b3815f02b22ccc6218cbf1a2231b40da916e89e31d6c38b8b3919cd0cc64ea87a107a6341465d841d15cd0b1e035831901261d7c0c980670eba1d6c3aa8cbd0196031429b896f009a1bcc38d8079051212dc12085111381064e0108c270326131c5864093812634540358ceb058e1ddc3578021185603e465980670eba1d6c3aa86831a2e2134389804d00f212dc68c86410a22344c31884f5176d024e0498021185e01ac1638d2d19de07ec0c68311236a349c607852501760cc407c83110f3623443f992d9253d0cc6033878481270b1c04983310f7a44e2198c4f11959024e03591b501260b1c19881fb031a1d343dd918501751eee07c831100ce1e6c46887f306720b3c94f8785846e0a223a6c18d19f233c429580f90eae10b405d87990f3a233c465885d10861a0c37e933100ce1234247807900a633b2341c0f909db0c441a04331804230e43de8c24858f024c03583110eaa14dc37d4183830632dc0718c40830703b406f8c4e8127024c68a8d1b0b86346c659932b1a2d024e0498cef07a624e46954093a65a01ac18891b50126019c96d8331058e32ec076851f0eba18f49738183058e34f467a83d30d5e08ec1e8d17b05990b1e3ae863d0eae170c3d087f71959024e0358311236a1c9404980f90a4e0d04387874d062203e41a086fd06720b3c1e8932d058e02ec3cc879b119e234442e87bb0fe613b46988cf10b860f4c94f800f032d13b699684ed19ea34ec1e9929f09320b2c00785430992065a276c5c3122e0e843c283d30d050f461838bd719ea33c42e1932a858f0b1c198cd310f4233c2163c0ed195a1e8465d41838eae1d646618ccb19520f4c2e183d08127008461283d309d901ae0498183193a01ac64a8c9f004230740408c99263e0b1c57281ff02c631ba163c021183a1e7446587e302de324464c8c9724860e1c92c4273804205bc60e406b830632740498c99263e3254646841d04e601ac6538c950eb61c5c58f8c9e80d73264648806b01020b1c07581f501761e7c45c882f0f32233c402841d25ea0cc4649927f0eb20b0c2008279166109ce049818319324c7c64a8c8d01d6327404081f5194614b405d8799119e1f3420e8ca3191a03ac9938c9e8307024c010875b00fa060c6158d1519ae33ec17f827314fa345c38b8ae915ca0ec43ce8a6d1a112ba63bb8cd713c61a140c591ee94fb335c67d82ff004230ac03e8ae902de342414c8a7d03f22bba53ec7570a6e082c30e86231a2e03bc28f8021185603dc5728799119e2174163913f0a8a08c416784f714f92ba667d8cd707622ba46844aef82c631f2574cd1b265a008461582ff00fa345c574879d14db232c3d8816318fa04141c58144876300840b78c2a84e7060c0498d1500fa32cc0f88273249e33ec6598cd70eee1d6c38b8d170e0603ac17f80bb0f3623443f9875519d608f435782c9252a29b2139c3b104e5234e03188d294fb47c462548d380a201e21d8c5370eaa234c3ae875719050b1e29b8755214d09ce6598cfb1a36170c3ae87571a2e18f4315842516f5060e03e8093004207ec98f818314fa09cc6178cff1a5a349c29280ef01761e7446587b102c605bc6408407254109ce049818314fa09cc398872515de0b1c1d88c4319a22d5467442c78eb61c5c5ea8273a63e07ec03e8d0719ca34d428f80ef01761e6c46887bb0fe6008461c80f703f601f467c92b9047a0b1c16782d318a647c48d881b304e631b25eac16f17a700843aa8759184a30c41e986af24b92d5620c838716052cce245925695cf1d5c3aa8759165a2ccc2e186af1a7929f60498ae70126060c98f81fb00fa1d6c5778b0d14fa1c5c59c83d31a422b943cd88d10fe62d5411e8bd496ab03c402680830eba1d6c3ac82c7059a0b3c35780a5197e144420e90b5166a1c2469f4b3999f232b4678841d163f1c0c5ce4a7d8126060c3af8aef0eba1d6c3ac82f503d22c7c53e809303061d7c577875d03d22c7c11e83d3263e07ec03e8b3911a21e6c52b8d2096730f4c03e87f30f7a0b1c1698c52963f32b4623841d036e273a586c0210eaa1d6461c8c25183e1abc1e9925a95df339c3de8d0683071d540c18aed81a6035437d4a7d995629f462241838126008439887250eb2060c6178cff19de0f4c573816f0762342c2038aeb88322b8a574c0ef0a4602ea573ccef07a633fc65a841d2411270617880a4937f1e7c05d496f8ebe1d743ad875905ea07a44b783d3137e27042e18cbb14fa31424e0c7570eb22cb453f841d05a631024dfc7570eb232bc6248d05036e170c4e0496f8eae339c6238cad19ea06dc20e85c3138d064e01087570eb230946138c1f0c360f4c4b7418381261c944df85c1032633441e9809319a61d743ab87591956107459685c3030633820c9c093137e27cc0c94ae58a3e48324f9c7250b8305bc3a742738206063a0c9c093137e4c7c3ae87570b82060c07881fb00fa27541e9823d15ca1e6c46887bb0fe60b1c16791f113e606cc0c9818f020a09ca572ca571a0232dc69880eb259d295e28f80bb01de03b465749f381e247da4eac75d0c7a1d5c6738cad19ea33c420e85c30c562dea2e0c75f01261d743ab875b0a2e) (q (ReplayFast.packedGroup 6 0x841b18c2f19b633fc9178cb5190205b41c780eb083a31940d687ad1a52233c3e682270c62349a1b1c04722761cc439283b900d6245c98f817d10420204265838d03fe0d8c06080db080e02ea1b1c04700d644ec39887250772245c0be882109960d8c0b6841f00c6132403c848d263e02041c681ff07621e643ce88cf119621743d88407042210ec0d98391020231846338c6918d618942a080eb18b110ee0ff80850eae1d640d78c5701fe0e3c0a38cdf0b263382203c0850eae1d648b381b1036603fc1c843b18102295c05d922d1a010e460ff87990f3a233c46587cd0f6205141c78cd319564844644438da27631c463c81f501d6107405d8799119e1f341138221190a189c0d98c870422459a1b1c91702fa20842658081263e44ec04280210eae1d646118c27240e306c60f838f03fe107405d87990f3a233c46587cd0f6206b460c8109242e06ba0d6c101028901ae035831100ce011c04287570eb206b41028c3e835b01ac033804722761d7c39887250eb60e341d981ad24e20d8a1c6c06b0327019c1e48311051901ae023806b040a03ec8c8817d22761cc439283b9104200843ae875b071a064c9328c2b1a2a335c6258ceb0d5e05bc3bb8d09062a0e2c1a08d170a2e1c3c27b8d1d0542286a0c9c7570eb2021410281b101fe03ec8c8817d104244ec0c9827307221d743ad8517076233bc6968c811a4e313403f81ff028a149407191c687231d5c3ac8085036203fc011817d104244ec3ae875b062a036428b851d0a6e2fc41638cef1902349c6268d2b00fe0e42163c2c7122d09ce1398b3e832705bc48b80210eba1d6c6118c2f18360e3c2648517160d01ae023806b1a2a0084615841f00c603e403c848d010232cc0be926503e60e3468b883f0a3e02ec3cc88cf0f9a217428f81f31a3218c42a381838ed6089a049c093122d01ae023913b0e621c941dc806b032634940c184070e5a1cc4125843b0eb61c4c263443b80c603e420f807922760214396872f096e05d421d81090069107e027841e898f03e489d875f0eb60d8c1a1440780d603e40be882122761d743ad8051098e1c4c85a8511076232d46968d0b080e480c20d8afe898f02143ab87590682186c069924c883f02143af875d0eae1d6493943b1922e2d3426483b1160d060e035816d01f2018c89d817d104202143ae87570e621cb4392875b0e5e1904263824b0306013403c874b21e612dc1a085a9087614440698617006a2fc407f841f19b632d46778c0f18ba320220fc917169a107c2649139160e1abc1c78cd083071d7c3ae81ed0306459a263c06b0eba19040b680f9227602143af87570e4a1d6c39780510c361c4c85a85a90a22185c29c874d0672029406984c68e9b0cd4171818322ed186e3af875d06820d0c06982e3098f07b48b3418383de05f4410913b010a1d7c3ae87570eb2060c0f681af01fe107c66d8cb519023194626838f037626ea20fc081169a133405d879d11961ec40a283b1871e33443578ce4812713240498273160d064e023913b0e621c941dc819286c70bdc198d24702e90b1e2648b0684e70e241c78cd483270c5403580f90e4a43bc1a0409398ea31c463d841b070e2bda035c17d104244ec0108c23185e307c60d830b03ea0e3c0358c390d5e3092035c081004230c4304851f01761e7446587e300d60a0c11e8c2480d70c5401087550de61c3c33e8c36808f01ac02392ef0632024c0c98c950042307464c80670e621c941398c9702c6106463783b307120a1c50b8241054a323a0c9cc99191a07d46498307192a03ac20e831900ce4b6c64a8319192646d464782d12469024e0238c9d00d64bbc29383191932324c1838021183a46d43928331193e329424c80930b823232049c75503ea03b405d8799119e217437986fb0dfa14dc96b8ca2808f49f402383b10125011e0c983d3008e024c03587310e4a1d64163816f02c60ecc20f8b33098e310c1b18c80898f1d646888c8b08320e24571441f8632019c39887250e990d8e68592f315d50b1e0c983d3008e01ac010875f0eae1d6c3ac8c27058e0d8c5148b2d064a29fc178824105110d8e01084c70c350b1e0108c27185e1d6c61c871717a50a2618c818d80ce0a22023c1fb012601ac8da80670e621c94163818d008e0d8c20f82cf02c605bc1d9927b046e4a7c3fa88cb0f621e146218c8125e64a823c2c1fb1a22322c1c492a0883f03ec9484363804230bc3de8c38808f024c03580210ebe1d5c39887250eb2309420f8cc302c631dc0b78169020a4bdc9508ce906f20ecc62f87ad008e0d8c4678aa715561e940c3811e883f05bc20f42c78126008439282c70b8230ba163c06b01260c4403387310e4a064c163816302de1d361d9828c8dc3081c06c44f1806611da20fc0670e621c94938816307650b1e1e98527058e10b40108c31066230dc24c83d3060e03ec18891b50eae1cb43ad87550eb20ce494182cf184219c411d929f0fea232c42184870df614dc30d8a290d222d22198c3110eaa4b02163c021186203ec3ae87570eb61d6460b851709ee24bc59e861b041614dc98a4193812600844f98c248127064c68a806b19d6024c16387770d5e32cc67d802118561d7c3ae87570eb61d543ac87171a2e1c0c5cc8b5b17ee108c0c38d09083e27da163ccb30eba1d5c68b8cbd0a6e) (ReplayFast.packedGroup 6 0x1fc16644d581021352165c07f0595065603e8194903b233440e4897919a225a3bac8cb0ee9229646588a490eb232c43a47db91961f6a3d4c8cb0f51224646792c88edf233c3b7484b919e22d241ac8cf1095205e41a8816900720d440147ef906a1fba3e5c8350f952206448888090df22444374859912221623e4c8910f91229e45f88ae914722fc4514857917e215a44cc8bf11311de646a8778847f235411f489f91aa22a2447c8d5113d20ce41988bc911b20cc4474879906621e2433c83310cd20f6419883c9117223445d4877911a229a3eec88d0fb9214645c888a909b22e443b481f9172207a3e9c8b90fa520e646888388fb323443ec472391921c8a421c8c70e451f5e46287228ef32304391423f8fae08fa00ac77900291dd63ba80148edf1dbc00a453981ca14e241fc3d303f60c1c2004831820a464a417c06724f520863a1874e8fff0fa488647f787d244023f9c05f216913a604384e88153020c05440a581060292275c08709d513be04384ee8d771d5435d428f80ce0a3a145c06705150a36033828c87c31d641f045df8eae177a35fc7550d7d17863ab85e08bc71d5c2f145dd8eae17720adc06502b5028e04180a28143020c05040a78106029a35ec7550d791b063aa86c08d731d5435c407980c601e21f3c75907cd0f7e3ac83de8fc7021484b41ab810a06aa0d4c085035106be04281ae8bcb1d5c2f247bf898a01aa3dec051216d1eee0108c388f73008461a47b3804230ca3d8c02118611eb60108c2e8f430084616479f8042309a3cec02118491e6e0108c228f33008460f478f8042306a3c2c02118391dde0108c2a8e9b008461b461b85d61d9a29cd2a900d91336328803489971b1c3b344c79026122e45f87fe8877039c8c7441f8d861c6a0f2c6d10ecd078e0f2876503c5101e36a82f087731d0c3a543b1860203ac20e832c866301fc0fd83d30662063a1c6c7f511961ec41c643918daa14421c6c1fb071e4a82198c33105990d8e30e861f0ac2178a198d28d0f7d0b1e446883084e70a64139428783f20e2c8ab4273853e36da110c2211dc20e247f24221871e0e1c77a41b18042306c614838b184506b6419885081771e34049c8cf0f7101ae892804780421d7c39887250eb61d64023817d227601ac05d83b31042024c6178d1519fe342c64092f300c6106457181ad19de0b0c53d82f104820a2a0d6c7310e4a011c89d80bb076601ac0498c8119fe345468584190662336a049c04702fa1cc4392913b01760ecc41080850eae1d640498205036200bc01181ad044233ac357877706320a3a110c1ad19ae02ec0d68d0900d633ec14c804702fa49941c58757012608148c887310e4a44ec1d988210442287c2648a1a835b011c89d806b0176024c102919102fa1cc439283b3104206b413987570eb202140d88023005e088414382c706320e2497b86af1a2109ce3af875b05ea31ec63c8c3d18ee10641dc41ad808e05f43988725227602ec1d98821012608148c8875d0eb609cc28b82c68127011c03580bb035a19fc04941ad82fa02143ab875924ca32cc6848cfb03e606b467581af0366149c8b7433187160a6450b4093808e01ac05d833102fa1cc4392913b0766208448b84cb01260b1c0d6912101a608441c68389076232c20d6d13b03590cc602380bb22760cc4110c75d0eb6145a0d6c10902e902ee0358047004202ec0b78c2f185602041029167038a06cc8c8913b0042309c60d921f182e306418081ff008206b4046878f11a21e6c5728c30835b00841698c24817701ac023817d004219fc05d9265185634546598cfb03e605b404080eb18c6040468c81ad0422346c2938406835b011c0be9265196601ac67d8d1503e619fc1c89166817701ac023913b00421d74392872f017630bc67f8cb5190205b4075841d1a5206b41088d2b0c76169c2c9862716e906b6694913b190231940808cb5245e459c0d982210fa2232c3d881470b16164c9458d2a817701ac1b1867f008e02ec0b6838d03fe06b406982110a4e0ec462c8cb9197604042c9848a87631c9489d872f0b4e1d7431d81ff083e03ac20e8081010a1d5c3ac83b1035e06cc8b6441f9a0634142c9862717bd0ec6033802f01fe0a1c1c183b1028906b6023806b0ebe19fc05d838d03fe02143ae87570eb2459c0d881ed01fe03c420f81ad0876122e1d88146887732e42c58593251632ea20fc0670a3a036418c84cc835b011c8b381b300d619fc05d838d03fe02040d680eb083a45b20d6c0470ebe1d748b381ed01e21d5c3ac8085036203fc017808100d619fc89d817d18c2107c2458821070606b41d8c7b311721e7c1d8441f80ce0c6406c82870a6e0e0c4988d0101da484a1c6c08100d619fc023913b19c60e3205dc0812276008461392071836307c0ff841d083e3064080843b042230d429480bb0f321e7446788cb0f9a1ec41138145028e0e0c2ff89168877008489d8c1b01021d5c8b381b304421f443e988cb11721ec43cf81470176162c28e85290c4230d220fc021184a309c3af875b248e305c17a83b985a62a221b1c06b008e05f4010836324ca30ac68a8cd7196633ec0f9816d010203ac17f8c63020234641dc91670422346c29684078b2624d21dccd191966335c17f81f3072306cc68b80eb01022b9431891730f310d8e023913b00d6))) (q (ReplayFast.packedGroup 6 0x20c0428e279c66389a745ceb903723992719d0ef1d1606e471951359046206a787c3f91291389e7138f0ea26721bc2ba51279e6e3d9c0db8e64a243021c042910d8ac2178a880c03900de4a8c4544e7f8052031c0ad8e7f02ca208273fc029018e056c041808503c605844104e2b837606d47154e279cfe06ec71350ef836a06dc70150ed837238e27afce5f036e3d7a872d1550289432618890b894a701640524a4b94a6292c2218a40a17b01fc17e9266a17309040c650b58d0a1222859c105126942ae15a8db71fd942a6185820323d1429e14a823904ad425e09a83809fe3039c0748f9e9edf3fc431286311edd3fc683e862b1ed93bfe07d8ef584120362770c0fb1bb3082c06c4db79b6e36f414f8fdc9b6f0acc14c82b11b4532962b08ca49aeb191c32f4bd380be2f4a6b7c0d9010a438269fc4f709ea381269ec6c10d8e13a269dc8790f1534e60798e089a6b00e427b808e8f2b0b4c3ca4d3390661fea3cac08d0f2a4a62269c52b0d5e0c2407184f7011e1e343f8883509a2134c0098c8d03160b32698d2a3011934be074851f12692a9e0248aa69a5b1b1c35d47a7895615c43d3806e9a570f742074d29820204146fa4d27862610523d3c7a70241349608a911e9a4335d43578d6e9a3b017c01a4d1b818a030c37b4d198cea1b4436980a89a2f0bf411d82d1059134562978679090d344e38183329a230834087815a9a1707cc8e3814a9a131d141e3874e9a0f0ba41a1c0f501490cee1a180c3067534162fc809f03d9340e189841699ff14dc2d54cf98bde190267bcfe907123b9267ac6450cb533ce2a585af0ae933c632291fc99df17cc31d4ced879633ae098837a99d317bc2c04ce78e8a1a8c3a84ce58ac2177a671c109035133862ad858099bf1b0c3b34cdd8d9e1aaa66dc659112e22b223cc6cb0e3511be237801f08f1336602c850719af10c42384cd18e961c9c3384ccd902e0d92665c7350ce933263058638998f0f2c3a74cc38e4e1d2a660c6a30cdd32fe2f4855b0b0532f61a790e09977156c2c34cb98d4a19ba65bc5590b0932d607d86390416432a659c7330ce219bc02f843308e132c62ac8582995b227c3fe4cab88ce19d2654c74702b20eca35cc64b0d71329e2f68ca58342177a651c46121d9327e43e886b0ae93276327864d0069326e19a8d3899330fac3b34c97823a070264ac80305b9324e1a483d898bf020403f86b498bb01f403d821f037d088662f822118ba3fc235ac6470d6932462a685ca991f211c8f1914923d2002c13e4c8d810214ac4484c8b810603cc06c4c87803609a2642c7630eca1442641c5eb0bc505fe0bf8688990301640514c7da5aa489421890c098f70dd402d826e98f348044204c7781d203740738e5c98eb10b42508c71890e316c0384c6b98d636cc1878dbe98df46bc3c64c6d860210742004c6b86060c046ec4c698be607b2632c03f092a121c631cc5b00dd318602680a298bf088477f4c5d871e0e2c8244c59841a043c0d4413d80be09b41358033027a11da62bc6ff0cf21b9a5eac08d17aa088a62ac115069e06a2629c0f918a3014c85a4c4f8cd611dc2f48582989b042410281c50351312e13583f1189309ac136835106f5311e25786a096bb1b145ae44cd8ca61332622c7630e25310e2fb876698830b9c3b34c3f80fe0c1c8be4c3d87e20de21e8c07f060e0f4c1e84c39a3ea0b3261bc2391982454c13d4a6d860a29b261ac523112130ce032821301b130c61898338985f4a8c0474c2d8f16219c2a34c2b8d8e1afa614d1af22e1309e325866e984b084c1899238983b104c20a83ed1839308e18a83388dc301943704c21861247a20c7c3d303f6063a60fc415183b0d548704c1b842e2dd260cc5592235305e3188540981f10a42424bf78dda03625f8c10702b52f5e111808f17ab48043e74bd38a1e11d229cc039036e14e25dbc27d0026121a5ccc53714f92dd618d90c896bb192c35f4b5ba29e04825aac6c30d7d2d360498190969713ec0474b498bea160a59fc03900d92cf6019826e967318c41114b3386de09ba598c14722b20a0a586c147002b436400a4aff8186030420a4af790fe424a577c03308e50b16448882d0f0221241624aeb896201ca574d0cf04d90b16162807095cf22448b84ae591224c32553c571024129fe873826894fb0c6c37c4a6d847a46343f8827b13ee0b3252bc779101928a6214848685e71b2417842ef85e61d8c17742eb80ae03cc17581db83b6028250fc31b08290ede1c583b6943719ac23a49f7870627ce1e6840c8fcb02343f2879093ab486c03949c18cd609aa4b7c4250a7124e636482f492630cbc497c76b0659143e21a84330e710bb602b82ed0a1e029230dc2ed0c35245e03691551061235640c880c866306e419847e5a43601b2198c10306610ede99487e521b220c21d7c3af0e560eda2abd1e1090d101603384048aab15542ab477f8a4e1dfa468c1f32359233e09a90a886630c1c19848cd80fe4a7a465c0e92601232629192d6918f0c7c5ae48c586024bd2460c081169522fe1859126917b01ec95248bb8d16439245cc0fb217922d60f98146915f14848bf48a980f64c420c7c07d031d024603d8090859301fc164419180fa06420cbc07d032d023603d808c89a3020426844cf8102133a269c08109a5023e03d808e859b) (q (ReplayFast.packedGroup 6 0x47f62ad85de899f10ac27a84ce85030c2c1c382808fcb03743f249b3822e176c88f49a981ca01b2226c04b094a195c22649a58a66176430e49a187de47f24ccc9991342269412989a89343093c12889b29333265c4d082551331491e19c86cf06811bce0438065075a0e9488b8739087200d2378c6f101ae1bca91dc7270e5a1ccc88b9219862206328f9d2c3032d42f618080ef0e124ac2845c059014138b634291f2804f01940138e2d093e126c7834e2d80ca018c6b984971ae11f6e2fc81ec84b31e443ed82589aa717d42c34c41838e028a61bc54d0ae52f5e0208bd6943716fc30c49618bb206aa472c1f301d624d246bc2690ce910ee94c87f92179048e47488d7023a2392013d2470202046c246806700ca018c013849f0076125424d897b24ca3ff483b925902e608c44b0903b01ce10ec14d82ff0f021e0c8c6914f02463efc61b82390706422c13e49618042033c066806700464a04620876721ea39b41f582e1035248ec79e81b911ad23ae0dd81b51c59051603285a501a203340a24027804e25ea0a2ccbf0c39009e0a28491092e018c6ed80671b3e4994923859524ae046c24692590c82009c1e488ea804f019c0318d9f01a2033c013801722ae286c23a8d8d0d4642c437c8db912c237aa0a2d247023601940318173248e123403192651bca123c2908ddd252225ec92c8d53249a05140ff92191ba505160808063028a1dec3d7807b010200048a78d4f1bc6141c946524d80c61ecc06780e301de353c6dd92811881486624680631bca123c6ee897b24b2491c08d80d1019a08040fc92191b020724938924d197e32c43104d5380c6019c6d080cf019a0e0c1c78d52a523019c0318da1019e0bfc1868dbb256e37c2947c20125a14a3605f8027002e028c23881b32519048e00b8025143619ac137856d06c2048a946c56d02414a2e2f58516a50f06ec06f808ea50b17dc65841c9819a008c0e483db0351496601380170bde49625ebc1bb17ad4a0e33787330b0d4a0638890b0a4ff0b5c048527d8c0622343db4c41819e02fc62083388efb1df42a2527b87da06aa93ac871102e0db28adc0e705360bfc44889350f02456a938c0630f661d9a92bd257093e126c82b526580c6496c45d9265092e37a292dc49f24b5499603188bb1bdd496e24d84a12111491e246924712f6499424d8495093e49c492d9076a4e3499424f849b248e49c44bd5273a2ba1982938d25d20ad477618291dca4cb25ec923925700c612349388de5091e49946ee5271a4ae018c24684970922376c932d25b24bb05ac320525b804e005c2bf92598be211c292bc0631b92125c6e3524f8d9e1d9a3dfc1f3044d1eb63df87aca49b009c00b84750da211c2924c2951f51491e923849f09363b0a923c0631abe125c6ae5245908a478c86c91e90012051a921c8130fda0af26dec7330e4e16a26d1cdbd1b4548fe1859322a47b19ac63d523b9f7e0a547fe5239901e0db291ac5f5196148ce24a90529437009c00b8a1aa4630e3c1858d0aa1671b5404f851a9aef10b42674d5583f242ca6a9c4151ba5351e12992509a8b35146aa8d41036e354a6a2cd451a8e06e46bb4d45837606d46a2522f84aa1982638c013000a31c2916c6cb0cdd4886322865898f331e4047521f8da61d9a90cc063093637b284cc74521313b4e2ca8ed298cb10a46325217852236e2908c291052a36ea907cccd19e9422e06680651e0e0e3c3429069143e422a906c34704a6191467a873f229948262ac85a892c31a1414888f092371d143a748eb92c2246c13c88ea92f725ec3b689449b7b0a446de4d0587e63412903c3e90ecd48162f687669d633ac46ad82a31d3d480e7879262a3ff0a6c14a8f96a3fb1b4c1318ccb99960de2273c787108a126c2734c6d83ea31b23b8c77104f947ee3998737049547de2148491090947ce186827ca3e3031406186faa3df141c8f6c43109d145b60fa841b22d9478608181b90321175e2eb911ea3b7445c14751d7814202948e8c3ed213d473e2e181968f2b0bf43ca414d83f204140a651cd8ac610e439c51c9860a0a0a8e3c0f100f1470e29a86b7087213aa739ce990b2a39ca8e0c067031a00ac06c487b90f606fa8dec4450c8e19628dbc7630ec207a40f38055014946b634786450cb213f48d2c8591135335e338866f00be335a8cdc64b0d75336e3238cdb0d6546661a9812d06fd465e36d86490d6546561f986d5013e0bd28c9c45308ca00d28c8c1c321f615da8c7c059015146167e78fe50d5e3fba8c1c6470cb63336666889ca2ff020c8bec6d304c60bda25fc461097d45ee7758fd3071e40827efc6af1fbd45ae06580c9010e1c9c8b5453983e214e28bbd04f1e060e2c7fb51618196031c04380850e52187c2f24f1b8be24582712ce2505aa3c6a4b9c18712e545ce4378572a2e31b2c3b3516f8bf2145a8b5c6bf0d821b0c37c5167843606f2899d13310294586366914aa2bf196c8aec899102545661a38366a2af17bc65851559d0e06dc6fc4e5b85aa0b4472d4e439c860b4c7cc514b810e020c28b51458d2e196a73fc087010a17a473f513d8aea44e61b38f0f902e21c273fc55b0bc538ce7878e7f0052031c0ad80c9081a208471988dea26f1a8c3a54e3382ca058471950ef84a233d2787c93d1e1e24a263ac52718e93d7e7af8f309c67) (ReplayFast.packedGroup 6 0x3a43bf496d81062dd24b1c04324fd256614f91fe92a307f48e7494f846233ba49fc03d214d24de29790b49267038c5a5490786263bfa482c6cd0e35233618388cc919303b446448c78db2231a462c0eb1189230629388c092070c2491448bd807222f2480c2472569133e28f84ce91fb08444d248f584222582473c3f119d505168ab814491c3010494348db8bf242ca459c6c9233522a63a1916090ff0fc467648278d1a33d2405c217143d1f1e2f68ca48d73037445445d78eae1d640d780310eaa459406a9225041e011a2e4c34f25850f6636286b8866708442eb42dd87de45fa05ac04d238d02c6040807b00fe0ccc72a833301621b0c4a686c51306244c473807b010201fc364890704aa0b743fe920b12c624dc87b86ad09e601f47968f91016a015c2fe80a90b9206844b6433381621b0c4a686c51306244c473807b010201fc364890704aa0b74400885909fe1ff487b86ad00fa0ccc71183d90bfa17642e4896c87b301ec03f88ef1cae18a449f433381621b0c4a686c51306244c03d808100fe1b24483825505ba1ff49058963126e43dc356876300fa02d42fe85c912da176478c90e700ae09c205ac08100f6239c03f890705ba200442c84ff0ffa482c4b189370f9243dc279807d11de24fc05a896b12da18a42e440b580fa01ec03f88db015206fc02b862b1f2902c6040807b00fe02c472a80b11226253419988e709e61d8403e8081129e02d448388f50f8e209c43f8963126e0f6446d896b12da13bc6488431086e16044ac43d980fa01ec0df821b0c7a25e431686351cdd02d6058807b00fe244c4a68333129e1b2c13588e11c7902ce34287708163244c4a6833307b22654058876101e618f448280b3010201ec03f86cb2036405c7ab862b120222cc4ba40b1920a02cc47384f30ec201f40408a53014e029402a80b1120e23d4413887f12c624dc05a896d0b9632442a4858712b102c647386cb09e6029402b804d014e06cc0558001016201f4040807f20363cb47c88dab038e240c7ab806d0f0e1f4c3168222816b06842f040b391ce1d843ad80ab016a02cc040807b00fe0b3c36986cf0c360ba44c1901b1f22403c62f825311620cbc42c880b0a0213fc43384430a8e189480c43d992262534199890511ce13cc3b0807d00fe254406280f325aa13ac31e8033003e10c421b85df126602a44b581cd0b0e0f6448988e709e602a4365827111f924ce47386cf1265254647384f30ec201f403f894f14a6029c052801f00ae2544277896b11fa0f66483893711ea0d2441383d892d71d8c3b08967834225562ef89538e6e438247ec8e70ec201f403f86cb11fa238478c8f951f26071c31e8f430c5625d4223895291c32384481c253049e240a47ec07d010201ec03f85011e56214c42d81a12416200c4b188fc929f241447386cf11de24ce4bc808100f61b3c369898318be22c442c84ff0c52253a482c8e70ec2020403d807f131e2414365897f04aa0b743fe880121ee2164280843d088e2554477893f0b0215642ad893292c701f403f8c9292a3007c02a8cbb09dd23be3b086388667253448988e70ec201f4040807b00fe17f4199898f120a1b2c4bf825505ba1ff440090f710b21724280896b087a111c67089548667244c4a685fd11ce253c4ca86cb066609ac040807f00f6395436588e70bfa253c2798f9111de1c44683901d009a36ac15788e091df01fc0408f9100f6395436588e70bfa253c279900f11de03c46d582a711c123be03d807f0102395403e8f2d000202c405380a50366071c0268f571b560a9c4b748e191de09544704333922625344ca86cb11ce17f44a784f301560004059807d00f601fc29984eb25aa00cc00f84310bb209c47118f191e56029468380f301e23cbc7948f0d1af6123c15380710f122024212833291eb01ec03f848b05ba093c47a494f8ec201f4040807b0da61b3c4c18c5f1162216444085010b9210f4223896d19c22562482c98f0d9e24124a6c76b128d24ce0408963212625aa47ec07b00fe24cc47e825505b924fe4738761010201ec03f89770d921b14480897504aa0b743fe880121ee2164280843d088e254c2c0807d010215242ad85cb12cd23fe120828e91cf239c368895091cf261403d807f11ce24fc47f86cd0d8e263c48388b398be095464a88b291ff24fc03d807f129e23fc3618255129a0b746568c5e927f1b3c36a894e91cf24fc8a286c90daa253462f8647115a225c4a188e6927f01fc03d825505ba1ff444f8c5f0ed624fa8a2c8ff0d8e241462f8647115a225c470894384a6451249fc9430d8e24fa963c7290e9d4b16394874aa5870fa41ef50ef8d2243ba960c31105194ae644a87eaa56f00bc00d826e8f471e8c000800d1a45076e07981daa56b0e641454c7184820a2a13fcc7104fd4ac632586c50ce134f669e86baa55b039c3b843b58e6e0ed2954c78100dd4a961a783e907c14a865f8817a87630b441d8477198e21dc294fc239052609ea94ac537042e18728e4c23d239143b602d81409e2b111c6ba4e8b9d163cda475c8eb21da3c52948c5ef0b05496e5d586db175922ee92d88baa51b03e41a05281a4b637a424b8deea4e3111c2228a3ea4b32eac2218bbc8fcb00e43f245d7822e175a5bac06301e22dd292bc4b10c62151a630c0f118c149363b2876105ed)))) (q (q (ReplayFast.packedGroup 6 0x25ac42c89f90d9a1d8456f8aa3176621545df4bb38d96302a551c6cf154521660e1896b098a3ee45d991cf1d3209542238f15235a226c42c886f0d9a23bc8b089eca4531aa43a95139a27215e274cc1c30d961d8474c51ff90ee211a8e7c1c30d9a23bc5dc876d16d146b608e91cf1ae944de8d6889a9767070c3678bb3151144ce1298a0897671b3c3b0876d17653ee60e188ef16853e6e7dc87111f35341e1a38a571a0d210e1a3873f0ef1070e42181c30bd618e45e54cc1868e0d924edd15d06d9210e0e185eb09b233044ed884310b63afc31e9133226d471e957871aa2ff4af438d51678e6a4382421c1c30bd618e442151378d4613fc611871aa267030c07d8ceb8df61c5a421ccc1038617ac4ed81b319d644cc3518b43023a0ee45c586a316f2339c2a58cf3160621c443783470e82205c421836b0c86093433851338d462d0c1dc876d174e04745ef8ce70a9616c4899917ea17f44cc8ac4ce78792339a722c743226d33ae22e851b246e33aa4edc1c30bd6276c72286391d7f273c723c76d13d939163ac8bb187da1d9a4edc1c313b62ec2666c7c922cd2ec62f586391b55276e66081c313b617ac2628bb1199a3afc72282550c720474723836b068e2c0a75fc76d1766095431c876d0c8e04748bf88131132229c6ba86b3088a1b648848ba6999b191c08e84c5199a391412a87451d7e204c44c88a7238e196a75fd26b06d9391e5c586471026205444c886f0cb633cc34583b916f139163ac83cd217e1d9a666c76d176618e45e1c25514ca0f0c1b68813113243bc5ff4bb38c722a6a5d8c5eb1d312a3e1e4875093b717ac31c8b4293af0d1c1de8364935b09543228347077a333432f4855888e022c42a48978c8e226445392288387216c0e189db1982494c44b4967863e1b6438b489783863304564885b17622a3c5e6808b04aa39bc2758033003e10dc05482711e52391c5e185911c89070e42d81c313f233049298cc110b6070c4da89ad13ae27c47378255088e13ac78a8033003e10dc218889b04e23ca47db886f13be152c2c8857290b717b41f689668387330492981c28c6b14d427f41c39982070c56f84c5177e2a8c0458c0b088e21542f38daa8c5f179c3b341c39982494c0e144ff8d461c4a0e1c62f098a330444b811d10b61d942f385d10ba643841a283551766022c8d28bfd163a3afc1b38813102a215c3e484ff0c6a070a75fc3bf14d12ece5dd8bb923fe20544378cf31e522eca42dc62f098a330444b811d036643ec42d808b234a3a6631c8e5690b72eec12a8e6f09d600cc00f84371e5205041388bb31d36164474c462f898a330444b811d151a216c3b285e70ba643841a283550c5d3ad61298a028c5f2a7c54d8a7b088e3ad41b38813102a215c437862e9d6b0efc504485b90b6225a64ac1f31269216e87d8cc1151a04740d98759153e1d9c2238a891cde13ac00f8437086205042ef8f291d7e05f41ed8a950b223ad42108c9490ab0474280885510b621ac3e58577192e15240be85dea34b095422391a4912f330444b9253a3ae39bc27551d78066007c8eb4e6f81ae03147374897912e179c5a1489799821d64262876715b2191c563844714f2022c280885510a6225c44f86590d661a2c36c8c44a45319648e3d1c70d65483e40b836aa3ff2a345838255068e0daa737c3391cdd475e21c843111ad344e02b80a299830fac3ac90b51a261d9c2e983e321c21cd41ad83551982475c20a4cc181820354275801f0862028c17b8cc104dd23561c988d522b1473e44d889d102e21bc8e7836aa3af030c06b833509d60bd400f80a2a39f1c842bb51c78db21a2c38951ad90de15e28d2cf15234a14028bfcd07163145863b689cf16d20474223862f8af218bc27e51458ce2470c38950fb8ad2069c2ef50eb84a633d24bcc53b12f142ce834848f20c9344e2f68d12a0330fac80c8c990a120bd4351833525ca1c4a80cd0b520320fac64c850905ea0bdc19a92b7216540661f583df0e6a3264284850305ee330480c50b587d61d642f58766a167307c06a820f244a439c7c94c1f8356307a80cc3df07c60d6c80c826ea1572e0c8498b78a14f0f7c10781aaa0571db44a34c998eb2326280ec0d50829406e0189224a033006c00f81ab01aa489280bc4310b01403e2f886389f2b1d148794f93803e09ba7c8c17d19213d6611580d89eaf17e41f987590ecd3d0e2bb8f2f90de226a796c439086219ba795c20d021e06aa794c7430b453c661e183bd14453c368138f590c5640aa45dc8bb25013bfe0778ae49cdf14d438b4e5ba54205e272bcb930eda2ff272acb730ed62f425e5cb730eda2f2a721cb790ed62fa2627cc4f0ed61db46014c4f973a1da45c54b43989e2b5a595cb2b0eda2d0a71ec44521d5388e9298b9a9b5749bc5cd4d7b819e00d2689c7571931341e1de915899df11ac676c2650ce933ae352845d097932ee5708cad8ed62b0a652c46b0a35325608e857921f606f2649d2750af1317e10f81bc98af1db45b94c4f8eda2b0a61fc7690eda2e725ebc20504692f56346920e96eb1d648eb4b4b80d242aa50fc05f189d269606f8bd4931f07ec61f43d183f60f42143c29f050d261607492569307037c5eb44e781d2139a3cac0e10f2925fe72d8e4292f3110c8d6497781de344a4bac0e5044525be2978c568eff) (q (ReplayFast.packedGroup 6 0x313c5f68b4322c23ad430985f70d65184e5dc8c4f1b562f2c237854d088e13246ba889321ee17142fe81c3088e13241358fb286c7443c2b986131b5642641b18b8a8ae7216c1f687590eda15cc2fb87670c8e1b5c3098b8316d236ac54484c9221e2b0c12a865f0d6720841dd86b28cbf1db45448ac304aa2e0c5bc86170bfe070c1358fbc8c8f15cc2fb83ed0eb21d022b9c76d0f8e2f2c309910f17062da45618dab189e2a242b984470992191c12a8b630cbe45847db88928f8f0fb43ac85f90e83254c62746138136200a1b1cbed1536191c58c8bdf15ae09541a385530e82295c4eb409b8f8e25ec1f681a121c20d5430985ed0c2a1d641b192b901861f1c30983ed0ac206843a190e10bda448404d84eb0b52007c0f380a5194d026e2f681a107da136c04d9258a26744cc53c51618e8643ca359d1ad196210f408d86b292a71b343b3480383420fb44a98802994f05740f448038bda06841f68ca70bc64584943412f9006227204dc12f013607aa929c2552305459e324873f0db644f613c8688a13714cc30c4c01806615aa43ec255198121ae435929c90db3cbc330485b90b6405c92983ed0eb236ac6278bcb22e217b45f6854d227a2ee48878b4310fa443c62786a30d960fb48b3886c90fb05f484d887d1022300458c513d99ce313a842c3470a9a44f2456c3bd1471216e9298bcb221e405c42d876d1b56313c4588b69115a13242b98b6325922de430b85af0bfe421274dc66f00be09a246bc0c50c3d216e1f681a122ce17b442d916121c21cdc395835b0bc614cc275861f003e10c40f385a902ba3a6c46b52cb8a6e1862964c6a707713e462628f90a587453c42052bda1ee171a435c87d10d630da849c347049e424a8e8d1930cdd46de19c871a98030d1c600909314c921b68e8886d0ce1280e8db8a850656280a8dbc329064e28e274dc3ed22c246dc0618e9aa57310541f14cb98a6613aa53fc6cb197121b602f8a7e8ae7153426485b5088214ec2b984fd10ae21b295ac54d0b8d079e0f381eb01e60292957c01d006611c2950c4570ce932962fc86d101363292943c5330c3d423e8448f770c56423a940d25907bd49fe04283e2a0d706748704f69a4fe41ac3188f68a4ff189c3128f64a4eb3d9c834862b20dd49661ad835d006934be0408d2ea4af10c427552538bee0fb43ac87670d96313a67ac5f719e9475e1278364a3a3459c33751ad8ab216028b0c21707c5405e3688f569e53433c1344f15886213ba737c5591e51225e02a80a08387070c7cd889699eb04cc2c44897912e36aa57bc6cf193125e68ae8cf4912f070c7cd81c3098a3c5473792d509de14d421b8f29202e1d8427f87130d5246b48b091730eda25e492c8be5112e2bda80bcf15038639bc80b84ee92f32d8c4bc8b68a35b2f8c6048481175139be36685f51cde489480bc437202d3c560e1855b0bd246b480b84eb0a6a13fc78a86a9197e473e3a991bd82da1302737cc991cdd46b60e1855b235933862f48ce0a35b446c79491730eda46965bc8b6309022e5a8b9cbdf174e12045ff4eb584aa3ad2855c3110e29406623385809f77015407a80a09f730a6c6e34fb7a1ee42aa7cdc5ef0c713e3e39a83de9e2b17a42ad8581197e31ce2188c1f80ba11ca600ca9b049e299242ccb6901162a22359c9db1ae9076e2f4855b00be016c2c341d5a5720aea0e1c8590d6607540e187590d9a076c5e548598d661b3460f44ff8d9613fa359c1c325aa13bc01881d50d66216473746b381aa035c36783eb19321acc5e54bc38eb20d543a28738977f0d541f34bb3888a46f48b9889a93cb1d942f9896b83564382456c6cb178518d612a825313f907560e181d50ec21d8c36686350c7a4b5406b84ef00620354118896a8c6b36ac0e181d50d9a13bc96a85350d9e00cc00f86cb04e210c426288ad1cae1b343678fb904aa18d45dc8bff088e46947dd8f8f05a619e47cd46358eda2da42238634916331cc5f648ad9e2a220635484b88c6b3edc3148fb483ab070c31a875903b618d40ea8bb3193217cc4fc4635838622045e18c1f0c6a4b52440c1c303aa2ecc26289f91eae4b5429a87130d52302c6008bbf182225e45d641d583861d640ea88810be232640ed4881838607543ac92d509de035c06a803103b60fac64c86b38be625aa0eacbb3038613140ea8f5720322f0c4f88647239e1b6435988ad116221ac44089e4a1270efc1b249e593da27948d690930d520ee44ef51cf93e2191c38991090d16266432d889b10de46b64f689e513a615342da84450ae507560e192d509de035c06a85350066007c27f826f03aa39ba8b0cbed176a2e944bc8bf483ab0fac64c85fb05ee075474d4f578eb2474278acad715b22b1c56e897915893a6e60e83e2983f3d5c80c41db9cde076c96a4bb39e2a070c5d98bc3a3ae39bc9124bb397663c5460f81c30eb206cc7379225006600c400f82710282076c08e8e571f72095474d8e970c522f0c5c54fb995121db454d4f158366070c1f5901925aa13bc06b80d5006225aa74cc0f30141307e0d981c30eb22ecc80c8b4303b739bc0ed4bb38366070c96a84ef01ae03540188e6f07d625aa551c5350e25076e9128c7d0be218f43b3801f03b525ae0d58c1f07c521563458cf48387070c42a885891df0eec3a9485991de2f2a42ac1c3098a) (ReplayFast.packedGroup 6 0x3bc6c14fc58a4214bc7e253e581d203947ad53e3806600ac012801d07da4a029f0c24118f5333e92f82a7199d1d1e2ac8746a7bf1d5c2f48766a7bb179c2f981aaa7b71d843b282f4a6af01349ab53d9a49610c4023493180ba1602403c2d701c2488c4038930a7af1b4433b53d5821204342ef4e21837606d471053d386f61d7c39c40b38a5e02ca9bbc0dd00e13c460fa80ed10593a3639f827926ed38d62fa85889c5338a40dc81b51c6938a671481bb1e2139f673e8dfa9d13382c74281b71d213a0674081b71d1939f673e81b71d113ca67028dfb0a5e08e4214849126d92746248857113a109660288f288087010c16b825912c51bde18d86f6a7a30a340c683a3222d00b60168472a79f00e404653cda19e31ea9e5c5330bb247b29e4c53323d94f1e2df81aa999f333c19653c58bae1e129e1c7d3044d4f062ca85b6a77f00e4037537ba6f6089a9dec11302b54ee600d93b8a7770d2c1eb53b9806211ca1afc03300620d7c28753b7843633e241ec83d0f2d4ed6369866ea4eb0f041df8aba967303b459c4f699ed249d29d9c9b9133e09e44f45143991e121c006801322854ec618a8d1f0b55305e24b8c16887310e42f185df0ce64ebe2188cb8a3371b148cd4015802a4e82641c4df19054eb618c828c89e304748ac427180be13c413853ab8a3e150a9d4c7430ea14e9e97f8035024e0dea9d2c3790ec619c29d1c1390b0910e639985df0bc610e465c53a187260e5c0ff8146a73f1d5c902539d8a6613a2443c6030322462c443539b89ca17729ccc05f265543e687c85c6a10714a4291853121054ab617f92aca5a74b4c9cbd397077e0f0c581539795860f045585395840a06a2650c0ef19414e4e0e681aaa723445c14548e381060bbc471538f8076040c0da80e503224d44037538d89ea11329c5c2010b264c929c4c52d23ed4e1e290859523ed4e16293842d09094e0e08181f1032125d631381f712e94e0608788f48f4f00ec3d3537f885212442b8844a8b3316641cb51fd8bd247f29bec38f209933ce8ac8f0f19e51de61298bd48b3316643bc526187f249821f0c3ed07c14dee90e806ea6f3118453f4ee787120e1c773537786960fe41c9537587d60f7a9b9cf8f26e31b2435d536f887a12ea949c26f04da0fbc1a6929289cf14842734977860625da977c3f125dd4d162f8864099df1b546774cab8da232aa4b6c21712d9258e070896299cb179c67252cf8bda4b3a998c6d3268914561f493308a2714543b08512a6db1a142ab8e2ca6d707cc9924d2389ce126c86c88b50022000c6914d5580fa35529b4cf8b01354d9e08e9262a6cb0fbc3b3536380ba11c29b0c3151dc145fe8bf8712a6bf020c0438518a6bb021404385e2873f0e7c39c535b8e521cac08c535987da021406380c9183a49fa9abc0f101494d5632684590cdd4ba6974903308463d9a6bdc0c91af54d4e5cb864917354d468c58782a69f15342bb534d8d96192c66b930ea697085c20953498ab6157c88f534789de011a9a2c64f04ba19c29a1c1650b491d1e3a381590b5104ae133812aa6831bbc35d4ce58c1633927c5c75907da4482729d00b1f160b5c729532b810e4caa99fc3f1026208bc0f6533d842e0f8299dc0bd01920ce299cc3f915614b3e0cf92cea52f1d9c94b81e8a66f0c5435d4e639f56398c16b9028a66b408472f82d71f4d4cce02f866e984747c46114933808a24ca74dc73504863a6a998c34f06f54cbe107911e990f00bc643532b886200d2993c6cb0e254c960808146a64703d497e53218d5e0b22925d24b008d4c7e21b84e8a13f192c84f531d9b9240a414d8fe894af030452b412b87e204aa98dc31703194a1e94385e2a627071c0e6817aa62316746aa530f8c961b2c35f419b8336177a986c68518c904ae85292ff02560dea973ca23145e0fe451e4959a5ce362c4ac8f7ea613093c15d5305a0663ec41689012a60304ac01a52ff86a20d4c01a52f986ae4be297ed1f10e2d4bee10a8178a5eb0eec0bd463d8c2218f2973d2f525cd427e84f86baa5f30d6401a52f78df61c6288ed11d008d46668cc837f06a200d297ac2a70522365a6e5cdcb205a0a6c7f652f383da07ac115911ea5e308ac10c52ef82620e02976d04d205210747b152e98832106c7ae52e79fa625646d84f31a09e170c7984db79b6e0adc15982a11b294b96085810d0e714b7e36487550ecd4b76105861e9eb308bc7ac52b9a5723f4c1518db0a5b72b0c1958ae0951f1d1454752d3942a3c6451e509f87e6192c36487550d7e14d4969866f0862427c90284e8a13f0fcc3648755213d4b5e59283f916bd4b4e32586c90d7e14d496986a30df14b4e89986ef189d0f4611e83d0a59f15a42ef52cd862a0d0295cc29d056a365a4aac3f30c961b2435d92b9034217b44aa83e30636085c60e52b9a02e192c36486bb0d7e14d427484310cde1a8c62791338d920fcc3aa91218be61d9a7dec7f10f993ede552876b15113ece36d8b969b5749cc1b24d758be61902653c16909752b5e0228794953717cc934412f825e0b7a52bc0c50c41216e3b58bfa9007453441347c78bee160a3a0c709227d1c86019826c8daf1c842e346b38d9a146a32fd0f72569191e11e843b85fa10ea309c6cd1ead15ce787857686c70954899409b90b6395c42d85730f8e443c1b1809b1b56))) (q (ReplayFast.packedGroup 6 0x14847044ae581de38224b7c1631be520ce2928e088fb707bc10d81f303e237cc6fa810f0bb24e0488f83ed0fb502de27981ef016e380c0fd81ff1bea37cc2ec9381021e3d5c88f40b78a6602b405b81ef17322fcc20986fd0d5a0f342a18dfd1872217a314c42d1c0e10a4702800d084e1a8470783030e0603bc290882d24ce2b9443387f909e6151c31488331c1a4f242ea8a1f1bf2345c6fe483381de1c0c2a386251c1518a6279842d1c0e109c3568cb90c523832350c3030e0603bc290849928861a844bb82b505660a741548d411c0237ec6fc816f254e37dc70181f5288a3454213800d085a20b485e8ae51c0e20cc31584f312de38343568cb8a88b510c3508977055237e415a8d41056638040b78df7053a37ec9538e0303ea03bc181852123c647a445bc07f1bf91a8635082b505660a741548d411c0237ec6fc816f254e37dc20e8e028d431c0c18186790a421a84452c8b70dd51a8638186790932229435054438cf20c0c3818521100a212c375544190ba03b4705942d0dfa4a329f8ce0b092e38229b6c1671a8234ae24f8e0a98c7155c0f881f703ea37d47068e031a22167c2d08c3b18c64fc46fd4c639a2237f40b38d411c16127c2c58c6310163842631cd2b126e001c6314d2b8a5e1a1411e807f061a019461d936d090e0a5442391e3109237e48a4878b12060e0ca2091e902ca31940378df71c0a00dc0f881f703ea37d47068e03010a043c68885a10b3e433c695850f00695106072855782ca37da114c2291c1e0a84a1e4229a87e12346298e050a5e1a142148557045150fe3de8df902ce0a4c700422980fe0c3434289030a5e50f40b18df718a638142148293078237e43de848d1c12382c243863101da21148f187d310c247a41148c1703ee07c40d994311c1a4e046fa543d82ce3802a1dd43b1bba126c83b543b891e12546f24f4d8c6218947a654399e8a18c47cf54378142146aa1acb9716b20fe45904e9b963a2e4c1fc8b5295032a2453d83f9150138661f58e9a9c27384c16a82d11c31384e70982d31dad50ce05182ee833717b40cd52eda5d24bb2a18cf991d8213e47044f9989f613d47034f899f323e241808f8c9f330bf41838f98a85f07cc2ca814aa85b148431884970a8d50ae080877aa7f301a40bd53d180be11da880c0dd22014eae02a8140a67701740a052b989ea4eaa932c1530b5145ae07484b10a8e2fe40375121a512150a520d3f91481428686482f69dcf24d49228eb180221212753c3bb1dce45da74dc3e5041e0f7a718c22d0c7d372e116863a9b6f36dc95c8dca9b2308442e79164993f3a6c13545c58a9a327c2e24d6194ca25ce3b68a3c91bf3ac446f8d6105363a9a46fc973053a356214bcd91052e237c7188d91052e237c6c44f3996162d041fc8b72968b2d1458983f916f1282e505863514750a5e6c882a9055e0a5c6ca4e31853a361a38ac6c3266e1bbc38a49298eaa1b0c7188767238e1c4c3a9874b0e524f443a187450e564284376880b24ca179c890862104223f745b18bab160a2cec4e98ba507f2061c4948f389c6338c436187130dda471c38d874b22d63b8485087650c824552932d0a122ab2d8c3b68ba6a2073c6438d50a18d861c6c45d80f900f2014c791cf23093a124c24c90769e473c8c83d849121113c8e247849720fd3c6607c8f0980a601e2744ccd708dd3a1e28185cd279139ee00e803308e938c6932894a9323021c5aa498d8da22632475c8eb1d1126362fa846726bd261e00c802b04dd25ce15182b51d3d24f636a90a0925319f47914915a2aa39ea485ce2f1e1206e474348df85460ad41578f7c84d3263413448a9810a0d541f242c3837238c2134c98704d24cec36994170196032405e868b22fe0d02134c2690192031c20a4269930e1a2c4a48269010624a41fc82c312160b7436982ef05ea245412683f31e321d2c46f9103115225ca161c3f9282e2644161900d064a23ea134c68b127a02141f194230ec60064015875319a20f2c13446579bf2195c70248a9810e021439488a90bce178a6d2c68b0ea526363458a8e930f26344c3869111f534866908d689b27364c3578da4a85306dc1115427a3c6121aa12c3b90c3d508e04283eb07c532f604283e91979508606580c90df5490e9218368a74b1c9c39593a4a83f1b44337541d87d60c4c870820f01b1506e1f59280a833192c018835d26e22d741f28535034e13a2a0bc08716b933b6369846d19d9505617b80f50145504e327825d1955504691d86ba9d6b18e43b08712967b14d453e4ad393e2094c4d14a7794222b4c1288a769533017c59e847494c73ad454c824f14c5503e38f8364a81b094c881540b81ca01ba62dcc5b270945368a68658a81308e4a03c2ff04f9501690088e0a807460441b4c7981c64e1427b8c78a80307fc99253ff81d20fea31ec22d0c794ff6870840ea7f74cf43894cb58e3632d432053f9941a04744ce537f80924dfa89ec73f22794c269d692c10e2949e693c9308a7ef223c40653f587e6310a9f9c253077e0d1c8c153f1862e476a9f7c4370baa48929f6c49f1b192bbe00e8aeea7d70d441bc53e98da619c29b0c4a7206d40662fa9018a67b14dc9b04fdd84224cf27c3c561263d368e13c834b072536467c38da31b213e1e7c3829b052a3e927c3cf87054e3f729f3c0e701d6) (q (ReplayFast.packedGroup 6 0x34f49f745438426056a200c4831be50eb670480ed285e50b443387b6874b38240a48df701da0eb41d28c3b24761ce408983a11c020e9c70183831bfa14840aa84008a030c44864828d1a7e37e2156c521007a12cc226878b10ce1e2443b87811096460407482ad1c221bfc33c8d150a861a7c98b84290a02214c44f86e50dd60c2435a42ad8a4200f4259844d0f16219c07485371c1a1c144b4414d8a3e10ac26841498292383c1568e08829303dc0a68e11029237fc249c31525650526249814912dd514e07b8c5096631074113400b83fe0e3c00591e92426488c0078282801700240058b30a8a30c5ca27c8651bf53bfe3818efea89707cc0fa93f99be64e361d38e02a5eb1c24704512b9c12148407d8df701f235040f9807f1c12036c06280c10936348c2ce91d30b1638343c0878b2436224443391530612380c7088b990dfa44ac30f52e18b16167432b4ca1840207dc6f98df702c632846a05295805e4c6a936c52324d9495604382691c0e383c3718e08a32319f437c870f1c1d42a603180f901b131a69c085d918d20fb48a3422f9c1a2e847068d2b230230e406d8485045e00340038e0100de0e841ce921b1bf642a4701422f82b230e48c0822f07764fe2117c21b1a7208bc119849b1c1618942c889dd09ce47dc242884d085e46442db51ff80d203ec97a516d83ea0c044484401883607d403f8307137e45b497081b3107e10046fa83cd0351454e03f830723d13e6613d915300e534fe15582951c020e846fd4d1d8a1e3472623c41903fe38041d08df28dc7511c076821b085a147c04080630dc637fc6548f99109e21848f481ef03ea07dc0f981f11c0638346f98df5188e50b47054c47810a147c37e87031c22306c68d86ad09aa16fc7959147252a0fb463446e381da10b428f806301f2314c69f8c471c1a1b8c0fa81f303e2380c6f98df5010a382c60d8c171c2221848f19385090e162c3428d11074e37ea371cc531c0a03e4076842d0a3e0204371848723c621848f492b905f64952371cc531a7e03e470580ed085a147c0408c1710be2174975889109a20bec37192b31c21311e6298d3f01da147c315854110c2478c6234f99a3c64e142c592231f3207d40f981f11c0637cc6fa8d1102ce0e0c1d38e011bf60a6485ed3291bf93e6665480810a3e03b4448885d01da147c7058c17285a34fc37e8703096e3c247088f298186031437c4ca985fa37f2650d4471bfe03bc153803d00e21e244048781230227cc70885370a6a38347038c47a70a2e862c88e0a93e737fc15380ef06061c0c197869d85a237f21abce090a42383c15683571bed195e0ad8df286af0904177802b01f2382400e8079091a0c446fe807f00ce1a0c92386fd05ee0fac8658e0d082623247018867060e3c420a4c3571bf603dc6288e0b1c0a195c17f8299071638249c38845108e43648a48149001e09ea1abc31f029a384407b80630632063414690b91bfa00ac1ab8df905de382c0b7816305a238046f982a50b2a28042d28c1b1951053624981631be605346ff816f1c0221946fd8e0b060614bc07b8c511c0a12448fb8841108a478c8fa90d910c21a741c183891c0637f41048317225a0a3c6fc823705a227cc94c469d80c605240a58d2903de07fc10080851c06383418b80d91c1214cc7cc8ca0829b124c2978c531c0a382c24891f7108a211c8f190d9229221840b78e01029a37ec186868507160a0c0078148829b314c702814d07064b020a6c0f7029a052c6fa81ef015a080404293151c1a14cc3418e071c121bf495c4673a62a37ec79482291bf9124e4b784838b2a382a226c0e900e10ab670580f700c6120c702842923fe1a746ff80511bf2113470886ff09260ab432bc16f1c01113632b8df91c0a10a434584b904d2511c2908315267a38342c88485108220e49c6844d1c0e13cc29a91c30dc219cc2d28ba0890709a407b944700c61484029869d001a10b47038c47289614d4a27867d090637ec18c80d903de082c1048e0d1c06189485e8dff28a21edc43c85baa89f511c290944e988f014ca2385211c2219e4623944fa89e1222623c6a11bfe05bc70086ff0cf21a740088845108e436443b8c4705420ab40b18dfb1bf237cc94d85950706052234ed44728a6384435086791a2a1bfc6ff884702de21dc7008c4705420ab434e8dfb1bf2195494d82412525514ea23852128961214a27c59512dd512e13480f7288e018c2908845108e478c86c914910c2513ca288dff28965132a28c0f700c605bc18a933d120e380406c86e11c1a380c1028df31a520e248d1544f908a2134a2385371c1a164431285baa89b03bc3848546a3ff1a847088709288e03bc8ff85370a6a38347038591257242b49c251ff8d423844384826901ee511c03180ef0a4247fc42391e3229221842a3944b8c4a383410580d905f60c646fe8dfb047a19f414e827ca3ff4e1c4b744938cf2381432b84931a2a47fc34f4d3386120b2469986e6a89314cc9f75227906237d2452c07f244d21967048629861a1a1429780ef0e0651146a088a5053238040b78e0b1bee50b424b886110ca478c445848709121b9c213842d0c5216443568e071c1a14cc3ed84ea914b1c0c18686850a5e511c45286850a5e478c9118487002638b2a23c4971c155116077830d0536510e24d80b29873) (ReplayFast.packedGroup 6 0x380c5128dfb021e37d403e811112d2031428e82830fd208a470885370a6a38247068e0703fa170c4df885118fd08a66fe88651bfe08a46a0829f1c0230941f283388fd338245128dfb050637f428e82811c06043c6fa807d12d203fc0aa87e91c2214dc29a8e0d1c0e07f44df9267233e45244a889f726511fa611e851d021e37d44b48e2d0d0a1fa4452884903fa289c706842d145b14cc7034a278a3a511c24343d1854601ca140c10f1bea03fc1408a27233e0f4429b8535145a3832575c155053a0a8c6ff90a91a810f461408283021e37d45128dfb18720f4437d4a2d9c0e25441e98dfc922f1ab448b4a2ba44a13ac2f585de87a31ab41e88dfc944f0a0c0878df503f601f44b48c39137d0a06140828387623822140ce11144a37ec0878df500fa25a40fd883323d2478c93391490d0a289c700838705020a0c94f8865053e004c6fc8dff1a82121c24687bc944f28946fd8685021e37d403e896903f647a490d91e302ce4db493b8d40944b0544017828e92d325a417d802f031925a66fd83051bf9245e21684d491ff38141d884bb0b2205248fb8df723c607dc8f448d183ee49b245fc6af1bf9214e0ff83b110a6227c90d852122a637f244fc3b1080b10140374853807a1baa41fc525061e47a2379caeb1c15155e70181ff1be607d42ab44bd8a5e47521fdc62b03ee148444f8e0a80c338142148521010e12341d881550a660fec70884bd1bee018407c90a9262a0c4c6fd8dfd1c061a140fa942722a50186043853307f6384470281551876350441f86851bf643241889315247637e403092c1031a37f4017803322561a7c3798df2907f14841d88c64897b148470283b102aa052407d8d41262a4c346fd43fb8a6638140aa8315215212f438783fb216237da1fdc70f02aa14cc18a90a91a8214841d88b991bfa380c03f81f5060e0fea280c501040608040fb8e031be637dc189849b0a5e20fc07d83b106821bf470585910c4a45a241fc6851bf60e9c960450189360ec4297830900fe26fc448882d21b21e04424883f0d0a37ec86492c11bf20e0c01e80710a0237cc2ce8eb1234520fe03f83090a5e0ec451647b7831a37f411b87b586124c82276c7b509da37ea3dac68519fe3842382c155029237dc92a86e31c0e14cc98a90a91bf60c543428e108dcb01fc168913e8d6b4914242469d82aa0bec18190a91bfd10162588e0a87f747a490d83fa876303a4076840482ab05541d84633891e303a1d8ce09076237cc1038df7042a38343158e0b0c7e125c2c88157173d05567048521076237cc1068df500fa07bc0aa8dfb040e37dc07682131c060c2c8f491e3042a383406a80d3091a49b437e8e0b0b2224dc37c8e108763382c704852102aa37ec2ca83b11bee052410282091a8237d470180e9117d0ec670481ef01da18c41d887b7238a219c3e8818328590ec60aa8dfb285e0ec41c78e02880b37dc0a48d40876307bc109820f042e37cc69492d11c190eb6073925e831f039c20c83010d3905560c783ad1a82055431943ad8762063c1038df701ca085470682131c060eb40f7806d243637f48a985231c110ec6069803d058f42e46fc418f831e0ec41638df28763034c0c68df70412380c1028df5075a091c6fe83e707a608b4515876d14490b1e6a083ad01ca0b1c7088969048237e46fe803d00da1e043c491af10121ad470184050762214a35ac1ef041e120c6948146858f350407283ad03de20cc35a82c70002000c372877a858f0eb435a80e503de0b1c036800921c90b1e1d681ef01ca1ad448b91ab1bea0c3c1078e02831f05240ba8e0b1be618cc1c18df7075a1654a1787af0f6a462c163818f1c1a16943138e3114b1063e319839907360e0c0a48df7075a084469482111bea380c6fe83e707a620fc0c78a27043e18445154633829237dc1d680d3051e091c6fe87051be6382c2ca88d1042e08447018df507ce0f4c51386110c6628aa468c3ad01a60a3c12387051be6382c2ca81491bee38342d286270c7e2962382cdfd0426083410a81571c0637d41f38e0d1c160f4c2c88a26875b0eb44688df2875b1c140a48df70182034c85c828d1bf20e0c47f8e0f055237fc3418e0b0dfa0eb247fc1491bee31447058e051c1250bc86d93868e0b07bc0698d4121720a346fc88ff1bfa0e0c69f82ab1c2201fc1848df31c020e6c3828e091bee148407482051a521dea4b7c33d1bfd25a6069818c91ff37e415782a710a7383c4298dfe91a3034c0aa828c913f16449c488778c0e214442246b5870637f4184807f01a60a3c1208df9003a07bc060887700f21234705852f0b2a1ad477348779a8220cc468470581a61c141c1828c8e0b10147078d4101ca380c9838df9054e37fc42987051c21214e06080d325651c160f7830f0a5e1c142ce8e0d042237d4694807d0ef51c1645b8d0a880b35043828405055e1bae8648df8880b101470886eb07064eb2375cd4101ca128437580731c1a1e0410891af244d1c166a080e51c0607bc0698dff056a214c1c191cb058e31b46fe83d30e09214e6a08e03083a0c0407288ff1bf21a7634e8cce880b350407284050e0b37d41088e0d0dd703942ce852d1a463822202c6e503de350403e86790a5e12848f38405055e09046fc4405820a01f40f780d308091b961848dfc8d6b03b4704469f8baa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x469c6ff43dd80fe018470780db01f237fc70482fd05a20aa42908740879f01847078679079d0cbe168832e879f3824705898b00c2383c24c86ff076214bc13481491bee50b4430886723c6121c244842d0b1616442ca8e071c1a37cc20185330d3a20b21d2c2ff0a42126433e944d10c2478c9118bb680c305246fb83a51be638241d880611bfe32a470583ab8a4207cc24b85950756003477343ab892e0eaa030c1491bee49541e780611c210f3e70481491bee0554211856480c3314c70281491bee495403083dd1c12382c251858b0a4a0ec40a48df7074a37cc0f986e308521ad41e785a480c3314c7028e09029237dc1fd86e31c1a018470343dd98a638141d28df31c1616547048e0b094605246fb86310a4a0ec41d28df303e62e7c31f86e308521ad41e7ce070a661a721d2ce09074a05246fb800b02aa30ec1e781f703ea07c47068e031bea16843718e070a661f6c2ec84e9223e0f748e643cf829237dc0aa83cf1bfe314c07c92550b2e108c2418e111c1a14cc70580610ce61ef46fc4597829237dc2b2c6e31c0d120e29183cf1bfe314c7028401074a162c247842910ee1212211c535062a42a21d2c1491bee30e47058e0908021b8c24b8e0708060f3c6ff8c531c0a10a41d28e0d0c7e16444af8485173e460447f82fb28810e96005815502b638240a48df70dc6381c20183cf1bfe0e946fd8c531c0a03e404383b118721c14030853306b250fc85482fb191d100e6fb815503ee07c47068df50a6631a42ec8618880305246fb86311c150f3e0a48df70a4232a41d88e0b0c62059c7008423044e1f3445b8890875707cc2ca86b486b314842478a28858b37ec17f83b10a3a18a470885350a6e381c7068081085a511c16291e923c62e8424242c583ee37dc0a48ba11a821f9c9c2417f863e384429a8e070a6e3834a23842d010208dc1d8851d0016055413a82411bf237f417e82d119421b9493391e908761c243fc91e31a2e121424386b125c2166c2cb859d02fe37cc1e7938c80db055498a92c1219237e401e80fb1bee382406d944b058a3804155806d243614846fe915322564fe2162c3a1073637cc4298e0284530a6c57289d4832f382c24f92a718e2380c1d08df30b2a07fc77341518a5e124421486b4816f07d4598400b9872382400584031bed002e24182830292511c6a087e7045237eca2380290046100470883591c1a4cf46ff848302923504956867d1c1e05446f989690756002c14188b7058a07fc7018b990e1614dc0cb8df500624e142428e070026176405b84e88907100470882291bf60d6470680230052100c6fb8149267a350414d8dfe880722dc14183ab02a237cc4b480ff192910061ac8e0d00160a0c1d581511be625a407f802902aa10046ff8e09080637dc0f98d231a8242a42998e07010224d2201c00b06b2383401184011bfe38241d582291bf625a434280291dc203eca238533068224dc70386fd108e222c45f86e6880308a4a27400b875608a46fd81511be625a414184011c221a140058e03062651446ff4401875608a46fd81511be625a407f831b1c0637f40ff838f237d08a60a88df3090610041888dff15ca05446f983171c0607fc6fe807f12d203fc0178228880305446f9896901fe00bc14183ab116e0a3c1c1921303fe4a5470143ab82a210021acc1511be608042ce896901fe0a0c45b8934850314b4988419786b238440cb8dfb02a237cc0fc807d12d203fc1418e090a424c443bd8e0d07060a021acc1971bf60eac1ac81971bf605446f983131c060e3c141840286b30a0c1ac43ab90ca37fa1acc1511be6065c6fd8403071e380c1ac815508290d6629781511be607e403e896901fe0e0c141877a832f00bc0cb8ae5243237fa0cbc17d06b200bc0cb83aa86b305440118029005e055428e852f0a5a38447068319051e03641ac81190ad2159452b44038a5e0eae0a88df300fa07e407f89690ef50a061c7880b1c0508a6909819787060a2a0a8c22902a2384418a8dff063237ec1d5810f1bea0c6c7018dfd07a62b941408969032e4ca41c38e0102ce35049b6816500e637dc3c0841d1056100a1d5c29b053250f46a041978452054470883191bf6043c6fa831b1c0637f41e9823d062a37fc572828101ae01f44b480ff00621f8491191f5231647a416681970a4e1ab41d541518502043c6fa807d12d20544419828322f105460878df5045205446ff83131c0637f41e983111bf608f414080d712d203fc01891f523160b340cb86ad0d5e0eae2df92251c0d05464328dfb005e054414542818452035c061810f1bea25a40118029015a07f40f881fb1c1a37dc7018c1b0292241c18b8e111a8237fc6fd829b1a5602ca114c2811c221fa4014802302aa08a406c80db144a37ec0878df512d21a1429783ab1bee07c445243ab81b6052469c944701663502140c7e90052008c0aa822901b2036c1408e03144a37ec0878df500fa044c08889691876254435683ab1c0e30e420a8dfd070608f499487e1244647d497591e9059a062c48b43ab8d6e0eac39c495184520a045f98e02914b4fc48a147e98052008c0aa822901b20a047018a251bf61fa470888651bfe42a46a0829f1c020e7457f47e9845200a45128dfb15d6383c1408e0302aa1be420a870f073a37fc14c8e0087570eac20a42298502) (q (ReplayFast.packedGroup 6 0x5fa0e4c00b1be601b406d80611a820a6c6ff80fb1c1237dc0f988b7112247a43c091e30392001c001877b04f222ba0e4c06d01b601842028d4082b3002c6f9806d01b601846a08e0303fe38240e48dfb071e05620e4c1cb1bfe072470180611a824a6c6fc803d00da002c6f98e0903fe036c6fe91532436227a0e5c1c900c2350411482a70536072c6fc82411bf508a603680db00c235040058df31c0607fc114923f1bf508a60e480611a8208a401e8df904f70904036822f81860a3a114c00b1be6380c0ff80611a8201b406d88b72355072e03680c300c2350414d828f1bf507261c1800b1be6380c0ff806d01b601846a08e0902b322dc448877b0f02000c20240b38c56181a005c00b02b202cc0e48dfa816701b405980fb1c12002c2c580db00c2350424d85211bfa0c143d18c6302f5055606d80610de63502059ce0b0016162c0e5878123024fc49c28dff039237ec17f80611a8201b406d829b016638448c680c302aa382407e8521255a12143438681000e004c217827b070605947008dfd070a0e1c3eb8e03114e202c5368e0d232e06b20e5c0611a8237fc0e48dfb053601b406d8d2b00e507260058159032f01b40c7c0c30519002e03680c3001605540ad81971bfe07246fd83a70742380c70082c700c2063c6a041c9832e37fc005815502b601b406d80c500c2350414d8e0901fa126c11980730f02187c1174197801605540ad8c39070601b406d80611a82382424d81971c060e9c1ce8dfb1c020a7c0398781231a09fc03680c50186072a0cbc06d001605540ad8c390706031406181971bf607240e5c685232238420e4c06d01b603ec6fb81f506ae37f20cbc06d00c23504005815502b60e848ff8e0082ff1e04379414983e637da036ce091bfa05fc6fd80611a8201b414d82ff0a422b9424d87710cfa383ca228e11058a08f40a48e030636065c0e48df3186602140438df51c0e10b45f982290d5a1fd442782cd031613520e4c31b0016055461d81f9040207cc6fa8e0d1bee02145cc80d90e1607243b381cb04ef173c0d5419782fe37ec03f852100c2350424d806d05fe0a6c5729214829305fc6fd823d00fe14840308d41093601b417f829b15ca48540308d41093601b40bf8dfb05fe0a6c5728f9903fe37cc036817f1bf62b941c18387029105fe0308d4100da2b940bf82fb063238446fe83171c06382424d83991bf21a84707852500fe0324005832f18e2381401f82770562065c700427780c2350424d852515ca0a0c13b8789188e20244bb439980fe00f415382d1047601c43c087890fe2202468b9299055a0cb41fe86dd11210cbe033824100be19ac638803504de10d42198745069a0f1c9e942af80be19ac5998d1c82ff3824036831f00c235040aa90b91bf200f415382830f1220244f9818d02fe4702156c2fd065d01b66ff806d1bf905266318e0080db0ab47038e09055e05540368dfb06224702036c14900c2350498b8847229221048fa806d1c1e08f418291dd0efe0a7c2498e011c22155c3da831325b10ab6704852100c2350424d83b1055e05240368e0f0016055404393151bf60ab46fe83050ee20a7c1a084931c020c4c7088e030aae454c8f192230912240c2c58383071e195a1abd15324464722156c2af02aa021c98a8dfb00c235040368e0f0e1e3844704830d07320a7c70082951bf21c4461d8dfd0a023834156876705c20dcc1359123233619ac28d8cb8855b01846a08dfd0a02383429083b102923a1c15642af829201b470780d706ae1d843b291a709260d047088e090dfa0abc8508dfa855f0b3c28e80611a8237f4280823d055d0e660308d410762510a1abd1a701ae491c167806d0292147406b8e0f00c2350461d84930682384470486fd0ece0b846fe8df904761404157cd331c1a1abc5164283893611320a4c06d1c1e124c70881490d0a37ea0d6c4b10c4a30b422641898fba1e220a4ce0900da383c6fe815502923844184807f062247040308d41219237e401e818d046e147400583b10a02383427685330e22381c21691a7059e42843db83eb07e61fd43fd91f503521dd40d691791bea0624460414986224aca036c0611a8209a41ab806d0cfa01846a0814900ce37ec15188f0829309a40308d410016055461d814905460abc15b8dfb1bf2380498a929b04820e8c28e839905063474156cc651c09052613480611a820524036cdfb00da43241568df8874b445c0c642ad80c235041568e088293052470880611a820c34141852f09421dc20a4c26900c235040aa83151c1203641d884b30a6a381c98b88490f160d5c63a803d1bf243240a48dfa86af01846a082a3055e1bac6fd414980c20f446a0406180c2383c13483571bf6052406180c501f22bac6ff8e0908020e920a4c0611c1e0d5c6fd867d079e384413481491bee018c0aa83dd07f637fc18a84231c1203647038521093214dc2168e0d090e42b446443fb9bf60184707826900c6055414e83fb01b20b1470443fb80c2383c14e867d079e38440a48df7063637f470191dd21c623121eec0611c1e1bf41ee92f51bfd0f761e792cd1c210d5e1e78e1100c2383c13481491bee018c0aa8319275a0a2485c944b1bfa00746fc83dd01b201e42468e0906ae0fec37e870912dd0fee0a48df7079e384470485371c1a0ec403f926d05fa) (ReplayFast.packedGroup 6 0x18e2413c18726ce43c44134b41993a099433b4b3fa6624742496cb3f0fa117162fe82ad07e60fbc1f587650c82086c61285c4925743e49dd460f95c613c455945c5939e2cdc5618b830ff2061c0de41858dba06121cdc3350e2d06163b28641046618e430785fd07d60ab41f9839b22ca162c1f7840f184a20840b5816502de455c0c2892b125a3a146af8e790b8a3b0a496cab7138604745a0492b8b1624b461383f91255309e55889bb023a2c2a496ce851d7215e41fc8187162d0616613818492573cdc8348dd31e02171648b90d909cd06168b28b29137a24ac4968ab3165a047406c8e851abe39e476185c505f606140c08d2e984f2e0c5618b730ff2309a59fd1c5122d15e62bc89ce8f8b43a499d47c381ba2cfa36bc1fb03f23c02038c48d00e106f60de87c50f86204487b86d706cd309e90190fe976f4ce455b470b81be02422d3c3f9277515e61fc89ba855b0fcc1f582ad0e861584672860b0b4d0ab63b283eb07de0fcc1568bb70e862f2c6278b431d7e309c08e916122aa1c2c41083bb24c6204c40a889910de30b42bc85770b6a1c743a58e4517721a2c1d88e56985b45542208b688e171db45dc8c25023a313c3a1926310261d2c72288990d16395c3858bfe96c32d942208b60938b27142da89c8984f2cdc3b68b50855b0ee41f583ef07e620841dd87651992309c3a18561174216a462c8c83185a2d0c5b18b8b16e62cdc4e785b5055a313c2228e451cad30b66168b430d1649bc5e58c4f0eda391c7228bff16a204745fe864904a60daa616c76d14c9309e3b28cc922c2313a30ac56117ae08d430a85de984b0eec41045a798b2169a607c30b060e3f3a5fbcc8105dd2ede2b08ba18e862e7e65887058e0a208209bc129026e00d25a5c23502e124de0f88936966707c49c74565807e15921d5c0ed07552cc6076942c95d70f0474649f7853627da572c5271aed053627a814c8c6714843194423810e108a536c0e727c9293606e93be949700e49bb4a2d8b224e22514c1b52705120e366910883af075c24144c7838a131a513c6c5184d2896106914686c70d841b149e58bce27924fbc31f169527ce361934093b7123c6e849d5a4fa4c924bbd3db04d525be06a823492d303cc640495f81e63102163c5d9058d254602d9110926f037ca14491783f24aea481c2d3279d23fe0ff926691830164218850708e509de108810903a209da45fc5d921990ed639483b4916f50ec24f84970922376a457c3170519229e36793f4914b446c39490f2913f1b547ab488b8e7e368a43bc64f0ce1219624582de812f01dc04b80fc90a704dc2318584909f42640ad48478bde426441ed3bd17e2160a419c4510b0120b636a8c989057191489e4579823a15e2413c11d0379196e494917e86d7196c8ae836a900f17ac36884db08ae14623fdc291100d1fe65b9811d139d1fa63a18f870e711f9e22e8a7e8fc34fec38d47dd80fe48aa31ec63d1c26385a3edc28d062e0f7a3ebc69322cd1ede351877e86d70d241b547a393b6209a3bfc6cb0ce11dc61e588208e83199c355472386f21c36395874e8e1719141d8470582c216a2379c2b11b3d1bae96391048dcf0114225883d011d1b9612a8895101e503c32d46e3832e1ccc64146dd879220820f6c5f703da078c1f693488d6f13345aa46b18a42348a350c1f304451a7638687668d0f191439e87228d030d246d546738c96065a32bc45d27ad18660d481af042217722e7c5cf0c32293231ec0891c263b5416b8ee88c5302241698e528c33292c2e784411489173e9388a4a8b3703cc05340b9823a324a057c5b710e621d48c087d1090a02e405782228b2f0fe45b14565895625d490e940a8ac72ce48a88aa68aaf040c3d3438d847a0e34466450197e60f7a276c3bf085d13561f78263233106ae08481aa898f042410281aa890703cc226c055014510e697f924b0e7110be12983a306d91016017801b04d904be097865a88071b241f582f6880317d44a943fd8d9a42721fdc75519bd0f763778bf687a31a9c9d28750879f0fbc97f837e8763111c32c43a788d2354a1d1d15d0cb90e762b185a887371d9431e439980b601440bb4385806a049c949436584a6460a1abc2330c7d0cbe93d83de859b021c2998dd8858f084484d42c58e521cdc1d942ad823a480c2bc428385b2131c1b2427f8f52048213ed2b1087109ee393872b03963e448704229842e187a0e5c6c90d7d0726329819789be30aa0bfc3ed0eb2310a0acc31b1de905562838f14829304249c9406d81da30d2030c0592655002e37886f90a6a1afa002c00b00c205cc002806d01f632a46ff4005987201846a08159000a37ec0a481970736380415882ab0dd637fa0a4c00b1be607240a481c902aa1e2440487810fe200146fd88b702fe37fc0368d39039637e46fe806d01b6345c15686ad0dfa1c0c68d8e10839701b406190b8839300146fd88b7001637cc03680db00c235048d58003007a1dec6fc838304f500160e58dff039205640058df300da01846a088b7000a08040f98e0d1bee34e40aa8781231a5114708880b070642f20aac06d001637cc0f98df702aa34e2002c1cb1bfe07240058df300da036c0308d41112247a48d5915b0f02488c0028073090209f20e5c1c9116e05fe0058df300da03ec6fb81f31c12036c0308d411122))) (q (ReplayFast.packedGroup 6 0x30ee0328eaf0b2a39d261cc2791db616547ed4c27984a25143b58988984b018c60e492180c6248460ec6a9098124864a2876b1241264e0988514924b07dc11148f7a13225144c98925129623dc1e0802693271d4c3548993019e033420a80bf068225140338065124a23dc1e0832b22f52fae6da84911b752f2614c8d88978b1a147d64ba18d9e4d925c3c2a71b412e0655c8f008fc7156c3f14b7f8da2119c2fa928296fb1174a0f4b7b8d4e1d2a5b7c69121212db607b8f090b112d863938729194529de3518cd094c7013c03c491594c629da485c90b12292d665ac81b9036e3a3a5acc005036a38da5a3c6af2049242e48581bb036a387a5a0cb411cc203bc72c4b4181c2038c8134b359ef618c48464b2f9ede41e2295c5250a6214ac84042d185a239021a6c3e921c108be1208051069a426411746b58d9a1c5a006cee7001a1ad2596c1f303fe3d92594c5d50a664c7a58ac32f223d104e0638cbd08252c265528ad5864a2e72569c4f309d5024628f84f70a824a240484acfa12a161a55dc595206529462148a50850301f41404ab98b3a16548374ab58db629ba528c52f23c90d361a68a5109710d36638874504820144638931b156a0f2435383b3069a09ba55ac24118e201440af86a72525159e2b485670069294625b8a50956707cc59c4a5f8b2a3baa1bdc3ef06f529465478c70946f14dc31049eb886211748cd84ea93d31494381854693530aac4d4433f81f60cfa4f3c10d21d927862f38cc8938f19041058638938b15f486349c3994e19024ded0ed267619d2343c253241e1a1a4dcc50d190126c60e5853526e126be11e83050591197e51493510cbd267e36486530d7524e61f5893892f31a9c9d4432f865e0f9a461c1a70ad20462438c593122d15e62bc89c2855b191412982ac90d317fc5d14827904e3dcc312908e845f08bc03c48278c4e423a1b1c363142a09441298a78904b04940f1482380a611da306c16323b1079e0b781e70b831c9c3a741e782fa079c2e0831b02de1aec3b1874f21321cac9fe45c181ee082411a80f70412018c2f385c101b2021c9ae87330e6e104c35f87631add1706271860c83cf079c39385c0903b149477f41e782fa018c07b85ed103a208c04381590d761b243b191bb0dc6079a1cfd2f9073d208e2f682090bc61ccc360831b1839207606584e30bc2178c60d87330d81079e0b481e68c1b179c30685e08e17436c48b465f807626a232ec07f05fa47a2321c76124d118b6572930b2709183e36986a516824cc48c9412f864a09440974607888e44dc1d845c78a2e422c28845c584a606f434889788a330b8438d44218eca1d8c65a43678a6a47b2156c6910cb9087680c8733195506f61e18d46830b06f43b682ad030a0fcc3b283eb0fb206f421082cf043a2fac5a38a5f13c22f141e19367101a206457586dd162908763b287d916a208744ec89e90a9a0d9a1b5c81915d50d9e1a486dd13721cfc4cf8aeb1036203c46189d70c86191412689e70f6e0d9a10ec187043a2f2436e8b0924c22094528881d15d508760c3858b0a9a0474612882726ce0874406881521ee1f244378c910b8e325c2bb852909f201143858607110a1e320dec421030a0ab41f983eb0eca1d8c0de8b2f16f627245c381870fb22dbc08e836b170a4b2428c8c2526cd146608e854d101a205487b87c910de324464b8577098a022421e851916c10dae322836b147106f615683f308420fac3b281bd138e2dfc59687d916da04742e28b7d146e19141b5c2530d220daa2e2c1bd055a0ee435185c4837b06f43b287d9030a2f2a0dec421030a0fcc1f783eb0c1e3afc3b2811d21fe21a443890f70f9606f40c391150c5a4ad2307c769084206141f983eb0b6a1d0c410874b0776197c3078b270d522cd232fc9c50d522732307c187104e4d9c313865f101906f636e8c25137a06f43078f0f21fd10860c282ad07de0fcc1f58823135e10843b689b088430fbc1f983eb055a208c4d7818508421db455a442187de0fcc1f582ad104626bc0c28187084126be55c89af030e2aca411c18507de0fac561876d15762ad456a86dd155a2844408c5a7226a2baa3ecc559174118ee10891648b8b1da45c044218eda2b3a1ebc17300f203e481d43678ed627aa1a5c0f711a5095e3ec8256805b006401642bd9f5640a41488fe8837b046c4de8ab3023a32c459441858dba171415683f307de0fac3b2818515e620841dd8b1713762ac40c382bd24c606f440a8ccd0c750af608d9157184d06f62fe8ab1069226ec58b818710420eec93181bd101a482c21083d6830b171415683f307de06141fc82bd136a2b4450a81872776209440e8aeb15b90af61a5882107760af44d18a61030e4984412881106ce4d9c08d915714a90af61fc88210776208c72282bd10362bac4fa8bf51812061ca0642bd87f2203c15e8ad313ad208e4118b538ed627ea411c3f9069620841dd82bd10362bac42d818724c22094408836726ce046c8ab8bce857b0d2c407882306ce4eec08d818722ae30ea0c2c821077217140c283ef07d62adc15e8e4518710af615e86a918710af65a983bb0d162cec517825313ae204c3f68b5904f2127c15e4c3b978e04745684b41968219ba61cc76b16bd30d6018801f028130b610d86408b8b1d942e2915724ba20822e2c7650b8a) (q (ReplayFast.packedGroup 6 0x2634a09846920310d5e1ab8a4714ad35de12d83ce9adf0fac1ad90e11c3206aa6afc457184d356e2ec821123bd354e35286569a8f094c6604d41984e0de2549c32515252a0e1938a829a7f43340e14d39a5824eb438b4abf84f22afa699c7570bce2e82539c29b204118d631a8a0b04a229ca697d1fb12ad04b616e86d326aa4cc433b846d02590d4e0148352999b1b3466649e981de27a2481c0dd120502ce29180b2886f14cc21b4c1781da305a358c0e50d61161e1f5858696c31a9c5b049c58866271219fc313067d26a601e89a8992b193464a4d2ba3d6006c2eb875f0eba1d643ab804d009e4bca3fdc2ff0ff50e161c2826e835b03a40d6481d86062072634c08318d1221e0fe88868c530c7c314427b87d609ea34fc0eb22d901b60fb806c816707dc0594437886e1a7a60bc521182d34a6364909e9887508c631413ba4fe310a095c12b0275348e2878d1d80ba11da67fc7390a1e15f49b14c758d9a3c6c63a44138192104a519c29d20510d0e17183428b1f05e467f8542872b163c1ca49ff93fe0ca45194d1b82d219025bfc6d116fd33fe0bd810702f12bc61a38af081371d6404d4a7f869e29fa419c583106604da0ccc199029e4bc261ec1a5193529fe70c8ab886a70fac018801b18850b0e73e8e2105863c2a1a8c73506a20d4c60d8a7e91870d74461413b87e230f41c0813b184d225644a837e8427085c10985a4994332841784cdf823a44e266dc0f305e9333e3088f9a8e330b8c38c4ccd8bea145a654c3f3243d325622b941e8acf159c2ee44bf8da612fa482c03312092cfe3698b3e920b00c400f91230da632a226ac18d06220bc2096c12d09a90fee2f785370c710b9e3658c95120a17c4173853522fe4ac417083fa85cf431488e82e707f933268d3917e996b39c479f81b71ee932ae14486ba995309a43458c1b188e19ba653c18d051242aa651ccb90385328668982f4993b17fc5ff4b7f84d21a2c9aa846716fe19bc327813692df03144b74c9b8ace1792136c033003e09b2162c2c50749235e06088d699331ce43ae858298774cec0b940979876036455c8096827f102420580d8825b04fc09644558bea11a42c1858108aa04da234c5f50aba255c09b84690b11229e17888a705e932563668712926324c42c14c938ec2190263ad00f0fc24d12593c109035d04b6096803495eb05b42614a478bce1902522c3eb26e507a604f85f903d125162f889448b2f291457a8a450b2e2c9a522cb3b07f22c12453c05704dd21ee10791fc8137229c2fb809a8b9721ec2e5409b87da026a521c9570b050dbe1b78c74947f030c85d490f948a28fc523890f1485323e1a082ee86bf0d7c239480f87e6203a645c2f105ee03d41a04c838bee49a2401c54b100531fe045812e96df45741564acf84a243bc192889d0fde2dba00bc017159d159e00b856692a3005c4a84137802e04da307c0170c1d0e7e00b839e8843005c2104b3f802e2cfa3f0c0170fc11ade00b86b689ab005c26a43cf802e0f3a1c2c01707090b3600b82cc8873005c21c43dd802e0f72030c01700c131d600b8d1c855f005c1574c6d802e4e620acc01702b131a600b941c98c7005ca0d4c47802e3272621c0172501310600b93a69877005c7ac4c39802e4caa095c0170255309e00b92fe984b005c92c4c1b802e464a600c0171dc1241e00b89069573005c64d4989802e322a4c0c017183525ee00b90ca919f005c467495b802e429206cc01701b100d600b803492af005c84a48ab915622824a5d2bd1125251636a9364924313349b848038c8a1cf44014811830e2042407c6d5101d243e2648cda91ef00bc60045879f1e072a054c0a9231e01542c348f3802e159c9cd803491e31ce4266c017099923b636690c091d3115488c4895802e04ec980480f813e0bda346c4951ff513b6214844a897f098c17c43699fd21a1483042df868e0da20a2cfc71bda0a5480241239b3e485c6c6409b87f6026a068ce9f1ab60a5474a40cf81160b7a066c691241902fe348922080cf0a5476d40638e961ca494840278a421212012c5bf09d1005e47b83c9002d008e44a880f281e250a00bc8f70776009c4a5812312b6005c3538062802f008c47b8017004a0f2c137406595723c0a031c063097d008e0118c250246033c05f834100ca019c0318297097e23a2032c6a70047309406780bf00ce018c1a080230d160a5c47988ed0d1a23c2011c06326de25ec61280cd11ee008c03289450ed62602032cc25019a018c03281730272046c49089450ed60342011c06500c6008c00b83cb028205ca068c8f3121e262432284ec819b25ec47b816b019a02fc11a8957197e05140688c2692af309409189450ed6255a613c6211f3525ee54d897a91bf0fcc04f86d505f1048e09188df024635d44bd48df846225ea46cc59d1de1048e612856d124223dc4a280cd017e01940318023002e309c1e5814102e608d43118c3911be048c19588d9023a243a46fc56d002e008c47b83cb0282033c05f834100ce018c0128c3b04f2237c6ac86a7054e09bc7494c3b9876251261cc0170046050406780bf068223dc1dd8027128a019c61c8e9f04f230ee3b588f2987330e4033806500c6048c13c8edb1b2a3f6c080803b0b7621cc42691af0f0e051c056806e9873005c011814100ce019461d8c390245) (ReplayFast.packedGroup 6 0x3bb2032c59100c9296e6818313146b03041a042e585ca0cea500ca83140228d41948a5a95072a4c5418b76a00b1dac5384ff79d3e0c5c2e442778bce09dc31f84c721c1347e06b8d1e935709e44d54a6f94d229bc52a4fdf9d3e0c4c2e44f13a5820bba6eec01b1bb938ae7fb8dd5054641d24b5ce8d12d5308e27f8c2308f12a4e1958a929c4b4cd472983d31c49377e3628fcc953b17b46ef49c5938a12ea533c52d1fd52816502832515392816502832914cd2d665ac8f1316b238ac7414e299c5212444754fd78b02116409b4ced8e6633b44ab4cdb99b632827e6c64b1c253a6602b8e989f5b1a9c5474f998bf21b4494b4f93831a23dc1d24f9193ca190279ac6c31e693e3e5388f2f8ed628f271ecb8b078629926dfc2ad1e5e38f2537ca5d14d63e3c537425595be094c12a4d958d521d42503c76d12290ebe3b48a7084ab2b7c12a8a06858b1d1416283ae979336546df8bc91b0d36561528293055636527c7c68f17653e1e5a484730b092ece2a585b117653dee1aa937487f70fec38b4f4d9e9a3f0231ac6550c693dd602984749e6b0f7438945e18bda4b3c2f04efba036447a765cefb1d96080479a4efb83f207f477d4f739e7e25427b7c7250ecd3cfe0198f929dab116c4e14af186922bc26ffc4630b11372e79f82f6999f08b42f78ccf1abe372a6bbc6c301a63b526a3cc61190212ea415c691105532f600e8d76987b0efc6a34b7b877a351a096c263025912fe1f784be886f1ccc21b46518ca237fa474c55d11d12d865b08b7a91a303b44684a7f997a29fa479c0c7187917862f088f296db05a45b648278bfa209a634c0f518d13d960e589b109d13d668ae922e9eaf111c3304f4382da162244ac4e30385178604280870bc1159e61c856689ab225426a409181c6024279fc05515453c6e1b3919a8ff31fe45614f0f8eca190233ac675096e19c24ded2e513790a161428e129b570fcc6d54573823a15cc278486590ca204a785cfab1b920a9c8144e759cea165a781c0b518a60bba77fc7171df308b411983dc9c8f05ec0bb820702b5322e39587371c8d22561428c8a8c9f0c4c1a0464d87e21cd4326864f1129275610089d489a73994839901320ce3cdc74584d320d123c63aa88f08e733be439c4c8f82d21302064c083017a03246474ef98496255a77ac0d509d5166e2cd86409dd705bc32041e58bd6079268ec127026a00d21a1c05706850dfe68e93d106fd22ae26488aa9dd313145ae439b8d9e0e6a455d19711561f5a773c28b18e24faa770c2791ca13a063b58c0c93230c6c4c84e299c523a040024ed587ba1aea75cc087017a171a4c8d19d2696177a35bceb91321139601a84e50d6d3ae6399935c9d57438474681aa9a4b17b469243b1888e3d0c1d8427784ee4382753d0310ae23aaa74fc3df082a3a361ef820f21c1095e12b87829d0b081c41e4d5fa5f6396a235c46b1abd39f62cb8b451ceb1204a1a4e71a166124424b90629c8f182c2d14e4181ae4072716cb5117160fe458c4e218412163a6ebcdd7093641b2551d41505e11b1e36390c09457177c2f28761154628aa70fc76b175d1abe83390130d5e41ca265c7550995381e3ab862e9bff13746154dfb8db630226efd2870bbd36a63ae87570eb61d5402393d91c0d364e26e8b5c84e709cc6ff91850562364a6cdcef720960e3c7f34beb97d637ea49fcd9b127e0a6414d8dc70946370a6cdcd9b1b5212ac25890349b5336e42518db49b3736a46dd478583e207cc3c2913b0f1d0c4618891da896b190431f861127b912a66cd8d44894b377c25284b5095212bc6ed49db9c3e12544ed4e1fa0c6126c6e74d599aae0a446ac4ddf894a377c25584a31bd1377e6ef84b120f5380e18e80d89bbb00c423a44ad8b021d8433a44a59bba12b425284a71bdd12b66f284ad2111344e78a8047231244c46894d9b92160a541614beb8d1a0a647018bea8cfb21a43dc46798cfa19e47f7493f927e367c2558ffa927f12c42518d9a8313062449f4e1380161aea708c6bb0d7a021c2664ddda0fe41dc2598ddc970f2e1c9088d8f05363e825c3cfdb170e3e12707cd8f09363efa706c05d08e936a69b0903a8e4319ac3904b479efe392c16a8fce84e709cc14c829b1b5109ce139900b168e40ba139c29f04e5382e98e8e099c120a6414f8dba9c1336841588fda99ef33dc704937d1df138261c583871e0133de67b8ff494a31a145284da79d4e45dc77d838f1fd50c36182830d06164052346c68d1b4d1c8639084749c0f146c96a4e0598da10c412f84749b7f0ac4155829f1ef9369e6d38d9e90d32e944348ba69b4f123c6cd427384e636fc3578da69c070a7c346c49b0d19380601d8039000937fe7e68fdf1fad378e6d78df10d5e378a6ced25b175d364e6c98d9c9bfb039411347a18f62123c3d04dfb9bf648cc6e34dfb8936123c6e14df98a962fa237ac3150de921b6222886d1c7937de3f582c09b571d5c6d549c38bde270c2c4419f833e00d20d6c0390a4606b26fad1b10c810f3e1f783cf05ba098c4d08379026a357a6f9c083017a03241a082f49bb31c742bb43cf84c61b541bf83cf0e6a4a821e7c26305ba0dfc1e7873519dd371620780469b571b4c9024da99b8a37343578da89b4703a4037498d816a314c17c446584c60b741f789a106f2114c2328c2688d3)))) (q (q (ReplayFast.packedGroup 6 0x1d74335935f013e0d44092866b23f2067c06a80c101a61d749af8759268a07a40f58c3303de4f143ce879f0eee1ee43d88799083a4afa0f7c6a7016907ae2eb91f903d21d640f78219081e0e0c0f58fad016907ae2eb91b5278a1e743cf87b90f1e14b430482fd248107a63ab87250e5e185c10a85a8833f08241058207045a1cbc39285ad0e62067c1d986a711f9067e3ab816f116e12ec33e41258cd61d74369851a813f0fcc04f81251a0a07a4084889f127a36ac7cc932f01aa36a2092c5f907e6132c04f85f907e61b4c1158ca511b645bc8a58457024a07ac407825d06a206740cf80d70a6a465427f90b0824b1b4c46d84570bf2452c0928351101d067e77d8807033d274e9b3880d21ee3ba464848658a9a0474683484fa66e3282272c1a709c920461939093049e219221cc86f1bb1099e335846e803318e400c8267087234245b185f313a6179c4278a49160a2e945d588111675213e3b2834f04ee442a133c0190c721d947cd900f0c7e1234133884f12d70d2c0b4816f0701099e24680190c721d943b0863f04ce25ac35188ba92d703dc784816f1995099e00c848d1f3618fc1a5826304ce22ec39088b6921f0d3c74f486d869e3f7a427c48d08de22da12acffd20760a6c6f241ada436293200cc4390c7217cc3b287611f36403c31f8019069609540d686a30e1e28ea12ac8b708de19ac45d41ad8c721d943b0863f238e1d2c3a983b902ca1cac3a281ac803329dc21c900f1f3611bc31c87650ec218fc00c91c70e961d4c1dc872b0e8a05940b788b7035b2e8c718841500ca3a7c2cb4019887218fc00c81ad17464d0c41041ad88721c3c31f86390eba006412a85e70ec23e6c2c581ad0636243c524806702ca25620d6c4390e1e18fc31c801904aa1a2c8078f9b0bce17cc3b281ad109e21b2487cd390e8a3e4a436c6d921324eb42cb927f1df221b4033c067170d21b62e7890e909f3cac1f190990b2d06b62c584390e1e18fc00c825500ca081c427802f00360a2431c85f3201e1bf431f823302ca42640518959035a283451883bd1431095631c85e70be61d9431f80f700f205bc0b1909900361d3c410872b174625ac207859700cb01945c040198c7e18e421c870f0d16403c7cd846f0bce17cc3b28761116e03dc630807905f238c40b790990032006c1ee874f10421cac4b5840f1ce22d1474d8f39176609544364a778c721d8453b44398c7e18e43b08a870e1e10e2543c6a90e3528ae2c88a2a9477336c1354a2b892228b4422884d0b75289e2ec939c940f01fc6104a058f9e462c3e891c5020a245c0c8858b13d716fc30b495ba516431486f48fd803e225447e87591b8a007c018803318721e8247ec01f112a1d6420885970eed22563ac80b500f203148978da88d3b387c5b1464f87de1c8a2f0c64b19de0fac9b881cb1b262cf409d45db84f2174e1de9093064a49e22e8c693064e09e493c90928b9b2bfc32743738e52331a0d1c49b0345076e50281da84fb281c31a42659c1e125c9f641db972228ec1938a868337099462141718d46053e04386cb1e5a053c27784e9018a035479a414f88f205c413e814f0bb6108447e86cb1e5a021c0ed92cf03360d448d384eb0c964cdc2e6934c86a3099412e803483b709f40a785d30eae1b2c0ed825f85c21d9a0edc17104fa053c2e9875703b64c0c3658f2d04be4d341a8425f8d963cb41b98c590352338c12f4373944e0d468d384ea84bf321c33286cb1e5a469c27589eb266e1a7487a837302e9076e0b8827d029e174c21088fd0d963cb404390fb034a256c0e188950c964cdc85484c119ad068e700806e82e309f40a785d3084223f404381db02e243ec623922d26f23c6445d915482e309f40a785d30bb6108447e80870d960d4462291c70a6a470c37d93790f7a1b2c8e382e103b6097c27285e127aa068c08783f501b20dcc07d817084bf0b8412f910507e90d460a785d30eae45c213ec6cb2289053e36583510ce20d443658087029e311413e853523fa174466b47e982ce13022e8d1c705c24c0c2e6d0a909810d463658f2d0e66192c65c8a2a835b37048278e5f209606b4826414fa64e1b2c29a93df19ae09f40438351167e2ae40a78219087313040b7875286a34c9c3658f2d0a6a4f7c66b87570d3a17449cf8315245a017c043833921ea4c0c07c85cd005e321c21c83510fd234749ad47e9820e442a2e6c05f0eae021c4ad8035219e30ec3a283b902b509f63ab85d91652173413e86cb238e45c438991c305c2021c2108533245a10c402f8e0722c61fa2703c2e108720ddc4ad833926b6168446b4c9f984a0f9a3f4c2e10a661084365861f193e1fa2210c6cb0e26470c29a922d23da021c2108e06a02b03940394bb78b5e38b255ecbb71585196e36586a30cb5282e040852723d11fee083850f12a108e611c87fb0522501a31ac63514162af41278a86a01716a42d2856121bd107e20f92f69de740cc7fa829b1ba525665e4895896df017c02884ba837b2dbc0de47d78fae4fdc8ac435989f642bc1ac4cab81c21972142c28519553bb628f84f511953b4e883923519013ac68d791810b3a14b4758928e91ef23dc8674d65a0822aee2ca85911de5019e0338abb1aca0a442ca8d669acb16546b24abb854e0a6c7694a3581a628d2033c5951dae019c6b54a939576) (q (ReplayFast.packedGroup 6 0x181652687870f161f4c43386050b2216547f58edd02ba3d443188937182e3c8427b8a271fc9181627384d721b221347f285b70c6218947a88feb144e17e6790815d122e3b72289d3a902663fb42468fe91fce15b400084b90982148422d8461190205a40af8e4b1ea23b7407186310b2a4f045ed8a5910ea1a5c43085468723144c1c892368b43075c725459d80f2365a26bc49f097b316c52644079aaa3b72169c1691ea10b2e18a85350dc10b1e4c38f7281230b3c048422981c64484047422589f61b9a10cc4f70a810006386800083df1a8475887cc83ab13dc2188fe4835b165435840b7898e16fc2ec84cf1fc9004e318937a80030ecc7f380db1fd208946cb81ad1c9603d40798fd31ea218c429080010026502c7f08787083a07d49e14013835a392c7f482251b2e03cc7a88fe70c6203d47e98013000245ac37e870317323fba000c0010b1607547f181ad1c9603cc7a882251b2e004c7f380bd19aa00ec01e8ea11efe1ac476e85a10b3e1fea000cfe70a4206b47258fe9044a365c0798f5101ea3f4c00983b3016e502c80a8001023207bc7f0411983ea1a7c08c40b79fce06b47258fe901e63d4431880f51fa6004c06d87870fa607bc05b8fe083df031452b8a47045107560d68e4b03de004a0d6c1ad017a031400980c304323d446008fd3044a365c1d981d48457147c7f241ad817a031400980c304323d446008fd3044a365c1d98fe709e613dc27d8fe51fc64ebc35681ad1fde14941818703149a1e0442586e8835b13cc0098fe709ee3f9427d8fe30862289c79093af0d5a4f245948e87017a031406182191ea230047e982251b2e0ecc7e782fd05a608ac0d682ca84570f341e989911fc108661128d9700723fa400983b31fce18c4a0587830f0e1e2c90087d310ce24dc790822b1fc6086427984f7080d08661d98fe701b60304470808f0a823a8428f8218845708946cb8fe900720ecca05878b10ce1e0c9008fe70c62004c06084fb12663bb4470822a844b03c4725807b01ee3d4407c8fd31fd2004c7f380db097a3f8c16384f309ee3f9421893c9144e16fc79081b703e2089451481911d42041426b42258a4218c43e0919f0126219c4df87cd16620c8c11242c79fce148407b8f5101e2392c7f480130766305c430885f23c64bac90088e11d420b1c00384850ad3165426bc15f1db90b1e0788e4b01ee3d444708ea101b6030404782c7036606dc2df81ab1e4112f607b8f5101e2392c7f384fb182e21848f1883b270e4dfc76e815f1d41115e7908407a7963f92163c0db018223840478ae5045507be0798f5101ea3f4c0788d971fce14841d980db007e01bc3c0878b2436219c0f786fd0e063fbc5cc8fe103ea454c7e741ef9fce4604319858b01e63d4407a8fd30a420ecc06d92b90a8e3f9431182c71e4207c426b40139fce3fac00986251fd1004e7f584bd1c9607bc7a880f701f6004c2038fe4802703dc6cb80fb1fa63f9c29183b301b6004c2a0885f2402067c35c401381f63f4c07b8d971fce148c1d980c509e613ec7f18fcf086247b427586ad002606b60d687f480270b4c17e84310592345c11b80131efe31b42b48457195607f41008f21021e3b7222bd1e32436121422b859d143e12be0ae8edc83df01ec7f385230766036c06281f7095e234403691e922f221742fc91f50a82365c27984f709f603e47f28fe31fa6014c3848fed096e07ba257c6051b2e03e4257460583ee3f9c29183b301b603142fc88611112150427984f709f63f947f191ed0b7e18122fcc3b3035912f625e8fea89af19747e744bd897a135a2d6c0072815135e1d98fe701ea3f4c4f48fef0a46036c2a386fd1e5112f60798f5101e2365c7f383b301b610ec07a84af9fa60bf47e7445793ee292a21dc86110ba486c036800100dd101e6cb80391fa63f9c1d9819f01210ece7f3831d892e3fa2115cea1043307ac7f24209837630a49b541ef886213ac2398fcf0d5a19ac68b8f7e83d706cc0db8f21021225820f4c8f51e410756880819f85a63f3a092c64d0f6d046642e87cd01ce18c4113832b130902660ea90ee80d71cb404f86d3013232549f4866f08ba01ac8fc80b508f21e7c3d8874d0e122ebc25787b280d71d7c0358f1905e901ae3ab87550e9a01ac91287b10a6a12643898d9d0f7502663968cef0ebe1d5c3aa809f0da6026417b8d19080e055462987ac81331d74369866b0a3607a404c809f23f21b4c3ae866b26be0b3c2888119041207bc9e2879d0f3e1ec48d9879b0f76148411e853502b21ddc1e981fb0875046636981e9013e47e409286d90e2e0464892822f278a1e743cf87770f620f4c46341198cd6027c8fc87310e4a1d642798119033e05bc306419f8bae46d43ac93c50f3e1ec43cd819f0e06278c3428b5682331d7436985110db2026404f91f926be175c8da87310e5e13cc18e80d9059a135c1a88119278a1e7c3d087b1265a207208cc16302d204620f4c1eb013e47e436982cf224a1d74335851103d208240f7879f278a1e743bb87b10c121e6c1e985210c8d08263b9822f0f7507a68fc867f0cd6175c8da81e90db21e7c6808caf19fa1f7c67d822f0852123c7888cd3109212f20f5c1ef0f0a1e620f4c66b0bae46d427981ef033f1e8440e87b0824b1b4c3ae866b0eae1d5406a81250062489428841258da6) (ReplayFast.packedGroup 6 0x6ac00081c50232392c44b86d5000617c47f480071fc612442ca814917463f9c28884bb0cde3c840b4810911ea18fa0a4cfe90b2a050c08c8e4b000e3f8c00185a50c1618440a48f210cde3f9a0d5c001038a1134725811982323f9a0a3c92d126d04667f480071fc612440e280030c46148432380e3045615046cb886102be478c9c38edc800f3fa40e280030c46000400389b90be2179c72583b3028e3f9474383671fce3fac31f8a671fde038c2c884c702ba3c847658edd0502041408c91b910ba1b7c2a34147838a000400389b91c96000c2f38fe90c46149c21681eb1b2e057c76e81690b2a3d4424281f301be051c4229245036e43643e98f21285e1efc0d583ff041e3f820f5c527038a000400389b91c9629343c5886706423f9a003cfe71fd207140008521092e07ac430885d2436001c7f282d31c9629346cb815f02d23b747a8859503e60462169c507089907ae0f58fe9092e1484001862305da365c07482d3064215047258fe509e629343c387d3109a16ec2c885951fd63b74513815d1e4224dc7a841eb9fd2125c29081c5000210c47f2800710c20c846cb8f0902d2113c7a88c8103d6305a190c0030c4603a416981eb0a81001e7f48497038a000c31191e324364e142c885950ad23fac76e8d9702ba29347a880071c950bb668d800285a707147f38001089a3fa4001862301d212c410c422b838a000c311864727fe2fe4465421989e6141c1158540838b000c0e28d74827b0374526813d0f0e3fac3e9892483df3f3c4818fd2838b08c400141ad9fce365c2588fe8828f07cc350859502321f32059ca4d01ba30ba009c2fb01b1000e7f38fe9000618c47a8815d1dba3f9c7f480030c623d440098feb01663f8c2ce848d0b2a051c25b8d97035a139c2df90d9122e3c842ec8fe50c5a12f427985a0828f3fa42ce8fe7000618c46478f5080073f9c001815d1dba14847f48595000600040a381f9038907ae27b8e4a838b071479041479fd23f9c2ce848d21ba04643c081471b46365a0a3c169000702cc7f18fe91fce16742468f51000612dc0af8fed1dba165429083ab03e60bec08c885d1662513437e928d1fa504668c091af090a00440a340039fce3d4407680131fd602cc7f18fe90b3a12346cb8003000e392c526813d02f21e2c10a886703d63f9428f8218800f03b40008083089a13cc2838fe50102147c2a0886110be486c975940b00e6474c0038f7f09a247e48c28fd3130204647f040039b2e3f9c7a880ed00263fac0598fe31fd2167424681b3027a392c0e68f2103e22ce43e9878723a63dfc0018178827b03b401c8a4d0f061e1c90087d3011e34d449b84f308ad000e0d98d9700263fac0598fe31fd23f9c2ce848d08b6000466a81cd03be0bb479081f116721f443e787d50fa6486c8c588672816000c0c885bf21aa13042738c170cd6162c279813d11ee04c41a188a680273fa47f38013036607bc76e815f1b2e0c847a8859105a50c860f784ae85a725d43e984e683df3f9c7f4859d03de0c846cb41ef802606cc7f3859d091a07bc16940139fce3fa42ce80131ea2057476e860d06431234074820121ba3ac495440139fce16740098fe91dba164c312848d016f3ac443985ba802707dc7f380ed0a463fa431280b31fc61674246800102be365c05b88c90a821bf42798c811c9601ec01c8a4d00261e0403682fb06460d047e940b783ee03b443088630876486c3e98a4d00e6474c6fe8e4b06423dfc8fc8fd281673fa47f3859d091a02dc7f586250a46180c7a880b31dba057c6cb93ff0aca1e2c0d988670c8e232a059c5230c4a164c05980ed10a2223443187d50a8219f435046039fce02dc7f585231fd218940ae8edd0b2619fc1008f21098e16fc30181691112365c90d93fe8cff02dc7f58fe91fce057476e887121b21e1c9ff860d82d2365a05bc67f1ea205a433f8f5102ba3b747f38d9727fe1e048d78835016e3c8448b858b0c1919fe21e859d0cfe3b740af84ba8cff3f9c7f4867f0c8e1ac4370c861182d1ac67f38fe923c64e1a33fc1f31fce3fa40d98b390f9e48044998e4b039a2814790467d8366191a337c70b0c6507be076862b03dd191e00084f309f617e62268e4a86e30dc4876459d8b3a3f8c00085f910423f9c531860d8c2e16fc6cb93ff0f0220d42678fe50a664b7497d861e8bf33fac4108fe90b3a3f8c30685f91ea118360b4815d1b2e3b742558593174517e62ce8fe30c4e28aa2cec00100ba17e47f4860d1fd616442ce460d8bf23fa47f38497174615a42ca8edd02ba246c6af45f98b163fa43238d970cde13cc30690d91fce16b47a88001038a17e22d6c521093e305c43091e3243616b4242466f893e116c000936308623f9426b93851c9621140eb8c81039a1f4c7a881b31e4207c4326cb391fcd191e02e800100f118362738fe68b3b2e8c24f859c8c133c240bc41c5838a2f5a289c05d00f1116e7f48fe708b6144c318815d1ea1116e22d86058ab21d0c2d441ad89ce06b486c8f51122e131c790451388b6162c7f48fe7092e15b42db815f109a139c6cb445b9fd23f9c24b845b1746165476e815d1ea218c45d3445b9fd2116c25d856908b63f8c2468fe91fce15b431984bb108a21342db863105a5116e289848d1fd23f9c2b6800108b615f422884b71b2e181472591050899))) (q (ReplayFast.packedGroup 6 0x3fa426280031d42189404880ab02aa071c7a881f7016e03b411187d10faa4714433938b1dba083408780091fc6141c0fe88c9023e021c00080d9027a13aa004c0ed0c4a07dc11187d510ce1f443d487cd010e13140018ea10002128c55388c90012047c009806c82ab02ac0068e4b098a3f9c0488fe90c4a17f40018ea118c2141c2848fe31c6a15c431c89d88157003472584c51fce02447f486250a4606cc63084f30a0e3f8c25180ab0a8221848f18a2c81573f9c7f4800d1c9606cc262809118c2141c7f184a300063a8402484f30c4a148c0be80ab01da03bc7a88fd302c647e476e8fcf1efe164c11d89d50aaa172a048cd9701d2024209ec6ad05f601349ab8035059e08dc4cf8fcf05923ef40f540b78c4e000c750842708623f8c2b884910b2202ba006c0031d4200340aa8f50801b000c750800d1e4206e4008400d898a02dc09e8feb0bb2365c7f4849f0a6603747f3801103664e04869800d1db902de7f48fe7092e3fa40018ea11fce004407181b303723c840b18edd001a05ec7f58625016d05ee2ec853321a500362ca85210002188c05b8feb0bb20b3447a86370c760bec018800d273a43340ff84cb07b63f8205bc595016d05660018ea102ab06ec008413d9b2e0374048cfe91fca000c7508d9700763f9c25886250a4601bc8b587812302047c0488a2d1fc5047e7f285350e023fba048cfe91fce18946cb84b10a46000c750803b00de1e2c433854109e647b42df8d971fd23f9c25880031d4200ec0378781110a189429185910c0102262f7846e802302247e980111b2e06b40cf88bc811300440d6801102b20b3c6cb81a300063a8408f81031e4202140808edd02f63f9c0718041000202cc52684f309ee486c7f28431144e3fac7e78523027a3d44165833f1fde3f841018a068023068c008805f00063a8408f81011dba040c790820d02f63f9c02080010fe63fb403c8163091a3d447f4863101121bfc3848fef1fa6108c18a8fe501220cf2044cfe703460004008805f023e000c75081011dba01e42908fe902c63d44246804102aa0754114401181122d1c7f380e300063a84020808d0f22478c0f78fed0346079c029811f02063c8404281011dba0044000807902c612347a88fe90c622694290848703ea07dc33c8fe113023faa0f7c1e70346000462841e783ce05666cb81ad1179047e0d180031d4201040f7843103fa05646cb80b3149a22f42798783059e453c090811f0ada0d840f3805f04e211c433584c083cf02245a341599fce068c7f481ef03fa000c750804102b213cc10781210f4a1eac049887903ce3fac2c886250b6d079e21880031d42289c9e48cb91e4216fc51491e11ea207ec0f38fe0841f05642798fe70346014c7f481ef0862021c000856d08e2208c25b8fed041e16442ca8feb1dba14cc65c82150d8a192c06c93371fa61c240aa822582c63d42107cfe701c605ec0f781a3086214840ac84f300a615b423884b7041e3fb411286ff0e123fbc7e98315251908967f3852103463fa40fe80e30a8e218443a85ba841f13cc7f480010c6218942d78f511fd60b3451382fb1e42058c20341599fce14840d18fe903de07f407180031d420104000808f04521e443cb91e30f52219c0908541182e15b431285af1ea23fac24482cd02b212dc7f687090cf20c547e9415982b22e8a0f7cfe903463f9c07180031d4201040008fe509ee023c3c887a9024207bc6cb820f091a3c22107c0031d4201047f38fe91fca13dc071808f0f2e219c28f85410b5e31e20f7c4b10165068e7f38fe30346128c7f441a39fce3f8c0018ea11fd224cc3c887a901c615c45538011044905ee7f380e300063a840208fe902f63f8c2518571126608943c8801104fd05ee7f486fd1fce038c0018ea10082022424b8521045213cc27b8fe5010e10c40aa8f5102f63a1c5138b29279232e479085830b7e083c6cb81ef0345083e218805303ce208c23886a5029d05ee7f385211fd2125c37e8feb0c4a45ac2a38d9710ba3ac40b18edc82ab14840018ea10082125c11484f71fca13cc07186311662218c3e98223126e07dc7908a271fd5018628380011902000c94280010a0e3204218805908ee01842f68f1b02a901860008003041e0164283843108ee021c6408a53045605ec0aa83670b4a267c0a9806082f71b4c0018561259e177c1a88c47038e19d40bd422b8002141c5298059086211dc6408d29197104f60018ea1037618ac09e420f8a0e32049428cd882b3336472580e3063a10c429080031d42014c23884f31fd205640b18f5111c24a2460b41598b16021c00180011dba16946de81750a660b3417d800d1aaa07fc7908fe10bb222fc0ac8d3c83fb12340008f09035907be0018ea10372040c3c08783012648040c880031d4206e40fe81fb1fd63f84299890703dd07ae18a831b1fa63f840f4c0eb1911071651692c3154d06ae2c88fe8829311e43de877e82334ffc5fc8eec800f00fca054003800e3f8c7f481c50006188c24881190ada17bc2c0810d02923b742ca93c110e646048d78eb1270a245c7f581e91fc905260018119000e33842b68fe31fd212440e28623000205747958f511e42057c6cb803f01ca01bc3c1878710721f4c276893709e617e208cc1c50006000466a81ab0232392c44b81491dba041c4a293aa8293) (q (ReplayFast.packedGroup 6 0x1e2ca8ed68007209c59a908e80030ecc0038f511fce003c00080e9015d00060048fe500024e14424878b000e3d4400780031d4233140574001801e001c7a88011004e00041038234804f3fa400880071ea2003c0048fe50a4e188c7f38497015e001c7a880091fca000c750803b01d204640378fe30f16219c2a084f309ee25a47254011804e365c0d9858b000e3d447f4849f0b223fac03682310022392c7f3805900c23f8a036cfe90b223fac0138d970b16001c7a882311fd2127c0038f51001e081c036800f0226000c750803b0366001c7a880091fca10b404080111c96020c0e38f211fce040c074806100de3f8c3c084330ede08dc01a406d8366001c7a8861700222a740e38e4a804f001c7a88163001f3b7400780271dba00247f2806d07664e12036c0031d4204040048fe5085a149c0008841108a4bac86c84d1251e245ca008feb1e423f840428981230901860038f51041600247f2852727fe03a43c0878b18ca20d4433814d099e4ae436d85bf25963fba013cedd1fce13cc0018ea1020200247f2842d000e3d44040800109ee13d47258fe300b225a4529895f03663c840fc802701de3f4c1718fe91f9e3dfc2ca90dd04762c32013c1f900063a8408080071ea200247f280270f5e47148c58a0b03220bec2e18feb0416262429b8fef06123f3a013c1f900063a84992800f8b2a3fa2003c001000e07dc7f3815901da18ac725800f1fc601842798c810366088c01387d080c3001c7f3862b01da00247f2852903ee0204030806d0efa1f340c1406180c23b7405280279fce0c740048fe5085a478c7f38091004d02960ac8e4b001e3f8c02c8083000e3f9c31580ed03ee17f40048fe500063a8400087d110c2088c11390c3036606d419180a113723c847e982e3021e3cac2b391fb0bb901860038fe70c5603b40fb8061014a47143e88182814b000c7508101251e001a030c0031d42001c7f3862b01da00247f285290a8a21848e2938b1fd1003e00781591c96001c7f3862b00123f9408c8060801f12340ac8e4b000e3f9c31580ed03ee00247f28001085a02947f18fe90b22009c42291e30fa621840078b38814b00247f2842d000e3f9c31580ed0a5213d42a088610122478c01340918356001e0048fe5000e147c7f3400781223f840528c0f1fd6001c7f7853701223f840fa8fe900123f9404080031d42000444887cd02b2392c04180a7036a3c8410880d9062a3f4c20e82270c623f9a053c1f500123f9404088910f9a1932003c00702b2392a003c3b3000e3f8c0488fe1061e3fa47f381f500123f94040800101da18c47888ae710ce003e0d982191901001e0048fe501023fa40488fe103ea0c3c0038d9700063a8400780a71c96037c27c940522f1029e24680b4801f3fa40488fe1001e02960768fe6801f00247f2808103ea0c3c0038d970856000c7508571009247a48bc87a9107647d422584f309f2392c630935703660b3c553800f0f6a3f3a003c4ab01ca46a400340919fd23fac0048fe500063a840008fe702b203b43188e4b010626047f780911b2e00ec08c84b1281645ac7f187810f161c0c02c87f110ce3f4c10c80a506860b3c7e78f7f04761ed2048cfe91fce00247f280031d4202447f184f5015602b2048cfe91fce00047f581591c96020c4c08fef063a00247f2842d014e3fb425b8090815b13d49bf40a78dfe029c68a409182b20242053d1e310c22cc2049c8c50d3e2012048c0b51c95018605a8d96801b16fc9124009801a392c048804d01263fac7f480031d4200042c88009014613cc2838fe71fc618cca01937e8013024c7f58fe90b22299c04880031d4200247908103001a392c0d981c51fc601842838fe703fa18945d18887096e16fc7f683670cf2253c5ee409181263fac26280911fcd024e0018ea1001a392c7f4809309e6141c7f38fe3014e365c9ff878310724dfa053c093001a392c2838fe31fce13cc7f480031d424dfc41b883b230221849c38c17044a3b72049c53300063a840048f21020600347258fe9000204f47f18093014e02949ab81b3003e365c553855709d21e9405685bf1699024e0018ea1027a3f8c29980091e4200347258fe900020b3c049801f009a015c2748cb91b2e3dfc2df86ad09562ccc7a882cd05f63f3c11d82c90fea486c08a4093827a3f8c29980031d4200247908103001a392c7f48001014606cc55387a5012605547a881dd023e4b542df8191015a07e43d380b682ab000c7508fe900123c8408181f10ac63f9a09ec00d1c9600045298e87275e320408fc3f325bd04569ff8fe6816f3b74057c1631b2d004e00d835d07ca0282004c00d1c96021c001800100123fac29985d90422036400981b311ea4594017801b0062045428a80a3014222fc9ba850b07d6260418988b3114d004e7f38fe9001a392c0048feb0a6617648f78fe300063a840098edd02022a9c3d29181270d004e0048feb001a392c9c09313001a392c0048feb2702071c7a881d30bb22894087853323de3f8c00080871fce3fa4026801309e6142c05788bf0276260470840af8946000c75085710092109c22580ab90761b82009c00d1c9601347f48fe700123fac9c081c71ea218c42ec810f0a6647bc7f184a300063a842b88211010e4d5c9ce92d5084e2484057858b146d00267f3800d1c96) (ReplayFast.packedGroup 6 0x53612983250dca37da09fc4430d32094c9398c3c827b1f9c39390f28037006c69f41198be220b207ec55b196502ee05d85e701fa190208ac37521d9031e9998670817702ec07e863e81771a8c72280c701761b2c08a8aed09fd045652b897a818f391406580c70c41044e342800081fb1b2c35180bb09fe50843f0801881eb1a8c66140bb8d96505c07a8eff017603d432589f321e902ee05d864b05ce1c3c69640f5a68a02ee35180ba81db061c4e940bb88424c3a047ca731b81006e2f58757003603b43669207011e09ac8b880bb190a19ac23c91f90a2d02ee2f58757003603b4366920704d619cc26c86a322fd023e2f587571761006e00d8673011d025614a8bc4811f17ac00d901701da044c00d86cd0bd61d5c6a9920709b2196c0e1401b8eae17ac3669207022a046426d81c3117e512400d808f177e1024074408f8d9a34e200dc0ed00361d5c2f586cd240e01561b18a69153e093c56c401ba132006c0a685eb0d9a045408c8757240e070c26d88bf09b203b49b4813d079a16fc27986b3012a202c1f38c9f06ba00dc22f805d00a601543f0897b1216036c05d80fd011e3a5c74980f51aad03f678e8f171af203d625982a31339023e0818195233e1e4c0478e3b1c5e3524151865e81773a747a78f1f1c9228a405d88e080ab03d438786fb23e228fc02a8ce504ca2e8c0338a4881eb1c3c0b980fd00a90256366871701da025457f8c30812b1b342f5801b0d661d5c08a8119240e070c26d88bf01da4da409e83e7193e117c39583450d9a1c4c2f586b30e2e314c935809504ca2ea204ac68b04ca025202ac15b191618544858ebe8037053436685eb0eae045408c92070386136c45f80ed26d2141c91b813f00aa056438b80f516ea006c0aa415981da1b3408a9369246e202c1f3835d02ab056c30588b70976455209fc1190d9a17ac3ab8115240e070c26d88bf09b203b49b4813d177e4c8c09f405581da1b3408a9369246e04640a685eb0eae481c0e184db117e04f402a80f518623eec4bd849307ce230c1a281730d1648dc28384db117e08d46728e470776120c45b8ba9012b2a2c56292531759015607686cd022a4da491b81190a0e05342f58757240e070c26d88bf289204f438b880b193e025402a83a702e608d467284bb04ca2e8c0338a411ce5053636681150232136407680d3260633aa09ec6cd0bd63ae208fc999122a087c31a41198d9a17ac076811526d2044a08ac6cd0bd6137c35b86e3039230ac35e84e5034a1ccc1ee85dd012a256a089c6cd0a2e4c8c2e340ed8d9a42d2074c3a90749036606a80c501ae032c923897b068102be6eb849909423742053caaf04f2284a052c82102b500ee098803b00da0eec05280a725ce3fd406c8dd302d2057c0578f6719ee3c0450b899b043e049c51080e903522c9c51a8d33260503a679b83b72025036601d806d014a029c9738ff501d240cc06c92e9147903a61dd80a7007601b4074815d19ee288a074c0a707760294973803b06c201b47fa8f6701d239943e18787103e03b467b83c481db0eec973803b1cca316489387e510420b3c9818bf081d347e47dd8fb1059e06244d440d981ce0bfc0ae8c4d1e020a1c79b40af807601b41dd816902be4ba467b8a16814f00ec03683bb01b203b405380af02ba03a2053c06d007603b405380d9014a04c410d8e09077615e40898da105563e148fc81791ca231640db8f2682270eec1c3829f15c636bc1e98d8118b205e2076c0d9077600ec036815f01d333dc58140d9807601b41dd80d91c1605a497640d9814a00ec03680d902d2057c07c804f00f2123409880e91fea3d9c7808293054207cc7d8907123f2314c24990131cca4194839830d00fe037c52840e981f201b420d8f55286a0a847bb84930d0a3de206cc0a5007601b4053841b024e02bc0ae8131083602bc9ca841b015e03ec074829305420a7c6c78d811bde47e424980d91a9d03a620d80af01f60f047fe8da11e4e3b9407482b700fa07ec4189007238a124c41f900881b307ec03e83c106160a7c6f88d731bca149408280e30ef502be7aa829f1b09029e7fa829f1ba502962e4803b8776103c969851500da2bfc86b80ab0076382c0b48127069e239c02d8413014e0eec7058aff1c82029453e84cd124234b444b80af078202de3b58b24815f2c0c4e78b9710b23b82052ce410dee029405683c1173a3ecc5cd40ad964a2c8436d8b2280774b4c1dd840f0fee435c2098a3d200a0eec57f88210ea61d3c35486a30e4e234c524803b14de35dc20a40ab87d221b2053c75310421aa403c801b009e150c0ba40a5814a0c4c94640a5a0120a6482240919042391a036c8af07764b040368c7125a60d842e492e71f624c1432789fd25da02949778dd3132e024491b8169051e0df474580d318a9029601e9013047640cc98282570759024647183bb003a00cc1238d4106fa0fbc0b492e913f901b6960806d05620aac6388fa080db01b411783bb051622bc123809116064bb40b480a48123024415288af20660a2c123822f07760e24778815f014b0df49694091845e3e841598fc9275a3f2c145828d115e00740618fb100f2314420c8881163e3efa036cdbb054a31c46c74061881e44b486b403ba1320eec71040279b9a0a6c81740118a420d62007c59f27790026507825114e9))))) (q (q (q (ReplayFast.packedGroup 6 0xd0419d81dd0776041c08882c38e1a0df2088c3bb00520d0419d88ef0d4e19ac410811082570b541e0812b1c4e3da44e4412ba1320e1c161857882230d0434e90990776056c06088d317d5041e1a088ef0d4e1a740ee90990776057c01d8bc90cd624fa018c135119e3502014c2d5042a041c1dd811100520df40184029820e04441dd802906f60772018c3c1158500a6477834105aa101433580290d4e0cf434e40298776041c64384050cd600a4018812b0a2a0d040b192370696041c087909900ee1a7471485791ce10d2e35388d2868b02ac2074341877648a4935874305aa0f048d2433fa1320eec207858f147e243a19ec68d070e276a16ad09907760b54914830d861a2c9216ac2d506474264582430fa452313a186d0990ed62c0a16dc3ef06750b663a7872b05b619043b282d885b70d2c0b4837c85b32084391896b06ae234a16ad09907762c84410848116250ab666381390e521cac2c18765221508561df83c303f7426458141c18aa633c209fd099027e2be41e181fb155506fe05a82b281332e0c0df8bf505aa02645d2821516c22fbc0fd8ad1170607041568b17068e1aa4530877917f50b5610a82838bde018c92e8752842b2e0c04c8ba5178e08545f7828311610ab65c18099174a3e5442d41fb970607ec3a28099174a0f1c6ca885a83f7298458b813f07962fd413c8001040e31c414592c1051a22bc12383f107de0fa400e802f0186034c58a8a97169e0284712413f87822e0a04cca61027e2fbc5fa9099162e120404c8bd8827f2fd409f8bfb0d460ee42408bd8827f1dac5c14099970602645e38743198e2b4409f81fb17690a0e05d885a842b216c354821504470f2c3a9409990b608545308d0917ea2c5c13c83c101322a5c10fc3ef0796081a10acad114c208545d28445043e2c5c36e8bf51b7e2f6210fca61187a204c44c82ad17e908568b086a917b2152c5478b17019a2fd20e0d099077a2c5a0dfc76d17d904be729862905aa3e5a040c69121d501fe9aa8f6480fb178410a407b928e020448488f900f601fc192807d037e0b6a03ec12f043e25f403e824d049e086c12880b1061e2432058c3cb1e1e1c8a03ec325213204bc03e807b00fe0b6440087c918ba06fc10d80b1192e070448e8cf9123106fe09788010f9201f403d81be8163244c097832500f601fc16c88010f92317484c876b07960a0c05887fd241601fc1ea893b07d2088c4c540b180f602c2141c07b07760f04058c91d124602ec3a980b1123d07061de834700f601fc192824f050504be19e88dc8163262c3458645025d0206058833d00fa020403d897111ba0c344ae8c9111061f2c64b81c11226046c1f783cb0e1a442a186d02b12fa0cf446e80b112e201f4040807b0bde1f644b28553276e172a058c3230162244c699894d132902c6191833f12760fac1b0833d061a02c4317433f867a2374815807d00f625f42f3833f10521f2461681be867f251c03e85a72132249a19eca9b064740ac4be4321a5ce3da218ec6a90c821f8400c430f81761dac488430d8bae46d217cc64b245a1b0c9878197029e3a2443d841685ef0d3c7fb41c99da632da023c1c9235a1d842ac8853220e30640c28aa3039232dc09485592746011c3a192c9058d07262ac910718320724429818515461d843ec41c9830a1d1c02381c905ee11442ac88530e86433c932803485ef49fc7198604842730941f241c98392084c8838c190e8e2bfc6938bf68393084c3a38e6f05ee455c65f81c885ef11842ac8853220e1d1c17b840f027235bc13742f78252114402385591cfe1d0c4a841c99c821872023cc190e8e06142ac87550eb61c9439687310eae1d7464c91ad1e2a011c89891070392113417b41c98eaa1d5c78a80470eb207241098d0285e3061496f42ed852a3ed2173c58900a6290a16fc6271e990b4e96082f0859b3d6443e40a7814e2b6a165c66919ba09aa15bc66b17a50a1e336826a80130a1c0048aca850f094c1434143868e1cfc40c8843072e15240a185a8856725dc17c42ab8f3634ac44a421184224ee2150c3bf05bd0a7e5f28b21179e2eac535854b0b620efc85f429393ea04745e7428f846633e2143c24f152109fe4f7832b139509c62f785f106fd03460688d59054e0a6c749426581823c2212bc70714e108ae1158299053e35aa115cd6705623b6a114c22905323ee2114c6f30001089e9248dc6844b0fbc1318378844709e4103421984f2026210ac64b26e23f34794884e81df1aac3a940e198ee03bc0708d4c842300bc01484551bb9083e1a388d4841b191461e82530d22457a04cc691064a094404c42079dce0002101c11d03fb094c1b6842f087220520fdc5f50fb107c62f98ca88037006c65140b3807202ca0f4c1f503d107be1df85d083d731c478941e7920a3cfa00cc0191d69077684c939683ab4264969410b82160dc20e9c02b1979003e10a800e83931d5c68941c7896e26320e2c4b71e0506de02f8720836b017c70241ad842a056a0d5c7550eae23f49a341a3832a1bbc1cd419f8d4606445a88b430e961c9c3db8e2d049a2ffc58c9251101a20644458a64832b0fac74f41918322426451088ad1421064684c927515f60f0c556418987d60cd417a4183961229c20bdcab514e10566349902c82ab0f2c977402384a60cac16080230fd5) (q (ReplayFast.packedGroup 6 0x329c30b8745081e22ec524859710d238aa03fc6a30da619c41318af702e2032c2fa85e900fd025e369809702fe05c204bc0bb0d464ed408b8a8f07721b4c9cf8671087a044430b840f0ea602bc04b80c708f21304171816f104a3da40be8b451e7216bc4358098818f1a8c9da84530da6031c99890d122fd025e35194170e2a466c37680970332183a057c6a3081e1b4c38d8335015d045e962910482231a8c05d86d3025a05c4088867104c6045a088c6a30da6192c0c4819b05ba0fbc131812502220a7c8be419b8d461c9c3a880bb025a05c40cd4189825a05c435187270ea21cb405d818903370f240cf41898d461b4c1f78111174214348be41718d462bdc0b887270c961d441e580ca82e31a8c3698671276a098c06594170526140c0e5412d8d461b4c096935502e21d641f580cb27be10043258f6482e31a8c09680bb022f339c0cf410f817601844b9819081ab1a8c08780d505a5043e35180bb0da6391430f85370e25032e35186d322fe032c08780bb1c8a235c35186d322fe03544bd410f8d460fac087817107bd043e0878e4117e613fa087c1890d460b549da8f7b021e10cc5e1410f88160d5445486d30d46031c33883eb0eb202ec1a883e5033a045c0878109073e0a8c19b91f10e320bd20c4c6a305aa4ed422986d3018e0fac0c493590c1e309483541898d460b549da93790fce1b4c06381c32662066c0d38aff1902062420a88f30561069e16a93790fce1b4c35180c703864cc4454860f0562069c64d419b8d464ed422986d3033619c216ac73505aa4dd216cc0bb16c204f42fd42d585aa339c72042d58d460b4e369917e8547234c5a5429fa6463202149c6d30c9650645ae8b3f19ad036635180d90cb502ce149829e815f1b2c3518261015e02cc2cb83ed1d3e05c6395874a81671b2c3518261117502be35180b3015e2922059c6a30d964c2405d83b9016617b430b8e2b015e21a2059c6a30eee1b2c98483b9017606cc65487672556469c9818c2307da02bc151861f0c962d5417c817110d213cc0598dd48547399c72682a31a950ac61f58759249e02ec2fd42a580c243f214ccabf155106360fa830103d21f4c0c6427180c209e439e83471982203440c859884c31ef478c8676812712a46a288eb093e292203dc07b0125096e03d8b0c846b01eca15422b80f623fa00ac07b0029088603d88e483bb01ec91841d780f61dea0d8c07b1a1506b603d8934831b01ec4df418380f645e20bbc07b1121058e03d8774827f01ec8a04139817a3c22095c18325c62a241958a088223098c33b41079af60632055c0c5230e36a2048cc7105a501b66768fd70b05018684c83bb0052077477383bb0e1a00a484c828b03ba0fbc3b2909900520eec03085c901220b54120837d027202ac1c48f39150220845a281070c7a05740368641176d041e0ee83ef07e200a484c8110815700a412081dd07de0fc41dd909900c20244055810712fe04460c78896820f07741f782d507822a22055c091201a0a947c6409183ba00a41a0909907764a6c417801d005600cc16d8d4080530eec0ee80292132103c4c981dd005242641dd840f0a2a0fa41a781070e9e1c9c0938e8d21c23aac4f280910bb218e2048c1dd00524264720834114fa024420783bb01561b040b1410783ba00a484c8e41068229f404883bb081e435c28a805b15fe02ac1f4834f0826049c19f8e8d21c23aac3a182350ac205e447885a32702058a048c3bb03ba00a484c840f0a2a0d040b48c4f07d20d3c1dd8515006309dc32040298682085465d83bb01220d0416a83c10e9e1cac1bd8029070e04ac5ce402986820eec048874f0e560dec19d802905aa05dc47788210062514c1568cf70782041c7538a9316d5041e014834105322a0c2ca8ede812300c416a802911de0d041e083bb02d206c4048833b1a3e03ec24983ef026222e43a789450e4e1c8c0eb937102220b943178c7d027e08842648b6880630b541e0821500620ab456140318682041c1dd80ef0682085465d8341020e1a7401482d507820eec018809105b206b45c48b710b6a33da0d6c3bb068200c40838091016a12fc16a83c1172e09e4095403180620cea083c8ef0d4e0b541e08b9300520b5447783bb19ee05d408d868b06820f0410a810715822e54156864516e206b44108b76835b16342d783b117124d145b3410780520b5447783bb19ee05d408d868b078207744a48b97055a09e43228b730256042c0838b790b1a16bc1d88b8b268a2da2095c02906820b541e0833b15120c9c76d83891fa9041e3a1839c814b030447389931a4a4cfa048c02905aa08ac1c58389020d00a61dd809103ba0d0401480ef00630fbc13186d3079e4bbc6e5838080530eec0148341213200c451a80a48217042c1f78d4104b63102085c3ef04c2425a083cd9905623f52018c1dd0776024401485c90e1a426471983bb07de0d04473910b02be04d401881070d92133432893711e523282083c34107761bc40888273086212ea048c1dd055a0d041dd833b020e02440af815d02622f24085837704da04ac077864104e212ea0b1c273022104ae1a08c4e82230b541e08b9a81230eec2e0802902220eec84c80908223041c1dd81dd058609b484c85151c6600a40b1805106e631246138c4b27a61d9462c92370e8619040d6812a820f) (ReplayFast.packedGroup 6 0x39f47b44419837e16142c0875d19d205b420c82990e924f3420dc06b189d10662c0875d0b0a2d842618749279906fe2c281bf0ea62bd4209c16d053106fe15684130b021d943b0805908321c9c256814f216e06fa20cc5850e9e105e0b6814e882733a4208c6a9189d10265588add142a2b844558ac680b301642c2804f0811016602f893100b24932205d0870736379a204c05d029d0f1e04283c6880f478c32e43ff8e6e3a343f190e0826f15744ab81371bfd0f8e19e81a887a70c8c1e943df853219ac0a741a9842e06a205cc0b9042e433a084c323042e04221eec0d322250f0608e83c081db192c076833d0d7d0f6e10b8323077a16042288109821202621e9c61906810d76146895884fb09f41e9435b9b0a0e946c14355993a2f9213ec3a7073a370a04cc34119720262102c2f915ed06569ba835d148a161c29a83eb07c61b249e385ab067a3282009c0130e6a4dc44d88a7c80271b241f5819526ea38640618d270636328449c86bd09ba004a0e4cfab06e6362a0d5c205278d05c66ae838b1d8d055e7308f3303723aca0a9c0c512de1822084c1090c323bd4671412d882206aa05cc02f06b6439c74693c6808f42642ac858b0e860f6c15683df22ae32c41dc8821196e1f1c91a875d064602e4023916108c612dc096918f272239bc2d48e8702a6055c0b293c704fa0cec48581c902e238ec7c18f411f02361c7c284f70b5905c69d98171075d07267d08f7d28724eca05cc3df19620c8c8ab87432412055c05c83551cdd02e61ed83df10421d0c904815719620c8c2ac87c7246a32dc9dc93c702ce02e48ab80c503920f7475f43ed9f3e0dcc6c443e5874a0e6c6a643cf874a0f3a1efc7430ab21c121edc5590e860f6c5cf43dd91d635141b98b5887b701ac1eac5ef189d0f4e829839f1b8d0f3e1cd8d7e878f021c1a043c58a6a00921e1cfdd06b10f062a58576803f171c00f8431286d06a619181a8877f28743488b10877b085c191858283870cf40e14073891a01ca1dbc48d0b710ece24685bc819711f406543b188fe032a1d5c47b01950ea621f80ca874f123c06543a5892e032a1cfc49501950e7624d80ca8737127c0654395894e032a1c5c4a101950e2624e80ca870f1a5406543858d32032a1c0c53f01950dfe24880ca86e712c406543718902032a1b7c5b301950d9e2da80ca86cb1a6c06543598b7e18821abc5bf0ad50d562df861c86a316fc96a434b8b7e13ba0d7c5bf035d02662ef80988683178c04c433f89b2026219ec4df01310cde2718098834b069404c43358baa0262197c4e1013106860d08098864717a404c42f98bce026216fc7570131086e0308364818f1b14063420984360b7a06fc0df04110b462ad82d0854b1cfc152402380c2008a071c0e3115d004624780108577018415d42bf80c20afa160c06105810ae603082b885b70a44a0440e1863e038216cc06123ad0b5630f910d0c390256030809485a701843eb42d18ab22712163d2b7058d085610a842e81d30184921408f80c2023a071c31701d100460718010857b01843bc42b180c23c2a014c029057905fe52a8a2302fe28520a6c189154205345cb42a3943a0ef4507429f89723c8c06542999176032a149c5210a4e37820e9c76d16f102e60b29208813b20641ca40178986074a009c3eb0172021c04e8507006a005c0848012843314ec06540f58d1e032a06cc0f501b1085e2ad809883cb0a2c45793e2831b03ac0c641d3894a032a00bc5f526be005a064c987019106a62ee8098834f3cfc8678384805b00b402f8aef27720dbc137419f8882032a0cec5b10195066e01981d283330f241454197819617bc67c8b6d116d062653c8a1515622b0c10c8adc82ff0d840ea89a30ae615342a5809913c22972053c2990ed6029a0b8c171064a0c9c4e641719356269a0a7c8b70976032a0a4c8b7019504f63b58b7881134d140448640825f3b544528c4e825b011c2ac8ae880471a5c0114125887a110c4e180ca822f14f40654111888a032a05cc653005e0d6c05c8197214d043e9b58c6f11c101be246806e81fb191421740f598161b6c60640d9980a37ec60340d58b1e4a92065cbab019601ac34e40cb9752032c52480611a122d8c582821904f2087c54540cb958a29245d4820d0645031e1f5895500f9022e045881081770cec7cb40b986b64382057c76b16e5025e729812f05a2396203fc0b50f7a4f6a035c6a3012e04f4035807f1252308a04bc07f0d4602ec04b84ff0a6e509204bc07f0d461b2c10b814f16ba2bb4389407f8d462a3c35183b9012e01fc03593031a4e1b2c1308cd10e961d4c39587270796321c0ad80af16ba053c45d819717460cbc73a8064815f01fc03586a30d96332204bc6a30d9601fc03593031a4e469c09e814f16ba45fa03fc6a308f101ae07a86a30da619c428c8ce700d61d5c0f280bb015e025c03f86a30da619c4131810f276a10f41268111018e4b24207814f16ba03548bf896f1ed215e45a28f390b5e02e455e40c781fa335c87484ff08f203642f28b5d15da06a2035c0af012e01fc35186d3276a044405d8ce7018e052403585fb0a062d7406a840f018e02ec8bf896f1176165c7b4406b8da61a8c04b8ce7018e01fc3b3840f00d606aa063c74b05b23dba057c6a316c2052436993df1c8a01fc99880bb0e96))) (q (ReplayFast.packedGroup 6 0x2ac40ea8a15031202fc57b889306d62ada09acadd008e2b3409783708037006c1fa410b8bde2db432040af94aa42645858131159202bc5e8806b02162f32098c3cb0019049e0359004821708345e740a180c204440fe40978cc626f204ac349068e2bca016c0dd00e10036684800c80230a3414580d3005e056a006c00d002201844b9400d802201840068a64802300346279229002200b4018804e8077486c037402d805a103a00fcbe71822302c4018c1480233424093803b003e01ac00892e700c250d404b833b2762098c04a821e812f0044973801f024e04c401d8061021604d413a8ee718e20a34145821f07e2030c00e8a810142025a09ac0610002256414d866b20460e54813410b80c2042a098c06b00c21194353833b0217042c6db412780220ab479c801f00d64b9c030800d1c5a00c423289790d4e0cec5a2810b0b5e0004519905e821709d41038c7105161d8c43b403b803e00ec4d08465044a0b74235810a8077007c035801125ce018419d8a81007636c2085c01f00d600449738061001a38b46e380d584320e045e0401f9042007c0088e7c803f0034208801e810f2c0c1958b24803f00449d48b4525ce01840068e2d003e0ab479c85af20bd007e0a68011805a48a4627800d801a0fdc2e480111a12007c6389229001a4b9ca1a80610002016613c830c80230034684802d104239f2006cd09003e1d4c006802d0062103c02c866b00220dfc1cf8dd280b30034018874f1a1200b4207804f00c21c943a982ad003e01644a281b70291016623785cf002341946e7837320c50036684801f0e9e31c4395887f0ea6188c9148059010e12dc00682f90c8205a4885876305d6146c7c780610002411c008904a801b48a47c78753010e12dc02c86a71a12007c3a78c710e5621fc392862300c200048269047209628ac8278011128a4d142f8839104da3a6429986c7001900460308c611cbe13ec0088279160d021e02c87530d4e48a4684801f0e9e31c4393872501aa021c05280610002023c68f82e506764ec4170909d0d760d42043c74f10421c941568d09003e0be4043826d080a391c1bb805b0ece053c2828476810f0be43208233045a021c684801f0e9e31c4392810b07de4b7c9b2832f0de20b9470140d5814a01649148d09003e1d3c638872b0e4a208403080012092023c51a82e50676172472d936506f6313431b8f3105f101669148d09003e1d3c638872b0e4e20841a2840f1c8229f43ff80590c8205a41a686391ab61b0405280b184e6388a052d2291f1d0166684840f0ffe0fa43a7872b04ed013e6e0839b2099007e00f872307de0f4448d90d7081e48a402c833b0e9e1cac1be80a5009e3e3a052c1690161016619d90d725ce3a6c540806104a23e5c01dc32715a9007e68490d7081e00c441092ef058602c4156813502ba08cc39187630eca0fbc0a78e7d007601640358475003e11ba02ccd0921ae103c018833b009e29c409e8a93033a27fa01dc03b2099013e0308dc11f4e0a9c8104031879602d401883f102aa04c44b588d3014a078a018c03111a601e402782c28063208407b80c5018200c446b835905f21902018c0f701820ab405a802d0c7e00c40af8ce300b23424016840f1ed24b9c79c857900c20d9c65a8f630c56415a02ccd09005a103c716806513ba29640308f5e806303dc31f80b51a1200b4207817518b239f42108e2713d900b61118d09005a0f2c018402d87d20d3c68483cb221e0de4016866900b20fa41a7910b0eb209dc3b3402d87d20d3c88580d504ee0ab43ac83e9079603bc1fe846f069e442c016864102d209f206ac3e9069e0f2c1bc8d09221e01660938e9e805b00b41dd8d0900631dc428a815f02ba344406a402d80b200b40a7834f07d20eec28a896b006100b61dd85151a1200ec1a783e906f20bdc0a988d30182031457f874f00c20eec3a1802d0c3e369c2c88a5c82a701640a74127818628fc469817880b30eec28a8127221e0ab41a783e906f21d6415b866b036e099c0da87270396251436a86ab02a629fc2808716805b01846848a228007011c19185ef005a27ac3a587450e561d4c3b2876107aa01ac02c816f02ce471c74f840f037e000c7b4814d80fe50d203bc76100ee471c8db405980b200b4260407f9d361a449734059805a0f5414c876122060a7a004c26b06762e1c0338a0100123e7471f84d71b1100b601686a907a900b62fa80470eca1d8484c82ad029a0f54035802d0e9e1ca402c807f08e615fc9dc8f3f038e391a016c3d50bea1d840358321029a17dc3b2875d0e92106402c807f005a2a8a20cc57b029e15ec02383230bde27ac0b781d30bfe0dbc59783a7210d0c862f782ad16864264191804707aa01ac5ff8e570642154c52c820d161d0c8658c80cd14c905361569099064617dc2f785f5008e05344f5832108322e14035808a8833011c5bc83230bea17fc1b7841900d60dc45c64419861e421a190c76d06410d8e7e383a51f810c862f783d500d62ff2045ca8516862e244e48a3916ca022c57d430f84320e045b3414d8d160ab42fb9099064617bc2fa80471d7e35840ea8189029a08343228a7b160631fc583414d83aa0d8c4f5865504d60d540a6839b1f8d06fe716806517bd01fe2c08ce9037e1064187807e8323103c0308321032101fe03f814e8843) (q (ReplayFast.packedGroup 6 0x1d141cc81a704de09041da40458ea6042c00686a7008a3ea402a9011059e01147d4810b24523ccc11d804900be00041488227204e12dc946810320a60c4c02584292096058c3fa88cc80bf011408590572452343404c805f030a0fac3a787290e8a038c008904b1dee02962ca8b44813301147d4810b0d4e48a400687610d921b543a786f10e521d1482e828b01b200cc129809900eb102456f405f89aa0242024c0a50215011608586a7245200344c38f3f256e09ac02f8213006a08dc1209011008a01d47c7404582161a9c0068987256e3cfc02f803504820004808823704d6084c1678f33096e414c2148103008a058c3fa88cd2096426420740459e66040c18282cf20ae01140248e611d660b8c0af8169204e3bdc7b080eb0b2a0e34140822120964164297896d20b9040e08281031dee057c7594075859e042c9148f331b8e08a48138a3505c645d4730904b01ba00e4466931900dd017e08590571e6601d402f805700b6371c8298e6102ae3acc06e85568217415c1cd8dc7016a415c1c4905b0736371c1bf905318a6409c5a0810b00d620843a7821118a2514c3a280c3018203147b0808915fe0a3430f815b2096416477b8d9b060214b42c981b08217416c8298c53204e1aac33581c5025501b600183eb0da611a46f9806d003a09740a640d18d564d640f2910519ea11b43358d2e8037006c0098f9b0216019e35581250292320c2f78047032e19044e383df08ce25a40b2816b06b2160c06b8d1f0fc60a345c380d100ce0f941e781b913bd05260238ccf06b20f7c06b8d1f06b902c61b283871825006e61f8283026d004e0a4801b02a60c8c1de801301620fac16f924f0d5605e6209875282ab00cc63140b1824a052400d8153002603bc84c80b081df0e1c1c28c088163049416f8323042e0f1c0a4801b02a60ef4009858102520f4c21888c118e61b5419f833d02aa04a40988581138e19040588ab902d603ba0aac149003604c405f8153077a085c09483d3064616040098c73067a10f408d812502aa04dc3b6935282ab085472b40b1887a046c05881eb02aa05b4784875325fa1aaa0aac08f053102c64a882ee802704c40a983bd02520c8c10b83c7024a04bc09a815502f2004c1ed899f21320c8c10b858108a204bc21e83bd023624c41e382df275a1304354808f1e522544a19408f881e018434587490002023c74d943501fa02fa009c323042e24c41de81290b0211440be83c7026a04bc16f83eb04260694631924f213210540098aff062e0c6c92b80a305de02e42608749016105f61918217078e035c0be83eb184a426474f417d825e085c1ed833707a505e60aa83bd02520c8c10b89310b0205e460e8d1e82f30c8c10b83c7026a0b7c0bc899f02fa1cac87985aa82fb267c26688f10e8a4b049d8824b05c2493a0bcc323042e0f1c228812f07b602646129375034a426469341558646085c2c083bd096e05b43a941538646085c1e3806d02130c8c10b858108b2406449883bd0da601ac12e814d0212267c9d88f29286505361f58aa280370c8c10b83c705be011c0928061003601ac5b0812b06760ef42c089310252116401a814d16da3c240b6810b11ae3c3409b414d96c2011c030814d02c201ac0a98dbb1ad61654721415387360e2c821866b0e92445c5c3414d96c236c41cd90288037052400d81310646085c2c0812f231e0ef402a826b017605340b58c1d024f09ac02a856d02560cec0938e3f1b12037401c806f0f0e2134a1c83b2829b05b405dc12500c248a409580ba80370c8c10b8581077a011c092806102620154135801b16da3c240b686411e8e3eac09b88d70411006e098826b00aa052419182170b0208441de8047024a018400d8c1f15de31cc21a81a907a60d045e181a5107a0a2c0a6864102d607247d4414d824a04dc1ee88d70672019c0e9401b82620c8c16f814d067a006a0a6c13104d6015419181a9029a1b342e38047051e235a00dc8e902a6006c4a9415384d601540a6c12b06760fb40934149842e441209ec17d253a0682093c26b00aa04ac19d8fa0824b02746b040f58d860c7204ec12514d203d45278131142a2a6c04e4125824e28f207ac12501ea3cbc53888ed016a053a092ca3d024a28f447d85f1063a4012092c6cd200903d684c8131087a03d454d817e81eb10f40988a152132288c0ea85f1008e04bc1478c8308ce29741088f09134629a407a82cd14120464517840f25ce04f408d812522b104f60239291077a271c2a48187035e211c4958f370b263b32092c28f025e23ec22a801d00f2065c4098899087a03d49108a6a81eb1a2c14c409d93460d840ea809d027a2954223811d02fe337c3a2871f0e961a2c303409d86c2027452a8447213205fa04ec5ef008e297451e876b14e2049453590990e7a191447d8a3d06c207545118347135a282457b86cf25ce0c7407a8659229a0274449413d8bde011c52e88fb147a4264511876b14e2049453589ad14121b3c18e8370826f313c0358bfd026e0e145324137826e011c8b9413782622d0c71e8c4f00d62ff45e58111026e2994129820313da184c5dc8f57113a205c6609099163104de627806b17fa2f2c088813116862d44532806b17fa2e2c0de8bfe826b04dc41940bf99762d0c0358ad90bde04d4563812515ba01ac56c8ac32132) (ReplayFast.packedGroup 6 0x26cc37a90831ffd0276353800b0e92008496093e1275a4e44457828d1f3e3bbc536903f05f600f4596806f0f0205dc6468531207210dc81e409985a24e42041cf8325823e7a02fc14900be04c4354803b014d01ce19d826b1f3d017e0a4800b052a017c1dd86a906da204c44c8c1300e60a5442a40738d4e1aa40058c0704f20f2458d405f8776017c3b587a3172d017e35380578ed62e4a01bc0370536015a01bc0e7005a002c01b856d16c2017c1ba93e104d63ff41678fd105fa020c03987870f12213440483b30eda0cb2041cb6100164f840108069056a40043a482d12799017e01b80e7005a014401d805f00e3002c0b087490ada00849c88f831ffa3b8c01e85950089017e03482d080770f240054037805a00dc01d8131005e4cec54d8069183a313a01dc02d006e017401d80e7063e00840058057056a0a9c7e18f830e920a248d0890105163f147d78f890a1e0e0c1d081071db203fc0ff81d680af0524028c069098100ee034814f005a01440058375063e008401d803f2002079c02b806b04ad015e02d837504d64adc23b9195028100fe1ba803e80a3002c1ba8021056a00dc01d9001007f1d2491e86a7279a090c02f89e680774f8433284530482016c63881070e8a4b9201bc069029d00b607180990d4e052c01680371aba054c5b7826e806f00b40a580e301321a9c0288150805b00dc76080dd1d5a052c0a380e301321a9c0058ec30e92020c633802f0066433c0cd8ea9005a357425b816f029a3aec7478ec5145a03ac0fb852d080d00b60a582411d4600cc00e80371d8203747568147059e038c04c86a70d52020c14d8a7100763aec23b84f30a0e001470086b9254600b201bc0dd1d5a052c04e8d5d006e0904751829b024900ee14d80e7007e04ec038403781c60264353814b013a35740a992b7130e037475680e7098a051c167800b0e92319c13782af006e015c75d800528621ae401d879082a7037475681471a12066c092828b05363a8a04ec14b01c602643538051013a0546098826e813b038c04c8527013a47d406e8ead029608bc75182ff028e0b3c35482371d520b243da86ad0de23b2204ec0dd1d5a052c1178ea305fe002c0b78e8f01d6060c0f9809c829b512459483350d920d5c17881850a120aca09dc2ff0f12202449740dd8296038c04c90c91d46051c17086a70d52002c9d88ec902623cfc06e8d5d251a0144189813b07921a14a1a8eb681bb052c0a382e3000a038c70080dd00de038c04c86a7029604c479f86a927623b248648ea3028e3aa411e82e3000a347c16787810f061fc490089af0f6a1ae43568ad31d81052e0988e97029a052c75680e301321aa40a882531975054607180990d524ec476481470d4e302406c86c928221a14751414d824a3a5c071809900163b0c15382911aba3a8c25b8ebb1d520bf40b781671d1e0f2473b80eb275a07cc2ca81511d91052e071809902931aa47c7414781c60264354833b02563ab209fc6971811026604c80e300163b0c2ca87e91ced02760b38e768133049404c8ec7027e3ab4071916100d6002c1e48be525820efc13c8ea281333b1c04e813f1d5a02640a386910205051e1dc8be10d26040a09fc29d056a0aa47518d5d045e3a5a04ec3af0772027452c410387722f92041c0e3008e2d8400183bd0b061ca487980831d8e018c4f58ec502062f8c5f4869714b9040e2ff812517fa1a5c60140838006160c761800b0792020c2ca85911cee003c762408398ce038c09780030b061ca439987370b12118c081800500160f240418ead096e35748798ec3008e15b41db884d0f0e28041d6861b1d2d020e04192c106861ce2081c1031d1e038c0018589096e357406e80391d8615b4005816500de39dc3c38595109a0eda081c0e30006162425b8d5d01ba00e42c18ec30ada002c0378787109a0ecc1db86270b2a3b1473b83c9001d038e00580e31d8e3b0c081839b1aba514c05a8c5102ce3a3c00280c1018a39dc2ca813f008e000c1de858319f207b42af8a1b278e3b147418627028d04fe00580e31d8e3b0c1cd8d5d0206059c73b94531d1e07cc62880db016a00141e48c531d5a00c40858ea305fe044c74b829105ae08e41d88425027d044e3358a988217063c62841039d860dfc75d409980d60262071c3891d85026607184c10131038e04c8ec704d2002c946868306760c541898ea326623b2475b867b0972306c1e48353286902660b882610da60cea030c1f9122e04148f9405f8cd6348c851826a80973d4c6c1829b1eb5012603090990545002e005800d03a9002e08587530d4e012c0058fa9001a012402a805f20ba038c1298c09181a2e4c06c832b0131038e02f905d001a042c3a986a700163ea402a804900962b745708ac30db60cac56f8099a04e1b24a08811280bf0124025800b1f5200349d8805f204e094c96d405f8092042c3a986a70096002c7d486f12762409c14881db00021b2414493ad04920a12025d2290215002e08592291042002a022c06f1a760eda005c0450016246c688400b8216369482d86a7009631c40008ef7001a09ac0229057073209bc122800b20b2356c2ca805f010b072c378400ba022000477b82cf0402164c02f86f10d5a1b244d7800b0fea0c6c8e28d9b0295017e5f2905d26e202b413c817a809701140428d0d001a)))) (q (q (ReplayFast.packedGroup 6 0x4abc335878d09e6258c7a540a780ba03e4078802f0092009400e83f727c602240188141013a0e941d380db014e042c04cc0e51cf2387404c8ef081cb03947ed8ea501323942072c38f061607d41d38521014e08ac0ee8235022645241b88e7305b63aba065c3a51eba3a447688f550a420c040ff8101071e075a056c05d01e2012406d823701c602b47b88ecf1ea638dc06e8b2d02020c2c02081ad0756096a056c05d01e203e40568e4f1cda397470d838f083a2dcc1b38afa815b038c00e8049037602b406e83d70196063206ec19d179502b602081bb03ea017407c8237015a13cc95780d52802040412d91c507521f440f4903481ab3c1c1bf8f04815b07d408789831e0e3bbc1b3841d16e502ae73e80968077025c79c803b014e0d9c0ce8e2d168a2a6c25a80710af1029e83b8ebd206e3db473580998a4206ec0c64097812e41a41d39064812f0e941bf9062804b017404c8167013a1d24017808902da0304061840d01e2012406280330df21aac04b93450c822a6c95793dd05f201c4012857916ba029c1d280e313a2418a053c6af13f1025e06180c501821034805861f012d026602e801d011203c4055803100920314060802f1042056c0ba81411536187c04c409d8112012414f92af268a313a04cc0c322520b1404bc421007d022600180490c82313a038c8eb074a2d6202fc07106fe0e7c6dd405da13201740358c4f009233e40249345255e053a02ec04900ba02240a7405d81820174062861f005e056c024817302360084028805f0c5604da047cb450af219041ac804f196a0dbc71640719b6a0e6c81b405f873a0d6a02ec0471cf6053a025c0d5026d012607b829901ee0124119814f083639ea024c0f7029e0124335821d046601ac02380f7029e031406192dd00a2012c0d48ddf24ad0146205839d074a37b2025c04f1c85012607b814f01e602ac07d80c5018600cc017801d0d5611cc3668401199a1c5c37d833d00922d24394874f0792012a027c5ff026d012e35580f7029e00cc00e8473005e03cc0558401199a030c06280fb0d9a1c5c37d833d00922d24394874f0776030402383591f3604c4001868b15fe0a340b291fb049a09ac57b8e7d0262053c21e80651cae2d0c3408b2a80930304062804706b204c407b814f087a03ec061811b02ba05ac0ec874f278e1cac3a2841507ce0a3404792e700ca013c0248b78805b00b41d28b86806f3e6c627402d84aa0e6c0914021801600b4010816d026205ac01b9345153633e43e2814e806f00dc627403f881e06fa01ec003078e00d4612810907e900de035803d087a04c401f8b430042002c016816d05321a2c01b83bb17fe03f45fe403f8096315c01f802106de011c0e9403f80160084016816d05321d2401b83c902621ec46f2805120ee00fc2be805b1f7e0a9c14a903b06223ff202dc66b058d012e010800b005a05b414c8037079204c42b683671bca053c01fc1131f7e0a9c14a903b25823ff201bc02d001604c4010816d0f6200fc025803705321d2401e8c35012e383201bc02d001605ac649803680972a6c5328a9b005a002c01b816b02da1ec40258de51ee201743b381df039e016a02ec00b02d63dc40f081d100b739b479e876d0a71012e010803f06ce315a01fc00b005a05ac00186411ac100de092800b005a00840b687b107920a643a4803f0096014401b404b82da0a2c480824919fe053a01bc00b02da0a6401f813105961d240b583c90f6200dc02e86670e820d7c23787110d9e026c12a804b023e0e6c6c64051801600b40b6843d029d00fe36686d10d5500f60058417005900ee79c81111d3500de6ed82ed1ff500860928021005a00ec01b805100b635c401e803f1b05016e0b0800a807f367c023856d1bca16541db8be510e609e48d7942e807b05ac0054037826200b4005816d00be00ec016802100e2367c3ac83cd006e002c01e8db90522363402d8c7b1e7e4adc4c3826b007e43b410982371bb606cc0e68dad15ae3532038c4c100421aa468f85ab1bd60cec51a803b1b3e017c016800b079205846938d711ba229141c780ac80bf00ec0168021001601446cf83c902c235c42078dd1071e017c260840f1ba21aa468f85ab286a1a146f5405f807a36e4354808680a30144016403b805a002c0b6802d004200dc00593e10f62363402f80711b720aa46f4874900760262041cd4705dd017e02f80718326002a02fc03700164f846c68db9055237a4354812b00be04c400582ef033200cc6d68db902d64eac1e4816115364f9c0d983f311be07340f093ad03ca103c1468d7105e635fc6f58dd101a6035c2758105131e0b54295405f805e0662028c16d001500de3538036807b37a46cf829d1b7100de8de800a8043014401b802d0016017c1e481310d4e1aa40058749004205840b5809d1fb23ff47718f53067603940f980a7058e01c4041803d00de1e043c191af2402037407f859511690376072802100d203749d581df03c20ba43b340dd859e393c04681b32676053a053cfd906760b3c07280210016043405382e505c60b843b38e4f000600e408a806f036634c2053c7371fb20cec16780e51a3e28d4041803d00de1e0490d87f11fa2029c11d8a5b18d20f3420192990dea0c2480140a79fe61cdc1678fd126ea08ec1839153119a0b2479286ad0666) (q (ReplayFast.packedGroup 6 0x1660b7800080a71d24000404d80820db201fc041072500f60208396807305ac000400f9aca2aec46c400780020cec0018007001e16240b6812b00bd003e000800700a6000c1e4800f1dd633e40b580590779003e000803908da116402986630cce04c44e0821d000e1d24001800f05be0ef410b8767025204cc01e8cfe801f000402983c9000e013402389eb001e0344207803f02ce00ca007c001009a04c40078053138200e410e83c90ed6022a02cc0671f3500e6098805500a604c44e0812b000e04c419d8fa1074a01ca003c053000e00260008003096e3d0a003c0010ada0134007800914060cec0988b6104d624547d083b3109a1e1c6c4812f00060f240398ff109ce01bc2c88039000e38fc88280a8801300040978b61001e000c02383c90262320c2cd89c70c8218e4423816b077a4a441ac8b2901ae0a340048f2e80a70004001813100a62d8402c80631bea05ac0b6812680b30004029804d001e280c0988b61122a15b419d826b1f420ecc43a87d1025e1304039935702de05b40b38e3f1e8a3a5476b81bb1565014e000800300a649740314053826e01363b4800e8063000400185830abe16241de8047079234440d587e304ca05ca007c00f1906313a007cb9d00020f245928fb7006229c409880bf049e424c40989fb0916033c5e0812f001e2dfc077400f94e2424c40987ed0062093c8488c12800f3e8c7d0800f000d00c6192803080931a9c5be404187760002018c32914e100a61f583c30409006e0158f09012d00360018582801703c40268a9b0145000600d9229001600340ea812512364b040008059004f00ec5cb401b904200340ea80491a1e002c01487531236023c960833b27621aac0f8836915ba006c059400b801a07540928027172e0104005806b18260cac0249028801701043a9868b001a009c56e8b9703aa04943558c090e9e1cac3a28b2127e6304402983251542068c20794350062002a029c0410ea61d3c0138c09024a1a2c0068add0e8a2c8461e88130fda094c0ea902907360b02020c027172e48a401dc76b1825009e3a980410d4e0174092800d03aa00ec0008279004e01a404e402780821a9c038805d024a00340ea803b000209e402980d301862564013824d06361bc4627800d03aa246c8998b2515622c740ca809517a9010601d805301860104092405d824a00ec02980c324520106024805c8077014c061800d03aa049418c804100d648a43a787450d6a0a2c6388aef003a01e401d82b08083014c18b8319001a075448d807b205e021c35588210081021e00681d5204240a414582470d4e01c441093750022297c5a2407b80a60c5c48d828b048e31c418c800d03aa0494095899f26ea2084008807b0d4e002c04390511dfa0294830408781b21c0c5708b9d0b8a2d7a03dc01d0186049403c80490561014e029800d03aa04940008279013201ec3a88745164a021c0ac407b824a00340ea800104f201ec04c806901121a9c04ec91b164a2ac458e802316050226092800d03aa000413c8088813348a4044c8210e9e1d141b88b1280f700340ea81251b6e2564705807b013248a40444099801a1bc400583a516de1a9c1378071048a1b24709407b824a00340ea802780021a140134071801a09ac02a80ba80a7246c1464049874a002a014c00d189e1bf403592290ea61d3c3a2808f205201c49d6800b0a4201241d3905518a2014ca29802515fe09bc7b1904d005201ea047d2290016012478c83a720a901c6627922900e20226024800a80e31d4c914806b001a02d400587170d9e1b341658e631f56245410c8a8c80bb382c46980288083466c353837100822fa2028c13706ce2f42024c3a5073a3722021c003008e3a12020c6db17cd00ee1bf839b1b8500ce0158051009e2d12018c3a5209900ae01883a5005500c66e8839b20d100ae1ce8dd2804b00cc017802b003a030c06080c501b6012402e803101f203c4012806b083e426457f828d008205b40b380431eea00ec04b8c251f2202b406583a50131010e02e801d004a0314020816702da426457f803300d603c402480c1005e00ac0238f8719f20ef40f6861f278e01c464f857900ca3da44ee4041804a031402e80f9018642641468aff00d603c40188049018200bc410874f0e521cac393804100061bac67c85810c3e2bbc36687170df6092c1f1826b278e2bdc0478191084200047af93b2808301740128049005e030484c882102b605d457f803300d63dd407580aa804b426404e808900ba03e402482370066029c07b80251ee23d6c1bf8f6b1eea4abc335810b0caa13cc7a480431ea5009602e8089004a03ac05380e301ee010400e80c1009203cc1e68237037603541eb8795203d035607b805d0112009407580a701c606ec020801d013a030402480f3005e00cc0158c251f22037407280d503e604049b580df0f5e0d9c5ad40e5806600740158c25005e039207bc05d014e03c40128089005e00cc00e802b184a39b404e837f01ca39a2053c0c100ba029c079c02f02b61d0c0b3874e81d700bc02e801d0062050457f93e2814f029c0758aff012d03ae017805d004a00cc00e802b184a027404480e59eea19ac623810b0495010e1488042814f029c1d2809d0112017407880f90092036c0198f5d1da238e41d38521060207fc7b681771eea) (ReplayFast.packedGroup 6 0x9ac02a8fa50036005c01381ef027d00760008e550772003c0068125004e015c092800d001e0ee4013801d22660d1c129869727e6007a013cbe9182630342a580cc803b00041dc800f001a0d1c09280af003a01c408e88131132009c0168be918261a1c606402d868e015c3b582bd172d009e38e854b17c6250c5f4401d93e227ec15e89f4801f00040068125001e1b4c62783b90e9633443928727049a07c49da80af087a01cc40988150fda21bc00e8027005a09e415d832b16f20f044e7402d97ca0f044fa401d902a21bc00e876b004f2fa41e089fa803b2e743498b96802f00045e88693179d003e627801d025600341a381250036093c16c88130fda009c00780690571003e092801d0036093c007801680372a943498aa0801f049484c8131001a1d2c39d872b06760d1c039880d1032009c01f800f0ec60a1c14b87db00360022007c00d00e6203440c81310e961cec1a38725003a0494058800f004e00fc0168bbd0d262f02016c00d00e6204c245812b024a42647db801b019e00247c589fa804f049413c8026803b0494006801100371dac7db81ef172d00465ce8c130bb62a92007c0490cae1174399872704b2005a006d0990619002696b8b9c800f0e140504003815e0006001800100ba0032000c0010982000414c4003a58a000600180010012017400d81390b1100060018033213204c4029800f0eb2011c008812f21e6001c06483eb026a007401781550a86000405c802c800304cc67a800102e500b684c8aff0b9a020a008c003006642640988053001e1d64023804315ee09ac01c80110062085c2c0804511ae0f7419c8d61272200b2022c00f0352070c6394031826209ac4f5805506c6013c1aa8be316f242640928b13159e2a52008c043001e00e404d8131000600cc57b826b2132011c1de8589006227ac02a8363009e01140b9883d00220304845809313bd011684c8a3f051a43d40168a5c8073010c641800f008e33e401c822d077a4a44018873721c21d8c02283fb06b23e6a022d0991a4e0f9a021c0030d5600ce007875900d6001c654806c80571da457d4025861e2d9408b8b888037000c02e82e70b12009478440139d022e4a007d0990026003c00d8623081e011c02c803900060ef42c480010086074a009c01b0c46004c20d8e9a802704c455e80950caa003c0988abd008e2d14a1a873d007201fc97383bd04a60702007c01b0c46011c00789eb0025003e007800316c2006c207802b042e0ef42c0811b087a3da474d943502622af403f80648057003c5b0801b081e011c7b48b451d3650d42a981310e7a2af403f92e704a60254678400f8006003c3a5872902f2160a007c01b0c46003c2078047005627ac7b4402b881e0ef402e802a801f004c00d8047168a0114001862313d617fc00780331e1202f401282e68067006c023862313d6103c019400f8036011c5a2836f1a6e014c098805f00ba15f46f6805b25ce05147e38311054e003a022c0030036188c20780470b02162410b805d13d63da45a2836f0bfe37b483e8395210d006e00d8e2d008a33e2032c09725cd011600d8e2d0bde01140238e7d0037103c032806719f2011c00d8bde80cb011c00d806519f22f7a032c003008b000401c8588808727ac0278dd5073641ba00dc40f008a010c1198059003600040a74043808a103c02180650002019e02c802a80cb000c0238581042e27ac0324045881e33e46278045000604dc87987290b06017c0324045989e103c02389eb11ae085c19183bd0b0200dc289802a806f1aa48e74035827a0f82002c3a300e50006228812f00720ef400185830e5243cc00384630abe04c423080c9006a02144cf8237059e000402c90990a92011c2b6843d00de1d2c3458075081e00dc2fe820b13d60d6419986230462035c28e8d1f12d20a34177824d00ce02347c78ef3000a01146d9408d95263e3c002c00506060bfc7fc400581c23bcc1d9887302ee0234330894b03f206040c580051ad9023613f80d903023cea01bc0030b061ca48798036808b31dc700804480eb000c2c187290ec643cc1ff8643189d01be228812f00720ef400185830e5243cc00384630abe04c423080c9006a02144cf834b0002426439b87330e5e1524023856d087a028c046876707d60fcc3a5840f12d206bc34582ef18ee3804126806f0f0e213403384d3008a0ecc032862313d5019ea1a8e9b168a4b9c03a873d19e2019c0668af10ed62b8a051c0032582097c39c408d825e00e400185830e5243cc003872f011a4fd44b4408d88a204bc01c83bd0006160c39490f3000e118c2af813108c2032401a8085133e0d2c11b82cf0002016484c804705ea0fac1f9840f272a31ac14980a5011a36ec07080a2811b103c046859501c22d146d940a59ad235b46b18d431a420cc46a8408d8b2a0232051cde31b0236bc36b87dc811b103c5a28d551af9021600180390b06114439490f3000e1ccc1de812f078a0212002cc771c0201bc3c087830fe248048a7808d000a04840808e151c2e0c1494c4041808203b204ec041059902660208188812f010407e408f808233ca045c04102850226020820e810f0104842407b808248e203cc0410ae501ce0208cc080e30104278406780821a0200ac0410029018e02093a080030594000405f82c2000202ec16d0001))) (q (ReplayFast.packedGroup 5 0x24415581f1004a00847fe85711ff619ac0e3839b1b3d004e000801500d60494006868b00221b4c007801304f21cfc0048b730016273c3fc8b9d00e20b4c40988151736215c451886f018e005c59b86d900820f645b484c5033e045c27e4015801200145c9401383f6002600a8009002601ac5a94015800200440929099002601ac369800f07e6027c048801504f20aac0f8876b009601447fe401986ce3ff200ac76b002642640358b248027004c0048005153627c2009c0051cad002600a800b024a004484c80130ed62c9400086d3001a014c0d980af023a1cfc13c80710112203400483eb00fa30543248843011637e200bc6890e3a15d41bf8576802700540028012802b0004057800b023a0494008800500d6426458e83470e7e09e40388089101a20541fc8e9b21ee2064437803d002a2ff408c8205177621949a7819f0c9243cc13d8c0a802b00040578071102a1f24035811d011e317c5f1806122c20d9c0434011824a0054005801700324264008801b136e07bc4e6401b8032005c006868b0016176c0088015213226ea008c0010016006412780af023a013440987ed2132005c006868b00220c9484880b68023002c00c9099002e004458140199f6e005e002806b153e001400a806b0016426400b86a900322c74192824f00d6424c40989f109161db40678bfd18ea2eea00cc001002e458435480152132002c127800500d602bc57e894113962de408e854b011e09c403c8b850c9210f45c784c300ee03d200bd099000a002c1c3806b1726176c58e4015a13200547db8125001600541868011801a1a2c0f78010802b0494002800b00d62a7c5c98055163a275c13c85d3101a1a2c87b881907721d2c54d82a517c61cac5fe83f7006a3a6a002c0032132002c00a811d000a26ec0028b030eda2a6c58c401580160494040800b024a094c44e88170099001600581250c8a1a441298005019a152c2a7855104f2094c348873f068e1914224856f054203a403d880d0fd6206c45082bb054a018c01e80151056039c8e281ff047e14bc503400b824a32b4005806b15c1002e56c8cbb2132006400b86cf00162b741c28ab104f2006c449889d111e1fbc4158967057d006e0008add0c8a002c5648111070a196200cc00115ba19140058ac902220e1432c800115ba002c84c8ab1002e2b240888ac31126226c40c886f15d62adc1cd8af7186e0be45a14017a1320262005c00b1f2a0262005c6a922c21b3c5a18f950e96442463a80190e562a6c260880b0a6e00dc02c800b0052190455e8d911c4e26d2007c06b0d4e00360988cbb189e003c006812502620ee400e833b0256) (q (ReplayFast.packedGroup 3 0x4c4004800f007500460038f8f1812008c609400f983a000a006c131001100160988004800f003c001c131000a000c0358c13000a1dac5cb4003800a0004001800b0012001484c8c0916420494088834716f6094c1c2821b10260274608889915421d547ab893d1779000e005800d0006001c00289f4800300045e74007823a001c092400d800a3022004cb97000b00240028b930002004400983f300122dcc092806b001e1b4c04f800d213202445808279055607c401280191711003684c80110026027c007800d025a32a2006c12500120044009800d0be600aa006c00100d6003404f86d3001e0fcc5b9838304f2) (ReplayFast.packedGroup 1 0x13100120014003800d001e000c0008c0917fe04c400580110d523e540818c751642152c5de844700f22a6c4fa400d8eda0032007c069000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41627 : (runProg 6 (evenMask 217) (s41627,get4 s41627 0) p41627).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1.H1 := by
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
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
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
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
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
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
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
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
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2846 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2886 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2895 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2896 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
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
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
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
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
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
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h35 h63 h64 h76 h84 h85 h96 h99 h104 h108 h115 h124 h127
  have u35 := posOk (f:=f) (i:=35) ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mpr h35)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u57 := Z2931
  have u121 := Z2932
  have u60 := (R u124 Z3071 124)
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u128 := (R u64 Z3264 64)
  have u3 := (R u35 (R u7 (R u1 Z101 1) 7) 35)
  have u122 := (R u126 (R u124 (R u121 Z2992 121) 124) 126)
  have good : Claims4 f s41627 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3533,(R Z7625 u104 104),(R u1 Z4 1)⟩,⟨(R u7 Z723 7),(R Z5064 u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1574,(R (R Z5849 u63 63) u127 127),Z1574,Z1574⟩,⟨(R Z2422 u63 63),Z6891,(R Z2422 u63 63),(R Z2422 u63 63)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3739,(R Z7834 u104 104),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z942 u3 3),(R (R Z5234 u63 63) u127 127),(R Z942 u3 3),(R Z942 u3 3)⟩,⟨(R u35 Z1773 35),Z6212,(R u35 Z1773 35),(R u35 Z1773 35)⟩,⟨(R u35 Z2629 35),Z7060,(R u35 Z2629 35),(R u35 Z2629 35)⟩⟩,⟨⟨(R u1 Z389 1),Z4227,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u7 Z1137 7),(R Z5440 u96 96),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z6516 u104 104),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u64 Z2886 64),(R Z7261 u108 108),(R u64 Z2886 64),(R u64 Z2886 64)⟩⟩,⟨⟨Z603,Z4682,Z603,Z603⟩,⟨(R Z1340 u122 122),(R Z5629 u96 96),(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨(R (R Z2183 u108 108) u122 122),(R Z6775 u108 108),(R (R Z2183 u108 108) u122 122),(R (R Z2183 u108 108) u122 122)⟩,⟨Z3351,Z7495,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3589,Z7688,(R u65 Z24 65)⟩,⟨(R Z779 u12 12),(R Z5095 u84 84),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u64 Z1616 64),Z5976,(R u64 Z1616 64),(R u64 Z1616 64)⟩,⟨(R Z2453 u127 127),Z6919,(R Z2453 u127 127),(R Z2453 u127 127)⟩⟩,⟨⟨Z294,Z3786,Z294,Z294⟩,⟨Z979,(R (R (R Z5306 u63 63) u115 115) u127 127),Z979,Z979⟩,⟨(R u35 Z1828 35),(R Z6280 u108 108),(R u35 Z1828 35),(R u35 Z1828 35)⟩,⟨(R Z2691 u60 60),Z7097,(R Z2691 u60 60),(R Z2691 u60 60)⟩⟩,⟨⟨(R Z462 u12 12),Z4358,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1187,(R (R (R Z5502 u63 63) u115 115) u127 127),Z1187,Z1187⟩,⟨(R u35 (R u7 Z1984 7) 35),(R Z6612 u104 104),(R u35 (R u7 Z1984 7) 35),(R u35 (R u7 Z1984 7) 35)⟩,⟨(R u57 Z2947 57),Z7322,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z635,(R Z4915 u84 84),Z635,Z635⟩,⟨Z1375,Z5674,Z1375,Z1375⟩,⟨Z2234,(R Z6814 u108 108),Z2234,Z2234⟩,⟨Z3388,(R Z7518 u108 108),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3644,(R Z7727 u108 108),(R u1 Z40 1)⟩,⟨(R u65 Z840 65),(R Z5128 u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1723,Z6044,Z1723,Z1723⟩,⟨(R (R (R Z2506 u104 104) u108 108) u128 128),Z6949,(R (R (R Z2506 u104 104) u108 108) u128 128),(R (R (R Z2506 u104 104) u108 108) u128 128)⟩⟩,⟨⟨(R u71 Z320 71),Z3833,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z996,(R Z5349 u96 96),Z996,Z996⟩,⟨(R (R (R Z1869 u99 99) u104 104) u108 108),Z6352,(R (R (R Z1869 u99 99) u104 104) u108 108),(R (R (R Z1869 u99 99) u104 104) u108 108)⟩,⟨(R Z2771 u85 85),(R Z7158 u104 104),(R Z2771 u85 85),(R Z2771 u85 85)⟩⟩,⟨⟨Z491,(R Z4448 u96 96),Z491,Z491⟩,⟨(R (R Z1233 u84 84) u96 96),(R (R Z5550 u63 63) u127 127),(R (R Z1233 u84 84) u96 96),(R (R Z1233 u84 84) u96 96)⟩,⟨Z2052,Z6713,Z2052,Z2052⟩,⟨(R u57 Z3034 57),Z7398,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4971,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1399,(R (R Z5751 u63 63) u127 127),Z1399,Z1399⟩,⟨Z2308,Z6839,Z2308,Z2308⟩,⟨Z3449,(R Z7558 u104 104),Z3449,Z3449⟩⟩⟩,⟨⟨⟨Z87,Z3691,(R Z7765 u108 108),Z87⟩,⟨Z907,(R (R (R Z5171 u63 63) u84 84) u127 127),Z907,Z907⟩,⟨Z1752,Z6128,Z1752,Z1752⟩,⟨(R (R Z2586 u54 54) u58 58),(R Z6996 u104 104),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4123 u84 84),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1113,(R (R Z5416 u63 63) u127 127),Z1113,Z1113⟩,⟨Z1908,Z6440,Z1908,Z1908⟩,⟨Z2837,Z7221,Z2837,Z2837⟩⟩,⟨⟨(R u76 Z575 76),(R Z4602 u115 115),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1288,(R Z5591 u96 96),Z1288,Z1288⟩,⟨(R u121 Z2121 121),Z6746,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u126 Z3207 126),(R Z7448 u104 104),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z696,Z5029,Z696,Z696⟩,⟨Z1496,Z5804,Z1496,Z1496⟩,⟨Z2345,(R Z6869 u104 104),Z2345,Z2345⟩,⟨Z3500,Z7588,Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3550,(R Z7629 u108 108),(R u1 Z12 1)⟩,⟨(R u71 Z739 71),(R (R (R Z5072 u63 63) u84 84) u127 127),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1590,(R (R (R Z5856 u63 63) u115 115) u127 127),Z1590,Z1590⟩,⟨(R Z2427 u63 63),(R Z6896 u104 104),(R Z2427 u63 63),(R Z2427 u63 63)⟩⟩,⟨⟨Z247,Z3753,(R (R Z7844 u104 104) u108 108),Z247⟩,⟨(R (R Z966 u84 84) u115 115),(R (R (R Z5246 u63 63) u96 96) u127 127),(R (R Z966 u84 84) u115 115),(R (R Z966 u84 84) u115 115)⟩,⟨(R u35 (R Z1790 u3 3) 35),Z6228,(R u35 (R Z1790 u3 3) 35),(R u35 (R Z1790 u3 3) 35)⟩,⟨Z2635,Z7069,Z2635,Z2635⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4251 u63 63) u127 127),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u7 Z1145 7),Z5466,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1959,Z6536,Z1959,Z1959⟩,⟨Z2897,Z7293,Z2897,Z2897⟩⟩,⟨⟨Z612,(R Z4698 u115 115),Z612,Z612⟩,⟨Z1347,(R Z5635 u96 96),Z1347,Z1347⟩,⟨(R (R Z2188 u108 108) u122 122),Z6795,(R (R Z2188 u108 108) u122 122),(R (R Z2188 u108 108) u122 122)⟩,⟨Z3357,(R Z7501 u85 85),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3595,(R Z7693 u108 108),(R u65 Z28 65)⟩,⟨(R Z784 u12 12),(R Z5107 u84 84),(R Z784 u12 12),(R Z784 u12 12)⟩,⟨(R u35 (R u1 Z1663 1) 35),Z5992,(R u35 (R u1 Z1663 1) 35),(R u35 (R u1 Z1663 1) 35)⟩,⟨(R u64 Z2462 64),Z6924,(R u64 Z2462 64),(R u64 Z2462 64)⟩⟩,⟨⟨Z298,Z3801,Z298,Z298⟩,⟨Z983,(R Z5314 u96 96),Z983,Z983⟩,⟨Z1832,Z6296,Z1832,Z1832⟩,⟨(R u124 Z2709 124),(R (R Z7113 u85 85) u104 104),(R u124 Z2709 124),(R u124 Z2709 124)⟩⟩,⟨⟨(R u76 Z470 76),(R (R Z4368 u63 63) u127 127),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1197,(R Z5511 u96 96),Z1197,Z1197⟩,⟨(R u7 Z1992 7),(R Z6660 u108 108),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2956 121),(R Z7332 u85 85),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z646,Z4931,Z646,Z646⟩,⟨Z1385,(R (R Z5697 u63 63) u127 127),Z1385,Z1385⟩,⟨(R (R Z2239 u99 99) u108 108),(R Z6819 u85 85),(R (R Z2239 u99 99) u108 108),(R (R Z2239 u99 99) u108 108)⟩,⟨Z3415,(R Z7526 u104 104),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3651,Z7735,(R u1 Z44 1)⟩,⟨(R u65 Z853 65),(R (R (R Z5137 u63 63) u84 84) u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1732,Z6060,Z1732,Z1732⟩,⟨(R u57 Z2518 57),Z6957,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R u71 Z325 71),Z3841,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1046,(R (R Z5381 u63 63) u127 127),Z1046,Z1046⟩,⟨Z1879,Z6380,Z1879,Z1879⟩,⟨(R u126 Z2807 126),(R Z7166 u104 104),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R (R Z517 u3 3) u12 12),(R (R (R Z4468 u63 63) u96 96) u127 127),(R (R Z517 u3 3) u12 12),(R (R Z517 u3 3) u12 12)⟩,⟨(R u57 Z1242 57),Z5560,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2083,Z6717,Z2083,Z2083⟩,⟨(R u124 Z3106 124),(R Z7406 u104 104),(R u124 Z3106 124),(R u124 Z3106 124)⟩⟩,⟨⟨Z681,(R Z4984 u96 96),Z681,Z681⟩,⟨(R u124 (R u76 Z1430 76) 124),(R Z5769 u115 115),(R u124 (R u76 Z1430 76) 124),(R u124 (R u76 Z1430 76) 124)⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z6844 u108 108),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3456,(R Z7562 u108 108),Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z141,Z3707,(R (R Z7787 u104 104) u108 108),Z141⟩,⟨(R Z911 u84 84),(R (R (R Z5182 u63 63) u84 84) u127 127),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨Z1756,(R Z6156 u108 108),Z1756,Z1756⟩,⟨Z2599,(R Z7011 u104 104),Z2599,Z2599⟩⟩,⟨⟨(R u7 Z341 7),(R Z4150 u84 84),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1118,Z5422,Z1118,Z1118⟩,⟨Z1919,(R Z6456 u85 85),Z1919,Z1919⟩,⟨(R Z2849 u63 63),(R Z7227 u85 85),(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨(R u76 Z583 76),Z4624,(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R Z1312 u58 58),(R (R (R Z5607 u63 63) u96 96) u127 127),(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨(R u121 Z2128 121),(R Z6752 u85 85),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u64 (R u62 Z3278 62) 64),Z7458,(R u64 (R u62 Z3278 62) 64),(R u64 (R u62 Z3278 62) 64)⟩⟩,⟨⟨Z702,(R Z5037 u115 115),Z702,Z702⟩,⟨(R u126 Z1533 126),(R (R Z5815 u63 63) u127 127),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R u126 Z2380 126),(R Z6876 u104 104),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3506,(R Z7593 u108 108),Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3566,(R (R Z7647 u85 85) u104 104),(R u1 Z16 1)⟩,⟨(R u71 Z746 71),(R Z5081 u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R Z1602 u96 96) u127 127),(R (R (R Z5865 u63 63) u115 115) u127 127),(R (R Z1602 u96 96) u127 127),(R (R Z1602 u96 96) u127 127)⟩,⟨Z2434,Z6900,Z2434,Z2434⟩⟩,⟨⟨Z270,Z3763,Z270,Z270⟩,⟨Z971,Z5279,Z971,Z971⟩,⟨(R u35 Z1820 35),Z6244,(R u35 Z1820 35),(R u35 Z1820 35)⟩,⟨Z2670,(R Z7078 u108 108),Z2670,Z2670⟩⟩,⟨⟨(R u65 Z427 65),Z4303,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u71 Z1161 71),Z5475,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z1971 u104 104),Z6568,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2917,Z7299,Z2917,Z2917⟩⟩,⟨⟨Z621,(R (R Z4720 u63 63) u127 127),Z621,Z621⟩,⟨Z1359,(R Z5640 u96 96),Z1359,Z1359⟩,⟨(R u35 Z2194 35),Z6804,(R u35 Z2194 35),(R u35 Z2194 35)⟩,⟨Z3375,(R Z7506 u85 85),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3611,Z7697,(R u65 Z32 65)⟩,⟨(R u76 Z797 76),(R (R Z5115 u84 84) u96 96),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R u65 Z1692 65),(R Z6012 u104 104),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2472,Z6933,Z2472,Z2472⟩⟩,⟨⟨(R u7 Z308 7),Z3808,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z987,(R (R Z5326 u63 63) u127 127),Z987,Z987⟩,⟨Z1836,Z6312,Z1836,Z1836⟩,⟨Z2738,Z7126,Z2738,Z2738⟩⟩,⟨⟨(R u76 Z478 76),Z4392,(R u76 Z478 76),(R u76 Z478 76)⟩,⟨Z1206,(R (R Z5516 u96 96) u115 115),Z1206,Z1206⟩,⟨(R u7 Z1997 7),(R Z6680 u104 104),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2960 121),Z7353,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z651,Z4945,Z651,Z651⟩,⟨Z1389,(R (R Z5716 u63 63) u127 127),Z1389,Z1389⟩,⟨Z2244,Z6829,Z2244,Z2244⟩,⟨Z3425,(R Z7535 u108 108),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3670,Z7740,(R u65 Z64 65)⟩,⟨Z877,(R Z5150 u84 84),Z877,Z877⟩,⟨Z1740,Z6092,Z1740,Z1740⟩,⟨(R u121 Z2550 121),(R Z6967 u108 108),(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u71 Z329 71),Z3868,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1077,(R (R Z5396 u63 63) u127 127),Z1077,Z1077⟩,⟨Z1894,(R Z6404 u85 85),Z1894,Z1894⟩,⟨(R u126 Z2815 126),(R Z7198 u108 108),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u76 Z522 76),(R (R Z4551 u63 63) u127 127),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u121 Z1270 121),(R (R Z5571 u63 63) u127 127),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u57 Z2093 57),Z6731,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u124 (R (R Z3121 u108 108) u122 122) 124),Z7413,(R u124 (R (R Z3121 u108 108) u122 122) 124),(R u124 (R (R Z3121 u108 108) u122 122) 124)⟩⟩,⟨⟨Z685,Z4992,Z685,Z685⟩,⟨Z1459,(R (R Z5787 u63 63) u127 127),Z1459,Z1459⟩,⟨Z2326,(R Z6851 u104 104),Z2326,Z2326⟩,⟨Z3471,(R (R Z7573 u85 85) u104 104),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R Z164 u3 3),Z3715,(R Z7792 u108 108),(R Z164 u3 3)⟩,⟨Z915,(R (R (R Z5191 u63 63) u84 84) u127 127),Z915,Z915⟩,⟨Z1760,Z6176,Z1760,Z1760⟩,⟨(R Z2608 u122 122),(R Z7031 u108 108),(R Z2608 u122 122),(R Z2608 u122 122)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4170 u84 84) u115 115),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1124 u85 85),Z5428,(R Z1124 u85 85),(R Z1124 u85 85)⟩,⟨Z1923,(R (R Z6476 u85 85) u104 104),Z1923,Z1923⟩,⟨(R (R Z2872 u115 115) u127 127),(R Z7244 u108 108),(R (R Z2872 u115 115) u127 127),(R (R Z2872 u115 115) u127 127)⟩⟩,⟨⟨(R u76 Z593 76),(R (R Z4647 u63 63) u127 127),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1322,(R Z5614 u96 96),Z1322,Z1322⟩,⟨Z2151,(R Z6759 u104 104),Z2151,Z2151⟩,⟨Z3318,(R (R Z7479 u104 104) u108 108),Z3318,Z3318⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z5046 u63 63) u127 127),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u126 Z1545 126),(R Z5828 u115 115),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u126 Z2388 126),(R Z6880 u108 108),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3517,Z7599,Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3572,(R (R Z7674 u85 85) u108 108),(R u65 Z20 65)⟩,⟨Z754,(R Z5090 u84 84),Z754,Z754⟩,⟨Z1611,Z5960,Z1611,Z1611⟩,⟨Z2449,Z6906,Z2449,Z2449⟩⟩,⟨⟨Z289,Z3780,Z289,Z289⟩,⟨Z975,Z5292,Z975,Z975⟩,⟨(R u35 Z1824 35),Z6260,(R u35 Z1824 35),(R u35 Z1824 35)⟩,⟨Z2682,(R Z7091 u108 108),Z2682,Z2682⟩⟩,⟨⟨Z436,Z4331,Z436,Z436⟩,⟨(R u71 Z1174 71),(R (R Z5493 u63 63) u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z1975,(R Z6588 u108 108),Z1975,Z1975⟩,⟨(R (R Z2929 u104 104) u128 128),(R Z7308 u85 85),(R (R Z2929 u104 104) u128 128),(R (R Z2929 u104 104) u128 128)⟩⟩,⟨⟨Z626,(R Z4905 u84 84),Z626,Z626⟩,⟨Z1369,(R Z5647 u96 96),Z1369,Z1369⟩,⟨(R u35 Z2204 35),Z6809,(R u35 Z2204 35),(R u35 Z2204 35)⟩,⟨Z3382,Z7513,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3633,(R Z7718 u104 104),(R u1 Z36 1)⟩,⟨(R u1 Z814 1),(R (R Z5120 u84 84) u96 96),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1704 65),Z6028,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R (R Z2501 u104 104) u108 108) u128 128),(R Z6942 u108 108),(R (R (R Z2501 u104 104) u108 108) u128 128),(R (R (R Z2501 u104 104) u108 108) u128 128)⟩⟩,⟨⟨(R u7 Z315 7),Z3823,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z991,(R Z5344 u96 96),Z991,Z991⟩,⟨(R (R (R Z1865 u99 99) u104 104) u108 108),(R Z6336 u108 108),(R (R (R Z1865 u99 99) u104 104) u108 108),(R (R (R Z1865 u99 99) u104 104) u108 108)⟩,⟨Z2766,(R Z7141 u108 108),Z2766,Z2766⟩⟩,⟨⟨(R u76 Z482 76),(R (R Z4418 u63 63) u127 127),(R u76 Z482 76),(R u76 Z482 76)⟩,⟨(R (R Z1229 u84 84) u96 96),(R Z5527 u115 115),(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨(R (R Z2024 u99 99) u104 104),(R Z6700 u108 108),(R (R Z2024 u99 99) u104 104),(R (R Z2024 u99 99) u104 104)⟩,⟨(R (R u121 Z2964 121) u122 122),Z7368,(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨Z657,Z4959,Z657,Z657⟩,⟨Z1393,(R (R Z5737 u63 63) u127 127),Z1393,Z1393⟩,⟨(R (R Z2266 u12 12) u60 60),(R Z6834 u104 104),(R (R Z2266 u12 12) u60 60),(R (R Z2266 u12 12) u60 60)⟩,⟨Z3441,Z7544,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3677,(R Z7760 u104 104),(R u65 Z68 65)⟩,⟨Z887,(R Z5158 u84 84),Z887,Z887⟩,⟨Z1746,Z6112,Z1746,Z1746⟩,⟨(R (R Z2581 u54 54) u58 58),Z6982,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩⟩,⟨⟨(R u71 Z333 71),Z4110,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R Z1097 u30 30),(R (R Z5407 u63 63) u127 127),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z1899,Z6420,Z1899,Z1899⟩,⟨Z2825,(R Z7210 u104 104),Z2825,Z2825⟩⟩,⟨⟨(R u76 Z529 76),Z4579,(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R u121 Z1277 121),(R (R (R Z5580 u63 63) u115 115) u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u121 Z2112 121),Z6735,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z7434,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z690,Z5014,Z690,Z690⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z5795 u63 63) u127 127),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2336,Z6855,Z2336,Z2336⟩,⟨Z3489,(R Z7583 u104 104),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3732,(R Z7809 u104 104),(R Z190 u84 84)⟩,⟨Z926,(R (R Z5207 u63 63) u127 127),Z926,Z926⟩,⟨Z1764,Z6192,Z1764,Z1764⟩,⟨(R u35 Z2619 35),(R Z7049 u108 108),(R u35 Z2619 35),(R u35 Z2619 35)⟩⟩,⟨⟨(R u71 Z366 71),(R (R (R Z4187 u63 63) u84 84) u127 127),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1128,(R Z5435 u96 96),Z1128,Z1128⟩,⟨Z1931,(R Z6492 u85 85),Z1931,Z1931⟩,⟨(R (R Z2876 u115 115) u127 127),(R Z7253 u108 108),(R (R Z2876 u115 115) u127 127),(R (R Z2876 u115 115) u127 127)⟩⟩,⟨⟨(R (R u76 Z597 76) u108 108),Z4663,(R (R u76 Z597 76) u108 108),(R (R u76 Z597 76) u108 108)⟩,⟨(R Z1336 u122 122),(R (R (R Z5624 u63 63) u96 96) u127 127),(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨(R (R Z2162 u46 46) u58 58),Z6765,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3323,(R Z7485 u108 108),Z3323,Z3323⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z5053 u63 63) u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1554,(R (R Z5834 u63 63) u127 127),Z1554,Z1554⟩,⟨(R u126 Z2394 126),Z6887,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3524,Z7604,Z3524,Z3524⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3534,(R Z7626 u104 104),(R u1 Z5 1)⟩,⟨(R u7 Z725 7),(R Z5066 u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1577 u63 63),(R (R Z5851 u63 63) u127 127),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨Z2423,Z6892,Z2423,Z2423⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3741,(R Z7836 u104 104),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z943 u3 3),(R Z5238 u96 96),(R Z943 u3 3),(R Z943 u3 3)⟩,⟨(R u35 Z1779 35),(R Z6216 u104 104),(R u35 Z1779 35),(R u35 Z1779 35)⟩,⟨(R u35 Z2630 35),(R Z7063 u104 104),(R u35 Z2630 35),(R u35 Z2630 35)⟩⟩,⟨⟨(R u1 Z392 1),Z4231,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u7 Z1139 7),(R (R (R Z5442 u63 63) u96 96) u127 127),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1955,(R Z6520 u108 108),Z1955,Z1955⟩,⟨Z2888,Z7262,Z2888,Z2888⟩⟩,⟨⟨Z605,Z4683,Z605,Z605⟩,⟨Z1341,(R (R (R Z5631 u63 63) u96 96) u127 127),Z1341,Z1341⟩,⟨(R (R Z2185 u108 108) u122 122),(R Z6788 u104 104),(R (R Z2185 u108 108) u122 122),(R (R Z2185 u108 108) u122 122)⟩,⟨Z3352,(R Z7496 u104 104),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3591,Z7689,(R u65 Z25 65)⟩,⟨(R Z780 u12 12),(R (R (R Z5101 u63 63) u84 84) u127 127),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1623,Z5980,Z1623,Z1623⟩,⟨Z2454,(R Z6920 u85 85),Z2454,Z2454⟩⟩,⟨⟨Z295,Z3789,Z295,Z295⟩,⟨Z980,(R (R Z5309 u63 63) u127 127),Z980,Z980⟩,⟨Z1829,Z6284,Z1829,Z1829⟩,⟨(R u124 Z2703 124),(R Z7102 u104 104),(R u124 Z2703 124),(R u124 Z2703 124)⟩⟩,⟨⟨(R Z464 u12 12),Z4359,(R Z464 u12 12),(R Z464 u12 12)⟩,⟨Z1191,(R (R Z5505 u63 63) u127 127),Z1191,Z1191⟩,⟨(R u7 Z1986 7),Z6620,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7323,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z638,(R (R (R Z4920 u63 63) u84 84) u127 127),Z638,Z638⟩,⟨Z1376,(R (R Z5679 u63 63) u127 127),Z1376,Z1376⟩,⟨(R (R Z2236 u99 99) u108 108),Z6816,(R (R Z2236 u99 99) u108 108),(R (R Z2236 u99 99) u108 108)⟩,⟨Z3390,Z7519,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3645,(R Z7728 u108 108),(R u1 Z41 1)⟩,⟨(R u65 Z845 65),(R Z5130 u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1724,Z6048,Z1724,Z1724⟩,⟨Z2507,Z6950,Z2507,Z2507⟩⟩,⟨⟨(R u71 Z321 71),Z3835,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1032,(R (R (R Z5351 u63 63) u96 96) u127 127),Z1032,Z1032⟩,⟨(R (R Z1870 u104 104) u108 108),(R Z6356 u85 85),(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,⟨(R u126 Z2800 126),(R (R Z7163 u104 104) u108 108),(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨Z493,(R Z4455 u96 96),Z493,Z493⟩,⟨(R (R Z1234 u84 84) u96 96),Z5552,(R (R Z1234 u84 84) u96 96),(R (R Z1234 u84 84) u96 96)⟩,⟨Z2053,Z6714,Z2053,Z2053⟩,⟨(R u124 (R u121 Z3047 121) 124),(R Z7399 u85 85),(R u124 (R u121 Z3047 121) 124),(R u124 (R u121 Z3047 121) 124)⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R Z4978 u63 63) u127 127),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1405,(R (R Z5760 u63 63) u127 127),Z1405,Z1405⟩,⟨Z2310,Z6840,Z2310,Z2310⟩,⟨Z3451,(R Z7559 u104 104),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3692,(R Z7771 u104 104),(R u71 (R u65 Z115 65) 71)⟩,⟨Z908,(R Z5172 u84 84),Z908,Z908⟩,⟨Z1753,Z6136,Z1753,Z1753⟩,⟨Z2589,(R Z6997 u108 108),Z2589,Z2589⟩⟩,⟨⟨(R u7 Z338 7),(R Z4124 u84 84),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1114,(R Z5418 u96 96),Z1114,Z1114⟩,⟨Z1911,Z6444,Z1911,Z1911⟩,⟨Z2838,(R Z7222 u104 104),Z2838,Z2838⟩⟩,⟨⟨(R u76 Z577 76),Z4607,(R u76 Z577 76),(R u76 Z577 76)⟩,⟨Z1302,(R (R (R Z5597 u63 63) u96 96) u127 127),Z1302,Z1302⟩,⟨(R u121 Z2123 121),Z6748,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u126 Z3208 126),(R Z7449 u108 108),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z699,Z5032,Z699,Z699⟩,⟨(R Z1497 u85 85),(R (R Z5806 u63 63) u127 127),(R Z1497 u85 85),(R Z1497 u85 85)⟩,⟨Z2346,(R Z6870 u108 108),Z2346,Z2346⟩,⟨Z3501,Z7589,Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3551,(R Z7633 u85 85),(R u1 Z13 1)⟩,⟨(R u71 Z740 71),(R (R Z5075 u84 84) u96 96),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1591,(R (R Z5859 u63 63) u127 127),Z1591,Z1591⟩,⟨Z2428,(R Z6897 u108 108),Z2428,Z2428⟩⟩,⟨⟨Z267,Z3754,(R (R Z7845 u104 104) u108 108),Z267⟩,⟨(R (R Z967 u84 84) u115 115),(R (R Z5257 u63 63) u127 127),(R (R Z967 u84 84) u115 115),(R (R Z967 u84 84) u115 115)⟩,⟨(R u35 (R Z1791 u3 3) 35),Z6232,(R u35 (R Z1791 u3 3) 35),(R u35 (R Z1791 u3 3) 35)⟩,⟨Z2666,Z7073,Z2666,Z2666⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4252 u63 63) u127 127),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u7 Z1146 7),(R (R Z5472 u63 63) u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1960,Z6548,Z1960,Z1960⟩,⟨Z2905,Z7294,Z2905,Z2905⟩⟩,⟨⟨Z615,(R (R (R Z4707 u63 63) u115 115) u127 127),Z615,Z615⟩,⟨Z1349,(R (R (R Z5637 u63 63) u96 96) u127 127),Z1349,Z1349⟩,⟨Z2189,Z6796,Z2189,Z2189⟩,⟨Z3359,(R Z7502 u85 85),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3606,Z7694,(R u65 Z29 65)⟩,⟨(R u76 Z785 76),(R Z5108 u84 84),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R u1 Z1666 1),Z5996,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2463,(R Z6927 u104 104),Z2463,Z2463⟩⟩,⟨⟨(R u7 Z302 7),Z3803,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z984,Z5319,Z984,Z984⟩,⟨Z1833,Z6300,Z1833,Z1833⟩,⟨(R (R Z2715 u84 84) u115 115),Z7119,(R (R Z2715 u84 84) u115 115),(R (R Z2715 u84 84) u115 115)⟩⟩,⟨⟨Z472,(R Z4370 u96 96),Z472,Z472⟩,⟨Z1200,(R Z5512 u96 96),Z1200,Z1200⟩,⟨(R u7 Z1993 7),Z6664,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2957 121),(R Z7335 u85 85),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z647,(R Z4932 u115 115),Z647,Z647⟩,⟨Z1386,(R (R (R Z5701 u63 63) u115 115) u127 127),Z1386,Z1386⟩,⟨(R (R Z2240 u99 99) u108 108),(R Z6823 u85 85),(R (R Z2240 u99 99) u108 108),(R (R Z2240 u99 99) u108 108)⟩,⟨Z3420,(R Z7527 u108 108),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3661,(R Z7736 u104 104),(R u1 Z45 1)⟩,⟨(R Z859 u85 85),(R Z5138 u84 84),(R Z859 u85 85),(R Z859 u85 85)⟩,⟨Z1734,Z6068,Z1734,Z1734⟩,⟨(R u121 Z2538 121),Z6961,(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨(R u71 Z326 71),Z3854,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1047,Z5384,Z1047,Z1047⟩,⟨Z1885,Z6392,Z1885,Z1885⟩,⟨(R u126 Z2809 126),Z7178,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R (R Z518 u3 3) u12 12),(R (R Z4510 u63 63) u127 127),(R (R Z518 u3 3) u12 12),(R (R Z518 u3 3) u12 12)⟩,⟨(R u57 Z1248 57),Z5562,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u57 Z2086 57),Z6722,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R u124 (R (R Z3118 u108 108) u122 122) 124) u128 128),(R Z7407 u108 108),(R (R u124 (R (R Z3118 u108 108) u122 122) 124) u128 128),(R (R u124 (R (R Z3118 u108 108) u122 122) 124) u128 128)⟩⟩,⟨⟨Z682,(R Z4985 u96 96),Z682,Z682⟩,⟨(R u124 (R u76 Z1436 76) 124),(R (R Z5773 u63 63) u127 127),(R u124 (R u76 Z1436 76) 124),(R u124 (R u76 Z1436 76) 124)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6846,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3458,(R Z7563 u108 108),Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z160,Z3710,(R Z7788 u104 104),Z160⟩,⟨(R Z912 u84 84),(R (R (R (R Z5186 u63 63) u84 84) u115 115) u127 127),(R Z912 u84 84),(R Z912 u84 84)⟩,⟨Z1757,Z6160,Z1757,Z1757⟩,⟨Z2602,(R Z7012 u108 108),Z2602,Z2602⟩⟩,⟨⟨(R u7 Z342 7),(R Z4154 u84 84),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1119,Z5423,Z1119,Z1119⟩,⟨Z1920,(R Z6460 u85 85),Z1920,Z1920⟩,⟨(R Z2850 u63 63),Z7238,(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨(R u76 Z584 76),Z4635,(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z5608 u96 96),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2131,Z6753,Z2131,Z2131⟩,⟨(R u64 (R u62 Z3279 62) 64),(R Z7463 u104 104),(R u64 (R u62 Z3279 62) 64),(R u64 (R u62 Z3279 62) 64)⟩⟩,⟨⟨Z703,Z5039,Z703,Z703⟩,⟨(R u126 Z1535 126),(R Z5818 u115 115),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u126 Z2382 126),(R Z6877 u104 104),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3509,Z7594,Z3509,Z3509⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3568,(R (R Z7656 u85 85) u108 108),(R u1 Z17 1)⟩,⟨(R u71 Z748 71),(R Z5085 u84 84),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R (R Z1603 u96 96) u127 127),(R (R (R Z5867 u63 63) u115 115) u127 127),(R (R Z1603 u96 96) u127 127),(R (R Z1603 u96 96) u127 127)⟩,⟨Z2438,Z6903,Z2438,Z2438⟩⟩,⟨⟨Z271,Z3775,Z271,Z271⟩,⟨Z972,Z5282,Z972,Z972⟩,⟨(R u35 Z1821 35),(R Z6248 u85 85),(R u35 Z1821 35),(R u35 Z1821 35)⟩,⟨Z2673,Z7082,Z2673,Z2673⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4311 u63 63) u127 127),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u71 Z1163 71),(R (R Z5480 u63 63) u127 127),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z1972 u104 104),Z6572,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R (R Z2925 u104 104) u128 128),(R Z7302 u104 104),(R (R Z2925 u104 104) u128 128),(R (R Z2925 u104 104) u128 128)⟩⟩,⟨⟨Z623,(R (R Z4726 u63 63) u127 127),Z623,Z623⟩,⟨Z1363,(R (R (R Z5642 u63 63) u96 96) u127 127),Z1363,Z1363⟩,⟨Z2196,(R Z6806 u85 85),Z2196,Z2196⟩,⟨Z3376,(R (R Z7507 u85 85) u104 104),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3613,(R Z7701 u108 108),(R u65 Z33 65)⟩,⟨(R u76 Z802 76),(R (R Z5117 u84 84) u96 96),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨(R u65 Z1694 65),(R Z6016 u108 108),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u64 Z2473 64),Z6937,(R u64 Z2473 64),(R u64 Z2473 64)⟩⟩,⟨⟨(R u7 Z309 7),Z3809,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z988,(R Z5327 u96 96),Z988,Z988⟩,⟨Z1837,Z6316,Z1837,Z1837⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z7132 u104 104),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u76 Z479 76),Z4399,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1207,(R Z5517 u96 96),Z1207,Z1207⟩,⟨(R u71 Z2018 71),(R Z6684 u104 104),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2961 121),(R Z7357 u104 104),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z652,Z4946,Z652,Z652⟩,⟨Z1390,(R (R Z5724 u63 63) u127 127),Z1390,Z1390⟩,⟨Z2247,Z6830,Z2247,Z2247⟩,⟨Z3427,Z7540,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3671,(R Z7743 u104 104),(R u65 Z65 65)⟩,⟨Z879,(R Z5151 u84 84),Z879,Z879⟩,⟨Z1741,Z6100,Z1741,Z1741⟩,⟨(R u121 Z2551 121),(R Z6972 u85 85),(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u71 Z330 71),Z3875,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1079,Z5397,Z1079,Z1079⟩,⟨Z1895,Z6408,Z1895,Z1895⟩,⟨(R u126 Z2816 126),Z7202,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u76 Z523 76),Z4563,(R u76 Z523 76),(R u76 Z523 76)⟩,⟨(R u121 Z1271 121),(R (R Z5576 u63 63) u127 127),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u57 Z2095 57),Z6732,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R u124 (R (R Z3123 u108 108) u122 122) 124) u128 128),(R Z7418 u104 104),(R (R u124 (R (R Z3123 u108 108) u122 122) 124) u128 128),(R (R u124 (R (R Z3123 u108 108) u122 122) 124) u128 128)⟩⟩,⟨⟨Z686,(R (R Z5001 u63 63) u127 127),Z686,Z686⟩,⟨Z1461,Z5789,Z1461,Z1461⟩,⟨Z2330,(R Z6852 u108 108),Z2330,Z2330⟩,⟨Z3472,Z7578,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R (R Z166 u3 3) u12 12),Z3725,(R Z7793 u108 108),(R (R Z166 u3 3) u12 12)⟩,⟨(R Z916 u84 84),(R Z5195 u96 96),(R Z916 u84 84),(R Z916 u84 84)⟩,⟨Z1761,Z6180,Z1761,Z1761⟩,⟨(R Z2610 u122 122),Z7039,(R Z2610 u122 122),(R Z2610 u122 122)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4178 u84 84),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1125 u85 85),(R (R Z5430 u63 63) u127 127),(R Z1125 u85 85),(R Z1125 u85 85)⟩,⟨Z1924,(R (R Z6480 u85 85) u108 108),Z1924,Z1924⟩,⟨(R (R Z2873 u115 115) u127 127),Z7245,(R (R Z2873 u115 115) u127 127),(R (R Z2873 u115 115) u127 127)⟩⟩,⟨⟨(R (R u76 Z594 76) u108 108),(R (R Z4648 u63 63) u127 127),(R (R u76 Z594 76) u108 108),(R (R u76 Z594 76) u108 108)⟩,⟨Z1325,(R (R (R Z5616 u63 63) u96 96) u127 127),Z1325,Z1325⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z6760 u108 108),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3319,(R Z7481 u104 104),Z3319,Z3319⟩⟩,⟨⟨(R u7 Z710 7),(R Z5047 u115 115),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u126 Z1546 126),(R Z5829 u115 115),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u126 Z2390 126),Z6884,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3519,(R Z7600 u104 104),Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3574,(R Z7675 u85 85),(R u65 Z21 65)⟩,⟨Z758,(R Z5091 u84 84),Z758,Z758⟩,⟨Z1612,Z5964,Z1612,Z1612⟩,⟨(R Z2450 u127 127),(R Z6912 u104 104),(R Z2450 u127 127),(R Z2450 u127 127)⟩⟩,⟨⟨Z291,Z3782,Z291,Z291⟩,⟨Z976,(R (R Z5297 u63 63) u127 127),Z976,Z976⟩,⟨(R u35 Z1825 35),Z6264,(R u35 Z1825 35),(R u35 Z1825 35)⟩,⟨Z2685,Z7092,Z2685,Z2685⟩⟩,⟨⟨Z440,Z4334,Z440,Z440⟩,⟨(R u71 Z1175 71),Z5496,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z1976 u104 104),Z6592,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R (R Z2930 u104 104) u128 128),Z7310,(R (R Z2930 u104 104) u128 128),(R (R Z2930 u104 104) u128 128)⟩⟩,⟨⟨Z629,(R Z4906 u84 84),Z629,Z629⟩,⟨Z1372,(R (R (R Z5649 u63 63) u96 96) u127 127),Z1372,Z1372⟩,⟨(R u35 Z2206 35),Z6810,(R u35 Z2206 35),(R u35 Z2206 35)⟩,⟨Z3384,Z7514,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3635,(R (R Z7723 u104 104) u108 108),(R u1 Z37 1)⟩,⟨(R u1 Z817 1),(R (R Z5121 u84 84) u96 96),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1706 u99 99),Z6032,(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨(R (R Z2503 u108 108) u128 128),Z6946,(R (R Z2503 u108 108) u128 128),(R (R Z2503 u108 108) u128 128)⟩⟩,⟨⟨(R u7 (R Z317 u3 3) 7),Z3824,(R u7 (R Z317 u3 3) 7),(R u7 (R Z317 u3 3) 7)⟩,⟨Z992,(R Z5345 u96 96),Z992,Z992⟩,⟨(R (R (R Z1866 u99 99) u104 104) u108 108),Z6340,(R (R (R Z1866 u99 99) u104 104) u108 108),(R (R (R Z1866 u99 99) u104 104) u108 108)⟩,⟨(R Z2767 u85 85),(R Z7147 u104 104),(R Z2767 u85 85),(R Z2767 u85 85)⟩⟩,⟨⟨Z483,(R (R Z4419 u63 63) u127 127),Z483,Z483⟩,⟨(R (R Z1230 u84 84) u96 96),(R (R Z5531 u63 63) u127 127),(R (R Z1230 u84 84) u96 96),(R (R Z1230 u84 84) u96 96)⟩,⟨Z2041,Z6704,Z2041,Z2041⟩,⟨Z3018,Z7369,Z3018,Z3018⟩⟩,⟨⟨Z663,(R (R Z4965 u63 63) u127 127),Z663,Z663⟩,⟨Z1394,(R (R Z5742 u63 63) u127 127),Z1394,Z1394⟩,⟨(R (R Z2267 u12 12) u60 60),(R Z6835 u108 108),(R (R Z2267 u12 12) u60 60),(R (R Z2267 u12 12) u60 60)⟩,⟨Z3443,Z7545,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3679,(R Z7761 u104 104),(R u65 Z69 65)⟩,⟨Z895,(R Z5162 u84 84),Z895,Z895⟩,⟨Z1749,Z6116,Z1749,Z1749⟩,⟨(R (R Z2582 u54 54) u58 58),Z6983,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩⟩,⟨⟨Z334,Z4111,Z334,Z334⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5409 u115 115),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1902,Z6428,Z1902,Z1902⟩,⟨Z2826,Z7216,Z2826,Z2826⟩⟩,⟨⟨Z545,(R (R Z4586 u63 63) u127 127),Z545,Z545⟩,⟨(R u121 Z1279 121),Z5581,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 Z2115 121),Z6737,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u126 Z3197 126),(R Z7439 u104 104),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z692,(R (R Z5020 u63 63) u127 127),Z692,Z692⟩,⟨Z1476,Z5796,Z1476,Z1476⟩,⟨Z2339,(R Z6858 u104 104),Z2339,Z2339⟩,⟨Z3491,(R Z7584 u108 108),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3733,(R Z7810 u104 104),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z938 u3 3),(R (R Z5221 u63 63) u127 127),(R Z938 u3 3),(R Z938 u3 3)⟩,⟨(R u35 Z1766 35),Z6196,(R u35 Z1766 35),(R u35 Z1766 35)⟩,⟨Z2620,Z7054,Z2620,Z2620⟩⟩,⟨⟨(R u71 Z368 71),(R (R (R Z4188 u63 63) u84 84) u127 127),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1129,(R Z5436 u96 96),Z1129,Z1129⟩,⟨Z1937,Z6500,Z1937,Z1937⟩,⟨(R (R Z2877 u115 115) u127 127),Z7254,(R (R Z2877 u115 115) u127 127),(R (R Z2877 u115 115) u127 127)⟩⟩,⟨⟨(R (R u76 Z598 76) u108 108),(R (R Z4670 u63 63) u127 127),(R (R u76 Z598 76) u108 108),(R (R u76 Z598 76) u108 108)⟩,⟨(R Z1337 u122 122),(R Z5625 u96 96),(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨Z2167,(R Z6767 u85 85),Z2167,Z2167⟩,⟨Z3324,Z7486,Z3324,Z3324⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z5055 u63 63) u127 127),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1555,(R (R Z5836 u63 63) u127 127),Z1555,Z1555⟩,⟨Z2396,Z6888,Z2396,Z2396⟩,⟨Z3525,(R Z7607 u104 104),Z3525,Z3525⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3545,(R Z7627 u108 108),(R u1 Z6 1)⟩,⟨(R u71 Z733 71),(R Z5067 u84 84),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1578 u63 63),(R Z5853 u115 115),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R Z2425 u63 63),Z6893,(R Z2425 u63 63),(R Z2425 u63 63)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3750,(R Z7837 u108 108),(R u71 (R u65 Z231 65) 71)⟩,⟨Z954,(R Z5240 u96 96),Z954,Z954⟩,⟨(R u35 (R Z1787 u3 3) 35),(R Z6220 u108 108),(R u35 (R Z1787 u3 3) 35),(R u35 (R Z1787 u3 3) 35)⟩,⟨(R u35 Z2632 35),(R Z7064 u108 108),(R u35 Z2632 35),(R u35 Z2632 35)⟩⟩,⟨⟨(R u1 Z398 1),Z4239,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u7 Z1141 7),(R (R Z5453 u63 63) u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1956,Z6524,Z1956,Z1956⟩,⟨(R u64 Z2895 64),(R Z7267 u104 104),(R u64 Z2895 64),(R u64 Z2895 64)⟩⟩,⟨⟨Z606,(R (R Z4691 u63 63) u127 127),Z606,Z606⟩,⟨Z1343,(R Z5632 u96 96),Z1343,Z1343⟩,⟨(R (R Z2186 u108 108) u122 122),(R Z6789 u108 108),(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩,⟨Z3353,(R Z7497 u108 108),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3593,Z7691,(R u65 Z26 65)⟩,⟨Z782,(R (R Z5102 u84 84) u96 96),Z782,Z782⟩,⟨(R u64 Z1626 64),(R Z5984 u85 85),(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨Z2459,Z6922,Z2459,Z2459⟩⟩,⟨⟨Z296,Z3795,Z296,Z296⟩,⟨Z981,(R (R Z5311 u63 63) u127 127),Z981,Z981⟩,⟨Z1830,Z6288,Z1830,Z1830⟩,⟨Z2704,(R Z7103 u108 108),Z2704,Z2704⟩⟩,⟨⟨(R u76 Z467 76),(R (R Z4366 u63 63) u127 127),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1193,(R (R Z5507 u63 63) u127 127),Z1193,Z1193⟩,⟨(R u7 Z1987 7),Z6628,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2954 121),(R Z7327 u104 104),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z641,Z4921,Z641,Z641⟩,⟨Z1381,(R (R Z5686 u63 63) u127 127),Z1381,Z1381⟩,⟨(R (R Z2237 u99 99) u108 108),Z6817,(R (R Z2237 u99 99) u108 108),(R (R Z2237 u99 99) u108 108)⟩,⟨Z3412,Z7520,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3647,(R Z7729 u108 108),(R u1 Z42 1)⟩,⟨(R u65 Z847 65),(R Z5132 u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1726,Z6052,Z1726,Z1726⟩,⟨(R u57 Z2509 57),(R Z6955 u108 108),(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u71 Z322 71),Z3839,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1038,(R (R Z5362 u63 63) u127 127),Z1038,Z1038⟩,⟨Z1871,Z6368,Z1871,Z1871⟩,⟨(R u126 Z2803 126),(R Z7164 u104 104),(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R (R Z514 u3 3) u12 12),(R (R (R Z4466 u63 63) u96 96) u127 127),(R (R Z514 u3 3) u12 12),(R (R Z514 u3 3) u12 12)⟩,⟨Z1235,(R (R Z5558 u63 63) u127 127),Z1235,Z1235⟩,⟨Z2054,Z6715,Z2054,Z2054⟩,⟨(R u124 (R u121 Z3048 121) 124),Z7400,(R u124 (R u121 Z3048 121) 124),(R u124 (R u121 Z3048 121) 124)⟩⟩,⟨⟨Z679,(R Z4979 u96 96),Z679,Z679⟩,⟨(R (R Z1418 u12 12) u60 60),Z5761,(R (R Z1418 u12 12) u60 60),(R (R Z1418 u12 12) u60 60)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6842,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3454,(R Z7560 u104 104),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3694,(R Z7772 u108 108),(R u71 (R u65 Z125 65) 71)⟩,⟨Z909,(R (R (R Z5177 u63 63) u84 84) u127 127),Z909,Z909⟩,⟨Z1754,Z6148,Z1754,Z1754⟩,⟨Z2596,(R Z7005 u108 108),Z2596,Z2596⟩⟩,⟨⟨(R u7 Z339 7),(R Z4126 u84 84),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1115,Z5419,Z1115,Z1115⟩,⟨Z1914,Z6448,Z1914,Z1914⟩,⟨(R Z2846 u63 63),(R Z7223 u108 108),(R Z2846 u63 63),(R Z2846 u63 63)⟩⟩,⟨⟨(R u76 Z578 76),(R (R Z4619 u63 63) u127 127),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R (R Z1310 u30 30) u58 58),(R Z5601 u96 96),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨(R u121 Z2125 121),Z6750,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u126 Z3209 126),(R Z7456 u104 104),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z700,(R (R Z5035 u63 63) u127 127),Z700,Z700⟩,⟨(R Z1498 u85 85),(R (R (R Z5810 u63 63) u115 115) u127 127),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2347,(R (R Z6874 u104 104) u108 108),Z2347,Z2347⟩,⟨Z3503,Z7591,Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3563,(R Z7634 u85 85),(R u1 Z14 1)⟩,⟨(R u71 Z742 71),(R Z5076 u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1600 u96 96),(R (R Z5861 u63 63) u127 127),(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨Z2429,Z6898,Z2429,Z2429⟩⟩,⟨⟨Z268,Z3756,(R Z7846 u104 104),Z268⟩,⟨(R (R Z968 u84 84) u115 115),(R (R Z5267 u63 63) u127 127),(R (R Z968 u84 84) u115 115),(R (R Z968 u84 84) u115 115)⟩,⟨Z1818,Z6236,Z1818,Z1818⟩,⟨Z2667,Z7074,Z2667,Z2667⟩⟩,⟨⟨(R u65 Z422 65),Z4291,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u7 Z1148 7),Z5473,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1968,(R Z6552 u104 104),Z1968,Z1968⟩,⟨Z2908,(R Z7295 u85 85),Z2908,Z2908⟩⟩,⟨⟨Z618,(R (R (R Z4708 u63 63) u115 115) u127 127),Z618,Z618⟩,⟨Z1352,(R (R Z5638 u96 96) u115 115),Z1352,Z1352⟩,⟨(R u35 Z2191 35),(R Z6801 u104 104),(R u35 Z2191 35),(R u35 Z2191 35)⟩,⟨Z3372,(R Z7503 u85 85),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3609,Z7695,(R u65 Z30 65)⟩,⟨(R u76 Z791 76),(R Z5112 u84 84),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R u35 (R u1 Z1672 1) 35),Z6000,(R u35 (R u1 Z1672 1) 35),(R u35 (R u1 Z1672 1) 35)⟩,⟨(R u64 Z2464 64),(R Z6928 u108 108),(R u64 Z2464 64),(R u64 Z2464 64)⟩⟩,⟨⟨(R u7 Z304 7),Z3805,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z985,Z5320,Z985,Z985⟩,⟨Z1834,(R Z6304 u85 85),Z1834,Z1834⟩,⟨Z2719,(R Z7123 u104 104),Z2719,Z2719⟩⟩,⟨⟨Z476,(R Z4372 u96 96),Z476,Z476⟩,⟨Z1203,(R Z5513 u96 96),Z1203,Z1203⟩,⟨(R u35 (R u7 Z1995 7) 35),Z6672,(R u35 (R u7 Z1995 7) 35),(R u35 (R u7 Z1995 7) 35)⟩,⟨(R u121 Z2958 121),(R Z7337 u85 85),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z649,(R (R Z4936 u63 63) u127 127),Z649,Z649⟩,⟨Z1387,(R (R Z5704 u63 63) u127 127),Z1387,Z1387⟩,⟨(R Z2241 u99 99),(R (R Z6824 u85 85) u104 104),(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z3422,Z7530,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3663,(R Z7737 u108 108),(R u65 Z62 65)⟩,⟨Z864,(R Z5142 u84 84),Z864,Z864⟩,⟨Z1735,Z6080,Z1735,Z1735⟩,⟨(R u121 Z2541 121),Z6962,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u71 Z327 71),Z3861,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1049,(R (R Z5389 u63 63) u127 127),Z1049,Z1049⟩,⟨Z1888,Z6396,Z1888,Z1888⟩,⟨(R u126 Z2812 126),Z7179,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R Z519 u3 3),Z4539,(R Z519 u3 3),(R Z519 u3 3)⟩,⟨(R u121 Z1265 121),Z5563,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u57 Z2089 57),(R Z6726 u104 104),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R u124 (R Z3119 u122 122) 124) u128 128),Z7408,(R (R u124 (R Z3119 u122 122) 124) u128 128),(R (R u124 (R Z3119 u122 122) 124) u128 128)⟩⟩,⟨⟨Z683,(R Z4988 u96 96),Z683,Z683⟩,⟨Z1447,(R (R Z5778 u63 63) u127 127),Z1447,Z1447⟩,⟨Z2323,Z6847,Z2323,Z2323⟩,⟨Z3469,(R Z7567 u85 85),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R (R Z162 u3 3) u12 12),Z3712,(R Z7789 u104 104),(R (R Z162 u3 3) u12 12)⟩,⟨(R Z913 u84 84),(R Z5187 u84 84),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1758,Z6168,Z1758,Z1758⟩,⟨Z2605,(R (R Z7027 u104 104) u108 108),Z2605,Z2605⟩⟩,⟨⟨(R u7 Z343 7),(R Z4166 u84 84),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1121,(R Z5426 u115 115),Z1121,Z1121⟩,⟨Z1921,(R Z6464 u85 85),Z1921,Z1921⟩,⟨Z2854,Z7239,Z2854,Z2854⟩⟩,⟨⟨(R u76 Z586 76),Z4639,(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R (R Z1314 u30 30) u58 58),(R Z5609 u96 96),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨Z2136,Z6755,Z2136,Z2136⟩,⟨(R u64 (R u62 Z3280 62) 64),(R Z7464 u108 108),(R u64 (R u62 Z3280 62) 64),(R u64 (R u62 Z3280 62) 64)⟩⟩,⟨⟨Z704,(R (R Z5041 u63 63) u127 127),Z704,Z704⟩,⟨(R u126 Z1536 126),(R (R Z5822 u63 63) u127 127),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u126 Z2384 126),(R Z6878 u108 108),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3512,Z7595,Z3512,Z3512⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u3 3),Z3569,(R Z7659 u85 85),(R (R u1 Z18 1) u3 3)⟩,⟨(R u71 Z749 71),(R (R (R Z5087 u63 63) u84 84) u127 127),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R Z1604 u96 96) u127 127),(R (R Z5870 u63 63) u127 127),(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨Z2440,Z6904,Z2440,Z2440⟩⟩,⟨⟨Z286,Z3776,Z286,Z286⟩,⟨Z973,(R (R Z5284 u63 63) u127 127),Z973,Z973⟩,⟨(R u35 Z1822 35),Z6252,(R u35 Z1822 35),(R u35 Z1822 35)⟩,⟨Z2676,Z7084,Z2676,Z2676⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4312 u63 63) u127 127),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u71 Z1165 71),Z5481,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z1973 u104 104),Z6580,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R Z2926 u128 128),(R Z7303 u108 108),(R Z2926 u128 128),(R Z2926 u128 128)⟩⟩,⟨⟨Z624,(R (R Z4727 u63 63) u127 127),Z624,Z624⟩,⟨Z1364,(R (R Z5644 u96 96) u115 115),Z1364,Z1364⟩,⟨(R u35 Z2198 35),Z6807,(R u35 Z2198 35),(R u35 Z2198 35)⟩,⟨Z3378,(R Z7509 u85 85),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3620,(R Z7707 u104 104),(R u65 Z34 65)⟩,⟨(R Z808 u96 96),(R (R Z5118 u84 84) u96 96),(R Z808 u96 96),(R Z808 u96 96)⟩,⟨(R u65 Z1695 65),Z6020,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u64 Z2474 64),Z6938,(R u64 Z2474 64),(R u64 Z2474 64)⟩⟩,⟨⟨(R u7 Z310 7),Z3818,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z989,Z5333,Z989,Z989⟩,⟨Z1838,Z6328,Z1838,Z1838⟩,⟨(R (R Z2744 u54 54) u61 61),Z7137,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u76 Z480 76),Z4408,(R u76 Z480 76),(R u76 Z480 76)⟩,⟨Z1212,(R Z5518 u96 96),Z1212,Z1212⟩,⟨(R u71 Z2019 71),(R Z6688 u104 104),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2962 121),Z7359,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z653,(R (R Z4951 u63 63) u127 127),Z653,Z653⟩,⟨Z1391,(R (R Z5731 u63 63) u127 127),Z1391,Z1391⟩,⟨Z2253,Z6831,Z2253,Z2253⟩,⟨Z3428,(R Z7541 u104 104),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3674,(R Z7744 u108 108),(R u65 Z66 65)⟩,⟨Z882,(R (R (R Z5156 u63 63) u84 84) u127 127),Z882,Z882⟩,⟨Z1743,Z6104,Z1743,Z1743⟩,⟨Z2560,(R Z6976 u85 85),Z2560,Z2560⟩⟩,⟨⟨(R u71 Z331 71),Z3881,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1082,(R Z5398 u115 115),Z1082,Z1082⟩,⟨Z1897,Z6412,Z1897,Z1897⟩,⟨(R u126 Z2818 126),(R Z7203 u85 85),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u76 Z525 76),Z4575,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R u121 Z1274 121),(R Z5577 u115 115),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u57 Z2100 57),Z6733,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u126 (R u121 Z3155 121) 126),(R Z7419 u108 108),(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨Z687,Z5008,Z687,Z687⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5791 u115 115),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2332,Z6853,Z2332,Z2332⟩,⟨Z3475,Z7579,Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u76 Z182 76),Z3727,Z7794,(R u76 Z182 76)⟩,⟨Z917,Z5199,Z917,Z917⟩,⟨Z1762,Z6184,Z1762,Z1762⟩,⟨(R Z2611 u122 122),Z7042,(R Z2611 u122 122),(R Z2611 u122 122)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4179 u84 84),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1126 u85 85),(R Z5431 u96 96),(R Z1126 u85 85),(R Z1126 u85 85)⟩,⟨Z1925,(R Z6484 u85 85),Z1925,Z1925⟩,⟨(R Z2874 u115 115),Z7251,(R Z2874 u115 115),(R Z2874 u115 115)⟩⟩,⟨⟨(R (R u76 Z595 76) u108 108),Z4651,(R (R u76 Z595 76) u108 108),(R (R u76 Z595 76) u108 108)⟩,⟨Z1328,(R Z5618 u96 96),Z1328,Z1328⟩,⟨(R (R Z2159 u46 46) u58 58),Z6763,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3321,(R Z7483 u108 108),Z3321,Z3321⟩⟩,⟨⟨(R u7 Z713 7),(R (R (R Z5050 u63 63) u115 115) u127 127),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1547 u96 96),(R (R (R Z5831 u63 63) u115 115) u127 127),(R Z1547 u96 96),(R Z1547 u96 96)⟩,⟨(R u126 Z2391 126),Z6885,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3521,(R Z7601 u108 108),Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3575,(R Z7676 u85 85),(R u65 Z22 65)⟩,⟨Z761,(R Z5093 u84 84),Z761,Z761⟩,⟨Z1614,Z5968,Z1614,Z1614⟩,⟨(R Z2451 u127 127),(R Z6913 u108 108),(R Z2451 u127 127),(R Z2451 u127 127)⟩⟩,⟨⟨Z292,Z3783,Z292,Z292⟩,⟨Z977,Z5300,Z977,Z977⟩,⟨(R u35 Z1826 35),Z6272,(R u35 Z1826 35),(R u35 Z1826 35)⟩,⟨(R Z2687 u60 60),Z7093,(R Z2687 u60 60),(R Z2687 u60 60)⟩⟩,⟨⟨Z459,Z4343,Z459,Z459⟩,⟨(R Z1177 u85 85),(R (R Z5498 u63 63) u127 127),(R Z1177 u85 85),(R Z1177 u85 85)⟩,⟨Z1977,Z6596,Z1977,Z1977⟩,⟨(R u57 Z2945 57),(R Z7315 u104 104),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z631,(R Z4909 u84 84),Z631,Z631⟩,⟨Z1373,(R (R (R Z5651 u63 63) u96 96) u127 127),Z1373,Z1373⟩,⟨(R u35 Z2207 35),Z6812,(R u35 Z2207 35),(R u35 Z2207 35)⟩,⟨Z3385,Z7516,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3641,(R Z7724 u104 104),(R u1 Z38 1)⟩,⟨(R u1 Z823 1),(R (R (R (R Z5126 u63 63) u84 84) u96 96) u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1712,Z6036,Z1712,Z1712⟩,⟨(R (R Z2504 u104 104) u128 128),(R Z6947 u85 85),(R (R Z2504 u104 104) u128 128),(R (R Z2504 u104 104) u128 128)⟩⟩,⟨⟨(R u71 Z318 71),Z3825,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z994,(R Z5346 u96 96),Z994,Z994⟩,⟨(R (R Z1867 u99 99) u104 104),Z6344,(R (R Z1867 u99 99) u104 104),(R (R Z1867 u99 99) u104 104)⟩,⟨(R Z2769 u85 85),(R Z7148 u108 108),(R Z2769 u85 85),(R Z2769 u85 85)⟩⟩,⟨⟨Z485,(R (R Z4420 u63 63) u127 127),Z485,Z485⟩,⟨(R Z1231 u84 84),Z5534,(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2042,Z6708,Z2042,Z2042⟩,⟨(R u57 Z3032 57),(R (R Z7388 u104 104) u108 108),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z4966 u96 96),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1395,(R (R (R Z5746 u63 63) u115 115) u127 127),Z1395,Z1395⟩,⟨(R (R Z2268 u12 12) u60 60),Z6837,(R (R Z2268 u12 12) u60 60),(R (R Z2268 u12 12) u60 60)⟩,⟨Z3445,Z7554,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3689,(R Z7762 u104 104),(R u65 Z70 65)⟩,⟨Z897,(R (R (R Z5164 u63 63) u84 84) u127 127),Z897,Z897⟩,⟨Z1750,Z6120,Z1750,Z1750⟩,⟨(R Z2584 u58 58),(R Z6987 u104 104),(R Z2584 u58 58),(R Z2584 u58 58)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4119 u63 63) u127 127),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R (R Z5411 u63 63) u115 115) u127 127),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1903,(R Z6432 u104 104),Z1903,Z1903⟩,⟨Z2828,Z7217,Z2828,Z2828⟩⟩,⟨⟨(R u76 Z573 76),(R (R Z4587 u63 63) u127 127),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R u121 Z1280 121),(R (R Z5583 u63 63) u127 127),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 Z2117 121),(R Z6743 u104 104),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 Z3198 126),(R Z7440 u108 108),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z693,Z5022,Z693,Z693⟩,⟨Z1485,(R Z5797 u115 115),Z1485,Z1485⟩,⟨Z2342,(R Z6859 u108 108),Z2342,Z2342⟩,⟨Z3495,Z7586,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3737,(R Z7812 u108 108),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z940 u3 3),(R Z5222 u96 96),(R Z940 u3 3),(R Z940 u3 3)⟩,⟨(R u35 Z1770 35),Z6200,(R u35 Z1770 35),(R u35 Z1770 35)⟩,⟨(R u35 Z2623 35),Z7055,(R u35 Z2623 35),(R u35 Z2623 35)⟩⟩,⟨⟨(R Z386 u104 104),Z4199,(R Z386 u104 104),(R Z386 u104 104)⟩,⟨(R u7 Z1132 7),(R Z5437 u96 96),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R Z1945 u46 46) u54 54),Z6504,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z2878,Z7256,Z2878,Z2878⟩⟩,⟨⟨Z599,(R (R Z4671 u63 63) u127 127),Z599,Z599⟩,⟨(R Z1338 u122 122),(R Z5626 u96 96),(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨Z2171,Z6770,Z2171,Z2171⟩,⟨Z3326,Z7490,Z3326,Z3326⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z5060 u84 84) u96 96),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1556,(R (R Z5842 u63 63) u127 127),Z1556,Z1556⟩,⟨Z2401,(R Z6889 u85 85),Z2401,Z2401⟩,⟨Z3527,(R (R Z7623 u104 104) u108 108),Z3527,Z3527⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3547,(R Z7628 u108 108),(R u1 Z7 1)⟩,⟨(R u71 Z736 71),(R Z5069 u84 84),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R Z1579 u63 63),(R Z5854 u115 115),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R Z2426 u63 63),Z6895,(R Z2426 u63 63),(R Z2426 u63 63)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3752,(R (R Z7843 u104 104) u108 108),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z964 u84 84),(R Z5241 u96 96),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u35 (R Z1788 u3 3) 35),Z6224,(R u35 (R Z1788 u3 3) 35),(R u35 (R Z1788 u3 3) 35)⟩,⟨(R u35 Z2633 35),Z7068,(R u35 Z2633 35),(R u35 Z2633 35)⟩⟩,⟨⟨(R u65 Z415 65),Z4243,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u7 Z1143 7),(R (R Z5463 u63 63) u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1957,Z6532,Z1957,Z1957⟩,⟨(R u64 Z2896 64),(R (R Z7283 u104 104) u108 108),(R u64 Z2896 64),(R u64 Z2896 64)⟩⟩,⟨⟨Z609,(R (R Z4692 u63 63) u127 127),Z609,Z609⟩,⟨Z1346,(R (R Z5633 u96 96) u115 115),Z1346,Z1346⟩,⟨(R Z2187 u122 122),Z6793,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨Z3355,Z7499,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3594,(R Z7692 u104 104),(R u65 Z27 65)⟩,⟨(R Z783 u12 12),(R Z5106 u84 84),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1659,Z5988,Z1659,Z1659⟩,⟨Z2461,Z6923,Z2461,Z2461⟩⟩,⟨⟨Z297,Z3799,Z297,Z297⟩,⟨Z982,Z5313,Z982,Z982⟩,⟨Z1831,Z6292,Z1831,Z1831⟩,⟨(R u124 Z2706 124),Z7105,(R u124 Z2706 124),(R u124 Z2706 124)⟩⟩,⟨⟨(R u76 Z469 76),(R (R Z4367 u63 63) u127 127),(R u76 Z469 76),(R u76 Z469 76)⟩,⟨Z1195,(R Z5509 u96 96),Z1195,Z1195⟩,⟨(R u35 (R u7 Z1990 7) 35),(R Z6656 u104 104),(R u35 (R u7 Z1990 7) 35),(R u35 (R u7 Z1990 7) 35)⟩,⟨(R u121 Z2955 121),(R Z7328 u108 108),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z644,Z4922,Z644,Z644⟩,⟨Z1384,(R (R Z5692 u63 63) u127 127),Z1384,Z1384⟩,⟨(R Z2238 u108 108),(R Z6818 u85 85),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3413,Z7522,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3649,Z7733,(R u1 Z43 1)⟩,⟨(R u65 Z851 65),(R Z5134 u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1729,(R Z6056 u85 85),Z1729,Z1729⟩,⟨(R u57 Z2512 57),Z6956,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨(R u71 Z324 71),Z3840,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1044,(R (R Z5372 u63 63) u127 127),Z1044,Z1044⟩,⟨Z1877,Z6372,Z1877,Z1877⟩,⟨(R u126 Z2806 126),(R Z7165 u104 104),(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R (R Z515 u3 3) u12 12),(R (R (R Z4467 u63 63) u96 96) u127 127),(R (R Z515 u3 3) u12 12),(R (R Z515 u3 3) u12 12)⟩,⟨(R u57 Z1239 57),Z5559,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2055,Z6716,Z2055,Z2055⟩,⟨(R u121 Z3060 121),Z7401,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z680,(R Z4983 u96 96),Z680,Z680⟩,⟨(R u124 Z1424 124),(R (R Z5767 u63 63) u127 127),(R u124 Z1424 124),(R u124 Z1424 124)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z6843 u104 104),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3455,(R Z7561 u108 108),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3696,(R Z7783 u108 108),(R u71 (R u65 Z126 65) 71)⟩,⟨Z910,(R Z5180 u84 84),Z910,Z910⟩,⟨Z1755,(R Z6152 u104 104),Z1755,Z1755⟩,⟨Z2598,Z7007,Z2598,Z2598⟩⟩,⟨⟨(R u7 Z340 7),(R Z4147 u84 84),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1116,Z5420,Z1116,Z1116⟩,⟨Z1918,(R Z6452 u85 85),Z1918,Z1918⟩,⟨Z2848,Z7224,Z2848,Z2848⟩⟩,⟨⟨(R u76 Z580 76),Z4623,(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R (R Z1311 u30 30) u58 58),(R Z5605 u96 96),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨(R u121 Z2126 121),Z6751,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R u126 (R Z3210 u122 122) 126) u128 128),(R Z7457 u108 108),(R (R u126 (R Z3210 u122 122) 126) u128 128),(R (R u126 (R Z3210 u122 122) 126) u128 128)⟩⟩,⟨⟨Z701,Z5036,Z701,Z701⟩,⟨(R Z1499 u85 85),(R (R Z5813 u63 63) u127 127),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u126 Z2377 126),(R Z6875 u104 104),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3505,(R Z7592 u104 104),Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3564,(R Z7637 u85 85),(R u1 Z15 1)⟩,⟨(R u71 Z745 71),(R Z5079 u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R Z1601 u96 96) u127 127),(R Z5863 u115 115),(R (R Z1601 u96 96) u127 127),(R (R Z1601 u96 96) u127 127)⟩,⟨Z2432,Z6899,Z2432,Z2432⟩⟩,⟨⟨Z269,Z3757,(R Z7849 u108 108),Z269⟩,⟨(R Z969 u115 115),(R (R Z5276 u63 63) u127 127),(R Z969 u115 115),(R Z969 u115 115)⟩,⟨(R u35 Z1819 35),Z6240,(R u35 Z1819 35),(R u35 Z1819 35)⟩,⟨Z2669,(R Z7077 u104 104),Z2669,Z2669⟩⟩,⟨⟨(R u65 Z424 65),Z4302,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u7 Z1149 7),Z5474,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z1969,(R Z6556 u108 108),Z1969,Z1969⟩,⟨Z2911,Z7298,Z2911,Z2911⟩⟩,⟨⟨Z620,Z4711,Z620,Z620⟩,⟨Z1358,(R Z5639 u96 96),Z1358,Z1358⟩,⟨Z2193,(R Z6802 u108 108),Z2193,Z2193⟩,⟨Z3373,(R Z7504 u85 85),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3610,Z7696,(R u65 Z31 65)⟩,⟨(R u76 Z795 76),(R (R (R Z5114 u63 63) u84 84) u127 127),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R u35 (R u1 Z1674 1) 35),Z6008,(R u35 (R u1 Z1674 1) 35),(R u35 (R u1 Z1674 1) 35)⟩,⟨(R u64 Z2471 64),Z6932,(R u64 Z2471 64),(R u64 Z2471 64)⟩⟩,⟨⟨(R u7 Z306 7),Z3806,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z986,Z5324,Z986,Z986⟩,⟨Z1835,Z6308,Z1835,Z1835⟩,⟨Z2735,(R Z7124 u108 108),Z2735,Z2735⟩⟩,⟨⟨(R u76 Z477 76),Z4380,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1205,(R Z5514 u96 96),Z1205,Z1205⟩,⟨(R u35 (R u7 Z1996 7) 35),(R (R Z6676 u104 104) u108 108),(R u35 (R u7 Z1996 7) 35),(R u35 (R u7 Z1996 7) 35)⟩,⟨(R u121 Z2959 121),(R (R Z7338 u85 85) u104 104),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z650,(R Z4939 u96 96),Z650,Z650⟩,⟨Z1388,(R (R Z5706 u63 63) u127 127),Z1388,Z1388⟩,⟨Z2243,(R (R Z6825 u85 85) u108 108),Z2243,Z2243⟩,⟨Z3424,(R Z7534 u104 104),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3665,Z7738,(R u65 Z63 65)⟩,⟨Z875,(R (R (R Z5147 u63 63) u84 84) u127 127),Z875,Z875⟩,⟨Z1739,(R Z6084 u104 104),Z1739,Z1739⟩,⟨(R u121 Z2542 121),(R Z6966 u104 104),(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u71 Z328 71),Z3866,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1076,Z5390,Z1076,Z1076⟩,⟨Z1893,Z6400,Z1893,Z1893⟩,⟨(R u126 Z2813 126),(R Z7197 u104 104),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u76 Z520 76),Z4543,(R u76 Z520 76),(R u76 Z520 76)⟩,⟨(R u121 Z1268 121),(R (R Z5565 u63 63) u127 127),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u57 Z2091 57),(R Z6727 u108 108),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R (R u124 (R (R Z3120 u108 108) u122 122) 124) u128 128),Z7409,(R (R u124 (R (R Z3120 u108 108) u122 122) 124) u128 128),(R (R u124 (R (R Z3120 u108 108) u122 122) 124) u128 128)⟩⟩,⟨⟨Z684,(R (R (R Z4990 u63 63) u96 96) u127 127),Z684,Z684⟩,⟨Z1458,(R (R (R Z5782 u63 63) u115 115) u127 127),Z1458,Z1458⟩,⟨Z2325,Z6848,Z2325,Z2325⟩,⟨Z3470,(R Z7568 u85 85),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R (R Z163 u3 3) u12 12),Z3713,(R Z7791 u108 108),(R (R Z163 u3 3) u12 12)⟩,⟨(R Z914 u84 84),(R (R (R Z5189 u63 63) u84 84) u127 127),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z1759,Z6172,Z1759,Z1759⟩,⟨(R Z2607 u122 122),(R Z7028 u104 104),(R Z2607 u122 122),(R Z2607 u122 122)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4167 u84 84),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1123 u85 85),Z5427,(R Z1123 u85 85),(R Z1123 u85 85)⟩,⟨Z1922,(R Z6472 u85 85),Z1922,Z1922⟩,⟨Z2855,(R Z7243 u104 104),Z2855,Z2855⟩⟩,⟨⟨(R u76 Z589 76),Z4640,(R u76 Z589 76),(R u76 Z589 76)⟩,⟨Z1316,(R Z5610 u96 96),Z1316,Z1316⟩,⟨Z2145,Z6758,Z2145,Z2145⟩,⟨Z3317,Z7465,Z3317,Z3317⟩⟩,⟨⟨Z705,Z5044,Z705,Z705⟩,⟨(R u126 Z1544 126),(R (R Z5827 u63 63) u127 127),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u126 Z2386 126),(R Z6879 u108 108),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3515,Z7596,Z3515,Z3515⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3570,(R (R Z7673 u85 85) u104 104),(R u65 Z19 65)⟩,⟨(R u71 Z751 71),(R (R Z5089 u84 84) u96 96),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1605 u127 127),Z5956,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R Z2448 u127 127),(R Z6905 u85 85),(R Z2448 u127 127),(R Z2448 u127 127)⟩⟩,⟨⟨Z287,Z3778,Z287,Z287⟩,⟨Z974,(R (R Z5291 u63 63) u127 127),Z974,Z974⟩,⟨(R u35 Z1823 35),Z6256,(R u35 Z1823 35),(R u35 Z1823 35)⟩,⟨Z2679,(R Z7090 u104 104),Z2679,Z2679⟩⟩,⟨⟨(R u65 Z431 65),(R Z4319 u96 96),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u71 Z1172 71),(R (R Z5487 u63 63) u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z1974 u104 104),(R Z6584 u104 104),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R (R Z2928 u104 104) u128 128),Z7307,(R (R Z2928 u104 104) u128 128),(R (R Z2928 u104 104) u128 128)⟩⟩,⟨⟨Z625,(R Z4904 u84 84),Z625,Z625⟩,⟨Z1365,(R (R (R (R Z5646 u63 63) u96 96) u115 115) u127 127),Z1365,Z1365⟩,⟨(R u35 Z2200 35),Z6808,(R u35 Z2200 35),(R u35 Z2200 35)⟩,⟨Z3380,Z7512,Z3380,Z3380⟩⟩⟩,⟨⟨⟨Z35,Z3632,(R Z7708 u108 108),Z35⟩,⟨Z811,(R (R Z5119 u84 84) u96 96),Z811,Z811⟩,⟨(R u65 Z1703 65),Z6024,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2484,(R Z6941 u104 104),Z2484,Z2484⟩⟩,⟨⟨(R u7 Z314 7),Z3821,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z990,(R (R Z5339 u63 63) u127 127),Z990,Z990⟩,⟨Z1860,(R Z6332 u104 104),Z1860,Z1860⟩,⟨Z2757,(R Z7140 u104 104),Z2757,Z2757⟩⟩,⟨⟨(R u76 Z481 76),Z4411,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1224,(R (R (R Z5520 u63 63) u96 96) u127 127),Z1224,Z1224⟩,⟨(R u71 Z2023 71),(R Z6692 u108 108),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2963 121),(R Z7366 u108 108),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z654,(R Z4953 u96 96),Z654,Z654⟩,⟨Z1392,Z5734,Z1392,Z1392⟩,⟨(R Z2264 u12 12),Z6833,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3430,Z7543,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3675,(R (R Z7759 u104 104) u108 108),(R u65 Z67 65)⟩,⟨Z885,(R Z5157 u84 84),Z885,Z885⟩,⟨Z1744,Z6108,Z1744,Z1744⟩,⟨Z2576,(R Z6979 u85 85),Z2576,Z2576⟩⟩,⟨⟨(R u71 Z332 71),(R Z4050 u84 84),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1088,(R (R Z5402 u63 63) u127 127),Z1088,Z1088⟩,⟨Z1898,Z6416,Z1898,Z1898⟩,⟨Z2821,Z7204,Z2821,Z2821⟩⟩,⟨⟨(R u76 Z526 76),Z4578,(R u76 Z526 76),(R u76 Z526 76)⟩,⟨(R u121 Z1276 121),(R Z5578 u115 115),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u57 Z2102 57),Z6734,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z7428 u85 85),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z689,(R (R Z5011 u63 63) u127 127),Z689,Z689⟩,⟨(R (R Z1470 u30 30) u61 61),Z5792,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2334,Z6854,Z2334,Z2334⟩,⟨Z3477,Z7582,Z3477,Z3477⟩⟩⟩,⟨⟨⟨(R u76 Z185 76),Z3729,(R (R Z7808 u104 104) u108 108),(R u76 Z185 76)⟩,⟨Z919,Z5201,Z919,Z919⟩,⟨Z1763,(R Z6188 u85 85),Z1763,Z1763⟩,⟨(R Z2612 u122 122),(R Z7048 u104 104),(R Z2612 u122 122),(R Z2612 u122 122)⟩⟩,⟨⟨(R u71 Z365 71),(R (R (R Z4186 u63 63) u84 84) u127 127),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R Z1127 u85 85),(R Z5432 u96 96),(R Z1127 u85 85),(R Z1127 u85 85)⟩,⟨Z1928,(R Z6488 u85 85),Z1928,Z1928⟩,⟨(R Z2875 u127 127),(R Z7252 u104 104),(R Z2875 u127 127),(R Z2875 u127 127)⟩⟩,⟨⟨(R (R u76 Z596 76) u108 108),Z4659,(R (R u76 Z596 76) u108 108),(R (R u76 Z596 76) u108 108)⟩,⟨Z1331,(R Z5622 u96 96),Z1331,Z1331⟩,⟨(R (R Z2161 u46 46) u58 58),Z6764,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3322,(R Z7484 u108 108),Z3322,Z3322⟩⟩,⟨⟨(R u7 Z714 7),Z5051,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1553,Z5832,Z1553,Z1553⟩,⟨(R u126 Z2393 126),Z6886,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3522,Z7602,Z3522,Z3522⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3585,(R (R (R Z7678 u85 85) u104 104) u108 108),(R u65 Z23 65)⟩,⟨Z774,(R Z5094 u84 84),Z774,Z774⟩,⟨(R u64 Z1615 64),Z5972,(R u64 Z1615 64),(R u64 Z1615 64)⟩,⟨(R Z2452 u127 127),Z6918,(R Z2452 u127 127),(R Z2452 u127 127)⟩⟩,⟨⟨Z293,Z3784,Z293,Z293⟩,⟨Z978,(R (R Z5302 u63 63) u127 127),Z978,Z978⟩,⟨(R u35 Z1827 35),(R Z6276 u104 104),(R u35 Z1827 35),(R u35 Z1827 35)⟩,⟨Z2689,Z7096,Z2689,Z2689⟩⟩,⟨⟨(R Z461 u12 12),Z4347,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1182,(R Z5499 u115 115),Z1182,Z1182⟩,⟨(R u7 Z1981 7),Z6600,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z2946 57),Z7318,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z632,(R Z4914 u84 84),Z632,Z632⟩,⟨Z1374,Z5673,Z1374,Z1374⟩,⟨Z2228,(R Z6813 u104 104),Z2228,Z2228⟩,⟨Z3386,(R Z7517 u104 104),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3642,(R Z7726 u104 104),(R u1 Z39 1)⟩,⟨Z833,(R Z5127 u84 84),Z833,Z833⟩,⟨Z1713,Z6040,Z1713,Z1713⟩,⟨(R (R (R Z2505 u104 104) u108 108) u128 128),Z6948,(R (R (R Z2505 u104 104) u108 108) u128 128),(R (R (R Z2505 u104 104) u108 108) u128 128)⟩⟩,⟨⟨(R u71 Z319 71),Z3830,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z995,(R (R Z5347 u96 96) u115 115),Z995,Z995⟩,⟨(R (R Z1868 u99 99) u108 108),Z6348,(R (R Z1868 u99 99) u108 108),(R (R Z1868 u99 99) u108 108)⟩,⟨(R Z2770 u85 85),Z7149,(R Z2770 u85 85),(R Z2770 u85 85)⟩⟩,⟨⟨Z486,(R Z4427 u96 96),Z486,Z486⟩,⟨(R Z1232 u96 96),(R (R Z5541 u63 63) u127 127),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2047,Z6712,Z2047,Z2047⟩,⟨(R u57 Z3033 57),(R Z7392 u108 108),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4968,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1396,(R (R Z5749 u63 63) u127 127),Z1396,Z1396⟩,⟨Z2295,Z6838,Z2295,Z2295⟩,⟨Z3446,(R (R Z7557 u104 104) u108 108),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3690,(R Z7764 u108 108),(R u65 Z71 65)⟩,⟨Z899,(R Z5165 u84 84),Z899,Z899⟩,⟨Z1751,(R Z6124 u85 85),Z1751,Z1751⟩,⟨(R (R Z2585 u54 54) u58 58),Z6992,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4120 u63 63) u127 127),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R Z1102 u30 30) u54 54),(R (R Z5414 u63 63) u127 127),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1905,(R Z6436 u108 108),Z1905,Z1905⟩,⟨Z2832,Z7218,Z2832,Z2832⟩⟩,⟨⟨(R u76 Z574 76),Z4595,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1282,(R (R Z5585 u63 63) u127 127),Z1282,Z1282⟩,⟨(R u121 Z2119 121),(R Z6744 u108 108),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 Z3199 126),Z7444,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z695,(R (R Z5028 u63 63) u127 127),Z695,Z695⟩,⟨(R Z1495 u85 85),(R (R Z5801 u63 63) u127 127),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2344,Z6861,Z2344,Z2344⟩,⟨Z3498,Z7587,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3738,(R Z7813 u108 108),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z941 u3 3),Z5227,(R Z941 u3 3),(R Z941 u3 3)⟩,⟨(R u35 Z1771 35),Z6204,(R u35 Z1771 35),(R u35 Z1771 35)⟩,⟨(R u35 Z2625 35),Z7059,(R u35 Z2625 35),(R u35 Z2625 35)⟩⟩,⟨⟨Z387,Z4211,Z387,Z387⟩,⟨(R u7 Z1135 7),(R (R Z5438 u96 96) u115 115),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R Z1948 u46 46) u54 54),Z6512,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z2884,Z7259,Z2884,Z2884⟩⟩,⟨⟨Z602,Z4679,Z602,Z602⟩,⟨(R Z1339 u122 122),(R (R Z5627 u96 96) u115 115),(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨Z2180,(R Z6774 u104 104),Z2180,Z2180⟩,⟨Z3328,Z7491,Z3328,Z3328⟩⟩,⟨⟨(R u7 Z722 7),(R Z5063 u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1558,(R (R (R Z5846 u63 63) u115 115) u127 127),Z1558,Z1558⟩,⟨Z2402,Z6890,Z2402,Z2402⟩,⟨Z3531,(R Z7624 u104 104),Z3531,Z3531⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41627 ok41627)
