import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H3_R1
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
private def s32178 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 117657073008692) (lf 90117) (lf 90117)) (node (lf 29139809902627) (lf 105557948629044) (lf 29139809902627) (lf 29139809902627)) (node (lf 14027415693) (lf 891813890416492552) (lf 14027415693) (lf 14027415693)) (node (lf 16577781975) (lf 972886381901168672) (lf 16577781975) (lf 16577781975))) (node (node (lf 106507) (lf 136348502524000) (lf 106507) (lf 106507)) (node (lf 4228243499) (lf 9371909859828724056118) (lf 4228243499) (lf 4228243499)) (node (lf 12618104419007622332438) (lf 7305631306099873546252) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3326231) (lf 972881984928333872) (lf 3326231) (lf 3326231))) (node (node (lf 1204243) (lf 105559559241756) (lf 1204243) (lf 1204243)) (node (lf 101717107859607) (lf 1144040757645852756) (lf 101717107859607) (lf 101717107859607)) (node (lf 15504007331) (lf 7674593213570546450452) (lf 15504007331) (lf 15504007331)) (lf 3293521)) (node (node (lf 10404098780955983101962) (lf 963870381587218472) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 106115288670369) (lf 6124994647185017716744) (lf 106115288670369) (lf 106115288670369)) (node (lf 110621361578709332567638062) (lf 972885281718435862) (lf 110621361578709332567638062) (lf 110621361578709332567638062)) (lf 3506559))) (node (node (node (lf 1204359) (lf 100064618512438) (lf 1204359) (lf 1204359)) (node (lf 88859811120685952352403462) (lf 136347495497780) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 7449731147) (lf 8191237149027105013768) (lf 7449731147) (lf 7449731147)) (node (lf 1720444884563640382) (lf 891813892295540772) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 139275) (lf 117653515862044) (lf 139275) (lf 139275)) (node (lf 1450033) (lf 9150548936441364922432) (lf 1450033) (lf 1450033)) (node (lf 9076798002144061571270) (lf 7010555458514021908492) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3260711) (lf 891820490707484740) (lf 3260711) (lf 3260711))) (node (node (lf 14161240211) (lf 6443139100) (lf 14161240211) (lf 14161240211)) (node (lf 16711622839) (lf 126450683084890) (lf 16711622839) (lf 16711622839)) (node (lf 15504007335) (lf 118759605043220) (lf 15504007335) (lf 15504007335)) (lf 3162463)) (node (node (lf 2214846487) (lf 136347495645224) (lf 2214846487) (lf 2214846487)) (node (lf 15235342531) (lf 7674539163777948139528) (lf 15235342531) (lf 15235342531)) (node (lf 9372026984762366017742) (lf 7305631313796454940698) (lf 9372026984762366017742) (lf 9372026984762366017742)) (lf 105562444922908))) (node (node (node (lf 2483134469) (lf 6443040775) (lf 2483134469) (lf 2483134469)) (node (lf 10994466657705893576714) (lf 1144031961552699444) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 62127843434569) (lf 5903624713299868942348) (lf 62127843434569) (lf 62127843434569)) (node (lf 3285391) (lf 972874287675736102) (lf 3285391) (lf 3285391))) (node (node (lf 1302667) (lf 1035922479140667420) (lf 1302667) (lf 1302667)) (node (lf 106114751766673) (lf 126450682986568) (lf 106114751766673) (lf 106114751766673)) (node (lf 69825498701915) (lf 8781541968785162420236) (lf 69825498701915) (lf 69825498701915)) (node (lf 3391797) (lf 130856380727406) (lf 3391797) (lf 3391797))) (node (node (lf 10256777044239291965446) (lf 136347495645212) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 434205) (lf 9150666053121420951658) (lf 434205) (lf 434205)) (node (lf 16644964582) (lf 7231817313704694988822) (lf 16644964582) (lf 16644964582)) (lf 3162479)) (node (node (lf 12819095703) (lf 94564040212524) (lf 12819095703) (lf 12819095703)) (node (lf 56630687899719) (lf 828752500516749320) (lf 56630687899719) (lf 56630687899719)) (node (lf 132507124760752) (lf 972886381498515482) (lf 132507124760752) (lf 132507124760752)) (lf 126450682527755))) (node (node (node (lf 188423) (lf 117653784674315) (lf 188423) (lf 188423)) (node (lf 3288702989) (lf 1080992560946430004) (lf 3288702989) (lf 3288702989)) (node (lf 6107619411) (lf 7231799293808627335180) (lf 6107619411) (lf 6107619411)) (node (lf 3260685) (lf 972891879862042662) (lf 3260685) (lf 3260685))) (node (node (lf 3288473609) (lf 139646432870428) (lf 3288473609) (lf 3288473609)) (node (lf 1466531) (lf 1080990361923141704) (lf 1466531) (lf 1466531)) (node (lf 1144036915261587614) (lf 7674539170375017906196) (lf 1144036915261587614) (lf 1144036915261587614)) (node (lf 3211591) (lf 8191291226307494019142) (lf 3211591) (lf 3211591))) (node (node (lf 12416458901) (lf 1144050653250650140) (lf 12416458901) (lf 12416458901)) (node (lf 140200686117023) (lf 5903624711100845686792) (lf 140200686117023) (lf 140200686117023)) (node (lf 129207784521898) (lf 7231916392896497319958) (lf 129207784521898) (lf 129207784521898)) (lf 3252619)) (node (node (lf 2885984291) (lf 1035922479140995116) (lf 2885984291) (lf 2885984291)) (node (lf 44535120437257) (lf 6494019600652427411464) (lf 44535120437257) (lf 44535120437257)) (node (lf 8121147495) (lf 972874287273082912) (lf 8121147495) (lf 8121147495)) (lf 126452897726504)))) (node (node (node (node (lf 155659) (lf 6442876939) (lf 155659) (lf 155659)) (node (lf 94569074278532) (lf 105559559241780) (lf 94569074278532) (lf 94569074278532)) (node (lf 1712325) (lf 999900281473581064) (lf 1712325) (lf 1712325)) (node (lf 2039929) (lf 972891879459389472) (lf 2039929) (lf 2039929))) (node (node (lf 1155211) (lf 1080990363466727526) (lf 1155211) (lf 1155211)) (node (lf 7449600047) (lf 1116992771199860790) (lf 7449600047) (lf 7449600047)) (node (lf 122610110881991) (lf 8781370831999322030092) (lf 122610110881991) (lf 122610110881991)) (node (lf 3277083) (lf 972885283463266352) (lf 3277083) (lf 3277083))) (node (node (lf 5570207763) (lf 1116998268757737500) (lf 5570207763) (lf 5570207763)) (node (lf 100617327796375) (lf 1144046255204073556) (lf 100617327796375) (lf 100617327796375)) (node (lf 1613989) (lf 7231889370199221420052) (lf 1613989) (lf 1613989)) (lf 3424597)) (node (node (lf 86871821664394) (lf 1144014369366392872) (lf 86871821664394) (lf 86871821664394)) (node (lf 106115624206496) (lf 7231799291609604079624) (lf 106115624206496) (lf 106115624206496)) (node (lf 140203907735787) (lf 8191246163922941165590) (lf 140203907735787) (lf 140203907735787)) (lf 105562176487435))) (node (node (node (lf 1335435) (lf 1035927978913873974) (lf 1335435) (lf 1335435)) (node (lf 1035923583015338118) (lf 6443139124) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14027448523) (lf 972886380290555912) (lf 14027448523) (lf 14027448523)) (node (lf 140204310257855) (lf 1071957877390688292) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 385035) (lf 128649974317084) (lf 385035) (lf 385035)) (node (lf 62126769446959) (lf 1080969471202115648) (lf 62126769446959) (lf 62126769446959)) (node (lf 9076798002144061472918) (lf 8781442889593360089100) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3457321) (lf 999906881764573252) (lf 3457321) (lf 3457321))) (node (node (lf 46732801187861) (lf 136347495596060) (lf 46732801187861) (lf 46732801187861)) (node (lf 12819259547) (lf 1117019159478976602) (lf 12819259547) (lf 12819259547)) (node (lf 16577781959) (lf 7674728321559367811092) (lf 16577781959) (lf 16577781959)) (lf 3408225)) (node (node (lf 4228112411) (lf 1080990361923141672) (lf 4228112411) (lf 4228112411)) (node (lf 1613893) (lf 6493974564656153624584) (lf 1613893) (lf 1613893)) (node (lf 9372026984762097385646) (lf 7305649328194964455450) (lf 9372026984762097385646) (lf 9372026984762097385646)) (lf 9060384796))) (node (node (node (lf 9463472261) (lf 128652189450312) (lf 9463472261) (lf 9463472261)) (node (lf 11745468587) (lf 131948912263220) (lf 11745468587) (lf 11745468587)) (node (lf 12396644407632502259728) (lf 6493920523659648335884) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 3514795) (lf 909828290939273254) (lf 3514795) (lf 3514795))) (node (node (lf 1433735) (lf 1144008871808172060) (lf 1433735) (lf 1433735)) (node (lf 864788446912544912) (lf 117653784674376) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 69825498701855) (lf 8781650055176219508748) (lf 69825498701855) (lf 69825498701855)) (node (lf 3522871) (lf 972891881472655422) (lf 3522871) (lf 3522871))) (node (node (lf 14429905047) (lf 131948912312348) (lf 14429905047) (lf 14429905047)) (node (lf 69823350956087) (lf 5903588682303826657288) (lf 69823350956087) (lf 69823350956087)) (node (lf 1630363545429098570) (lf 7231844335302459260950) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 3342703)) (node (node (lf 53328528777233) (lf 1080958476085526572) (lf 53328528777233) (lf 53328528777233)) (node (lf 98531217821735768226848774) (lf 972867688592605192) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 811059) (lf 7010501426313609642016) (lf 811059) (lf 811059)) (lf 136347495137291))) (node (node (node (lf 1237127) (lf 1117010364392734806) (lf 1237127) (lf 1237127)) (node (lf 97318390243469) (lf 1144046255204073524) (lf 97318390243469) (lf 97318390243469)) (node (lf 117661905731730) (lf 828747003226963980) (lf 117661905731730) (lf 117661905731730)) (node (lf 3211535) (lf 7305703380186586021930) (lf 3211535) (lf 3211535))) (node (node (lf 5436219409) (lf 963870381587218460) (lf 5436219409) (lf 5436219409)) (node (lf 1387137825643986964) (lf 1117024657037197384) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 193520556703776) (lf 7231844334202947633172) (lf 193520556703776) (lf 193520556703776)) (node (lf 3342663) (lf 8781650087062056714310) (lf 3342663) (lf 3342663))) (node (node (lf 14564139157) (lf 1053936877918584872) (lf 14564139157) (lf 14564139157)) (node (lf 17114325151) (lf 828743704423596040) (lf 17114325151) (lf 17114325151)) (node (lf 69826572574827) (lf 8781442895090918227990) (lf 69826572574827) (lf 69826572574827)) (lf 3449251)) (node (node (lf 3422904355) (lf 8486466138791496826924) (lf 3422904355) (lf 3422904355)) (node (lf 1663051) (lf 7453250292487068925960) (lf 1663051) (lf 1663051)) (node (lf 8523800663) (lf 118759605141536) (lf 8523800663) (lf 8523800663)) (lf 136348502523944)))) (node (node (node (node (lf 548883) (lf 128649974415371) (lf 548883) (lf 548883)) (node (lf 56628540153895) (lf 1116998268757737524) (lf 56628540153895) (lf 56628540153895)) (node (lf 114362766885004) (lf 7453340364479616499720) (lf 114362766885004) (lf 114362766885004)) (node (lf 3080313) (lf 1071975469308297248) (lf 3080313) (lf 3080313))) (node (node (lf 1155085) (lf 1117024658312331376) (lf 1155085) (lf 1155085)) (node (lf 16040468655) (lf 9150666024534118629430) (lf 16040468655) (lf 16040468655)) (node (lf 119311441649815) (lf 828753600296828940) (lf 119311441649815) (lf 119311441649815)) (node (lf 3244321) (lf 999917876343980080) (lf 3244321) (lf 3244321))) (node (node (lf 10134659219) (lf 6443040796) (lf 10134659219) (lf 10134659219)) (node (lf 7010591510958326464662) (lf 1117010363385856086) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 56631493189671) (lf 7010555462912068419604) (lf 56631493189671) (lf 56631493189671)) (lf 3408215)) (node (node (lf 15944730714125) (lf 131948912115752) (lf 15944730714125) (lf 15944730714125)) (node (lf 5033730115) (lf 8191029983444245594120) (lf 5033730115) (lf 5033730115)) (node (lf 140203907735727) (lf 8781587010278994346006) (lf 140203907735727) (lf 140203907735727)) (lf 126452897726475))) (node (node (node (lf 1597603) (lf 1144014369366392839) (lf 1597603) (lf 1597603)) (node (lf 26940786663461) (lf 136347495596084) (lf 26940786663461) (lf 26940786663461)) (node (lf 13893198023) (lf 8781559980984648679432) (lf 13893198023) (lf 13893198023)) (node (lf 140204243140798) (lf 7674737337554715590692) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 647199) (lf 94561490010140) (lf 647199) (lf 647199)) (node (lf 62125695639569) (lf 1116998268757999680) (lf 62125695639569) (lf 62125695639569)) (node (lf 52232909840411) (lf 936849886958714892) (lf 52232909840411) (lf 52232909840411)) (node (lf 3260715) (lf 118760544862278) (lf 3260715) (lf 3260715))) (node (node (lf 10182981059645083369476) (lf 1035945568885194780) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 12752142490) (lf 1053968763756265568) (lf 12752142490) (lf 12752142490)) (node (lf 127008828350631) (lf 7674737328758622568468) (lf 127008828350631) (lf 127008828350631)) (lf 3359079)) (node (node (lf 6375858207) (lf 1144042956669141032) (lf 6375858207) (lf 6375858207)) (node (lf 1614019) (lf 7305631303900850290696) (lf 1614019) (lf 1614019)) (node (lf 202317723713616) (lf 8781442897289941483546) (lf 202317723713616) (lf 202317723713616)) (lf 9060433948))) (node (node (node (lf 10000375941) (lf 6040485899) (lf 10000375941) (lf 10000375941)) (node (lf 15772016811) (lf 128649974775860) (lf 15772016811) (lf 15772016811)) (node (lf 16174948559) (lf 7305577262904345001996) (lf 16174948559) (lf 16174948559)) (node (lf 3211529) (lf 1071957877524906022) (lf 3211529) (lf 3211529))) (node (node (lf 1695919) (lf 5637570588) (lf 1695919) (lf 1695919)) (node (lf 1080969475564880016) (lf 128649974726728) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 105785658223678075989245982) (lf 7674521155976508391444) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3309887) (lf 8191246189211708604484) (lf 3309887) (lf 3309887))) (node (node (lf 10134659209) (lf 1080990361923141660) (lf 10134659209) (lf 10134659209)) (node (lf 11732696719620923834398) (lf 7231754255613330292744) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 13355938164155175485482) (lf 8191075027137100775446) (lf 13355938164155175485482) (lf 13355938164155175485482)) (lf 3457393)) (node (node (lf 10625756967207516225564) (lf 864785691287486508) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 963883583311200390) (lf 828753600028393480) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 2023635) (lf 7231871362397781671968) (lf 2023635) (lf 2023635)) (lf 9060122664))) (node (node (node (lf 40134925950981) (lf 126452897726554) (lf 40134925950981) (lf 40134925950981)) (node (lf 95119165653132) (lf 963870381587464246) (lf 95119165653132) (lf 95119165653132)) (node (lf 1531270608053633044) (lf 972862191302819852) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3326223) (lf 972886382572257322) (lf 3326223) (lf 3326223))) (node (node (lf 14026940557) (lf 1053942375476805660) (lf 14026940557) (lf 14026940557)) (node (lf 11437512784544503578662) (lf 128649974726740) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 6913024035) (lf 8781370836397368541204) (lf 6913024035) (lf 6913024035)) (node (lf 3195211) (lf 8781650092559614853200) (lf 3195211) (lf 3195211))) (node (node (lf 14564139145) (lf 117653515960360) (lf 14564139145) (lf 14564139145)) (node (lf 1581121) (lf 7453151213295266594824) (lf 1581121) (lf 1581121)) (node (lf 62129856897071) (lf 118759605059606) (lf 62129856897071) (lf 62129856897071)) (lf 3187075)) (node (node (lf 15235063971) (lf 100060390408244) (lf 15235063971) (lf 15235063971)) (node (lf 12175328519692063694858) (lf 7231916385199915925512) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 7986667575) (lf 7674701306558673305632) (lf 7986667575) (lf 7986667575)) (lf 100064618266676)))) (node (node (node (node (lf 1138821) (lf 136348770959412) (lf 1138821) (lf 1138821)) (node (lf 56628540203047) (lf 6443040820) (lf 56628540203047) (lf 56628540203047)) (node (lf 6376005711) (lf 7305793433487435923464) (lf 6376005711) (lf 6376005711)) (node (lf 136905708208312) (lf 7305676355290286866468) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 9887652997286160605194) (lf 100059182333980) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 12819226791) (lf 1144019866924679232) (lf 12819226791) (lf 12819226791)) (node (lf 118211661586583) (lf 7674593209172499939340) (lf 118211661586583) (lf 118211661586583)) (node (lf 3309861) (lf 936853188446388286) (lf 3309861) (lf 3309861))) (node (node (lf 10403111059) (lf 136347495497756) (lf 10403111059) (lf 10403111059)) (node (lf 9076653869361651826838) (lf 8855473100950141190230) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 13208400242012121219110) (lf 8781442893991406600212) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3391835)) (node (node (lf 2214830093) (lf 136347495596072) (lf 2214830093) (lf 2214830093)) (node (lf 14161584323) (lf 828747002958528520) (lf 14161584323) (lf 14161584323)) (node (lf 140203773485263) (lf 6125039693076896153626) (lf 140203773485263) (lf 140203773485263)) (lf 9328558108))) (node (node (node (lf 1409359877) (lf 105562176749632) (lf 1409359877) (lf 1409359877)) (node (lf 1333091880732508196) (lf 1035945568885194804) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 16040714439) (lf 999917873659625480) (lf 16040714439) (lf 16040714439)) (node (lf 3187075) (lf 999917875538673700) (lf 3187075) (lf 3187075))) (node (node (lf 1187975) (lf 94563637493788) (lf 1187975) (lf 1187975)) (node (lf 91882494649641645491159056) (lf 9371981922920320254016) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 1558295504352788506) (lf 972885281047347212) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3211569) (lf 118761215950928) (lf 3211569) (lf 3211569))) (node (node (lf 47832447049751) (lf 6443188252) (lf 47832447049751) (lf 47832447049751)) (node (lf 532533) (lf 1080992560946430048) (lf 532533) (lf 532533)) (node (lf 1974503) (lf 8781587009179482718228) (lf 1974503) (lf 1974503)) (lf 3391851)) (node (node (lf 14966595743) (lf 864785690750517292) (lf 14966595743) (lf 14966595743)) (node (lf 47833655337027) (lf 8191075019440519381000) (lf 47833655337027) (lf 47833655337027)) (node (lf 16175194321) (lf 1071957876719599642) (lf 16175194321) (lf 16175194321)) (lf 9060483100))) (node (node (node (lf 13221666949) (lf 128649974677515) (lf 13221666949) (lf 13221666949)) (node (lf 26941055131685) (lf 1053968763756265524) (lf 26941055131685) (lf 26941055131685)) (node (lf 5839167571) (lf 8191020978444014092300) (lf 5839167571) (lf 5839167571)) (node (lf 3326217) (lf 8781532975879558823974) (lf 3326217) (lf 3326217))) (node (node (lf 2214731789) (lf 126450682724380) (lf 2214731789) (lf 2214731789)) (node (lf 3557187619) (lf 128649974775880) (lf 3557187619) (lf 3557187619)) (node (lf 122609909481630) (lf 6493947549655459119124) (lf 122609909481630) (lf 122609909481630)) (node (lf 3195205) (lf 1071975471724216388) (lf 3195205) (lf 3195205))) (node (node (lf 14563942551) (lf 1117021358502264860) (lf 14563942551) (lf 14563942551)) (node (lf 12953575583) (lf 972854494452875272) (lf 12953575583) (lf 12953575583)) (node (lf 129207851638955) (lf 7231871356900223533078) (lf 129207851638955) (lf 129207851638955)) (lf 3391859)) (node (node (lf 12953329809) (lf 94564443029548) (lf 12953329809) (lf 12953329809)) (node (lf 8486466157489704943750) (lf 7453232278088559411208) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1728691) (lf 7305676353091263610912) (lf 1728691) (lf 1728691)) (lf 9060286504))) (node (node (node (lf 79791760605864921497911300) (lf 139646433181707) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 3288719399) (lf 1144014369366638646) (lf 3288719399) (lf 3288719399)) (node (lf 52232641372183) (lf 6125039685380314759180) (lf 52232641372183) (lf 52232641372183)) (node (lf 3211543) (lf 936849889374634032) (lf 3211543) (lf 3211543))) (node (node (lf 11879587985) (lf 105557948629020) (lf 11879587985) (lf 11879587985)) (node (lf 101717107957927) (lf 136347495694420) (lf 101717107957927) (lf 101717107957927)) (node (lf 1859779) (lf 8191093040436098662420) (lf 1859779) (lf 1859779)) (lf 3178833)) (node (node (lf 972878684649324680) (lf 131948911951912) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 1441187619047604256) (lf 8781316786604770230280) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 61030076833839) (lf 972881983183503382) (lf 61030076833839) (lf 61030076833839)) (lf 3383707)) (node (node (lf 12013887651) (lf 1035927976698888244) (lf 12013887651) (lf 12013887651)) (node (lf 15772246211) (lf 972874285662470152) (lf 15772246211) (lf 15772246211)) (node (lf 16712130743) (lf 8191237162221244547104) (lf 16712130743) (lf 16712130743)) (lf 9328721972))))) (node (node (node (node (node (lf 155653) (lf 6040223755) (lf 155653) (lf 155653)) (node (lf 10773096719422698307588) (lf 105558753935412) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 1663173) (lf 909828288926007304) (lf 1663173) (lf 1663173)) (node (lf 16577781943) (lf 8191246169420499304480) (lf 16577781943) (lf 16577781943))) (node (node (lf 221195) (lf 136347495694347) (lf 221195) (lf 221195)) (node (lf 7449468971) (lf 1116992771199811638) (lf 7449468971) (lf 7449468971)) (node (lf 122610110882003) (lf 7453205258689818394636) (lf 122610110882003) (lf 122610110882003)) (node (lf 3162395) (lf 7305793455477668479024) (lf 3162395) (lf 3162395))) (node (node (lf 1543675923) (lf 1035933474257109020) (lf 1543675923) (lf 1543675923)) (node (lf 135802102669479) (lf 1080992560946430036) (lf 135802102669479) (lf 135802102669479)) (node (lf 15772442787) (lf 972868788909555732) (lf 15772442787) (lf 15772442787)) (lf 3342673)) (node (node (lf 85232590831888008332066826) (lf 100062001020968) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 869299194036617376) (lf 6493929528659879837704) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 110621361578709332299202606) (lf 8781532967083465801750) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (lf 9059926027))) (node (node (node (lf 1335431) (lf 100061598367755) (lf 1335431) (lf 1335431)) (node (lf 100617059360931) (lf 139646433034292) (lf 100617059360931) (lf 100617059360931)) (node (lf 6375989319) (lf 8781532959386884407304) (lf 6375989319) (lf 6375989319)) (node (lf 1720444884563509310) (lf 936849888569327652) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 253969) (lf 6040125468) (lf 253969) (lf 253969)) (node (lf 26941189365801) (lf 9371909865326282195008) (lf 26941189365801) (lf 26941189365801)) (node (lf 8191327264458147414166) (lf 7231916387398939181068) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3309863) (lf 909834889216999492) (lf 3309863) (lf 3309863))) (node (node (lf 7748434236364146507923) (lf 126450682986524) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16711688377) (lf 128649974775898) (lf 16711688377) (lf 16711688377)) (node (lf 16577847527) (lf 7305766418486741418004) (lf 16577847527) (lf 16577847527)) (lf 3318163)) (node (node (lf 4228128799) (lf 126450683084840) (lf 4228128799) (lf 4228128799)) (node (lf 14161633475) (lf 6051252706886319079432) (lf 14161633475) (lf 14161633475)) (node (lf 9372026984762366017710) (lf 7674566195271317061658) (lf 9372026984762366017710) (lf 9372026984762366017710)) (lf 9060286492))) (node (node (node (lf 4630618117) (lf 9060483144) (lf 4630618117) (lf 4630618117)) (node (lf 90068884478223274941366282) (lf 6443188276) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 62128917192777) (lf 6051198665889813790732) (lf 62128917192777) (lf 62128917192777)) (node (lf 3318163) (lf 855785095410728998) (lf 3318163) (lf 3318163))) (node (node (lf 1433739) (lf 1053936877918584860) (lf 1433739) (lf 1433739)) (node (lf 132504104607917) (lf 128649974677576) (lf 132504104607917) (lf 132504104607917)) (node (lf 69825498701911) (lf 972891878117212172) (lf 69825498701911) (lf 69825498701911)) (node (lf 3359031) (lf 972885284402790462) (lf 3359031) (lf 3359031))) (node (node (lf 84023517546408279781031942) (lf 139646433181724) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 368669) (lf 5460866824533992112136) (lf 368669) (lf 368669)) (node (lf 1925227) (lf 7305604289999667413014) (lf 1925227) (lf 1925227)) (lf 3244399)) (node (node (lf 14966579351) (lf 94564442865708) (lf 14966579351) (lf 14966579351)) (node (lf 56630687883331) (lf 7010501413119470108680) (lf 56630687883331) (lf 56630687883331)) (node (lf 974947) (lf 1071975468905644058) (lf 974947) (lf 974947)) (lf 128649974218763))) (node (node (node (lf 319495) (lf 117656804655190) (lf 319495) (lf 319495)) (node (lf 97318390292645) (lf 1117021358502264884) (lf 97318390292645) (lf 97318390292645)) (node (lf 5839151123) (lf 7674521151578461880332) (lf 5839151123) (lf 5839151123)) (node (lf 3293453) (lf 999917875672891430) (lf 3293453) (lf 3293453))) (node (node (lf 5435957257) (lf 864791188308672540) (lf 5435957257) (lf 5435957257)) (node (lf 1466515) (lf 1144040757645852744) (lf 1466515) (lf 1466515)) (node (lf 53332689952801) (lf 6125039689778361270292) (lf 53332689952801) (lf 53332689952801)) (node (lf 3227975) (lf 8781587036667273412678) (lf 3227975) (lf 3227975))) (node (node (lf 14563942549) (lf 94561490010152) (lf 14563942549) (lf 14563942549)) (node (lf 12819292319) (lf 6051198663690790535176) (lf 12819292319) (lf 12819292319)) (node (lf 1071985919098699946) (lf 7305703369191469744150) (lf 1071985919098699946) (lf 1071985919098699946)) (lf 3375481)) (node (node (lf 2886000675) (lf 1053936877918912556) (lf 2886000675) (lf 2886000675)) (node (lf 1477224663142154308) (lf 828755799051681800) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 8121147479) (lf 882806692772347936) (lf 8121147479) (lf 8121147479)) (lf 126453166161960)))) (node (node (node (node (lf 286731) (lf 9328918580) (lf 286731) (lf 286731)) (node (lf 30239321546787) (lf 1035933474257109044) (lf 30239321546787) (lf 30239321546787)) (node (lf 14027366541) (lf 1071957875511640072) (lf 14027366541) (lf 14027366541)) (node (lf 25233924214) (lf 8191291205416773091360) (lf 25233924214) (lf 25233924214))) (node (node (lf 1269899) (lf 1117019160485757030) (lf 1269899) (lf 1269899)) (node (lf 11879702699) (lf 8855473083357955145782) (lf 11879702699) (lf 11879702699)) (node (lf 135804653084887) (lf 828752500785184780) (lf 135804653084887) (lf 135804653084887)) (node (lf 3326235) (lf 7674737344151785357360) (lf 3326235) (lf 3326235))) (node (node (lf 1812127763) (lf 1144019866924613660) (lf 1812127763) (lf 1812127763)) (node (lf 105015642742935) (lf 1144050653250650196) (lf 105015642742935) (lf 105015642742935)) (node (lf 15168209060) (lf 7305676346494193844244) (lf 15168209060) (lf 15168209060)) (lf 3473749)) (node (node (lf 18143888236565) (lf 1035933474257109032) (lf 18143888236565) (lf 18143888236565)) (node (lf 106115221553312) (lf 7305586267904576503816) (lf 106115221553312) (lf 106115221553312)) (node (lf 132507192090799) (lf 8781541974282720559126) (lf 132507192090799) (lf 132507192090799)) (lf 9060384779))) (node (node (node (lf 1597579) (lf 1053942375476805639) (lf 1597579) (lf 1597579)) (node (lf 1035927981061849222) (lf 126450682986548) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 14027448519) (lf 8191246156226359771144) (lf 14027448519) (lf 14027448519)) (node (lf 140203773386943) (lf 7305766427282834440228) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 647179) (lf 131948911853596) (lf 647179) (lf 647179)) (node (lf 35737416605737) (lf 1144019866924826688) (lf 35737416605737) (lf 35737416605737)) (node (lf 9076798001593970114710) (lf 882806691430170636) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3162411) (lf 1071964475802632260) (lf 3162411) (lf 3162411))) (node (node (lf 46732801122309) (lf 139646433132572) (lf 46732801122309) (lf 46732801122309)) (node (lf 12819194011) (lf 1144040757645852762) (lf 12819194011) (lf 12819194011)) (node (lf 16577781927) (lf 972885281584218132) (lf 16577781927) (lf 16577781927)) (lf 3440993)) (node (node (lf 6375596059) (lf 1144040757645852712) (lf 6375596059) (lf 6375596059)) (node (lf 46734143692867) (lf 828750301493461000) (lf 46734143692867) (lf 46734143692867)) (node (lf 9372022478413690945710) (lf 828753601236353050) (lf 9372022478413690945710) (lf 9372022478413690945710)) (lf 5637373963))) (node (node (node (lf 10000343173) (lf 131950455947336) (lf 10000343173) (lf 10000343173)) (node (lf 11611234467) (lf 136347495645236) (lf 11611234467) (lf 11611234467)) (node (lf 12396716465226540187664) (lf 828743704692031500) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 3547567) (lf 936849888703545382) (lf 3547567) (lf 3547567))) (node (node (lf 1695879) (lf 100059182432284) (lf 1695879) (lf 1695879)) (node (lf 1080969475564880044) (lf 117654187327560) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 69825364451415) (lf 6493929535256949604372) (lf 69825364451415) (lf 69825364451415)) (node (lf 3162431) (lf 999917877283504190) (lf 3162431) (lf 3162431))) (node (node (lf 100615985488019) (lf 136347495694364) (lf 100615985488019) (lf 100615985488019)) (node (lf 69823350956063) (lf 6124949611188743929864) (lf 69823350956063) (lf 69823350956063)) (node (lf 1630363545429098538) (lf 7305631311597431685142) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 3375473)) (node (node (lf 53330676293661) (lf 1116987273641361452) (lf 53330676293661) (lf 53330676293661)) (node (lf 98531217821735768159698950) (lf 8191093033839028895752) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 679987) (lf 7305649331493499338784) (lf 679987) (lf 679987)) (lf 136348770959388))) (node (node (node (lf 1368199) (lf 1144031961552699403) (lf 1368199) (lf 1368199)) (node (lf 792728653582860428) (lf 1144050653250650164) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 46734814781461) (lf 7231817308207136849932) (lf 46734814781461) (lf 46734814781461)) (node (lf 3244303) (lf 882806693443436586) (lf 3244303) (lf 3244303))) (node (node (lf 9731940489) (lf 100061598367772) (lf 9731940489) (lf 9731940489)) (node (lf 1499191) (lf 1144046255204073544) (lf 1499191) (lf 1499191)) (node (lf 1859683) (lf 7305631310497920057364) (lf 1859683) (lf 1859683)) (node (lf 3408201) (lf 8191291228506517274698) (lf 3408201) (lf 3408201))) (node (node (lf 12416458889) (lf 105557411659816) (lf 12416458889) (lf 12416458889)) (node (lf 140200551833775) (lf 7010429355525432049672) (lf 140200551833775) (lf 140200551833775)) (node (lf 62129856929871) (lf 882806692101259286) (lf 62129856929871) (lf 62129856929871)) (lf 3473785)) (node (node (lf 11208532131) (lf 8855473077860397006892) (lf 11208532131) (lf 11208532131)) (node (lf 58829979639883) (lf 7674611221371986198536) (lf 58829979639883) (lf 58829979639883)) (node (lf 8523800631) (lf 1071957877122252832) (lf 8523800631) (lf 8523800631)) (lf 139647037456424)))) (node (node (node (node (lf 548899) (lf 128652189450292) (lf 548899) (lf 548899)) (node (lf 30239724199971) (lf 1144019866924613684) (lf 30239724199971) (lf 30239724199971)) (node (lf 1695823) (lf 7674701293364533772296) (lf 1695823) (lf 1695823)) (node (lf 16712130777) (lf 828753601907441700) (lf 16712130777) (lf 16712130777))) (node (node (lf 80999653353768227677749252) (lf 1144046255204073483) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11745452199) (lf 9372026953419035902006) (lf 11745452199) (lf 11745452199)) (node (lf 135804250415255) (lf 7231871351402665394188) (lf 135804250415255) (lf 135804250415255)) (node (lf 3277089) (lf 1071975470382039088) (lf 3277089) (lf 3277089))) (node (node (lf 10403094675) (lf 126450682888220) (lf 10403094675) (lf 10403094675)) (node (lf 9076653869361651925158) (lf 1035945568885276758) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 61029808136231) (lf 7231916391796985692180) (lf 61029808136231) (lf 61029808136231)) (lf 3424599)) (node (node (lf 1946378261) (lf 136347495497768) (lf 1946378261) (lf 1946378261)) (node (lf 5033746499) (lf 8781325793804024987656) (lf 5033746499) (lf 5033746499)) (node (lf 140203773485287) (lf 999917874599149590) (lf 140203773485287) (lf 140203773485287)) (lf 131950455947275))) (node (node (node (lf 7158066364012550996100) (lf 105562176553024) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 22542605918217) (lf 139646433132596) (lf 22542605918217) (lf 22542605918217)) (node (lf 14966972619) (lf 972891877848776712) (lf 14966972619) (lf 14966972619)) (node (lf 140203706269886) (lf 972886382169604132) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 647215) (lf 819749693805658140) (lf 647215) (lf 647215)) (node (lf 91880723694654925561987088) (lf 1144019866924875840) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 1558297154224275530) (lf 118759604977676) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3309867) (lf 999907981276201030) (lf 3309867) (lf 3309867))) (node (node (lf 10000416900) (lf 1080981565829988380) (lf 10000416900) (lf 10000416900)) (node (lf 12752076954) (lf 1080990361923141728) (lf 12752076954) (lf 12752076954)) (node (lf 131407143297191) (lf 972886381095862292) (lf 131407143297191) (lf 131407143297191)) (lf 3408231)) (node (node (lf 10805829787) (lf 1144046255204073512) (lf 10805829787) (lf 10805829787)) (node (lf 1613957) (lf 7453205256490795139080) (lf 1613957) (lf 1613957)) (node (lf 202317723713584) (lf 882806692369694746) (lf 202317723713584) (lf 202317723713584)) (lf 6040027147))) (node (node (node (lf 11074117765) (lf 9060483156) (lf 11074117765) (lf 11074117765)) (node (lf 15771984035) (lf 131948912312372) (lf 15771984035) (lf 15771984035)) (node (lf 16174948497) (lf 7453151215494289850380) (lf 16174948497) (lf 16174948497)) (node (lf 3227913) (lf 7305793449980110340134) (lf 3227913) (lf 3227913))) (node (node (lf 7600842271574581133446) (lf 117653515960348) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1080969475564863632) (lf 136347495645256) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 140202699579599) (lf 972859992816402452) (lf 140202699579599) (lf 140202699579599)) (node (lf 3350935) (lf 972891881875308612) (lf 3350935) (lf 3350935))) (node (node (lf 14563860629) (lf 1117019159478976540) (lf 14563860629) (lf 14563860629)) (node (lf 96114251527134608588390430) (lf 7305541231908302716936) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 131407411962059) (lf 7305649325995941199894) (lf 131407411962059) (lf 131407411962059)) (lf 3482023)) (node (node (lf 10625756967207516225552) (lf 8486367059599694495788) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 1035941177349128326) (lf 7010510420318724866056) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 2023603) (lf 7305658338692754096160) (lf 2023603) (lf 2023603)) (lf 100064618266664))) (node (node (node (lf 40134926016521) (lf 128649974726667) (lf 40134926016521) (lf 40134926016521)) (node (lf 96768634421388) (lf 1035927976699134006) (lf 96768634421388) (lf 96768634421388)) (node (lf 186922681532436) (lf 8191048000041778364428) (lf 186922681532436) (lf 186922681532436)) (node (lf 3195157) (lf 999917875941326890) (lf 3195157) (lf 3195157))) (node (node (lf 10805715081) (lf 1080963973643681820) (lf 10805715081) (lf 10805715081)) (node (lf 11437512784544503578646) (lf 131948912263252) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 7181459491) (lf 828752501322055700) (lf 7181459491) (lf 7181459491)) (node (lf 3244363) (lf 1071978771601277022) (lf 3244363) (lf 3244363))) (node (node (lf 828750302433935496) (lf 6040223784) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 4362592289) (lf 7674512142180183867400) (lf 4362592289) (lf 4362592289)) (node (lf 69826572574799) (lf 999900282413105174) (lf 69826572574799) (lf 69826572574799)) (lf 3219847)) (node (node (lf 11476983971) (lf 963870381587218484) (lf 11476983971) (lf 11476983971)) (node (lf 99740291233317385788735498) (lf 7305703361494888349704) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 17114800375) (lf 7305793446681575456800) (lf 17114800375) (lf 17114800375)) (lf 105557411659787)))) (node (node (node (node (lf 1204357) (lf 139646432870407) (lf 1204357) (lf 1204357)) (node (lf 88858040197222780681601030) (lf 126450682888244) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 7449747535) (lf 7453367386077380771848) (lf 7449747535) (lf 7449747535)) (node (lf 2089087) (lf 828759099465662500) (lf 2089087) (lf 2089087))) (node (node (lf 11611021453) (lf 105557411561500) (lf 11611021453) (lf 11611021453)) (node (lf 16040452263) (lf 963875879816708160) (lf 16040452263) (lf 16040452263)) (node (lf 135804653068487) (lf 972868788372684812) (lf 135804653068487) (lf 135804653068487)) (node (lf 3162407) (lf 118760007991358) (lf 3162407) (lf 3162407))) (node (node (lf 12013723795) (lf 139646433034268) (lf 12013723795) (lf 12013723795)) (node (lf 9076653868811560468630) (lf 9371981935014948159574) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 13208400238163494748198) (lf 882806691967041556) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3440987)) (node (node (lf 1946329101) (lf 139646433132584) (lf 1946329101) (lf 1946329101)) (node (lf 15235326147) (lf 7231817306008113594376) (lf 15235326147) (lf 15235326147)) (node (lf 140203773485231) (lf 6493974574551758274586) (lf 140203773485231) (lf 140203773485231)) (lf 100064618266652))) (node (node (node (lf 2483101701) (lf 9060384840) (lf 2483101701) (lf 2483101701)) (node (lf 1333091880732508168) (lf 1053959967663112244) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 16040845519) (lf 1071975467697684488) (lf 16040845519) (lf 16040845519)) (node (lf 3195139) (lf 828755801064947750) (lf 3195139) (lf 3195139))) (node (node (lf 1302673) (lf 963864884028997660) (lf 1302673) (lf 1302673)) (node (lf 106114751783085) (lf 8855491103254022799424) (lf 106114751783085) (lf 106114751783085)) (node (lf 12765570287405265141786) (lf 8781532961585907662860) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3244337) (lf 999913478834339920) (lf 3244337) (lf 3244337))) (node (node (lf 10256632915856606773254) (lf 126450683035676) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 532525) (lf 1144042956669141088) (lf 532525) (lf 532525)) (node (lf 2040039) (lf 999917874464931860) (lf 2040039) (lf 2040039)) (lf 3441003)) (node (node (lf 10671579287) (lf 94562832252972) (lf 10671579287) (lf 10671579287)) (node (lf 56629748359235) (lf 8781370829800298774536) (lf 56629748359235) (lf 56629748359235)) (node (lf 16175194289) (lf 7305793443383040573466) (lf 16175194289) (lf 16175194289)) (lf 6442680331))) (node (node (node (lf 13221798021) (lf 131950455947348) (lf 13221798021) (lf 13221798021)) (node (lf 26941055131661) (lf 1080990361923141684) (lf 26941055131661) (lf 26941055131661)) (node (lf 6107603027) (lf 8781316788803793485836) (lf 6107603027) (lf 6107603027)) (node (lf 3178765) (lf 7674737338654227218470) (lf 3178765) (lf 3178765))) (node (node (lf 3288473613) (lf 128649974415388) (lf 3288473613) (lf 3288473613)) (node (lf 1499315) (lf 131948912312392) (lf 1499315) (lf 1499315)) (node (lf 139652943757470) (lf 828747003763834900) (lf 139652943757470) (lf 139652943757470)) (node (lf 3227973) (lf 7674755370644922777670) (lf 3227973) (lf 3227973))) (node (node (lf 12416376969) (lf 1144042956669141020) (lf 12416376969) (lf 12416376969)) (node (lf 17114341567) (lf 8190984947447971807240) (lf 17114341567) (lf 17114341567)) (node (lf 130857656139978) (lf 7305658333195195957270) (lf 130857656139978) (lf 130857656139978)) (lf 3424627)) (node (node (lf 105563922088080) (lf 1080958476085690412) (lf 105563922088080) (lf 105563922088080)) (node (lf 44535120453701) (lf 7674593206973476683784) (lf 44535120453701) (lf 44535120453701)) (node (lf 135255098540210) (lf 7010555469509138186272) (lf 135255098540210) (lf 135255098540210)) (lf 9060384808))) (node (node (node (lf 9740205152083120300038) (lf 126452897726560) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 4228259887) (lf 963870381855916086) (lf 4228259887) (lf 4228259887)) (node (lf 65426780905495) (lf 6493974566855176880140) (lf 65426780905495) (lf 65426780905495)) (node (lf 3227927) (lf 118759605272624) (lf 3227927) (lf 3227927))) (node (node (lf 14027071633) (lf 105558753935388) (lf 14027071633) (lf 14027071633)) (node (lf 105015777091751) (lf 1053968763756265556) (lf 105015777091751) (lf 105015777091751)) (node (lf 1859747) (lf 828753600833699860) (lf 1859747) (lf 1859747)) (lf 3211601)) (node (node (lf 972878685320429704) (lf 136347495333928) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 106115691389105) (lf 5682272789415183171592) (lf 106115691389105) (lf 106115691389105)) (node (lf 69826438291535) (lf 7305793441184017317910) (lf 69826438291535) (lf 69826438291535)) (lf 3408255)) (node (node (lf 15235113123) (lf 1080963973643681844) (lf 15235113123) (lf 15235113123)) (node (lf 1053955576127045770) (lf 8191147077034557440008) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 17114783975) (lf 8781532972581023940640) (lf 17114783975) (lf 17114783975)) (lf 5637570571))))) (node (node (node (node (node (lf 286725) (lf 9328869428) (lf 286725) (lf 286725)) (node (lf 11611185315) (lf 963875879145439284) (lf 11611185315) (lf 11611185315)) (node (lf 13624713357) (lf 936849886690279432) (lf 13624713357) (lf 13624713357)) (node (lf 16577650871) (lf 8781541979780278698016) (lf 16577650871) (lf 16577650871))) (node (node (lf 352267) (lf 139647037456480) (lf 352267) (lf 352267)) (node (lf 4228243495) (lf 1053942375477149750) (lf 4228243495) (lf 4228243495)) (node (lf 119311441748167) (lf 7674566187574735667212) (lf 119311441748167) (lf 119311441748167)) (node (lf 3195163) (lf 7453367408067613327408) (lf 3195163) (lf 3195163))) (node (node (lf 1812111379) (lf 1053947873035026460) (lf 1812111379) (lf 1812111379)) (node (lf 105015642841255) (lf 1144042956669141076) (lf 105015642841255) (lf 105015642841255)) (node (lf 1859781) (lf 8191102047635353419796) (lf 1859781) (lf 1859781)) (lf 3375445)) (node (node (lf 10404368998033136959498) (lf 1035927976698888232) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 106115624272048) (lf 828744803935240200) (lf 106115624272048) (lf 106115624272048)) (node (lf 110621361574202983892762670) (lf 7674737329858134196246) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (lf 9060024331))) (node (node (node (lf 1597575) (lf 100064618610742) (lf 1597575) (lf 1597575)) (node (lf 127005875298467) (lf 117653516222516) (lf 127005875298467) (lf 127005875298467)) (node (lf 7449731143) (lf 7453376393276635529224) (lf 7449731143) (lf 7449731143)) (node (lf 140204310388959) (lf 118759605174308) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 385041) (lf 6442778652) (lf 385041) (lf 385041)) (node (lf 35737416622121) (lf 105559559454784) (lf 35737416622121) (lf 35737416622121)) (node (lf 9076798002144061571222) (lf 7305703363693911605260) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3326247) (lf 936856486981271620) (lf 3326247) (lf 3326247))) (node (node (lf 1220629) (lf 128649974677532) (lf 1220629) (lf 1220629)) (node (lf 136352328261814) (lf 131948912312410) (lf 136352328261814) (lf 136352328261814)) (node (lf 16040911047) (lf 7305793440084505690132) (lf 16040911047) (lf 16040911047)) (lf 3342687)) (node (node (lf 6375612447) (lf 136347495694376) (lf 6375612447) (lf 6375612447)) (node (lf 15235375299) (lf 6125039683181291503624) (lf 15235375299) (lf 15235375299)) (node (lf 8855513644349823500462) (lf 972865490777276442) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 4832067595))) (node (node (node (lf 2483200005) (lf 6443040779) (lf 2483200005) (lf 2483200005)) (node (lf 10994736874783114616842) (lf 126450683035700) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 53331750363153) (lf 6124985642184786214924) (lf 53331750363153) (lf 53331750363153)) (node (lf 3350935) (lf 882806693175001126) (lf 3350935) (lf 3350935))) (node (node (lf 1695883) (lf 1080958476085461020) (lf 1695883) (lf 1695883)) (node (lf 132503030833297) (lf 136347495596104) (lf 132503030833297) (lf 132503030833297)) (node (lf 53332690001951) (lf 8781587004781436207116) (lf 53332690001951) (lf 53332690001951)) (node (lf 3424567) (lf 7674737351848366751806) (lf 3424567) (lf 3424567))) (node (node (lf 12282159251) (lf 126450683084828) (lf 12282159251) (lf 12282159251)) (node (lf 1564735) (lf 5534653800828964536328) (lf 1564735) (lf 1564735)) (node (lf 61030076801099) (lf 7674539171474529533974) (lf 61030076801099) (lf 61030076801099)) (lf 3285391)) (node (node (lf 14966841503) (lf 1035922479140732972) (lf 14966841503) (lf 14966841503)) (node (lf 98530627489893313900199942) (lf 7305649318299359805448) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 974931) (lf 6272631663363885400096) (lf 974931) (lf 974931)) (lf 131950724382748))) (node (node (node (lf 581639) (lf 117654187327499) (lf 581639) (lf 581639)) (node (lf 97318390292621) (lf 1144042956669141044) (lf 97318390292621) (lf 97318390292621)) (node (lf 14430134467) (lf 8781325796003048243212) (lf 14430134467) (lf 14430134467)) (node (lf 3326221) (lf 1071975469710950438) (lf 3326221) (lf 3326221))) (node (node (lf 3288604689) (lf 100060390408220) (lf 3288604689) (lf 3288604689)) (node (lf 3557187605) (lf 1080992560946430024) (lf 3557187605) (lf 3557187605)) (node (lf 193520556818512) (lf 6493974571253223391252) (lf 193520556818512) (lf 193520556818512)) (node (lf 3260743) (lf 999917877820375110) (lf 3260743) (lf 3260743))) (node (node (lf 12416360585) (lf 94562832187432) (lf 12416360585) (lf 12416360585)) (node (lf 17114325175) (lf 6124985639985762959368) (lf 17114325175) (lf 17114325175)) (node (lf 1957999) (lf 7674638250666331865110) (lf 1957999) (lf 1957999)) (lf 3408249)) (node (node (lf 3422871587) (lf 1116987273641623596) (lf 3422871587) (lf 3422871587)) (node (lf 1477224663142154248) (lf 7231889363602151653384) (lf 1477224663142154248) (lf 1477224663142154248)) (node (lf 8121147447) (lf 891813892027105312) (lf 8121147447) (lf 8121147447)) (lf 128652189450280)))) (node (node (node (node (lf 548875) (lf 126450682724363) (lf 548875) (lf 548875)) (node (lf 30239724216359) (lf 1053947873035026484) (lf 30239724216359) (lf 30239724216359)) (node (lf 1712269) (lf 7231979435594699227144) (lf 1712269) (lf 1712269)) (node (lf 25233924214) (lf 8781587015776552484896) (lf 25233924214) (lf 25233924214))) (node (node (lf 1400971) (lf 1144042956669141003) (lf 1400971) (lf 1400971)) (node (lf 11879702695) (lf 9371981917422762115126) (lf 11879702695) (lf 11879702695)) (node (lf 122610110881943) (lf 7305649320498383061004) (lf 122610110881943) (lf 122610110881943)) (node (lf 3178785) (lf 972886382974910512) (lf 3178785) (lf 3178785))) (node (node (lf 3422740499) (lf 117653516124188) (lf 3422740499) (lf 3422740499)) (node (lf 135802505322647) (lf 1035945568885227606) (lf 135802505322647) (lf 135802505322647)) (node (lf 1892455) (lf 8191120062033862934548) (lf 1892455) (lf 1892455)) (lf 3490133)) (node (node (lf 18143888236557) (lf 1116998268757737512) (lf 18143888236557) (lf 18143888236557)) (node (lf 1597507) (lf 7674521149379438624776) (lf 1597507) (lf 1597507)) (node (lf 140203907735783) (lf 7674755344256643710998) (lf 140203907735783) (lf 140203907735783)) (lf 9060433931))) (node (node (node (lf 1335443) (lf 1080963975187660854) (lf 1335443) (lf 1335443)) (node (lf 1035927981531652230) (lf 128649974677556) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 14966989007) (lf 8781541966586139164680) (lf 14966989007) (lf 14966989007)) (node (lf 140204243271902) (lf 7305793448880598712356) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 385031) (lf 136347495235612) (lf 385031) (lf 385031)) (node (lf 62125695672361) (lf 1035933474257371200) (lf 62125695672361) (lf 62125695672361)) (node (lf 16711885015) (lf 891813890684928012) (lf 16711885015) (lf 16711885015)) (node (lf 3195179) (lf 909835988728627270) (lf 3195179) (lf 3195179))) (node (node (lf 10182836931262867980292) (lf 117653784674332) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 12013887643) (lf 1080992560946430042) (lf 12013887643) (lf 12013887643)) (node (lf 15503777959) (lf 8781532965983954173972) (lf 15503777959) (lf 15503777959)) (lf 3490145)) (node (node (lf 4228112407) (lf 1080992560946429992) (lf 4228112407) (lf 4228112407)) (node (lf 46734143692805) (lf 7010483398720960593928) (lf 46734143692805) (lf 46734143692805)) (node (lf 1974385) (lf 7305658335394219212826) (lf 1974385) (lf 1974385)) (lf 117656804573212))) (node (node (node (lf 11074084997) (lf 139647037456456) (lf 11074084997) (lf 11074084997)) (node (lf 129204227498147) (lf 139646433181748) (lf 129204227498147) (lf 129204227498147)) (node (lf 12396716473473078771728) (lf 7010429357724455305228) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 3383707) (lf 118759605190694) (lf 3383707) (lf 3383707))) (node (node (lf 1433759) (lf 105557411659804) (lf 1433759) (lf 1433759)) (node (lf 1080961229026328720) (lf 1144031961552699464) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 105784551419033653416149022) (lf 7231799298206673846292) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3244351) (lf 1071975471321563198) (lf 3244351) (lf 3244351))) (node (node (lf 118209782145171) (lf 139646433230876) (lf 118209782145171) (lf 118209782145171)) (node (lf 69823216672799) (lf 6493884492663606050824) (lf 69823216672799) (lf 69823216672799)) (node (lf 1630363545428901930) (lf 7674566193072293806102) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 3408241)) (node (node (lf 10625612834976808796176) (lf 1144008871808237612) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 127008023044291) (lf 6272640657369000624136) (lf 127008023044291) (lf 127008023044291)) (node (lf 1666396739890462770) (lf 7674584212968361459744) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 139646432673799))) (node (node (node (lf 1630343) (lf 9060483162) (lf 1630343) (lf 1630343)) (node (lf 96768634470564) (lf 9371810780636921724982) (lf 96768634470564) (lf 96768634470564)) (node (lf 186922681647172) (lf 7305604284502109274124) (lf 186922681647172) (lf 186922681647172)) (node (lf 3260687) (lf 891813892698193962) (lf 3260687) (lf 3260687))) (node (node (lf 10805715085) (lf 100062001020956) (lf 10805715085) (lf 10805715085)) (node (lf 30239992635415) (lf 1035945568885194836) (lf 30239992635415) (lf 30239992635415)) (node (lf 7181492323) (lf 7674566191972782178324) (lf 7181492323) (lf 7181492323)) (node (lf 3457353) (lf 999917878491463760) (lf 3457353) (lf 3457353))) (node (node (lf 14563942537) (lf 4832264232) (lf 14563942537) (lf 14563942537)) (node (lf 140200551833759) (lf 7231790284410349322248) (lf 140200551833759) (lf 140200551833759)) (node (lf 62129856929839) (lf 891813891356016662) (lf 62129856929839) (lf 62129856929839)) (lf 3506553)) (node (node (lf 11476967587) (lf 9150666019036560490540) (lf 11476967587) (lf 11476967587)) (node (lf 12175256455500754599946) (lf 828759097586614280) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 7986798679) (lf 7231979448788838760480) (lf 7986798679) (lf 7986798679)) (lf 139646432772107)))) (node (node (node (node (lf 77978150488493595035746308) (lf 131948911951883) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 56628003266595) (lf 117653516124212) (lf 56628003266595) (lf 56628003266595)) (node (lf 5436465227) (lf 972881982243979272) (lf 5436465227) (lf 5436465227)) (node (lf 16712130745) (lf 972868789983297572) (lf 16712130745) (lf 16712130745))) (node (node (lf 9887580933094851559428) (lf 94560953106460) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 12819226795) (lf 1080969471201968192) (lf 12819226795) (lf 12819226795)) (node (lf 122609976631495) (lf 7305658327697637818380) (lf 122609976631495) (lf 122609976631495)) (node (lf 3293473) (lf 8781650074967428808752) (lf 3293473) (lf 3293473))) (node (node (lf 12013707411) (lf 128649974579228) (lf 12013707411) (lf 12013707411)) (node (lf 9076653869361651925142) (lf 1053959967663194198) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 65427854647335) (lf 7305703368091958116372) (lf 65427854647335) (lf 65427854647335)) (lf 3490135)) (node (node (lf 18143888187405) (lf 6443139112) (lf 18143888187405) (lf 18143888187405)) (node (lf 13356277955) (lf 5903651732698609958920) (lf 13356277955) (lf 13356277955)) (node (lf 131407411994831) (lf 1071975468637208598) (lf 131407411994831) (lf 131407411994831)) (lf 9060024348))) (node (node (node (lf 1089541) (lf 105557948629003) (lf 1089541) (lf 1089541)) (node (lf 26940786663433) (lf 117653784674356) (lf 26940786663433) (lf 26940786663433)) (node (lf 16040714443) (lf 8191291192222633558024) (lf 16040714443) (lf 16040714443)) (node (lf 1148553160883421374) (lf 8191246171619522560036) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 81605370723245044590002182) (lf 864785690750451740) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 91882494582086001678942224) (lf 8855473088855513284672) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 1558297154224275482) (lf 1071957875780075532) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3326251) (lf 1071965575314260038) (lf 3326251) (lf 3326251))) (node (node (lf 1237015) (lf 1117010363385823260) (lf 1237015) (lf 1237015)) (node (lf 11946770586) (lf 1117019159478976608) (lf 11946770586) (lf 11946770586)) (node (lf 135805189808295) (lf 8781541973183208931348) (lf 135805189808295) (lf 135805189808295)) (lf 3424615)) (node (node (lf 10805829783) (lf 1144050653250650152) (lf 10805829783) (lf 10805829783)) (node (lf 1630279) (lf 7674566185375712411656) (lf 1630279) (lf 1630279)) (node (lf 1657386792661942320) (lf 891813891624452122) (lf 1657386792661942320) (lf 1657386792661942320)) (lf 9328869404))) (node (node (node (lf 13221601413) (lf 6443139083) (lf 13221601413) (lf 13221601413)) (node (lf 8633859947400709554314) (lf 136347495694388) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 131955422773392) (lf 7674512144379207122956) (lf 131955422773392) (lf 131955422773392)) (node (lf 3260681) (lf 7674728331454972461094) (lf 3260681) (lf 3260681))) (node (node (lf 1187857) (lf 6040223772) (lf 1187857) (lf 1187857)) (node (lf 1466419) (lf 139646433181768) (lf 1466419) (lf 1466419)) (node (lf 140202699579551) (lf 8191029990041315360788) (lf 140202699579551) (lf 140202699579551)) (node (lf 3440961) (lf 8191291225207982391364) (lf 3440961) (lf 3440961))) (node (node (lf 10805764233) (lf 1144040757645852700) (lf 10805764233) (lf 10805764233)) (node (lf 12953575607) (lf 7453115184498247565320) (lf 12953575607) (lf 12953575607)) (node (lf 131407411962027) (lf 7674584207470803320854) (lf 131407411962027) (lf 131407411962027)) (lf 3506545)) (node (node (lf 10625756967207516209168) (lf 8855301941074556616748) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 1035945575395639430) (lf 7231871349203642138632) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1859795) (lf 7674593220167616217120) (lf 1859795) (lf 1859795)) (lf 100059182333963))) (node (node (node (lf 9740061023700435124228) (lf 131950455947354) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1433647) (lf 1053942375477051446) (lf 1433647) (lf 1433647)) (node (lf 1761367) (lf 8781343810401557757964) (lf 1761367) (lf 1761367)) (node (lf 3227925) (lf 882806693846089776) (lf 3227925) (lf 3227925))) (node (node (lf 11879456905) (lf 1116992771199516700) (lf 11879456905) (lf 11879456905)) (node (lf 11437512780695877238806) (lf 136347495645268) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1892579) (lf 7305649324896429572116) (lf 1892579) (lf 1892579)) (lf 3293515)) (node (node (lf 972865490509791368) (lf 6442876968) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 35738356162593) (lf 972858892499451912) (lf 35738356162593) (lf 35738356162593)) (node (lf 69826572574767) (lf 1071957876451164182) (lf 69826572574767) (lf 69826572574767)) (lf 3416479)) (node (node (lf 12013854883) (lf 100061598367796) (lf 12013854883) (lf 12013854883)) (node (lf 13893198019) (lf 7453277314084833198088) (lf 13893198019) (lf 13893198019)) (node (lf 16712130791) (lf 7674728328156437577760) (lf 16712130791) (lf 16712130791)) (lf 9060286516)))) (node (node (node (node (lf 1335429) (lf 139646432870411) (lf 1335429) (lf 1335429)) (node (lf 88859811084653856798556166) (lf 128649974579252) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5302214727) (lf 7674728314962298044424) (lf 5302214727) (lf 5302214727)) (node (lf 69826438225983) (lf 7305703376888051138596) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 11610988677) (lf 4832165916) (lf 11610988677) (lf 11610988677)) (node (lf 16040583343) (lf 8486466149786613104704) (lf 16040583343) (lf 16040583343)) (node (lf 122609976533143) (lf 828755799320117260) (lf 122609976533143) (lf 122609976533143)) (node (lf 3211559) (lf 999903583229689918) (lf 3211559) (lf 3211559))) (node (node (lf 14161207443) (lf 117653516222492) (lf 14161207443) (lf 14161207443)) (node (lf 12953526455) (lf 9371999949413457674326) (lf 12953526455) (lf 12953526455)) (node (lf 16040911075) (lf 891813891221798932) (lf 16040911075) (lf 16040911075)) (lf 3473755)) (node (node (lf 1302559) (lf 1035945568885194792) (lf 1302559) (lf 1302559)) (node (lf 13624729795) (lf 7305604282303086018568) (lf 13624729795) (lf 13624729795)) (node (lf 140203773452495) (lf 828750302701420570) (lf 140203773452495) (lf 140203773452495)) (lf 105557411463175))) (node (node (node (lf 4630585349) (lf 117656804573256) (lf 4630585349) (lf 4630585349)) (node (lf 1333091880732491784) (lf 1080981565829988404) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 1712209) (lf 5534689831825006821388) (lf 1712209) (lf 1712209)) (node (lf 3227907) (lf 828759099599880230) (lf 3227907) (lf 3227907))) (node (node (lf 1433745) (lf 94564040146972) (lf 1433745) (lf 1433745)) (node (lf 132503030849709) (lf 9372026958916594040896) (lf 132503030849709) (lf 132503030849709)) (node (lf 1826911) (lf 7674737324360576057356) (lf 1826911) (lf 1826911)) (node (lf 3309873) (lf 1071971072872398928) (lf 3309873) (lf 3309873))) (node (node (lf 10256777031044682629126) (lf 128649974726684) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 532509) (lf 1144046255204073568) (lf 532509) (lf 532509)) (node (lf 16712081639) (lf 1071975468502990868) (lf 16712081639) (lf 16712081639)) (lf 3457387)) (node (node (lf 12819095707) (lf 94563637559340) (lf 12819095707) (lf 12819095707)) (node (lf 47834058006599) (lf 6125057697579801018376) (lf 47834058006599) (lf 47834058006599)) (node (lf 132507191877809) (lf 7674728324857902694426) (lf 132507191877809) (lf 132507191877809)) (lf 9328918556))) (node (node (node (lf 1105927) (lf 131948912214027) (lf 1105927) (lf 1105927)) (node (lf 24741897609229) (lf 1117019159478976564) (lf 24741897609229) (lf 24741897609229)) (node (lf 5704933443) (lf 5682272791614206427148) (lf 5704933443) (lf 5704933443)) (node (lf 3195149) (lf 972886382303821862) (lf 3195149) (lf 3195149))) (node (node (lf 5435957261) (lf 131948911951900) (lf 5435957261) (lf 5435957261)) (node (lf 12282388643) (lf 139646433230920) (lf 12282388643) (lf 12282388643)) (node (lf 139652943691934) (lf 7231817312605183361044) (lf 139652943691934) (lf 139652943691934)) (node (lf 3342661) (lf 8191264204709729747014) (lf 3342661) (lf 3342661))) (node (node (lf 14563860617) (lf 1117024657037197340) (lf 14563860617) (lf 14563860617)) (node (lf 140200686117047) (lf 5534689829625983565832) (lf 140200686117047) (lf 140200686117047)) (node (lf 130857656139946) (lf 7674593214670058078230) (lf 130857656139946) (lf 130857656139946)) (lf 3473779)) (node (node (lf 1335331) (lf 1144008871808401452) (lf 1335331) (lf 1335331)) (node (lf 40136939708425) (lf 972868788104249352) (lf 40136939708425) (lf 40136939708425)) (node (lf 2023543) (lf 7231916398394055458848) (lf 2023543) (lf 2023543)) (lf 117656804573224))) (node (node (node (lf 79174032212100) (lf 128649974775819) (lf 79174032212100) (lf 79174032212100)) (node (lf 7449485359) (lf 963870382258569270) (lf 7449485359) (lf 7449485359)) (node (lf 12618104422856248672326) (lf 828750301761896460) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3277079) (lf 1071957878195994672) (lf 3277079) (lf 3277079))) (node (node (lf 14027202705) (lf 963875879145439260) (lf 14027202705) (lf 14027202705)) (node (lf 105015777091735) (lf 1080990361923141716) (lf 105015777091735) (lf 105015777091735)) (node (lf 15772475619) (lf 7231871355800711905300) (lf 15772475619) (lf 15772475619)) (lf 3244369)) (node (node (lf 972878685320413320) (lf 139646432870440) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 106115691389089) (lf 5903633718300100444168) (lf 106115691389089) (lf 106115691389089)) (node (lf 110621361578709332567834670) (lf 7453367393773962166294) (lf 110621361578709332567834670) (lf 110621361578709332567834670)) (lf 3441023)) (node (node (lf 8338730055520019054755) (lf 1116992771199516724) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14027415749) (lf 855785093397463048) (lf 14027415749) (lf 14027415749)) (node (lf 17114783959) (lf 7453376406470775062560) (lf 17114783959) (lf 17114783959)) (lf 117656804573236))))) (node (node (node (node (node (lf 548869) (lf 6442876935) (lf 548869) (lf 548869)) (node (lf 11611185285) (lf 105559156588596) (lf 11611185285) (lf 11611185285)) (node (lf 1663117) (lf 118759604944904) (lf 1663117) (lf 1663117)) (node (lf 9372063017957162926262) (lf 7674755349754201849888) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 614411) (lf 139646433230859) (lf 614411) (lf 614411)) (node (lf 7449468967) (lf 1080963973644025910) (lf 7449468967) (lf 7449468967)) (node (lf 119311441748119) (lf 972865489837752332) (lf 119311441748119) (lf 119311441748119)) (node (lf 3244315) (lf 7674728336952530599984) (lf 3244315) (lf 3244315))) (node (node (lf 3422724115) (lf 1080969471201902620) (lf 3422724115) (lf 3422724115)) (node (lf 105015642841239) (lf 1117024657037197396) (lf 105015642841239) (lf 105015642841239)) (node (lf 1859749) (lf 8781397857995132813332) (lf 1859749) (lf 1859749)) (lf 3391829)) (node (node (lf 10671579283) (lf 1116992771199516712) (lf 10671579283) (lf 10671579283)) (node (lf 106115624272032) (lf 7010438362724686807048) (lf 106115624272032) (lf 106115624272032)) (node (lf 132507192090855) (lf 972886381230080022) (lf 132507192090855) (lf 132507192090855)) (lf 100064618266635))) (node (node (node (lf 1204363) (lf 100062001020939) (lf 1204363) (lf 1204363)) (node (lf 819750800901554310) (lf 6040485940) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 7449862223) (lf 7674737322161552801800) (lf 7449862223) (lf 7449862223)) (node (lf 140204310388927) (lf 999900283352629284) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 647185) (lf 126450682626076) (lf 647185) (lf 647185)) (node (lf 62125695688745) (lf 1035933474257322048) (lf 62125695688745) (lf 62125695688745)) (node (lf 9076770979996205891734) (lf 972874285930905612) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3424553) (lf 118760410644548) (lf 3424553) (lf 3424553))) (node (node (lf 46732801122323) (lf 131948912214044) (lf 46732801122323) (lf 46732801122323)) (node (lf 12819259563) (lf 1053968763756265562) (lf 12819259563) (lf 12819259563)) (node (lf 16040911015) (lf 7453367392674450538516) (lf 16040911015) (lf 16040911015)) (lf 3375457)) (node (node (lf 2080595991) (lf 1053968763756265512) (lf 2080595991) (lf 2080595991)) (node (lf 8338874188302428700867) (lf 6272613635771236352008) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 9372026984762365821102) (lf 8191075029336124031002) (lf 9372026984762365821102) (lf 9372026984762365821102)) (lf 9328721948))) (node (node (node (lf 4630683653) (lf 126452897726536) (lf 4630683653) (lf 4630683653)) (node (lf 10994736874783047434250) (lf 128649974726708) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 62127843385361) (lf 6272559594774731063308) (lf 62127843385361) (lf 62127843385361)) (node (lf 3482023) (lf 891813892429758502) (lf 3482023) (lf 3482023))) (node (node (lf 1302663) (lf 1116987273641295900) (lf 1302663) (lf 1302663)) (node (lf 132504104607889) (lf 139646433132616) (lf 132504104607889) (lf 132504104607889)) (node (lf 69825498701903) (lf 1071975467966119948) (lf 69825498701903) (lf 69825498701903)) (node (lf 3473719) (lf 972886383914434622) (lf 3473719) (lf 3473719))) (node (node (lf 14429642899) (lf 128649974775836) (lf 14429642899) (lf 14429642899)) (node (lf 35738356211759) (lf 5682227753418909384712) (lf 35738356211759) (lf 35738356211759)) (node (lf 61030076604459) (lf 6493974572352735019030) (lf 61030076604459) (lf 61030076604459)) (lf 3309935)) (node (node (lf 1318945) (lf 1053936877918650412) (lf 1318945) (lf 1318945)) (node (lf 98531217785703672605851654) (lf 7674584199774221926408) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 811091) (lf 6493992592248802672672) (lf 811091) (lf 811091)) (lf 136348502523932))) (node (node (node (lf 1122439) (lf 1080981567373705302) (lf 1122439) (lf 1122439)) (node (lf 95119232770189) (lf 1117024657037197364) (lf 95119232770189) (lf 95119232770189)) (node (lf 14430134419) (lf 6125012663782550487052) (lf 14430134419) (lf 14430134419)) (node (lf 3162383) (lf 828759099868315690) (lf 3162383) (lf 3162383))) (node (node (lf 5436088337) (lf 100061195714588) (lf 5436088337) (lf 5436088337)) (node (lf 3557072917) (lf 1144042956669141064) (lf 3557072917) (lf 3557072917)) (node (lf 193520556818464) (lf 828750302298767380) (lf 193520556818464) (lf 193520556818464)) (node (lf 3293511) (lf 1071975471858434118) (lf 3293511) (lf 3293511))) (node (node (lf 14563844233) (lf 94563637493800) (lf 14563844233) (lf 14563844233)) (node (lf 17114325167) (lf 6493920521460625080328) (lf 17114325167) (lf 17114325167)) (node (lf 62129856929895) (lf 972874286601994262) (lf 62129856929895) (lf 62129856929895)) (lf 3424633)) (node (node (lf 6644097059) (lf 1144008871808499756) (lf 6644097059) (lf 6644097059)) (node (lf 1477224663142137864) (lf 7305676339897124077576) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 8523800679) (lf 936849888300892192) (lf 8523800679) (lf 8523800679)) (lf 131950455947304)))) (node (node (node (node (lf 286739) (lf 128651921014836) (lf 286739) (lf 286739)) (node (lf 56628003282983) (lf 1080969471201902644) (lf 56628003282983) (lf 56628003282983)) (node (lf 1613965) (lf 7305766411889671651336) (lf 1613965) (lf 1613965)) (node (lf 25233924214) (lf 999917875270238240) (lf 25233924214) (lf 25233924214))) (node (node (lf 1663115) (lf 1117024658043895920) (lf 1663115) (lf 1663115)) (node (lf 12819243183) (lf 9371999931821271629878) (lf 12819243183) (lf 12819243183)) (node (lf 135804250415303) (lf 7674584201973245181964) (lf 135804250415303) (lf 135804250415303)) (node (lf 3211553) (lf 972891880533131312) (lf 3211553) (lf 3211553))) (node (node (lf 5570224147) (lf 6040387612) (lf 5570224147) (lf 5570224147)) (node (lf 135801968320663) (lf 1053959967663145046) (lf 135801968320663) (lf 135801968320663)) (node (lf 61029808365639) (lf 828759098391920660) (lf 61029808365639) (lf 61029808365639)) (lf 3359063)) (node (node (lf 2214830107) (lf 128649974579240) (lf 2214830107) (lf 2214830107)) (node (lf 4765294659) (lf 972859992011096072) (lf 4765294659) (lf 4765294659)) (node (lf 140203907735759) (lf 972891878788300822) (lf 140203907735759) (lf 140203907735759)) (lf 9060483083))) (node (node (node (lf 1597587) (lf 1116992772206690358) (lf 1597587) (lf 1597587)) (node (lf 8486322024707295297670) (lf 131948912214068) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 16040730831) (lf 7674755336560062316552) (lf 16040730831) (lf 16040730831)) (node (lf 140204243271870) (lf 7453376408669798318116) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 385055) (lf 139646432772124) (lf 385055) (lf 385055)) (node (lf 62126769446953) (lf 1080969471202164800) (lf 62126769446953) (lf 62126769446953)) (node (lf 16644776150) (lf 909828289194442764) (lf 16644776150) (lf 16644776150)) (node (lf 3244331) (lf 936857586492899398) (lf 3244331) (lf 3244331))) (node (node (lf 10182981046450943836164) (lf 117654187327516) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 12752142506) (lf 1144042956669141082) (lf 12752142506) (lf 12752142506)) (node (lf 131407143526599) (lf 7453376399873705295892) (lf 131407143526599) (lf 131407143526599)) (lf 3514795)) (node (node (lf 6375596055) (lf 1117021358502264872) (lf 6375596055) (lf 6375596055)) (node (lf 1459205866317692932) (lf 7231844327605877866504) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 62129856716849) (lf 972868789312208922) (lf 62129856716849) (lf 62129856716849)) (lf 117653515763723))) (node (node (node (lf 13221568645) (lf 117653516222475) (lf 13221568645) (lf 13221568645)) (node (lf 15772000427) (lf 126450683084852) (lf 15772000427) (lf 15772000427)) (node (lf 101553901350691461298454544) (lf 7231790286609372577804) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 3178761) (lf 999900283486847014) (lf 3178761) (lf 3178761))) (node (node (lf 1695903) (lf 4832264220) (lf 1695903) (lf 1695903)) (node (lf 8855301943827497320592) (lf 6443188296) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 105785658228184424395685918) (lf 7305586274501646270484) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3277119) (lf 972886384317087812) (lf 3277119) (lf 3277119))) (node (node (lf 7896026205551422750854) (lf 1053968763756265500) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 11732417495893667069982) (lf 828739306377019400) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 1630361895557480490) (lf 972865490508840982) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 3441009)) (node (node (lf 10625756950164884652048) (lf 819749695819005996) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 127008023109831) (lf 6494001586253917896712) (lf 127008023109831) (lf 127008023109831)) (node (lf 2023651) (lf 828753601639006240) (lf 2023651) (lf 2023651)) (lf 139646432673803))) (node (node (node (lf 1122313) (lf 6443188235) (lf 1122313) (lf 1122313)) (node (lf 96768634470540) (lf 1080963973643829302) (lf 96768634470540) (lf 96768634470540)) (node (lf 186922681647124) (lf 7674539165976971395084) (lf 186922681647124) (lf 186922681647124)) (node (lf 3293455) (lf 7674737340853250474026) (lf 3293455) (lf 3293455))) (node (node (lf 11879456909) (lf 1035927976698888220) (lf 11879456909) (lf 11879456909)) (node (lf 34638307581975) (lf 1117010363385823316) (lf 34638307581975) (lf 34638307581975)) (node (lf 6913024067) (lf 972865490374623252) (lf 6913024067) (lf 6913024067)) (node (lf 3162443) (lf 1071975472529522768) (lf 3162443) (lf 3162443))) (node (node (lf 14564139169) (lf 5637570600) (lf 14564139169) (lf 14564139169)) (node (lf 9371810785588483047582) (lf 7305577260705321746440) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 69826572574823) (lf 936849887629803542) (lf 69826572574823) (lf 69826572574823)) (lf 3539321)) (node (node (lf 12013838499) (lf 864791188308672564) (lf 12013838499) (lf 12013838499)) (node (lf 12175328513094792527882) (lf 7010555456314998652936) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 7986798647) (lf 7305766425083811184672) (lf 7986798647) (lf 7986798647)) (lf 94562832187399)))) (node (node (node (node (lf 1106053) (lf 136347495333899) (lf 1106053) (lf 1106053)) (node (lf 56628540137507) (lf 6040387636) (lf 56628540137507) (lf 56628540137507)) (node (lf 5436465223) (lf 8191210127429340741640) (lf 5436465223) (lf 5436465223)) (node (lf 16711884985) (lf 828755800930730020) (lf 16711884985) (lf 16711884985))) (node (node (lf 9887652990688889487364) (lf 3489988636) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 16040452267) (lf 1116998268757803072) (lf 16040452267) (lf 16040452267)) (node (lf 122609976631447) (lf 7453232280287582666764) (lf 122609976631447) (lf 122609976631447)) (node (lf 3195173) (lf 891817192172601406) (lf 3195173) (lf 3195173))) (node (node (lf 14161191059) (lf 131948912115740) (lf 14161191059) (lf 14161191059)) (node (lf 9076626847213796245654) (lf 8634112172065223917654) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 13208400242012121219142) (lf 972874286467776532) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3359067)) (node (node (lf 2214830101) (lf 126450682986536) (lf 2214830101) (lf 2214830101)) (node (lf 13624713411) (lf 6125012661583527231496) (lf 13624713411) (lf 13624713411)) (node (lf 131407411994799) (lf 6051252716781923729434) (lf 131407411994799) (lf 131407411994799)) (lf 3489890315))) (node (node (node (lf 872488965) (lf 963875882433953856) (lf 872488965) (lf 872488965)) (node (lf 26940786647049) (lf 117654187327540) (lf 26940786647049) (lf 26940786647049)) (node (lf 14966972615) (lf 8781587002582412951560) (lf 14966972615) (lf 14966972615)) (node (lf 3162371) (lf 972891879727824932) (lf 3162371) (lf 3162371))) (node (node (lf 1187979) (lf 94562832187420) (lf 1187979) (lf 1187979)) (node (lf 91882494649641645491191824) (lf 9150620994035402981440) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 1558297154224209946) (lf 7305793435686459179020) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3178801) (lf 936859785516154954) (lf 3178801) (lf 3178801))) (node (node (lf 47830836371475) (lf 1144031961552699420) (lf 47830836371475) (lf 47830836371475)) (node (lf 104465551409306) (lf 1144040757645852768) (lf 104465551409306) (lf 104465551409306)) (node (lf 9076870067985174806694) (lf 972891878654083092) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3457383)) (node (node (lf 12819112095) (lf 819749693805723692) (lf 12819112095) (lf 12819112095)) (node (lf 43435608825923) (lf 972865489569316872) (lf 43435608825923) (lf 43435608825923)) (node (lf 202317723467824) (lf 936849887898239002) (lf 202317723467824) (lf 202317723467824)) (lf 6442680327))) (node (node (node (lf 11074183301) (lf 126452897726548) (lf 11074183301) (lf 11074183301)) (node (lf 1417261) (lf 139646433230900) (lf 1417261) (lf 1417261)) (node (lf 1728595) (lf 972858892767887372) (lf 1728595) (lf 1728595)) (node (lf 3293449) (lf 972885282792177702) (lf 3293449) (lf 3293449))) (node (node (lf 1140957193) (lf 6442876956) (lf 1140957193) (lf 1140957193)) (node (lf 3691421747) (lf 126450683084872) (lf 3691421747) (lf 3691421747)) (node (lf 139652943757518) (lf 6125012668180596998164) (lf 139652943757518) (lf 139652943757518)) (node (lf 3178821) (lf 999917877686157380) (lf 3178821) (lf 3178821))) (node (node (lf 12416458903) (lf 1080992560946429980) (lf 12416458903) (lf 12416458903)) (node (lf 12953575599) (lf 7674476113383164837896) (lf 12953575599) (lf 12953575599)) (node (lf 131407411765419) (lf 828753600967917590) (lf 131407411765419) (lf 131407411765419)) (lf 3359091)) (node (node (lf 12953329823) (lf 94563637723180) (lf 12953329823) (lf 12953329823)) (node (lf 1035945575865442438) (lf 7305658325498614562824) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 1859763) (lf 972868789714862112) (lf 1859763) (lf 1859763)) (lf 105562176487464))) (node (node (node (lf 9740205138888510980100) (lf 131948912263179) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 3288719403) (lf 1080963973643927606) (lf 3288719403) (lf 3288719403)) (node (lf 47834326425623) (lf 6051252709085342334988) (lf 47834326425623) (lf 47834326425623)) (node (lf 3162391) (lf 891813893100847152) (lf 3162391) (lf 3162391))) (node (node (lf 14026940553) (lf 1144014369366392860) (lf 14026940553) (lf 14026940553)) (node (lf 105015777091763) (lf 128649974775892) (lf 105015777091763) (lf 105015777091763)) (node (lf 1925347) (lf 7674584206371291693076) (lf 1925347) (lf 1925347)) (lf 3342667)) (node (node (lf 972878685320429716) (lf 126450682724392) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 4362477601) (lf 8191020976244990836744) (lf 4362477601) (lf 4362477601)) (node (lf 69826438324327) (lf 7305766419586253045782) (lf 69826438324327) (lf 69826438324327)) (lf 3359103)) (node (node (lf 15235080355) (lf 100062001020980) (lf 15235080355) (lf 15235080355)) (node (lf 15772278987) (lf 7674638242969750470664) (lf 15772278987) (lf 15772278987)) (node (lf 16712130775) (lf 972885282389524512) (lf 16712130775) (lf 16712130775)) (lf 4832264203)))) (node (node (node (node (lf 1597573) (lf 100064618414134) (lf 1597573) (lf 1597573)) (node (lf 88859811120685952419553286) (lf 131948912115764) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 6375989323) (lf 972885280778911752) (lf 6375989323) (lf 6375989323)) (node (lf 1720444884563640414) (lf 972874287541518372) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 774698310208405636) (lf 5637472284) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 8781505959783715651750) (lf 8855401031261475225664) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 135804653068439) (lf 828759097855049740) (lf 135804653068439) (lf 135804653068439)) (node (lf 3227943) (lf 1071961177267748926) (lf 3227943) (lf 3227943))) (node (node (lf 12013756563) (lf 6040485916) (lf 12013756563) (lf 12013756563)) (node (lf 136902151184567) (lf 9150666042126304673878) (lf 136902151184567) (lf 136902151184567)) (node (lf 15504007367) (lf 936849887495585812) (lf 15504007367) (lf 15504007367)) (lf 3490139)) (node (node (lf 2214846491) (lf 1117010363385823272) (lf 2214846491) (lf 2214846491)) (node (lf 14161600707) (lf 7453178234893030866952) (lf 14161600707) (lf 14161600707)) (node (lf 140203773452463) (lf 7231844337501482516506) (lf 140203773452463) (lf 140203773452463)) (lf 105557411463179))) (node (node (node (lf 1409392645) (lf 6040387595) (lf 1409392645) (lf 1409392645)) (node (lf 1400875) (lf 1117010363385823284) (lf 1400875) (lf 1400875)) (node (lf 53331750412361) (lf 5682263784414951669772) (lf 53331750412361) (lf 53331750412361)) (node (lf 3260675) (lf 7231916401692590342182) (lf 3260675) (lf 3260675))) (node (node (lf 1695889) (lf 94564442800156) (lf 1695889) (lf 1695889)) (node (lf 132504104607919) (lf 6040485960) (lf 132504104607919) (lf 132504104607919)) (node (lf 53332690034775) (lf 972886380558991372) (lf 53332690034775) (lf 53332690034775)) (node (lf 3375413) (lf 122060287705182) (lf 3375413) (lf 3375413))) (node (node (lf 10256777044238822162438) (lf 131948912263196) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 434221) (lf 9372026979807314968678) (lf 434221) (lf 434221)) (node (lf 2040049) (lf 8781650059574266019860) (lf 2040049) (lf 2040049)) (lf 3506539)) (node (node (lf 14966579355) (lf 963864884029063212) (lf 14966579355) (lf 14966579355)) (node (lf 56630151028807) (lf 6493992579054663139336) (lf 56630151028807) (lf 56630151028807)) (node (lf 16174948529) (lf 7674737332057157451802) (lf 16174948529) (lf 16174948529)) (lf 126452897726492))) (node (node (node (lf 73735) (lf 139646433132555) (lf 73735) (lf 73735)) (node (lf 26941055082509) (lf 1144040757645852724) (lf 26941055082509) (lf 26941055082509)) (node (lf 5704933395) (lf 6493929530858903093260) (lf 5704933395) (lf 5704933395)) (node (lf 3244301) (lf 972888581327110182) (lf 3244301) (lf 3244301))) (node (node (lf 2214731785) (lf 136347495333916) (lf 2214731785) (lf 2214731785)) (node (lf 12282388627) (lf 1053968763756265544) (lf 12282388627) (lf 12282388627)) (node (lf 1144036915261587614) (lf 7305604288900155785236) (lf 1144036915261587614) (lf 1144036915261587614)) (node (lf 3162439) (lf 972891882009526342) (lf 3162439) (lf 3162439))) (node (node (lf 14564139159) (lf 1144046255204073500) (lf 14564139159) (lf 14564139159)) (node (lf 140200686117039) (lf 5682263782215928414216) (lf 140200686117039) (lf 140200686117039)) (node (lf 130857655943338) (lf 7010555464011580047382) (lf 130857655943338) (lf 130857655943338)) (lf 3506547)) (node (node (lf 2617548835) (lf 963864884029325356) (lf 2617548835) (lf 2617548835)) (node (lf 44535120453641) (lf 8191102041038283653128) (lf 44535120453641) (lf 44535120453641)) (node (lf 8523817079) (lf 7305703374689027883040) (lf 8523817079) (lf 8523817079)) (lf 9060483112))) (node (node (node (lf 1138699) (lf 131950455947360) (lf 1138699) (lf 1138699)) (node (lf 3154468903) (lf 8855401025763917086774) (lf 3154468903) (lf 3154468903)) (node (lf 12618104422856248672278) (lf 7231844329804901122060) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3293463) (lf 7305766433879904206896) (lf 3293463) (lf 3293463))) (node (node (lf 7674638256168252833928) (lf 105559156588572) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 135802505339063) (lf 1117019159478976596) (lf 135802505339063) (lf 135802505339063)) (node (lf 15504007363) (lf 7305658332095684329492) (lf 15504007363) (lf 15504007363)) (lf 3260753)) (node (node (lf 1269787) (lf 100061195714600) (lf 1269787) (lf 1269787)) (node (lf 106115691323553) (lf 6051207670890045292552) (lf 106115691323553) (lf 106115691323553)) (node (lf 110620845065368920025317422) (lf 7674728322658879438870) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 3473791)) (node (node (lf 1351717) (lf 1144014369366392884) (lf 1351717) (lf 1351717)) (node (lf 1712331) (lf 882806691161735176) (lf 1712331) (lf 1712331)) (node (lf 17114783927) (lf 7674737335355692335136) (lf 17114783927) (lf 17114783927)) (lf 117653515960331))))))
set_option maxRecDepth 524288 in
private def p32178 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c8c36846f78da61bda341c7710d05415e04080db04be01040495055820604ea829c08b037e4122828c5bb059941060359040a09f06d406946ad8d5a091a826c2970b5519b634681cc816b19b405a407d8046007403e504b81fa10ac069504981fa404e21680d29ff31a6c04b467b85223fe2335c05f016a017c33587610cf6404c09d504787be41162d7844aa08706b435150418a4e08a24d9c567136540fe0428fcaa07b0bbc320503b8dbe193a322c05f010e191481050398d0a1b82797c05f1e5d40660359018a06f1d643994fab9f5602d27bfc27f1efd40d607e90328de31dcc3785033811a0a2c069466780be02d433387710c9e01e40028774a0630b1406949ad80be26b27d6c0b51f5a04f24d6c077000e0f121fdc08f07f526a64d489ad0aee26ca817c06b051a034a816c3e1089140ae0d480832055405e02f90168d470bbc351502b82160bbc7e55029817e0b4280ed01d07f5409e01b8096a04b194c3574f2f846a0ae47978f7ea043105402f83932041408e02f902187be0f1a80dd01b0169407e37c844aa03b00940694f879f0e02d280dc66b0ca601e280cc52d07ad405e00380768ce319c405a501580be04f2809c2eb044d3fce2718ff2a023194c37e500f8cce02d27c0c5bf08a91dd67c0821c8eb31dd43ac85cca01b16fc168500b80be08cc01d80748d77194c35d4f7b9ef601ea804c0df046a09e4351500786ea0ae2802c4e3089d3e360ce80bb019a18742c183530b5a0dc416846a380be3ee439186a30436003c0028f8c9f73017c32b867f1f713eae7d5821e8d9f1d1436750038b7e0b327c9c0b51f26074a800c25705913ffe7d786869f37005405a8f9b0c751ace39186b29ffb034422a46db8ec21b6a374c6d30dd13fee1bd8ff98b760b4234dc69b01693fde02982671feb07b410446698cd202d2784c0b51e1211227f9c0b5089e3c2678486668d1307ac3444ff180be035c04980771fdf194c32f4fed88c212fc25a475180d61d427f5c45b08d9090604282408d533d943b587530d5208e27f4c31d06293f9e38186d30cc93f96077826905913f8e2ef84c10d913f1e04480ef04d23f1a36ac7670da9190e32187029fc30a341134fdf8ea61aa2324c6490e191d4614687509fbb3cec2734fdb8ef61c663ba87188ecf1da43b3466f8cde02d27ecc7150e5e1e02383c7750e0d3f5e2f484c30c451dde3bc87771ed53f5621780d29fa710ec26e4fd183d608222bdc0630cda1a8405a857b04413f3e12186ad816a3e6c35646ab8ee21aaa34fc7610d3d194e3b086529f9b062c0e64fc980c608d47e44fcb80c202d47d681429f9300e403a465d8ee619727becf7d05693f1e029809e9f8b1dcc3564fab9f561a7a7dec0631f793e9e0cf818d016a025434dc6670ee2196a322c6e90c8702d432286708c731a6c35186390c86193c3738fa69f8719ac05a4fa79f4e01e27e0c38f1f7f02d41e3866b0dc71d843714fbd83c608727ddc39308f20f2a7dcc075000604ea7dbc04d1e193ea67d480b49f6b023c7d9c42901a53ec67d680b48c83190405a4faf8ec219ea7d6c67b1f571d8433546418c8219b27d4c66f056e1af632186bc9f4f001c1e34fa58aee271233bc7710ced3e8e030803b01be3e8603a8f7b816a3dec3274689853201ac17d82268cfb1d1434446418c8219f409d4f899f121a6a7cfc1a702753e763b8869a8d0b1dcc34246df8ee21b7a7cdc7730cd13e6634681ce9f2f03947ca4f879f0e19ba7cac1cd016a3e4e7bd868c9f2302ec1644f8f8cfa1d143504f8d827601d47c5c6771f131dc432746738ee619ca7c3c21b1f0b190c3514f838ef61ce63ba87389f031a8c05a86430cdd3dfe0f1821a9efb02d435b8f7b8ee2199a7bcc06b05321d460f582268c8f191c3a84f77803e00c41044f75809e3c0a77fc5df1dfd3dce2c6862e8d93110c79f464b8c961b227b8c1f503ee176a7b7c46f0e1a183c324c6490ed9193632687769edb17843054f6b8bbe188a360c7750d81193632687630c1d3da62f683c108f93d9e2fc831f0c313d962ef860e9ec707c40194f6189ce11643958f5f8e1211ba7aec5eb0c451b0e3bc86c29eb713947acc7070eea1ca27abc45b08dd3b8e2b783c11dc53d561e08ee68eb71d6c2e64f5388a61702384c7690e113d462f9862e8e2f1de438b4f4f8e2e1de43b14f4d81f20b227a5c5cd0e361da43ad4f4988fa3d1e382870f8ef21c3a7a2c33106660b8412a4f4383f60a5c12a4f418c3e16c43bb87790e953cfe3058f3d89ca3cee3b387690e553ce62f5834905e13cde22c846c9e6b0cc419a808d03da0a5412a4f3386b60cc2798c08f08620e741fd4f2f8d361dc435b4f2d886e070c24e84d88d971dc43654f2b80da0f4c30083d09e531b94793c7450cf93c961e98f238a3e14a42ed4f21818a032c01941f183de07c42ed4f1f80da10c41e84f1d8876034a78dc42d1e3306e426c47218ee21c8278bc0b9018e076a78ac5f30c313c4e21684549e2303340ed4f0f80ce03d403e4f0d80ce01f2785c0f907020b42784c7710df112a614885a8894712a42e884a29e0f10ac26dc06d072a0f4a26bc4db019e135a782c42b08a93c0e03380f700f93c0621583d0892f125c24181769dff183431087631dfb1de43bb4efb8242062277cc5e50c1d3bde0f98293045d3bd625f84610965) (ReplayFast.packedGroup 6 0x14be24483a10c5a14bc1e9516d806e02528b5c4b107d945a636986b4a2cf19f43308094a2cb069c0858180a2c7038c20a8faca2c3078c8afc547048d45762a38580a2b7023414a80d2a2b3157479851578532089a8aac103021630fa8a9c63b0ca13eb60308faca2a3040c0c8914f834e06047ff813ca04b4094120514d84b6452e0f18240a293016c01951478c06176a8a2c0bf017a18ac2d351438582450604d826ea27f09dc0f08259048544f606880bf227701f41145139837604640a751378912446e21b83d699ab10c488d4cd399a633542448ccea26b06847d88140a203440427251338a960d1411f832e85a71c7c3c0871d0e7a15a42a485c30c3d0b2e16980bd059544c61aa82db065d44be2b785b2a25b3bf430f512ba242130c89383450e0e0e1c3949129838e139a893c45908dd448622c9120a24b139c891c72d0f0144867eb846f0e121df288fc5690c41447614a836ea2370e741e951198982139a25dc4cb0975445e22c870708d944563028314a22718140a48314a223093c19a510f8ad21532886c4f70ab5442e38384c322131ca427244b7898212da883c76d0c1d4416041808721d2116c881cf5f0e354406394872b0e0e1d9c23785c50c1d40c615e9030a1ff164406950fd85860e2287dc24f0ab92036127832e8f831f041a0880ca1f30b0c2e050f783da095287ac60b21e71d9c39d50f19fda43be875871aa1db071c1c350eb8ece183a874c45b0971439e2fe8634a1cb018c37386e31f0a438e7e1800b0439438604384210e81437e04480ed01a5437600d8208a1b70e541e85037a06e1462841c1cd2106024a86cc0fb03b5435e32e86e0a1ab0f1c81d8078994309f41448ca0a1a706e407d9012a1a3018423c87691e52050a867c03f00c20364865875f219b19dc32d50cb832a024a864c27b06ea0d3a863c4fd0ab5431613d83750cde1b441a750c381b6010c7fc50c1807a0f741e390bfa07601da85ece8d21770f7474450b98bfa18ba85bc0932106073a85ac0f5009f013c78650b3835a0bbc09d4eeb829e12340be4edd81ba010c04b4edb9dba10642118eda9dbb3bac20b8edca163186c270439f87420e7c2ed46ad810a0a043564f899f120872857c28f06f64032856c42b07a542ae2c7862ca153116c25950a783be402c7c4821aa01b03f480650a5886e0f62851c18d0399428620c8740a13f01a40e080d2a13b00dc1f0909b80ee42667f780949f3319dc7cc50978b12157a828c29120a1413e034904ea12b0a0c7e1509385b60cd2848c6850d1e0732847c35901a5423614781c520913c760e28f1ca11716a42d384fd0ac142261c783c4a10f04440a7505f838201a482f5085839e0254841c65d0d1d41e621d90789e3b0a7478e5081886e12741eb507f89ee158283ec6750cbd41ee8088448a0f318ac8365077806e01d283ac13d1f1e0882839c13d20e33c9c00a4049809203ac786506f88f2050a80fc741203d41b614e85a8a0d704f47ff8182a0d31c8c2c05067872a0f62832c65300f141561c783c6a09717f431650478df21122816c62b053a0dba815c7150b99409e085819f2047196c3418180a02b024c802865ea01f194c03d439b87360e642ed500983561d02803c0751f163e7a802c65300e91a7639684e486331a747e2824686230c442e983188d631ac4367834e8cd701ac3354f8d884e3e327fcc0811ff11dd603187749f57018c7d5457b850e15ea7d3c0d91f4d3c960368f249fe303a48234645883a1912797c2791e5d18e603286389f4706847d14fbb81c640b23bcc41920091dce13d90068ee30a148154769883e3eea3b0c0811fe11d7e0d090548ebb01b4825475b834240523a9c1a120111d2620b90228e8f0204813407980be01e203ac05f00e901de02f807680f7017c03d41818106060210dc0630435025e04080968487021412141838106060a0c2c08303090f1e03283c68127020404943ef810e0fba1e2c06507890f2e03283ca879301941e4422180c6088210ec0630439087e031821e828701840a1413d80c204f209fc061027d050603081408277018409d43ed810e0fb21f8c08707e1025604080948133020404c4247810a091a1f9c08707e5091604282448e8b1da43ad47358ed21cd2389c7690e251b163b486c48d4f1da4353463d8ec218f233ac7610ce91d063b8900e8c6f1dc431b472f8ee21d02377c7710ddd1cb6397872c8e3f1cbc38f47158e5e1c52386c72f0e191cf63a9873c8e6f1d4c39b46ed8ea61bb231fc7790c7d1cc63bc87308da71b4c3a447258da61c92381c6d30e051b7636986dc8e471c8c3a346998e461a62349c7450d2518ee3b9863a8db31dcc36c46978ee61a5a2e6c75f0b991d5e3ae85cc8c7f1d5c2e640158c7e005231ec63d002918ee31d80148c6f18dc00a4f7f80c63dfa7cfc10b00c23e7a82ec19f20b9406621590189fc301ac7f04f43811a3d0a780c06d1e01418e07d8f12844f01ac113422f80d608ba115c06b045508a60358228845b01ac1164255811a09521e9c06d07a5053e034814e813f022404f4efb81163bea0c4c08b03110f5603683d487af01b41eb43d180da0f4278fc39d1e3d3c3e0268f0ea0c303dc7db4ef780d63bda82fc29d1fa941760418105031606027e4c0e11f91416e13d80e506ea0aca1ecc06d07b141662c486328da3)) (q (ReplayFast.packedGroup 6 0x1e147d84b5b8fa212bc23a850900d2019c5fc8c0917962e440b7816917722ddc0d08045020604f433c865d018e019c010840f03122d6c421809497f3032c06384dc9053142429c83df087e111422187d10196031c03387e717921374033806b17ba01a45c7861b10522fe4315920b0f22222c860861103423f725fcc06b00ce2f740ef8069171e017460a862f035a0bbc14285bb17f208c43c28f86a18301ac0338bdd00ba30ec9058287236920a6035806717ba01a45c785ff0c4a17ec314920b1052305283ec05d05de0a143c391349e8f01ac0338bdf179608c45fd488990862d845a1818d16bd210e4218b4903222e52421c19503162d1a41bc09520fa04ba40fc0670102021c5a7840518051f661438279181616ec5f647d1906e1f4440f86171086222406480b900da01ac7a38e470a7e1f6416892109e8f032405c806b00ce0f7c1ed8bd117fe14fc3ec850905a2486a444c6170a7e1f7c41c80c9017201b4033887f05a20abc5f683df1ced219e4168c00909b004c00290d49087485c40fc323103d20f601e883b80ee0ebc36c8650903f222409287d110ce210c41d84ad107a207c0358069240e0c4442683452241207e41b87d1095a032c063806b103e136472748678a7e14ec44481250fa220dc25690c110ce214c221885a90cf20dc43384431e8d430641b83e12181482622c8f68a25b0b0c1c54f4790c621ec22c8f691e8e11c2444d12d0fa220dc904853b0a7e12b4444844310ce216a444c06d10c621ec1e08d1c90cf222443384591ed23d1c8935209a25a1f440348067108620ec2568173107a071c7b0512d8fa2482491384ad106e01b489692251d6544b606580c72259489e41b806d00d6391c912c3df244a20ea904c7d1106e032c063806b00ce12b45e88c09225b137c903881ea18320dc036806707b63002425c06d10962db61ef83e11a49212e036806710672dbc1ed8b6c905b0f7c1f08ea0903f207c3ec87de90530bbc41447e780da019c61c83df1dc91f4641b882d24120c8c19088330fa11f6629f87d908861f9a419c06d00d620cc42583df103e3972425c06b00ce207c5ee4833819202e4035881f0a7e212c41982d1055e3902416c83700da01ac0338c391cc63b941ef87d91d7e0c8440fc53b0a7e207c9138443105a08444444ec9871e430240fc53b103d20de9148321106e44b49168ec8a45708c41198bf89d9314fc764520b80da019c61d851318513b2606580c9018e02e4036806b00d2019c16884551866363c7308edf1d1e08d43e982ef1d9240b477785132415489e412821110f520de9148323225a01ac7318eed24560324917912d00da3b9441b92270a7a1f641e087e0a45f08d48068e90a45b0c8c914522b80ce30e241bd229064601a4896806d09461ff641b83390ff948a689692091d7d489e06580b908aa3bb2904c0cb018e18648d685f309bd305e034806717220bbc60b512d8c2e482406580c7095a137c06580b91d7614fc22a4727a25a1c9a912c7a302521fd2911c62324431a743c047d78e0e11ca3e8c7d706721f4290fc263059148761ad8388a4372f041188beca43301ac0338bd11c7a08dc7094847846a08cc70d481f903e084442352098be612b430b92152411485e41983390fe9485606580c709b1484e0368067180208cc710521180da019c60082351ced483e2f6902b1ed14836272870f0e4d482e29d87e0a41318b475d91bd819602e48de520780d601a41ae8310935b195437283df135943260d190c8a40b09e4872520384f21dd231cc6390439480616d8330a3ff077c8fec287043947ee2249065a0ca1bf28fcc6db0de547de79083d2a3eb10e41e951f38a5a466a8f8c0bf017a18ac2d551ef81f247b61bf81daa3d717fc31751e984fa036c7e151e79ee2089a37ac3ef0afe1c8c37a51e5896206128f1c08501062fac1958ba0a3c3069c0858142a3bf01840d7866ea3bb11948edc3a50bb5476613f8220a3af047424c814ea3ab06b40a1506b834e042c0c5906a8e3b1cf438e51d380d608a401480d28b1b16342fd862ca3a317fc1ae8630a39f06dc8ad42d389820b4c2e385c50a9247367c1861e85a7130416991c8a397181425051c9898212ca8e3c56709da15228e2ceab18160f7475a51c397a239141ee8e46a38338ec72485471ca146fe36082e89f133e2403c4f738bf63dca64ec25f193946f62dc8454a37700a411351b99dfa1882673c5cd0e1a11b266dcce719b6063462551b781120234161826ea36b160c391866ea36714742ed5097811e023484b476f8bca1dba8d8c39322a51dbe179864b8c1e192c3b751af898212d28d6c5f70c3146ae0ca818b18dd46a62c485c0a34f17dc2568618990f064464351a5852607cc11451a39f1604ea0fdc28d233507e60fc81fb0bb5468677a84bf0e321ca4273519f810a09dc337519d887618ac2d4519b83d608a28ccc06303be18da8cbc4210726144c1e551958a260f228c9c10b1f594646043841f0e81463e14281b11f85463606d80e51691462e76b84e31bed46262a18254a30f179c310518581f206dc069518381f246060dc80d2a2ff3a9c1f08eb8a2fb10e41eb47778eee1d8a8bdc45b096945ce0349172a2f316cc8bbc6470ed542fe85f83c4a2eb3f6c25a517380da128a8b8c4390c5945be07d80ed18a9341e13c827d1a0d) (ReplayFast.packedGroup 6 0xf7422287d1019602e4035888b08aa398476985091c6e08cc3f4488b97260f7422287d100d614e44458bb9178614245de4bc39da646f476c4bbd8fd22eee5dd8233046e39842df8e409777385471b82350b7e387a5dcc3dd00d6144c73084091cad2e4e22287d1019602e4036806b1dbe397422a85bf17263a325cbcb8311152e4622287d1019602e40368b911a622e5c22a4b9d880231425cbc06b00da33fc69885bf1a2a2e4e11a8b86972311141ee86f51a5201ac68087d10a1233dc1198b878fd22e0e79e86108deb032c05c84550b7e46f4035840919fa34b468980e1046a1bd41ff8d268deb01ac67e8513050e10940348ccd019602e422a85ad0192031c02e80210046021c1c986f50a86151c684825504ae3df40d3818919b91f6e222806d0fb6347c68e83dd0812346a3edc7db02c611140368eb11d720f742048ea68fb701a4033817b0fb62e063e884ae96ff01b4035806900ba0f7401e8e471ada379473b828701be068403a864f0ca2195c870865d0d7a3ab415c8401039602546564b5b9d5e21d61ee8ea48fb71114035806908ea20dc1ee87db1d76392c6b78de71d4a122c24180df034214242828e230bb6402c32786770eb6050408582ef1b6e0ca474c47db87ba032c05c806b08aa1f6c2df88750a123914447c2351ce921d642392188fb711143e887e922021f6a42dd205001a0f2a41bc475019602e403680691d5e35b46f2845501be08646da810b0eb63c9c32a869700ea00dc01e8cad08163a8234bc06d00d6391c2df9210888b1f44036806b00d2019c22281310d2e30047238d6d1d6620b475888371a3a12bc0b184750916120c6f285050a1206842ed8e212016193c33b875b0282042c1778db506523a5a41bc69700da04c40338c01105a01a46b6806b1c8e111422180c7024a040c41b864f0ca2195c33b865d0d7a42cc74b885b195a21d48f7817290eb01b40358e470172005c73b921104f20ad412b809e90b7019c0368c010072031c04a8747032a06446f28db5065647bc736825b1ced20de033806d180201ac723900b0a123882106c081006e025432f865b0ca63ebc3a08075041a04ea3c8c195106d1a5e34b87d1095e1e423f3c7e71b42064464047e7832a062c63647918196031c26c87e68f1719dc09d46978f1604c421f84450f221a5c23a83e100da01ac034801700463b3c4258d7b1ca605bc0818df30eb619e4793865d0caa402c7e48e2d1d06082412b82690e8e32da34bc4750fa201b403580690a12216c0b786971ab6374c67f81030eb619e4342806d00d6417410c8dac8d2f05bc284850500da01a434b8cd31a9636246a9848b090608cc80585db0c9e1a0c43a8d77065241746a1487580ba068c14288718f0a1d0234bc16f08ea01b402e887110ea095c34b900b1c6a372c67a848b0906040c7e485db0eb6387433c865d0e8e223c6468e2b080a20a40438e2e911f0bdc1bd83248d2f01b402e864f0ca219dc34b813d02820024001800f02061d0467a820d040521d606480b900da21d4327900b1b9633d47e48e1d05920c741bd907d1c5521d6036805d0cee04f40a080090206042c177874119be348c13f832b1a1521c60b7806d035a069c0d08def1b42380c24584830652176a42dc06d00d601a40338d871cba34cc0ba8e330206402c327867721663b1c1be8f1690af177c30f47918f160f84098843f088a1e42414c2ef050a44d23c8c47500da05a40b08ecf1c0201a40368d87034201ac72e85091c6608cc805864f0cee1d6c0a0800902160bbc7d18dc11d8e09fc1958e708f1704c4033806d18561e2c21f84450fa230a40b4816f16de2ec43c887d388ea12ba3c8c06700da01a45c581a1020601ac5eb80cb018e3eb41438285185a303c3c6c62b09b91e2e033806d010608645ce413188861f441ed8131111e18443b2870710b611b422d8874842b3f74308413187b60f7c21f84450fa2019c0988bff1842019c1ed83df183e12bc0b78475042a2eba28ac39307d908560338069171206840358bd50196031c01084dd042a06245cd45118a26160a10ac0830ee2464c60682870c56308a098c3df087e11143e8806b00d2019c41484af08ea04c45e88b85103e1f6410c8b99041f069c8c941318fa220a42578445087e0f7c5ad85fd08ea142429c850500d601a4033816f02d22e4424185db05aa0864107813116ca2d745af851103421dc48c98b6b050e18ac5bc420f80d601a40338ba516fa2e5428881a70ee2464c5d682870c562eea098c2d50a1214e41ed83df087e1114035806900ce04c45c08b7f0a2201140ef821516f60414107828704f22e4c2dd8b828433031c0108188842b01a4033819f03462dec1948b86841f017433486710c761ba41dd8214826301ac033805d0206068409e86811f5e1ba410a83bb041e2ef40988fc30102021c5a5840517b104c602281a1020604f433c86730d0a3c9c035806700ba02a400a81e1179a04c410c906b065a2e5a098c0450fb60804098421988b611b4382871720ba12d2107c103027a3c9c16a8511041e3eb210ac85711160f2c30883930ec61c5c8548870841f0a14033805d077608641078215002a1f4c02282f71785144604380830f221e2c3c690e90a22145422d8f4a972301ac034806700ba18b45ef8b9117722ddc2dd81a102062fec7a3813d04f2))) (q (q (ReplayFast.packedGroup 6 0x212a5cec06d00ce2e365d78bb507b62ec25bfc3db17b52de65ab83db16a12dc65f883db17ed2dae040827901b619c25b3c06900ce2e245b2c3db1719212e033884b16e51bd68bb85b0888f0584036806b088e1bd4723816919fd1bd622381610dea2d94036816f02d233aa5b2c44702c201b468e81631bc91bd60658b65017211542d686f5007a111c0b0848b00da01740e380df034a2d9c34b91bd0b7e01d475a8b7f0c9e109c143878f0e812d9e0d280df019602e422a806d00ba05a468391bd0b7e34d468a8427046a01d432791910e8234bc0408b9c96cb1bd41f0844702c201b475781691a612d8e177875290db1804255485b84be025a37ac44703ce05840368ea102d2349231fc2791f4d111e1ef83dd0916108c0f38161019602e4036806b00ce017422381af08f218fc5ad8e4508aa46f42df91c51cea144c070823510b633f231fc16103ce0f741ef81690dea34a2223c0691ad605a466641e790da05840b481e7091630b4211886d0752058403484470dea33440d7863f081e315231fc3a90dea01ac680806919a2031c02e802102de0624676863f19c1111e033840916e5079e2458c2d084621b40b0806900ce0f7c5ae847903ce138c0b78b6083cf019c5b3850916c6079c0348b5d035e0174223864301ba103c5a146438c861132223c44716c92d9e0408087168610145b84b658b5a019c0358b6503be079c0348b5d035e01747e186710d3e1c942678b790eea088411882ef16ce2dac1bd87da96f3186c2d680cb0192019c286856f0b522de2616c86d091601b42048c2d1a6201b40338b6f1a0e01a466781af0832038c0358cff00ba334c7e186530a12402c67a4d0780d601b467f8279050a0a1c68a8d231a6a0dec2dd87da99a701b4040808718a210146974c2d90da303e0b4816097f315bc28b4b918b9e12aa31fc0df0c7d21b60b0848b00da1024201821917f22e4468e8eaf1d5a36d4258816310da138c6f24bf980ce08642018409180a2da46018b990962058c43684e317552e4600b840900420f7c0998d1e90a7174c25547dd8bc6183a324c64908d905860b08409172201b40338b751a660f74695463f821618fa0b0c48b00da214c66981610fba303c5cb8edf1c020f842718bf91d9d1f760b084bd22e601ac0348c2d07ba0f7c7698e611b1e142423c8e3704661f7267ec0e1046a09e43a08fad0c9e000c03a4cf78c9e01d2669c06d19a634cc1ef8d3699a7019c5ba485380da214c7588c8d87be3ae2616c4bd22e601a40338bb718662e3c271847910c5303e036806718512ef60f18774911f09fc7de487f8466429a3bbc7771ec9214e0338c06906f08c490148298b2618ba3edc0c901720b423ebcdf307be37d2245c7db0fa2220441b882910f6178430587650e0e122c1ee885289171f5c24581690fb61f44440882910f6178430587650e0e20dc035806717a2144c60591bd180a0f6c429c47310a520a63eb88370fb61f44440878f0916032c05c806d00d601a4033805d111e303c0b48bbd18122e14257816308ea18045d585390a0a115443f8537180a111c2b2841710522ff477f862b1109303e3ed848b106e1f5c44780cb0172019c6078bff07b6301429c8454981f122c0b487d6911f0f7c06580b900d6223c0b485090a7211543ef8e4b177708cc711488f87ba0f7c06580b900da223c22a816916b5223e036806b0fbe05a45ad8e450b7e223a3ebc8370fb6032c05c806b00ce2eec5ee87d7183e0f6c6078c328faf1f6c3e8888110a60ea43eb8610981f11548de8539241621ea5ddc7db106e0f7c5fd80cb017201ac2848bbb08aa39845afcb5f1c6d2eee0358bba97f70f741ef80cb017201ac7698e5708aa16fc5ef90ba906f1f6c24580cb017201b4035806717f620dc6148e5d1d9e0f8476f84550b7e2f7c74648378fa201b403384af02c605a4600882d106d2fee3ed848b00da019c6078bfb172d303e036806b02d2391c28492130fbd2eee5dd87de97f730a45fcc50916be38ca5cbc06d00d63972245c7db091601b45cb8d3100da019c5b7884b00d633fc2848b5f19e91f5e3eb8764972f1f6c245806700da2dbc0358cff019602e422a85bf17be3452245c48b07ba1f6c37a8b9697bf08d43ef4b9787ba0f7c6948b970a1233da5cbc06b1a022d7e11987de8c7f0634106448b8fb6019c5bb8b970f1e11d40358b6500d22d745b4805d03ce18fc5b9884b082e2dd40b7848309162d8428285db0342039c414919316d60ca45af463f88ea019c0358b6500da01a48de8bcb16f22d84289816f10f6180429b85d5094d079e033806b16ca032405c8287050a09e45bc8b6b1ff62d9a0f2c1e703ca18fa5e6c60b0c7e1d8a5cbc067242a2dda3edc067088a1f6c3e88b9716d22dd40b78b61095e019c5b98475179701a40338b5d0342032c05c845500d62d940368b6f00ba16fc8de8b6716f2341c07284250a262f0c1e5800d00223eb25e1c6e50dc63c9c7e1800902792e5e3ed806d00ce2e5c600816918512e5e3e884450fb6032c05c806b00ce2f0c6028bd108aa46f46058513172d2f0e0b487db00ce032c05c8445186611540358bdd0fa246f49058b978a722e5a5dec06b00ce2f740b48bd09723008400b81329117150427a850a8fb71f6c5c8816911152ee60418fa6911711145c1888a97270a14351488b9726) (ReplayFast.packedGroup 6 0x30141ed881f17fd04c60978067002e0de460283db17fe05840348b85020601ac5e8806d21662ff40f38c0902621f444408777110a18ac3148c0b0a2621ec282853686f3019c097840d169e0ffc00b8067025e300c20e808702c210245ff8047071e01a45c2810300d62f4406580b900ba0de422a87d90b7e08645f68b9901b6069c3344379810201ac0338bd10192017401186f10cba18ec5b783ef03be2f8c2a18bc104aa095c131809701b62fb2109c03f0102040c0d08b6b01b2197c32d8faf0c7a1d04109813a825f04bc07080d7002e0f7c1bc8e79081a327a1bcc0cb01723e0409780d7002e0f7c0368b5b081e32c2097c01707be01b4035812f06f22d6c725900b08890de60b0812f002e0f7406580b900d610247228fc91f0239d2097c12f06f2100c0b0801707be01a46b7810300d6392c32780391d6e021c1c99199088b14247114379881204ba0f3c1af08f204f2097c01707ba01ac72283df1d4a195c35e864f0e5e3e7406580c9017201b4033802308aa46f42d685bf238a39d4212851304fa08d415a8fbd0afe095c8c48e6a802f079c097806d02c200e400b80691ada1a5c75780e300d6391c02e83791d6606bc20c84451cee1ee413c8fc910e2193a222c12f03ce0584034806d1ada040c01c80170d2e3abc07183791d6606bc20c8445018e02e48f6444580d201b46b6806b1c8e01741888e97050a0bbc3c3864086f304bc03681e702c200e400b80691ada1a5c757806b1c8e12f43e8844511022d741bc834505de0c44412437980da39dc0e38e9706fe20e41bc86d50c212d760f3816100da04bc01c80170d2e3abc25e844500d62f7c723469780da032c06380b9081a11548de8cad0b5a1a5c2df8eb501ae01d473b827d0cae1af415c837121b104be00b806d025e303c7468c0f16ba05840f3840f01c200e40368b971f92193c32886770cba142465f806d012a025c0c8885b04b62f146d4832b1c31303e0b780168127097c0494bc580da01a46a98e2b020642ca5aec01703ce04bc78b837d00da05bc85e80e100da01ac0348d871cba3b1c11a827920851e0e76783e11dbd04be1c08f16802f079c0b0806d0f06379400b8ddf025e01b4206840f16b904be03680391902035c0978bc50cbe02525e2c06d1902035c0348d4b020601ac6e986531f5e402c8598dcb1bde14248578b5d9be60f846ff412f80da320406b80691a96040c0358dd3019202e43f38b5d1bde06b414282ef21661a8c33f82330da2372c1a783710592095c131812f1bb12d7606480b900da0dec1958dd9200204be035806d1ba6078c13f80d704821acc3318746802f058403680690f06352c081806b1ba6079c7e482790c9e1aac33b90b31bde04bc00b8c810fce0cac8a68dd8802f05840f3878300da04bc0358dd31f92195c35e8279046a038405c8017013e095c19e82b2825f01b40348d4b020601ac6e98fc90c9e1944339865d01c200e402e812f16ba37fc5e28df3075602545b78c811bb23fdc6e59199010e10046fe4bc580da102c04a8c8096bb01b4070843d07c21f5c04a840f19011ee6036806b2422391a3c1c7b90f06079c0b0806d00d208643ca8d851b7e45940d0810301be00e434386830cea1a34096833903991ee63c181e702c2037c05c806d00d601a400b819503161ee472d8d85197a36fc0d0809f04ae2d747e382651c6239bc80581df04fe40925aec06900da36140358e5b1d162d747e482350d46193c76286ab0656452c73747b98042031c0b081e707c206243dc4b5d80da09e4142827f1cfe0cac73447b9831601b43f3840f1b751ec62f1847d0e2a441a3cacbe70f711e0e3c181a100d201b40cf82191a851e0e0f381610072032c06380b900da008422a87b1081a10240c487e70f061ea45ae83ab178a197c5b585bf194a08d43ca4bc581be00e4036806900ba194c03a8fc9176216fc6b14bb19f5e040c3af820b0c792d760368069196e35ec6dd902716d51ec60f3806d02c201ac3d8840d19291ec6034806d00d6356c08180df007206545b5865f0cc23ebc349875b1cba073c23a84af0fa212fc3d841e780ce01b40348b8b02c230040f38b5d17620684081813d1f5e1a4433f86bd0cf2303c61380e717ce073c0ca8bc516a52f9e2718444978b039c033806d00d22e2c0d08103027a19fc35e8f2700d62f5c05c805d002e027c12b8c1917ce2f14132844308822fcc3c7827901693066033806d00d22e2c0d08103027a19e47e2806b17ae09fc8a54c0f80ce01b45d880cb017211542d68c0f007e011c5a9840b1831303e32e806700da01a45c5810300d62f5c02e8b6b16a6102c60c8401178a30945f3839116dd2f1605c8017013e095c035806d00ce2f5c5e58265178a2fcc118827901ca0ad25b5c19516d52f2e05c801704ce027a5b7c08503c618ea5b5c0d901292d8630d836e96bb01b4033816f1851212e302831a8f230654842448b807e03643c844478c2e12ba0f3c06700da3004614861700ce01b43e98c2882c301b4033848b02c2111c42581e716ba05a45b74b5d80d2019c0b7816916ba2d8423c8bca83cf032c05c884b08aa111c0f3848b00da01ac034806700ba30045e88b8517fe108c0d78479071e46f42df91c517da144c1e586e916d610345a7484b888e079c0368067109630045ff83db1809212e0f38447181e)) (q (ReplayFast.packedGroup 6 0x79600b812f041a032417b8015008a05bc0b0810300d6019c02e81e517662f6460d8bf503420e3c02380e504f209a43428b6f17d20cac5cf818b22c914460d080e51f5911ae104850a83cb005c1c9841d008a04bc10680c905ee00540b78161019602e4033840d08aa1444023821910861ea4235851d03ca12b43e884790f5907960d0820d025e0584081806b00ce017425787c708ea14e4308813d0f7e1d8c33c85e10cba18ec5b581e516951476033806b174a2ea45ca918d04f2185c0d3851c8a2301ac033805d17aa2ebc1098b5085ef1034043808100ce0ffc5aa40c9802e08343148067002a2dc413c812f008a05bc5ce80e503420584081805d019216b417b8c1d071e011c3c387890a2209a40e68b6f0c7606545f581df16f22f2c5e3478980ce0214041878917d62e8419583888f0f18a413c80e500ce0dd460991e300ce3074023838f034218a4081805d04d219745b7863b17d6077c5e38b6b1fee2de2134c67904d219a217bc017041a18a4033801516e209e4097804502de2e7407281a102c2040c02e83db082e2f9c17b8375181a1e3c0e7818b17360cac5f280850c850bde13c80e50342019c02e81d30d2214447d78085010642cc5f28b9b06563032064c017041a18a4033801516e209e4097804502de2e74072861703420584081805d05ee2de4064878707b62f9c0e98511010a2f947fb888a8f0f18a413c816f173a0394081878721660bbc3cdc67f0da243223c3c16f173a0684081805d0f0e0734288806723c6304a3c3c067018e00840c5818917410326033820d002a005c5b8812f008a05bc5ce837106ea1e1c20b80c918251e1e033820d002a005c5b8812f008a1e1c0b0479384821acc8cf478f8342040c033805d0a2202140418be506562e6a3c3c16f173a18a413c80e50c2e068428e8793055e1e1228ec1030fa63eb217bc017041a18a4033801516e209e4097804502de2e7407281a102c2040c02e8081032a14440e781cd17ce0dc41ba8c1d18260e3c10980c980ce032c06480c7084a108c61b8c35233a40b431585230a3a0bdc26f84830bb51446348868d1f5e1d04134c3bd02790056106812f008a05bc00b816100ce0eec5ce81a10c2e005428887db1116095c1b8826916f200fc11ec195039303648414015802e019c1068161008a04bc1dd85bb047a109431485130b5a05bc5ce81a10206005460e80e717ce1e3c14380c9018e019c02e86410ce20bac17786d3181a160c1bd8b60802b005c033820d02c2011409783bb0b7608f421286290a2616b430b816f173a0a8408183db071e072400a847903ce192679483ca802b005c1ed8015170e1f7a0e4c0670102021c5ab8407185d00560b08047002e0e3c21282870342083402e8015176222047e181c90f8d08f661b83db184500561438513084a040c1c7804717621d0c2c18f650ed63f7c11e81df002a3c9c0f390b30eed18a6035806716fe2f52288c0c901720b321ddc0cb01723e02106c629081a0834314801707ba04bc022816f00d60eec2048dd0877718a406580b91f020834314812f008a05bc00b81610a220eec06b80e118f50eee1fe816f019602e41dd86490d2f16b422a43bb8072040c02e8c7b077614246e346498072040c7e4823504f2193c32b86bd056a19246418509010e0e4c8cc8c768c93040c7e4864f0cee42cc328865d007201741dd809504b606442848dc91b8a0cac6cb4511841a18a400b83dd02c204bc022816f0206032c05c8ddd0c2e3f2411a82790c9e19dc39787e903ce42cc3bb8df91bda1fac31584551bf616b42128510841b18a400b83dd02c200e408180cb0172017406f81a108aa102420683ff0d2e19242df8ca31d0a065420e820c8dab02040438c968d2f032c05c845500d6017464991bd0b7e02045b58e591c7e196c212827d0e8119260d080df02063f2411a82790c9e194c33b8f9d0eb60f041de90e2877702040ef83bb20160ee48a943bb83be08cc04080d72016193c33b8f9d233204f41dd80af043918a60b08017008a04bc1ef83dd007205bc081806d00d6017431487d71baa103c2848c851b9a100c04080d72016077c8d88e068c53005c1ef812f02c2040c314840f0c92079c3ad87d10fa5192606f803900d619e4793865d0caa2dac03a8c99046614246474629802e0f7c1ee812f008a058406380210c2e06242578dbd08ea41ac0c587c70f52184422d864886f311a42ed4131832a062c638412f802e0114098812f097a11e48b9886906461ff2097c017026204bc0b083df008a049406380b900d2019c3e8817506f2076c0358e6107023a3c11a87e886f31f441ee806b1e2e10241be831d1cae3b0c177882e8263005c097813106f210245fd4379802e04bc308876d0e5a05841ef812500d2019c0ba81c709d104c6097801707be0f7403680691da604c425184bd170601ac730850916bd04c600b812f07be032c063813108f21364776413182c204bc00b83df024a01a403388630c2205d43b681c70e5a13a2097c161024a01a4033817500ce01ac5ee804502c23c5c1be8c1505de0c74410879b02521fc2022c01702c2019c0978379180a0f6c5ff8131008a14245e041318c52019c097816100d22e140818379180a005c1ed8bff026219e40358bd100ba14245e081df0c760e4c2018c028c5304bc033801706f2) (ReplayFast.packedGroup 6 0x472260dd0ab0b9e142a60cc46d08fa0f6c27246439d863b5c72b8cb91bee3b4c0d8828500c60364271864285fb12b417e4c1780660b8c589c4670bb50bf62fb8619094612842ec8efb06620bf41b74ab9828e12aa555c4cb16252a8e76b8ee51d223bb47078c39071e0f6c072883c95332a8c5558ab915320f0425f8ee498270b8c1988b9502320c6c5f54c1197d230445108a3f170a2972608c5df0c163bfc3b285770e3228e477a8a4497d329344708be91481303e2bb81e497fb177c8774b8f87f60e941cb8bfd171d2fee2f98c0e971f2fec1fd83a507460ffc2e08b8f181e174c3138330981f176c193863090a7092406991cf036a214c1984c0d81d2407a5fdc3fb072e0e945fd8bfd84c6142a5fdc3fb005e06240d981bb01760cb400f8133074a0e8c5f3853f0bb63c341ff8bf9971e17fc5f54bf5a2fe301a5f7c12922052fae192817297d3072c8d04be785862f941fd802f07460e945f383ff0b822fa4193835b0bb6148c8264be985860cc42e98631171d2f9e195818903660e225f2c451086a17023e9c7d302f52f862748f3b0c212f7e2b38b0097b30f0428b455189da15dc2a84bd38986139a5e7c1ed0a152b9609491268f231e445724bcb8ad23bfa5e3c8dd067a283a5e2c8e1067a284a5dfc3b3040e142a5d9c7671ec92ec64ae8129160d2ebe2b79186975b06cc0694ba986820ce44804ba791ae0cf45044ba5868224825d1c06122692e861a08934973f0d0449245c78e0e1ce423685c70a9d23ee5cf8341067223ea5cfc8d1067a280a506c8db067a28325cecf0d02e52e6e31986310bf61f1a354c2110d512e5e2f98630972b044c0994b8f8b820a5c29c85aa970f06cc0ed4b858aee3d525c1ccef1a6e138c69d490586720d044824b81852e169a3d1c01506821e8a3fac0150fe92dfe07191fa8a5f123c2974b7d81b242da5bdc1c31dd51ab60d486ac8b4310d42d0409381ca024a097c0d9025d2de62f38bf8935b038c4d64b71810247a25b7c063231d2dae0d790d096cf106c7f8464581c619125b0c0e11e5d2d7e2eb83308903178c240485b8082216a169c56905a52d760d591e496b710948ca4b5581ba02525a6c28f23092d2e0dc84de9693042c8a74b4581fa400a56fc03f219512ee23084ba9397037484e4885850209023bcc0e70ef11dce07287728ed301943b44761806e1d823f8c1f50fe118a620a8628877706fc1dd4881837e062243dc03f16d521c60e2902c8ebf01843af474781ae1d1a0b0c52102c121a619191a690c706fc77d484d8aaa3d0a421c5130c7120e621d829701a520de21b848921b520be2e9832e904b0a841c4482183d6089a189c2db0625207e29d87c08ffb0a3411647f185f208aa3f5c1eb04551fa62db91770c211f862ec83168fbf3e2c03b47d9809a3f423e9d08702f91f4612c905a8f8f10d414b85570b4918e642686388f1b10ec0e2878c8f7f078c8ec47b980ae04ca240c45909011eb61a08343139504c60988c871b491ea65db8b59171e433c5ba47958f222b8c2b38ae68f2315bc2b48ade8f1f03d41684789866a098c79a451d806e14723c3c1df050a086a348c0dd08363fe2326c501006507962ef81e48c7f0e54780462987220fb22d1c52523e916862ab83fa8a3b035c80a43bb8866137217bc1c106dd09a62d080d10b450866127826c842715bc310877d0d8a1cd417885c90a3105862e785d51ee201761468228808b3ffc0c240178a2647f200ac069002e0054022805d07ba0f7c6c084091b1d01760348067171d01160348067002a011400b805d02c205bc5be416187ba0f7c034816100d205bc2048d4882c305bc6a6405d802a005c0b0851d00720f741ef82f700d201ac02e8219042610241ff8d5918c235046be83bb0102107431f8d60842701ac03482131aba318c6a284030a1202045b581051b1a09a46aa451d82c2005403480670a3a2d140ca803f16d6196c341821916f604140cf81808a3b005400b82f7881a103c1094093832a024a109c06916ce0f741ef8d7e841b0f6c61a41e58c9a187a097c03f0f2103260ef8836802b04bc0b08103008a005c035806702de083400a81e50192084c0408091007e0374284821910861e5404a8ba517662e8c134c65b07264662109c01702c20114097820d002a03240b7810304d211d417b81a101ce2f9c09e8faf0d22084a17bc06705ed09a6022812f041a00540b7806704d20bde2078b4884d3058400b8045025e083400a80c917ce218c23c8b808427074c19e81ce819305bc035806700ba084c2048bdb176a00fc0408103034203640648b6a84271024033840f16ad079620180148193197c32e8faf04d204f405983b90425005606483ff002e04bc10680c905ee0054022816f02c2040c035806700ba079428e841d072618a45ea8baf17e2303413c81a101ca40f2314c10300d6019c02e80470c522e945d48bad04f206b485982ef0c8219e48c6863b16de077c5d38ff7174518a6023810300d6019c02e81a10c522fbc5e790b305de0a1433c86410c762dbc06c81df17c22d347fb8bbe8c53011c081806b00ce18a45e9861704f61f4c288462981ca068408180cb018e02e402e82791f8619042888bb10c7a085c23a8479182e137c22a8f730fc11476035806700ba2ecc5ec8bf518220684072827905de190421291bd1861)))) (q (q (q (ReplayFast.packedGroup 6 0x2492259ca27154228b21d5c73b0e7e170c39e8ac306720d044a187cd129a116c48d84430c221d943b5876d0e0e1c6439c85c70c8e1cb423790e90966153c1d683ab0b6e13a409381ab09e618dc072866c8e7b0d044ad893d183a251a2e1c73f0b861cf2429c8d9067a282a2e1cac3149a238422d8aa30a9e170c429473f8e7e0d044ac8af112951cfe5318ab714a91cee39d890b0682257c49f85df21d61c6c61389488e772bcc533455197022ecc3be447188b613b42f385510e761cfc3a2871f05aa11c4874490b94d2294c60e8a4892130c543b7c1bb0232062239eca650bbe291c5308a51098215363648a1c89d70fa458e873d09d60d0419c8ba911f6242447f845b0a9a1dbc31a90e70bba17fc2fd88fd11c6240c77a82d709da3d2a3b7c34506ca238c16b85e50ede183c3b2871921d23bd45a4454d847e0fa42b2890b0a99172e2e5846e8f8f03ec22a44eb8e7a2c7458788fb163a092c1248f31047e0fa45e38b2311aa235c27585fd0bfe234c4658ef51e9e3be2275cf31047e0fa43e3863506ca232c77c87650e72471c2a784eb11b11f1e11f83e90aca10d43e3854d07f613d439d83a30ece176c77c82db11952c8e19e8a071546471c2a6854f14161594275c4eb16452a8e22d8aa2964717ec29b863506ca089a58ec35b17352c561a0833912112c3e46f833d14212a7654e8bc695f70d044934af786aa48022d3c4350b4d2bce1a0895c92570d044ac48538c161d94383871910a52486495892095e32504169896095432a845194ac3a21e177c87a4ab794960b4c535490b8e761d9c30847a9a3ba0fea39ecb9b06b6066a38ec90b178912e61a2847182fe0cc2098c7830c8608fc1f481310a7612e423888fb0a761c7448544b9920a2e0a098c131086a10a43c186431e6208fc1f4853b0f5212e455b873d174a247e56182d30682247a561caa715fa2bcc2f385510982473239ec53b047e1c7638e8aad1586443c39d873f0e7a0d0438f877f128a24e4874918709da179c22d817f068a1d1416a833095872c94599894908b615440948f5f0e751c7638e910f05a615a439c83410e9a2b64487471d8682254438e893e956f2adc5614ad186822552561c34112992ade55b834112aa246c2b391c708861ce43a685b0956f0d044af47098c2e2eaa25cc23f08e32b0c55b8a9b15a228645278a5311ae290c276855108b61cec39f87390e121cd438f874d16f212e42d8819307b611c2568ca9b15a2443c1698739142e1d3456cc4430b612b46524871d14b52b0e5348a4d11c228cc52f845b238e2a8e39d873f0e121c7c429c4b9032611ba3d4cb83163a214c5818af715e22b0c3d48afa90a7214c5988b2316722b642b78869162a132c551485395a21304613845b0e361c7c384878110a62e044a7812908dd214e429846e95a32cb45688b2708863b8c4348b0e963b2cbc4ad8b3b160a04a422d846f0e0a1c5c77a886916392e0e5288a6114ca28b45238a590982309c7ed8b818bce15bc30f4ab7944e2a8651782d314512a66613845b17dd2a5e1a0891a8e3b309c38e8550941b2a8458142fd81fa0b42098c643080e0ffc098419b920a2832098c53b15320fec017801f02660e5c1d287831702092479883e90a16098c09880bb03120bf454b819b1752242c54e82d315630d045c74a9d86820ce4483419b974e066c54d8bfb153a2ac416982af140d2ac65248a1f14b628f42608aa387823ba2550c56f15f5214e4ab8129160504c655881311752023c1fd8025003e3c341cb83a30f062e0479883e915422e1c429890b15460d0419c8ab705a623fa551c61706820ce455189069543242c5508b82971f0ce447f4b8386822adc1698569238a243a55bc91712a215dc8e24aa18c2a185c250834115422a8e1698569127624b47aa890e954324cc2618aa292170d0419c890a82632e9c1fd801f1e1a023c124802501a600bc0998397074a0e8c3c18b811e620fa40cd8a9b156e04c45c391cf036a48045508617238a3a7c500834913e104c60988b8f170606ec0b94bfb92f20b4c4b94b839bd6062c6dc41318c2a185c2ed832d02622e0a558c78317022a5e4828a9695330fec0128a9905822ac48194b8f971e33c25f4c5690aee2b825c7cd3f09c634e255bc8d505a62372558c3590646075c1c3492b923e24ac1698926955b15a42bb8b32954f15a42bb8afc954b0d044954aa1998e34f46ca8ee71b863bcc23c9150953b3a546d88ca91a3213040c888d4953715a42bb8a5a833729a44708a5f1446159c2218cc5033634e254cc3fb004a09240478a9906b20c8c1c24a9981a60764191838a952f29845328a59148e294450e87a98ade13042218ef08f0717cc316843507f60e8c1d28bfa8c870924798823f07d22f9c5c780bf019e104c2288435080e100c2e082630a7e306c321850b0a7217542eb85cf185a12bc48283390f522ac45598aa515361e0c55647a995321ea47b287650e321ce42a88aa71dea2a723d4ca97156e2e14550464383b616b46118c250a1614e42ea85d70b9e058461684af0c86290c52b8a3714aa293c3c1c4cb181d190e12b8be918220d141a486430662062400d811302323c3418d87a913e20f743c14c2d957212ac0c4833102920dba613c45b239130965038a031412284460e8a12984728b45238a5114c6299460ec45b17fa) (ReplayFast.packedGroup 6 0x31ce05f84de8fd3110c3f44c718bc643c2637c0d1052e318a636c43b09b1318e85c84d90c6531868bb85b698bb0ab42d94c3788ca176a61ac2ad0fd130c62b48aa8985f442c79b4c2d867626ea612c4c31701308e396875498370bec1974c19866a44741984c13a37e1dea398c7310e9530462b38b36981f15a42f5861e96230d6c5884bfd847e152a5fdc1ed16292fe631b86d7075d0bce16b82f297df17f457c4be7897a2be2425c14910952f3e27a9146979b116c8d74bc5855a2aa25d9c2e1065d084e2f5821297370b5c2f282f0971f01240b94b8789ae3afa5c2cb2d065d2e0e2ef85e50bc22a32336cfed097e19b25acc4ed0ace152a51aca35149a12fc5204a358986130451a4b49851603bc1664b4786620ccc0468b2c9677022c0468332966710ec78c4b2f817e1362596c2e105c600ca593c08722c52c9627d81fc96230ccc198808d0ba62c42591c0d1017e0b32098c13115f12c761ad8386962b0a2c12a4b1186b63d141998b0f852e18ba585c4d915ff10ec317484d865e21342ed4af986b618c2579c56910ad27b619f89ec95e312fc3368ef48deb1bd47b24ac389da15dc8999186957315a42d84ab786aa0c741894ab3a1d61d3a554d1791ec92a8e2b785b0954310e41e84a9983e20822513c2db06ca0cc24f3c2db06ca0cba4f1c47d0e261c6a4efc5df0bca2a3a4e8ced51dc20f7461a49c595321f0e3e188da92cf14042ed49538682254a45cc8b9138921664e6834311c1215619a8331052a095240ac33f13a120462eb832e8f5b1eb446f47bb86822152354c33f118113ae30085da897312e47b54025902a13ac5168025102113ae29f84ea8a930b6c2fc85da89d7205479883e90f76216427584030a720e941fd80d1019e10d45f282a10a92278c89889670d522a824b3c1ff0a1617542eb85cf066a062455c84af067e279c4eb89e1170a277a354c33f13ce259c4e786a913c1278e4f182548a93289c5198a290a9228aa275cbe709d5279619f89e495432bd45858af915fe15262608548924b0b6c19b45498a923e0c4de485d88b22c4240ac8150f76216601289248f7700943dd446b90ba11ac42c485d86720d0442e492586b618cc39e84350b2224941fd4a99867e230e1a088c293c713ec5e748158a7e20541f48025138e278c42a88bd183a0cfc45f48bd867e22f24f1c8d511be307446b49c791920cfc47049bd8aee179c30f482f86722aca40ac025102a20ba492c03104a91eee1d287bb07f520561a088148bef17dc2ed481587d2249401283430f5a27344de8549102926f61a18aa31381249601283e9068627345fe89c1184e270a48fcc5108f23162468c9bd06862342482c23f2261240e1a188ca918f130c30f48b986862362458c7310ec5224e2f089f8911b13b42bb8bd88e2b1cb438a870d0bd211642618c1890fb0b6c301831690e73e944e6485f8be618b242ec33f11692166458833b1199215619f88c6905f0d043e1481d8746476a1d2c031003e0e923ddc0d1017e1eea2a4c4ed0aee152240ac53d138911ae19e846a90230cfc4f147cf867e22e23e1c343138d1eee1648be488d70d0c4dc43a5874a0e5c23547838672235a39fc34114111cee515834112450fd619c89028263174c79940ab86ca17fc3184025815613ac203826f04e2081c39f8025019e169c39d81c107f600bc099853f0f05009605584eb07fe101c1378271040e1cfc10282bd058a0094047813103b60fd4019853f0a0e0b8c78783351df62e5408c85db0f760dbc17f81728f770d945f5473f865e0ccc16d82e30e7e2e540c4853f03761e0e1928f0f02e51cf641786308e7706cc0db83328b4f0b6c1b1832e89d70b0c238c40704dd04c68188131053a1702169c09d04dd04c6818914101a502ae1ff8f31049204c4041808107d20b4c39d84eb1022101c2d38c750f8602ac2b4847110bd13ae3c184ea8e770b4c79881310b5a02aa238c8790f9e04a488242d38496092409883e906561cec39e8b9510b2101c2018b9b0b4e20443dd873f102a1f0c40e82d306560cb411f84710f8213d42858fb70bb61804301913917d520761d181211e420fea40ac23f0a761f04482847110e51eee1f4813110b20cac5cd88110492169c20184070e7a1cec79887c305a60cac5cd823f07d211c43e084f50a163c341318389070a05bc050800d010232e465f8cc316b20f6c41e4471810211c42b3834119921eec3d984c10f9d0b4e42e885510a20b4c42f481190062044404881505a6207243bd0e90f6521ce42a891f10bd11c6449847110ed216639d873d06562f9c39f840310b2033c21a81890b82098c29c853f0a163c348d285cf182521662018be70e7e1cec5ca873d065a0094124808f07f6034c1d183a50376142c2ed82630a7e3c345fc40ab8142003405580830102101c2018c6d18de31cc63583db08961bf43718653078a11e46388c5d01420004041808102ba01dc5a347c390fa21cc44687c31532216239ec0bb0e7924862fe85da92172c5458747cd819e0dba39fc1b303b61cf60c480bf005e0fea39dc01b003e062406783fa8e3f110c274466d8e324422321c3391551170e16b82e8804b00942e145c78bd60d2431045c381960fea2a7cc2709821c7c3c0861e896713b42f08bcc875717ec29b4131847e0fa4321813109d60eac25983411242)) (q (ReplayFast.packedGroup 6 0x9ca36bc6df0dad407632e8094a03706b46cb501581c63872809c4d32155400e09488a4879f0f3c2514fff89fa1572643c5ef190d37460dc81b30261320e1ad8c83172e3d446e88b1c9ff7122478f4ff187460fea7efcd3f00653f6e0fc82549fa3176c29b8f711fa13f6612583349fa30a6418282269aa7354c0194dcd887637327e3c59310bd3ef62fe84d50c6136f60df8dbc9aa3069c0cf81ab1aa12ed607080e501d22ed27d9c05f01c209dc05a46bb9e8e08dc35d4fb183b2374a7d3c4c110ad3e962f184bf1e7d334622c85e91fae130c6684f9387220fbc8fc83ae9e9311647a4454b8ad2152a6cec24f06660cbc08f888098d33e4c6ce8c689f2706546344c67832a062c6334f9183d60c2c8ab4843884a210a7c6c0d700f13e1e13485a5087618c2649c42b07ad1c5e2608efd0e2e324c30f4c7f9b9618c2635cc6b0322062c63f4c6b98d606546cf4cd799ae314263ecc7d188933660c68cd899c73c0400f8f0c99bf33740c68ce899af33ac0c68cde98fb335c0c68ce298d331f40c58c689b3b06446ce4a99809a2a62424c54710913e0e8dd80d29e8f00ec7a34f6b807601da7afc2350d413d56116822906063dc21dfc065077e1d027a7c10b02791aee35d82b29e9709ec7c94f47846e01d27a2c393083a0f1a7a1c03700ed3d0608e814e9e7b0c2c18083828083063402080948dbb1b743324f3b92362444260890e9e7334041974f3591da229410889449e5f07cc14982269e4303d414682d09e2f10c41ce83d88027003400987749de70a4481484a89de3109c20d84e49ddb109c2c24edb80c2018c17a457385ea3b6c0309070898f15cc263861e9dd70a6c1164ee9854216da771c4bf09cd3b8620a844a9db70bc417a81ad02792aa677f8aa91c670d147194aa38e6e1dfa358c56521f1145e2b485df09da3d9477f81e5178a1d943b581b10e721cdc323851700ca2a8a0f4c1e90d62090276cc05b072d3b5e2588daa9dab06cc04580fb1f653b1607490449d6f017c80d4ea18a5a136a74bc039020a062c06f81831b8e01da63bc7f107b231dc018830304553a5607b8067038a404a747c08d0526034a745c41d07260f12743c105033e060a742c1af20dd39fe43d90cd0ebd39ce27b855c9ce316242ae46eb8e0e1baa737ce4d05de3a6a736c4fd21f5118e081846308fd39ae1f4855a9cd3043c081846e9cb31b3c1a847f588b211f23d1c7a30fe938fe2608cce95672acc2d94e3797a2144c6004e358b124432719c2a1070938c687d824f10212a8e2b785e1238e13b42a58aa31552107c28c81e301d21e4a717c5331a99024e01f8092935b105c4d64d89897a362242dc0db10b52b7e06c8ade9c5b0a247c6464180c21902715c1a321892f0e0308bc29c4b06846cb4e1d87c200f403b46a18d42195403a8005043938664d683df1e4e1d6c0088003217d083e041820e9c1f0b0415d80d29c0f17cc316829d172d167e2fd859f0c5d3186630860c9bfb01241354df581f63f526f9c249066537ae3178297161e3766199811f0311374e2c790fe9ba30e146e6c2912305372e1b0835f01a5129e6d882cc894b05342538d5b0949354e2498d5285ff0bfc2ed4dc98ba2174c0914dc78d0a19420e4c03f034607226e2c16f02ae128a6e1c465074d30de3028c369b8328a47f58a429b7f06dc60c4b138c022c4a6dbcdb71d8532767338c9d1c2d0e5e04783969b7b07141984dbb885a137a6dcc0b701860b226dbced70c3a3b626d4c0d11b5136c614582910ab936b60668f909b5302fc1644b5580862d52609c2d71825369601690dc872f0e5c0194d97820604f26c6c2c304e5362620f8eda9aff037c0e64d7d8a8e090a680c5d90bae34026bdcc071cf608d47264c73817631ca6bbc2990451357614e85aa9ab710dc1e94bf788f2083a5b0cc391ce63a445b08e6295eb2fdc74383dd1d152bbe74d8ebf0c3a3b0242ecaef10ba2bd25f5c2f717d5356630184930bb52fb601c8076978306847d6484797da2f044238e129aab0c5c08e85da9aa71814589449385ba354a243c493090e176a0a2c14502e935260a3817297db35245f64d5385be00ca6a6c29b045133f60318cfc905f20bc52b4d4b9c9a38941198c069a9308dc1188bd09a8b181423382df0bb5350e74d8e7b06ea37a25f6ce3d108e2fb26a0c6c50ef934fe08a81170bb534f61088f389a5f12bc0ba4b35934a084459a4c1398261882313c6270bb5349e1a48efe9a4718242a04d1986ae423a685c5691e81342614582cc971335fc5c483df1af5341e2658af28a3b097c28e4d01874e2cb25e5c39507a920965e58c31068a20925ecc56717b133fe7f3844c99eb17a4668861e99df17a4265846122ea187a669c3670b2218ba577c45b08c22bba587c367161e0cba326c6010bb613fc32644b9899612e2668cfd908fd333e22d84b98eca1d8c38c8efd097212d23a2c2d70bd61d12666c4c1179a3f6c7ae4be78bfa2f9c8bd4cc99fce1122663c71722f532de377865a995312f42b286348f2709dc3c94c998be20b5c2e64c11a3721d2a59ec08f20392ab65568c111679325e82e819f01ce424264ad1250c45324e2e284b48e4f1c9c2734c8f89da17bc2b38c8784221462641cf5108762e5a640c43309b130b60188468902b30b440a8a00985b0ce46164c77873e0f6263ac2111c81) (ReplayFast.packedGroup 6 0x8c4b38c53026e31548b780fd1882312411b8fa292cf02fc0f981f50a023fc44b38c729fe315747f84023988630f462b847918b20774014802301a610b42198c5518a604dc31dd107168504de1c980650076408432286e1026e18ea8ccc52703e6311c0f58c4308ea00c401480232422314423c8c5908763c7431581c523322d2c8ce80fea42707cc62381eb188611d4018802900460a0c62d920b1e3a316423c8c510a66484621c83d8a4170a0c62d82771892149c8cc52078382053a8a8d151188d481613d82891892316c07e842f205d48067978c46a3fb04ec62b81a102de31028fdc43318b146ce14681fb045a464c621504f81f2413a74ac41507220fba324c29901ee44d462081a123663dd47868e95189e007462c838f045211e42868649028147e6004813aa3df0a742d184390056034a8acc50d23de31541498c47051a312414d8c5b00c209d48cf91a10e461b8c8ac85850a8e314c2968c5107960e3c880515981a203348ac51ef8526311c042828d18920a6c62d806104ea034406680e9083616bc33886d30b06456630d861d09c23162873cc5b0b5e106c074850d04ea034423a90e7187a01840d691ed188a0a4c2988c47233e1c8c2bf854722b2314a8f6c1ad00c20bbc83a8fc31f961a7c0078220a0eb00240059074a3d30a6488e8c44a1cf0f3487351e5810a078c0649203188608d48f1cfb71685478613a828d051e311462681e305de47761108f8f23c130362d78c0ca3b7316c212842718a2476662c848918ad25961358259046e25928e3c66f0da20bac864430b8342068c61e830b1899466607a8b4301f2310407e8c5501aa02f48e38c4523324734114519981aa03d45a180fd18aa03e462091c7188a02f48cc8c5123b208a28ccc0f9188203d45a181a1010a017c07e8c5501aa02fc05d83df1c3211e47b5847518b2193c329874123420a0c626919918b5476601880bf07a5473620a84170832314c6288c5909363c5a8e3c085034209fc119887f1f462e4c17584190836312c6268c5918b647161bd887099b709dc66d516988ea11e48b44155835e069461e8c4102aa45dc5a14ff388323fca8dfc1c5233146f6625868918853b4e8cb8ed32202314a8ddc00f043946e6296913d07a546ce00c80b71e1946c603380f501a546be2d682caa34f068c13d8740a34302141408fc2a06b09e413f8c49206a311a8cec42f233318ac26f5195873a3c028c9c23318960c046225149873645228c7c06b1e8e01d4621803503d600f4019839b189d46366258301187946268558c3ca2ef44fc0328c4901d208dc01d80790c9e1b7c7ce9177188a09e40ef91050436316c175843b086a316462991911d1606bc0d58475187a44e461f5177a27e31240748237007601e432c87030cae1af432786df22ee14348c28c5b087610d462c8c531d1611e461e918782b2315a8c2cc49046e03a413e85af234a0ad48bcc259188d45de20980e92042314c21a8c5b0b5e1ad635a844ea2eb03cc8b78b43227e08dc01d915ca2e70dec6255169829e30f28b2cf0b1895458e1c08c4aa2bb038c03c513f87be42de89a8b42a03f096411882b48e5f447462281eb01d21cbc37c87430dc61c8c212806507be113c35a850d234a466c6238299233e31340d68c3d04561ae61808c4a8d6b0f7c212874920420f2480f8c53098a0bdc62c434b8a8e09dc042913f04b21ad47e286d30d7219a485b834b056d455e4108c4284870a0c12191690afd009614582d10592093c012915388663fc28a8cf2f229f0bec625514d9f3e30fa167c3270c3602fc14a82630f120b3c2a185990b5a15f462d4bbd810a2ef28a5cc47228f0cac61f5141833a06940d08c59187a10b424684d89f57087c7d58f9d000233da89ac16b189544ce118823518862d0c892d11d20c2315288ed10522172d0c884cc57220f05c4625510581d20a1c11a910387be210a880c3fd189d215613c80630eea19bc7be81dd03c61c8c12b8c470afe0cac2a1832710a93e26000800b1f111a8e3518c3c85ef105c17b872f0df23b1217bc433011e01ac0ce827d0b5e105c2c1861b077630fc0d4819f034e31346208c3d05320c2c06981d905ed407e006827d0b5e03a420b8065203d43fe8d28c46a1eb08dc62150f1989643be0af8c56a1d7055c62050e787a2438e2488c56a157056c6254ed38a260e3c21283ca99b7096412045238a4646ca619c0d31ba642ac21685c0983f30cc60f83df1da530ce1ed83dd186531a66348cdaa1bb123c24285da8937125424d8f70a0cb038c8328ee09c5f10e4717853300620f6286cc01f07a543460258f0ca197040c3204d9b810a366a862c4270e81405e80b874880a3014409950c19dc2151c37d86f107dd42fe02c8132a17b3f9c22550bba34a07ec13850b785064572854cfad1786429e00883c4a13b0cd40de832ea127118423e509186420c42811c10b2045422e06180b701120234168826e9b370a043204ce5a116157a66bcce518f606446cd4c79832231e23f3c7e719ad423e046808b06ca2492843c08d0116424a842c18d039d40e63b4903916b92f162b48bc492cf17ec4b35083811a023c83f507d865a176a836c43520d941c67f78746a0df28f42218a14a0d7040c0d7813ca0b7056418a5043a34a0cba81ec37d10e140ee81d8e8aa05b069409750278136))) (q (q (ReplayFast.packedGroup 6 0x3fec62b419d98ae067431d41b788ea0f420cec0c718aa052c03e8c45033a020c0008009187e06ec0de8c3d189a1f7c859419d836e31040638c550296126c628807d188a033c3338c5b0a4a136c627819d050a31340e28c591c3a138c83d419d819e126c628866718b6149426d8c4f018e31540a5807d188a018c0ce8fc30ca63872333c0c718aa052c3e8807d188a018c0ce82871f86199c32982331c3a2d123b8c491187906de0638c55029601f4622819d036a06cc0db87711879052e07180e702951f46286849b18a2031c06783d319aa0e54208449b80fa311424d8c3d03823134142819d037630fc04180c718aa06d462080e700c61f445a183df082e3f0c3718c770a26221462d4c778c720f1c119838f168b48546214885818e315424d8c3d036a310407381bb187e020c0ce807d188a018c0e08c4d050a070c62c87d116860f7c7f985ad019e033428685a9172e15023e8c49b23111ae61ed90888937031c62a841700fa31140ce849b1882039c35c847918b207140df8771989a30fc8aa828505de489235cc0c718aa126c620841701ce3864885449b818e315420b807d188a44d40d981b9036e2d0c61f8c59189a038c23c8770866f108c35c8c50818f442c03e8c4500c606740638c4d036e07040de81c5188230f461f915518b2037c041833718a21ae424d8f270eb6312c23a90af0c7e31246278279046a1e1e01e8fa08937031c62681c518b206f40db8c4101be0cdc62886b9187e020c03e8c4500c6067432a900b1886126c05a46b9884e107c324cc5b0af6314a24dc07d188a033413f827909350cde0638c4d037a30fc04181b71882037c0e28c59038230f48aa807d188a0674066842308f2079c67e8bf71e4e312413f8655188e402c19b8c42818f033c05d80c70c9115ee1ce85a2818f031c61e81b51882037c0dd8c3f0106070c62c807d188a033c05d823508aa01f4622828500c606742d685b90ee6316c86286b6818f01f462282ef019e02ec2bd80c718822d8c324cf81189115ee03e8c4505de0a140ce80cf019a19fc79386d11f0a19241198235188631246258b450b7e4034785826306e23104623835301be02140f187bf0c3615ec28684a918b5192603e8c4505de06740668b930f0e3dfc0708c430937311c624833784c62d12184c0e501c2052e85b8c40821703847a340c7836a06cc8a68c3c80fb042c0638b430d7201f2063c0c7021606d462080df00be070c62c81c1189a126c0ce80bb019a01d432786570ca61aac35e814b044e3cbc0ee81eb188e310c3e891a1110a3124213841904ae0b3462d85bd18a9052e35c810a818f042c06680c7018200ec01e8c43189e07ac11482270c060c240a59148821744240854137a29e3132085cc3d1686042c09b8c56821731040db8c4d037231640d98c3f019a0cdc1148227245a14341758c5b1f3e109c144867f02161b4439180e118ed0cde62081b7036607d40f98336826f2d0c24d80df026e316c91681eb03e6310c623803b00ea193c32b86770d7a192462687d11f4519260ce81bd2332455409e4137968638b409b803b242e310a09bc49b026e037c0ce864900ea00248d1464980be126c0ce80df026e401c7d08c3f051206f4626407d819a089c05d807c8937192461e90ab0935192689d8649093544ee0668227003a02ec786849a8c9344ec28685270a5a316c62884250176013c62782eb226a310406691cd18aa1924626921b01ca312c624831d20194736212838f01ce0f6c90d83c7189a1b940de81c51e4e45547428c58a27702ec066913aa2a3109462d449b833a03345a19151233608a48d2822d1886489c62382eb046e464c62d80850506312461e8c4b24620bec806849b18aa31048e680e30366455432051519686017c0ce80bb019a1434293852d0a56316c628842522a230f40e081bb038606d46268c3f18b23104144861d0106037c76486690cde313c7e287230b0616b491782271e5e0774623888504ae0ab41668c48a45f031c060822523260c240a59149188545462938c5b0a5a31442128b432466454462c81c5037248ba919cb430176033411381eb188608dc6248c4b24620b4429e8324a4632d0c625823718920e041bd922f893631028a8cc5108f2316c286819d05d6050434086e907920f2c039800d00221904144828322a23132916c0cd208148a67948140a44f310c11b8fa3a44e3122716c425084e10846288c591ff6314a63bce2d18910f2623c83c8826f0bac7978c4705060214066822703d6310c00e822d01763c345a18fa3084a04da24dcb4301be31340ce80cf0176033402f849b05d62084797822d1886311c2968527046e314462d8c49084a46843298f6b07be3e0462a449b9686037c62680cf019a485c62182371892312c9138c5b0512486c628852d0452469463b8c4708ea126c0428c59084e2e8a913c0bb0a4e41448d28270a43706741448425243611e462c81bf187e4554912c0830c81486e5e18ba3010a48660068c47079614348d252179686037c06691f323363144286852718b6109476492158a12313a909cf471885441e7978085188d19ae13182cc8217042c041819d019a19aa7f8c2eb044d33de3ba89678e82001467b41378a5a3142011c1f3188e02140f58c43187a484c14c847918b2071423a81dd0a1a01bc8cc8c5b084a) (ReplayFast.packedGroup 6 0xa6437bd14f044d1a861b88870827f43c40bf8dc9005a04fc0a5830918aa31247f0828d2212403416f831516860e0406f8c40827f14342908527027e02b46288c5b059f10940dbd0f1187a020c0d3819d820202a4320413f815a314462d842521e230f40d3808300c202a4080802f005a01f4175868b18920c241138f2f0cd219bc33880d1188e1a1439186e90aba0fec62983930a8e2d741e5858518b211d485840ada1e230f401780ad035e069c62c8c3f086e1bda056d0f1187a02b48468c4518960bbc62691091686067409f850d05d60184054802f00360084013807d215e06dc624875d06f631541b7814b0c3617ec59682cf0466310c28f85250bb6316c0908c3f010619bc39185850a861e22167c02f004e008400d90f1187a02b41778c4d015204fc286819d22122d0c85782eb00fa312c0db8c4906f62cb43ae8c5502960dbc0308bbd188e0cac61f81230106119c3ba866f03be1c8c62182cf07a106de8788c3d22122d0c09f850d015204040178309046a215421c86a11e4e06da42ac0a90612067409f850d22122d0c11a8bbd188e43c461e80ad05de313462d90ff10aa020c8a350ff827e14a428f8c5b005e006c0108027005a16bc62a8c171e0142be14782951892311c184823517794236296813e833b442c0ce813f015a43c461e852d0a4a311462d82ef046a106c6268c49093e31520cec0a70162104c09f850d21e230f40548101005e0f4423a813d1e4e1a840ce50758a4a316a0dbc1b7027941068788c3d0042009c03e9040827f00bc09f83d2a083423407e8c4d205e0bbc6224bc38b5a16bc83c8c5a969b052c225413fa1e230f40548101082610dc218842b18b2314c62a81af010e052c7d6802f08ea0f52056c0ad086e31648788c3d082606bc2158c5502960404054843118a6021c32040ad803602b462a813f1e062d0a09fcb4d18920c2401783d30a1a0f44054813f1e4e3d7c0ce4b4d815a315401783d10042009c03e8b4d01fa2f0c8ed40ad805e0f448ec814b005e0f4c28683d108ce11d48788c3d015204040d784191f96020c83a8c3f188a047c056500b80f2001410d413fa1e230f40808475027d2d368788c3d020200bc5a6828d051e0a2c6228c4d188e0f441e984750a1a47547c7cf8f0f7d2d368788c3d015204040178021004e01f406980d501f231040d08641010630fc37bc11f02423c92345c28d005a3fc22aac437086231642588c528a6b0bac11540c98612144c0649125188514c689f8843168513362198c52893f42bc62541378042009c03e80d50296034c2178c54815b14c429a85da815302a413a802d044e02a40568c5b051204da1f9c3df221502b60548275005a4102054c0a504ea0404017801b0042009c016807d188a0a1c142827904fe316c6268c49188e02a406991b116862cb41958c3f015a09543c490311886451462c83fb18a6402c6e38b5c815b311413f8c47050a3134195802f004e008400d8b2d01520a1c62d802d0aaa02b462c91bf08ce305c24f8122815b311413f8c47050e316c2ab8c530a860a14626832b187e09e46248027015200845a68c41206a315405980af020200bc27184b116ba1a2c37b872507e613341c9847515423142054cc45050e316c21a8c53087231441c9843b18b2008481a8c5504fe311c13c8c49050a313405980ad01520404017801b004e2cb41958c3f09622d74343868b0dee0fcc3148543189e1e2462181df0c7a00ec85a8b42a06b0a1c62d807d085e40d20fbd0ff03ea07dc86e8c56a1ff00c41ea50eb834a3fca862c547188d42de14384790a264772859c41b084a108462a8c5118a6023c3ae50ab8c3631040d082eb01aa02dc624829b00fa01bc07f8c4b05f63134902837506a61b342938653202f466c9094fd5835a194c030814b2342311c32780090e820a146228527234938be0d6806102963e8c7e0864f0ca61b7c33b8141027611d400480111f3e316c7178c51082e1d248d0850d21fd3f060a58e1d189e0e6c03b83df18a2315c0b0852d21ba0f527d1c1ad00c2052c0008007000600ec09d8c430d023ebc0fd86e90a1a1d24628853318b63e7e20d82891f853d2e62681ad187a068c8754f0b8656311a716d165188135f61ba8f4a98ef0c746254bc385223f52442c3fd18a51f463e887df835e069461e918718811f461ef814b084a01941418085016a1d043388f270c9e1ba43e887df0a2631140fd87fd18860bac01d8079236630f423c90a71d091f7e0428283084a01940a586710dd21d0432783df202d1f46032814b0ce21ba43a0864f07be143480b46ad87b63f02122c28d059a095c1688433041e314c81086e11f8a1ab462382830a8e0912356c43318a64084374865907be052c1318f2f188600ec1aa8079189a464c1448c3d035a191224dc2831af9083e286820f188a0a3485d82cc841f143420b814b00ca01f42898c5b08760a442d284a920f2150c30d8c4d041e40cc0698c470116078c3568c3e841f0a140348c3d035a0bbc3ed837106a61b343678faf23f202d20decbc3078906762968c44818f3e143df407da21606740638c550296126c628807d188a033c1f08c57189e136c86d88370a1a149423a849118b2316c61e8337050e47b41078c4d037a30fa333c41b0c931054324419d818e31540ce841518a6106462c849b18a2)) (q (ReplayFast.packedGroup 6 0x10cc6d482d116b608cc62985ad0dce310c3918263218a15fa009c0c7014231640108017187e04fc624905318aa02b462882cf188a144c064813921e230f405480130342310489a8530827f02b462882cf188a144c0508c59018e032409c90f1187a02a401080272266004c0d08c41226a434c5a1910518a9031e09c82cf188a02b462890f1187a02a4063813f18b6144c8f68c4d051e0a546248c47226647a44478c550d4a1ba476940c781a204e41678c45014231640568c5121e230f408080a302960c2462a8c4920820a44145814318b6311c33f8513018d04fe09c82cf188a43c461e80a902020a7414b8c4d188e06b4177903e8273028462c807d08ea04e406480d109b104e60568c5121e230f423a82cf188a028462c81010042009c0ce81a1035a04e46208c4d226a04fc5a1813718b6314c2898393036e434c62a87490dca3c9c8fe8c4a836f034478c419d859e31140568c51093e31340ce828f052a0a746248c4718b602140f185132266480a0cec475033a048c1d58c5a833b43c461e82cf188a067462582eb093e31340568c5118ae028462c8017187e0184054807d1f8619c433486530da63f1429a8559041606dc62491c506f6316c195836f188e186c120858304ae46ba0dbc235036d15661678c45002e30fc0548bbd1e1514d610883c100f618ea0ced0f1187a11d405481010339127e8788c3d08ea0b3c62280a902020bbc0cec19d18b6048c320419d833a43c461e80a9020219041d5c0ad18a20b3c62285130aca028462c802f0042009c03e8085010e1f046238c5308660fec0698c730ab20eaa0cec2cf188a028462c80ad18a200bc03e80d1033a02140438c4718a60a5c1fd8c5b09c2156428983ab0f810676878819d18790b3e16780a118b20a4c623808501520a34624830921e230f414c8c4d035a0344080807d1f5a11d426c42cf802e30fc090802f00360084013802d044e08a42908d58827f10ec3158b4a826f10cc78c40c98042009c03e80d50296034c2168c54814300b40508c4501920a647f880a1188a032414c90f1187a06bc0568c5108f2005c61f80a9020204dc7e580851e1504de016813e81930284622802d189a032409b830918920a3409fc5350a1a08a209bcc4d026e02b4628810121e230f40648e850d021ba47d780a1188a06bc23c8017187e047c03080a9005a3f2c8d0800d188e0f2c149850d024608bc62d8315222a17fc30e886a826f02b4628810121e230f40648e850d021ba47d780a1188a06bc23c8061015204dc7e591a1243104de00b8c3f02420c24624828d1eaa143429a40c9814231143458c4906120bac8788c3d035e02b46288479097a005c61f8121005a08ac113886d22b102860568c51026e316c28990f1187a11e400b8c3f0152032404280a1188e47b41958c4c819304fc62480ad18a204dc62d8513019202b462890f1187a0404145828f188e31341778f8f1d0903268788c3d0192052c29a8c5505de127c6264137827e31248788c3d035e02b462884790152040414881371f5a048e0178122827f43c461e81af015a314423c80a902020c2409f8b43226a31047d68085059e311a2c2c5132266004a167c017187e02b462890f1187a04041958c4d05de1e6c742413f861243c461e81af015a314423c80a9005e08d4009851318b60324091c085010e311c2d08c52819343c461e80a9035e02b4628847902023eb2009d0e500260f2a00bc0ad18a243c461e80a9010616146248309002e31642118bf6802f005c62d813f189a18ac013858518920324010807d06120b3c06990f102fe00bc00d8b2d0246119c63941b782e22d0a09fc585189204fc62290f1187a0bbc0db4585802e316c09f8c4521e230f40d38083015a314405481010042009c03e8291026e0b3c06980fd18aa105c6258bf70c82316417582ef238a3132167c01718b643c461e81a7010602b462880610152104c21a843b085e19c46298c5918aa1ba41c9847907e60f120dbc0c9061204fc62281b7015a31448788c3d0042009c03e8413082e034c62a80f722de2d0c5b18c4081930c2400b8c5b027e31148788c3d015a3144017807d01a20a7462682ef036e108c20e8c5918a60fec2cd8fd2802f04fc62290f1187a069c04180ad18a202a42898425002e1614624830901920b3c5a182ef215e31322c2c01701a202b4628813f188a144c8788c3d00fa0a2c1478c47189a078c8f082ef216e11d426c8c58802f02b4628813f188a144c8788c3d02020084013807d002e03540a580d318aa10b42148c592072314a00bc0ad18a2109409f8c4521e230f40d3808300c202a43378f850b0a312489980c9002e259c5a14585a1e230f409f8c45059e312c1778c4d015a314421281a70152020c03086710dd219bc39187750a2600bc03e837b06de186c2c185850b5a150c3c78b4305a20bf405f8c5507f621568108c52859f02b41678c508eeb02b46288425027e311428990f1187a069c04180a902020bac3208535815a31448788c3d02020084013807d01aa052c0698c55085a10a462c8b6b18a504fe016813f0a6a0c2402e8c488a6b05fc09f8775005a14d40db4789885a13623bac0ad18a243c461e8021004e00b403e8413084a108c20b8c5b18b2315414d8df5209208bc06982df01ee048c5a18467215631ca09fc02d027e) (q (ReplayFast.packedGroup 6 0x14ac1228c53086631643e88c47004a029c2ed4245a2122d0c1ef814b20421b8c37e844a83f7095c209910916860a1c29a82331886098c62387d103c6127a065c1f70826077c8848b4303f631148b18c4101be032c62a83ab18b610ec21a824518b2314c371808716de10a68b98c4c875744245a182870a6a08cc6218c4b04c60dec6238f4b0fa219141d540cba2122d0c8b18c4101be104c06880cb018a017c009807d018e4124214903518b6316462981a5010e3f0c371919718ee45a229ad1091686052c8814245a2122d0c063843510aa31520fdc1f70586077c20980d12176149c62d81fb18aa091471644cd9e5e1d441384245a2122d0c06f8ec90812313a0fdd1091686091462c87d1188e090479741f783be034482882cd18b644245a185bf18aa0f7c0a585ad1b52104c02f84cd188a07ec6218c4b07020dec6208c4d03ee068c7978c471ed6194c8d044cda2122d0c1ef8413050e312c1c0837b188231340d1864518a610cc62c87790c3a1c04391858283f714e40fd449f848631642a384cc86a70f7c8ae42bf87c241941c8915d0ace193c37783ee841f127c62641df8a6a31140ef867b18b6144c628820f18aa16fc782420f83be19ec62d8535188a144c628850d19aa314c210808700da0a1c8848b4300be01f40a5820f051640cc164843704c6316462182330076315c7d082bb834a06bc62081591879083e0a581df0cf6316c29a8c450a2631442868cd518a61084043828722122d0c62381e30406313c1ca84db07aa356c6d48c5904ae126c3598c5723be1dc2101c547084200f41f08f9283bf14d4622850d03be16ec2df82bf18b63154143851318a2052c03e90b306e244245a1805f0aa6335421b8c5318b2021c8b98c4d0c3a06c472c80b483bf14d4622850d03be41441668c5b01a20a3c1458513188e314426d8c4f0a820f4c66a8f5120fe0e34629820308aa3152101c42122122d0c0a583e10f2a43020efc535188a0aec2ac8c5504ae14348848b430a820d4c628851307be083c62d81df1886098c8b98b97095209a421a907e83bf08cc0ef803b22ba080c34c865686a714342a08535188a156462a807d19aa154c21b83530872316a1a9cc5918a61054043814b06e244245a1805f0aca0a1c886885f22e6313430e81b10cde1b441a98211136626c22a9c06d0aa6034a2acc50d00fa031c62d851318a210ac3ae855380560f4a29ac50d00fa0a348e98535217636a229ac7fd234a44c2298cf71045113768c69168893f0dfc62043f39e1a44f486c43bb84fa3f0a1d5d1fb18a50e5e20b83db20a90cde6288c45072e310c19b911d18b50e5e13c80650296104c05f801300fa447462d84350876314c62c808707260fcc3ef866f0e823f0c7c2864f0dc60f148b482eb2016478a19bc279054210d4629843b18b20fcc043814b082644245a1803b22ee3adc187c1a5188105561508c5b087631640ee80650296104c0f581f31886311c12c81550f250c2e89b8c5685f7312c17d8c49051a0a04042830b01be0bac035807d060207dc61e8c55061e2e8c6cd91550116414c3ae891e861f03f4146807d082642cc817802118b50bee140823f010a0c2c06f82eb00d6017c00982a105f608dc62191c703d6104c19b83ab00ee0c3c627805b072d0eae209806b002600d401e8c4f072f0e5c7508c53083a314219bc64f0d964322187c3dd066e314462b8c590a5a44da17dcc49229e313417d808b12490bee18582eb0612004c16d90c90d9a1b443298fb9231e0c3c61e42cf8ffa03f462a8241989607de175830105f60c0c17c8c3d1c5e31320dbc2350612403a0ceccd518a5050e61e81ad0d4504e627b850a818f048c07b8b43018e312421785b9189604e40ce8c45046a09e418481b70a1a14946288c57028618e41ee8c4f0a12310c0ef821d1f3a193c7a34143866e316400b8142836f16e462585410c2e315a0cec0bd0a4e08b42d48301215630f20a1c15f187904fe14d852723a504e607d81238b7210bc22a40c9872a168a063c5b9085e02b607e845481530a3437b40a18a5a07dc1144029834a464200bc01700da314420e83ff18a5005e010807d002e0a448244021802600a400c802b011e314c20e8c510a4a47da00bcc411686312400b841300fa034c0108c450f1a0284855841300fa1372053c2f91895028662683751686005c05380b31042310c29386bb1dee45e2010cb630f1a313200bc29b053a31145b18c4c802700bc0568c51002e30fc08f81210026104c2128423083a316c62c8c5307f6154c2ed86250775004e00b8c3f21e230f405481010042009c03e80a118b204e4063801318b6048c21d80d3019231548b790531882144462440c9819204fc62040c98286031c0508c59019202b46289135227e2d0c0ce86e90cb201ea0cec0ad18a244fc09c8e8b078a314c1c78403189d050e0098c5b059e31140508c590042009c09f8c41226a37345a18235189104fe063801318b6048c0508c59019204e48788c3d015204045e040138142316406380c90272005c61f80ad18a243c461e80a902020084013807d027e31248298c55002631040d08e19168646c42198c53010e3eb2009c013018e028462c8021002e30fc09f8c4920a6315409c90f1187a0b3c62280c9015202b4628851323da3134013913523060dfc07c913f1686) (ReplayFast.packedGroup 6 0x1e2053c0a7014310740508c52814f01a462a802500d6311413c83090b0a01e2050c06918aa44245a180a107ba4402050c06918aa00940358c4504f244245a182350612210c03c401580d2315400a8079818e316a00ac0790a1a44245a1802500d6311461e806918aa09e411a830900fa210c2128585002a2ef423a8479188e31642168f1309be456c7b94079804a01ac622827922122d0c11a830900be01e462d8513084a1f0467b407980d2031c62a4069876a00940358c4504f244245a18235061201f4882833707be105c62d8079188e023414b80d300d230f40a58785014101e60358c4522122d0c012823504f2105c18483df0c7214348828c5b076a0cdc0f18079189a0a74053814b187a427c0458c3f035631643158d5d036e150c35782468297004c03e81a7031230fa053c06b188a021420b910916860f7c0128279046a0c24050c05f1ef501e60358c45010a105c8848b4307be009413c82350612017c7bd81ad051501ae012830922122d0c02f806b04ea0a6c149829918b6311c62680850142315420d85af014e31441ef807918861cbc0a5850d0b0615fc30e854718b2314c28482f70d5a313a0a5c02500d60a6c05082a11896315c30b85c10a81029e0508c5500d60a4c623829b18b603448848b431d4214b46278cd50406314a03cc03b046e09640f0902500f102860358293188e0a6c62d8025014231442969019215a33541d08c530ac6151c05387eb186e1fc462540a7988e0a848848b43188609ac11b80a681430284442806b0526311c14d8c5b0142109414c8c4d01a2009418491091686017c2848c430d2e0d2a050d1091686313c1ee80a100d60a4c62380250542052c3f589651885052e8848b4300d60a4c6238299189a0bec09fcc410197312c0b78c56814301ac14d8c5b084a0a4c62380850532313413a8025061244245a1850d0a42032c62983fd189e00f41c783dd01424352065cc5b188e0214150910916860fa42a383930ac602844c783dd189e1424621826b014f09644b440a18a1a109418491091686017c11b8c431896142462783dd078e315c371815f1f8606b461e406b80d6009418491091686017c03e80a118aa3ed4629808701963144053841d072608dc0638c431896316c8cd868910420c0413e850d189a30f40d68fc30dc60f2c23a844718ad032e0508c5500d601f421580d3005614b485640a781423154035807d07d2029c62c842d1d1e034c62380c718b6151c063855f0fc9029e0508c55004a031c62b8c5b057609f41c9841d010e0c248848b4300be004c03e8fc30dc6029c3b484dd0795029e13e830922122d0c02f90e10c9e143480b40a1804a44245a1807d0142314420b80a70a1a149c62d827d0b5e032c09f82371886312c397868910420c042c1857f189a30f42a1861d035a31643228c5308662cf209fd10916860d4c01e803b1689032e2d7841722122d0c1ef83090c9e196436f87030d69029e0508c51004a0a848848b4300fa466c621803b046e0d4c32b86bd230a08a40aa91d2804b312401280a7188a0a3405040a781963154624802500da01f409f80a70836105462d8c530522023c06940a7827e312c624802500da01f40538c5b052219ec069837b1675029e62481df014e311c13f80cb18aa052c8848b4300be05840428fc30d3e1efc09f8c4b004a01b403e81fb18a6023c069828f189a0bbc8778c3c83f7029c623827f019631540a591091686017c0b080850cde1acc8b04161827e029c62381e318963124012806d03be01f40588f4b051e0dec069867b05a20b240478c5b0b5a095c6298547048504fe0538c4703c609fc8848b431896032c62a814b189200940ef805f01a2104c21b8431087231646298c5b027e43bc0d78c3c827f151c04286710cde1b4c359857f093616b412b82cc814f44245a1813f189608cc62180cb18aa052c624802500da017c03e903303ee029c2848437086210e42d6838106f6313c62c8c5318b6310462683e1010e0a1c0d18ff2827f032c62a814b1892009403681df00fa312c0b09033027e104c21b84310872310c62c8c5318b6021c8ff82871f0a083a0b0cc4b019631540a58c49004a01b40ef807d188e021413f888f0d3e3e140fd816101a6104c21b8c59041f43bc8ef8c3c82c3311c04787e302c2314a0fdcc47010a052c8848b4300be0a441478c5b189a3d2c7cf41618a3e14942b18c5b0a8e1f9209fc0cb18aa3124012806d22122d0c03e903303ee142421885ad189e314c01e83e120c9032e62485bf1e0a00960128f81004a31440ef9109168601f462a814b07be105c0658c5320421b8c37e813f188e0234819902f188a058412285ad089505860348c3d22122d0c0b08645050a10a20b0c1a1035a083a09fcc5103be315409f8161188a07ec145d0f11879058609f823f004a01f4035828d22623e0a09fc23f0196314c6289109168631541ef802500fa0a2c6228161027e40bc2b1884918b50a2e0ef9109168640843708fc503c609fc322867b1896316c7a5849b051e4002122c07d0fb640ca0fdc41722122d0c0a5805f18960dec6268f4b05de468434f87be83ef0a2c33540cb98a231548848b43082e052c0ef84031d92313a053c28b243d009662881df22122d0c068841303ee032c33d900d05a2316c62a85ad03f631140b090bb099a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x30f407e8c55035a035402f8fe11e5e07d4623852b2342194c7e0400b801244245a1800b046e08d40128c4303d63112005c00701aa44245a190f1187a31340d6800b17263112005c00922122d0c005803b188601ae0f58007004302f4113400ba1e230f462681ad22122d0c02f800701aa002c7d04013a2122d0c01e80208017002462690f1187a001c05e80850002002c6238013188607b401280210c9e3e740358821188901ae177821a804b001c05e9109168608d41138c448043001c06a910900ea2d0a009c00921e230f46269109168608dc0098c4505de1f52009d107001343c461e8c4d035a001c06a80b922122d0c00982eb004231140358085010e00246238c5303e601b46278ed91886009462a80fd014100960098085188e07cc0438c53000e02e476c8c4300120bac8788c3d035a03548848b43004a0286624813b1f163d1a036c06b0012000417590f1187a06b400380d522122d0c0368c4901fa31541f091a300ed01b60358085188e002417590f1187a06b4003806d22de31043cd813a80db0bac8788c3d0f1644245a183e10df246942938ec518b501ae17590f1187a06b400380d5017a44245a1805f0e823f0c32786e300da00940358c49189e01a411b8c4323e6466c628850d072d01b600380d522122d0c02f8c5522de03f46208e2b189101ae8788c3d035a44245a1805f000e03543a0864f017e02e405b8013087a009462480ff18960be4181806b188645d47508c5080d707ac8a44025a21209045a1402185d643c461e8c4d035a001c06a80bf22122d0c02f8b9310fe08d46218c4901fa3154007c0210e823f0c320864f0d3e000c0078e1d00ee088462783df0a1a136c6284021800e03f462a90f1187a03548848b43001204ec2848f27189e195470e401589c6133a003c00718a2028400a84370fbe316200ac00718a244245a1802500d6311411a80a1002a30f40d68c4d00fa069c61f808b00da06bc62c8f1d18b6008462a85af22b6311c05382790612031c32786571f3a1af444782b5203e143412b8c431eee0f6200ac0a70042315400a800718a201b4012806b188a09e48848b43046a004c03e814f05d6031c3278f9d1efe086c10f8c47000a14340468f1720ce034c6298c4f052e0afc62d40c7814e008462a800718a244245a1802500d6311411a806921b6313a053c0a1000e31440538c3d035e4762053c00721c63142050c02118aa00540038c51004a01ac622827922122d0c11a83090142313c01e83e11d6e3e24043850d033902860538c47011a008462a8015000e3144036802500d6311413c910916860c2402f807d072a02847e1808718a610c48ad80d3189a0a5c06390e71e3d031e0038c51010e314c21884da8143029c623808d004231540038c5100da009403e80a107a6456c06983d1189a0a5c87340a18d3e001c628843118a6021c06383d50a1a0282063d1091686017c0128309002a01ac6228279000e31442188c53010e19a43428235086e31648c886b70042315421c8c5b0b5e0ae41b880d1014e311c03e80c7189a04fc30d836f05d60cac10d8c3f001e15540c2413f804a01ac6228279061244245a1805f002a001c628843118a6021c33886d3046a008462a843918b616bc7be825701a2029c623858118ae150c242848f1fb5031e012806b188a09e418491091686017c0038c510862314c11a843718b2464435b802118aa10e462d85af0ee604fa053c02118aa00540038c51004a01ac622827922122d0c11a830900be02140f18bbd233e3f0c28686b30ca601a4627839519aa47d4629915f18b501a601e83e122b90086063800718a244245a1802500d6311411a8309029614347838c4f007a008480286f28043001c628842b029614341e9838d0042314c62d807d00da029c034915b188e151c00a83ee829700846298c5b000e3144215807d00da029c034915b188e151c0358c4503c6009413c9109168608d418c888e814f00846298087014200940358c4504f20c240108c53010e44245a1805f002a001c62882350a1a3c1c3c38c4e81430054012806b188a09e48848b43046a0c2402f8cf680d33134215807d035a06c40d18c3d18b23104840849d20c63dcc26f4021800e314466a850d00d601f40038c5100da3ed401282a118b6008414f8c4d073a023c2158015188a09e418480131e3e3cac23a91ed187a126424e81f90c6a00cc01a8021189a001c6288f1f002a0094184806b188a09e423a91ed187a127462c861d036244245a1823500be1fb47d04021800e31441ce842b002a01b4012806b188a0c2403e915b188e3c0466a850d23ca315c2488ffb187a06bc62c4015800e314400a8c5b0842314c8ed8f1e802b005462c802500d6311413c830922122d0c11a90f1028631340038c5100da008478e4015804a01ac6228279061244245a1823521e2050c626800718a201b403e8419084e107c62a8c5b18a60a747da40078142004c03e8c57002a001c1758069187a053c2468159061e3162034c14b0029001e0358c4500d231540aa91091686009411a8279043e3e7432786a50da61ba400a8309018e316c62b8075000e45041e58c4108ea056461e81af18b210b48318b4b0b5a186c2c1401580d631140348c5502aa009413c9109168608d4184801300fa00540538475029e0bac7d541558a26) (ReplayFast.packedGroup 6 0x15320d9cfdd0fb904c63e182bf21fa0a2c51d8a51101e204c15a84bd09862994098863303663ec215ac7c3057e01ac87e81c7051628ec52884e70e561d9c3ee82b4857f0a2c51d87c314a20d141ad8a6509863f5c3c0872d0eee139c53181c7064644b215cc1d921f90a2e15c828b0eca3db429c8a5885171c643838a2d051629942fe88db148e0aee57c845b1eae12f40c984b48517294446d8a4705162f3215cc86914c50ad61918a6285673c4c21680bb09bd0a7e374839685372944221829b0f02309429d8a5885371a745284225844a07f2149c2d50eb10a2e0c98f56850b3ba41c5427f86aa0e1a123c2111ca100d601a8ede848b13b42bb8518848730442d84241810a3f3a113cda50f71088627a84ea843f15bc5d78aa30a310876797822d05320cba10dc315062e0a64298420f8e321ca40cb84e683c30c741aa81e083c7078c57c42038e6a321a0fdc4590bc63dba0fcc4171c3107d66e58fbd1ba507b62938eea83c70e1c1c28dcd0c5d078616d911283bf024412d8c9c836f0e7c1e8419d883e45aa0c2c05f046a09e47d040c1816e03040ed4183a09a35741974113822606220b0c39f07a905561a08a2282970d0452641438b1242e209fc4c10e4d03fe8378a36819715842028270818f010c06c818d22ce060a05cc4d7038a3dca059c5890c5d02a62c38e6c814f171423740a1811e10cc8c0407d961a130c5904079837e3202036c5d10bb20c52035c2c30709017661c8c3b0c3a305201acc1f07c230a2012c5670b61008e23084b8802f093c2b04013883206c43a0400f81ca0eea005c0e72141002613485a9086a1582003c0031e5e099414680ef05b6001c3018fe90591001e0f9805c800b0fdc8634003800a0bac0048c4521e230f4001800700161d44621920b2401002e88480cb0006002c0034005a212032c0018007000a002e62480ff04fa01e2002c009188a000c8788c3d000e002c6268005188e482c62181eb015100160058c4d0012311400290f1187a44245a1800701aa07cc1958c3f200e00d401d8c4304c60822005c00701fa31540048c45000a43c461e91091686000c05980af01aa0a247d18c5b00ea193c7ea878a8013312c8788c3d22122d0c065800701aa0024621803b00060a14626827918920dec13f8c47000a002c1759007228d002e192861702e900260018285189a09e4624837b04fe311c143800918b500160019109168600146228279050e0a1413f82331892316c6268c471886312c1bd80098b76098c1654005800602cc00380b722122d0c03e8005189a09ec9028c4918aa09040124005800602cc0074003a1e2001c06a9109168600140368009000645bc20c841b0046316462d8c450286312c81e8c4c801302846249109168608d40048c448007001488480a1000e03fc0058c531882005c62890f1187a2d0c0358c450006193c33b8f9d1e3e335423a850d23761d6a005d0f1187a4424210841f0015000e620806b188a43c461e91091686028400380ff1892001400b8c5101aa01d40098003189e3c1c31f850d08ea3d7c793875a80d701b400380bd22ae44245a180a11892001c06a8f470c9e1aac053806b188d029e0368005002e31442968ef680130284624800522122d0c00490f48143001400b8c51000e02f403e80fd2166192462a406d800a005c62882eb00da311433390f1187a001c8848b4318aa45bc07e8c410ea63122036c2eb002e314405890f1187a001c06a910916860024621802318aa03f46248f470c9e19dc0a084752031008e00b8c510832106c62c8c5b0a660c2a00bd0f1187a001c8848417084a108c62a916f0017316c00b8c58801307ac00380bd045247cc293915118a100160048005188a002c007d14f21e230f400380d5017a44245a18227045a3de46218237189203f407c852d18aa310462880231c31002e00580b90c9e1aac8788c3d034e30fc0048005188a003c0368c490656311c8de806b83c2336a005c009000a311400790f1187a001c06a91091686017c7d080030076190462182eb00d50016005800921e230f400380d522122d0c0508c49014e0dc400286550cae031c34986bd18820acc0d083431afd0016005800701aa44245a180750172000400240c786fa312a053c0a11892002c00490f1187a001c8848b43001e00140d381af034230fc62c8c4122de02e432786591f3a1c0c0538c51220a316c43882eb1efe3c2a053c00721e230f40d08c4122de06bc62c8009014e2d342d790751785029e00390f1187a0684620916f035e31648848b4307c2029c62740b9800e43c461e81a1188245bc0d78c5901aa44245a18e1d00f6313c89f8c51014f20dc62b40058142312400590f1187a001c06a80bf22122d0c02f87411f863e8467e864f0d3e001423a807b043a0f0428683d718a102860058009001e01b68788c3d000e03e462081a101fa315406a80bf22122d0c02f87411f42193c001803d00f63eb462783df08ea01b2005c00921e230f400380d522122d0c02f82350466312462180fd01f2315462081a1001e1d04327800a80db436c628400f810a020c8a5400b800e03548848b431c3a4852004d0f1187a001c06a80bf22122d0c02f8c4d035a002c62480fd18aa002462282ef10fe003c6214009801631240048c4d004b44245a18751188600ec00382cf21e2)) (q (ReplayFast.packedGroup 6 0xc63d8ca3053e1d7a0adc417010213846ee8d130342432a0a4c04d1e1a02f48cd850d01ee3c3c2a68049039205240ad8d4718be35946b38167199614240ca8d6116aa435c1cb415b809a3c3405e919b0392052428680f7009214240ad8d9118ca360c270c04307b60e3c1cb86d7075d056e0268f0d0392056c0b8814901ee35bc0e4804d1e1a02f48cd815b0a1214e40b881491e1e15342d786b307060f241ed8d6a87932a541ccc339143d056e0a4804d1e1a02f48cd81eb004203dc2a6806f1b2a363c2d7815b02ca35c20adc1770a1214e4344831d0a2a36041ed8a948293013478680bd233607ac0108603017e02ec787854d00de3e440ad815d1e7a05246a185090a72138473d8ec105f616bc54a8aaf07b6462a0e4c5330392361c0b88d6c83933c3c2a680491f2205440ad815d1a8634cc65f8ec71c0206540e440af809a07ac01082eb1e1e153402480af0fb2095c1e483991f220574763827b1d190f261e4827d19823b9c70290cf02ce34d21e4ce8d1bbe32940b3866a8733362c13e8d62815f1f64057804d1e1a02f48cd81eb0042143417580f70a9a012412b83c907320e8c2d08e1102ce33c428481031bf60a7c09d45a1809215340268f0d01ee07ac01082eb04ae0e8c05e919b0a1a16840b281671d81168617585090b42433c3af8cbb053f0a7c34045a1800634b432b839687473bbc7068cc502ce433c69c439984fa0f240268f0d017a466c05b81eb0042095c290860305d603dc787854d00921ad41828fd10d66169c2d083a307321042359c04d1e1a02dc0f58067017a466c01085210d651ad613e82891942376c74090cf02ce34421e4cf0f07920a2413e86b51f22057474046b5809a3c3405e919b00ce02dc0f580210a423c3c6b38d5f0d670c1434f86af8a7612ba1e4cf0f079235a40ad8e7c879309ec1e4815d02e235d21e4cd951f223b320dec1af08f248a41e4400da15200340de46ad834206b46f843a3811e176c1d185a08d5709f48614583883609f42d785828d4b19e436c83ae8d4710542248fe7012d1a661c786988d3f30dc6a945a7994e37848678d168a2b169c28a469d8ace26c234cc065084a3efa34bcd7720851a2e76085af1cf519fe09a81a11aa206bc6d3466ba19e3452270c62f09c1169e1ba8d788b17105405a455f883616bc227453384ae1f62281c2fd01a202b215ec7b9217e142a053c707014d02a627b80a908d6093c73885a6815311ac466824f0e3a140c46583490bd60af487d85650c421df4362858b213a0b5429980a911b234f444b453388d6093c15e90fb0abe2f1c29980088b1711ac15e90fb0abe140c127836f1bb20cba2afc58b0b4d0af6281846b049e175c197909d0cd60dbc5e3829d057a157c33384010b8119be00b843521f5140e235824f05b60cbc1a2871d09ee43ec28185650cdd19ae2d685a68a6723342358e6d0b261c742b2866b05b6232c2e3877f0c8e233429985b28cd711ac73685930e3a159427e824f065e19ac1a2866f9dfe242a2d3c46b119a093c5e385590aca225c15785b30e9619bc77e85930e3a171c46582db0b4e444477d8bce8cdf23345e3846b112e0abc2ac856509ee2364337890b0bc22aca337c46b0cd60b5419e83390a06232c87d8565002e093c3378333068a21c433f8fc71ce223645e385ef112e084415782f10b66191c363467f867a0ce446a88cb07d21c742e3877b0e32235c61388fa8cdf0cf419c88d505c60fa40bf832911022e5c38e85c70ef61c6425b88d68cd7140c87d824f22220cbc84e829d06de17cc77d85da8a07093c2a482db0b4e3bec888407587b2371c03a424d8a0609342ae4667849e09ba296caad16710fce8dc852d00620fcc05e82288caf435c76e4649811a20e2322c083201118ee06b88428c7302ec06784548c6b295c2658a368c57130425f8acc8c4b0d6c19745c59eda43cc5ac402180423c322d0c06700963f7a2c3cf1f0a6d16161a088ba8b03106c60642ff89260bfa2b1c62f1b9a18c203ac03901be01d22b0c08504ee3f0a2acc24f1ce515560db85368aa7093428181fc8a9b03cc7db453589da321a299c2af112d14ae017801f026514660368299061514565db815b1a9d13c606b907689d7175c10d44df89a645c226ec11b240d133e19c8130866f067c19b42458bce0912266c19f1d2d12e60e2919c8793108c1e444b58bd2231a24fc0851f65010606c80408937106c76243a1819a0e8224cc41d0a29111e20b86b884cb09945a4442981ae3d0a201c2c304d90fde01b8f8c87b3062c74343d38bfa404a1b3c3671bd50eee16f8d54875707cc5d943a186be31ba1c0cac915aa130c567434b80ae3d8a19bc0d921090c660d38f4e861f0a5c2ab90f6861717443f04309836218748da4035983e00d4767430390ce3aba180c5cf0bae058217dcc0705ef418475c42d3853208b2164c37717c104c6098819a8537130c911428b8d8a0bc2098ca51051628ec1648a6509860a6c531813114c217a42a6429b851628ec1648a6514a2130c0988a6105362872164c2c914c6203c409832319050b3e2788bf8859328740988a6114a20a2c51d84431f4a291a15fc35b1ea10a2e1458a650bfa203c40987c306b62be47de84d31c1e37ac1c481d901a50a2e1458a46856b0cb41698b2c85172944260813114c229444348a630bbe) (ReplayFast.packedGroup 6 0x1cb43b586470c820d045d488fd0f3e16dc48342ed8bca182c3b1870f0ed61cdc2598a051402280c1768539141512ce16b853911f60fd41a084b308b223f2472c2e104960cd484e81128b6f07d422186c90b6216dc27484c50ada3e5a3c1c33d0f051cfe39f890091b713a479f81a51f29146e27682110782146a463c33d112d22de1088a0a91570cf419c88ca913b241c1a08a0e804b110c012478b95862ad2240c4d50f150bb622c85e509da12cc1e0851b05da12022afc56f1d8114be1a088fc89bb13742974187804e061a26fc0e90abd005620c801483f3037c0fc44dd8bfa137a183c30709b9226e02f8fa0830b03840c2458184fa1602369c1a920451b3659d86cc86cf03341b341df8542077a35dc0e5234d002e0d2800a802b069400a428181c21aea0f4c28103d1174659d86d28a2b17b428a45558ba2155244ac4550821224e2bb8d2690ab0d0444f47cf86821f3a429c34110aa22ca1fac85306820fd2359c4d52095061e017801b0da61acc124818701a5223e63e8c6718f236621b4c3691f7922162f2889280fb01f42608aaa90e321c444a833f112d21c61a0887090ff225c438c34312c50c26213830890ab0cfc4814849909222e23b3c62f037e1d9a12cc25910aa0d0c46e486d8682226a435c16302d20e1a433d211214a18b2414d1a51051047608e8314894b119c252436b86d616448f54855867e0962426c2db1585212619f83411181172e30787650e0e1b042e582e8905320a41144843868222aa41cc4f71a8920a6146826c894b18142524821985e2672409c1790a9a05da229c45308a2034a408c0bf019e076a407c98b067225da025c04b1e051fc680189948fdb22bc1a0897c8fcb445c3bd436386c60cc23f1c33912e11f860e280d28fbf0b6c1aa890915ed078e1ae81e28c9b119432647dd8d163ae23edc915068204c23ecc3810982132c56547d58b2a165c06945878b0e431a3e8c89d068225b23e1c39f1e4914ce2c48143016641642e985cf0a660cc2163c2c71ea51efe472834113e1078e2ff831d03c51e8e1a08a1e8f373e1c3174793817a3c423c5c4d301a5158e1bf85628f0f18c4599862e83830704255478584da09c407782d08aab17542ec85548ef30d6c59d877786461d723bac34111c91dce19f89da83930f4c0e4477186b62c2c57c47698ed20d041a189ba8ed3233c19f88b68ecf218c0c482e3109919263d1864882b71e8c0ad469f8f461a7a1a5c7a30695158e3d1856285ff1e8c17f475d8f46320a0f1c7a303c50ad63d182b481431e8c050464d8f4619320e4c7a303911d4e3d191ee8e931e8c7da472f8f463b62393c7a318651bde3d18d588dcf1e8c60b46d78f4631fa369c7a317091b363d18f388d971e8c70746c78f463b52362c7a31ba51ae63d18d008d6f1e8c68c44938f46124a35ac7a316591ace3d18b468d5b1e8c8e746998f46460a344c7a3206119ae3d190de8caf1e8c78e40d38f46034a019c7a3006506ce25f81b28c83190447c83411401190619c833d119d18ee50d83411225083e25f820f1eae3d84382818f198d083e0c9820f22f518d60168c2c8b4f17ec41445a1849e204400b4583868224322b5c5931cd9156e0ed87d28a6701e42ad452187ba395228ac4ed17b113be143863a89c33ac472684838a263b020eacbab1812138c60241d18422084a051c1d501460742220c345070d0e8e1ee8dfe872f028c03b436d9cde35c217dc2fb1c410c162fa861885f7144c71442cf89de0b3a14fc23717b909664628341139107d62b584410b6107ae1b68fbc839307d46e590b8837b0d94059417182e206440c68cec82e3000c0c58c8482cb24e449784cb1299056e0458bac829328d431a8a42815f02bc65880e9193d02be06d80dd1cf1019e12c8c8a80430fcc0268f0d004202f4293919a8043056c010816502ce3ac2010c15b0092008465f8171195900860de815b029202bc0268f0d017a466c03380b703d6008429082eb01aa153404081c919d63814081841b0c82069c0d681af1b4237bc14f8e02839306f40ad814900c201340f580211e1a142405782eb01aa068473f8d351a4a106c02185331ff106f60ad8149009a3c340f5802105d603dc2a68049197a3b7c6ff81671a6214cc867415b8292013402481eb00423c3428482eb01ee15340ad81bd039205c47048cc31a6e082412b90ce83930134786804901ee14240ad8cb1009a3c3405e919b00ce02dc0f580210a9a035407b82eb0a4202bc284814902b606f404081c919da383408184250c82069c0d786ad1b46382c14fc30506561a7c28a41c9810215340f5804d00420bac78680f701aa01240e484250a660e8a0e4c1a10c82040c68f41bd80de05940b382fa82b70524057804d1e1a02f48cd81eb0042143417580d51e1e1534024815b03920a7c1ed8397037a1b943738f270e46120c0b281671965120e28682eb000614ec29c81030ebe04ec64481ad0b5e160c3bb8ae8853f07240248cb902e232aa0e4c1eb009a00842a68f0d01aa02f48cd850d015e052420b85210c060bac04084e10392059c0b8829f19d2040c32081a7035a06bc6cf8ded1bf23f4419584830a2b279c639429f882e068432081031a35072620b82eb1bee068432081031a560594753415b82b6059c7498de1194e3a240d0808107b61a620adc2eb02b6))) (q (q (ReplayFast.packedGroup 6 0x108c7274ae98aae16aa528cd1f1a360f6c68e4225849608923ebc7d710bd05c60b88da302e246ac67049d19aee35347a8420d841a2742249c3b107661414249869e8c0b1304528414d8c0a124c0a68032841b08341ef83e11da107ce10281f295cf13ec102850a95bb01242084ad589823d6c7ab49bda2323d647ab488d8986223210fc5e7043d047608e85da80073364001400989ee0022446c5e9137a2a8c446405b80b600ca567c4c10fbd2b3626187df89ca448c5c043118622180c3ef4acb82522662142c28509d1272615782ab1391240e2298be5082120ce481883284ff0b6c1aa905b04fd2b26221829a8fcb139461185b08e631f9425a4025804a1cc428a43138bfe0c4a563c2db06ca203254dc18b1fd9154e3ea855c85bb2a6c09841f3844a0b740f98552838b033406785aa816716248d480b30c5a0714229431386ca0c4a1fcc3f900652b167b287631dfa177c88f8e3318610dbe127836e957b0d0447b4ab389821b244934a479f4e291c8e449c1932e065c88c48bd93820d0445e89c08d6f093c406866f22861ada557c8dd149228bc5298f57179a062c88c4aab849e39b42cb836e94a3130c49648d3805e0622054c33d01511bde27e86f690b3294442c45a7937e0d0c469450186b6169a252c02f09490896280822486130a2418442b581ce43aa14dc5e90535022e04582b4818f067c0634aa78d9609b239ec24f1b3a1cf22c7c4031b1a0d6c12490fd1ba219ac2c78a6592ca43e2531c5bb0c6529861a088ae94b3179453c4a2d86aa28b2528c33f06822322526c22d05320e123c5c02d0311192655d878b1579086e4b38648829b053410d41bd8bfe06f2111c22310511a8e06e86a2948f1594735484d8eca1d8c39c8efd03361c7442683f494770d044a244eb8baa13aa188d13115ee46941884a378ade256a516c31d00d5287669f82bc86231dbc188422585ba0892255c64d006617641e684aa850309ec1404a0d8bf61502504c6b51fb1280e1088b0093b70d0447749c38682239a4e0c9c1068623524d9c3411e6926c61a088a493571624739453386b614ca468c99711ad1f3e3e788d0933b22fc19f88d6932f0d0c1a089c2932b075c0ec85988197093c065498fa0e213c24c5c6010dcd23161a088c484474694111878492ef469460d496d87fa16e4886437b962a0dec19749698b7200d204fc053013d1666841859892cf02ec5974965885e10b4319458789fa161a2cdc3b1111516662cd859901a5167e1af859e850b071c14248b19df222c464744a7870a129c1c34901887a0c0a3cacaf512021e524b1c3790a151f5e70385a486a731ac66f8002807700ec1a9437987360de21d1cb8d0fae0f841d1436f865e42741b7422f81a208ba48ac9151d851f1e40887c6923f2eac48f8de28f9b03443e645f788ca17da489c913154e28323ccc5d90f310a2e2f5862105161df2489cb0917be2c1203ec07d122524965628eff158d247e1ee8de4922b30541ee8ec680fb01f459584bf1635244e03e8b36921b0fe483f48958112023c05b80c5112924266b78e9905de392a47fc51f21b91f9e3f3888907ba31ac00188ff031a3372326cb130c9a00ca483ccd523ea4432481cb6d1a520f74698490187c20f7c741483390662dca47fcce907ba33aa47ec1b91fa523e678f917d2219227679781ed1ce51cfe44e8bd08e4f2e243938b651715151639f854491b70e047658d931cc60bbc5b048ab9d623234603489d9c8e0f7c725400980121572106cc21041a30aa253c0f9094d0a7e14f922b179208d470f429f9c820a7c70a48219346265c41089aa912f2f7472b83e11cc1224e7098c9104ba38ea315ce9d1ae60bbc72745218a4218aa3a8c7511ef20e1243ac529036d20b61318bfa8fb310ac056462b905a2f6a1c0c7d9070218ac56e482d97aa0f6c5eb45218a420f841ef8e528a43148472d47d3807200dc00147a196a22d5c1ed8b528f2b2fc41ed8bf28e7f1e5439f472787c20f746c242438ad2090a181c3030e4e21d460247998bae0e9a3c8d11b22fa217a2dbc5b71d4d1cfe5f48aea8e4f20b41ed8bfe8e130a442d245b7980e0f7475845458f222b9a251c709176d0b2621c84a28033006445589ef0682238a060c4af1c9900660cd80c10032179419c82c885db110c32040c188d60bb4060801885270a4c1b4c08d011209c2149c5fd07a60da46698689204e034a099c04917a103062f2860d0eca0cf439c83390f3214e41fa84ed11261c742fe83d306d2334c2db40198032179447d860d0eca1c1c39f889d01823d5c320860d0eda1cb43b58647088607d463085b109d2039413e81970f3e1e7446d401988d60bb42f2873f11f6182c3b287630e723bf400c871d0182307422d8fa71c7e151414940c1940e0d0447f40198c1217f429c83d306d2334c1fa84ed064a16dc0458019004e02243d080c1026631a22dbc6890e4e114c2e0809b0aca2ff4137451b89da15dc64342ed85da146c2db85e50591146e2f282ed0c1a1dac39b85b70a720cf428d88ce8f07012485a827285930cf43c18bc70592110c467451b91a6236428d88968b6f0ce417642c985923182259cdad1b7236a47a691b10fa50bb62f2860b0eca1db4383872d05da12cc4668a09140a28045018a0f224e110c0cb84e88967179430587630d860b5c76d860b0eda) (ReplayFast.packedGroup 6 0x5b407a80eb02ba373c71e8c911aae03ec13e806103421a6a25cc05b1c96035439f8e4701ea03ac0798065082e0f6c71e8c911b9e391404080fb0cba024c728827d06ed024e07a8e3d00ca016c725841701e6373c0758c91010203ec32d86bb1c86024c3c68e4e86ef19a4154c1a1021705746ab409381e6373c0d2809281fb155c19391530a4647c207dc87b02ce33ea049c0eb192202040798dcf01ea38f402d8e4b082e019406a816702ba33ec6ab81950206024c32f865b0cc23ebc35d86930ebe079c72181cd05d61a8472740938126264206dc2a903a5016e06a80fd01e203dc71e8c9117a200dc06d810b00ee384c02d85092385016e02d8e5101fa03dc5e880f11922036c27885b91af62d1c29284ad0a81036e02d8e5101ee03ec6e780f1192203f471e80bf017a193c32886530dde19741bb84b912a6393c06d85b90a4a168c66a85a5071a39242a1841f07dd036e5e8805f0102470c57a86bb01b6390c71d85091c26243c82b495392a6470c42d89918a12384a4a9c9531c991b5e0648e46897312e4726457ba0ba36aa089c18d022636aa212c30f1c750dde726805b1ca203ec6e780f1192203f471e84b90dae33ec212857b1c920ddc727895389122d1a2bdc0fd1c7a03c464880fb1b9e016c72884b90dae33ec2bd842486ef03ec6e7805b1ca212e406a80fd1c7a03c464880f717a21954349864f00be00a413d82771c8638ec1bb81cd121f0634440c32b1b550dde07e8e3d01f60ddc6e746d78ca219741308ade897306940d181a11c9e390c6ab848d0971109672386550d26193c33b805b1ca203dc5e8805f01f6373c0788c9101fa38f406a8425083a2bd472486d708ea12346ab8319027a36ac08088808daf12e403c8e431b560dd485144258c9e1b7c04086bb1c86109423a84b91c9e2cf424ac1531aad10968448e8b0dae391202dc0f717a203c4648803701aa016c4a991c300ee254c7238425121e393c07e8e3d04fa03dc5e8805f01e2324404080fb1b9e035432784950e82067c6d549539c9a243c72780bb09121e22487c0fd1c7a09f407b8bd100be03c46488037010203ec6e780d5084e069433487410cba1a3444d890f19f6065456f82ab0399243e07d8dcf034a03c4648808101ee2f4421380d501fa38f413e8e4d00b6391402f8b710ca620348e18917016e015c0a98d5712a611d4242848f0a2207c4080890f0065254e780890fa186095c7bb480d88522f4224ac6510cba193c07e8e3d01ee2f4402f80f1192200dc04080fb1b9e035424a86bb1c86147e04b825b065638ea24ac0fd01e2324407d8dcf101a194432e80bf016e10942108e471c920e7443d896719aa3cac67d84950a3e34fc1a5480d8ca2197471e885b1c25016e726805b1c8e109407e8e3d04fa03dc0788c9101aa20344878509122f02045e88037108e226a487c0fb1b9e06940d1819f0342393c7218dab1aae44e41b28c72901b03ec6e7880d034a0684727890d891a355a406c05b1c8e109407e8e3d04fa03dc5e880f1192200dc04080d5113603dc07e87bb8a12211a02dc0fd1c7a09f407b8bd101e2324401b808101f6373c06a80bf016e0e5431f8f2b08ea393441b8491090a393c6ab8427034a226c2888847020207c402d46d787fa39222d4cbd11c961cfc1f084db1c8916662d485990b4912a64a98a5c886b114c206824904dd061e0c380d3031237ca045c80d049e38c42d08d9d121a174c1999143086a1b5c254808a8f5b17ac2608d0a858f093c00441c98392162416347a3957e285c094890e8ee716ec13947518986488425a46f78cc20cfc56f46b7885a1f822cdc08521290d567148e7d04be32d2188c355063a0c422a2c7bb0f590f26304859a87331e8c48b431f89ee2efc12790fb002e24342e886b520da444435b909d15563bec37b427f8bf20c7c13f4247969a091c2fc8399152a09fe13f8f66848f29bc12382a10792287c16b8b4d142a2bac43483850a76160c1a28adb15c2130c5a88b52848f287c3b98b4d14de0f2429d8ae1142a091c3a889910a8a08445ab8e3d04d212a427b866e96af29bc5a6853b16ae3942123ca6f169a285429d8ae10a8a032c1348e7d0ffa091c4c840cb89ee032c09c4b5784222b825a9c5eb05e235047ae45458aca15642a24b51842226425a6c3230791285650f83390ef22a523cdc73d0f35160e2c18a1485730ae40354ac7958e0a725a5c0f3009d2d261a0891885730ae419247d3840e0814019472f8fa601da08fc5db03e2047c397407b81be01ea594cb290a163dd485a85c09653418478785c095070194043841d1f8526866018c0909622e62352cb29150608444d04627868223d21e1d1110bae005a1b7c4590bce130c25a873119ea1dec3be87810e0e1c4c396912708fa139c023875f07861a9214ec4f70ab2093c5df890d0ba21ad414e9111213a0dbc77d8626948f1d943b187191dfa291a5a3c52522f9036e06d8560968b10547dd4b438dde18a259ec6770dbe11e421190a703cd2ce601e8077202a037c6ea42d1819a0b42433ce391d2208c4731439f873e219a168c0bb05a1161e2c9858696670344814426b9e5e1ff41354b2f9b7e0cc2596c0f905a12cae1478f5096430b4c7758f50963717e430c4b15995a2d3c1ee8caa961b017c0328c009617109c2128eb2961310bc2d44af59c8e)) (q (ReplayFast.packedGroup 6 0x3e83e8e3a801b11d4000805b1c96003c7268489091a391c6ab800d17a226b4793803a801b391c00a80d501ea03cc71e8dcf0342003413e809280770c641948daa801f11d400085d70ba6176400a805b1c9602fc05e80b71c860264648800f1b9e03cc34c8bd11c7a09ec06d81a9035a36ac6ab849d1c8e10a432786df1d16392408f803a81b72f4401b8081002a03543dd8eb6801f390c23a801501aa068c0078bd101ea38f413d8e4d09121234723800d1aad003e02d800f1c95026602d8e4b01d603b45e88dcf001f393424480991c8d00060008e4c801703ac64880f301b6373a000c0010016391c0078c9101fa016c72580f31b9e03d471e801501f639440cc849a81f7019402d8e4b082e03ec3c68e4281f703cc6e780f51c7a020435d865b01f5024e0498e5083331bec32e80fa81fb003c648800b1c8e00045e880fd016e02fc05e8dcf0d3238f400a84290ca219741308746807738f4709803b1fde216a07ecbd100b6392c04c896681b7035405d887b07f60252034c1991395003e0058e470002016c72580eb01de003c72280db00b6392c0058e47082e005406a864f0cb21c0c034844a813311d424681f91aad01a636f8001001603ac076800f1c8a373c0778e3d17a2016c7258e47082e019400a85ad0b5e39440348e4320f2143481084051c9101a61a283750d760e0c41a400f81da373c0778e3d01d62f4402d8e4b1c8e105c032801501aa02fc05e803d1d9201dc286864f0cb2194c3778703001e16b42d78e5120f2169472185430346468474a8e3b0aae3922007c05b1c961b7c223847501da373c0778e3d082e019400a80d51dc2392403c8dab0106067c35d800f0ac2390c72880fd1c75002e00080bf091221d488d4001817e0004726800b1c8e004c5a383d70aaa3c8a009c48f090a1f0a005ce4f0016392405d80bd017e016c72584e31b9e19ac648808101e62f4402f80f91c7a106400a801304ae097c12d8e131c760c3c87b8e510a8609f42d7858116ce13248348700802702ec05e80bf00b6392c2718dcf0cd632440798bd1006e017c07c8e3d0832005406a87470cbe199437186530e060fdc01d844b054e3fe426284470a123912005c05b1c96138c6e780f91c7a02ec05e80bf0cd632440798bd1083200541c9800b0e8e197c32d86e30dde3a2c25f83ec8017016c725801501aa02f412b825f04b6384c71d90f70a860fbc37986ef0ca61be41fb82ad0895000602d8e4b1c9e106400a80131c8e0004648800b1b9e03cc07c8bd11c7a00dc0348e490afe1a8c1518b7e80d303cc5e8803701f238f4034805b1c96106400a80d508922dfc37d88470cba1d1c12b825b0849002e040806500b6392c20c801501aa02640059046813301a402d8e4b083216a45e880f51c7a09ec13b8e431c76147c37d86f10cba02647248393033a220204cc0d5017a155c42d8e1321ee095c1958629013101a672880691c7a03d42d48bd0889f0054329842880d30204032805b1c96005413e85af09be0ad437e8dcf0ca603cc40640018026391c72780011c920e4c0758bd100b6392c7278015089e01a4722444f807a2d1437e86db075d01a672480ed1b9e03bc71e80eb00b6392c03480db8a1200ee5e888470076384a034c1a500ca016c7258419002a035432786550cb200a4349870301b6113a000c0010cb21c0c034400180b6392c20c801501aa00042244069802a016c7258419097100060768dcf01d62f4402d8e4b002a035400080ef1c7a09dc71d827d1ca203ac5e8805b00d2392a009c05b1c96393c20c80130a4639243228c9101d603bc5e88e3d04fa09dc28f8e511c761bf43298069813610141878e45108e01a2322ce4f0026148c72485a917a203d471e827d04ee394471d85571e6116a602d8e4b0832005406a907b0b5118a60c68daa8b530054214452380b6392c20c80150a3e1bf437d86530de2148c71e80ef01ea2034648452380b6392c13d827d04ee390c7288e3b0b5218a425888808027016c7258e4f0832004c64880eb01da147c5e88dcf00b6392c00a80d50001147e00a805b1c9612e606a84488003017c37e86f90ca6002c00080768027016c7258e4f0832005406a80810026355c03081af1e11004e040805b1c96393c20c80d5017e02f405b84b91b9e03cc8278bd100be148c32280131b56390c5e880371c7a005406a84290ca2197428f45a9819239122bfcbd1006e017c71e808100b6392c20c801501aa1a8c224825b0df238ec32280131b560cac7214523802a016c72580d5208d12e672781a50102016c7258419002a03547848841002b005472643fb822633ea00ac4b900b6392c05f83fb01922d1c2928e4508ea124424485a919aa355c72780f501d603cc72486d500c238f46488dcf01f6196c377872100163a5400a82770a86186c8268e3a87f712e402d8e4b01aa02fc72885231c9e1a6c72284db072a436c28688ff08ea12446ab81af07f638f407780f91922373c27186a119f601642bf46a1832a3e64712457f816e1ad21fdc0b707f6324402a86b487f7016c7258e510b5e09f472780610836035405f808123be0c243918e430afe150c19383fb23811a6e2918e4f00b6392c20d80d507c22f4407a80eb01e638f46488dcf0b5e03ec2718cfe8a47016c725841b0972035441b8ffb1c8a39241f0808717a2) (ReplayFast.packedGroup 6 0x339a087c10b02da373c0ae8d570342392c0098cfb106e393c271812e8217392c0098cfb007e000472289cb16aa2f4432f86751c9a042c7db812d05ce384a085c01319f6040c085400d9c9a392c06e801319f600fc087800d08ea05b46e7815d1aae0454712411f8912393c01b8115a03a19e2006c10f0b5a392c06e801319f600fc0068e471e3e392420a80950cca1c0c2268e4b0172393c271816d1b9d02e689b843701721362006c5ad1c96004c67d803f082e045472283db0019045608781138002013a087c01319f600fc5e880511c962f444e58e4501ba1cfc41b8e4f22da197c7d780371796010629e84ae806f004c67d8475092241ac6ab401597a2384c71e88470a39004623a801319f6004400a8ffb0922393c6ab81af1b2e19e4793865d0caa10a45e8816d02290046087801100822f42008c113006e00446e74037802633ec0ca8036802311d4723811301ba004c67d803f00ee196438184170c9e1b7c1e28011001626b47938417011e004c67d800103f2406c0f38dcf1c86393c0508657051e39448228e3c8083101464881131c8e105c23a8e4d002633ec0b6815d1b9e355c43d81a10082196a089c43d08ea004c67d873f1c9a10140b68c911b9e057443d8d570cbe3ebc712401582260004727811f009e005208fcf1f08ea10c400083fd080a392c64880dd0832047c6ab804f00d1047e040801319f6000408181af1f5a365c13a867902b6197408ac87b1b9d00565e88f1f08ea004c67d80391b560ff42028e4b00d2324406e8d570322005404a41139ff63932087c3fd1c9504360098cfb087a00046ab81a101f611d443d812f0cb61bbc336849901fb338c72340fb802633ec076c103032a00fc71286791e4e19cc37b812c818f004c67d83e907fa10040758e451922197c330865d010203647d78693018e36ac076815d232a355c23a8e24818f004c67d843d020a0cdc0638af10632042a076c01319f603b40df878908ea12347128d5681db391c032801319f600047278af5034a03043348d9704ea355c0dd874881d7004c67d840101b721ec64840c188f202660858e4c812f05b45e84093a02a40445a2407b9ff6393a034c73f0922393202bce5104fa38f2028c42901ae4262022c43b01a5010636f8677078a004409e403781ce00dc84d4015a19a0c62009ce4d012639340b38bd101be0054722803d002614ac25680411e02391c8e1838f10750106726816717a20054722803d1c96015c80a86510db2010402284071c9101161c883ae8083391472580691921004e72680151c8a12bc0b1816702a6373c5e88d57008a010472681631b9e054c6ab81a102ce12bc00a8e4500ae470c725842b091216e42df80131c9e394471e8115084e09f45e880df0f72014448b8c90808b00f406f84750089010600a8e451c9a059c5e8803d02c6373c06f81531aae12bc23a8041008b01dc32786770eb6004441e40419c9a0054722800100ae470c7828e4a802b3934204801502c6373c0a98d570342059c5e880451c8e392c39f81f908f2393c7238e4b082e037c257853f048e142429d86131c263dac32786510ca61b7c377865d00f639242028079192201046d5407b87262a0c7a283ef04ea15c42a18e510f1a3e1a00ace4d02ce393423a80451c8e2f4403d8e4b095a054c6ab80150127058c6e7401597a2102c64883fd1c92005420e839301ae1b5404983cb0a1a025c27881a10c9e0efc33b86ef0eb605041f7810d021e17bc2768579206d025e2a085bf0f75024e5e880d7006e0164370865d012a06345ca8daa80f7393423a80451c8e01ec6e781f9092901ee0b18e4c80b7102c648404580b636ac85f8101022a04446ab804509ea2c4c69f85f5018101160d3839519aa0f546ad8e4908ea393c18c84b10089016e02c8b9480af0f840b38bd08087384c5e885bf1c7a211c12f898e802b40ec214400d81ba42f404a400b82b2355a000c043192203ac5e880ef1c7a002c727800d1b9e016c725801501aa015c0008e3a80af017c0d284e30832021413b849f0ac20ad4349865303a60abc03d4001808632440758bd100be03bc71e800b1c9e00346e781a500b6392c27184190002175c2e985d901aa41f41938dab1c86020c6be40438016393c0068dcf034a016c72584e30832005406a84490dfe1a4c0e7804319f600346e780bb0225010e02d8e4b0016393c0068dcf09c6106400a80d5007e06546648094801b002c72780bf017602f433580f9192238f40218cfb00ae1a1c049800d1b5606ac0c881050301024e02b865f017602f405f866b192203cc5e8803701aa025a02bc0bb017a02fc3358c9101e6113c5e84043817602f405f866b192203cc5e880370002174c2ec801500b6392c05b81150086015c0f7834b071a082428482571c8a3b7436e83ae80af02ec05e80bf0cd632440798bd1006e03e471e801501aa211c70983f704be194432e8096808703e471e80bb017a02fc3358c9101e62f4400a805b1c96015c02c88471c2639141fb825f1fde3b72005c00b12cd00ee0d181a11c860c1c6ab400f899a36aa006c0010bae174c2ec825b001d002e02d8e4b08ea0034722800b17a2405432786df088e00ea005c00b0077391c2448e4c8017003472280eb1922010c02d8e4b08ea111c370865d0015003602d8e4b001a106c20b86d71ca1)))) (q (q (q (ReplayFast.packedGroup 6 0xa472580e300ee193c32c86df0dde1c0c7a283ef002a112a014c00d1e36373a008c01319f62f446ab810300163924723841d001a373c72291c301ba0044727847500523c6c7254029801a373c0dc800b1c92107480a80e30c9e196476486ef0e063a5477080158ace31b47284011808e4224007c6e50dd23c9c32c83971b2d0036007800d192200442078e448023003c0068c910022392c271800b1c92024c099400f9c9a003c00881a5001639240098cfb002a103464880d910f604bc32f865b097e3ebc0148e2500f100560058e49007639140098cfb0022107c00a840d192100561c8887b196e0fb2007c001002a11d40078bd101fa0304008400f80de005423a803b001e470c21583d70a4a14a472881b705120a0c72183271c75003e01d806f002a11d413a80131c8a00440e3800100a2391c2158f010056034c007817280a3004c67d8047014a01dc32782750016392420f80011d922cf42868d5700ae38f40078051085e16f42cc40519ca215c402a8398801f002c72481bb1dae003a00ac0a5002633ec01d8e45008e002c72480511aae016c5e8806500d2391c8e1801480d309d4000842b09223c041eb802b213e390c29282891ca101960e3801302f9016e028809880af000413d827704fa390c71d8e51011a417a028c01319f6389402b8bd101f6014202bcf270caa02940098cfb00763914023800100de01dc8e1842b08aa01562df85b900ad00ee0e3801300763dd40b9403b9eea00ec3b78daa80772f4406f801319f6017c01d800b1c92004420f81a5010e12c403a83d90cfa1a0c05a868d04ea07341b882a5201a38f201dc01319f6065402d40119c9a393c008803b00aa0034028873e80ab00ec727800b1c920044723841d00ca021c0098cfb000210b422a840923860aa42df85b91c7a3944072827d0cd2197443d80518092324201dce4f002633ec034807b17a200e406f80770ca2197401d840b01b500ee0098cfb1c9e01ec5e8803901be01dc32c87030c9e1a0c0088e471c960034648803b1aae068404881bf0af500ee7278069001a324402a80891c9601442c180111c8e002c724841d0726004c67d807b17a200e406f80770c9e1b7c1e385ed0cb21c0c03280870002070c048819f0076068c6d58e43023244e432b830d1ca20e6c287803303ba18dc08381092056118a048c0890016392420e83930dbe0f1c032808700021d0413a80d3087639442b8844a80f7044c034400d802633ec0ca800c80d301a406c80df02663242034c07b085a002c72480111c8e10741c98e4500d21a3c33c8651002633ec0238065010e000403b8bd1055219a413a815d1aae040c09d80910112034c35b81bf1c8636ac1a38fcc812301ec216801319f63914023800b1c920044723841d072601a4328807717a205746ab8c91032a04343d3809480f7002c72480111c8e10741c98e4500d21bec328807b078e01940e380871c962ce40738ee117a20ddc2d6850d002633ec023800b1c9209d42b88e51087616942a18f9280f7002c72480111c8e0e4c37080698db2004c67d8047075d01460088e47001639240098cfb08ea123474580691aad00460e380010026004441b800b08223cb45c74011891210dc05c845480173934005809100f5002e2038c910016373c0098cfb032a00340088e45008e3934063805117a102460058dcf080e32440098cfb032a00347268f1f006e19e432e80ea80f3017c6ab815d17a101a67948e24801701a464884011c9602440858e4d0016105c726809101620044722809717a2405432786770ca6038c02f800103ce393c03c80a11b5609d404181a71f8502c60098cfb0206002a04bc16d1c9902460088e451c9a02443279015012d024623a80111c8a393436f8677088e391c24480371c9d01a6726816d00d211d404880811c9a004c67d800117a2035c08281911b5602c4218839d091212440ad8e4f1aae09d408181af1f5a109c2d18e5081632f4423a80111c8a39340098cfb1c8e470c397864f0dbe19dc84480b115ea365c486410597a2035c0098cfb00223914023810500a3470c028410580d2004c67d80111c8a011c08f8e4c80d30044726816d00d23c7c8e14069802639340088cfb00d236ac0c8816d17a23914023805080d30204726801319f605646ab8103026e393c0d781050d8e09d478f8e4715ea11e40348fac820b39340ac8d57026e393c0098cfb020600447228e4b020a042e78f8e46820b0f6c20b80dd83ce11e434086e921110046726801319f6101464880111e3e391c1fe8e4b001a03740ca8dcf02da2f4439f872f0c9e05646ab8b3d026e393a034c0d7012d003e0098cfb036a06ec0078dce802b40ec03b400d8216142408a800d002a04b45e8801319f6043c0818d57020a36ac085800d0ec21cfc034839507aa0f4489c8603156e2cca096c2570122000400a8d0911250456089810a821f39340858e4b01ba004c67d803f021e2f448b680510cbe1cfc7d78395106e393c01b86af07a9043e08583a91c96004c67d816d1b9e05746ab810f1c8e105c08a8e49027a0044096413d834204ba096c08f1c9603742718e4f086601e46d5809580c2004c67d803f000202545dc86d304ea1f847214115882e018406e803f01020e4c04a848b0cbe196c33a8faf0c7a1bbc0968e2505b20fbc23b847b09e6) (ReplayFast.packedGroup 6 0x6640ce81290a7e06347b3810d129208444468001113a255a0cec0c9098611640c68619024a17741828f67033a334423f83450e261cac87684e6833b04d40bb81c7192a0d14177819d1c99067e261819f0969066622c81250ade066406484c3184a067e67a8781026a1cb489481768333063430c85dd060a3d9c094812702560b5c0cc88a50422084c0008345033b1ff41c241998ade11642618c2502261cc467a877b00c21d643d282ce831b46b47b3818d0a7e06640ce819f025223a4479817911d9067e0cc8f67138506760cc83051ece29cc09488ee83333d9c0c6853f13f63d9c18289f9235a27cc0c9c9f10323044c06b418d9e2a3d9c55e89fe82f315bc089836e82d7169c19f858482ab17fc513836513ce02ac0df821b0c5d050625f8942827b1b14069862f051e170209dc291165504de5dd8c0482672ab4598412f95363b8a096c3d303d60dac069411f863e046602b8ac6822b13dc47c85f7120d044e2218acc821f116479b84ed0e1a3262086c84312f1042e2f282f28213425c0e44107811a1ad2082c7eb04d503f62e784ea81f7015453340058b2a0012075c6010955039e17c897681c72cd454440db81b614fc06b80e18682252a06fc509081e363206dc53901b603742f080d701be0d144768f350c962e6a06fc0db01ba178406c82c301ae01ac87e816f02d623b44528f35053e0b5c48887b70586095c284864b112e2e6c17a85b907fe10340d68e5f1c82326c72b8e6508421aaa06ec94501b70d0406bc01f14a614e44688ba7003e294c50c80c914aa293c2f089750586202c06d89f701b2084430580d70eca1dac3b187070e6e1b0c6e083a901ba43f40b781d702d610d444b40dd84220b0c1a282f10b92321c1ac84350d61036e4688ba7003e28b452940d98fd63bdc20140d780d60b4c00040c981b2007e06485ad003e04c4468880b063d03265d3801f0262015c468401f803e0bac5d38371100e202406484f50c0614ec4ba8a5522622bdc11f80c723a2295c2b48c311dfe07947b282b1054e06c43b2876b069e1ce432386cf221e162c2d840c9803e2e9c064827f14a90326527801f174e24142e2401f92ea032452a89f71162293c77c8765174e007c2fd80d6803f032452a89f70bca23444588a4f09ea2efc77c87631dfa202c52b801f0ad22bcc31086b5068a0cbc0a4824b1315032600a8ba713ee290c4ba845b0a760324527873309da17bc10887390eb22d6416a823f0c4a0cbc52b8345043d03264fb853b019225d206cc53f14a5007e00f853914a5010e0218130803f16b452b85df143225d430687631dfa1dac32387650e0e27dc27f838d003e00bc018850d1016201c404831f026230c45798569223e07d415382b1097a16c41a68fc30e821b8c37c8a430292341c30083cd08ca12ac1e58dc109423eec0af815d1801035e46b87190e0e005415d8a428193323c52740c790c641f2060ce291cfa3a7c1408c0a817326a4006869c816304a400a40a58422028600080998ffa293204bc5690ea102560558019243a0d6c53140938a121e643e9409192d205bc18140898602142a03dcbe31cce08dc70b40799cfa38a411b8c0a80ef055448d407586b20e22034c4a9133e0f044c940658032242a02fcbaf1546145202ec7d51cd9016e4fd821112f1015e1ad873c80ab294c5248a2f0c221d943838f570eda1cb438c8a9d11ba2abc107819314d22f9c51e405184920d5c199404788b6291a021c5650ab101062b486f480770844000403999f234141198b76806f2a4c5468567151d003600689a88057245402e8db707ba3b9430e8ee6805338dc6054015974a28a2008c22d0bf6479a007ccf31a1e08dc5b4400d8ade15a44d3400b9336280c53c400180222f44007800b1c92021c0098cfb00020034722801508ea00a4727841f00560f847268e4b092210ac6ab8455020606bc02a85bf1f5a038471e402b8052393c00a800d1c8a004c67d801117a2003c0008e4d006e3c9c32a901517da392c070842b1f0238f2014c0150022003c009849d091205e200ac0291c96003c00a83d70002393402084548053002c724800d1c8a0e440088bd101c60f8441e4015801a39140088bd1001e002c724842b086e392c72783e1202a024c2c1864f097e2d0a006ce4d001e0e5400a847507a22a845e5800d1b9e056400784371c9e00445e884750c7e392c0718e51082614340098cfb0072002c72480871aae06bc01580291c7a09f43dd889a805706bc0088bd101c6394402f800b1c92021c71d91c10506477c33487230de23bb426583f08053394400784371c9e355c0d7801117a2038c286801319f600e402f800d1b9e002c72480870052390c14483090b5a2c8c13282570d223242014c0d106fe2cb42c6887d0f9900560148015001e03247288e4d00222f4472580e300163924210801319f6017c007800d1b9e021c00088370922393c6ab8037020606bc7d78b271f3e166c13e8e431c7638f41bf88110d5900a60078bcb0d5e393200ac001001e102c648842b0a1211540088042801f00346e7800f02b23932007c00f0023003404b8dce801f355c723800b1c92004c67d8bd100720054008800f1d15004600884090e7d00565e88d571c8e00346e7847508f2393c00a8f1b0e7d00560068dcf0372004c67d8039001639247238393083a)) (q (ReplayFast.packedGroup 6 0x1cb429c80ff038e05f207fc05501ae13a407f844317a6288a0bec60309ea182425781cf143a05f20e7c31d038714e406b86110eda1cb451a805501ae0bb427240118ef200442c7854080230da40f1859f06d2174c2ec8011039e07441938af903860e240ec8044838714ec2eb850b05c6174c57c85d90b3e00440e7859d0f060da42b182c10d9612040e190bf1a5d07462eb850b081e09c20e7c3690bae174c31785370c5a0c9c1b08437154d001e00390728393001c1674185800e06120ddc0070ae506e60038f9a836f001c28841b5800e3eb20d6c0070ce102d600380b48357001c3a041a9800e3ea20d3c4451d49068e188846a833f36d46d983dd173103263f580c883270b0c51682b903261b14532808681eb3ffc25440b185320a341c1404f81ea013c05841998422185c00041939ba248720c8c35b0ad6022a0c6c5570821052e0a58942830f32740ef825d1c3505a62d680c4829b2b2c4bd40c58be62832047caf91b7a1dc2043cb3b030d020e4ae89590ad22582040c4831d61001e00386110eca1c64041808701020d0443b87aa810b047c13440818106021c3fd90e9100501fe25f8ef508c217b41e089e2800f001c03f879f06821fca03fc339011d001e0628007102e031400383410f91001e03f8323029a200c3ae802510a220fc434886106460204042887909ae130c38a87811fae0d1413f8385070e21ac41187b302b218ac09480071a1905364348169029a0d043d7414d897e1184434814d0e361c4c1a0853b0f823da43d24169829a1c6c38987ff0fee1fec25f9209103d0536041808721d23bd442740c5910621bc03f8777110e09fc41380c510d22192062c5eb0106021c23084cb09761c6c389847d108a0f0440f40c38b6232a4272408f867a1e5a046c08d011e030c0628ce4828317f45f7835b09aa134c59d83670d9612040ec921c825b17444698332822b28240194113811e0fe2077c98d115a072c4d24027804e05a423382df179e1292013c2df005a009c0178467003608840a640c789f2370a055c36b211e14e40f58453025a02ac07785c105b60d9442583ab1a9902ae847836b03d6114c0de83d30bfe0b6c05587a90822289c4f38505018d03e63448272808b06e402240f388ea0594261814081933cbc3fe826c814302f47fe405f8bda17c44c240258646009202dc05b14b500e61a281d0806f168c85690f8804b14fc02f803700723c548d68f67004a27cc0c989fe804b00dc02f80390c3217742e983051e2a46b47b38025014203241a2832f06623bdc89c836c819320042b786210efa1dfc39a864712e2146c62e8131063e26fa050c05f004a00e430c85d3060a3d9c050805f007200dc0c84025806e017c01c86190ba60c1478a91ad1ece2904511897d0422007c1e080250262045444e8e5c81431f440e8803b068a3bdc197405f806e00e41828f6700be27ea01bc039060a3d9c01b853f00be00dc7b3853f14ee46b453f8f15152602848958a8681830d0445040b9868223a202fc0a5021900de05c8039235a3d9c01b8775068223a408988ec806f00e405c856f006e0c147b383710a12063402f8211067e0744000834503da1ff4060405f80be1f4205cc0b9031a00da05ccf15152e017e8d68305006e2f2c20488aa80973b7c77785131cc100de02591ad1e2a3d9c02f8a810b5a00e4182877507823ac48be88f9006e3b0202fc04b1ece1dd405c805f10a502e602580a1235a3d9c538877514fa29ec2218ad480bf186402585cf0a1600e408985ad0c32174c1828f151ece02e41a2835700be0b1c54240b9870a098c197404b9ece0c1401c85ad014a012a03ec3d507ae00c4117404b8c32173c18291ad00fa012c058cf0f0a15012e8d68f15060a00e403e804b0a9a0e2a03ec0b10fa1012e09c80b904d23b0201cc6190b9e0c148d680390096032403e80f301ea0e2a064cad7016316dc6498bf480fb3edc285404ba35a3c5418280a1007214fc02580b100fa2c642618d211d7e31cc88d90d10b6d02c68d68f15060a028401c853f009618642e785d30b0603248908ac080fb46b478a8305014202c401c853f009618642ee85cf0ba6110c03e80c904862c5c08a81390b6e0124787833f0cce27a2064c345065e0e141c380f903ee142a03ec443235a3c5418280a1007214fc0258ac90ea20d142b28eb905662bba025cb37167e2b8c2218eb91a42324c02585b6807306347b3830501320ea40508f15235a14fc28481990192135c03e80388193135c03e80c88333268c086882108861f42064c0131c4e08cc60440b1860a28ac18291ad147202841828f1514be44ac06440a181420c140588a1b014218640928305016228ac0cc853f14b6116478a8a5f0b9e03240cf8ac90aca0b741a28559094d02c6050830501623c5418280a1034625540948b00816302c44a241a383323c548d684c3170d06660508305235a0664576419d868224c20ccd1ad060a028451c81291261063685a8b4b071502860cc80a1031a3d9c1828099000208441a0896e83330c147b38099014206340008211113d02860ce81290332063478a80a1115d06760cc8f15031a25f4050c211060a3d9c05041998a7e06640ce91ad147a032478a80ff146a1f7a0cec129033206348d68f671142084429f8001126607b42af41998332067429f8398833b) (ReplayFast.packedGroup 6 0x17fc2fe85dd00d62a4458f82d708b201fc5a084ed0b9a1c345d8846e80ff17cc2ff8a91112204342fd84a9113a00ec192819113d90166009805880d717fc2f986270be617ec25485fd10ba03845d082d70682250448c84bf241e01fc27683e91c6a2562022c35b167607646e8809b008a174c3128f3307420624069802d12ca095403580c4808b0d6c59d8af90c5e0d9c022409b8a02026a033cc9d030e019c64f409b8136265415f409b8a66150204ac1b318e2325c7d2408f8a0e2872027c04f006e023c2fd8d22811f0254027803706b62be43c38771011e259c1c481bf0bae0ccc5df810703ee0f2204ac141009d024e09888490a6a26da027c093009e0d6c57c87671621024e02c85011a4502462f285e113b62212034c103036d013e02780590bfe17f43048068809f024402785d31622189412a802d031237446de8094812317f42fd85dd0c161dac39b825910921da40b585151389020657f863080d71b1487c4069913a15042fd8586804f03cc0b28605126d004e01380130a1201a4131826700d644341ff85c080d716e40c64069804e004c283855d20fe16ec2384027804e01a43088539006e02ac4264069806e14fc4854065816625aa013c037004e00a6841829c804f14fc01b80648027032c29f8539006e004c573850b1052175c2e7802701560a4c035839f064a01a400c877309c212a2013c0370026142c2eb80cb0a7214fc48586110ec63bf43b2873907ea1c74561819a802702441b480cb0a7e14e401b850507620ecc3c186b50102024c04d88e5057a045c5ca81110d2e0cc4009802705fe12bc0bd40138662049400c832518321f342548013038a136c07186a505f600a411989b501de26f44cc40818f060ea429f8037019614e4055829300d6103c1928019020a352c040409b806e02441b483b307621ad404987830a0a14fc29c809b0ede05d40b984af064a124c12580e703f9026e01b809106d20ecc1d886b501261e0c29f833506620454125824917d6124c257814481271e4c408815b03b60d8c5974091858a409a034c53f00d60a4c01b83250a72026c0248091019a033c11683d71a963ac43e88069115616dc4b6801881230c942ad406b8a7e12bc2fe83d306d201ac207809b0a16175426e80c3081a04f2035c36907a600dc13980f9058a19ec3594037945a01ac87c853f006e43f415c81d708a2021a01bc037052a01ac87c91b706b2114a035c0df0586043c01b8539012616e456e806b018e0b0c08780370a72024c14b85b9234a024421c824f0b55024616183710b5a095c29089690f2a0244031815f176a09e487e872706561e3433f820d1b1206a2035c0c70586043c01b8539012616e4035912d06560c9c1e181830872037c181854d00923632063c565006e14e48d2853f021e1f443df80c700d600041a2821109523bfc57140c7821e14fc29c80c70fa200dc14b91a5058646dc06d904d038a037c06c8267120503661c084d7095e219a063c53f0586043c01b853901260a5c2dc91b701b21e3406d904d0872092c06f80c70822027413380330a16051c2338b9081b7093c01b40d9a36e43f415c88fd03ae05bc0904093852e2f9457440378806043c29c82c304de081c8a1840d0b82101c83f81c5006e1d4c0964037821e0b0c137840d0b8214e4203907f038a00dc0c48403236e024c19a4037858609bc20685c1021e14e4203907f038a3f4c2b284030a12141c29f80d90092036c0178101006e050c1a28d5d05c6104c19a817f0ede3bec2ed860708ea05f4181815482fb0d141be81550e4e1e5429083a304f206da0aac9250f7e01dc77f8ccd15a5050e16183710b5a01ac87e816f02ae02446e288da8243055c16480d280ff250403f8934821f46dc29f835b032504260ce8a3881ff00ac27a82db210e008c5df869e815702ac0aa40c389aa07047de40b3916e27ba040c4a9133e261c4cc89af021e25ea02cc53f09ee016428582270166020202cce35074a26ac27b908300b217f41d982530dcd016629985890a7e38d429c89ab037a3c5c06180811dee01647fa84f7064a10141fe8b290002301c6598d4b1d823ac445584ee8103030c2998080818714fc2574081837a162429f8325135614e477b80011c6a3c5c06180810951030e4d58539037a3bdc71a8f170b1213dc2a186090b5a186c1928d2100023ac47608513050e15f43a18653018636c425940c38b1213dc73d8b291f92301a059d0830b1226ac27b85fd028602ac3168295021202cc19283271e9a248450e8496809f0334068835f0b22318a011c60309ea008c027402b840a0892011c609095e287416d861102aa008c01580c301fe0d0448e892d0c0a333a07fc341125d030e1a089368057135c01580c31d7e0c7438e402b89ae00ac061c34101e500ae2f182db0bb6115c30887630e1e3bf423f87b10c46215c09a83b5068a159418d83310242258c1bc80210055008e26b8609095e160c1c08a971a76008c3d1404f8a72013c06b86030c221db4396805501fe071c27384bd23a2030a07fc04f0c1212bc07f831d009e015406b8603018718443b6872d0ed6191c1b282ed018503fe02a80d70c0618443b6872d0ed6191c6f480ff06ca3a6c1b980c30886280207fc35d070d013e27a86110eda1cb40e18539039e03fc0e3817d009e0e2a0bec6110eda))) (q (q (ReplayFast.packedGroup 6 0x7fc03485cb05ca03a44a386c908862b643f484e904fa3bc415881a5039a1a340d58edb105503a601b895680d302540ff8077002a2c0c582806914e902de4e280d501d203cc7b2876b0c8e01dc12c8bc50ad22b6405b40f380b22162049c09301e3004c69140eb95b201da049c055012503a604880558622006600c801308d5006602c80d508d6015400c80ff0e3a066c28b83f480ab11ac02c80190c221d8c77e87650e72015419c80ff05b61922072c4c1009d0356072805901aa25f2072c8710bbe031c02784c100260434364807681ab016453040c79362035a05bc997117d02ae16d820504962c948988222814f3aa475184b11b65028e28285da806b00d403b405d8fc6014e2978a0480830254020854d012a142402086110eda1cb43b586ed0122025401080011e1e182403b80a300a605740a88e7b1bd23a9c6908fb704f203a41ed80490a8202ec7588cb30a5214948eb868b153221ec12b80c70cc5014e30887650d8202540ff80531026049405385c31385014e04a80411f6e035430480910a820124308876b0dda1db439680a3087a1cdc3b2802100023c3c02681ff00ee059c257847500ba02ac05b83db082e378c6b58e750206068402940b79cee37946b68cad04f2040c0d081b5087e1a82055c0b70a0e43741e681ef13150176360805914a2029c17483b5090a0172051c06f00ee0f941da82f702ba059c051906114a1028e092802100023c3c0bb84af08ea41846f38e791ade039413c8103034206d4024842319621394350405384f206d2020c04100ee025428485b7180e45fc21580910fb2115405e80f123e632cc6bd833f131d010604a81ff012201dc02080e70eca1d8c3b686c10d861cb400a834111f6239c16b8053026a0564220810a80bb172416a82d7044229dc53c8b7914e5014e174812502e6071c2748443124d01061a080410032420c19c833f053a22d2020c09503fe18443b280a7012a141c28486110eda1cb430484af01220dc41a08077024a04ac0208053042a13a407984bd087a110c0ac83030f8a121424790dd067e23140f882e3040e03ac2a04053824a01dc0e38d4902e62dec2488487060602ac0d28895067e08f458a805308021ae2020c125012a141c2848609095e0dc403b804102e603cc248848701460c0c34786850cba417443d819f162a0cb4194805308021b32020c09500b2141c28480910c1201dc0ec81d7129225343de833f0a8222fc3008207040a01743738947079a240402040f382e6124448f40a7814e172a073c0591eca296430640958122025402c81390752420c18f87cf10b2039c7b240958122182444583a9012a1844073c7650e0e039a077c341032e1c7c06b40958122182404a8afb01f5025603b8091012a182444583a901de03cc5528a3281e70104221801481df04c45cf809513be18343b186c30ed61bb43b287070682255c478895b11520b5c4a38f3708da11cc221806908be117409583e7040208cc0dd40918a720244009809380b22e0c305876b0e6e03bc098884910fe03cc1a18873012503ce470851b119503be43880591706182c3b58737067e230c1a088c91182146c4594091802613dc02c85390122182c3b2876d0e0e1cb402787cf10b23d5c02389c11339039e7f5804e81b707b406d40e3860601da070c569026101a62ef860d0ec63bf4263876d0e5a1b0c3b586470eca1b0422185c315b2318436484e90aea187426180690215037e2b2856f01e902ae7548c0907ba3aca043c24d0225013e06f8341067a281c40288bd006e02ac525804f010e0c7c098408781c2037c1a088bd067a281c0558a4b009e052c2ef8037149225cc30687631dfa15a428b882515e62aa4522837d097a075c0ab81d9010e0f3c0a440e181be0d0419e8a07117a00dc52480ab1496013c0a580e102622b1406f8341067a281c45e8037149202ac525804f029605bc41240e1900a0c7a055c27f004a14ec4fa89730156291206fc8d51562037c0708941004a23ac451853b1276185c05240e191aa2ac43da88bd009e004c070831f1279038645e80df002624fc46a8ab1009e052c47585e50ad218343b5864700ee2b6449c40df91aa0c4455840db9e5e3ffa06cc0f71e25032e07b8122818f1af419c82b6818b0f7c03b409b946e255a03bc09b0a7601da04dc63b0fa2190403b827f0f7e026c012850d015703240cc40a58a1a0292046c08d023d026e04d89bb0686233a04dc815067e275c03b853f0732026c4ee856f0fde21a42c189d908b2130c612873119ea1dec3be870706de449c73487450256072204dc6410ef201de05580770ed21fe404d40ab80ee0d043b487a70137004c08f40778fb6026c320804f00ee026c3b48641006e0e64027856903ca3cec1a080d70982285a04dcb4914410166027846b00d60164055809501360d9416d8b0f0f3502ae055809480b3182402c809b0a81030e027846a8137013c04d85930ab211aa04dc04f012a03fc2354095809e0062035c06b009e23ec03585ff02d2030c22d804f003217f42f985dd00b203ec30787650e0e11bc094809b0672025454f40c38bfe013c00c85f300b2190c07d409b8be601ac02785ff003217ec44e83251e6a000203fc045163901ae2f9806b02d203ec00985f30a8901ae0b485f300d62c1c2f9801313c901ae2f985fb0952) (ReplayFast.packedGroup 6 0x5e447b409d806a239c01d8922812b0d040084083806a2bf40528a7680d70044188806b02520cfc01a89e1014a273a035c00310d201fc008806b01060cfc45d88c900b222fa041c0030a7e0962035c0350d52004202bc9b10021010e008810d010e1fc201cc0b10459009e2f385e90211004601a8057007201ac04a801101ae013c0218a41004e0422021c0870106297c04b80430ea10046001809500d6015c29f8a3d11ba296c53480d70bda130c02780110e221c4c38387190e5604bc89340958ef2000a041c087097e17b4034920d0fe901ae0018057144a28ac29f8a2f01ae0164191807f146500e60018779000614fc01c4059810e2b3201cc05702d6035c45c8859098600e412c405790d2000a020cb69018a347201cc0870fbd008e01180a6806f08b411580cd005a053a01ac53b000500ce53682af1525009e0438ace804726840488036802f01a4757401180d2424a001c0d50046035404183410022009c02c824f0006030c18880350bd6010404f80b7006602ec01c84fd002e0fa42a7804e8023030c00880d48083030c06a8095002301ac02b835b02822be40208dd1002236f204ac0c301aa0c441a08035013e02dc041802700b2093c0018095058202b401c8e6d0faa0d6404e833304e205fc02781ff0e2e1afc2e1409581aa020c0138059049e000c0618311006a17ac1378219013a07fc1a28c128107030c06980fb0682025203bcf370dd601da040c06908f901de03480768083136404084d6806f3acc6da84b11d59009e061803700b2020c01380db03c20102013c09f004e016401a80870f5a013a06dc0c315ee05fc677804e813b093c19782e105c6168404e811281a700dc06a40759d4a30140488eae802301d4008409b8136253a03ac359037e01d4416833281770384056407787c601da05ac3e700ed02ae1dc807681530ef403b4093876e01da048c3dd00ed01c6038807680e701cc03b408b875a01da043c44300ed01a61e08076805700ac0554061867202a202ad0830231014600987d6800f0184003400d8c360032023c2df02390116841811e8047013c02280230282030a022c08701ae02d410780548047011c027806901ae01540288093008a009c2d6861b0046022c18880908117021c26085eb181e1dec38c8bcd031e04fa028c33d00a90116022804781be03ea022c0bb0b5a030c1888191012201a40238045007316b406d80390115011612785ad0176030c0c8806900060c4404885eb009e13f400b83e9008a1dec30f84c101ad01162d680bb008a01a40c880c2808b1c6405d804f049e030c06b84b702fe444419980510bae0d64337914301a5004e009846b002614cc1ad8b1100fe011490e85bb0c5e18cc2e981bf0f160dea072cde50c2e380206fc0370185000e00180de8107000c04140e18006053206dc0030951035600185448187000c48540bb8006206205bc0030f9502d60018a3e815b000c456409f8006252a04ac00312b9024e0018a108123000c4fe4087800628c2034c00314d50166001896080ab000c46f4047800625ea020c003126900d600188f48067000c4944027800624ac0984023800629ac07080fa803f0b6c2ed40199e5e08ac1698bb28007006400180f0803311ac00c83110121006612c80c30032216400188b90aa2039400f401990b2000c19f8341118222fc0728550800b00144f582af13a5001615582ad1569000e00c8003004620e427e8005177e009c29281f31072420c01984930226370a013c087221900160d180038a72006484180d50c1201dc02c8003064a010406b80fb088630d40278fe3023e2732001c5390032420c08f8019000a420c27e800303ae076401385528007006427e8539012a01dc0278047044e00146d2850901aa18443b2871901b601547fb8ff5009a00d4292910d07d201a40bf888f06a6222411a83e102e202b466b818b000501a687487ce806b01dc00c87e70312094405d8034808f01643088019138e177c4ce80471565015600c8095044e00146d285090a72036c73985650b2e149401a80bb0312016419983451dfe216201ac07701aa182422a8fb7059a0c0c01a88330a420e8c3ca84af02be08d423a872701da027c3d0402784a2034a00cc019016e00dc073834101d22524074801501ce0d0406a80590032015404980b700d2025410281ff09ea2efc3de88ed0f6e253477c856918621d943b58eff03ca0ac415386c10e0e1c6432381b10b862ae40938419016a19f40c0804f004e3fac874898b0c9a0f341d483e90f3103a607380d500b2006402a80b700d203ac7b2876b0c8e03a406a80590032015404980b701ce03ac7b2876d0682025410284f5177e00dc03b89270f8a1c54499898b08ca0f3428483a707d2307402740eb868201a401b837112be0d0403b84430fd2184415882a70ed61d8c3b686470d861cb40fa84e509d206940e686950d1a1b440d5835100c2042c41840e781aa016400c8055016e01a4304803706e203ec06b80e70c221d943b5876d0e0e191c39680e9103627fc2f280770d92110c56c87e903ea13a42b682b1034a06b40d587250d1a073407781fb1eae1342074c56901d5039e05b80d70c12006401b80fb01aa016402a80691466039c2b4876b0c8e03aa034c131068200dc4ef860d0eda1cb43b186c30ed6191c1b88077012a)) (q (ReplayFast.packedGroup 6 0x2c3421e8075108e01e48d282290a622c2c004807b03ba13ec22b800f12260a0c28583a907fa102c23680670e161c1c3768729016a1394274807300e206941208ff90a8e32ba001c00100ea008c26b800b003e054c002801d0082038c0ac840f000a000c01380c5181207548168b4e804f3acc65684e32059007e000807505b60c5c18a8d7701a600ac057401d8016000403a815d01fa0b6c04d8317062a18d46bb401b8016000403a801d02ba03f400d801e803b000403a801d00470b6c0b0401d8002141c28480d300ea038c31c80a11b76466c1dd82db003a000403a881d009e0624011401d800211a404d401b800214648cd830a8003034c0058025004e00040178035003a006c01b80050066038a01bc00b004e00d400d8077000200bc31c8f41029e046c2ed8507108e001a019c509108e00ca017c035006e0002013c00102ba002a00ec3d507ae00bc067814e8037002c01280010186033405d814f1e820f5c08d80e300ee028a000c0d30112002c00380d3006a00040b3801b000a02ec00e80a10459003e013800e803b002c4238077011d006e04380b8800300d400e801b0002001404389b301ad006e06980d10c7205cc06580d91eea03dc8308f0308aa0274285801b016206245af401d845a08ac05e80ab003a2e72013c1330ade14b2005c083006a034c0058ebf013e135a005c00b0212027c06e84c315a2297a005c03b00fa000404f80a71cf6009c03a80c70fda084400540c78076027c063805300c209a2063c4c30173025c06b407d817207b201dc03b09c2009c2e98075043900ee25e80b9013e01f41eb80cd016210ac3ee8aef021a00ec54940518cce0142001c0db018a000a019c10d010e031a003c007118e0132005c00b0065000e072800281b7128c00140d58276000a030c00b00c102ce00580b280cb002c03240d38a7e000a068c00b0f8d03360058b328053002c014405180a2000a061c00b05a103065908002817f274400140bb8016140a05ccb1b000502de005908a8163002c3e640af801611aa056c00b102102ae00587928153424400140a780163bca052c00b05f9027e78a8002813b217c001409b8a92000a04cc00b07e9025e0058ba8812b2e5c00140938016066a044c00b1539020e8d6800281033d44001407f8c2a000a03bc613000501d62fc800280d7002c471406380161e72029c00b00a5017e00588fa80bb002c46640598016282a02bc00b141d0136005896a8093002c509404380162aea01fc00b13dd00f600582ca8073185c00140278c32000a010c00b1371005e00589d4802b0c84001400780160ce44364005800a008475740058016000c75c84ad1e3e00540008005000e034405f8413086e3edc75d8c050a123a9401e8017030a39e47f28410802f3ae40d781a5002d00860028007017e3edc60281ff0122069a003c003000a3ae4256803507ae001c2848074800f000c75c84ad002a00d41eb8eaf0a7e0004031815d02ce01240b680271ade347c65880af1bce39e4081803f034209e40108007012602ac0db402180063ae40ae8d6f02da379c0d081671a3e0124658803f032a00140268015095a00d400081dd0412095c8678b7d042e082c01c8108800f06e40548006802f35bc0ac8de6802b001475c803500060084256919b01a20f5c28480e2800b000c29f8015000a39e40138137002e0002013c00b0596095c02480271961005e001800b0a7614fc0028e7905960a348d28784800b000c0058043002a14ec29f8e23046208dc02b8001180a00141f9801680af000c00a853b1c460a841188237000230148d28dfc8087002c00180431d7212b429f8053067a24ca021c00300163ae400a853b095a042430980530a7e0abc73c8b3300861c2475e8567099d010e00180150a763ae425684f7027236c485a8137000208a431a8530802b000c0058eb9095a0174001853b1d7212b401c8015134601a403b8eaf0752022201cc003001614fc086880f00063ae4256806900b23abc3c887ec804f002c75c815d02ce05b43c78f211ade347c6f3828f1212433a012c4ad00050046005871c801f20bc005c0030646000c008886900160304005801110aa000c012800b006a01fc008800f224e2b9429f8043115e229c566810c801f009400785f1001600d403f80110e0a1c3c1a088af114e130c03487f4804b002c02b400f8006002c007827f1305003e007800b006a01fc008831112fe26244c2889900be130c0348f4915c9003e001800b10d209fc4c0400b800621a418880250016009c53e400b801e000418880350022002c4d940258006003c4348035002200ec084800b1475003e001831100d600d401287eb0ffa00e40b68163001d009e0018869006a002c0848311014a000c00888690171002e188806b004e021c00587550102449c38387290509020601a808100b21cea040c07f154a0042005c03500fe1c34396912709ca13a426181c7001600e4000402780060c44035853f006a0264041800310d200d403f8011224e1164382870f012a2a4c54580270986020204ac341012d01ae001827f0006025429f8035013201ac479809780762542035c003006a0254035809900023cd429f886900fe0044043809d02122b443a8829b012e15941a28e31013502760018095006a026404e80011e6a21a403f80a511d2) (q (ReplayFast.packedGroup 5 0x2c057800904220bac28680010006005405b80c9010a3992001c0110003034c003800b00120844175800500be02bc286800101820d04044809700c6021c730801d0006034420483ff081a39040068dd70052013c72b8e5f19360a9c195809301160fac5dc8dae801300041a08005001201aa002c3390003001c002803500020cf446c400581ae143400580050aca003c0438567026239cc88691a519aa0ffc025400f81a6000419e88dc800b001400480010a1a003c1578087067a16d43aa872d00362384069800b00021434060833b002600f463a89b6802712f404e850d0026000c217840d00a1004e28680c100020cf40058e610422232a007c0d3001629a402d80c11cca003c720801701a6000402288dd0396375c05680ab0b49003e069803d00aa003a002c0090002001419e88ca800b005410883490b8e0a2c3be85c90405000602680010042034c01a8057007a002c1568005001203040328e40800b000401080d300ae0134156803500b20124897874f0d4e004c002823a8027000401080d300ae013401a8059055a0124897874f0d4e004c0ff8735001600f40378233048a0024098889d053d004e0008021009a034c02b82ad006a08e4002c0090165000600280130016015c06b8009009a00d4043805901820194730800300023902002c04d04ae012400280d300ae002c01a80590bce005400c813109da16cc3a6874f0e96191c39c87351dfa152c6438b79175e187c01f83b500d206c425e805303d2472c22b87568033034c0464005809a034c02b803500b200062d6800100160a8428680190012030406b8065010e3984206805d01a209cc64d8dd70a0e41840ca8a1d000900662d6850d055e0064004803e8033007c15782ad00420bac02c801904220054005808d04d2399200fca69055e012200ec001010218c42b284bd0fc9006e04384e4802f272402b4015802e00542b780d300ad005e00a857700c204c200ac33f0aee15bc19c861b01a6010c0468016800301fc000400b80720002004c015000100165ba8d17046a340a001c01301aa0292000c0030012002c0008035003602fc03a8f7100621414002802508d1006e00083130005003e0668708801b103413740098002000c1b2800b004a000c000807501022d1c004800d01c60574054806d1ee202fa006c003012a002c01280130c721e22004c003010200042938312800b00b40008075077635dc0234003806a002c012801b003a000c21e8c9301a6028431c80bb161236ec002800d1d6a302c004809108163aaa006c0d3021a1fb4006856f02720ea44104009996a0d544c7400581a6028458480010176) (ReplayFast.packedGroup 0 0xd404c80d3000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32178 : (runProg 6 (evenMask 217) (s32178,get4 s32178 0) p32178).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H3_R1.H3 := by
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
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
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
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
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
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3943 := (m.poolC true [44] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4117 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4353 := (m.poolC true [26, 52] [2] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4365 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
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
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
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
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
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
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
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
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h28 h30 h44 h64 h76 h84 h90 h93 h100 h102 h114 h116 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u29 := (R u93 Z1447 93)
  have u94 := (R u30 Z1500 30)
  have u38 := (R u102 Z1924 102)
  have u50 := (R u114 Z2560 114)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u118 := (R u126 (R u114 (R u102 Z2815 102) 114) 126)
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have u110 := (R (R u126 (R (R (R (R Z3210 u94 94) u118 118) u122 122) u125 125) 126) u128 128)
  have u109 := (R u126 (R u110 (R u102 Z2382 102) 110) 126)
  have u112 := (R u126 (R u110 (R u102 Z2388 102) 110) 126)
  have u106 := (R u126 (R u110 (R u102 Z2391 102) 110) 126)
  have u78 := (R u126 (R u110 (R u102 Z2394 102) 110) 126)
  have good : Claims4 f s32178 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4280 u90 90),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z866,(R (R Z5340 u90 90) u100 100),Z866,Z866⟩,⟨(R u102 Z1954 102),(R Z6841 u28 28),(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R u121 Z3058 121),(R Z7470 u44 44),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4666 u112 112),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1143 7),Z5480,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2213 u44 44),Z6939,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3430,(R Z7701 u44 44),Z3430,Z3430⟩⟩,⟨⟨Z387,(R (R Z4984 u78 78) u112 112),Z387,Z387⟩,⟨Z1375,(R Z5782 u106 106),Z1375,Z1375⟩,⟨(R u121 Z2548 121),Z7102,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3694⟩,⟨⟨(R Z620 u29 29),(R Z5093 u84 84),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨Z1649,Z6751,Z1649,Z1649⟩,⟨Z2849,(R Z7268 u44 44),Z2849,Z2849⟩,Z3885⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4330 u106 106),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z943,(R (R Z5361 u90 90) u100 100),Z943,Z943⟩,⟨(R u7 Z1993 7),Z6860,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z7524 u28 28),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z302 7),(R (R Z4912 u78 78) u84 84),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1182,Z5623,Z1182,Z1182⟩,⟨Z2236,Z6983,Z2236,Z2236⟩,⟨Z3503,(R Z7741 u28 28),Z3503,Z3503⟩⟩,⟨⟨(R u65 Z431 65),(R (R (R Z5014 u78 78) u106 106) u112 112),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u76 Z1430 76),(R (R Z5818 u109 109) u112 112),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u116 Z2643 116),(R (R Z7133 u28 28) u44 44),(R u116 Z2643 116),(R u116 Z2643 116)⟩,Z3750⟩,⟨⟨(R u7 Z710 7),(R (R Z5170 u84 84) u109 109),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1701 65),Z6774,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2872,Z7300,Z2872,Z2872⟩,(R Z4072 u78 78)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4485 u100 100) u112 112),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1044 u29 29),(R Z5389 u90 90),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨Z2036,Z6886,Z2036,Z2036⟩,⟨Z3324,(R Z7584 u44 44),Z3324,Z3324⟩⟩,⟨⟨(R u71 Z324 71),(R Z4932 u78 78),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1222,(R (R Z5667 u100 100) u106 106),Z1222,Z1222⟩,⟨Z2404,Z7021,Z2404,Z2404⟩,⟨Z3564,(R (R Z7765 u28 28) u44 44),Z3564,Z3564⟩⟩,⟨⟨(R Z518 u12 12),(R (R Z5034 u78 78) u109 109),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u62 (R u30 Z1519 30) 62),Z5869,(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨(R u116 (R (R Z2717 u84 84) u100 100) 116),Z7180,(R u116 (R (R Z2717 u84 84) u100 100) 116),(R u116 (R (R Z2717 u84 84) u100 100) 116)⟩,Z3818⟩,⟨⟨(R u71 Z748 71),(R (R Z5200 u90 90) u109 109),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1773,(R Z6796 u28 28),Z1773,Z1773⟩,⟨(R (R Z2928 u118 118) u128 128),(R Z7379 u44 44),(R (R Z2928 u118 118) u128 128),(R (R Z2928 u118 118) u128 128)⟩,(R Z4103 u78 78)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4591 u109 109),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u30 Z1090 30),(R Z5412 u90 90),(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨(R u57 Z2095 57),Z6909,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3376,(R Z7623 u44 44),Z3376,Z3376⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4951 u78 78) u90 90),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u121 (R u93 Z1279 93) 121),(R Z5699 u100 100),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨(R Z2453 u109 109),Z7063,(R Z2453 u109 109),(R Z2453 u109 109)⟩,⟨Z3644,Z7824,Z3644,Z3644⟩⟩,⟨⟨(R u76 Z584 76),(R Z5056 u78 78),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1589,Z6733,Z1589,Z1589⟩,⟨(R (R Z2770 u118 118) u125 125),Z7240,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩,Z3854⟩,⟨⟨(R u1 Z817 1),(R Z5272 u106 106),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1831,Z6818,Z1831,Z1831⟩,⟨(R u57 Z3020 57),(R Z7440 u44 44),(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R Z4170 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4287 u90 90) u112 112),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R Z5345 u90 90) u112 112),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u110 (R u102 Z1961 102) 110),(R Z6845 u28 28),(R u110 (R u102 Z1961 102) 110),(R u110 (R u102 Z1961 102) 110)⟩,⟨Z3071,(R Z7479 u44 44),Z3071,Z3071⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4698,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1149 7),(R Z5492 u112 112),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2220,Z6945,Z2220,Z2220⟩,⟨Z3446,(R Z7708 u44 44),Z3446,Z3446⟩⟩,⟨⟨(R u1 Z396 1),(R Z4989 u78 78),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1381,(R Z5787 u106 106),Z1381,Z1381⟩,⟨(R u116 (R u114 Z2602 114) 116),Z7110,(R u116 (R u114 Z2602 114) 116),(R u116 (R u114 Z2602 114) 116)⟩,Z3710⟩,⟨⟨(R (R Z647 u78 78) u109 109),(R Z5101 u84 84),(R (R Z647 u78 78) u109 109),(R (R Z647 u78 78) u109 109)⟩,⟨(R (R Z1656 u94 94) u128 128),Z6756,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨Z2853,Z7275,Z2853,Z2853⟩,Z3923⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4350,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z966 u84 84),(R (R (R Z5375 u90 90) u106 106) u112 112),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u71 Z2007 71),(R Z6865 u44 44),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3256,(R Z7530 u28 28),Z3256,Z3256⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4917 u78 78) u84 84),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1191,(R Z5629 u109 109),Z1191,Z1191⟩,⟨Z2240,Z6991,Z2240,Z2240⟩,⟨Z3512,(R Z7745 u28 28),Z3512,Z3512⟩⟩,⟨⟨Z459,(R (R Z5019 u78 78) u106 106),Z459,Z459⟩,⟨(R u93 Z1485 93),(R Z5830 u109 109),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u116 Z2647 116),Z7147,(R u116 Z2647 116),(R u116 Z2647 116)⟩,Z3759⟩,⟨⟨(R u7 Z719 7),(R Z5184 u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1712,Z6782,Z1712,Z1712⟩,⟨Z2876,Z7313,Z2876,Z2876⟩,(R (R Z4082 u78 78) u106 106)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4500 u100 100),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u93 Z1051 93),(R (R Z5394 u90 90) u109 109),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R Z2052 u38 38),Z6890,(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨Z3337,(R Z7591 u28 28),Z3337,Z3337⟩⟩,⟨⟨(R u71 Z328 71),(R Z4936 u78 78),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1229 u84 84),(R (R Z5672 u100 100) u109 109),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2411,Z7035,Z2411,Z2411⟩,⟨Z3579,(R Z7787 u44 44),Z3579,Z3579⟩⟩,⟨⟨(R u76 Z529 76),(R (R Z5039 u78 78) u112 112),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨Z1560,Z6716,Z1560,Z1560⟩,⟨(R (R Z2740 u54 54) u61 61),Z7194,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z3825⟩,⟨⟨Z773,(R Z5205 u90 90),Z773,Z773⟩,⟨Z1790,(R Z6802 u44 44),Z1790,Z1790⟩,⟨(R u57 Z2946 57),Z7402,(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R Z4115 u78 78)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4614,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1114,(R Z5416 u90 90),Z1114,Z1114⟩,⟨(R (R Z2131 u106 106) u109 109),(R Z6922 u28 28),(R (R Z2131 u106 106) u109 109),(R (R Z2131 u106 106) u109 109)⟩,⟨Z3384,Z7636,Z3384,Z3384⟩⟩,⟨⟨(R u7 Z344 7),(R Z4957 u78 78),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5705 u100 100),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),Z7074,(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,⟨Z3651,Z7831,Z3651,Z3651⟩⟩,⟨⟨(R u76 Z588 76),(R Z5069 u84 84),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R u93 Z1595 93),(R Z6738 u28 28),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨Z2827,Z7247,Z2827,Z2827⟩,Z3861⟩,⟨⟨(R u1 Z828 1),Z5280,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1871,Z6823,Z1871,Z1871⟩,⟨(R u57 Z3030 57),(R (R Z7449 u28 28) u44 44),(R u57 Z3030 57),(R u57 Z3030 57)⟩,(R Z4182 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4299 u90 90),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z926,(R Z5350 u90 90),Z926,Z926⟩,⟨(R (R u102 Z1973 102) u118 118),Z6850,(R (R u102 Z1973 102) u118 118),(R (R u102 Z1973 102) u118 118)⟩,⟨(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R Z7485 u44 44),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z247,Z4724,Z247,Z247⟩,⟨(R u71 Z1165 71),Z5506,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2224,(R Z6961 u28 28),Z2224,Z2224⟩,⟨Z3471,(R Z7727 u44 44),Z3471,Z3471⟩⟩,⟨⟨(R u65 Z415 65),(R (R (R Z4995 u78 78) u100 100) u112 112),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1388,(R Z5794 u109 109),Z1388,Z1388⟩,⟨Z2629,Z7119,Z2629,Z2629⟩,Z3718⟩,⟨⟨Z657,(R (R Z5135 u84 84) u100 100),Z657,Z657⟩,⟨(R u1 Z1666 1),Z6761,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2860,Z7286,Z2860,Z2860⟩,Z3955⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4365,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z971,(R (R Z5380 u90 90) u106 106),Z971,Z971⟩,⟨(R u71 Z2016 71),Z6873,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R Z3260 u125 125) u128 128),Z7547,(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4921 u78 78) u90 90),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1201,(R Z5636 u112 112),Z1201,Z1201⟩,⟨Z2310,(R Z6996 u28 28),Z2310,Z2310⟩,⟨Z3522,(R (R Z7750 u28 28) u44 44),Z3522,Z3522⟩⟩,⟨⟨(R Z464 u12 12),(R Z5024 u78 78),(R Z464 u12 12),(R Z464 u12 12)⟩,⟨(R (R (R u93 Z1496 93) u94 94) u125 125),(R Z5843 u112 112),(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R (R u93 Z1496 93) u94 94) u125 125)⟩,⟨Z2655,Z7153,Z2655,Z2655⟩,Z3784⟩,⟨⟨(R u7 Z725 7),(R Z5189 u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u114 (R u102 Z1744 102) 114),Z6786,(R u114 (R u102 Z1744 102) 114),(R u114 (R u102 Z1744 102) 114)⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),Z7352,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩,(R (R Z4090 u78 78) u109 109)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4559 u106 106) u109 109),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u93 Z1064 93),(R (R Z5399 u90 90) u112 112),(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨(R u102 Z2059 102),Z6894,(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨Z3352,(R Z7596 u28 28),Z3352,Z3352⟩⟩,⟨⟨(R u71 Z332 71),(R (R (R Z4942 u78 78) u90 90) u106 106),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1233 u84 84),(R (R Z5683 u100 100) u109 109),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨Z2427,Z7048,Z2427,Z2427⟩,⟨Z3611,Z7800,Z3611,Z3611⟩⟩,⟨⟨(R u76 Z574 76),(R Z5048 u78 78),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R Z1577 u29 29),Z6723,(R Z1577 u29 29),(R Z1577 u29 29)⟩,⟨(R Z2745 u61 61),Z7199,(R Z2745 u61 61),(R Z2745 u61 61)⟩,Z3829⟩,⟨⟨(R Z781 u12 12),(R Z5235 u100 100),(R Z781 u12 12),(R Z781 u12 12)⟩,⟨(R Z1813 u100 100),(R Z6808 u28 28),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u121 Z2956 121),Z7415,(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R (R Z4126 u84 84) u90 90)⟩⟩,⟨⟨⟨Z157,(R Z4630 u109 109),Z157,Z157⟩,⟨(R (R Z1127 u94 94) u118 118),(R Z5464 u106 106),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R (R Z2160 u44 44) u58 58),(R Z6928 u44 44),(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,⟨Z3390,(R Z7669 u44 44),Z3390,Z3390⟩⟩,⟨⟨(R u71 Z364 71),(R Z4962 u78 78),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1363 u28 28),(R (R Z5764 u106 106) u109 109),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u57 Z2522 57),Z7081,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3663,Z7847,Z3663,Z3663⟩⟩,⟨⟨(R u76 Z592 76),(R (R Z5079 u84 84) u90 90),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1606,Z6742,Z1606,Z1606⟩,⟨Z2832,(R (R Z7253 u28 28) u44 44),Z2832,Z2832⟩,Z3866⟩,⟨⟨(R u65 Z847 65),(R (R Z5315 u90 90) u100 100),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1895 u38 38),Z6831,(R Z1895 u38 38),(R Z1895 u38 38)⟩,⟨(R u57 Z3034 57),Z7456,(R u57 Z3034 57),(R u57 Z3034 57)⟩,(R Z4254 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4308 u90 90),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z935,(R (R (R Z5356 u90 90) u100 100) u112 112),Z935,Z935⟩,⟨(R u7 Z1986 7),Z6856,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R Z3120 u122 122) u128 128),Z7505,(R (R Z3120 u122 122) u128 128),(R (R Z3120 u122 122) u128 128)⟩⟩,⟨⟨(R Z271 u38 38),(R (R Z4906 u78 78) u84 84),(R Z271 u38 38),(R Z271 u38 38)⟩,⟨(R u71 Z1172 71),(R Z5597 u100 100),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2230,Z6966,Z2230,Z2230⟩,⟨Z3495,(R Z7736 u28 28),Z3495,Z3495⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z5000 u78 78) u100 100),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1392,Z5808,Z1392,Z1392⟩,⟨(R Z2635 u52 52),Z7127,(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3735⟩,⟨⟨(R u30 Z666 30),(R (R Z5155 u84 84) u106 106),(R u30 Z666 30),(R u30 Z666 30)⟩,⟨(R u65 Z1694 65),(R Z6769 u28 28),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2865,Z7294,Z2865,Z2865⟩,(R (R Z4060 u78 78) u90 90)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4442 u112 112),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z992 u28 28) u52 52),(R Z5385 u90 90),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R u71 Z2022 71),(R Z6878 u44 44),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3318,(R Z7561 u44 44),Z3318,Z3318⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4927 u78 78) u106 106),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1207,Z5646,Z1207,Z1207⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z7012 u44 44),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3546,(R (R Z7759 u28 28) u44 44),Z3546,Z3546⟩⟩,⟨⟨Z512,(R (R (R Z5029 u78 78) u109 109) u112 112),Z512,Z512⟩,⟨(R u62 (R u30 Z1513 30) 62),(R Z5847 u112 112),(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨(R u116 (R u114 Z2693 114) 116),Z7166,(R u116 (R u114 Z2693 114) 116),(R u116 (R u114 Z2693 114) 116)⟩,Z3803⟩,⟨⟨(R u71 Z740 71),(R Z5195 u90 90),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1767,Z6790,Z1767,Z1767⟩,⟨(R u116 Z2910 116),(R Z7361 u28 28),(R u116 Z2910 116),(R u116 Z2910 116)⟩,(R (R Z4094 u78 78) u112 112)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4575 u106 106),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1077,(R Z5408 u90 90),Z1077,Z1077⟩,⟨(R u57 Z2086 57),Z6898,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3359,Z7611,Z3359,Z3359⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4947 u78 78) u90 90),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u57 Z1244 57),(R (R Z5689 u100 100) u112 112),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R (R Z2449 u109 109) u112 112),Z7057,(R (R Z2449 u109 109) u112 112),(R (R Z2449 u109 109) u112 112)⟩,⟨Z3633,(R Z7814 u44 44),Z3633,Z3633⟩⟩,⟨⟨(R u76 Z579 76),(R Z5052 u78 78),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R u93 Z1582 93),(R Z6727 u44 44),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2764,Z7219,Z2764,Z2764⟩,Z3835⟩,⟨⟨(R u76 Z801 76),(R (R Z5251 u100 100) u112 112),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨Z1817,Z6812,Z1817,Z1817⟩,⟨(R u121 Z2963 121),Z7427,(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R (R Z4142 u84 84) u100 100)⟩⟩,⟨⟨⟨Z164,(R Z4647 u109 109),Z164,Z164⟩,⟨(R u7 Z1135 7),(R Z5472 u106 106),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2207,Z6933,Z2207,Z2207⟩,⟨Z3424,(R Z7692 u28 28),Z3424,Z3424⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4979 u78 78) u100 100),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1369,(R (R Z5772 u106 106) u112 112),Z1369,Z1369⟩,⟨(R u121 (R u114 Z2541 114) 121),Z7092,(R u121 (R u114 Z2541 114) 121),(R u121 (R u114 Z2541 114) 121)⟩,Z3689⟩,⟨⟨(R u76 Z596 76),(R (R Z5085 u84 84) u90 90),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R (R Z1631 u28 28) u64 64),Z6747,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2838,(R Z7261 u44 44),Z2838,Z2838⟩,Z3881⟩,⟨⟨(R u65 Z854 65),(R Z5322 u90 90),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u102 Z1903 102),(R Z6835 u44 44),(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨(R u121 Z3048 121),Z7465,(R u121 Z3048 121),(R u121 Z3048 121)⟩,(R (R Z4268 u90 90) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4283 u90 90) u109 109),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z887 u50 50),(R (R Z5342 u90 90) u106 106),(R Z887 u50 50),(R Z887 u50 50)⟩,⟨(R u110 (R u102 Z1955 102) 110),(R Z6842 u28 28),(R u110 (R u102 Z1955 102) 110),(R u110 (R u102 Z1955 102) 110)⟩,⟨(R u121 Z3059 121),Z7471,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4667 u112 112),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1145 7),(R Z5486 u109 109),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2216,Z6940,Z2216,Z2216⟩,⟨Z3441,Z7705,Z3441,Z3441⟩⟩,⟨⟨(R u1 Z389 1),(R Z4986 u78 78),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1376,(R Z5783 u106 106),Z1376,Z1376⟩,⟨(R u121 Z2551 121),(R Z7103 u44 44),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3696⟩,⟨⟨Z621,(R (R Z5095 u84 84) u112 112),Z621,Z621⟩,⟨(R Z1653 u94 94),Z6753,(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨Z2850,Z7271,Z2850,Z2850⟩,(R Z3899 u78 78)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4339 u109 109),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z954,(R (R Z5362 u90 90) u100 100),Z954,Z954⟩,⟨(R u7 Z1995 7),Z6862,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z7526 u28 28),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z304 7),(R (R (R Z4913 u78 78) u84 84) u109 109),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1183,Z5624,Z1183,Z1183⟩,⟨Z2237,Z6984,Z2237,Z2237⟩,⟨Z3505,(R Z7742 u28 28),Z3505,Z3505⟩⟩,⟨⟨Z436,(R (R Z5016 u78 78) u106 106),Z436,Z436⟩,⟨(R u76 Z1439 76),(R (R Z5819 u109 109) u112 112),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u116 Z2644 116),Z7138,(R u116 Z2644 116),(R u116 Z2644 116)⟩,Z3756⟩,⟨⟨(R u7 Z713 7),(R (R Z5173 u84 84) u112 112),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1703 65),Z6779,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2873,Z7302,Z2873,Z2873⟩,(R (R Z4074 u78 78) u100 100)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4486 u100 100) u112 112),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1046,(R (R (R Z5390 u90 90) u109 109) u112 112),Z1046,Z1046⟩,⟨Z2047,Z6887,Z2047,Z2047⟩,⟨Z3326,(R Z7588 u28 28),Z3326,Z3326⟩⟩,⟨⟨(R u71 Z325 71),(R Z4933 u78 78),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1223,(R (R Z5668 u100 100) u106 106),Z1223,Z1223⟩,⟨Z2407,(R Z7027 u44 44),Z2407,Z2407⟩,⟨Z3572,(R Z7772 u44 44),Z3572,Z3572⟩⟩,⟨⟨Z519,(R (R Z5035 u78 78) u109 109),Z519,Z519⟩,⟨(R u62 (R u30 Z1520 30) 62),Z6713,(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨Z2719,Z7181,Z2719,Z2719⟩,Z3821⟩,⟨⟨(R u71 Z749 71),(R (R Z5201 u90 90) u112 112),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1779,Z6797,Z1779,Z1779⟩,⟨(R u57 Z2939 57),(R Z7394 u44 44),(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R Z4107 u78 78)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4594 u112 112),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1103,(R Z5413 u90 90),Z1103,Z1103⟩,⟨(R u57 Z2099 57),Z6912,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3378,(R Z7627 u44 44),Z3378,Z3378⟩⟩,⟨⟨(R u7 Z341 7),(R Z4953 u78 78),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u121 (R u93 Z1280 93) 121),(R Z5701 u100 100),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨Z2463,Z7069,Z2463,Z2463⟩,⟨Z3645,Z7826,Z3645,Z3645⟩⟩,⟨⟨(R u76 Z585 76),(R (R Z5057 u84 84) u90 90),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R u93 Z1591 93),Z6734,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R Z2771 u125 125),Z7241,(R Z2771 u125 125),(R Z2771 u125 125)⟩,Z3858⟩,⟨⟨(R u1 Z823 1),(R Z5273 u106 106),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R Z1839 u44 44) u52 52),(R Z6819 u28 28),(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨(R u57 Z3021 57),(R Z7445 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R Z4172 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4288 u90 90) u112 112),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z919,(R Z5347 u90 90),Z919,Z919⟩,⟨(R u102 Z1963 102),(R Z6847 u28 28),(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),Z7480,(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4702,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1158 71),Z5500,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2221,(R Z6949 u28 28),Z2221,Z2221⟩,⟨Z3449,Z7713,Z3449,Z3449⟩⟩,⟨⟨(R u1 Z398 1),(R Z4990 u78 78),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1384,(R Z5788 u106 106),Z1384,Z1384⟩,⟨(R (R (R u114 Z2611 114) u118 118) u122 122),Z7111,(R (R (R u114 Z2611 114) u118 118) u122 122),(R (R (R u114 Z2611 114) u118 118) u122 122)⟩,Z3712⟩,⟨⟨Z653,(R Z5122 u84 84),Z653,Z653⟩,⟨(R (R Z1658 u94 94) u128 128),Z6757,(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨Z2855,Z7277,Z2855,Z2855⟩,(R Z3935 u106 106)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4353,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z967 u84 84),(R (R Z5377 u90 90) u106 106),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u71 Z2010 71),Z6866,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3257,Z7532,Z3257,Z3257⟩⟩,⟨⟨(R u7 Z310 7),(R (R Z4918 u78 78) u84 84),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1193,(R Z5631 u109 109),Z1193,Z1193⟩,⟨Z2241,(R Z6993 u28 28),Z2241,Z2241⟩,⟨Z3517,(R Z7747 u28 28),Z3517,Z3517⟩⟩,⟨⟨Z460,(R (R Z5020 u78 78) u106 106),Z460,Z460⟩,⟨(R u93 Z1487 93),(R Z5831 u109 109),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u116 Z2648 116),(R Z7148 u44 44),(R u116 Z2648 116),(R u116 Z2648 116)⟩,Z3760⟩,⟨⟨(R u7 Z720 7),(R Z5186 u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1714,(R Z6783 u28 28),Z1714,Z1714⟩,⟨Z2877,(R Z7322 u28 28),Z2877,Z2877⟩,(R (R Z4083 u78 78) u106 106)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4502 u100 100),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u93 Z1054 93),(R (R Z5395 u90 90) u109 109),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R Z2053 u38 38),(R Z6891 u28 28),(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨Z3339,(R Z7592 u28 28),Z3339,Z3339⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4937 u78 78) u90 90),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1230 u84 84),(R (R Z5673 u100 100) u112 112),(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨Z2413,Z7042,Z2413,Z2413⟩,⟨Z3606,(R Z7791 u44 44),Z3606,Z3606⟩⟩,⟨⟨Z531,(R (R Z5040 u78 78) u112 112),Z531,Z531⟩,⟨Z1563,Z6718,Z1563,Z1563⟩,⟨(R (R Z2741 u54 54) u61 61),Z7195,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z3826⟩,⟨⟨Z774,(R Z5206 u90 90),Z774,Z774⟩,⟨Z1791,Z6803,Z1791,Z1791⟩,⟨(R u57 Z2947 57),Z7404,(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4116 u78 78)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4619,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1123 u94 94),(R Z5417 u90 90),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2145,Z6924,Z2145,Z2145⟩,⟨Z3385,(R Z7644 u28 28),Z3385,Z3385⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4958 u78 78) u109 109),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1341,(R Z5706 u100 100),Z1341,Z1341⟩,⟨Z2507,Z7075,Z2507,Z2507⟩,⟨Z3653,Z7834,Z3653,Z3653⟩⟩,⟨⟨(R u76 Z589 76),(R (R Z5075 u84 84) u90 90),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨Z1597,Z6739,Z1597,Z1597⟩,⟨Z2828,(R Z7249 u28 28),Z2828,Z2828⟩,Z3862⟩,⟨⟨(R u65 Z840 65),Z5304,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1885,Z6824,Z1885,Z1885⟩,⟨(R u57 Z3031 57),(R Z7452 u28 28),(R u57 Z3031 57),(R u57 Z3031 57)⟩,(R Z4186 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4300 u90 90),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z928,(R Z5351 u90 90),Z928,Z928⟩,⟨Z1977,Z6851,Z1977,Z1977⟩,⟨(R u116 Z3105 116),(R Z7491 u28 28),(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨Z268,Z4727,Z268,Z268⟩,⟨(R u71 Z1167 71),Z5507,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2225,Z6963,Z2225,Z2225⟩,⟨Z3472,(R Z7729 u44 44),Z3472,Z3472⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4997 u78 78) u100 100),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1389,(R Z5797 u112 112),Z1389,Z1389⟩,⟨Z2632,Z7120,Z2632,Z2632⟩,Z3719⟩,⟨⟨(R u30 Z658 30),(R (R Z5136 u84 84) u100 100),(R u30 Z658 30),(R u30 Z658 30)⟩,⟨(R u1 Z1672 1),Z6763,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2862,(R Z7287 u44 44),Z2862,Z2862⟩,Z3963⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4422 u100 100),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z973,(R (R Z5381 u90 90) u106 106),Z973,Z973⟩,⟨(R u71 Z2018 71),(R Z6874 u44 44),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R Z3261 u125 125) u128 128),(R Z7548 u44 44),(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4922 u78 78),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1203,(R Z5637 u112 112),Z1203,Z1203⟩,⟨(R (R Z2316 u46 46) u61 61),(R (R Z6997 u28 28) u44 44),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3524,(R Z7751 u28 28),Z3524,Z3524⟩⟩,⟨⟨(R (R (R Z491 u78 78) u90 90) u106 106),(R Z5026 u78 78),(R (R (R Z491 u78 78) u90 90) u106 106),(R (R (R Z491 u78 78) u90 90) u106 106)⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),(R Z5844 u112 112),(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨Z2658,(R Z7154 u44 44),Z2658,Z2658⟩,Z3786⟩,⟨⟨(R u71 Z733 71),(R Z5191 u84 84),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u114 (R u102 Z1757 102) 114),Z6787,(R u114 (R u102 Z1757 102) 114),(R u114 (R u102 Z1757 102) 114)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),(R Z7354 u28 28),(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩,(R (R Z4091 u78 78) u109 109)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4562 u106 106) u112 112),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u93 Z1067 93),(R (R Z5400 u90 90) u112 112),(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨(R u102 Z2072 102),Z6895,(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨Z3353,Z7605,Z3353,Z3353⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4943 u78 78) u90 90),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R Z1234 u84 84),(R (R Z5685 u100 100) u109 109),(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨Z2444,(R Z7049 u44 44),Z2444,Z2444⟩,⟨Z3613,(R Z7808 u44 44),Z3613,Z3613⟩⟩,⟨⟨(R u76 Z576 76),(R Z5049 u78 78),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1578,Z6724,Z1578,Z1578⟩,⟨Z2757,Z7208,Z2757,Z2757⟩,Z3830⟩,⟨⟨(R Z783 u12 12),Z5242,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R Z1814 u100 100),Z6809,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u121 Z2957 121),Z7416,(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R Z4130 u84 84)⟩⟩,⟨⟨⟨Z160,(R Z4635 u109 109),Z160,Z160⟩,⟨(R (R Z1128 u94 94) u118 118),(R Z5468 u106 106),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z6929,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨Z3413,(R Z7682 u44 44),Z3413,Z3413⟩⟩,⟨⟨(R u71 Z365 71),(R Z4963 u78 78),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R Z1364 u28 28),(R (R Z5765 u106 106) u109 109),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u57 Z2525 57),(R Z7085 u28 28),(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3665,(R Z7850 u44 44),Z3665,Z3665⟩⟩,⟨⟨(R u76 Z593 76),(R (R (R Z5080 u84 84) u90 90) u109 109),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u30 Z1609 30),Z6743,(R u30 Z1609 30),(R u30 Z1609 30)⟩,⟨Z2833,(R Z7254 u28 28),Z2833,Z2833⟩,Z3868⟩,⟨⟨(R u65 Z849 65),(R Z5318 u90 90),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1897,Z6832,Z1897,Z1897⟩,⟨(R u121 Z3045 121),Z7461,(R u121 Z3045 121),(R u121 Z3045 121)⟩,(R Z4263 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4309 u90 90),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z938,(R (R Z5358 u90 90) u100 100),Z938,Z938⟩,⟨(R u7 Z1987 7),Z6857,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3211,(R Z7512 u28 28),Z3211,Z3211⟩⟩,⟨⟨(R u102 Z289 102),(R (R Z4908 u78 78) u84 84),(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R u71 Z1174 71),(R Z5618 u112 112),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2232,(R Z6967 u44 44),Z2232,Z2232⟩,⟨Z3498,(R (R Z7737 u28 28) u44 44),Z3498,Z3498⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z5001 u78 78) u100 100),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1393,Z5810,Z1393,Z1393⟩,⟨(R Z2637 u52 52),(R Z7129 u28 28),(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3737⟩,⟨⟨(R u30 Z669 30),(R (R Z5156 u84 84) u106 106),(R u30 Z669 30),(R u30 Z669 30)⟩,⟨(R u65 Z1695 65),Z6771,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2866,Z7296,Z2866,Z2866⟩,(R Z4062 u78 78)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4474 u100 100) u106 106),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z995 u28 28) u52 52),(R Z5386 u90 90),(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨(R u71 Z2023 71),(R Z6880 u44 44),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3319,(R Z7568 u28 28),Z3319,Z3319⟩⟩,⟨⟨(R u71 Z320 71),(R Z4928 u78 78),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1210,Z5647,Z1210,Z1210⟩,⟨(R Z2321 u61 61),Z7015,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3547,(R Z7760 u28 28),Z3547,Z3547⟩⟩,⟨⟨(R Z514 u12 12),(R (R Z5031 u78 78) u109 109),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u62 (R u30 Z1515 30) 62),(R Z5849 u112 112),(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨(R u116 (R u114 Z2694 114) 116),(R Z7167 u44 44),(R u116 (R u114 Z2694 114) 116),(R u116 (R u114 Z2694 114) 116)⟩,Z3805⟩,⟨⟨(R u71 Z742 71),(R (R Z5196 u90 90) u100 100),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1768,Z6792,Z1768,Z1768⟩,⟨(R u116 Z2911 116),Z7370,(R u116 Z2911 116),(R u116 Z2911 116)⟩,(R (R Z4095 u78 78) u112 112)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4578 u106 106),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1079,(R Z5409 u90 90),Z1079,Z1079⟩,⟨(R u57 Z2089 57),Z6900,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3372,Z7613,Z3372,Z3372⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4948 u78 78) u90 90),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u121 (R u93 Z1274 93) 121),(R (R Z5690 u100 100) u112 112),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨(R (R Z2450 u109 109) u112 112),(R Z7058 u28 28),(R (R Z2450 u109 109) u112 112),(R (R Z2450 u109 109) u112 112)⟩,⟨Z3635,Z7818,Z3635,Z3635⟩⟩,⟨⟨(R u76 Z580 76),(R Z5053 u78 78),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R u93 Z1583 93),Z6728,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R (R Z2766 u118 118) u125 125),Z7220,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩,Z3837⟩,⟨⟨(R (R Z808 u78 78) u112 112),(R Z5255 u100 100),(R (R Z808 u78 78) u112 112),(R (R Z808 u78 78) u112 112)⟩,⟨Z1819,Z6813,Z1819,Z1819⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7435,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,(R (R Z4150 u84 84) u106 106)⟩⟩,⟨⟨⟨(R Z166 u12 12),(R Z4654 u112 112),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R u7 Z1137 7),(R Z5473 u109 109),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2209,Z6935,Z2209,Z2209⟩,⟨Z3425,(R (R Z7693 u28 28) u44 44),Z3425,Z3425⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z4981 u78 78) u106 106),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1372,(R Z5779 u106 106),Z1372,Z1372⟩,⟨(R u121 (R u114 Z2542 114) 121),(R Z7097 u28 28),(R u121 (R u114 Z2542 114) 121),(R u121 (R u114 Z2542 114) 121)⟩,Z3690⟩,⟨⟨(R u76 Z597 76),(R (R Z5086 u84 84) u90 90),(R u76 Z597 76),(R u76 Z597 76)⟩,⟨Z1637,Z6748,Z1637,Z1637⟩,⟨Z2842,Z7265,Z2842,Z2842⟩,Z3882⟩,⟨⟨(R u65 Z856 65),(R Z5324 u90 90),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1923 u109 109),Z6836,(R Z1923 u109 109),(R Z1923 u109 109)⟩,⟨(R u121 Z3055 121),Z7467,(R u121 Z3055 121),(R u121 Z3055 121)⟩,(R (R Z4275 u90 90) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4284 u90 90) u109 109),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u114 Z897 114),(R Z5343 u90 90),(R u114 Z897 114),(R u114 Z897 114)⟩,⟨(R u102 Z1957 102),(R Z6843 u28 28),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u121 Z3060 121),Z7473,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4670 u112 112),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1146 7),(R Z5490 u112 112),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2217,Z6941,Z2217,Z2217⟩,⟨Z3443,Z7706,Z3443,Z3443⟩⟩,⟨⟨(R u1 Z392 1),(R Z4987 u78 78),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1378,(R Z5785 u106 106),Z1378,Z1378⟩,⟨(R u116 (R u114 Z2589 114) 116),Z7104,(R u116 (R u114 Z2589 114) 116),(R u116 (R u114 Z2589 114) 116)⟩,Z3707⟩,⟨⟨(R Z625 u29 29),(R Z5097 u84 84),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R (R Z1654 u94 94) u128 128),(R Z6754 u28 28),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨Z2851,Z7273,Z2851,Z2851⟩,(R Z3903 u84 84)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4342 u112 112),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z958,(R (R Z5373 u90 90) u106 106),Z958,Z958⟩,⟨(R u7 Z1996 7),Z6863,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3254,(R (R Z7527 u28 28) u44 44),Z3254,Z3254⟩⟩,⟨⟨(R u7 Z305 7),(R (R (R Z4914 u78 78) u84 84) u112 112),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1187,(R (R Z5625 u109 109) u112 112),Z1187,Z1187⟩,⟨Z2238,Z6985,Z2238,Z2238⟩,⟨Z3506,(R Z7743 u28 28),Z3506,Z3506⟩⟩,⟨⟨Z440,(R (R Z5017 u78 78) u106 106),Z440,Z440⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R Z5820 u109 109) u112 112),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u116 Z2645 116),Z7145,(R u116 Z2645 116),(R u116 Z2645 116)⟩,Z3757⟩,⟨⟨(R u7 Z714 7),(R (R Z5176 u84 84) u112 112),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1704 65),Z6780,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2874,(R Z7303 u44 44),Z2874,Z2874⟩,(R (R Z4075 u78 78) u100 100)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4487 u100 100) u112 112),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1047 u29 29),(R (R Z5392 u90 90) u109 109),(R Z1047 u29 29),(R Z1047 u29 29)⟩,⟨Z2048,Z6888,Z2048,Z2048⟩,⟨Z3328,(R Z7589 u28 28),Z3328,Z3328⟩⟩,⟨⟨(R u71 Z326 71),(R Z4934 u78 78),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1224,(R (R Z5670 u100 100) u106 106),Z1224,Z1224⟩,⟨Z2408,Z7030,Z2408,Z2408⟩,⟨Z3575,Z7777,Z3575,Z3575⟩⟩,⟨⟨(R u76 Z522 76),(R (R Z5037 u78 78) u112 112),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1553,Z6714,Z1553,Z1553⟩,⟨Z2731,Z7183,Z2731,Z2731⟩,Z3823⟩,⟨⟨(R u71 Z751 71),(R Z5203 u90 90),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1787,Z6799,Z1787,Z1787⟩,⟨(R u57 Z2940 57),Z7399,(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R Z4112 u78 78)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4595 u112 112),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1105,(R Z5414 u90 90),Z1105,Z1105⟩,⟨(R u121 Z2123 121),Z6916,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3380,(R Z7629 u44 44),Z3380,Z3380⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4954 u78 78) u100 100),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u30 Z1294 30),(R Z5702 u100 100),(R u30 Z1294 30),(R u30 Z1294 30)⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z7071,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,⟨Z3647,(R Z7827 u44 44),Z3647,Z3647⟩⟩,⟨⟨(R u76 Z586 76),(R (R Z5061 u84 84) u100 100),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R u93 Z1592 93),Z6735,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨Z2825,Z7243,Z2825,Z2825⟩,Z3859⟩,⟨⟨(R u1 Z825 1),(R Z5275 u106 106),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R (R Z1843 u44 44) u52 52),Z6821,(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,⟨(R u57 Z3022 57),(R Z7446 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R Z4176 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4295 u90 90),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z922,(R Z5348 u90 90),Z922,Z922⟩,⟨(R u110 (R u102 Z1965 102) 110),Z6848,(R u110 (R u102 Z1965 102) 110),(R u110 (R u102 Z1965 102) 110)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z7482,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4719,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1161 71),Z5502,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2222,Z6952,Z2222,Z2222⟩,⟨Z3469,(R Z7714 u44 44),Z3469,Z3469⟩⟩,⟨⟨(R u1 Z401 1),(R (R Z4993 u78 78) u100 100),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1386,(R Z5791 u109 109),Z1386,Z1386⟩,⟨Z2613,Z7115,Z2613,Z2613⟩,Z3713⟩,⟨⟨Z654,(R Z5125 u84 84),Z654,Z654⟩,⟨Z1659,Z6759,Z1659,Z1659⟩,⟨Z2856,Z7278,Z2856,Z2856⟩,(R Z3943 u109 109)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4358,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z968 u84 84),(R (R Z5378 u90 90) u106 106),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u71 Z2012 71),Z6868,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R Z3258 u125 125) u128 128),Z7539,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨(R u7 Z312 7),(R (R Z4919 u78 78) u84 84),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1195,(R Z5633 u112 112),Z1195,Z1195⟩,⟨(R u76 Z2278 76),(R Z6994 u28 28),(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨Z3519,(R Z7748 u28 28),Z3519,Z3519⟩⟩,⟨⟨(R Z461 u12 12),(R (R Z5021 u78 78) u109 109),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u93 Z1490 93),(R Z5832 u109 109),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u116 Z2649 116),Z7151,(R u116 Z2649 116),(R u116 Z2649 116)⟩,Z3762⟩,⟨⟨(R u7 Z722 7),(R Z5187 u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1727,Z6784,Z1727,Z1727⟩,⟨Z2878,Z7325,Z2878,Z2878⟩,(R Z4086 u78 78)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4510 u100 100),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1056,(R (R Z5396 u90 90) u109 109),Z1056,Z1056⟩,⟨(R Z2054 u38 38),Z6892,(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨Z3341,(R (R Z7593 u28 28) u44 44),Z3341,Z3341⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4939 u78 78) u90 90),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1231 u84 84),(R Z5679 u100 100),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2423,Z7045,Z2423,Z2423⟩,⟨Z3609,(R Z7793 u44 44),Z3609,Z3609⟩⟩,⟨⟨Z535,(R (R Z5041 u78 78) u112 112),Z535,Z535⟩,⟨Z1572,Z6720,Z1572,Z1572⟩,⟨(R (R Z2743 u54 54) u61 61),Z7197,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,Z3827⟩,⟨⟨(R Z779 u12 12),(R Z5207 u90 90),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1805,Z6806,Z1805,Z1805⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7406,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,(R Z4117 u78 78)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4622 u109 109) u112 112),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R Z1124 u94 94) u118 118),Z5442,(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z6925,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨Z3386,(R Z7645 u28 28),Z3386,Z3386⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4959 u78 78) u112 112),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1355,(R Z5756 u106 106),Z1355,Z1355⟩,⟨(R u57 Z2518 57),Z7077,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3656,(R Z7843 u44 44),Z3656,Z3656⟩⟩,⟨⟨(R u76 Z590 76),(R (R (R Z5076 u84 84) u90 90) u100 100),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨Z1598,Z6740,Z1598,Z1598⟩,⟨Z2829,(R Z7250 u28 28),Z2829,Z2829⟩,Z3863⟩,⟨⟨(R u65 Z843 65),Z5310,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1893 u38 38),(R Z6829 u28 28),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u57 Z3032 57),Z7453,(R u57 Z3032 57),(R u57 Z3032 57)⟩,(R Z4187 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4303 u90 90),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z930,(R (R Z5354 u90 90) u100 100),Z930,Z930⟩,⟨(R u7 Z1981 7),(R Z6852 u44 44),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u116 Z3106 116),(R Z7497 u44 44),(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R Z269 u38 38),(R (R Z4904 u78 78) u84 84),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u71 Z1169 71),(R Z5595 u100 100),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2226,Z6964,Z2226,Z2226⟩,⟨Z3473,Z7731,Z3473,Z3473⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4998 u78 78) u100 100),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1390,(R Z5798 u112 112),Z1390,Z1390⟩,⟨Z2633,Z7121,Z2633,Z2633⟩,Z3722⟩,⟨⟨Z663,(R (R (R Z5150 u84 84) u106 106) u112 112),Z663,Z663⟩,⟨(R u65 Z1689 65),Z6764,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2863,(R Z7289 u44 44),Z2863,Z2863⟩,(R (R Z4050 u78 78) u84 84)⟩⟩,⟨⟨⟨Z35,(R Z4423 u100 100),Z35,Z35⟩,⟨Z976,(R (R Z5382 u90 90) u109 109),Z976,Z976⟩,⟨(R u71 Z2019 71),Z6875,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R Z3263 u125 125),Z7549,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4924 u78 78),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1205,Z5644,Z1205,Z1205⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z7000 u28 28),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3525,(R Z7753 u28 28),Z3525,Z3525⟩⟩,⟨⟨Z493,(R Z5027 u78 78),Z493,Z493⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),(R Z5845 u112 112),(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,⟨Z2659,Z7157,Z2659,Z2659⟩,Z3787⟩,⟨⟨(R u71 Z736 71),(R Z5192 u84 84),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1765,Z6788,Z1765,Z1765⟩,⟨(R (R Z2903 u52 52) u64 64),(R Z7355 u28 28),(R (R Z2903 u52 52) u64 64),(R (R Z2903 u52 52) u64 64)⟩,(R (R Z4092 u78 78) u109 109)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4563 u106 106) u112 112),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1072,(R (R Z5401 u90 90) u112 112),Z1072,Z1072⟩,⟨(R (R Z2081 u100 100) u112 112),Z6896,(R (R Z2081 u100 100) u112 112),(R (R Z2081 u100 100) u112 112)⟩,⟨Z3355,Z7607,Z3355,Z3355⟩⟩,⟨⟨Z334,(R (R (R Z4944 u78 78) u90 90) u109 109),Z334,Z334⟩,⟨Z1235,(R (R Z5686 u100 100) u109 109),Z1235,Z1235⟩,⟨Z2446,Z7050,Z2446,Z2446⟩,⟨Z3616,Z7809,Z3616,Z3616⟩⟩,⟨⟨(R u76 Z577 76),(R Z5050 u78 78),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R u93 Z1580 93),Z6725,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2758,Z7210,Z2758,Z2758⟩,Z3831⟩,⟨⟨(R Z784 u12 12),Z5244,(R Z784 u12 12),(R Z784 u12 12)⟩,⟨(R Z1815 u100 100),Z6810,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u121 Z2961 121),Z7418,(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R Z4131 u84 84)⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4638 u109 109),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1129,(R Z5469 u106 106),Z1129,Z1129⟩,⟨Z2189,Z6931,Z2189,Z2189⟩,⟨Z3415,(R Z7689 u28 28),Z3415,Z3415⟩⟩,⟨⟨(R u71 Z366 71),(R Z4964 u78 78),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1365 u28 28),(R (R Z5766 u106 106) u109 109),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u121 (R u114 Z2535 114) 121),Z7088,(R u121 (R u114 Z2535 114) 121),(R u121 (R u114 Z2535 114) 121)⟩,Z3668⟩,⟨⟨(R u76 Z594 76),(R (R (R Z5081 u84 84) u90 90) u112 112),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1614,(R Z6744 u44 44),Z1614,Z1614⟩,⟨Z2834,(R Z7256 u28 28),Z2834,Z2834⟩,Z3875⟩,⟨⟨(R u65 Z851 65),(R (R Z5319 u90 90) u109 109),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u102 Z1898 102),Z6833,(R u102 Z1898 102),(R u102 Z1898 102)⟩,⟨(R u121 Z3046 121),Z7463,(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R (R Z4266 u90 90) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4311 u90 90),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z940,(R (R Z5359 u90 90) u100 100),Z940,Z940⟩,⟨(R u7 Z1990 7),Z6858,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3231,Z7515,Z3231,Z3231⟩⟩,⟨⟨(R u102 Z292 102),(R (R (R Z4909 u78 78) u84 84) u100 100),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R u71 Z1175 71),Z5620,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2233,(R Z6972 u28 28),Z2233,Z2233⟩,⟨Z3500,(R Z7738 u28 28),Z3500,Z3500⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z5012 u78 78) u106 106),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u76 Z1426 76),Z5813,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u116 Z2640 116),(R Z7130 u28 28),(R u116 Z2640 116),(R u116 Z2640 116)⟩,Z3738⟩,⟨⟨Z705,(R Z5160 u84 84),Z705,Z705⟩,⟨(R u65 Z1698 65),Z6772,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2868,(R Z7297 u28 28),Z2868,Z2868⟩,(R Z4069 u78 78)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4478 u100 100),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z996 u28 28) u52 52),(R Z5387 u90 90),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨Z2030,Z6884,Z2030,Z2030⟩,⟨Z3321,(R Z7578 u28 28),Z3321,Z3321⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4929 u78 78) u109 109),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1212,Z5651,Z1212,Z1212⟩,⟨Z2401,Z7017,Z2401,Z2401⟩,⟨Z3550,(R Z7762 u28 28),Z3550,Z3550⟩⟩,⟨⟨(R Z515 u12 12),(R (R Z5032 u78 78) u109 109),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u62 (R u30 Z1516 30) 62),(R Z5851 u112 112),(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨(R u116 Z2697 116),(R Z7169 u44 44),(R u116 Z2697 116),(R u116 Z2697 116)⟩,Z3806⟩,⟨⟨(R u71 Z745 71),(R (R Z5198 u90 90) u106 106),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1770,Z6793,Z1770,Z1770⟩,⟨Z2914,Z7372,Z2914,Z2914⟩,(R (R Z4096 u78 78) u112 112)⟩⟩,⟨⟨⟨Z88,(R Z4579 u106 106),Z88,Z88⟩,⟨Z1082,(R Z5410 u90 90),Z1082,Z1082⟩,⟨(R u57 Z2091 57),Z6901,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3373,(R Z7614 u44 44),Z3373,Z3373⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4949 u78 78) u90 90),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u121 Z1276 121),(R (R Z5692 u100 100) u112 112),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2451 u109 109) u112 112),Z7060,(R (R Z2451 u109 109) u112 112),(R (R Z2451 u109 109) u112 112)⟩,⟨Z3641,Z7820,Z3641,Z3641⟩⟩,⟨⟨(R u76 Z581 76),(R Z5054 u78 78),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1586,Z6731,Z1586,Z1586⟩,⟨(R (R Z2767 u118 118) u125 125),Z7222,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩,Z3839⟩,⟨⟨Z811,(R Z5257 u100 100),Z811,Z811⟩,⟨Z1822,(R Z6814 u44 44),Z1822,Z1822⟩,⟨Z3018,Z7436,Z3018,Z3018⟩,(R Z4154 u84 84)⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),(R Z4659 u112 112),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨(R u7 Z1139 7),(R Z5474 u112 112),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2210 u44 44),(R Z6936 u28 28),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3427,(R Z7696 u28 28),Z3427,Z3427⟩⟩,⟨⟨(R u71 Z370 71),(R Z4982 u78 78),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1373,(R Z5780 u106 106),Z1373,Z1373⟩,⟨(R u121 Z2544 121),Z7099,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3691⟩,⟨⟨(R u76 Z598 76),(R (R Z5087 u84 84) u90 90),(R u76 Z598 76),(R u76 Z598 76)⟩,⟨Z1638,Z6749,Z1638,Z1638⟩,⟨Z2847,Z7266,Z2847,Z2847⟩,Z3883⟩,⟨⟨Z859,(R Z5325 u90 90),Z859,Z859⟩,⟨(R u102 Z1951 102),(R Z6839 u28 28),(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R u121 Z3056 121),Z7468,(R u121 Z3056 121),(R u121 Z3056 121)⟩,(R Z4278 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4285 u90 90) u112 112),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u114 Z909 114),(R (R Z5344 u90 90) u109 109),(R u114 Z909 114),(R u114 Z909 114)⟩,⟨(R u110 (R u102 Z1959 102) 110),(R (R Z6844 u28 28) u44 44),(R u110 (R u102 Z1959 102) 110),(R u110 (R u102 Z1959 102) 110)⟩,⟨Z3069,Z7474,Z3069,Z3069⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4671 u112 112),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1148 7),(R Z5491 u112 112),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2219,(R Z6942 u44 44),Z2219,Z2219⟩,⟨Z3445,Z7707,Z3445,Z3445⟩⟩,⟨⟨(R u1 Z395 1),(R Z4988 u78 78),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1379,(R Z5786 u106 106),Z1379,Z1379⟩,⟨(R u116 (R u114 Z2590 114) 116),Z7106,(R u116 (R u114 Z2590 114) 116),(R u116 (R u114 Z2590 114) 116)⟩,Z3708⟩,⟨⟨(R u93 Z637 93),(R Z5100 u84 84),(R u93 Z637 93),(R u93 Z637 93)⟩,⟨(R (R Z1655 u94 94) u128 128),Z6755,(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨Z2852,(R Z7274 u44 44),Z2852,Z2852⟩,Z3915⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4343 u112 112),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z964 u84 84),(R (R (R Z5374 u90 90) u106 106) u109 109),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u7 Z1997 7),Z6864,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3255,(R Z7528 u28 28),Z3255,Z3255⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4916 u78 78) u84 84),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1189,(R Z5627 u109 109),Z1189,Z1189⟩,⟨Z2239,(R Z6988 u44 44),Z2239,Z2239⟩,⟨Z3510,(R (R Z7744 u28 28) u44 44),Z3510,Z3510⟩⟩,⟨⟨Z450,(R (R Z5018 u78 78) u106 106),Z450,Z450⟩,⟨(R u93 Z1484 93),(R Z5828 u109 109),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u116 Z2646 116),Z7146,(R u116 Z2646 116),(R u116 Z2646 116)⟩,Z3758⟩,⟨⟨(R u7 Z716 7),(R Z5183 u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1706,Z6781,Z1706,Z1706⟩,⟨Z2875,Z7304,Z2875,Z2875⟩,(R (R Z4076 u78 78) u100 100)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4494 u100 100),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1049 u29 29),(R (R Z5393 u90 90) u109 109),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨Z2049,Z6889,Z2049,Z2049⟩,⟨Z3335,(R Z7590 u28 28),Z3335,Z3335⟩⟩,⟨⟨(R u71 Z327 71),(R Z4935 u78 78),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1228,(R (R Z5671 u100 100) u106 106),Z1228,Z1228⟩,⟨Z2409,(R Z7033 u44 44),Z2409,Z2409⟩,⟨Z3577,(R Z7778 u44 44),Z3577,Z3577⟩⟩,⟨⟨(R u76 Z523 76),(R (R Z5038 u78 78) u112 112),(R u76 Z523 76),(R u76 Z523 76)⟩,⟨Z1558,Z6715,Z1558,Z1558⟩,⟨Z2735,Z7191,Z2735,Z2735⟩,Z3824⟩,⟨⟨Z758,(R Z5204 u90 90),Z758,Z758⟩,⟨Z1788,Z6801,Z1788,Z1788⟩,⟨(R u57 Z2945 57),Z7400,(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4114 u78 78)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4610,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1108,(R Z5415 u90 90),Z1108,Z1108⟩,⟨(R u121 Z2125 121),Z6919,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3382,(R Z7633 u28 28),Z3382,Z3382⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4956 u78 78) u106 106),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u30 Z1305 30),(R Z5704 u100 100),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),(R Z7072 u28 28),(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,⟨Z3649,(R Z7829 u44 44),Z3649,Z3649⟩⟩,⟨⟨(R u76 Z587 76),(R (R Z5063 u84 84) u106 106),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R u93 Z1594 93),Z6737,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2826,(R Z7244 u44 44),Z2826,Z2826⟩,Z3860⟩,⟨⟨(R u1 Z827 1),(R Z5276 u106 106),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R (R Z1844 u44 44) u52 52),Z6822,(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨(R u57 Z3029 57),(R Z7448 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩,(R Z4178 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4298 u90 90),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z924,(R Z5349 u90 90),Z924,Z924⟩,⟨(R u110 (R u102 Z1968 102) 110),Z6849,(R u110 (R u102 Z1968 102) 110),(R u110 (R u102 Z1968 102) 110)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R Z7483 u44 44),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4722,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1163 71),Z5505,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2223,Z6954,Z2223,Z2223⟩,⟨Z3470,(R Z7723 u44 44),Z3470,Z3470⟩⟩,⟨⟨(R u1 Z402 1),(R (R (R Z4994 u78 78) u100 100) u109 109),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1387,(R Z5792 u109 109),Z1387,Z1387⟩,⟨Z2625,(R Z7118 u28 28),Z2625,Z2625⟩,Z3716⟩,⟨⟨(R u30 Z655 30),(R (R Z5134 u84 84) u100 100),(R u30 Z655 30),(R u30 Z655 30)⟩,⟨(R u1 Z1663 1),(R Z6760 u44 44),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2859,(R Z7283 u44 44),Z2859,Z2859⟩,(R Z3947 u112 112)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4362,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z969,(R (R Z5379 u90 90) u106 106),Z969,Z969⟩,⟨(R u71 Z2013 71),Z6869,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R Z3259 u125 125) u128 128),Z7546,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4920 u78 78) u84 84),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1200,(R Z5635 u112 112),Z1200,Z1200⟩,⟨(R (R (R Z2289 u100 100) u106 106) u112 112),(R Z6995 u28 28),(R (R (R Z2289 u100 100) u106 106) u112 112),(R (R (R Z2289 u100 100) u106 106) u112 112)⟩,⟨Z3521,(R Z7749 u28 28),Z3521,Z3521⟩⟩,⟨⟨(R Z462 u12 12),(R (R Z5022 u78 78) u112 112),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R (R (R u93 Z1495 93) u94 94) u125 125),(R Z5834 u109 109),(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R (R u93 Z1495 93) u94 94) u125 125)⟩,⟨Z2651,Z7152,Z2651,Z2651⟩,Z3763⟩,⟨⟨(R u7 Z723 7),(R Z5188 u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R Z1735 u38 38) u50 50),Z6785,(R (R Z1735 u38 38) u50 50),(R (R Z1735 u38 38) u50 50)⟩,⟨Z2888,(R Z7328 u44 44),Z2888,Z2888⟩,(R Z4087 u78 78)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4555 u106 106),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u93 Z1058 93),(R (R Z5398 u90 90) u112 112),(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨Z2055,Z6893,Z2055,Z2055⟩,⟨Z3351,(R Z7594 u28 28),Z3351,Z3351⟩⟩,⟨⟨(R u71 Z331 71),(R (R (R Z4940 u78 78) u90 90) u100 100),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1232,(R (R (R Z5680 u100 100) u109 109) u112 112),Z1232,Z1232⟩,⟨Z2426,Z7046,Z2426,Z2426⟩,⟨Z3610,(R Z7799 u44 44),Z3610,Z3610⟩⟩,⟨⟨Z545,(R Z5047 u78 78),Z545,Z545⟩,⟨(R Z1574 u29 29),(R Z6721 u28 28),(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z7198 u44 44),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z3828⟩,⟨⟨(R Z780 u12 12),(R Z5212 u106 106),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1808,Z6807,Z1808,Z1808⟩,⟨(R u121 Z2955 121),(R Z7413 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z4119 u78 78)⟩⟩,⟨⟨⟨Z141,(R (R Z4623 u109 109) u112 112),Z141,Z141⟩,⟨(R (R Z1126 u94 94) u118 118),(R Z5451 u100 100),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z6927,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨Z3388,Z7668,Z3388,Z3388⟩⟩,⟨⟨(R u71 Z363 71),(R Z4961 u78 78),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1358,(R Z5759 u106 106),Z1358,Z1358⟩,⟨(R u57 Z2521 57),(R Z7078 u44 44),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3661,(R Z7845 u44 44),Z3661,Z3661⟩⟩,⟨⟨(R u76 Z591 76),(R (R (R Z5078 u84 84) u90 90) u106 106),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨Z1604,Z6741,Z1604,Z1604⟩,⟨Z2830,(R Z7252 u28 28),Z2830,Z2830⟩,Z3864⟩,⟨⟨(R u65 Z845 65),(R Z5314 u90 90),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1894 u38 38),Z6830,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u57 Z3033 57),Z7454,(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R Z4205 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4307 u90 90),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z932,(R (R (R Z5355 u90 90) u100 100) u109 109),Z932,Z932⟩,⟨(R u7 Z1984 7),Z6853,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u116 Z3117 116),(R Z7502 u28 28),(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨(R Z270 u38 38),(R (R (R Z4905 u78 78) u84 84) u90 90),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u71 Z1171 71),(R Z5596 u100 100),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2228,Z6965,Z2228,Z2228⟩,⟨Z3489,(R Z7734 u28 28),Z3489,Z3489⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4999 u78 78) u100 100),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1391,Z5807,Z1391,Z1391⟩,⟨(R Z2634 u52 52),(R Z7124 u44 44),(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3733⟩,⟨⟨(R u30 Z664 30),(R (R Z5152 u84 84) u106 106),(R u30 Z664 30),(R u30 Z664 30)⟩,⟨(R u65 Z1692 65),Z6766,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2864,Z7293,Z2864,Z2864⟩,(R (R Z4059 u78 78) u90 90)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4434,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z982,(R (R Z5383 u90 90) u112 112),Z982,Z982⟩,⟨(R u71 Z2021 71),Z6877,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3317,(R Z7557 u44 44),Z3317,Z3317⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4925 u78 78) u100 100),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1206,Z5645,Z1206,Z1206⟩,⟨(R (R Z2319 u46 46) u61 61),Z7009,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3545,(R Z7754 u28 28),Z3545,Z3545⟩⟩,⟨⟨Z506,(R Z5028 u78 78),Z506,Z506⟩,⟨(R (R u93 Z1499 93) u125 125),(R Z5846 u112 112),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨Z2665,(R Z7163 u44 44),Z2665,Z2665⟩,Z3789⟩,⟨⟨(R u71 Z739 71),(R Z5193 u90 90),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1766,(R Z6789 u44 44),Z1766,Z1766⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),(R Z7357 u28 28),(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩,(R (R Z4093 u78 78) u112 112)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4570 u106 106),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1076,(R (R Z5402 u90 90) u112 112),Z1076,Z1076⟩,⟨Z2083,(R Z6897 u44 44),Z2083,Z2083⟩,⟨Z3357,(R Z7608 u44 44),Z3357,Z3357⟩⟩,⟨⟨(R u7 Z335 7),(R (R (R Z4945 u78 78) u90 90) u112 112),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u57 Z1239 57),(R (R Z5688 u100 100) u112 112),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z2448 u109 109) u112 112),Z7055,(R (R Z2448 u109 109) u112 112),(R (R Z2448 u109 109) u112 112)⟩,⟨Z3632,(R Z7812 u44 44),Z3632,Z3632⟩⟩,⟨⟨(R u76 Z578 76),(R Z5051 u78 78),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R u93 Z1581 93),Z6726,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2761,(R Z7217 u28 28),Z2761,Z2761⟩,Z3833⟩,⟨⟨(R u76 Z790 76),(R (R Z5248 u100 100) u106 106),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R Z1816 u100 100),Z6811,(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨(R u121 Z2962 121),(R Z7419 u44 44),(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R Z4138 u84 84)⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4639 u109 109),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u7 Z1132 7),(R Z5470 u106 106),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2204,Z6932,Z2204,Z2204⟩,⟨Z3422,(R Z7690 u28 28),Z3422,Z3422⟩⟩,⟨⟨(R u71 Z367 71),(R Z4965 u78 78),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1368,(R (R Z5770 u106 106) u112 112),Z1368,Z1368⟩,⟨(R u121 (R u114 Z2538 114) 121),Z7090,(R u121 (R u114 Z2538 114) 121),(R u121 (R u114 Z2538 114) 121)⟩,Z3670⟩,⟨⟨(R u76 Z595 76),(R (R Z5083 u84 84) u90 90),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R u30 Z1620 30),Z6745,(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨Z2836,Z7258,Z2836,Z2836⟩,Z3880⟩,⟨⟨(R u65 Z853 65),(R (R Z5320 u90 90) u112 112),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u102 Z1900 102),Z6834,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u121 Z3047 121),(R Z7464 u44 44),(R u121 Z3047 121),(R u121 Z3047 121)⟩,(R (R Z4267 u90 90) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4322 u100 100),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z942,(R (R Z5360 u90 90) u100 100),Z942,Z942⟩,⟨(R u7 Z1992 7),(R Z6859 u44 44),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z7518 u44 44),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R Z294 u78 78),(R (R (R Z4911 u78 78) u84 84) u106 106),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1177,Z5622,Z1177,Z1177⟩,⟨Z2234,(R Z6982 u28 28),Z2234,Z2234⟩,⟨Z3501,(R Z7740 u28 28),Z3501,Z3501⟩⟩,⟨⟨(R u65 Z430 65),(R (R (R Z5013 u78 78) u106 106) u109 109),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1427,Z5814,Z1427,Z1427⟩,⟨(R u116 Z2642 116),(R Z7132 u28 28),(R u116 Z2642 116),(R u116 Z2642 116)⟩,Z3739⟩,⟨⟨(R u7 Z707 7),(R Z5163 u84 84),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1700 65),Z6773,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2869,Z7299,Z2869,Z2869⟩,(R Z4071 u78 78)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4483 u100 100) u109 109),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1023,(R Z5388 u90 90),Z1023,Z1023⟩,⟨Z2035,Z6885,Z2035,Z2035⟩,⟨Z3323,Z7580,Z3323,Z3323⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4930 u78 78) u112 112),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1217,(R (R (R Z5664 u100 100) u106 106) u109 109),Z1217,Z1217⟩,⟨Z2402,(R Z7018 u44 44),Z2402,Z2402⟩,⟨Z3563,(R (R Z7763 u28 28) u44 44),Z3563,Z3563⟩⟩,⟨⟨(R Z517 u12 12),(R (R Z5033 u78 78) u109 109),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R u62 (R u30 Z1518 30) 62),Z5867,(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨(R u116 (R u114 Z2703 114) 116),Z7171,(R u116 (R u114 Z2703 114) 116),(R u116 (R u114 Z2703 114) 116)⟩,Z3808⟩,⟨⟨(R u71 Z746 71),(R Z5199 u90 90),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1771,Z6795,Z1771,Z1771⟩,⟨(R u116 Z2923 116),Z7378,(R u116 Z2923 116),(R u116 Z2923 116)⟩,(R Z4102 u78 78)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4587 u106 106),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1088,(R Z5411 u90 90),Z1088,Z1088⟩,⟨(R u57 Z2093 57),Z6906,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3375,(R Z7619 u44 44),Z3375,Z3375⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4950 u78 78) u90 90),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u121 Z1277 121),(R Z5698 u100 100),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2452 u112 112),Z7061,(R Z2452 u112 112),(R Z2452 u112 112)⟩,⟨Z3642,(R Z7823 u44 44),Z3642,Z3642⟩⟩,⟨⟨(R u76 Z582 76),(R Z5055 u78 78),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨Z1588,Z6732,Z1588,Z1588⟩,⟨(R (R Z2769 u118 118) u125 125),Z7239,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩,Z3840⟩,⟨⟨(R u1 Z814 1),(R Z5268 u106 106),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1825,Z6815,Z1825,Z1825⟩,⟨(R u57 Z3019 57),Z7437,(R u57 Z3019 57),(R u57 Z3019 57)⟩,(R (R Z4162 u84 84) u112 112)⟩⟩,⟨⟨⟨Z194,(R Z4662 u112 112),Z194,Z194⟩,⟨(R u7 Z1141 7),Z5478,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2212 u44 44),Z6938,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3428,Z7698,Z3428,Z3428⟩⟩,⟨⟨Z386,(R (R Z4983 u78 78) u109 109),Z386,Z386⟩,⟨Z1374,(R Z5781 u106 106),Z1374,Z1374⟩,⟨(R u121 Z2547 121),Z7100,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3692⟩,⟨⟨Z599,(R (R Z5092 u84 84) u106 106),Z599,Z599⟩,⟨Z1640,Z6750,Z1640,Z1640⟩,⟨Z2848,Z7267,Z2848,Z2848⟩,Z3884⟩,⟨⟨Z864,(R Z5326 u90 90),Z864,Z864⟩,⟨(R u110 (R u102 Z1952 102) 110),(R Z6840 u28 28),(R u110 (R u102 Z1952 102) 110),(R u110 (R u102 Z1952 102) 110)⟩,⟨(R u121 Z3057 121),Z7469,(R u121 Z3057 121),(R u121 Z3057 121)⟩,(R Z4279 u90 90)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32178 ok32178)
