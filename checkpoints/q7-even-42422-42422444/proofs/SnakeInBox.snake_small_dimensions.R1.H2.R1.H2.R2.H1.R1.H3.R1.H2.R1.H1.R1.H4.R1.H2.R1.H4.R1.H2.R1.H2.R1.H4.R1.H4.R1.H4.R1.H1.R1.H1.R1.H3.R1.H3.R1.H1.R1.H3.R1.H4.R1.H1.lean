import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H4_R1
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
private def s32415 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3244369) (lf 1071971072872398928) (lf 57349)) (node (lf 3422871587) (lf 125354526933016) (lf 3422871587) (lf 3422871587)) (node (lf 175926223028256) (lf 1026920779055136822) (lf 175926223028256) (lf 175926223028256)) (node (lf 127008828350631) (lf 134706147819630) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 10268778629) (lf 131950455947275) (lf 10268778629) (lf 10268778629)) (node (lf 1351817) (lf 119859653607488) (lf 1351817) (lf 1351817)) (node (lf 40136939708425) (lf 963880279876485192) (lf 40136939708425) (lf 40136939708425)) (node (lf 110620845065368920025317422) (lf 1071957875511640072) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 14026940557) (lf 1116998269764829248) (lf 14026940557) (lf 14026940557)) (node (lf 62126769446959) (lf 981894681472860204) (lf 62126769446959) (lf 62126769446959)) (node (lf 1080978823360086160) (lf 8634103164865969160278) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 1117028512710705334) (lf 738671708655091732) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 48930482233367) (lf 1080992560946429963) (lf 48930482233367) (lf 48930482233367)) (node (lf 105015777091751) (lf 128654940913716) (lf 105015777091751) (lf 105015777091751)) (node (lf 69825364418591) (lf 134699301928968) (lf 69825364418591) (lf 69825364418591)) (node (lf 3195163) (lf 828753601907441700) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1204357) (lf 3424613) (lf 999907975236354118) (lf 1204357)) (node (lf 55528894275589) (lf 119856969007128) (lf 55528894275589) (lf 55528894275589)) (node (lf 13624713411) (lf 117660629778496) (lf 13624713411) (lf 13624713411)) (node (lf 1974501) (lf 134706147213400) (lf 1974501) (lf 1974501))) (node (node (lf 9887652990688889487364) (lf 1026904286984699928) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 15771984035) (lf 15436316774) (lf 15771984035) (lf 15771984035)) (node (lf 114912455598217) (lf 1035937873914544200) (lf 114912455598217) (lf 114912455598217)) (node (lf 202317723467824) (lf 1071931485487562760) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 14161207443) (lf 14362001419) (lf 14161207443) (lf 14161207443)) (node (lf 16174686381) (lf 9150548925446248644652) (lf 16174686381) (lf 16174686381)) (node (lf 729157) (lf 1080989269525135460) (lf 729157) (lf 729157)) (node (lf 1720444884026638398) (lf 738672808166719510) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 101165338640520) (lf 1080949682677350424) (lf 101165338640520) (lf 101165338640520)) (node (lf 106115288719541) (lf 1080987067951743028) (lf 106115288719541) (lf 106115288719541)) (node (lf 140752589668560) (lf 134702523662358) (lf 140752589668560) (lf 140752589668560)) (node (lf 3260711) (lf 828755801064947750) (lf 3260711) (lf 3260711)))) (node (node (node (lf 2483101701) (lf 3408241) (lf 2483101701) (lf 2483101701)) (node (lf 99517413499013) (lf 1116976278928293912) (lf 99517413499013) (lf 99517413499013)) (node (lf 125907571875973) (lf 1053962172457893952) (lf 125907571875973) (lf 125907571875973)) (node (lf 131407411962059) (lf 7674521149379438624776) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 385055) (lf 11543085067) (lf 385055) (lf 385055)) (node (lf 97318390243469) (lf 1053968767111741542) (lf 97318390243469) (lf 97318390243469)) (node (lf 6376005711) (lf 15302606948) (lf 6376005711) (lf 6376005711)) (node (lf 1666396739890462770) (lf 8781316788803793485836) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 810733705035423890) (lf 16643981323) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 1482931) (lf 1080958477025542188) (lf 1482931) (lf 1482931)) (node (lf 135804653068487) (lf 131956428750960) (lf 135804653068487) (lf 135804653068487)) (node (lf 3350935) (lf 936831191771381782) (lf 3350935) (lf 3350935))) (node (node (lf 86321998758028) (lf 8855247886883911794712) (lf 86321998758028) (lf 86321998758028)) (node (lf 136902151184537) (lf 864791192469504054) (lf 136902151184537) (lf 136902151184537)) (node (lf 15369789603) (lf 134701180977188) (lf 15369789603) (lf 15369789603)) (node (lf 3309873) (lf 8191246172719034187814) (lf 3309873) (lf 3309873)))) (node (node (node (lf 13221798021) (lf 3187075) (lf 13221798021) (lf 13221798021)) (node (lf 12282355879) (lf 1080962877085319220) (lf 12282355879) (lf 12282355879)) (node (lf 98531217821735768226848774) (lf 1080969472141819968) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1957999) (lf 7674593206973476683784) (lf 1957999) (lf 1957999))) (node (node (lf 1695903) (lf 12214919222) (lf 1695903) (lf 1695903)) (node (lf 4228243495) (lf 7896026213243641315372) (lf 4228243495) (lf 4228243495)) (node (lf 16040714439) (lf 15301853284) (lf 16040714439) (lf 16040714439)) (node (lf 8523817079) (lf 828753600296828940) (lf 8523817079) (lf 8523817079))) (node (node (lf 118207768879251) (lf 126458870685798) (lf 118207768879251) (lf 118207768879251)) (node (lf 101716973625493) (lf 8633941016587685855284) (lf 101716973625493) (lf 101716973625493)) (node (lf 8120901705) (lf 1080992561886003306) (lf 8120901705) (lf 8120901705)) (node (lf 3293453) (lf 936839987327189024) (lf 3293453) (lf 3293453))) (node (node (lf 12819095703) (lf 8633941001194523066392) (lf 12819095703) (lf 12819095703)) (node (lf 69823350956079) (lf 8412679167994082541622) (lf 69823350956079) (lf 69823350956079)) (node (lf 1892455) (lf 134701583630378) (lf 1892455) (lf 1892455)) (node (lf 3473729) (lf 936845485422542896) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 548869) (lf 3359063) (lf 7305793463174249873470) (lf 548869)) (node (lf 15235063971) (lf 136349643374616) (lf 15235063971) (lf 15235063971)) (node (lf 141300197744817) (lf 9150639002936354357302) (lf 141300197744817) (lf 141300197744817)) (node (lf 135805189808295) (lf 1103512763341062206) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 13490069641) (lf 774702707851493400) (lf 13490069641) (lf 13490069641)) (node (lf 1515657) (lf 105563586281536) (lf 1515657) (lf 1515657)) (node (lf 48933703852101) (lf 1117012567778066504) (lf 48933703852101) (lf 48933703852101)) (node (lf 131407411994831) (lf 855758701897170952) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 936845489248239752) (lf 13422878792) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 62126769446929) (lf 8855337969871575646252) (lf 62126769446929) (lf 62126769446929)) (node (lf 1728595) (lf 1035945570495938646) (lf 1728595) (lf 1728595)) (node (lf 206716307161176) (lf 792714904183635988) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 48929945329673) (lf 136347898544135) (lf 48929945329673) (lf 48929945329673)) (node (lf 135802102669479) (lf 1008923976355463220) (lf 135802102669479) (lf 135802102669479)) (node (lf 12913288357382309134366) (lf 1103489670241091596) (lf 12913288357382309134366) (lf 12913288357382309134366)) (node (lf 3178785) (lf 765702102512386084) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1204359) (lf 3359079) (lf 1204359) (lf 1204359)) (node (lf 10773348927598900822020) (lf 8486529178191163850776) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 14161600707) (lf 126456722931776) (lf 14161600707) (lf 14161600707)) (node (lf 2040049) (lf 7231754255613330292744) (lf 2040049) (lf 2040049))) (node (node (lf 95118293082253) (lf 1080947482513244184) (lf 95118293082253) (lf 95118293082253)) (node (lf 26941055131661) (lf 1278078) (lf 26941055131661) (lf 26941055131661)) (node (lf 1486230763019452426) (lf 9150666034429723279432) (lf 1486230763019452426) (lf 1486230763019452426)) (node (lf 17248952559) (lf 6051198665889813790732) (lf 17248952559) (lf 17248952559))) (node (node (lf 1220629) (lf 1835143) (lf 1220629) (lf 1220629)) (node (lf 12953460881) (lf 1053962171115716652) (lf 12953460881) (lf 12953460881)) (node (lf 1531272257321074708) (lf 1080992568060018794) (lf 1531272257321074708) (lf 1531272257321074708)) (node (lf 17248952545) (lf 6494019608349008805910) (lf 17248952545) (lf 17248952545))) (node (node (lf 1270031589404983306) (lf 7895981166252251250712) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 106115288719513) (lf 1026919679543509044) (lf 106115288719513) (lf 106115288719513)) (node (lf 17181712592) (lf 134700241453078) (lf 17181712592) (lf 17181712592)) (node (lf 3195179) (lf 882806693175001126) (lf 3195179) (lf 3195179)))) (node (node (node (lf 4630618117) (lf 3359091) (lf 4630618117) (lf 4630618117)) (node (lf 8412526040113556504708) (lf 11544002604) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1026930679425286276) (lf 8486529200181396406336) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1071986469458690250) (lf 882780298318970888) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 1187979) (lf 1053936877918584843) (lf 1187979) (lf 1187979)) (node (lf 1062946280693907620) (lf 1117021360918298730) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 7449731147) (lf 16644784248) (lf 7449731147) (lf 7449731147)) (node (lf 2007219) (lf 6493929530858903093260) (lf 2007219) (lf 2007219))) (node (node (lf 1237015) (lf 123159664713814) (lf 1237015) (lf 1237015)) (node (lf 12282388643) (lf 7896026217641687826484) (lf 12282388643) (lf 12282388643)) (node (lf 1108007568553951430) (lf 9150621013826612281444) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 3547567) (lf 7305676349792728727578) (lf 3547567) (lf 3547567))) (node (node (lf 2214846487) (lf 8412535036313332006936) (lf 2214846487) (lf 2214846487)) (node (lf 12819259547) (lf 8855337975369133785142) (lf 12819259547) (lf 12819259547)) (node (lf 15772442819) (lf 134702523793446) (lf 15772442819) (lf 15772442819)) (node (lf 3473717) (lf 936849888971980842) (lf 3473717) (lf 3473717)))) (node (node (node (lf 319495) (lf 3383707) (lf 319495) (lf 319495)) (node (lf 8486322024707295297670) (lf 12215091254) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 127008023060679) (lf 15034024008) (lf 127008023060679) (lf 127008023060679)) (node (lf 62129856929839) (lf 765686709349597192) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 1140957193) (lf 1026920777309929483) (lf 1140957193) (lf 1140957193)) (node (lf 11879702695) (lf 8486322023603420708908) (lf 11879702695) (lf 11879702695)) (node (lf 1513254010252492816) (lf 15436071014) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 8523800679) (lf 7453277316283856453644) (lf 8523800679) (lf 8523800679))) (node (node (lf 118209782145171) (lf 1035953265466703879) (lf 118209782145171) (lf 118209782145171)) (node (lf 1098977826827436180) (lf 7896107282434980642868) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 12691900403601495359512) (lf 1103463281693196296) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 3244303) (lf 891809487940616224) (lf 3244303) (lf 3244303))) (node (node (lf 35736342700049) (lf 109961363914776) (lf 35736342700049) (lf 35736342700049)) (node (lf 11732417495893667069982) (lf 123159933534262) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 13208400242012121219110) (lf 1103486374122078256) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3211591) (lf 104465953390654) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 286731) (lf 3162463) (lf 8191246185913173721150) (lf 286731)) (node (lf 12013887651) (lf 8412679151501408124952) (lf 12013887651) (lf 12013887651)) (node (lf 140750441922736) (lf 109964048269376) (lf 140750441922736) (lf 140750441922736)) (node (lf 15504023753) (lf 134703328460868) (lf 15504023753) (lf 15504023753))) (node (node (lf 221195) (lf 864774700399067160) (lf 221195) (lf 221195)) (node (lf 90068884478223274941366282) (lf 1035937875927810120) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 12101460473106039095364) (lf 1117015866312949832) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 8855513644349823500462) (lf 8781532959386884407304) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1812127763) (lf 119860189790219) (lf 1812127763) (lf 1812127763)) (node (lf 11879702701) (lf 14631141420) (lf 11879702701) (lf 11879702701)) (node (lf 14698602707) (lf 1080981566769725526) (lf 14698602707) (lf 14698602707)) (node (lf 2105589) (lf 891794095985967124) (lf 2105589) (lf 2105589))) (node (node (lf 10330573015638421454856) (lf 864776900563173400) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 135802505322663) (lf 123159933517876) (lf 135802505322663) (lf 135802505322663)) (node (lf 123710025162959) (lf 1103473178103300116) (lf 123710025162959) (lf 123710025162959)) (node (lf 3326241) (lf 101166076330020) (lf 3326241) (lf 3326241)))) (node (node (node (lf 1597579) (lf 3359083) (lf 1597579) (lf 1597579)) (node (lf 99517413499043) (lf 1026904286380720152) (lf 99517413499043) (lf 99517413499043)) (node (lf 8338874188302428700867) (lf 12885934144) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1925227) (lf 666607513789169672) (lf 1925227) (lf 1925227))) (node (node (lf 774698310208405636) (lf 105563586388032) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1351106279510458380) (lf 1080981568782991446) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 129207314768067) (lf 15034138710) (lf 129207314768067) (lf 129207314768067)) (node (lf 16175177937) (lf 828743704692031500) (lf 16175177937) (lf 16175177937))) (node (node (lf 86321931657363) (lf 15301640203) (lf 86321931657363) (lf 86321931657363)) (node (lf 8855301943827497320592) (lf 123156846067756) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 48934106488855) (lf 1053967672163516516) (lf 48934106488855) (lf 48934106488855)) (node (lf 3162371) (lf 891813891356016662) (lf 3162371) (lf 3162371))) (node (node (lf 120407060603027) (lf 8855211858086892765208) (lf 120407060603027) (lf 120407060603027)) (node (lf 136901614297241) (lf 1080962875072053300) (lf 136901614297241) (lf 136901614297241)) (node (lf 6778806339) (lf 134702925594656) (lf 6778806339) (lf 6778806339)) (node (lf 3375405) (lf 101166210547750) (lf 3375405) (lf 3375405)))) (node (node (node (lf 10000343173) (lf 3252619) (lf 10000343173) (lf 10000343173)) (node (lf 10846928735012479320070) (lf 1116987276057837612) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 47834058006599) (lf 1026926276613275712) (lf 47834058006599) (lf 47834058006599)) (node (lf 1071985919098699946) (lf 6125057697579801018376) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 1695889) (lf 12080701492) (lf 1695889) (lf 1695889)) (node (lf 1433647) (lf 136349911859320) (lf 1433647) (lf 1433647)) (node (lf 14027448523) (lf 15705309290) (lf 14027448523) (lf 14027448523)) (node (lf 1859795) (lf 765688905285763084) (lf 1859795) (lf 1859795))) (node (node (lf 47832447000599) (lf 125358956437604) (lf 47832447000599) (lf 47832447000599)) (node (lf 1482805) (lf 8855256909476329340980) (lf 1482805) (lf 1482805)) (node (lf 1108007568553853078) (lf 1053967665586847844) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 3227913) (lf 747687700647411744) (lf 3227913) (lf 3227913))) (node (node (lf 4228112411) (lf 819738703521300504) (lf 4228112411) (lf 4228112411)) (node (lf 12752142490) (lf 14631223350) (lf 12752142490) (lf 12752142490)) (node (lf 195719848542276) (lf 1103492970520854566) (lf 195719848542276) (lf 195719848542276)) (node (lf 3424567) (lf 909820589123387434) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1368199) (lf 3506559) (lf 1368199) (lf 1368199)) (node (lf 1450151) (lf 1035927980323160118) (lf 1450151) (lf 1450151)) (node (lf 7896134315035445444742) (lf 131954818023496) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 69826572574767) (lf 792708307113869320) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 2214731785) (lf 900825483422728203) (lf 2214731785) (lf 2214731785)) (node (lf 12819226795) (lf 7379562415175108132908) (lf 12819226795) (lf 12819226795)) (node (lf 123709085573321) (lf 136355548954736) (lf 123709085573321) (lf 123709085573321)) (node (lf 7986798647) (lf 101164465717260) (lf 7986798647) (lf 7986798647))) (node (node (lf 7896026202252887867526) (lf 1080989262411497483) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 34638307581975) (lf 8486403092794760036404) (lf 34638307581975) (lf 34638307581975)) (node (lf 120410684874907) (lf 1103473177297993736) (lf 120410684874907) (lf 120410684874907)) (node (lf 3162391) (lf 114361557975072) (lf 3162391) (lf 3162391))) (node (node (lf 1297071879269629968) (lf 8486403077401597247512) (lf 1297071879269629968) (lf 1297071879269629968)) (node (lf 12953575583) (lf 1117012566570106934) (lf 12953575583) (lf 12953575583)) (node (lf 15504007335) (lf 1103512762401538096) (lf 15504007335) (lf 15504007335)) (node (lf 3342663) (lf 107764488273988) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 548899) (lf 3342687) (lf 936856480538820676) (lf 548899)) (node (lf 29140078338083) (lf 9150548914451132366872) (lf 29140078338083) (lf 29140078338083)) (node (lf 5033730115) (lf 8633977051981774651456) (lf 5033730115) (lf 5033730115)) (node (lf 1974503) (lf 1103512763877933126) (lf 1974503) (lf 1974503))) (node (node (lf 1269899) (lf 963853892201398296) (lf 1269899) (lf 1269899)) (node (lf 11611234467) (lf 14362574934) (lf 11611234467) (lf 11611234467)) (node (lf 14027399367) (lf 9150611991234194735176) (lf 14027399367) (lf 14027399367)) (node (lf 1974385) (lf 909801897425715208) (lf 1974385) (lf 1974385))) (node (node (lf 12013707411) (lf 1053952273028038728) (lf 12013707411) (lf 12013707411)) (node (lf 16174686383) (lf 136350985551916) (lf 16174686383) (lf 16174686383)) (node (lf 14698569875) (lf 136354476015736) (lf 14698569875) (lf 14698569875)) (node (lf 69826438225983) (lf 82469277925398) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 101715094462601) (lf 123155772538904) (lf 101715094462601) (lf 101715094462601)) (node (lf 9076653869361651925142) (lf 1080983769416859700) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1008928926708908190) (lf 1103489670777962516) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3309861) (lf 891802892078989348) (lf 3309861) (lf 3309861)))) (node (node (node (lf 7158066364012550996100) (lf 3285391) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15369347237) (lf 1035911485635477528) (lf 15369347237) (lf 15369347237)) (node (lf 6778560579) (lf 9150548936441364922432) (lf 6778560579) (lf 6778560579)) (node (lf 1630363545428901930) (lf 6493929528659879837704) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 647185) (lf 126454307315814) (lf 647185) (lf 647185)) (node (lf 97318390292621) (lf 1035953269090599012) (lf 97318390292621) (lf 97318390292621)) (node (lf 8634058124478159274122) (lf 131955757547606) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 974947) (lf 7453151215494289850380) (lf 974947) (lf 974947))) (node (node (lf 99516339658901) (lf 16107044871) (lf 99516339658901) (lf 99516339658901)) (node (lf 3557187603) (lf 9150620983040286703660) (lf 3557187603) (lf 3557187603)) (node (lf 103367511405016791359471638) (lf 126458870612070) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3260675) (lf 882787996242837526) (lf 3260675) (lf 3260675))) (node (node (lf 8043492070650799079562) (lf 7379508360984463310872) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12416622745) (lf 8412580088802280210486) (lf 12416622745) (lf 12416622745)) (node (lf 7181459491) (lf 134702523777060) (lf 7181459491) (lf 7181459491)) (node (lf 3178801) (lf 7674728331454972461094) (lf 3178801) (lf 3178801)))) (node (node (node (lf 11074117765) (lf 3449251) (lf 11074117765) (lf 11074117765)) (node (lf 88859811120685952352403462) (lf 12080873524) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 56630687948871) (lf 8855491103254022799424) (lf 56630687948871) (lf 56630687948871)) (node (lf 16175177957) (lf 738665111585325064) (lf 16175177957) (lf 16175177957))) (node (node (lf 1302663) (lf 1080962874132037643) (lf 1302663) (lf 1302663)) (node (lf 7449485359) (lf 8412526040109193527340) (lf 7449485359) (lf 7449485359)) (node (lf 13893198023) (lf 126459138850916) (lf 13893198023) (lf 13893198023)) (node (lf 2040053) (lf 909804095509102604) (lf 2040053) (lf 2040053))) (node (node (lf 84023517546404981246148614) (lf 14630871166) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1387137825643986964) (lf 7896071253637961613364) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 5973401625) (lf 9150639029324633423974) (lf 5973401625) (lf 5973401625)) (node (lf 3178765) (lf 90165859352608) (lf 3178765) (lf 3178765))) (node (node (lf 6375858207) (lf 981890282084106264) (lf 6375858207) (lf 6375858207)) (node (lf 1564735) (lf 128655075131446) (lf 1564735) (lf 1564735)) (node (lf 15906676933) (lf 134702523826218) (lf 15906676933) (lf 15906676933)) (node (lf 3350935) (lf 882802289893998640) (lf 3350935) (lf 3350935)))) (node (node (node (lf 79791760533807327459983364) (lf 109960223064075) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 12416589989) (lf 100066028142646) (lf 12416589989) (lf 12416589989)) (node (lf 8486466157489704943750) (lf 8412679177889687191624) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 69826438324303) (lf 909828288926007304) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 5436088337) (lf 1035933474257108999) (lf 5436088337) (lf 5436088337)) (node (lf 16040583343) (lf 8855301941074556616748) (lf 16040583343) (lf 16040583343)) (node (lf 132505178546321) (lf 1117012568717590614) (lf 132505178546321) (lf 132505178546321)) (node (lf 16712130743) (lf 828744804740546580) (lf 16712130743) (lf 16712130743))) (node (node (lf 18143619768341) (lf 1080990361923141639) (lf 18143619768341) (lf 18143619768341)) (node (lf 11437512780695877238806) (lf 14631206964) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 120410617757850) (lf 1103489669972656136) (lf 120410617757850) (lf 120410617757850)) (node (lf 3293463) (lf 107758045659168) (lf 3293463) (lf 3293463))) (node (node (lf 2617548835) (lf 900803496814116888) (lf 2617548835) (lf 2617548835)) (node (lf 864796144030826654) (lf 8486529194683838267446) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 16577781959) (lf 134703731900490) (lf 16577781959) (lf 16577781959)) (node (lf 3244363) (lf 999907981276201030) (lf 3244363) (lf 3244363)))))) (node (node (node (node (node (lf 90117) (lf 3342673) (lf 122058139484248) (lf 90117)) (node (lf 3422904355) (lf 126454038577176) (lf 3422904355) (lf 3422904355)) (node (lf 175926222913568) (lf 8855473083357955145782) (lf 175926222913568) (lf 175926222913568)) (node (lf 135805726941383) (lf 1103490773108179006) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 110511187370117) (lf 136348502523915) (lf 110511187370117) (lf 110511187370117)) (node (lf 12416589961) (lf 1026926278626541632) (lf 12416589961) (lf 12416589961)) (node (lf 48933703852103) (lf 1026940575230492744) (lf 48933703852103) (lf 48933703852103)) (node (lf 132507192090855) (lf 7231979435594699227144) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 11879456905) (lf 1116998268757737483) (lf 11879456905) (lf 11879456905)) (node (lf 35737416605713) (lf 1008916279237083180) (lf 35737416605713) (lf 35737416605713)) (node (lf 1080987069898670224) (lf 8855464093750886432854) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 2039929) (lf 828753600833699860) (lf 2039929) (lf 2039929))) (node (node (lf 48929945346057) (lf 128651317035019) (lf 48929945346057) (lf 48929945346057)) (node (lf 105015777091735) (lf 131953475846196) (lf 105015777091735) (lf 105015777091735)) (node (lf 1576312102153994270) (lf 1103503963624030216) (lf 1576312102153994270) (lf 1576312102153994270)) (node (lf 3244315) (lf 7231871364596804927524) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1335429) (lf 3457381) (lf 999913472794493008) (lf 1335429)) (node (lf 10773132750418740527108) (lf 1053965468308422680) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 14161584323) (lf 14631305280) (lf 14161584323) (lf 14161584323)) (node (lf 2040037) (lf 5460866824533992112136) (lf 2040037) (lf 2040037))) (node (node (lf 1206973497100812292) (lf 1035911486239457304) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 8633859947400709554314) (lf 15704752234) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14027399305) (lf 8855491107652069310536) (lf 14027399305) (lf 14027399305)) (node (lf 16175194349) (lf 5534689831825006821388) (lf 16175194349) (lf 16175194349))) (node (node (lf 12013756563) (lf 1785863) (lf 12013756563) (lf 12013756563)) (node (lf 106114751766673) (lf 123159933452332) (lf 106114751766673) (lf 106114751766673)) (node (lf 729109) (lf 125358956331108) (lf 729109) (lf 729109)) (node (lf 17249018097) (lf 6272640665065582018582) (lf 17249018097) (lf 17249018097))) (node (node (lf 101165338624136) (lf 1116978479696379928) (lf 101165338624136) (lf 101165338624136)) (node (lf 12416639157) (lf 123157382938676) (lf 12416639157) (lf 12416639157)) (node (lf 15101313232) (lf 1103486372377247766) (lf 15101313232) (lf 15101313232)) (node (lf 3309863) (lf 828759099599880230) (lf 3309863) (lf 3309863)))) (node (node (node (lf 4630585349) (lf 3441009) (lf 4630585349) (lf 4630585349)) (node (lf 125906229502117) (lf 810742501396086828) (lf 125906229502117) (lf 125906229502117)) (node (lf 125357748953282) (lf 1080983770222166080) (lf 125357748953282) (lf 125357748953282)) (node (lf 131407411962027) (lf 675614716802023432) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 647199) (lf 119858310512647) (lf 647199) (lf 647199)) (node (lf 130304007577741) (lf 1080990364876013670) (lf 130304007577741) (lf 130304007577741)) (node (lf 7449747535) (lf 15436824678) (lf 7449747535) (lf 7449747535)) (node (lf 2023669) (lf 6051207673089068548108) (lf 2023669) (lf 2023669))) (node (node (lf 810731505810817156) (lf 1032199) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 12148170915) (lf 1116987274044571692) (lf 12148170915) (lf 12148170915)) (node (lf 122609976533143) (lf 136354475262072) (lf 122609976533143) (lf 122609976533143)) (node (lf 3449251) (lf 999881586957287446) (lf 3449251) (lf 3449251))) (node (node (lf 10537304204) (lf 810731504266543128) (lf 10537304204) (lf 10537304204)) (node (lf 16711622809) (lf 109963377180726) (lf 16711622809) (lf 16711622809)) (node (lf 15772475619) (lf 1103503965503078436) (lf 15772475619) (lf 15772475619)) (node (lf 3375413) (lf 936839987864404006) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1105927) (lf 3219847) (lf 1105927) (lf 1105927)) (node (lf 15503581351) (lf 1116991674104348724) (lf 15503581351) (lf 15503581351)) (node (lf 98531217821735768159698950) (lf 1116998269160849472) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 62129856929895) (lf 747672310840082440) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1695919) (lf 12214255627) (lf 1695919) (lf 1695919)) (node (lf 7449468967) (lf 981884785868062764) (lf 7449468967) (lf 7449468967)) (node (lf 16040845519) (lf 128658296356966) (lf 16040845519) (lf 16040845519)) (node (lf 8121147495) (lf 7453250294686092181516) (lf 8121147495) (lf 8121147495))) (node (node (lf 100615985504407) (lf 128657893703691) (lf 100615985504407) (lf 100615985504407)) (node (lf 1098979476296319140) (lf 8855301945472603127860) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 5973286937) (lf 1117021358905032810) (lf 5973286937) (lf 5973286937)) (node (lf 3326221) (lf 91265370996768) (lf 3326221) (lf 3326221))) (node (node (lf 14966579351) (lf 8855301930079440338968) (lf 14966579351) (lf 14966579351)) (node (lf 69823350956063) (lf 8486466144289054965814) (lf 69823350956063) (lf 69823350956063)) (node (lf 61029808365607) (lf 1103503965905731626) (lf 61029808365607) (lf 61029808365607)) (node (lf 3522881) (lf 999895880608448560) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 286727) (lf 3424599) (lf 882809986475393086) (lf 286727)) (node (lf 11476983971) (lf 10201579544) (lf 11476983971) (lf 11476983971)) (node (lf 106115624272048) (lf 9150666024534118629430) (lf 106115624272048) (lf 106115624272048)) (node (lf 9076870067985174806694) (lf 1103490773510832196) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 13490135177) (lf 810731504870522904) (lf 13490135177) (lf 13490135177)) (node (lf 828759099600830600) (lf 13423050824) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 44535120437257) (lf 119860190232648) (lf 44535120437257) (lf 44535120437257)) (node (lf 131407411994799) (lf 7305793433487435923464) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 1204243) (lf 13422362635) (lf 1204243) (lf 1204243)) (node (lf 11215908654132681342992) (lf 9150485875051465343020) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 712787) (lf 8855491115348650704982) (lf 712787) (lf 712787)) (node (lf 25233924184) (lf 882806691967041556) (lf 25233924184) (lf 25233924184))) (node (node (lf 48930482233353) (lf 136348502573176) (lf 48930482233353) (lf 48930482233353)) (node (lf 135802102669463) (lf 8412679166894570913844) (lf 135802102669463) (lf 135802102669463)) (node (lf 123710025195735) (lf 134699570364428) (lf 123710025195735) (lf 123710025195735)) (node (lf 3211553) (lf 7231916400593078714404) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1597575) (lf 3408231) (lf 1597575) (lf 1597575)) (node (lf 11611185315) (lf 8634103130781108699160) (lf 11611185315) (lf 11611185315)) (node (lf 15235342531) (lf 128655746220096) (lf 15235342531) (lf 15235342531)) (node (lf 1974473) (lf 7305541231908302716936) (lf 1974473) (lf 1974473))) (node (node (lf 95118293049477) (lf 1116976279532273688) (lf 95118293049477) (lf 95118293049477)) (node (lf 24741897609229) (lf 1026938373254447190) (lf 24741897609229) (lf 24741897609229)) (node (lf 12175328513094792527882) (lf 1080973870188331080) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16175194321) (lf 6124985642184786214924) (lf 16175194321) (lf 16175194321))) (node (node (lf 3556941843) (lf 1835019) (lf 3556941843) (lf 3556941843)) (node (lf 16174817457) (lf 1080983768879988780) (lf 16174817457) (lf 16174817457)) (node (lf 1761367) (lf 1117024663613931632) (lf 1761367) (lf 1761367)) (node (lf 17248952513) (lf 828759098526138390) (lf 17248952513) (lf 17248952513))) (node (node (lf 10671595675) (lf 8412490000317058220056) (lf 10671595675) (lf 10671595675)) (node (lf 136902151184567) (lf 8855473082258443518004) (lf 136902151184567) (lf 136902151184567)) (node (lf 1859683) (lf 134701314785312) (lf 1859683) (lf 1859683)) (node (lf 3244331) (lf 891813892429758502) (lf 3244331) (lf 3244331)))) (node (node (node (lf 2483200005) (lf 3391859) (lf 2483200005) (lf 2483200005)) (node (lf 1368103) (lf 1026915283510263852) (lf 1368103) (lf 1368103)) (node (lf 125357547602052) (lf 8634103152771341254720) (lf 125357547602052) (lf 125357547602052)) (node (lf 1071986469458690218) (lf 891787497707929608) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 1187975) (lf 1116987274916986924) (lf 1187975) (lf 1187975)) (node (lf 1062946280693907596) (lf 128653330464874) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 6375989319) (lf 1785982) (lf 6375989319) (lf 6375989319)) (node (lf 2023651) (lf 675616915825278988) (lf 2023651) (lf 2023651))) (node (node (lf 47830433718291) (lf 1026938372113596502) (lf 47830433718291) (lf 47830433718291)) (node (lf 12282388627) (lf 981884786404933684) (lf 12282388627) (lf 12282388627)) (node (lf 999917328870719638) (lf 1035953267077333092) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3383707) (lf 7453250302382673575962) (lf 3383707) (lf 3383707))) (node (node (lf 4228128799) (lf 8633895965198249279512) (lf 4228128799) (lf 4228128799)) (node (lf 12819194011) (lf 9150485880549023481910) (lf 12819194011) (lf 12819194011)) (node (lf 15772442787) (lf 1103486373450989606) (lf 15772442787) (lf 15772442787)) (node (lf 3522869) (lf 101166478983210) (lf 3522869) (lf 3522869)))) (node (node (node (lf 581639) (lf 3408255) (lf 581639) (lf 581639)) (node (lf 12416508069) (lf 119858982518838) (lf 12416508069) (lf 12416508069)) (node (lf 118211393151171) (lf 125357748158536) (lf 118211393151171) (lf 118211393151171)) (node (lf 69826572574823) (lf 7231916385199915925512) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 2214731789) (lf 1035927978913873974) (lf 2214731789) (lf 2214731789)) (node (lf 12819243183) (lf 8855256905078282829868) (lf 12819243183) (lf 12819243183)) (node (lf 12396716465226540187664) (lf 131957099724906) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 8523800663) (lf 792710506137124876) (lf 8523800663) (lf 8523800663))) (node (node (lf 118209782210711) (lf 1035953267681312868) (lf 118209782210711) (lf 118209782210711)) (node (lf 1098979476296204436) (lf 981894682009731124) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 122610245066955) (lf 1103464381204840456) (lf 122610245066955) (lf 122610245066955)) (node (lf 3260687) (lf 96762929217568) (lf 3260687) (lf 3260687))) (node (node (lf 10625612834976808763408) (lf 7896107267041817853976) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 11732696719070564040734) (lf 1026940574022533174) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 13208400238163494748198) (lf 1103489672657010736) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3227975) (lf 999903583229689918) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 548875) (lf 3244383) (lf 936853182003937342) (lf 548875)) (node (lf 15235113123) (lf 8486466127796380549144) (lf 15235113123) (lf 15235113123)) (node (lf 140750441873584) (lf 7896107289032050409536) (lf 140750441873584) (lf 140750441873584)) (node (lf 1892581) (lf 1103512763743715396) (lf 1892581) (lf 1892581))) (node (node (lf 352267) (lf 900803497418096664) (lf 352267) (lf 352267)) (node (lf 10994736873683535806474) (lf 1053952274437324872) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 114912455614661) (lf 123158725115976) (lf 114912455614661) (lf 114912455614661)) (node (lf 1080995317913600174) (lf 7674737322161552801800) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 5570224147) (lf 123158724673543) (lf 5570224147) (lf 5570224147)) (node (lf 106114751783085) (lf 15033794604) (lf 106114751783085) (lf 106114751783085)) (node (lf 14430134467) (lf 1117010363788755030) (lf 14430134467) (lf 14430134467)) (node (lf 2105581) (lf 6272586621870053474326) (lf 2105581) (lf 2105581))) (node (node (lf 10330573015638421438472) (lf 900805697582202904) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 135802505322647) (lf 1026940573888315444) (lf 135802505322647) (lf 135802505322647)) (node (lf 123710025162911) (lf 1103478675661520916) (lf 123710025162911) (lf 123710025162911)) (node (lf 3178789) (lf 855774095059959844) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1335443) (lf 3391851) (lf 1335443) (lf 1335443)) (node (lf 125906229436579) (lf 8634112137980363456536) (lf 125906229436579) (lf 125906229436579)) (node (lf 1613893) (lf 8412679173491640680512) (lf 1613893) (lf 1613893)) (node (lf 61030076604459) (lf 828743704423596040) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 774704907278172292) (lf 109961632866376) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 1351104630041640972) (lf 14631010430) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 981897982089117834) (lf 125358687682646) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 17248952529) (lf 7010429357724455305228) (lf 17248952529) (lf 17248952529))) (node (node (lf 99516071190675) (lf 15436144742) (lf 99516071190675) (lf 99516071190675)) (node (lf 1466419) (lf 8634103141776224976940) (lf 1466419) (lf 1466419)) (node (lf 52232641470487) (lf 1080989269927788644) (lf 52232641470487) (lf 52232641470487)) (node (lf 3187075) (lf 936849887629803542) (lf 3187075) (lf 3187075))) (node (node (lf 14698127515) (lf 9150359763266782461976) (lf 14698127515) (lf 14698127515)) (node (lf 12953526453) (lf 7379562420672666271798) (lf 12953526453) (lf 12953526453)) (node (lf 7181492323) (lf 134703328296992) (lf 7181492323) (lf 7181492323)) (node (lf 3391789) (lf 999900283486847014) (lf 3391789) (lf 3391789)))) (node (node (node (lf 11074084997) (lf 3375481) (lf 11074084997) (lf 11074084997)) (node (lf 10847144907794593103878) (lf 94568470003756) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 56630151028807) (lf 8855473088855513284672) (lf 56630151028807) (lf 56630151028807)) (node (lf 16175177963) (lf 6272631650169745866760) (lf 16175177963) (lf 16175177963))) (node (node (lf 1302667) (lf 12080021515) (lf 1302667) (lf 1302667)) (node (lf 3288719403) (lf 7379508371979579588652) (lf 3288719403) (lf 3288719403)) (node (lf 14027448519) (lf 16107962480) (lf 14027448519) (lf 14027448519)) (node (lf 1859763) (lf 101164465258508) (lf 1859763) (lf 1859763))) (node (node (lf 47832447049751) (lf 131956025982983) (lf 47832447049751) (lf 47832447049751)) (node (lf 29140480991253) (lf 819754096684089396) (lf 29140480991253) (lf 29140480991253)) (node (lf 9076798001593970114710) (lf 9150666049822886068324) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3260681) (lf 765702099425329184) (lf 3260681) (lf 3260681))) (node (node (lf 6375596059) (lf 7379562404179991855128) (lf 6375596059) (lf 6375596059)) (node (lf 12752076954) (lf 15033876534) (lf 12752076954) (lf 12752076954)) (node (lf 195719848542244) (lf 134701315194918) (lf 195719848542244) (lf 195719848542244)) (node (lf 3473719) (lf 891813893100847152) (lf 3473719) (lf 3473719)))) (node (node (node (lf 1630343) (lf 3539327) (lf 1630343) (lf 1630343)) (node (lf 12416508041) (lf 1053942378832674870) (lf 12416508041) (lf 12416508041)) (node (lf 8486430125394151096454) (lf 136352864600136) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 69826438324327) (lf 855785093397463048) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 3288473609) (lf 12886007872) (lf 3288473609) (lf 3288473609)) (node (lf 16040452267) (lf 105564659515436) (lf 16040452267) (lf 16040452267)) (node (lf 132506252353743) (lf 16107159664) (lf 132506252353743) (lf 132506252353743)) (node (lf 7986667575) (lf 7453340366678639755276) (lf 7986667575) (lf 7986667575))) (node (node (lf 7896026205551489900678) (lf 1117018061242564708) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 11437260579116744491030) (lf 8855337974269622157364) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 122060489244874) (lf 1103478674856214536) (lf 122060489244874) (lf 122060489244874)) (node (lf 3211543) (lf 12348751904) (lf 3211543) (lf 3211543))) (node (node (lf 10625612834976808763408) (lf 8633977029991542095896) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 106115691372703) (lf 119858982273078) (lf 106115691372703) (lf 106115691372703)) (node (lf 16577847527) (lf 134702926594110) (lf 16577847527) (lf 16577847527)) (node (lf 3408201) (lf 1071964475802632260) (lf 3408201) (lf 3408201))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3514795) (lf 999906875724726340) (lf 77978150488493595035746308)) (node (lf 55528894275619) (lf 963853891597418520) (lf 55528894275619) (lf 55528894275619)) (node (lf 5570601027) (lf 8855337980866691924032) (lf 5570601027) (lf 5570601027)) (node (lf 2040039) (lf 134703731114058) (lf 2040039) (lf 2040039))) (node (node (lf 1400971) (lf 119856969080856) (lf 1400971) (lf 1400971)) (node (lf 129204227498147) (lf 1786012) (lf 129204227498147) (lf 129204227498147)) (node (lf 114912455614601) (lf 1026930674659786824) (lf 114912455614601) (lf 114912455614601)) (node (lf 62129856716849) (lf 936823495189987336) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 14161191059) (lf 1080973870792310856) (lf 14161191059) (lf 14161191059)) (node (lf 132504104607919) (lf 11543756844) (lf 132504104607919) (lf 132504104607919)) (node (lf 5973368901) (lf 15034171518) (lf 5973368901) (lf 5973368901)) (node (lf 1720444884563640414) (lf 6125057705276382412822) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 828746454143238280) (lf 1026906487148806168) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 9076626847213796245654) (lf 119858848055348) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1008928926440472734) (lf 134700107235348) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3162407) (lf 936838888352776228) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1089541) (lf 3309935) (lf 1089541) (lf 1089541)) (node (lf 12148056197) (lf 9150638986443679940632) (lf 12148056197) (lf 12148056197)) (node (lf 6778593349) (lf 963875881829974080) (lf 6778593349) (lf 6778593349)) (node (lf 1630361895557480490) (lf 828744803935240200) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 253963) (lf 128653330300939) (lf 253963) (lf 253963)) (node (lf 130304007577771) (lf 1053967667600113764) (lf 130304007577771) (lf 130304007577771)) (node (lf 1695823) (lf 136353804124246) (lf 1695823) (lf 1695823)) (node (lf 974899) (lf 7674512144379207122956) (lf 974899) (lf 974899))) (node (node (lf 99516071190661) (lf 16107233392) (lf 99516071190661) (lf 99516071190661)) (node (lf 3691405347) (lf 8855491092258906521644) (lf 3691405347) (lf 3691405347)) (node (lf 122609976631495) (lf 1080992568462671978) (lf 122609976631495) (lf 122609976631495)) (node (lf 3293443) (lf 7674737329858134196246) (lf 3293443) (lf 3293443))) (node (node (lf 86322065875085) (lf 98966247473176) (lf 86322065875085) (lf 86322065875085)) (node (lf 16711622837) (lf 8486367065097252634678) (lf 16711622837) (lf 16711622837)) (node (lf 15504023779) (lf 1103489671851704356) (lf 15504023779) (lf 15504023779)) (node (lf 3211569) (lf 882796792335859750) (lf 3211569) (lf 3211569)))) (node (node (node (lf 13221601413) (lf 3473785) (lf 13221601413) (lf 13221601413)) (node (lf 11745419427) (lf 963869286773473332) (lf 11745419427) (lf 11745419427)) (node (lf 98530627489893313900199942) (lf 9150639008433912496192) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16175177901) (lf 828753600028393480) (lf 16175177901) (lf 16175177901))) (node (node (lf 1433735) (lf 1116991672963498036) (lf 1433735) (lf 1433735)) (node (lf 3154468903) (lf 810742499382820908) (lf 3154468903) (lf 3154468903)) (node (lf 14966972619) (lf 128658162139236) (lf 14966972619) (lf 14966972619)) (node (lf 2007269) (lf 76971719786508) (lf 2007269) (lf 2007269))) (node (node (lf 84023517546408279848181766) (lf 125359358771207) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 169328347742228) (lf 981890283963154484) (lf 169328347742228) (lf 169328347742228)) (node (lf 66526426882121) (lf 9150666050922397696102) (lf 66526426882121) (lf 66526426882121)) (node (lf 3195149) (lf 765703198936973344) (lf 3195149) (lf 3195149))) (node (node (lf 10671579287) (lf 1008911879848329240) (lf 10671579287) (lf 10671579287)) (node (lf 35738356211759) (lf 131953610063926) (lf 35738356211759) (lf 35738356211759)) (node (lf 15906676901) (lf 1103489672254357546) (lf 15906676901) (lf 15906676901)) (node (lf 3375425) (lf 7674737344151785357360) (lf 3375425) (lf 3375425)))) (node (node (node (lf 9740205138888510980100) (lf 1105931) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1450149) (lf 900825489059938368) (lf 1450149) (lf 1450149)) (node (lf 1646665) (lf 8634040106774604464200) (lf 1646665) (lf 1646665)) (node (lf 69826438324271) (lf 936849886690279432) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 5436219409) (lf 1035933476472012864) (lf 5436219409) (lf 5436219409)) (node (lf 1450033) (lf 864785694911365164) (lf 1450033) (lf 1450033)) (node (lf 132506252353681) (lf 119861129756758) (lf 132506252353681) (lf 132506252353681)) (node (lf 16577781975) (lf 675621313871790100) (lf 16577781975) (lf 16577781975))) (node (node (lf 13745439023113) (lf 1080990363466727526) (lf 13745439023113) (lf 13745439023113)) (node (lf 11437512784544503480342) (lf 15033860148) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 999919527894007962) (lf 1103490769484300296) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3326231) (lf 108857557303328) (lf 3326231) (lf 3326231))) (node (node (lf 2885984291) (lf 117657945423896) (lf 2885984291) (lf 2885984291)) (node (lf 1581121) (lf 8634103147273783115830) (lf 1581121) (lf 1581121)) (node (lf 15503777959) (lf 134704134553680) (lf 15503777959) (lf 15503777959)) (node (lf 3342667) (lf 936859785516154954) (lf 3342667) (lf 3342667)))))) (node (node (node (node (node (lf 155653) (lf 3391829) (lf 130854232637528) (lf 155653)) (node (lf 11476967587) (lf 128653061865496) (lf 11476967587) (lf 11476967587)) (node (lf 106115691389105) (lf 9150620988537844842550) (lf 106115691389105) (lf 106115691389105)) (node (lf 135805726941351) (lf 1103492972131467326) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 10268844169) (lf 9060728843) (lf 10268844169) (lf 10268844169)) (node (lf 1515697) (lf 1035933477881299008) (lf 1515697) (lf 1515697)) (node (lf 44535120453641) (lf 1035947774485250120) (lf 44535120453641) (lf 44535120453641)) (node (lf 132507192090831) (lf 7305766411889671651336) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 14026940553) (lf 105562176995392) (lf 14026940553) (lf 14026940553)) (node (lf 62126769446957) (lf 8486403088396713525292) (lf 62126769446957) (lf 62126769446957)) (node (lf 8855446076609906933904) (lf 1026938371241181270) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 206716307161176) (lf 7453250299084138692628) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 18143619751945) (lf 1117024658043895920) (lf 18143619751945) (lf 18143619751945)) (node (lf 135802505339063) (lf 136351522422836) (lf 135802505339063) (lf 135802505339063)) (node (lf 1576329145188204574) (lf 1103512759717183496) (lf 1576329145188204574) (lf 1576329145188204574)) (node (lf 3277083) (lf 747687704002871332) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1597573) (lf 3506533) (lf 1071971067906162768) (lf 1597573)) (node (lf 10773348927599370608674) (lf 1117015863091724312) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 15235326147) (lf 15033958464) (lf 15235326147) (lf 15235326147)) (node (lf 1876169) (lf 630578716770140168) (lf 1876169) (lf 1876169))) (node (node (lf 9887652990688889487364) (lf 1053925882802143239) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1417261) (lf 16107405424) (lf 1417261) (lf 1417261)) (node (lf 936859236700815496) (lf 9150639012831959007304) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 132507192107217) (lf 5682263784414951669772) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 14161240211) (lf 1785867) (lf 14161240211) (lf 14161240211)) (node (lf 132504104607917) (lf 1026940573351444524) (lf 132504104607917) (lf 132504104607917)) (node (lf 5973254165) (lf 1080990369036763238) (lf 5973254165) (lf 5973254165)) (node (lf 17249018081) (lf 828753600967917590) (lf 17249018081) (lf 17249018081))) (node (node (lf 1269787) (lf 85772108546072) (lf 1269787) (lf 1269787)) (node (lf 101717107974297) (lf 8486529193584326639668) (lf 101717107974297) (lf 101717107974297)) (node (lf 17181712606) (lf 1103489670912180246) (lf 17181712606) (lf 17181712606)) (node (lf 3326247) (lf 8191147093527231856678) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1409392645) (lf 3457393) (lf 1409392645) (lf 1409392645)) (node (lf 125905692565637) (lf 819749700650844204) (lf 125905692565637) (lf 125905692565637)) (node (lf 109964384813188) (lf 119859653361728) (lf 109964384813188) (lf 109964384813188)) (node (lf 131407411765419) (lf 765686706262507528) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 647215) (lf 1026915279751708683) (lf 647215) (lf 647215)) (node (lf 130303739076749) (lf 126454307209318) (lf 130303739076749) (lf 130303739076749)) (node (lf 5302214727) (lf 15705260138) (lf 5302214727) (lf 5302214727)) (node (lf 2007267) (lf 6124994649384040972300) (lf 2007267) (lf 2007267))) (node (node (lf 810733704834072708) (lf 1106046) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 12148170899) (lf 7379517383576880857140) (lf 12148170899) (lf 12148170899)) (node (lf 135804653068439) (lf 8634112179761805312100) (lf 135804653068439) (lf 135804653068439)) (node (lf 3482023) (lf 1071939182068957206) (lf 3482023) (lf 3482023))) (node (node (lf 1302559) (lf 7084369463003828371480) (lf 1302559) (lf 1302559)) (node (lf 9150449853405433594008) (lf 8412616117599299239990) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 15504007363) (lf 1103512761596231716) (lf 15504007363) (lf 15504007363)) (node (lf 3391797) (lf 999890383050309670) (lf 3391797) (lf 3391797)))) (node (node (node (lf 73735) (lf 3416479) (lf 73735) (lf 73735)) (node (lf 15503646887) (lf 98966516514868) (lf 15503646887) (lf 15503646887)) (node (lf 118210990497987) (lf 117661166649416) (lf 118210990497987) (lf 118210990497987)) (node (lf 69826572574827) (lf 6494019600652427411464) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 7600842271574581133446) (lf 123157517230134) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 7449600047) (lf 1008906383632285740) (lf 7449600047) (lf 7449600047)) (node (lf 1712209) (lf 131956831289446) (lf 1712209) (lf 1712209)) (node (lf 8121147479) (lf 765688908372852748) (lf 8121147479) (lf 8121147479))) (node (node (lf 118208171548823) (lf 136354475335800) (lf 118208171548823) (lf 118208171548823)) (node (lf 1098979476296319124) (lf 864790092957876276) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 8120901657) (lf 1117024657439916144) (lf 8120901657) (lf 8120901657)) (node (lf 3162383) (lf 792726996127137824) (lf 3162383) (lf 3162383))) (node (node (lf 14966841503) (lf 9150449835259330035736) (lf 14966841503) (lf 14966841503)) (node (lf 69823216672815) (lf 8855401025763917086774) (lf 69823216672815) (lf 69823216672815)) (node (lf 61029808136231) (lf 1103512761998884906) (lf 61029808136231) (lf 61029808136231)) (node (lf 3547567) (lf 891817192172601406) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 548871) (lf 3490135) (lf 7674737351848366751806) (lf 548871)) (node (lf 12013854883) (lf 981902376712192024) (lf 12013854883) (lf 12013854883)) (node (lf 1153027620231119024) (lf 1080963974583681078) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 16175128805) (lf 1103492972534120516) (lf 16175128805) (lf 16175128805))) (node (node (lf 7379382255801213173892) (lf 819738704125280280) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1400875) (lf 963880281889751112) (lf 1400875) (lf 1400875)) (node (lf 48933166948361) (lf 1026943873765376072) (lf 48933166948361) (lf 48933166948361)) (node (lf 1080995317913796814) (lf 7674728314962298044424) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 1543675923) (lf 963880280480464968) (lf 1543675923) (lf 1543675923)) (node (lf 11216124826914795126800) (lf 900814491930394668) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 680003) (lf 9150639020528540401750) (lf 680003) (lf 680003)) (node (lf 16712130745) (lf 936849887495585812) (lf 16712130745) (lf 16712130745))) (node (node (lf 10330573015638421454868) (lf 136347898544139) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 105015642841239) (lf 8855401024664405458996) (lf 105015642841239) (lf 105015642841239)) (node (lf 123710025195727) (lf 134700106776596) (lf 123710025195727) (lf 123710025195727)) (node (lf 3244321) (lf 792723700276658212) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1204363) (lf 3424615) (lf 1204363) (lf 1204363)) (node (lf 12148056227) (lf 8855464059666025971736) (lf 12148056227) (lf 12148056227)) (node (lf 14161633475) (lf 131954281152576) (lf 14161633475) (lf 14161633475)) (node (lf 2040009) (lf 630578720528236552) (lf 2040009) (lf 2040009))) (node (node (lf 6346382602072256233604) (lf 83571944439832) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 26941055082509) (lf 1035945572509204566) (lf 26941055082509) (lf 26941055082509)) (node (lf 129206509461699) (lf 1117002667207360584) (lf 129206509461699) (lf 129206509461699)) (node (lf 16175194289) (lf 6272559594774731063308) (lf 16175194289) (lf 16175194289))) (node (node (lf 3556974613) (lf 15301640199) (lf 3556974613) (lf 3556974613)) (node (lf 16174686353) (lf 119858311184428) (lf 16174686353) (lf 16174686353)) (node (lf 52232775721031) (lf 131956026097776) (lf 52232775721031) (lf 52232775721031)) (node (lf 17248821441) (lf 792716003695263766) (lf 17248821441) (lf 17248821441))) (node (node (lf 120407194837147) (lf 8486276976612030644248) (lf 120407194837147) (lf 120407194837147)) (node (lf 12416639129) (lf 1035926878798266420) (lf 12416639129) (lf 12416639129)) (node (lf 6913040483) (lf 134701985955872) (lf 6913040483) (lf 6913040483)) (node (lf 3260715) (lf 909828290939273254) (lf 3260715) (lf 3260715)))) (node (node (node (lf 4630814725) (lf 3424627) (lf 4630814725) (lf 4630814725)) (node (lf 56628540137507) (lf 1035922482765021228) (lf 56628540137507) (lf 56628540137507)) (node (lf 125357748953220) (lf 8855464081656258527296) (lf 125357748953220) (lf 125357748953220)) (node (lf 1071986469458493610) (lf 936823494652723208) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 1302673) (lf 900818890580885556) (lf 1302673) (lf 1302673)) (node (lf 1062944631225090188) (lf 1117024659453182064) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 7449731143) (lf 15302656100) (lf 7449731143) (lf 7449731143)) (node (lf 2023635) (lf 6272586616372495335436) (lf 2023635) (lf 2023635))) (node (node (lf 30238650343447) (lf 1035945571099918422) (lf 30238650343447) (lf 30238650343447)) (node (lf 1466531) (lf 1008906384169156660) (lf 1466531) (lf 1466531)) (node (lf 1108007568553951382) (lf 8855491123045232099428) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3178761) (lf 765696604954247194) (lf 3178761) (lf 3178761))) (node (node (lf 6375612447) (lf 8855256894083166552088) (lf 6375612447) (lf 6375612447)) (node (lf 12013887643) (lf 900819989488533558) (lf 12013887643) (lf 12013887643)) (node (lf 8634112179769926238370) (lf 1103489671985922086) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3359031) (lf 7453367404769078444074) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1122439) (lf 3441023) (lf 1122439) (lf 1122439)) (node (lf 1368229) (lf 123157517402166) (lf 1368229) (lf 1368229)) (node (lf 127008023044291) (lf 126457259802696) (lf 127008023044291) (lf 127008023044291)) (node (lf 62129856897071) (lf 7305703361494888349704) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 3288473613) (lf 1080963973643681803) (lf 3288473613) (lf 3288473613)) (node (lf 16040468655) (lf 9150404810258172526636) (lf 16040468655) (lf 16040468655)) (node (lf 1513271052884099088) (lf 136355146301546) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 8523800631) (lf 855785093665898508) (lf 8523800631) (lf 8523800631))) (node (node (lf 6715326495144419672198) (lf 1053967664244621323) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1499191) (lf 1008916279773954100) (lf 1499191) (lf 1499191)) (node (lf 122610245066907) (lf 134699301470216) (lf 122610245066907) (lf 122610245066907)) (node (lf 3293455) (lf 104465953177632) (lf 3293455) (lf 3293455))) (node (node (lf 1297054836638023696) (lf 1008916277894905880) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 12953575607) (lf 1053962171786805302) (lf 12953575607) (lf 12953575607)) (node (lf 16040911075) (lf 1103490772168654896) (lf 16040911075) (lf 16040911075)) (node (lf 3260743) (lf 891820490707484740) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 286739) (lf 3277151) (lf 7674737355146901635140) (lf 286739)) (node (lf 8338730055520019054755) (lf 8634040080386325397528) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1597507) (lf 981894682815037504) (lf 1597507) (lf 1597507)) (node (lf 16712081639) (lf 1103496271203270726) (lf 16712081639) (lf 16712081639))) (node (node (lf 614411) (lf 10200743943) (lf 614411) (lf 614411)) (node (lf 10994736874783047434250) (lf 1080973872201597000) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 13490512069) (lf 8486529204579442917448) (lf 13490512069) (lf 13490512069)) (node (lf 1080995317645164718) (lf 891787498916200456) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 10134659219) (lf 123158725189704) (lf 10134659219) (lf 10134659219)) (node (lf 132503030849709) (lf 126455380754476) (lf 132503030849709) (lf 132503030849709)) (node (lf 14430134419) (lf 128657894621290) (lf 14430134419) (lf 14430134419)) (node (lf 2007277) (lf 101165136347158) (lf 2007277) (lf 2007277))) (node (node (lf 84122774184073) (lf 10470227992) (lf 84122774184073) (lf 84122774184073)) (node (lf 7010591510958326464662) (lf 1035947773143072820) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 122610245099727) (lf 134702523645972) (lf 122610245099727) (lf 122610245099727)) (node (lf 3195173) (lf 882795692824231972) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1597587) (lf 3441003) (lf 1597587) (lf 1597587)) (node (lf 12148121765) (lf 8855473066865280729112) (lf 12148121765) (lf 12148121765)) (node (lf 4899512387) (lf 8486466149786613104704) (lf 4899512387) (lf 4899512387)) (node (lf 1630363545429098570) (lf 666607517547266056) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 139271) (lf 1277959) (lf 139271) (lf 139271)) (node (lf 1351106279510409228) (lf 125359359230052) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 1053955576127045770) (lf 126458199326806) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16174948529) (lf 7231790286609372577804) (lf 16174948529) (lf 16174948529))) (node (node (lf 99516339626131) (lf 15435874315) (lf 99516339626131) (lf 99516339626131)) (node (lf 3691421747) (lf 9150611975841031946284) (lf 3691421747) (lf 3691421747)) (node (lf 52232641372183) (lf 1053968771675144294) (lf 52232641372183) (lf 52232641372183)) (node (lf 3195139) (lf 101165136805910) (lf 3195139) (lf 3195139))) (node (node (lf 14698143899) (lf 774702707247513624) (lf 14698143899) (lf 14698143899)) (node (lf 106115288703129) (lf 105565330604086) (lf 106115288703129) (lf 106115288703129)) (node (lf 6913024067) (lf 16442392608) (lf 6913024067) (lf 6913024067)) (node (lf 3440941) (lf 1071957877524906022) (lf 3440941) (lf 3440941)))) (node (node (node (lf 13221568645) (lf 3408249) (lf 13221568645) (lf 13221568645)) (node (lf 10847144912192639614982) (lf 864790094971142196) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 56630687899719) (lf 9150620994035402981440) (lf 56630687899719) (lf 56630687899719)) (node (lf 15906726117) (lf 6493992579054663139336) (lf 15906726117) (lf 15906726117))) (node (node (lf 1433739) (lf 119858848161844) (lf 1433739) (lf 1433739)) (node (lf 3288719399) (lf 98967589650476) (lf 3288719399) (lf 3288719399)) (node (lf 14966989007) (lf 16644833400) (lf 14966989007) (lf 14966989007)) (node (lf 1728691) (lf 882782497342226444) (lf 1728691) (lf 1728691))) (node (node (lf 84022336846697872777953286) (lf 14630838398) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 169328347856932) (lf 7379562419573154644020) (lf 169328347856932) (lf 169328347856932)) (node (lf 5973401673) (lf 1080989263351119972) (lf 5973401673) (lf 5973401673)) (node (lf 3293449) (lf 792723697592205344) (lf 3293449) (lf 3293449))) (node (node (lf 4228112407) (lf 105563317338136) (lf 4228112407) (lf 4228112407)) (node (lf 11946770586) (lf 125356540198966) (lf 11946770586) (lf 11946770586)) (node (lf 1603336999258325028) (lf 1103503965637296166) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3522871) (lf 936849889374634032) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1122313) (lf 83571943604235) (lf 1122313) (lf 1122313)) (node (lf 1515687) (lf 1080963976596946998) (lf 1515687) (lf 1515687)) (node (lf 8486466154191170060422) (lf 13422805064) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 61030076833871) (lf 882806691161735176) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 5435957257) (lf 12885426187) (lf 5435957257) (lf 5435957257)) (node (lf 12819226791) (lf 981890283426283564) (lf 12819226791) (lf 12819226791)) (node (lf 132506252353737) (lf 16644030584) (lf 132506252353737) (lf 132506252353737)) (node (lf 16712130791) (lf 882782498684698636) (lf 16712130791) (lf 16712130791))) (node (node (lf 7896026205551422750854) (lf 125352782102539) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 11437512784544503578662) (lf 900818889976905780) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 122060489244826) (lf 134702523547656) (lf 122060489244826) (lf 122060489244826)) (node (lf 3227927) (lf 130854232637472) (lf 3227927) (lf 3227927))) (node (node (lf 1297071879269580816) (lf 8855337958876459368472) (lf 1297071879269580816) (lf 1297071879269580816)) (node (lf 12819292335) (lf 1026943872557416502) (lf 12819292335) (lf 12819292335)) (node (lf 16040911047) (lf 134703329247300) (lf 16040911047) (lf 16040911047)) (node (lf 3162443) (lf 936857586492899398) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 1106053) (lf 3375461) (lf 1071964470836396100) (lf 1106053)) (node (lf 29140078338053) (lf 123159933288472) (lf 29140078338053) (lf 29140078338053)) (node (lf 5033746499) (lf 9150485886046581620800) (lf 5033746499) (lf 5033746499)) (node (lf 1892553) (lf 134704133767248) (lf 1892553) (lf 1892553))) (node (node (lf 1663115) (lf 123155503964184) (lf 1663115) (lf 1663115)) (node (lf 15772000427) (lf 1835164) (lf 15772000427) (lf 15772000427)) (node (lf 13490512009) (lf 8634112164368642523208) (lf 13490512009) (lf 13490512009)) (node (lf 202317723713616) (lf 8191291192222633558024) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 10403111059) (lf 1117002667811340360) (lf 10403111059) (lf 10403111059)) (node (lf 12953460909) (lf 981902378054369324) (lf 12953460909) (lf 12953460909)) (node (lf 680005) (lf 1035953273251348580) (lf 680005) (lf 680005)) (node (lf 1720444884563640382) (lf 6272631657866327261206) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 84122707067016) (lf 1035913686403563544) (lf 84122707067016) (lf 84122707067016)) (node (lf 9076653869361651826838) (lf 1026943872423198772) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1004422578034032798) (lf 134700240994326) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3211559) (lf 999889283538681892) (lf 3211559) (lf 3211559)))) (node (node (node (lf 872488965) (lf 3342703) (lf 872488965) (lf 872488965)) (node (lf 15369412773) (lf 1053925884144992280) (lf 15369412773) (lf 15369412773)) (node (lf 6778560517) (lf 1026940574693621824) (lf 6778560517) (lf 6778560517)) (node (lf 131407546245347) (lf 7231799291609604079624) (lf 131407546245347) (lf 131407546245347))) (node (node (lf 385035) (lf 131951865454704) (lf 385035) (lf 385035)) (node (lf 95119232770189) (lf 1080989265364385892) (lf 95119232770189) (lf 95119232770189)) (node (lf 5436465227) (lf 14362329174) (lf 5436465227) (lf 5436465227)) (node (lf 811059) (lf 666609716570521612) (lf 811059) (lf 811059))) (node (node (lf 99516339626117) (lf 16107044875) (lf 99516339626117) (lf 99516339626117)) (node (lf 3691405331) (lf 1053936879261270060) (lf 3691405331) (lf 3691405331)) (node (lf 122609976631447) (lf 1117021365481701482) (lf 122609976631447) (lf 122609976631447)) (node (lf 3318163) (lf 891795195497594902) (lf 3318163) (lf 3318163))) (node (node (lf 10537353364) (lf 1008905282778464280) (lf 10537353364) (lf 10537353364)) (node (lf 12953526425) (lf 8855301946572114755638) (lf 12953526425) (lf 12953526425)) (node (lf 15772459235) (lf 1103490771363348516) (lf 15772459235) (lf 15772459235)) (node (lf 3244337) (lf 7674737338654227218470) (lf 3244337) (lf 3244337)))) (node (node (node (lf 11074183301) (lf 3506553) (lf 11074183301) (lf 11074183301)) (node (lf 12282290339) (lf 1026919681556774964) (lf 12282290339) (lf 12282290339)) (node (lf 98531217785703672605851654) (lf 1053947874377547840) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15906676909) (lf 7231871349203642138632) (lf 15906676909) (lf 15906676909))) (node (node (lf 1695879) (lf 900819990092513334) (lf 1695879) (lf 1695879)) (node (lf 4228243499) (lf 7379517379178834346028) (lf 4228243499) (lf 4228243499)) (node (lf 16040714443) (lf 131956697071716) (lf 16040714443) (lf 16040714443)) (node (lf 2007221) (lf 738667310608580620) (lf 2007221) (lf 2007221))) (node (node (lf 84023517546408279781031942) (lf 125359359058020) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 101716973740181) (lf 8412580087702768582708) (lf 101716973740181) (lf 101716973740181)) (node (lf 48934106505241) (lf 1117019159881777254) (lf 48934106505241) (lf 48934106505241)) (node (lf 3244301) (lf 101166210138144) (lf 3244301) (lf 3244301))) (node (node (lf 12819095707) (lf 8412580072309605793816) (lf 12819095707) (lf 12819095707)) (node (lf 35738356211743) (lf 136351656640566) (lf 35738356211743) (lf 35738356211743)) (node (lf 15369543845) (lf 1103490771766001706) (lf 15369543845) (lf 15369543845)) (node (lf 3408193) (lf 891809489148756016) (lf 3408193) (lf 3408193)))) (node (node (node (lf 9740205143286557491204) (lf 117656804573195) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 12416491657) (lf 12886179904) (lf 12416491657) (lf 12416491657)) (node (lf 44535120453701) (lf 8855401035659521736776) (lf 44535120453701) (lf 44535120453701)) (node (lf 69826438291535) (lf 101164197281800) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 9731940489) (lf 1080969472745799744) (lf 9731940489) (lf 9731940489)) (node (lf 35737416622125) (lf 109962706092076) (lf 35737416622125) (lf 35737416622125)) (node (lf 1080987069898670280) (lf 1117015867252473942) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 16577781943) (lf 891794094777696276) (lf 16577781943) (lf 16577781943))) (node (node (lf 48929945346069) (lf 1117019160485757030) (lf 48929945346069) (lf 48929945346069)) (node (lf 101717107957927) (lf 125356405981236) (lf 101717107957927) (lf 101717107957927)) (node (lf 1826911) (lf 1103492968507588616) (lf 1826911) (lf 1826911)) (node (lf 3490073) (lf 114355115524128) (lf 3490073) (lf 3490073))) (node (node (lf 3422855203) (lf 14630977560) (lf 3422855203) (lf 3422855203)) (node (lf 35738356162593) (lf 8855464076158700388406) (lf 35738356162593) (lf 35738356162593)) (node (lf 131407143526599) (lf 16443179096) (lf 131407143526599) (lf 131407143526599)) (node (lf 3178833) (lf 114361558040656) (lf 3178833) (lf 3178833)))))) (node (node (node (node (node (lf 286725) (lf 3490133) (lf 1071978769453793374) (lf 286725)) (node (lf 12013838499) (lf 131951596797976) (lf 12013838499) (lf 12013838499)) (node (lf 141300197744825) (lf 1035927978309894198) (lf 141300197744825) (lf 141300197744825)) (node (lf 131407143297191) (lf 134702925807678) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 110511187435657) (lf 85772108619800) (lf 110511187435657) (lf 110511187435657)) (node (lf 1450121) (lf 1053947876390813760) (lf 1450121) (lf 1450121)) (node (lf 48933166964745) (lf 1080983770759037000) (lf 48933166964745) (lf 48933166964745)) (node (lf 132507192090799) (lf 7674701293364533772296) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 14027202705) (lf 13422362631) (lf 14027202705) (lf 14027202705)) (node (lf 62125695672337) (lf 8633977040986658373676) (lf 62125695672337) (lf 62125695672337)) (node (lf 1080987069898621072) (lf 9150621006130030886998) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 25233924214) (lf 828759098391920660) (lf 25233924214) (lf 25233924214))) (node (node (lf 48930482233365) (lf 131950456062064) (lf 48930482233365) (lf 48930482233365)) (node (lf 101717107859607) (lf 12080627764) (lf 101717107859607) (lf 101717107859607)) (node (lf 12913288357382309134366) (lf 1103463281961631756) (lf 12913288357382309134366) (lf 12913288357382309134366)) (node (lf 3326235) (lf 7231889378995314442276) (lf 3326235) (lf 3326235)))) (node (node (node (lf 1138823) (lf 3539301) (lf 1138823) (lf 1138823)) (node (lf 10773348923200854310916) (lf 123155503890456) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 13624729795) (lf 125357211287616) (lf 13624729795) (lf 13624729795)) (node (lf 16712081609) (lf 6493884492663606050824) (lf 16712081609) (lf 16712081609))) (node (node (lf 1206988890464952330) (lf 1053925882802143243) (lf 1206988890464952330) (lf 1206988890464952330)) (node (lf 26941055131685) (lf 16644276344) (lf 26941055131685) (lf 26941055131685)) (node (lf 1663051) (lf 1053952272424058952) (lf 1663051) (lf 1663051)) (node (lf 132507192107185) (lf 666609712812425228) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 7748434236364146507923) (lf 1835015) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 132503030833297) (lf 1035947772606201900) (lf 132503030833297) (lf 132503030833297)) (node (lf 565269) (lf 126458467958886) (lf 565269) (lf 565269)) (node (lf 17249018049) (lf 747680007421476886) (lf 17249018049) (lf 17249018049))) (node (node (lf 1270031589404983306) (lf 7379472332187444281368) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 12953526455) (lf 8855464075059188760628) (lf 12953526455) (lf 12953526455)) (node (lf 140752589668560) (lf 1103490770423824406) (lf 140752589668560) (lf 140752589668560)) (node (lf 3162411) (lf 855785095410728998) (lf 3162411) (lf 3162411)))) (node (node (node (lf 2483134469) (lf 3482023) (lf 2483134469) (lf 2483134469)) (node (lf 125906229436549) (lf 900814493943660588) (lf 125906229436549) (lf 125906229436549)) (node (lf 1026930679425286276) (lf 123158188245056) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 129207851638955) (lf 101164196823048) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 81605370723245044590002182) (lf 1035922481355735084) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 792728653582860428) (lf 1080992563899269226) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 6375989323) (lf 16107913328) (lf 6375989323) (lf 6375989323)) (node (lf 2007251) (lf 6272568601973985820684) (lf 2007251) (lf 2007251))) (node (node (lf 810733705035423876) (lf 1032203) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 1499315) (lf 100067638165556) (lf 1499315) (lf 1499315)) (node (lf 135804116066455) (lf 8855473108646722584676) (lf 135804116066455) (lf 135804116066455)) (node (lf 3514795) (lf 828753601236353050) (lf 3514795) (lf 3514795))) (node (node (lf 2214846491) (lf 100065759117336) (lf 2214846491) (lf 2214846491)) (node (lf 12819259563) (lf 8486403093894271664182) (lf 12819259563) (lf 12819259563)) (node (lf 15504007331) (lf 1103478676869480486) (lf 15504007331) (lf 15504007331)) (node (lf 3424565) (lf 792726998811541546) (lf 3424565) (lf 3424565)))) (node (node (node (lf 188423) (lf 3359103) (lf 188423) (lf 188423)) (node (lf 127005875298467) (lf 864791194482769974) (lf 127005875298467) (lf 127005875298467)) (node (lf 118211393167559) (lf 14631370824) (lf 118211393167559) (lf 118211393167559)) (node (lf 62129856929871) (lf 7453250292487068925960) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 1187857) (lf 1026920777309929479) (lf 1187857) (lf 1187857)) (node (lf 11879702699) (lf 8412535047308448284716) (lf 11879702699) (lf 11879702699)) (node (lf 62127843434569) (lf 136354877866086) (lf 62127843434569) (lf 62127843434569)) (node (lf 8121147447) (lf 828759097855049740) (lf 8121147447) (lf 8121147447))) (node (node (lf 118209782161559) (lf 15033417739) (lf 118209782161559) (lf 118209782161559)) (node (lf 9002839869819446395028) (lf 109963242962996) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 66526426767385) (lf 1103458883646619656) (lf 66526426767385) (lf 66526426767385)) (node (lf 3211535) (lf 909820588183601184) (lf 3211535) (lf 3211535))) (node (node (lf 35736342749209) (lf 864774699795087384) (lf 35736342749209) (lf 35736342749209)) (node (lf 69823216672799) (lf 963870384271835190) (lf 69823216672799) (lf 69823216672799)) (node (lf 13208400242012121219142) (lf 134702523875376) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3162439) (lf 936853188446388286) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 155659) (lf 3277145) (lf 891817185730150462) (lf 155659)) (node (lf 15235080355) (lf 1008923974476415000) (lf 15235080355) (lf 15235080355)) (node (lf 140750441922744) (lf 1116992771602710582) (lf 140750441922744) (lf 140750441922744)) (node (lf 16711999717) (lf 1103496271069052996) (lf 16711999717) (lf 16711999717))) (node (node (lf 106507) (lf 864774695634010119) (lf 106507) (lf 106507)) (node (lf 10994466657705893576714) (lf 1026930676673052744) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 48933703852041) (lf 1053965471529648200) (lf 48933703852041) (lf 48933703852041)) (node (lf 1080995317913796782) (lf 882780299661443080) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 5570207763) (lf 119860190306376) (lf 5570207763) (lf 5570207763)) (node (lf 11216124835161333678096) (lf 117659287601196) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 5839151171) (lf 1053959969005453398) (lf 5839151171) (lf 5839151171)) (node (lf 1153058410315284664) (lf 101165002588180) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 10330573011789929414664) (lf 774704908015599640) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 105015642742935) (lf 963869284760207412) (lf 105015642742935) (lf 105015642742935)) (node (lf 123710025195679) (lf 1103472078591655956) (lf 123710025195679) (lf 123710025195679)) (node (lf 3277089) (lf 936849888569327652) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1335435) (lf 3457383) (lf 1335435) (lf 1335435)) (node (lf 15369281699) (lf 9150611964845915668504) (lf 15369281699) (lf 15369281699)) (node (lf 15235375299) (lf 136352327729216) (lf 15235375299) (lf 15235375299)) (node (lf 1117024664420122824) (lf 5534689829625983565832) (lf 1117024664420122824) (lf 1117024664420122824))) (node (node (lf 702640716170477700) (lf 94568470110252) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 1351106279510458404) (lf 1053959971018719318) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 129207314800843) (lf 14631485526) (lf 129207314800843) (lf 129207314800843)) (node (lf 141303419363505) (lf 6493920523659648335884) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 3556941829) (lf 15301927012) (lf 3556941829) (lf 3556941829)) (node (lf 132504104607889) (lf 1053965469650599980) (lf 132504104607889) (lf 132504104607889)) (node (lf 52232775720983) (lf 136354072608888) (lf 52232775720983) (lf 52232775720983)) (node (lf 1157561459784024256) (lf 855785094336987158) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 10537361555) (lf 8633850929201975492632) (lf 10537361555) (lf 10537361555)) (node (lf 16711622839) (lf 8855491096656953032756) (lf 16711622839) (lf 16711622839)) (node (lf 7181475939) (lf 16443179040) (lf 7181475939) (lf 7181475939)) (node (lf 3309867) (lf 936849888703545382) (lf 3309867) (lf 3309867)))) (node (node (node (lf 9463472261) (lf 3473779) (lf 9463472261) (lf 9463472261)) (node (lf 56628540203047) (lf 1053936881274535980) (lf 56628540203047) (lf 56628540203047)) (node (lf 1630279) (lf 9150611986836148224064) (lf 1630279) (lf 1630279)) (node (lf 1062978719843958954) (lf 74772696530952) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 1433745) (lf 12080021511) (lf 1433745) (lf 1433745)) (node (lf 1062946280693858444) (lf 131951865348208) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 7449862223) (lf 15436873830) (lf 7449862223) (lf 7449862223)) (node (lf 2023603) (lf 7453178237092054122508) (lf 2023603) (lf 2023603))) (node (node (lf 47830836387863) (lf 125358956118027) (lf 47830836387863) (lf 47830836387863)) (node (lf 1466515) (lf 8412535051706494795828) (lf 1466515) (lf 1466515)) (node (lf 1108003719927611542) (lf 9150639028225121796196) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3211529) (lf 936849887898239002) (lf 3211529) (lf 3211529))) (node (node (lf 2080595991) (lf 9150404799263056248856) (lf 2080595991) (lf 2080595991)) (node (lf 12752142506) (lf 117659958689846) (lf 12752142506) (lf 12752142506)) (node (lf 1876069) (lf 1103490771497566246) (lf 1876069) (lf 1876069)) (node (lf 3408183) (lf 882798991359115306) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1237127) (lf 3473791) (lf 1237127) (lf 1237127)) (node (lf 12416589991) (lf 1026920781068402742) (lf 12416589991) (lf 12416589991)) (node (lf 127008023109831) (lf 128656283091016) (lf 127008023109831) (lf 127008023109831)) (node (lf 69826572574799) (lf 7674638242969750470664) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 5435957261) (lf 900825483422728199) (lf 5435957261) (lf 5435957261)) (node (lf 11745452199) (lf 819749698637578284) (lf 11745452199) (lf 11745452199)) (node (lf 12396716465226540187664) (lf 15704506474) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 7986798679) (lf 936849886958714892) (lf 7986798679) (lf 7986798679))) (node (node (lf 7895918115861830975622) (lf 1080989262411497479) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 30239992635415) (lf 8412616116499787612212) (lf 30239992635415) (lf 30239992635415)) (node (lf 122610245001371) (lf 1103472077786349576) (lf 122610245001371) (lf 122610245001371)) (node (lf 3326223) (lf 108863999754272) (lf 3326223) (lf 3326223))) (node (node (lf 1297071879269629976) (lf 8412616101106624823320) (lf 1297071879269629976) (lf 1297071879269629976)) (node (lf 12953575599) (lf 1080983769551077430) (lf 12953575599) (lf 12953575599)) (node (lf 15504007367) (lf 134701986283568) (lf 15504007367) (lf 15504007367)) (node (lf 3293511) (lf 936856486981271620) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 548883) (lf 3318163) (lf 891820484265033796) (lf 548883)) (node (lf 1351717) (lf 8855401009271242670104) (lf 1351717) (lf 1351717)) (node (lf 4765294659) (lf 8486403099391829803072) (lf 4765294659) (lf 4765294659)) (node (lf 16175128777) (lf 134703462678598) (lf 16175128777) (lf 16175128777))) (node (node (lf 1155211) (lf 10201653272) (lf 1155211) (lf 1155211)) (node (lf 11745468587) (lf 109961632792648) (lf 11745468587) (lf 11745468587)) (node (lf 110514274869385) (lf 8634103157169387765832) (lf 110514274869385) (lf 110514274869385)) (node (lf 1076488969238724782) (lf 8191246156226359771144) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 10403094675) (lf 1035937874518523976) (lf 10403094675) (lf 10403094675)) (node (lf 12953460911) (lf 131952938975276) (lf 12953460911) (lf 12953460911)) (node (lf 14698569923) (lf 131956429504624) (lf 14698569923) (lf 14698569923)) (node (lf 17181868268) (lf 891795194289324054) (lf 17181868268) (lf 17181868268))) (node (node (lf 101715094462613) (lf 963856092365504536) (lf 101715094462613) (lf 101715094462613)) (node (lf 9076653869361651925158) (lf 1053962171652587572) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 122610245099679) (lf 1103486372243030036) (lf 122610245099679) (lf 122610245099679)) (node (lf 3227941) (lf 7674737337554715590692) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1597603) (lf 3457387) (lf 1597603) (lf 1597603)) (node (lf 11611185285) (lf 9150620972045170425880) (lf 11611185285) (lf 11611185285)) (node (lf 55530236715075) (lf 8855401031261475225664) (lf 55530236715075) (lf 55530236715075)) (node (lf 1630363545429098538) (lf 675614713043927048) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 253969) (lf 1277963) (lf 253969) (lf 253969)) (node (lf 97318390292645) (lf 126458870857830) (lf 97318390292645) (lf 97318390292645)) (node (lf 1053962173398212746) (lf 128657222615126) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 9445818464107209818288) (lf 7305577262904345001996) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 86321931657349) (lf 15704342539) (lf 86321931657349) (lf 86321931657349)) (node (lf 3557187619) (lf 1026915281496997932) (lf 3557187619) (lf 3557187619)) (node (lf 103367511432038939215151126) (lf 1080990369439416422) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3227907) (lf 999900282413105174) (lf 3227907) (lf 3227907))) (node (node (lf 14698111123) (lf 7084360455804573614104) (lf 14698111123) (lf 14698111123)) (node (lf 136902151184565) (lf 7896071254737473241142) (lf 136902151184565) (lf 136902151184565)) (node (lf 7181459523) (lf 1103478676735262756) (lf 7181459523) (lf 7181459523)) (node (lf 3522861) (lf 7305793449980110340134) (lf 3522861) (lf 3522861)))) (node (node (node (lf 10000375941) (lf 3424633) (lf 10000375941) (lf 10000375941)) (node (lf 10847144912193109417990) (lf 900818891990171700) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 56630687883331) (lf 1035933475868033088) (lf 56630687883331) (lf 56630687883331)) (node (lf 15906726061) (lf 7305649318299359805448) (lf 15906726061) (lf 15906726061))) (node (node (lf 1695883) (lf 1026919677798285319) (lf 1695883) (lf 1695883)) (node (lf 4228259887) (lf 981883686356418604) (lf 4228259887) (lf 4228259887)) (node (lf 16040730831) (lf 1835134) (lf 16040730831) (lf 16040730831)) (node (lf 1108019663920054450) (lf 891789696731185164) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 84023517438318590189256710) (lf 14630764555) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 169328347856916) (lf 105565196386356) (lf 169328347856916) (lf 169328347856916)) (node (lf 8120901719) (lf 1117018060370149476) (lf 8120901719) (lf 8120901719)) (node (lf 3326217) (lf 891802890870751264) (lf 3326217) (lf 3326217))) (node (node (lf 6375596055) (lf 7896071238244798824472) (lf 6375596055) (lf 6375596055)) (node (lf 104465551409306) (lf 126456051843126) (lf 104465551409306) (lf 104465551409306)) (node (lf 195719848296484) (lf 1103512761730449446) (lf 195719848296484) (lf 195719848296484)) (node (lf 3277119) (lf 101166881636400) (lf 3277119) (lf 3277119)))) (node (node (node (lf 9739988966106397196292) (lf 105562176487435) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1368201) (lf 1116992773615976502) (lf 1368201) (lf 1368201)) (node (lf 8486466157489772093574) (lf 1008923977697640520) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 61030076833839) (lf 891813890416492552) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 3288604689) (lf 123158187737095) (lf 3288604689) (lf 3288604689)) (node (lf 16040452263) (lf 8633941012189639344172) (lf 16040452263) (lf 16040452263)) (node (lf 123709085524113) (lf 1053962173934288982) (lf 123709085524113) (lf 123709085524113)) (node (lf 16712130775) (lf 675621310113693716) (lf 16712130775) (lf 16712130775))) (node (node (lf 1253401) (lf 1053968765702455398) (lf 1253401) (lf 1253401)) (node (lf 11437512784544503578646) (lf 117659824472116) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 122060489179290) (lf 1103486371437723656) (lf 122060489179290) (lf 122060489179290)) (node (lf 3277079) (lf 891820483057057824) (lf 3277079) (lf 3277079))) (node (node (lf 1335331) (lf 9150485864056349065240) (lf 1335331) (lf 1335331)) (node (lf 12819292319) (lf 123157517156406) (lf 12819292319) (lf 12819292319)) (node (lf 16040911015) (lf 134703463465030) (lf 16040911015) (lf 16040911015)) (node (lf 3195211) (lf 108863999901766) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 1138821) (lf 3391845) (lf 936857580050448454) (lf 1138821)) (node (lf 55528894341157) (lf 1117012564556840984) (lf 55528894341157) (lf 55528894341157)) (node (lf 13356277955) (lf 900825487046672448) (lf 13356277955) (lf 13356277955)) (node (lf 16175112393) (lf 134705073340504) (lf 16175112393) (lf 16175112393))) (node (node (lf 1155085) (lf 1026904284635267079) (lf 1155085) (lf 1155085)) (node (lf 15772016811) (lf 15302099044) (lf 15772016811) (lf 15772016811)) (node (lf 14027399365) (lf 8855473093253559795784) (lf 14027399365) (lf 14027399365)) (node (lf 202317723713584) (lf 999873890375893000) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 12013723795) (lf 109960223506504) (lf 12013723795) (lf 12013723795)) (node (lf 11879686289) (lf 8855401020266358947884) (lf 11879686289) (lf 11879686289)) (node (lf 679957) (lf 1053967671760863332) (lf 679957) (lf 679957)) (node (lf 1720444884563509310) (lf 6493992586751244533782) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 828746454143238280) (lf 1053928084913078296) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 9076653868811560468630) (lf 1035951071677956148) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 141302345490641) (lf 1103478675795738646) (lf 141302345490641) (lf 141302345490641)) (node (lf 3227943) (lf 1071946878650351652) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1409359877) (lf 3375473) (lf 1409359877) (lf 1409359877)) (node (lf 15369281669) (lf 9150666008041444212760) (lf 15369281669) (lf 15369281669)) (node (lf 125907571876035) (lf 1035947773948379200) (lf 125907571876035) (lf 125907571876035)) (node (lf 130307900137643) (lf 7305586267904576503816) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 385031) (lf 900814492534374444) (lf 385031) (lf 385031)) (node (lf 130303739125901) (lf 125354795581540) (lf 130303739125901) (lf 130303739125901)) (node (lf 5436465223) (lf 1835226) (lf 5436465223) (lf 5436465223)) (node (lf 679987) (lf 8191020978444014092300) (lf 679987) (lf 679987))) (node (node (lf 702645114753925252) (lf 16644104312) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 12282405043) (lf 9150666019036560490540) (lf 12282405043) (lf 12282405043)) (node (lf 118211661586583) (lf 128657893867626) (lf 118211661586583) (lf 118211661586583)) (node (lf 3326211) (lf 8191246163922941165590) (lf 3326211) (lf 3326211))) (node (node (lf 10537353356) (lf 8486313005409049673752) (lf 10537353356) (lf 10537353356)) (node (lf 16711688377) (lf 9150449851752004452406) (lf 16711688377) (lf 16711688377)) (node (lf 15369789635) (lf 1103492970386636836) (lf 15369789635) (lf 15369789635)) (node (lf 3260721) (lf 891803991590617126) (lf 3260721) (lf 3260721)))) (node (node (node (lf 13221666949) (lf 3539321) (lf 13221666949) (lf 13221666949)) (node (lf 15503515811) (lf 1035926880811532340) (lf 15503515811) (lf 15503515811)) (node (lf 98531217821732469624815622) (lf 9150666030031676768320) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1080994218402152620) (lf 7305658325498614562824) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 1433759) (lf 12214255623) (lf 1433759) (lf 1433759)) (node (lf 7449468971) (lf 100067101294636) (lf 7449468971) (lf 7449468971)) (node (lf 14966972615) (lf 136354743648356) (lf 14966972615) (lf 14966972615)) (node (lf 2023543) (lf 8781388846397831544844) (lf 2023543) (lf 2023543))) (node (node (lf 100615582834835) (lf 125359358771211) (lf 100615582834835) (lf 100615582834835)) (node (lf 99517816152213) (lf 8486367063997741006900) (lf 99517816152213) (lf 99517816152213)) (node (lf 66526426882073) (lf 9150666053121420951658) (lf 66526426882073) (lf 66526426882073)) (node (lf 3260685) (lf 891803990382395424) (lf 3260685) (lf 3260685))) (node (node (lf 14966579355) (lf 8486367048604578218008) (lf 14966579355) (lf 14966579355)) (node (lf 69823350956087) (lf 12214845494) (lf 69823350956087) (lf 69823350956087)) (node (lf 9003074083391570215076) (lf 1103492970789290026) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3440961) (lf 8191246178216592326704) (lf 3440961) (lf 3440961)))) (node (node (node (lf 9740205143287027277830) (lf 15033491467) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 1515685) (lf 963875883843240000) (lf 1515685) (lf 1515685)) (node (lf 48933166964805) (lf 9150548940839411433544) (lf 48933166964805) (lf 48933166964805)) (node (lf 69826438291503) (lf 999900281473581064) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 11879456909) (lf 1116998268757737479) (lf 11879456909) (lf 11879456909)) (node (lf 62125695688749) (lf 7896107278036934131756) (lf 62125695688749) (lf 62125695688749)) (node (lf 1008921229322158224) (lf 123159664640086) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 16577650871) (lf 81369766297620) (lf 16577650871) (lf 16577650871))) (node (node (lf 18143619768329) (lf 126452897923174) (lf 18143619768329) (lf 18143619768329)) (node (lf 101717107957911) (lf 126455917625396) (lf 101717107957911) (lf 101717107957911)) (node (lf 69825364418639) (lf 1103496267042521096) (lf 69825364418639) (lf 69825364418639)) (node (lf 3162395) (lf 130849266401312) (lf 3162395) (lf 3162395))) (node (node (lf 2886000675) (lf 15033630744) (lf 2886000675) (lf 2886000675)) (node (lf 175926223028272) (lf 9150611981338590085174) (lf 175926223028272) (lf 175926223028272)) (node (lf 131407143526567) (lf 134705074077790) (lf 131407143526567) (lf 131407143526567)) (node (lf 3211601) (lf 999913478834339920) (lf 3211601) (lf 3211601)))))))
set_option maxRecDepth 524288 in
private def p32415 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xe28bcc057015d43d607990f4a1b70b5c07b83fd06151ea686d87a8a243013c07e80ae87d744841f5447980e611e28bbc5990b3645d628885788ff71f643fd477f90c21dfa8b9c08f01da0ab402380a0a2e302640ef9164a2df00d401084a1089145b6234854ea0930154824516b85e61a5a3b5c2ad01da42a2129c06904a5031e3b580c6a2d3013c07e90cca2cf041c26980e4a2cb041c8b1c4d501c9458618b80e486330c64072515f8d3613aa8aec3fd03d5456e04990f8a2b31f9c3a651578f021fa28aac3ad072d454e03884990bf611da8a8c6990a01453e24f85009057179c425882aa29b44540f9514b883a44ca869d0d3018d42ae16d90aaa2931fa43fbc8630fed435604d82e701c91d9603280c70eca21843a6807b000e44aa193c32701c9162638c85888fd7031c86a81568ed3031c3b2876910c221443a687eb00f2002422d5143818e1d943b4886110a21d343f5914308b512e604e84b8a28f01c417480e4a28b122c274407fa23201fa8a1c00900f512de04e84db096d45061fe8a7aa27f0dc43d1513d86e243e2052c03d014944e625e8065083a44e289dc0652273121422e476f8ede031a89bc0c70eca21843a6807aa26b01940bf8156a26718cc25551318ea22002897c765018d44b61958410a25742b41295121a242031a425c86510961b02891c065224544a63a887bca24f03c4892c06500fd448e0208076a1c305fc07882d50f4542e603290c88f47019487088170f46094400a80072171438603287550ef24382869d0d304ad44863b587d790721f5a85dc0c7217607ca88fc7750f0542fe00d80c7217e1cd23d7c8170f5d430608a91008fe31f643f847678ece031a0d3c0c72182069a828c0c720a213a288ec0c709de41468288764a23744442015119a1f607aa88bc7510eb90a3e049828ea22b1dd43c6511390061f643b147618f5e205c3b0511190ae1f7a39ec73d1005443e096899e8e8f1d1c40348718932140242bc85910ad1db63b680c6901b203440d8870900b2194402510d82f20d5a834c6190d2d1e9e3d390690615442e1428396a21342641aa51078dc21c1a433c86910ce427a882c4d701c9440e2718598a20301bc0f0838302d943fe14880c7217e1ea287ec8610f4d1e7e428879ea1f71e343a8c8510ea143d603490f4a1f3019c06390d502b943de84c8706a1eb00fc03b509ba1361c1a3adc8630eb51ee63dc830c8163025c058474b8e96219c38f50f3a06a2072859c6c121662072872c09300d207fc87282910f3a43c643187a8a1a7434c3cf50ef812e0164058c101016143b603490e4a19f027425b479b81da0ab41864741813a134425b473d818e1d043b747338f361e8c399873d0e9a1fbc86750eb8ed2031a867d0cf00f543a642887eaa1cf1e8c40b87eea1cb07fc12950e3883a14d423150e180ee00140aa50df81420c2c86ec75b21b7218c3dd50d9813a134407250d7a1aa031a868d0d1018d1dd64288774a1ab1dd4869c8510ed143463b5906502a91f0639e87c0a19f002422e50cd812e02c23b8c8610ee1432e033804101e205fc864c077214f031c853874c8f0b20e43c250c78926111a057c097015d42d685a879aa18b073c0aa50c390c21e6a3c0c8630f011f9e43087e6a1831e0485fc8630ecd42f63c481eca177429c3c447778eee20e43d050b982aa01dc85bc771216b21843a650b390d22122858c73d0f4542be435883390ca20ca856c7a3018e1cf43b650ab83fe0942854c30b0f73031c3dc90a790c21d92422c27b08251d163a28844a14b1b8484b871ca07308f483647d589be16723a4c6e12071083e3a487d4841b083410786d68e8f1d1c42e5097a12e219a851c167073542863718704a13f1b8438f509d8e12426e1ab909990aa1f1643287c4a1271b74849474390ae1d0c3ef83fea12f1d2c4298708a12b0bec1ff5093867e0d921d5c6f90db21c9c1d5870ea1231b84384508f840e00e2846c6ed0e3d1f6e3ed87cd90d21f323e3c7c708021d0c3ef508b90ce21a43e15089866a0d5a843c15106ed213642686c08efb1d1c3be508589f616a2404c8691011420e1e883d3069a0a8a197c8590f8d0c6e197831b01c9173601980350b99420610982f3054541fe18481e9080541f617782a2a0f71c6c83cc69d0a0f219c434883e89fb13f40688506a0ef1bb41ef8374a0eb008401a84449deb3bd41568fd8a0e70f441ea809b040a0bc415150718a8614ec0934551884e1542837c09d09b2109c25c506d8dba0ecc1b1506b8f3641a643087b8a0cf01cc23986fb08e1419641c8776a0c711cc830c5ef0bf21b5a82fc34106c5082606b80dd0071081e10382090dad417603984d908e1416e27180e4a0b31b2c368854c902321844085057822a04fa82ac4d50a09414e27487e720a321843fe4231826608c401c504f85da1a522a8c09d09b212ca2a5c5510d9a152a826c59f0e2d411e04e8421208d412e26980730926107c239504980da0414250808ca08f134425950458a26145436a86c706c608ce12382330071410e38385d32083215440fc865103d40fe36a86cd075a09941cd503d8daa1b340ed81dd073140ee27884f701c940e6383871d206f214c81ac86910cd40ce372855f0e1140c609281b8a05f1b9c384502d8e121aec1aa502b860a1a82814c20b05de09a2813c305055d) (ReplayFast.packedGroup 6 0x4a3604d82f101c94a2e08681111d494a2617583f8a50f0d3c01c52858e6a1d3a3f5c0670fd54a0e0308038a503171493fc6fd0dad49f606880cf0d251ea6169830b0f520a3a148c2d303f60a9c148527b83b604740ba527989be11da92bc4d924ad435e0e490d702b549de31b927587b20a341e7527387924752161c2c301fe4332938c3ed068e0f3a937c4e3209d49b62d685d2a4d717a4934c829103946ee8dd869ea4cf0c74209526582720d92931c23506c549863938716828f14442ba4141828e00840a0525f8cca1c7292ec2f107f1496e3298716a4b3138c34a5257884e11ca92ac5a90b4a104c8e4840ea4a7174440d8834889b1c8c38b444388860094226525180b61084222524f8f960d52926c6d30bbd492e1a083d4a493023c04982b0a48f090c1b45245876a0daa921c72d0b4149063948716a47f022c0d144f58e5213d42d44831866a0f7c1bb47b190621ec21ccc6ff02ce0e6291ec29d07a918e63328638a47716f4324523987b20f4291bc6ff02ce153291ac1b30ae948ce395832b082548c642a8708a45f1cac38b522d8b8216fc01c4327862a0c9a915d11108010ac618282b0a4530a743255227853a0f3a912c2050545488e04a80932435488642b8834a43f0c74206521d89aa13ec072521b8b5e18ea90cc0690fde43a485890eb0022094a90bc10100b602ba90ac75b0fd1484e22e9211a2b201ea907c5c30c914836021848108ba482e8ac8078a41312042438fd8a40f14442b952058ada40c2901c0d1019e46642e18692a36b02848da81eca4030ff40e59118a3ff0eb40ba51fd83aa0dc40aa51fb8a22162c2b951f9834605b28d3c41f0a86469a899c2db03fe44ca8d6c655235947de02d90cca3eb010403d517b8b9645ea8f9c5fd0c061b5a8f8c42b08521b5a8f7c7f108b5069e04982dd034d47b63cc873aa3d742d412951e9884a11128f3c2c3219939e61438e78a3cb07e489190b504a1478e19f8362a3c3137c23c51df892a11ca8eec4c10fe9476e02b90cca22f01e488b80a2a3b31d5c40184eea3af078c0b650bd8ee242f28ead1cf07f1474e074803d00ed474607f8059058243328e7c34707a9473632d82cca3970fc407251c985d607948b251c783ca416a8e2c6950d26470e2e1864ea383105c22d51bf8d0a03928dec11502e946ee3a286c0a37307b48dbc0a3236b1d6c3c551b3884a11228d8c4e32331416e17c905aa35f137c2a18476a35b16f432751ab891e44948d4d0fb03d9469e26f8470a30f142c8c351a589a611c28d1c3550f8a1f741ff473982ae419439c46b389a613fa358c6b30d621c5a8d0c5790b39467e1628716a33b101c38b51158a5e07b488a8156a3371fd485e519985f21a528cbc135045a00e288fd11f0351465629f8868a32714ac2f08478a32301ec85a90aaa31f1d4403d518d89c2462e20f8472a3131b7436c83c4a30f1cfc3e151858cae0b228c1c1e1230304540b6517f883e125422451678ffa13a28a5c75100ed451620f8448a277040428051358cae0b2a899c0a10ec20a423d3c093054e07ec3d3512f8fc61002212c42508461b5a895c1d30fe9439e17c83f8a1cb1f343e150d381da011c15690d2873b0e740b750e386c2438602e8142a18b05fc862439d8dfe0e5a1cac3950d9e0e7286fd0e708b901fe032807e8f4f0b4c3d350d3811e437a3b5c08f0ed5432e034912aa0c701a4869486980e6418a432c05102851cce035873290c707248654231827608c2430c0f52289216626084ee90a30254899484f812a452a2c4c4cf0b11213626390e2909301cc8b34847839244d241ec1c921c120ee25f913a814b023c052483985b6439203dc06500f501de032807680fb019403e407980ca01e2128c06904a10a4e04982928523024c14841a9812206a222fc06b08bd1176035845c8143023c050445b80d6116a231c06b08c51186035846084ab01a412a425980d2096212bc06904ad0576033815c82af019c0ab415980ce05620adc06702b5055603381548953025425440a3811e028a053c08f014d0a56049829489570254255482d90b22132410c8591059202e42c880a8fa321643e8481b90b220823d9c8650f651cde42887368f2f21443cb47f590c244ba398c8610e611f9643087f48fc71f943f147cb8fca1f2a3dbc7e50f6d201e40d8806906f211c41b482f908e20ba411c84710451cfe434873e906321a4418482990d220a23ecc7d9107920663ec881890071f644014817902e20ea3ccc8170f31205641c8814901f20e4407478f90721e3a39ac8630e691e5643187948d83213c360473f90921b0200dc73f00351cee39d801a8e731ce400d47378e6e006a39ac73500351cc6398801aa23303c40329118a15701a485550c58222019c862515389a6454a840c09b210141f604d907c8967027425940b3812e02ca1b3c6dd06cd0da636e8368896b027425a426980e209a2151c09b054511ce039847282db01bc0b6417380de05ca0bac06f02e90236036808c815b025c056417180de05c20b7c06f02dd177e36d85de86cb1b741b2436b8dba0daa1b1c6dd06c51c3e36c870ea063026481841b9813206e223ac07308e911de039847688e301cc23850c1832e430282fc6dd20bd4176213905ca05301c481447a78f4e0a428bec18b03d9446688c807680ff123c03f517b8b92)) (q (ReplayFast.packedGroup 6 0x392474885310302072426687eb2756005c231538380da027c962807300de11fc0248e3f1c9606040e491b5055a09fc72b4e99819611ec06e85010d32167c039807100de01b4031802b1d2a36047218e631c9e07249db8e2d011e03ac9de8e8f082e1ad43558e7127063a8416a84cd0ece1dbc3fb87d90d0218c425a84a91d314ef6065847b27770374280802b003a4e3a9dbc01d01624ed632d8716a74301cc0368d811af611fc6bc4e65a1ee422272ac2a9055a394a713ce271caa0aac7324e9d8056007436d84489d2f01b40398e971d3e120c74e8d8325ff11ec06e80cb276925960d9935692bb4eec48a896508f60374065807100da15849d08e6327663a3c23e843b1d36257428292ff0c1a4e0c4b053a1922a25942b093bb08f600ac00e84450902121423d80dd019601c480c8fbb27424edc28253bb922a259423d80dd019601cc03693b30ac23a5480b848b0876407c4ae86210a094d9e37f9366a77321543e29088a70f01cc0388fbf270e3ef27cbcf99091e3e5a44dc58b11354ede2f2861912c14ed63588500a76711ec9d8c02b003a11129d7c73f10a54eb60c0853111314eae3f690e920ca43ac0078156a7531b44365854e845307e416a804101e205fc41e807706de1d343a7835721861e54114938b04a54e9e170913ea74b0a147f053a380de3d040bf8f7ca743406497f901ca73f1f141ad539d9e6a05fc7b9539b89023fba9b9c47b26e53bee0bf8efa9dfb01cc0378f1702f63bf29ccd3290e154e5e370871aa1af0dc417090d6a72b07e49ae53938056007432c8446a723107425452cd839e4b329c7c62108914e363e28354a71716b42e85389843e175a2ecc5d9088d4df690a8e76a42700640039212a42b12142458feca0431d343f3845a9f3748540514e7f8cba1c5a48acf9b1cfe24549be807300da3a7c2429020922b18b448a4f9b80e601bc316937d0a963e6a8d1c3352345483620b920ca70f01cc038806d0906123c72f4f9b922a15544a44e7f9cfe0f0c7cd5385a49e49b29c1c07300da3a842f28e94a6ff44a4186502581b201cc0378f41203e0dc42f2901321ce40927cdce7f01ba032c039807100de01b4316828504fe186c314850526fe3a6c7a08fc3203e3e6c7be8fe102fe245416a88751146114c431537fa6fe22729bdc0dd01b201cc037859b26f616627accf211cb205fc7ac4f6380e201bc0368e631e4e05fc7b1537f8ac6245273fc06d26fa39fc9be937ea7031ba4335907aa6ff01bc039854b20063fe479b84870a6218b4486537d81ba0364039806f0b36166437b937b8a22153a9bbd37700de01b49bcce7d030238ea9bbc06d1c8d4dd612c877702b94dce06e80cb09fd401e7fc85e5200d23ee47d83df12fd4dc61ef908d26df0ffc9b6c7e310e54dae0d981bca6d31f141ab5367868e0e7a9b2c65d048649369268362a6c701c4037833f07354bfe06e80cb25fd4d863a987ed090a4d7e22d800900f14d7616a90caa6b71ccc12953598da21b5410a5357868e0f429aac41708fe116a9a9c1f926a30b8c129534f88ba0314129534d89d2463e8c78800809f013c07e808ca6970824239534989c211ca9a3c5c30ca14d1606880cf0d2d4d0e21084b2a683073c088815ca67f019c0eb876ca67b144c99dc42f0dad4ce62b78550a66f0b6c12c533583aa0572999c6d709ba190421784b4a6630e9c207532f94ba04b44cd532d8056007427a8446a65701bc036819ca653215440f85d0a64f16bc2d98cd8a64b1bfc36b53238e5a1c5a990c6f9075e1c3a98fc6bd06b14c7621d931b8b5e174298cc3a521254266288857324ae154a3e4c7c91046174c35c86bd0e0e42641ac47c98f92216c1ac86bb0e0d4c5e31a90af0e35476e0df91db03794c5637f8548a4a716bc9298634a627198c2d98634a62310fc2208038a61f0f7c20051c3813a026c8e1530d881a0bec34f530b9cb63ea42408faaa613206c42153078b5e174c927d24f104d4c1604b809b0cba090c1665303846a0b1a8f5d1eb00f54c0604e80990aed4bfe3558504a5fb1b3438752fb8116068297cd0350e394bde32c8716a5eb193c32886530d294bce330871ca13b1594096909ca5e3208c3e452ef812e02640e0516d8df645b2843c6f3210d17b62f686d6a5db0f0c96d52eb8cb60b2a974c5af0ba54b9e11a82cca5cb1b9c97252e3a5c60dda972c3770e124b8e107885ea5c31b7438b5175813a02648ba52df812e4b7604c81bea5b71bdc38742138dee1c9c38742118422084c36b52d98dae084c1ea52d781260b4c3b652d5898a1074231914909551846211844b0c221112969c06903f21cc28efc41f23bd4b46264841d0bca118a967c5e508c14b3608887eaa597051c25c52c9812a131c3fa52c785c2076487552c581da03dc71252c383f2088a960c13b06d54afe02b92bd81fe0ae486652bb8dd21c7295ccff109163ff295bcf0d09163c2a95ac4e108ed4ace35a92b189a61402957c0530119219e4338852a55b175c955d0410e0d0dee037837aa553144491a45d58b5e1752953d28d01ca02641ea52a5a44218da951c69f25431d1442d529fa45640ba94ed20b08b54a6e75e81831d454a66259865086f701cc2a5437386e61aec1bd5297854e0a3a78dc1fb1e354a56247848b1e714a4e3038268a52304440d451d9a3b201e2947c03d0145) (ReplayFast.packedGroup 6 0x393a114c06d1cda21ec9d982291cf93a5e3cc82269cdb4ecc7364e8783ae39be29a81569cdb21ec24084871fe1261e15681f905aa434c4c383fb0eba1e5c3cf92c304a20d441b683c49c570c14201488783a606a243dc073110e3dbc43d82851ed121ee06c8073110e3dbc715807300de3c5c08681291dfa01c47af90f50e9a00fc23d93b11eee10d413f8f5710f64b4a443ce2b00e601bc4438e6d03923cec2478f3c9c9b072488c4e3fa1ea0b548534da7839203c471f48879cda07240378073039a3cfc6d38e2b01b20614036812908f64dcc826819d1c9a070c4434e6d9c5603640c280f1007e39b48a5878c9cdb38ac06c818501e207b2715c07300da03647158e949cd7024c0ff87349caf03ac0514e2b88f600ac00e807300da14947154e4d8e26037406593b70a01392e35586949c930dc441e4e3f82fe46a403b4e298e9a01da4c3c2ad01411cf642d870a89db1cf4276494983f20942482c66b0bcd1d1e3a3870a90ff19ac1ef92ba90fb1b3c2a94877845239dc2468fec8453121c23f8e7481b308a42be837b00e201bc0368e2910ee261c43f8e3f099625247388e9b1c86398c07d82d50a6a21f413f933f1cb242c40fc825106da0dc4744890501b216824a4ce3f0afa0dec29689489c7f01cc036857d06f601bc74a8e4b1c7d21fe4c3857d06f601cc0378e4910fe123c79d8e4b8a5e25262d1894890ff01cc9c3857d00de407c7ee8f3d09820b5413f8f970b463dec43f88629c9315f41bd807100de121c2428fc31e823f849d18e4881b3036c06c872d07f13926265806303ae14d443e8e4181e60b543fa87eb0e9a001403b4877a6e608a42be88770e521692714c2290afa0dec039806f00da0a147148e771c7639f40d093ad1c8d38a62be837b00e601bc0368e291fee3cc4297818303422262714c57d06f601bc03684871e6a14d40d0939d1131261e0398e49130e121c70ac4851ff9261e7fb895d891e3fd2482c57d06f601bc0368e430a6a2522440c8fd0e2d139e1428ff08453220411484e712b924060ff90ca9123087c1ad85d9a5e2175a273c47b0902121c3f984e725fe17623f9ce9d1c2117662438481090a11ec015801d1c3a176480c422992ba2204273847b00e600ac00e82290fe6123424790151c2a17623f9c07308f600ac00e901f1c2e122c2ec901689230b6c8764229910201bc03988911e7a3dec0bf80f11fee08a480b804300ee01bc0398f3d1ef607240bf80f100e23efc06d80d90ea61e3c0f983fb050a3f7441e83fd06da0fe4807422980de01cc4488f3d11023dec0388fbf1fee1394219827f09223e643f9881f0f8a0a141148fdc91fb037406593930a012246440848d12ba21dc44880731c161ac2448c621265921de065847b01ba1402273c07309ce220c43b88910b3e0a147ef489180e60a147ed848f1fb9220e24284871106167c9d28ffc9107400c1428fe289cf1ca423d80dd019601c42738485090e220c44285012045221639680db01b201bc2cf8f7d1e8220f41b6837107f2404a441cfc50b3e3f0a273c07300e221dc2738fc10b3e4e1a43bcff71ff2123c2cf8ff489cf139c16a889101e601cc43b827f1f3121de0c1848f10ee075489f48778e4a1cb406d80d900e623f41fc88771d320eb44554877875a22b2273c2d5112203cc392872d01b6036403984e710ee3dec0c1848f23ca0db41b883f911f921de0fc82d501e620f443b886311062214883903721192246039806f1e7a3cfc247859f1e75139e16a80f30e4a1ca439680c309ce24144808890920b1cb406d80d900e624147bd8183227e479447e836d07f12416039806f1e2d240616a80f30e5a036c06c807300de0ff447e83f906da20f48f2818b1e7923f6806859f2021224647e8901120a441c370866f206e1c6a273c7250e521cb4039848f0986139c4c388fd130a3dec1fe87489103257423d807300de01b47148e4911023a549c38e931c7e1224745827f1cae07e4720872d0e521c941428e4b1cda060407c88911c9a0ff443b84e711f93936036807301b6036474283ad07f1390603680731af639aa440ce4900da11ec015801d1c82360474d847d097e3a3c13f8e590bb201c40368e6303f201bc72180db01b2018c39687290e4a0a147278e71039203e416a88771d120fe41b682510f3e43ac441888511021a6c852487785aa0724031837107fa094443b90ac9c833924036847b01b60364038806f090611fc7308e411d1a14c474b872d0e4a0a147268e6f030222449bb90d71d0e24029bbc0db01b201b44828e8787fa0eb41fc8e86a1af03dc03186e1220e214c81a871b0e3e13341fe887721ad224644888ad11560ff474cc867220d3a5e0368d7f1cd700ac00e85d98bb21c5a724c07300da39dc73e84831cf538a64ae8e9700e601bc036859f1c5239dc71d8e7d1c8e06849bb93ad25b615844554e2992ba38a474b4e2b888a3a2a714ce99019611ec06e85010b3e01cc0368e491cd64e849db8e2b08fe38a2724ce99019611ec06e850100e601c4036802b003a392472f847f271e3972724ce99019611ec06e850127663922962c7950f7539ae06593ba9c9301cc03686b50d5639247358e8b0bca3a42735c07300da11fc9c18e6c9c9301cc03686b50d563924735847f1cd9392604f808f00e601bc036806305aa4b149c18e8b1c7a))) (q (q (ReplayFast.packedGroup 6 0x4fde10f93f58b5e410a059c05901654fce55493eb15414fc610f93ef866a0d5299dc42d26754fae2d986730c6915c68698570a7d320d440d85d2a7b718a49f593e915464f6c66853eb954e33549edc1b30e524f6a9f4c4a7051a0c54869862127d6486c41a90d327d215c442b832f1492087c816d02d27db148c1ad53eb8ae22a7a9f4c57114b14f9e0d993db8e2e1b1c2ba5069868e0fb41e8487d8dfa400a2b8c1b3037d0c569ee93db094e4f9c2b8831520d2113454e8aa315522a9c53e92410dc21b2436d83cf153e0f642d793e90e12155c43e8a98a7d31ca442a885f10661f8c31a83ff0cc20bec35b82c9059613ec02c80aea7cf4f749ed84a7051a113454e8aa315522a9c92086e10d8e1b0c36d8a9f243620d442b87090aae152454c4359a5e20d629f2c2fb0591408e26885a090fb4c5443e854907f2408a18ac0cf01c60c5425a82cb004a02ba834c72b064a4f8c16482cb00b202bc067810120d115c636a857107a930ee3728c3aa7c7134426e86b6a7c314640db8574a7bf0d1c94053dd884e136425a53db836615d483e8519085a0a6425a8209015606fa897d12f10e54d36210934c90fb4f6c0ee81e110fa0f529edc3cf07a61b3c0ed8552a7b30d1c1fb83cea2130cd48845069a0d238f29ebc6fb0c154e7e9cf8708a7ab1af431d53d3835e07029e8c0e107f14f3e41a881b26354f36031891ca7970f7c94f491980c624629e4c035004a050a9e3c6731a394f1636c87250e2d4f0e2898038a237446c38453c186420b3a9dfc6ed07be1c729dec6fb0a911ebe2d986e30f5d4eee9d69361a6c221b2647c561191d4ee633590a4a76f076c08e81b8a76b137434953b390aa1c2a9d8c8410d394eb6374866b0e354ade95b8e32993f19943398c9e9a6f19943398d36934b04b44d2539fa73e21529d2c039069e4e8e28a86d6932304b44c852b9a57239f2226c6d908994e8639485a6a73b3f140d0539386460b3a930c6d924c1219e4338708a71f11542f344518cca11429c3c2050bbd327664e8ca2a70719948525377a77240ba9b9c83710de1c729b0c857220d4d6e33592ba9c7b0c9471e535185f60b3a4ccc12d13314d3611c85dea6934884850533f88764ab299bc6e1208522ce03188b2a65b488431c532b81160672994cbab0ce62ec297fc2f30d254b5e07a934ca36b03ac8da51f983c647e28cbc23b232d44560e69114834f07440d351ab81ea46aa03fc0f500fd3bf607a8efc91cb137447249058dd22412967c0f526c14b1e03492c6a2fb03c48be52c38982161a7afc6e51ebd3c5e04b8f169107195c4414e6b80d239aa959c04125854a4e26692cea4d703bc051523b820e4aca42cc0f910b121462648850909f1314427458983b21622426c06b1099258625e8960913b077c44e422983be08a272bc0451cad484e17b9292a4130f7c846520583ca439a8f3c10123cd46f61a083cea297195491d51018e4a4b6a87ac1392631084e1e08212a1db077c90250818c864202869d05b21a6433286bd0cf096a10b491a50d38046009415180e3096942b62f28f7ca14f06cc2bb5097836641f62ba86d507a9416e06780d1054600dc25a502585e60392811c6cf079d404e17d8410a023087c15948c5a022231432a88c8a023197432b896ca01b215c3835003868e0e5a3b4c7690006004c94e4ff9a42609527f1c17f274d3f8685b80789fbf061401f92009fbb0d041e84fdb882e117a7e2c173237a068a7e0c2a721b53e5e26e82f30c8a1a427bed21326b53dee27181e50b313dde0ff93369ed301740a24f5f8aae142c29c4f578dde1b943758d5c9e7f32746508663194d3276335866519390ade1ea82b720e53cee37f854307351f5629d87d49e2f01b407e905a9dfb123c2774e9d8eee056a748c1f905c20942736c051022a065409f4e4b8b8e00e2228c6e108a138fe20f91a49c7b1cac35b4961883212a247ec5f52691239632292ca91570414251808c8417082c83e489d89b615bc2cc489b823a4402442c72927691a3e0f083f88d1b1a34071868e91070a7416448818cd61c7443687d110420dd435e85e890f716b4936866b24d521d640084e88fe71b8c2d693290e0d1ebe9d787068b3f17949a8406380c621ec037859f090e12049d98f388b3f01bc036847b1c8611fc9d88e3c89cf15d425c4451a12e1c6a224c79d04a108a62b781b881b7072407b87ea81b30a3c3d792d680c70364094932b045221ec06d8485090e018c0388fc301b205ec22490230b5221ec2428487110a220a031c22901b2036c0bd887b025201bc036819d0892167c031889b1131018e06c80db02f621ec036812900de067443a8481090e01c403184510fe63eec2738f79241203c40e48e3e8fe721ec11480d901b605ec036812900de0674224859f08f6121c24087f311fa41322cfc47b10f6121c24093b1203511262be853506f62262114c47b01ba032c27f80d901b605ec43d84850902121c114847b203222740388fc30056007422483bd075a184c472902512c1036e43d8e6d08fe120c03680db27663a3206dc0d91cda21ec0be8531025211ec039806f00da067444c854b113a167c06d8e9d1101036e23f847b01ba036c038806d1cba15844558efd114617947258e909dfb037406586150a0139b606c812900de01b4736819d112d39b603680d902f2) (ReplayFast.packedGroup 6 0x16545c84211a8f61ccc1089493141e165450e42118e6651ec108836324ca41cc0d98a1c84231ccc36e947b042205dc09c836920e606cca054211941e084450ec565143908460d985110b2e0f44a1183d5070a0842399c73328f632fc37081b307a20f541ec828d29791cce399947b17461594a4a8a268e67311c3998d3e988f165468d47338b5e51ec5d18d1b19fe06cc372907307a20f541b4836307b24304146820b025204e483683a3144e1c246238bf724ba2154429885d253e0544a15881f106620243be81e91e863c847af818f1e4e4c7490d8637098e17943999352901b203429b54c3851a20cca5648678dc2219a39ec73d0ba5530616b80fb215150361d3872b281952fe9cf9090a97b1c249cfc85510a620cc81a921b213e129c2be8576a49f493c9cf45978366165c95454bb83660f5492e942b293516560d985952845165e2cb925ca97308b411d8038a8f750d466a4595836600dc95485110b2a51ea8bac3bd246535060d986d5068e529c91a857922ea16542cb947f019e3502a39c6ff28e552de2899280a96b0e8c82f540ba92a287239ec8230e794f3e9e794ac81b30b4c06c53f38dce4fcaa01d4030a42148ca0550418e0a41049744a0f8aca155c50754b1866203fc0df52f9a5f220faa55c0c7102a160aa12c347284a400a9b7c30526dd511e0199446a86b32fc36c81b329561bdc954851125b216542cb9177068e0d3ca1a8213296150d695486d90a2206cc37b92d9068e16542cb917722ea51fc06792a90b2a06cc6a0c4b5004a52a269bcd37286a3502a59c335025a0d5aa51c21f294552c60b686f727ba153aa57d0f325d14dce9b994ad8b5e18da3dbc21f05661edc97454ab8366529c36a942307aa008ca4d942b0b360344a54d0cd037d4b6696c9422a93706cca4d54a7836648d42bc942b28b90ec61d8870ea713087c9c482b30f6f1edc4135307866a087c983545fa8be508aa52c6290cbd528e19a9384a94347c423c549f8cbe1c5aa45c1bd037e420e02b81429fbb02c40df45719fba15c282dd48b18ee15644f64fdd997e0d040d983d51fba416c841949aa93b03442cd549b8aee526686981bea0b706cc1f891db01a2416c8bb90a68fc31d143f0549787b20a348de54958772499281cc3412071524e1da9264a923144c36b548f8cca50c2a46c1bb06d1522e2aa8563141d522602d81c0a90f19949df525d87aa49741e85485860a1a7aa2fc0230066517aa41c829107d520618182fd018d50d63318d388ae3188c2b85083a85606fc8ed8097019e034484191d521a645da2b8cb7b0ae233529cbc6650dda1c6a2b8ccbf036650d4834862119a2334c5e983350dce15c466b857d0cca4e5c435886d0f8a215c1ab85230e114d869b09396a8ff0fe48415435a86a3352a3ec4db096951ee25a85788ae306cc2b88576a8f315f495454358c4233445898cd719a61994a1a54338cca50caa3bc28d0c6d51d6a1792a1214151ce1d690a2a8e307ec39b87ab051d0ea61d48398a8df0ef40d1546d8cca1a72a35c023006e111293fc6db0b7649faa34c57d27e9519e18287429923324451254658ac215944f652a5a54a1c1a9d7c6e30b664ebc85054638b6619cc31b4c918ac63242440c6ed11011d1e3a38528a8c30cd43738374a8bf050c0de542b81a650aaa2ec4db0b35224e0318892804f0264013944aa8b351642ab856118ed516e04c802f28455166648855519f9515e37086e70dc6301aa2ac5c1045e177aa29c0631211514626d943aa89f16cc3318636a89b1b9c3728b48a8970f441e9809b250d512604c809b07a5511e0d79422a88b51142af856718ed51164f6855b141d510e06891f6a50f0d3494354418dce1b945db543f860a0ffaa1ec2e7054550ee21084b4a87319949cb52778b6619cc93b92baa7f31bf49fc5437a6de1c72a1acc2528670c14a18d2a3220d50be335869ca85b1384238542b81be07948415421851a5082927c12903791f2610f924f0a4e1f22a14c45512094e3610f86e1220e4ab682188550d7a4e32927c21f255a4e2435dc6bb249d02b602b80aca84f1ecc42a45c78dfa171c36b542584160f3a9ecc34727b2045c1ea542387aa0f4417882a2a8430f641e9541f8da60f3aa0ed0410e09506e02f8446a8331bec36b540ba8161752a0bc0f727294fa633993eb215e4aea3a0c741054538f632d8e3c8e871d0c38353a187f20f3a8d1c3df23454aae955931aa6934d249f550cfa046433a9c3c12d273d1d062e09386862b0c549f4874127414fd633986e90e354fce19a884b246121f6132887ca7d30c5465f53d9868e0f549ec81b8862b0c5432d857115465064a0b83150cb615c425393e92836196454f821f15521b8432c93f5153d4fa632c8a9f043e16bc9f493f2a83718545535419862a196c2b8865b1491505e18a865b14b215c62b89096a82711542ad94130e1150564148852a827216c41785e6a82316b43719042a81f0cd4378873ea12b0f6484a540d86561032a05d2f106b5502637e839aa62b144498a5407825a264aa02c21f2213442481754038e12215440f87c50baa5006293835aa7ff15848174319865a0c629fec6fb08d215225cfcba30ce62e7a9fcc26522a94f6e3718706862b0c549ed93f8a7f716bc99b53f9a12e2964310909715522a8c9fc8629154d4fe654f86e11492)) (q (ReplayFast.packedGroup 6 0x51fe2b98575096a06c410450e5a7de439441841ad835a15d2971c6e125c64242119c233068604d41b2547b8736517e09086d6a8b7509c1cb54478dfe4e8aa1ac13500710d0e1a183450071509e1a49426a857078c0d05427869600e227fc4d509fd39060348e40a357062c8d552a782da152a4f2d2a713c9502e37f851506961b5a6a1d40b1a85428e37f90a2a84304e41b5540b8ac2324aa01cfe927ef3f5c1fe8f728ed301ac3b453b180be11140a1833f08494e7e3e8886ca71f046408d86d6a6f70d2c1cb534d822e06fa998c0a9037d4c5e28c85749a131b8c684507d8b7a195c14e864b262e4d340d9907d07a60be40f291d4a62f16f432b829d0c96193c26e809d0db64bec98b86cf26424cc49a6c29d0b7a195c327864b09ba4d3425951cb87de472a998d2fb036641f41e9937b238d4c8632b9322a62f02741ea83cf035606cc1f780e5005612ca97dc0a906460b2a953c5570aca275a506c5570aca2832927c66520f548ce1df910095f72bec92f4c7f82ce0eb497d4c398aae159450a4a199432158c2ac8c7e93cb30e42ac89e4a25b1b8477a509f8cca42161ef8748a02721ac40f931a9deb14849554e4b8ac215944d34d618ac215944f94d41805a35024d4c5570aca26a2688c5610aae2bfa63dc5610aae31ea687d27b033928664fb85551431317691291bc96432c842ac89b2975f153c8eb8548973712040c74b978dc21b9c6064b91836615e25b2c10123ed2d0632f93c496771c949904b31819e03341fc4af7883e11d239ec4f309f64a9a384c5af0c69175639e8af716762bdc5c88b410e1217545984b419c96084257bc73d175e1c24108873d0e5a2cc45b28b41172e1752384c21116622bdc1a083471736392c3848b79280a2f425cdc2110e7a1cb457b8b418d92527a57bc2110e7a2cc45c88b9715ee2cec5a08709965a1b8427a87091602215440f931c96832e5c5a086e117364fdc5a54b9ba80a2de25a0cb9b280a2fca59dc2110e5a0fb48964af78e7a2e445cb82110e5a2cc45a08b97175e08443968b3b280a2e6457b8b9a975f08445d1c72d17430fb49984b9783662e8a5c8c73d16ca2e261d9923296cb1cf41088b618e5a197c9704b4196562bdc5964b3b97de2fcc57bd38321ae0f64809473d8e7a0d1c1a08b311dea2de457b821f16212bde8848bd08f6f054479a473d8e7a2bdc3db8cc495ef1cf43db8b1116621cf457b87b719961b849fb8b7895ef2e2466586e10e122154429881f106640d498e927718ce185c66147b7974208422eac5d5172d1cf659890850f6e1cf45958d291732087ca0186e11a591cf63db8b31210a493c57b873d0e16215459688330cca4e0c57dd27529591cf62d7873d060a435c5cd4af7972e1f24594473d843e1cf23dbd085166208440d98cff07a20f540df83d9051a027c3db8af7212221549cf87b3175e404459d4af797622d046b08d11043e1b94a0147b784222cc484281b319fe0f441ec83d5051a06fc04f8af70f6e2bec8488853206a427c2be949a95f72cf45c88d0f0dca1d0a3dbc1b307a20f649c18b1b03660f5414687b7170d2bde57d8b6118ba2bdc808942721212bee9c18b650f6e2bea842cb311712332c9278cc716223314332830521094bbea5c8362a5530f7c1ff524f988a31046218665214a42441ec885529860f3a86bc665210b4a8c8484b89a8b606cc83983d107aa0d8c1788b89074651fa5c8cd61060a3172598c21116622e446648e4b8e5206cc84291da97232e4459886c90cbe1c5c66482110e5a0d1c36a8e4a9fbb033c8664f438d6216a277ac3470daa0844725c1b3246a15e42c7809d28fe033c8ed4d41803e050c9774d1b8cc64e3a5c8cb91166208446648cff8b164aa2623c81f27612b9637683df15c92fde77a8f9497232cc45c84be9836633225d1c2110e5a2e7a5c8ccc904222e445d0c729042206cc5cfd42300462d325c8cced03660f5414683d107b233d45c893730dd632ea5c8c66519e12e2610880e10b1e435c8534b4d9fba16a2598c211294a4f12591c26d07352b963328a1d860a50da4dec3df225e4efa2b8c0d10b39114690e85a886b310ec6394211842215c4666421199a232fc4de845104220ccc50e85210a460d6250ec2110daa06cc2bc84a7246a15f4a3d8b31143a441a4dec21106822e44108834128f611442b289bd068e2d343738ba30b5e1b540d98d41246a15e42be84a722ea4c5c3328ba088a351ec108834708a22b94591821f22122fa2572c45128f608441a386d5036648d42bc857d094e2b9410f910917a52b965728b310dce2e22228c21106822e44a3d821106820d1c5a686e7174616bc36a81b3246a15e42be84a708a24c5c5d08619173d17565f6940516510d6610f83590ba92e263848a1d90aa214c41990352436508484f46bb8d76174a2e2c6fb0dae16562e28e4a8423334465f8211143a51eca239435036616541e89069141e51641f88175077a4bea108cbf728f6084466b86e117112fde50e8595294e1424a3d81b320d20f5414683d107b216bc10893f3297e2fda50eca1d197d2e269fb8b22943b50d4a3d821106a206cc2ca907307a20f54a2f94bb07b20fd4146820b143a51641d6808b051618aca584a1da97e2cc467f821f0dca493a2e3c5c7007108461088cd08e6706cc1e84211842251ec39985571712) (q (ReplayFast.packedGroup 6 0x2641eb95b38daa15e2973c09701364b9a8e6c09701364732ad6c01f005e56b2ad8c0fb0f514a869509208ab5f025c04d9134ab5b0c8412454d181ae53429a3c09d01364d1a975c09701364baaaa5d1c50c99473e04d8099239d4bd606b80d5013a026c97a524b8fe2552a8abc09b0132492a426c84d22ae221aad5c2352841113632d844cab53507498d42b985720bac1ea81dd01c9569e04d809d2359569614e8883059a03fc05755a3846a0b22ad0c7110b51567e36d86c50d861b6431782710c15567617c864aab37182c317420183f208041aa559983f2095287bc6e721ee4fbaacbc6bd06a956560d99068a2b34564a8055939106443a859d0b30ba1564614384129c1f12342478e0eab1f07e4ac6c2d504a5382e24384431c15562e2218df49f3703bc7cd9500a9cb03d4a7255898b261692ac3c6ab0b514e8e3628715274556160f285a4ab071b6c22155818dce48aa0cfc3ad033d55fe02a9144aafb1b6c8a2557b888635e2abbd5770e2216942d485932075298e0968a62aaf31b247c655778d861b1c03780730a9d55d62b28a10aae71bf41cf54afa95e497aab8c6570b86192a952c5b30cc64a92ab7c3bf243d55b608b8228a7cb0a349f2556b81520b3aab4c2fb29d510b6216856b0971559e14c83d4aacb03cc89154d5a9aa00e2772c1df1dc9558e28894a6aac30cdc1ab555f80ca03cc16980c6a25344a4891480d8dd6203438f555da63a1584a0e555b8cca18daaacc4e326f13f5e2e18fd6aaaf1ab47cb55558986457aaa9c05701611a0e341920eaaa343cc5204d079a0e156451b554f85c2095a856c4cd21595536074807aaa97072c07c876ea6db134c23b480b8fa2202c1bb86bf0a714a869b6930ea1bf07fc4b9c4cd21bd236e95086a0919725cc465821f11b555260208078a6f30be434947bf83e21e3c3df4e71a6f2062c0bf8f349c7338e40c5817f1e5938e671c81811ce1551e0888156aa8b136c9a15543807a369a894d129061555063c781f2aa7f1074262845caa7b00f403c553b819a0384280543b89a250eaa9cc4a70ae554d60109534aa6f078c0b94ecd8126024476647a983f60a9c3d45535806a111a8a6c1c9229a0552a99c1791d6154c632b93c4aa5f18b4027552d8e4a16a2a95c0f903d9530e08e94c2aa5305cc0b880cd00420232a93c4d9084e11e2a92d21908ba548e00980192195548624184e8a9fb1954a7e551f80ce01a41bc551d8d3a2584384551b809e0a2aa8cc65b059152f63ba87370a1e52f2a8bc11502e1512e0f08172a6d304b49b450238b1a408c2b951bda39646f486a840ca55b15d42bc84db0842472ca2546bba55a1ae435d52ada55a1c1a9bfc0f326fe01ea275c4bd09d51c6e37186730e3510be36885750af210bca3e4b2189b612ca4d4c9a916414a0636e9280a61b19ac93690f3103e0f64420930caa2b1a7498485d0aa2719ac93693090d3d1a169f186850c91530626081d9298154461ec824b072d543e417886eaa1b08f48f1550b896215caa84c1d907ca42a2879d35b21e649b21d0c3a12125478e1d091e2a15303ec26090a8a9d716bc411883729d6174aa83c665298a104417d9430aa0b0c943958410a1cb1bb48724297853e0a5c108515f81f6457aa81c1bb037144de0329136a6ab132c9aa5163820a01b40f29162aa03131420e845aa22f123488b54ff839a45f297fc64525fd53f62de864a9fd33ec41b88fe8a9f703cc03d54f98b8648a2a7bc1b30daa0f42a7ac24f0bd153ce26681f921bd53c632284b4a9df18c434854ed877a06829b1c6ff26c54a869508706a6c70e8c9b15285a50a01eaa75d4ad042e0a3416454e9a4520a74a0f52298cae48a243dc6e910f54b3e25f92cea9cf05e4a734fd78ca63f5a78bc1e51e2d48ee24c923a87631be439283b0930f03a44c350d180ce434292ac72d24a94eae03393aaa1bf179486f859ea9cf0724a5e54e58916010c03c54e38f421d4c03b800704a54a760bf92cf090a41944238017000a4a72966c0912599014e029908e86474904108431386460c4c07254e180a20232a6fc10501161402a6ec05f0889536e14b83d2a45748ac3834c8f98f6162c647419f82ce067a0bdcf0f1cfa05ec79a539381524e4aa6cc099013a15e2a6bc1690a9e527c2a654d5a84e511aa69c3850dad534604c809d01a645dc98054cf82be0e6a013c0990136034c06a91d5004d533612e82148c0b181436b4f9f8afa16927cec1670a9d3e4e7c98f9d1f3d532e0e181bf022e4382a64c05f0285524601c81af28953d5e1a390a29a131bfca4842479eae3422119c24704654a0619f9280a7471a1c32553178aae15846094fd78d06192a7e3c6fb27453e3604c809b07a93bee7e58fd705523bc2775c09d1df53b960f283d09dbb3b747e38eeb05563e3276ecedd054e0ab47724edd9dba0aa47c44f9d8e323e7280dd01b0e3240720d8c1b1262d4c962889324a98f0b9c176864aa98b0f643a454c383b605ba935c04924d552fe1a083649e33076c08e816c9dff0d04a494efb884200e271acf191dfe3bec71a54bd821a055aa58c325059d3c667278e43030a3c62727c17902f6393aa53c42d096552961cd839703c205ba3e3c7c706a915c606685708d2f0be434b549f89be11ca418c6ed1061526e29a92cc873b0e741ca547f8a3206c4a3f947d0af1) (ReplayFast.packedGroup 6 0x11ec88e86991d7a14b423092930bc21a54760477b8ef63af2737c2892a651dee75388e51d76120c25f80f91cde1dec965c80309d139be0c095d91d56571473792caa1e357d47114e8786e23a42472d6212bb23aac03481c511ca3acc0f081dd03ca58b47538ea31d4a4a2c75f80f10122587c7438eb721e258ac83288471d6214ac1428e3f1d5e3ad416a8043219158ae4728eb303ca3afcb1681e11d4607749458ea701e2587c7438eb721e23a9404895d91d5601a40e2875322463aa4b1580c6a1e3133c2638ec121e23ae2b15d5d91d560b54b174e8791ca3acc0ee8ea501223a9c07881e51d7e0784751928b2c5a576475581c5099614d47438e4120ca3abc3a991232c65587e23d849f09323ad475b80431fc23a1a472c8e520dd43c621388fc91cb587c75380f1038a0ff40f9961f2c623a8c75380f103b63a9404881e31d7e576475582e100d207143c587890f1e43c43fa94e32c56132c2f08ec111ca3adab18d61f2bb23aac1b882e11d4e03c472491e52c6158ce13d8ea8ac633aa4b17c27b1d5d42de85b9124ac5b078494d5629ac3e57647558069038a43240488ea503b60774b144fe3abb23aac0e281e303ca3a8c7f18eb2ac5702e406295d91d5607142678ebf03c60794b14d13f1d654b2e1b88eb29fc73f8c75348e581720314aec8eab038a03842be84c71d72109ca93913f03b64b2c47286311d5a07fc14a5627a536388ab12c0f32c4139be0e281e103ba0794751928b1cde3afa862c1e103ba3a9c8628ea2abd757ac7595623ac3e5886ae88e22ac3f3af40c58ea6ac3b09d4755561b8a6a1182b0cc2731c4543168628ea4ac2f09bc75856158a5e3af2af8c4e108f157860f08174a6eb12f420c84aaa53309c4757427384e63ac2837ceaf20d70a147584d3d85f223f4270803101c900560ea806706e234f487590f90f3e005412c4d3d801e00449ba4c8f8d3603ec16882f505e23aac75695e11d52124483595f08c2b0b4417482eb1d563acc0ff837104b21ddc9a044699d82038c06784c3099a133c2648ebb1d6e3afc75c846d08d23af430a85c31fae4a642c585048c2b11a4837858b20aa18546a18679191e34f2b09d60f03e5517e08f945ea16b42d403d5611880a4812b07c17702fe58360b68ea28b0f13040e68586a52f0b4c94b560b85ea361c01981232c161b5ca2386fb04d1582e01982f50bfe57ac13456098a863afa88ec4c1223958160c59124a343079432291a0ac073ac41358ea884fb09f47544ff9802a094a356c4851ff217843568694ab9f01b408180e4aa9f072c16b87f4a8b7024c16e90ea8107020caa74199897e12f42618eb71d723b042fa95268107020cae78eba810706640b3806f097e12f42618eb71d723b0404e84272a4e4174b0186fd0c0e020ca2d554f83460e1c7558e2302ce05dc1b680b909763af46c381a307160dfc1c18eb32b9e3aec25f848f1d6e4494a50874d0bc2553aae7c16702be058cae7810523fd573e0b3816300de05dc1b68ebd1b0e573c71181a3070e0e2c1bf8eab2c0a3adc8f8960789324692aa7d0c32a9d581605c80c50976121c26284cd1d723b0404e80e505e63ab40ff8251216a4492b01c4bb013a12fc26084c31d6e3afc760842708e2021c8e356019d620e1c7555283884a4a0aaffc1e302dd57b616a84bf00d603ec27184dd1d7e3ae404a8ea7039a43ac87495f32bda5402afec2a71d5957ee2988ebcabf303d403d55f79d5e57d61418eb0abe7120c75e55f1854e0c32af7c3871d6157b62968ebc885b528475b4315853a0c5426d842cabd70e04758490181262402af4cead1c530f2c752425784ae418c86180031c515786af195e0abcf179426690e90f3e1174af2c0190b3d578e07d82e3090a42b240bc2a710710f1e16a806921961db43dc81f703fe205c1528ead0d020f2c31883c728455786711827d84fa3ac28f5c003002247aa89fcea3253644faaefd0df1d61576e75782d901f612148568eab2bb657761358eb0abb73abc24284bf01f63aa4020807b0eae200c8af55d984ea3ac2455c1e12bae05b40108ebd0906121c75d88ab1c45575e75895d583324d7e711920b890e3af286fcea7038e07340e58ea51d7e3acc78c927b02ee066429585431c463af475b848721be43a43a8935ea1bf0f2c75687ab0f7a437c755826b04de3aa475781fb252d437e93d854307963ab475b8f190332388c75e84870a5605dc29e8545013201bc6c390df1d82471c90283fb080a0f2475786d7061e1a6490150dfa1be4a4c004920aaba7167c75b55d185123ac2ae7c1991d6157362f28417099a118a2c4c52b0a86162475f47bfa1b60ff40e587bea8cb0b045b245ed8be617b280cc49511f93a6e74d8e8f090a406274dc47d09023a6a648d4651921572e1b1909300ba04faae4c65b0642568a78fc53b0a82083278acf731c8e060c78a4ef7a05e3002764c1830312062c77b4ec39d860aac1538ec89d873b0c1548f1ea31f35cc1fe8d76931f263c0968a4289d703d48c784eaab8f05fc0ad55c5839214c40ad55c380ae0512ae0c05f028956b6ad682ccab7f073c3c281a8a3b303d424791d8aafb016cabe55bd8fd64eac00b845aab770f540ee83ce94bf26740968a5e934b269453255b98da6190c1ea45998b32534407255b7820a53828ffc1a323fe0672adac09d0136))))) (q (q (q (ReplayFast.packedGroup 6 0x24400187531d4a01e409181250a29098e06081d39d4606a60e48ea6834f585c7554127897a3b0475c8607065a049a0afc7750f3e05748c98f76824309a423c836d0a564d0208ec37104a1030606081211d820bcc17c811d023e0f5a090c0c102423abc17382e91d5a3aac0d3879d02be1784248415f834e1e7406081211d5e0ba475582e71d5a07fcae980c102423abc1748eab00d2057c08e8ea5012202f40d386050ece1dec75d80e3006a126423941a7823a3a940af810b0f0206a2090c1211d5657447118065023a3a9406082f51d660bbc75696250216098c30281a6824358940af80c101c604747528091006a074c75f84cf0242388c2ff8eb704fa1784300c49d08e509f6b12827c8bff58942f2827da72a09f2090c15f00d204747528091017a43ac874876d2162003c0908eb70bca167c8318019000e0db423190c90a5605dc0b9412182be04747528091017a03040718121023e00d46c3831b0a2b11ec434431b8eca44dc2f080432be9074e01a81d30986133475d831b1d6d074eb12962102be01a408e8ea5012202f487580c101c600d40e98eb72416579a0e9c54308f211c42f081d188f61d920afc0c101c6033c08e8ea50242047c05e8035005200b405b81d303a23afc75991c72ba20bd47608e231d56057c75b830fa41642b20afcd870a86418423c40c19d4e0c3c75b80c11d8200d40af84cf09863afc75d831b8a86581a139c0bd0635057e08e8ea5038e09cc7558069023a3a9404880bd005a00a4007815f01ca039c18dc601018d0c3e0608ec1005a00a4007815f01ca039c2ff8eb304e63aac08e8ea5017a1794266851481830474090811f1b0e1e1c06095b90dad03060af87850d2a1a64007811d023e17fc7598787005a00a407280e71d4a02f4085839307aa0fe41fd831b1d5e0c3c3dd8781110e3afc2a280c08f0b361c08e811f02421e1c4558eb90bc247cc3c28eb6915719141ea478782be17fc7598121023e00d46c386970bc247cc75b8785096a3ae23c2c02d0052003c0af80e501ce17fc75982731d56047475280bd098a145628a809120c654941b688aa8f070e0c758415f82be574471180f320dd057e25d85ff1d6602f40af8eb10706437a0afc4bb04e63aac034811d1d4a024405e80c70eda43ac3c290b121d21e0c760815f09b2134475b8ebb0bca579425d95f308b9057e08e8ea5012202f425d82731d5601a406387850f063b0487590e901a217fc759810b00423ae44438ebf09be135475b8ebb0bca107489c845d1c4611ec455815f01191e0e08584e30f0518063c286008f07221c75f4609805200b400780e70ef6039426b8eba8c0b047c08e84cf099a132475f8eb71d7241c4a934601821606a22ffc11d07b20ade08f83d084e757bc090811f0066361c13482731d6e180430486d684e7361c090811f006609a405f8ec1023a3a9405e85ff04e6388c30282b703a63afc26a8ebb0c8309c4aed460581e64a6215bcd87017e09cc7118ec1099a01ac04882b70be117feb0c802d0052003c07280e71b0e048408f803304d202fc76084cd00d604747528091017a0adc28a85f1a1920104b014515838e3a9a15bcd87001e05dc0b986fb0be21b5a05ec2d1056e3b0401980bd0a2a17dc1344515817a585c75782d72bd50cb601a80332426181c320834b06590ade15b80bc865b511caf842b785b24a62093c32d0d2102fe2ff8604817b0b44014802d0066003c75582e305aa0b6c7608eaf1d5a02f407280bf05460c9c93e40bf9d560b6c75682e11d660f2c01a802d0052008494380bd05c63b04019800f1b0e190c05f8ebf018214549d28545024d03068d085190b3902fe75582db1d5a0b8c76086451d7218c41708eb307963a9416a8eaf001e00b416880bd2b9e388c75380c50182042c01a88870f061e1c3a887fb103212ac2c18009083a14ac75b942d1d7a11ec63b40bd9d560b8c76084dd1d72138475b841d09c63afc01482db1d5a0b5475782e11d66031405f80bd021600d4010802d250e0f2c75288870f061e1c3fd84ab0c620adc75481f90e6e01048785105839a4472862c4c3099a132475d8eb71d7202744244fe389860b948754fe185da441263bc0f1031601e2472d3ab08b5093e8588f76801f588400788e51d76123c75e400f91ca3aec3bd800f09823afc1278fe31c45093e75e95d91d56239475d800f09823afc0f28eb303c63a8c1b88ea703be4a2c3bd8181218a4532007c8e51d761dec753800f1d6607840ee81e51d464a2c75f8fe1222a3af2007c8e51d761dec127800f1c4631dc75395d91d5601a40e282e1018e1e3c862962303e547f6012808ca18b0ff4afb4fe183023af263bc8e51d761decaec8eab012202f475281db03ba077c7518eb31d7e585400a400f9d4e239475d877b2bb23aac63b80910006003c75281db03ba3a8c759817f1fc247f263bc8e51d761dec12795d91d5607143b282e11d6607840ee962d1d463a9494591252b7e1d4a3bdc0f52c41093eb10877b2bb23aac170824f1d6658b485b90c48ef717843bd8eb701c231dcafad1df1d6931de02196288ef757d43bd49ed88fa47023bdc8e51d761dec75181e31d7e3af42d19623090614b44f6816518ed57d64728ebb097e1dec75181db1d4a02440e295d91d5601a475380f903c23acc17090eb21d2078c75f80e101be) (ReplayFast.packedGroup 6 0x48c1e3846301823a8c05e81a90331048e23180bf1d56049c75b80c11d4602f40918159024a3b042f280151d660bac1788eaf1d5a323c2488ebb0f4a1fc496895cd1d72411c75a415981c6118c05f8eab04b23afc0938eb701823a8c08580b70ef6589475d8eaf02b20bb4173815d1d823ab43bc85e5049d049623180bf1d56030475180bd02160be41798eb31d5a07541b8915a8247118c05f8eab04b23afc0af8ea501823a8c05e810b0ade3ae404a8123024a3b0417c8eb303aa44f2092c12302be3a9412c8ebf0ade3ae423180bf1d56049c75b80c11d4602f42f2801525aa3acc31982f11d59048e071846304b23afc0608ea3021602dc3bd96251d763abc0ac82ed05ce05747608ead0ee61fdc0af8ea5024e3adc2b7884f1d7102fe0608ea3024e3adcafd95d11c4602fc1748eaf2c4a030475182f51d6607541778ead012602f40e840bf84b23afc0af8ea5024a048c0608ea3017a042c014802d0066003c6c383c708c60f5c76080bf04e6138c13480e506da43e40ea8eb32c1606dc2b843d787ae09dc71181270c823ada231c1271d6e0304afd8ea2880b15bc25943d784b23afc1e381271d6e03047518029005a003c75d84d51d4e03940e481051c4605fcafd82591d7e057c75281271d6e030475180bd02161fac3b4809509023ae475a856f208d0f1e014802d001e039c3bd80e509aa3aea12cc2590507576475542599d4e096475781271d6e0f1c76085e501823a8c05e8eb107ae03c414143d783ae14d40cc43c784e60f1c753427382be3a9401a8272878f096475782ed0c12030475181d7024e3adc29a80bd02161fac0bf953305070a0c7114259ac4258940608ea303ae049c75b853502be3a9405e803503321794760825904e7024c04a8ead1d72137432281b7097109660608ea3017a075c0938eb70a6a0746085929b0fd5066690c952308c5057e01682591d5e00a4b1281d102be3b040d281271d6e00d40108273098a12fc75c8ebb0d564bfc0cc427384b23abcb1280c11d46073c048806704e509660af8ec12bb23aac0608ea3039e02440938eb7017a042c014802d001e0bb430481d101ca573c0838e231d4e3aec0bf84bf1d62526c8688ebf06da0dc4b088eb283a3057c76080c11d46073c04881271d6e019c05e84bb09ba138c26b876f1d723afc75d87f1083a14d4af9845a83334a1c1ea415fabb23aac0608ea3039e049c75b80bd0bca13340cc81d11d5e58940af837104b23aca0e8c199024e3adcaec8eab0bca030475182e71d5a57ec30a4199824e3adcaec8eab0bca0304751810b005200b4007819901ce1dec0728ebb09aa134475f884d1d7106660938eb7099a576475585e501823a8c0e7809100ce02f43b6876f21621fc40af81991d5e17fc2cf8e230032001c2318151219106660608ea32bb23aac75881271d6e13340e780bd0122019c3b690b10bca09e49a98ea882bf049c75b84cd01823a8c0e780bd0122576475585e520c505562fb8ec0824f05540af95d11c4605542f0812701823a8c01a8d8706e2066475980b703ae073c0a68ebf1d4a137c091812507963ab424890c30e9a1454892419981823a8c09383711d6602f40aa85e1033209641b6800f1d620744757840507f107460aa83c70bfa180c27080bd2c4a06642f095d11c46240475680c11d46049c1b88eb3006a0084014802d0066361c1e593a51d4a11c404881d0878f02f4b12819902aa17844808ead01823a8c09383711d663b041eb83c7012238a21ebc1550bf217bc7608035004200a401680331b0e1a6c75d93a52c0d096617582f11d5e3ab4b12890083335884060929b033202e406184bb02aa17840608ea3017a042c01a912508f611c4295825902ad066606180c11d46042c3a6877102ae14ac1eb81991d750f5e01a84bb0216030c0608ea30e9a1dc40ab852b093211c2196ceb3251a3ab20acc0c11d4600a4016800f2392041c759914706e23aaa0aac03502aa11cc1eb80c11d4606a401a815508f203040ac8e2325361dec239847b0a563a8c0858263a16e055a0acc0350c0205560608ea3017a042c25d84df09b2134c75f8eb91d76075c04a877b02aa0cb43f5415581823a8c26f96151d7d049e0608ea3017a042c09384bb09be13642698ebf1d723aec0eb80950ef6585487c4127ac42049c7579625006a055423985e108e2030405e929b02b2096683294e302bf17ec7554127824e3aec01a815508e611c4014802d001e057c08388491fc243542344127806a055423985e108e2030405e877b1d7a5744711826302b24a6c2478eaf0ef2419409390b10ea63aac03c800704b1098e01a815508e23af4060815920ca4a6c24787530ec90556060847b02aa41943a995d11c46098c75581271d5e4a6c3b2d6252249049e016800f1b0e057c1749147109243140938eba84c75744711815520ca1d4c3bc90b108f602f430282631d5e02e40af426388f602f4131807a8c0b53ec131c00704a10556131815487af126475d415981823a8c085852b253605620aac0c11d46042c0aa832daba2589a13ed1eb20c5057e0608ea300ce02f4085803504fa0ba417582e71d563acc75681d50126057c875877b1d76126423884730a56178499a87771eed09f60608ea3017a042c01a8029005a003c6c380e52b9e039c7118ea702fe07240aa90d120ca)) (q (ReplayFast.packedGroup 6 0x3adc269831b0bc211cc20a80151d723b04007807304b2093c94688511d590c6e00a8eb91d82049c75b84d3001e01cc1c48259049e4a3475686332bb23aac017906f05aa12443d287d922a21a0212cc0151d7202540938eb709a600bc039906f2bb23aac16a9625001e0c6c480825906590c6e83795d91d560b54b1280151d720254ae88e23005e049c75b84d3063617840928ebc84b300bc83795d91d560b54ae88e232c4a0194016800f2196418c003836d06e2432412c8ea2849f093c7594389824e126475b4015824e3adc20281271d6e178424c8ec107123acc0938eb720ba00bc83796252bb23aac16a852b002a3a8c29f842709a657447118d8710d20f1ca7188150b110f1e016800f02ee05b41bf8eb08713049c75b84d300e65744711906f2bb23aac007928d1d5a126492b85e10712124475a90c300861d34a7d848d1d7900be0938eb7078e3aec017842d1d82132475c84058932495a1e3c4051d7e41bcaec8eab05aa5894ae88e23078e056475981271d6e01cc26184bd1d823ae404e91c6885b003c0938eb700e600bc76084c91d72436425d906f2bb23aac16a96252ba2388c1e381591d664a34234849920b900be2028ebf20de576475582d52c4a574471183c702b23acc0938eb700e600bc8e34405a0de576475582d52c4a574471183c702b23acc0938eb700e6003c26084cf098e3aec7608eb905f243621e3c1271d6e00b40078405078e05ba202c1271d6e00b4007808302ea0f1e2a18ebf0982133c1e38eba87af0db4016800f02ee0534b06430f8bca0f1a093c1271d760c3c1e3c0bf1d810c3eae88e2320de576475582d52c4a0c3a093c44f20de576475582d52ba2388cb12800f2bc6049c24284bf1d823df42f083c71d5a026c17980e500de3a8c1eb8405012a21e475c862b1f2d101603287f521d644dc8a1874d0f3e001c892815104a10f5e0ea83d71d650f1eaec8eab2ba2388c83782d5097e58942428f7d0bc2578c760844f024e07fc1e38eb30d2e057431887ab05290f5e6c381d71d7e46c435486a30e2d0f1eaec8eab03fe024c25f95d11c46121483782d52c4a0194016800f078e1fd487591430e9a1e7c295912504a205dc1b8816f1d450f1e25f95d11c46121483795d91d560b54b12802d001e075475183c704a21e94861874d29f64494004817702de14ac8f743c783aa3a8c83795d91d560b54b12836d2bbd0e268a78fd728750e0624295f886fb583c75342ef83f20104afc82270f321d52176c07301ca00c42394273ab32010485a425982ee05b20fbc2d921d5067625f81c90302120c298819d002656f20cec1810906072429888e4824f3adc75595ed1d82578cb104121ac2e3af424784df00e201940078d871d5e049c23c85431e3e3a8c94d87650e9a1d443b881f702423a9404c819d01c907de3bd82f505de0bdc7598ead1d8207540498fe2824f107c75a8043084e3ae475e848f09be1dec03d84eb0d363b0417b812683a347e475f419d833a00b40078eaf1d6206dc0bb929b070e05b20dbc26b1d521d543e0874d21fa06dc75981f71d460e1c0e8424f83963a9a0fbc74d21fa06dc759826b1d521d543e0877101a2361c0ea81d106da0e241be815b0a5614c421641d1a0523ab47e08ea6836f033c1358ea9070209a481481f7252e3ab20ced60302bf0104073807a82bb0b54b12802d001e1d443cf91250c0a05dc94d836d02d9056675181d5227d049e3ab88030e9a1f9425e91df1d6a010c275841922be12ac34c94ef1d810496243848d1d6e412c75a41238b7a177a05fceb12c3a41ac7578eb11d4e5894355806905aa0a2413f8e231d5207e475e818b22461d343a990fd21861e3c12981230bc23acc8d892971d7e3ab405f8f971d71048e0c580c583964572060c41f203102fe0e692c8817b041c7f040b99d4e388c0bf80b90186031405e8071017e3aac7578eb101823accb08836d0f45030605c80c300e24e9c75540bd805e003c05e82ed22c900be016802f003e00c404e8eb9098a3adc2fa8499269502fe0bf80b9018600b400780711d5620f4724806306da3acc89292050ea60fec3c79612817b3a9c7118eaf017a12ec00780e5017e3aac0608125024648742fb869482470db47538e23017a052406184bb001e166c091852b25163a9488f95c6824b3acc1fe8e2302fe02e406295dd1d5217dc89490292bf9048e25d889d1d72131475b8607024a1a52060cea71c4602fc75584bb001e02f407281490246030444e8eb9098a3adc3039199024b3af40ce84f90c523242060c00f251603047524123801e48742fb91b0817f02f40bf80b901860314016800f107a3924758836d1d6648141fd8407017e4a2c75280c1243a584c8d8878f01b71784a7140c1818612ec2cd852b223e211a05fc4bb001e03940168d87079202fc75c84c51d6e03042cd853b0a8247cc36b87170c7a4d12060d21d038646c487691f2817f070c11440bd85ee0be47558e491d6500b601a81271d6e057c752802d0976132c26281251d7d00b60af8ea501823a8c05e810b005200b400782591d7e118c09180bf1d8209cc27180e502b23aec8b881051d4e3abc711817f01b5056609182591d7e02fc7608273078e118c0938eb701823a8c05e810b1d4e072494e87eb1cde388a092c4051d7102fe0938eb7017e3aac2f282591d7e) (q (ReplayFast.packedGroup 6 0x6e21c5d1f108e90e26394925a870f09947ab43858b1e06b21bfd41d0bad0df61dc942086cf195c14e82cc868b207c3e2931f0ba50cb669193c71a3d090609e82408637196c11b93c0861f04f40174283a7de422c9df427d8d0e46fa13cd1e300ba0e8209dc33f074a04ec1b3426f8dca1b8c37386e10dbe255467d8bf31a4e25641378a2102ce099481f83ad0a9e428c236942701020682137c5650dc21b8c693861d0dc209bc69186b9191610ec9cc418d8e1606343be885c84df1b8437186131a4d09ae11a94b484830904017425989ca168a12bc12d14c1093e2b2855919f906265078a2482f705ec1278ef9031238ea127c18302fa38ca106c72d081d081e74f8ea10e323a220fbce9b09163a520e9c5ad2a2907467388f14836f0d1409a92468353198c34e41a78cba177a0ccc66129f9057e07b87b882ab48d40aa8b9082bb16bc9f94159866a4da442a903282ab3b94a2e412783ca166a092c657053a193a090c385080e0fe206dc6d30d960e5a05cc4c103b21fd2041c1172a0501de07b81f6805b107ca6e401581f24772008c05b1dd5003e346869509ba193a003c2831d62001c16a82851d5d001e00395d1001e005408480771d723a9c05c8eb700223a8c71180db1d5600b43a687712186126482e92570a5617847fc884680ef004475195d10992131c041402d9d4e036c75580111d465744711817f001e00540848121000e02e475b80e700ee00b424c80051d6a412c71f85e10a56538c832884681b7580c0088ea32ba2388c0bf800f1d5e005407391230e9a43f406d80191d59036e090800701723adc2fd9028801f048400380c300223a8c00a80e7019e5744711800f020e431475d8ea71d82130406d817f1d7e3aac7589611274e3aca090c00706da048475580c300223a8c00a80e72ba2388c94d87a282430db405c8eb701860044751801501ce574471195dd1d52036c75d8ea702fe448c3a6877102b614ac8a940db81723adcae88e230982130c75f8ec10c0e048205cc0111d46574425f84cd09963aec041cec101723afa017c34106d1001eb11802f000d00660fd9296800f00640038eab0106005407395d11c4601942f8400780225744711929b0032004475180830352001a017c01103a5001e0178eaf00223a8c00a80e701a2574471180650fea43ac8648e410e9a1e7c003852b224a094c23d84550bc211dc75b402f803200bc041c093012257a2017c0111d46005475381c9020e3aec07395d11c4601943fa874d010500b6ae88e230086005407395d11c4600b4007837d00ed00660088eb3002a039cae88e232bb205647554011aba2388c753801103163af2008c15501b6430c00a8019020e3aec01780e701a2033cae88e231b0e04941b686ff024e3aac18f90ab1d5a0d1c00882e31d82420436b86ad0a7e3ada008c1271d56036c861812506da42ac7568015003200bc37f81551d4e039cae88e2300ca47941288ea9002209e43fa9003038e38a20aac0150032041c75d802f097e1304b048eb6824f57bc092c019034e003c016816d01b6204400a80191d4e041c75d802f0a56039c06795d11c46049475b85431d7a068c75f81cd25860ef413c83f900fe3aa475983e107be4792092c0db0fce005400c8ea7020e3aec017852b01ce5744711802d090a12fc949950108c23b0475c85e12aae3ab416d8769039a437c0e840db8e9a005400c8ea7020e3aec07395d11c46020e75e848f2c09006675e8eaf01063aac16a95d11c4600540738127091e3aec00c8ea7024a1e3c0c580da824f57447118eaf01063aac0ae878d003300bc00c8eb70a863afc75e8eaf2ba2388c00a80e71d4e062c0e681f31d620fec1fe8eb307062cc200cceaf01063aac16a802f0a56049c3a687e7218605540af830f04a6006422f415faba2042400a4155aba24d7a093d5d11c460054073802d001e049c0b681772bae4492093d5d11c463abc0418eab005e14ac00a80e7019603240168d870dfe049c75f853d1d7a121c0af807b224a3aa402183c7040e4a0c75a412785aa132c09381cd1d4d049e00a80e72ba2388c0328199061e3aec2428126810700b400780832bde05b2093d14300060e02041c02f002a033c6c3816701063adc29f8547041a17ec134408382ee005407395d11c46020c3a691232c05020e01781771d5e14ac00a80e72ba2388c3f38eb12baa09ac75e8ea9224606dc2f08461099a0552017c02d001e05d4b008127005e3adc00a95d101060c3c0844083824e3abc16a95d11c4600bc75b802d001e05d40b78083002a039caeb8f7c824f00b40078175024e1e0c7594127802a00b4007817502de05dc1b680e72ba2388c0938eab05c24794b194127805a003caf78174805f00b4007817502de020c0bb836d002a039c06895d11c46361c0178ebb020e3a9c0d18eaf070e0e0c1c5837f1d563acca5082d50396178412b402f9d7a00b4007817502de020c1b6801501ce0344ae88e231b0e123c0178eaf1d4e068c137838307160dfc7558eb329420b840e585e104f900beae884e5002a0bec0844015802a3aec01795d91d5641bcb1295d11c463af4247815d10e902fe021848b2bf1005605f81271d6e134c03995d11c4641bcaec8eab2c4a003c12c824f251a3ab418d85e120963ad402180150ff21d443cf807707ae42aa00ac389024e) (ReplayFast.packedGroup 6 0x3f52728c7110825136626c956320b9393e04780951d9d393604c903d1c660f1a230c4cd08c1221e37288869c8b12f4274911301413426049808f012a3b8a127cd0929a9062612781889c7f3cbc1fe8f2a9c7714b47984e338dae38be28c8517007138b6383885510661c8415386368f531b8c33193db1c525044390885b0f521d1407d869c9c531b8c9524e27824a137491444fb89f61ada131c18304c5389614e91349a7734dc69d4e2389ba53c26d3c1d506e23a7408e4d87812244aa67ecc6d08763362647c0cd01c21412645d02f206e4efa623d0a12442513a4acc95920b12e3e2ab8b8e84af095c4d04bf3a50e49725f3d42729a52c8606b84af0aee15e48e386d10ca12c5e2c6857694c7024c16990ea8d53041c28246a78d521a9a428c85122925402512c3a321252886897935a94330a6c2e594cc941f021414549ed89f2182a275c4eb0801154e23985528f3745cc86e879a93d71dc4a7344b389ba12ca4d9c1811c5d268e2009111220d261e01a802502892566a4f93a8922b24543c645518aa2529c2a74955845608dc01c49158eea1e0a480d0752b81239653189a2915714442a642dd85c20b747d042f7a05209a417b94fc913b047caf048878dce1b845f34785838e1e12351c6e90d450476170811c90f3132cb0d419d81f2067243ac1812b891a16049955e82fb194c3424033806605f22eac5cf0ba92146262939087171b141c5484f8e5a1692426c4bf13d9211e1dc95aa907b03a4a9e4839864a54623f8c03d2a991fae2969354803f00c400f42478e06091a3edc65b29611a0e32986828fb3023c766405380da014a3ddc34b28f51ede372941282fb0084a3f407f831601fa013c17d1c9d007e00f8026848f1b8412347a58c0a28623d1c6490c9e1384812478780ba423a3c2c0eb03d91e0e0e79546814b0aa4052444780b61084223477b83ba4a323bcc181222907de0fb8e9b090e120c23f8e8c83ef07dc3bc848d09123a4a3bcd015091e3a2a0fbc1f7202d1dde9be8ff487171b2c369838a8ee7107c863476d860219b434f418d82a206323b4c6db25ed1d9e33093608ecb1c94387476182de0ec40ba4721a5461c1a349c4e30d25053e33586e90c0d052e0a7814b217d1bee36d8e7e8d73157c3db41f783ee407a357c5270fe51ab610f93848d531aa46ad86731abd1aa6332866b1ab11a9e6ae8d650cc6358a352c79d0eb645ca351c5b30ce617a234bc1cd0396219a343c56514351a062d693ad2a1e2412320c665188e4c6a30ac64f0c92182617986948c0f4be434e41d38cd6074a302c5610aca155c4f54603812643fa300c2a1042916ae0d994228b373d74792817f1cb5151e14582f504d1145639383b706c61b3c38744eb8fb60dd2228c66b2861048e32a8122870f20844824293843e207c3e295970ba5099e2d586b925e6192a109c2f903ca06fc04c851504261c44133845103ca151c0df426784261c5428a859b04ce070c17c81bf09c60e1c149889d079647121c3c1b30ae10a4e36187110e2a1b7436382f909c6162c1e591c5267212cc9e495a10a9e041c0cb8412842714542cd81e5037e099c0e1811701320f6427186610afa0f2c0d983c90b3a3dec396838726461bec14986d72ac616a4272810709ee13ec2099559024a084c66590790e41084e6659361162e31c4678821309d6281c2b18edc8b8f0ca4209451583ca06fc28a85478366440a28ac2670e5a1454ac391b08a2b151c1ec86610c3a14522a3c57d0db2245430d838684cf07940df84e3240a06cc0d781c30b3a099c00e854726c6050a2a3c1e5037e06cc271859d04ce481437f806f068e01c41d6839a8a2b018c9e68749123d0e1e27191b107121a5a133c2f903ca06fc0d98f7b09c6026413391b10d2e1ca490e95a124b5099e2cd920509c607940df81b30b3a1bfc0e181af068e02642e3871505261b5c29d82668527165490180510d4a1a9c084426785f207940df8099240a06cc0d783cb0386138c2ce8f7b0b36171c1a38715296e0e1c590871301ce1bfc295853d0b52458c08384f709f64ec4aac86310cae099c01c803b00ba17dc2f0836d0736186c28a82930a8e18047628ec31071151e76a8e251db211b476b42938526151a28ac6050a2a180a302ced10c023b1a28ac5470a2a369c7ad89871ec914567228e690a2a060472589b28c07394c7c48f531f0e062c88b42938526180c899851505523b747aa8e39222e3e2a301ce511f063e147a8817f222d0a4e15581fb01421d8414945478a8e02843ae87590f3e43f430191331e360a4a301cf1d2b323c8a300c1c90bae42f40ad45d782fe0604716426784ce4d64871839a8b8f07940df81b3240a138c2ce81c30796171c2e185d70c9d17fe25f929c8be307240f645d78dfe529c99c84b325023e749e445c785f207940df81b31ef6138c04c937924824874ad0459ba5ba471a2c4c17f1c99156635786a70e2d151e04f8ec31e3a0ab47944515813e395471344f9a3e211c2275c36121c24d340a044c7827a04d42ca44bba0264e5a25cc665295911b6240846c8953131c2544491870212fc8104479837e015c0de41c180ba01640e0446da4225402234c25d2145118e08d93c288bf16442d184d30a950e1e1d68386885b45ac34b83ce880f195c9304405867e4a042e343d7a45a090c0d343c7822e)))) (q (q (ReplayFast.packedGroup 6 0x321c5b5891110fe43dc3a1883128c2268c18481c92729243e635801f0682319c0d98eac84830d04120923d035e243a756ce9f1d6e165c92e8ead03ca222c2ea4eb783660d0474f862703ca4972455c58b11553ad625886488e971d2c3e14eb38b4a162c6114eb18e5a1042757c58b109d3ab63d28139037922b633288ac9d573aa442783b50b161e92754d2df126523ee47d8e98979b1c1c88386e717993a9e18292a88d131a2434580e4921b24349074ea386220c7c072431383560c4a5b6ce391ed52c0e5b687c916053a6e12f93589d2b0c1439049ed8da21b544f64e7f83ba06f24c5c329131527be63c8bc513de05441d98f349c9b085c936401d803a39fa719c01d1c9938be00e8e329a7b0074717424f803a093a3c3c01d0f0d255600e8954964300745904be7803a2f9a5f9c01d17e51e8e00e87a28ef700743bd4319803a0c621ebc01d07ad118e00e84628b2b00742ca45c5803a1712263c01d098d101600e840484fb007413e4d1b803a34f2008c01d002102f600e80bc8573007415c49bd803a48b22ccc01d0b31262e00e9160862700741894985803a4ab24bfc01d237925f600e949092f700747754233803a08ca4bbc01d23950d0e00e83428e7b007439e496b803a509a4a6c01d2971251600e9286927f0074988493b803a4a32499c01d24a90c9e00e8326925f00748cb4929803a471a48fc01d239108c600e8230923b007482240e5803a039248dc01d207500e600e8038923322141c485d4922f0d041dc9262921f1abc914490da0ba182a475c6dd24b52386a9d85a69167085c1be48ad8e8a55a434f48a98afa490a092c29d283e0492451c64707a92286a7b8b9091331b545c848938772417a446c129005d222e00e81b326d648d409e8e7e91132104a4247e1803a38bca8580388deb429c9f3863f212d1abe00e917a8d4304cc22546278482032a225c01d25dd0fae00e822d2972172471942e59c561f84a424199815238920bdc28d0331032e00e9097246a0a64717407383961c8446d82e5098603e41f54071803a04f4a1a406f822a05ba014d45f02dd00760148071003a14544948071003a48cc00e8071077e01bc2be801d1d4e3a8c44c850b00e6189c4494073803a3a9c75188ad111601c41d5888d066a1c9c38786f511461b7c45493ad10d6212c2d68623114101be494884f00e100a6038801d077e00a2031c4811f7100ae2d98d1a805301c400e872710890076015801d0052112c31280628053032c1428029019601b613d905e8053007435780290286018c0658071063a0cac17d807300de01b4252817b09ca187431288a91112228444588a30d42087c984926c8abf1cb42d440638d5e224c9e680631d35063620b94f281bb157c0c640cb80e201bc03694ed121a22cc06594530c562384038872d109e10442be83d91d320374038884f00de01b4014801d028623ac71a8ea881bb01c4427858b1995032e9e688b309ca01c406e80cb0c5618744c2897d0a06213c2be93811315243603883b3121224a246ec243059d23367fb8fb10bca4012459d45300e601b445984a50056007422548b38c4a514a031c07100c60ef41d383b3112623744668159121a243c4598cff12512426396841291f715f442741f5829a076497241ef8cae192a05bc1f5016e07ba479ce4306e23a22475c5650aae22623b4c7290ed1231e3319484917f430c3a694fa912f12fc22d47678602234229ac27f005d0dee2c5909884e70cd437683df277e21ac43689bd0f8a1f44886837680e3018c06e80cb121224bc4638071122e22fc280876680e323cc44b8063121224bc46386af0c5a09fc30e88a3126a25f43b384e506f6253437290330abe236c42d885306020c243a290350d3a01c47b1897f1d3219bc90483e320c501c6039806f00da01c474a85351c8501c6039807100de23ac7df8f3d1f32054413948eb80e201bc85685351e4d0dee1bd857d12fe01c403788ea918f246c30e897a917f186c30e891c8ecf018c48488c7117e23ec48c87670c3a247a48cc61d12191d9e039806f06f64ea42be876691f701c4037894d06f615f44bf88eb9d320f6447d936711d5231e3098625122d22fe49d88970dca1c1c42f87e3050a242435788bf0c3a228c4998897050a242413f861d118e220c4bb48bf912e1b94383885f0fc60a1435780631126246413f8933110622fa49dc6e51212514c039806d094a10cc955861d12d524be48480630c3218ac48b4909921224fc31694529213514c3128909125d24ce479806f00da0c1471c8e2a921324cc03189090c5624ea499c6990b9e1c0c2f0862f27b6215440f85ad0ba210cc42d874500e601b425284e5285e2512470c0dd0196140a357c897075a1aba468c6e311a11abe03186af1211234633187208d5f23847568eab0c3a1894468892f0dce1c1c42a87c521121abc4994ead912e0f0c49f4eab8772225e74d8ea7112d3aa62be886711593a9e037806d03413a967f48f349d4705dc037806d005200740a1817a9d3f0d043994e9d8e523a2a74dc06f00da0742749c5ad08aa174493489049d1b085c82f4e8b8cb64b823b3c07300e21d9c9eb4e7f8daa38bc738c2a107a939be02f94889cd30a7491e83d30da60d1c0f290e724513956136959a832707a488d80f30325394e7298eef01f63b9a729c0ed01de) (ReplayFast.packedGroup 6 0x2af41bf89ee922324448224a6d8b5e3a348214911a07a155c29092ab1a15159e6988373922210142f08a9306e62d842b34373972e41ac38288551066420442f87e310a61f3453685d51aaa35345fe8c4d145a340c64593cb07be4aa40a886790d2e07a4843909906e529b65cb906b0e0a214c40487cd157a30b455889a1158e29d45678a6d02a2322c9e583df1ebe0dcc33c867b0d2e07a4a924b338b5e4aac28e873e9597455c6414a93880a1c0c2b38a930c3a33fc4f785610baa3482549cb970e062af430e89ef14db5574563456784222a921bfc43b06fd10162b38a6d0746417c8ab83a3212608b419f86fd04ca0d2c09d90f50dba10142ca8e33284529e62b08557190129b64888566942b52dc8ab844a92230cfc37e83a304ca0e5c1cd81e122ae417c0b78169867e1bf41d1826507361b740b494b71299159e30e870313de2ccc44385670772244450a8eff20be085c5368a73978a2a8a536d33f199928561a094951739244644383b90682417ca4a82170ac21c1442a881f15964ba455f45679666187438189ef0dba29b42b389111526221c3828a79142a2fec2ea8a72942b216c3a286651cfe2ee4a428ae692231c0c4f7856712223e746464567910e156c2b38a1b1422285473f910694db2ccc30e870313de51141088c8d122229e45364b338c3a1c0c4f7915719061584488909110aa207c53c8f7d0baa4c745394a79a122217c3f186e114f2175473f8a4f1d4e2a1a53cd09110be1f8c6918b331d4e312a488c9111802175453c49118dce1c1442a881f1222175498e8aca92231b9c382885f0fc62cdc4888abe9ef7084454e4d31a2ae3daa0c4c5a90311348e9c18bad07b23dea488cc51060a24446914b9d94d22a8c53e909f15512ad6396884f0b52164c2c884f7123625dc18b8eb084bf41645d3421584be08524adca2b13ba521c518412b973a256c4af8d3122124ddc025851f02564fcc2dc85b70e621e4c11382a5156942c66138ce1175b19946454b5f97022d7ca438baca1573e0c501491192220ffa84ec5290a1632d284cc33b26b9423e6a68d471aaa422e3398c8aa1032604911897096c30ecc484831d16c141e69948b80a0e314a42858cb8a06f068481b95e08d430ee435094be842b0a6410a506f8aae2aaa836c5110b164ff2835c5570aca285a82ccbfd145a05646815047863a2a3a822c5571a0540f637286e717c940ee3328d4aa06f068c08a81a0a06728c44e483df13b93a6e14c8e9aa04b0b549bf431b81560c6a0dac1b5204a15dc36a8ee4a04b06d42bc502182824cbc787501f9dca497280cc1651dca152a7f0c6e31fc140562b28a30a027159451c5005868249da7fcc6590db648ba7f1c343047608b47f14fe9928a1cca1a1c36306d604f41a1436980e20da27f1c07106860d9264ac34120be48941e749f18c4232544f885650ba93f8637286e717c53f5e2b885a686fb08f41be4fb98dc21c727cec3b31d513e661ef925e9f171f0c3e690769f130f7c9b94f8788863fc27c2d02f10be1f8c64584cf27964aa40e6815e9f071b9c19a909c956b084455a4f7d94de2fd467f8bea9ef72a0c7bbce9f18793dae1dc86dd0682417ca5f822d047604cc2ca8c189ecb0454aff4f63a2d2070a7adc23d29693d5618e89089d7f47ec9ee8ebe9d9b3aa47664f53847e08bc01c4f51a7d615f4a9c48dd8cba237279ac07114493cc636d85bd28153cae0b183f707293ca637f94d69e4739f478781851ee53c7e9a289289e3b16fc4ac45cd8b9a4e3a78dccd924ee336a78ac5572ae9284e2b2855714253be62e6940a9dd70c844414ee7842217241274ee387da503276ec16f07353b5e36885729dab0334a4e4ed187ea0fdc072416f867e0e0c0b7811506c931e62ab8c78833704dc0cd49b98aca15844dc4ecf8b3a169a343c5570d0d3b360a08f0e9d8f1ef41864ec583ca0392761c91b0b513b060d8948a9d7f162c98a4ebd87da103a202c6fd04ca0eb41a586dd027610121a5c34b299d3aeea61839e9d7351a42b94ead87b22592755c3ed074e21f21d2c7bb294904ee11d813a84630cfc98c83a504620d8a641c3b3297e0d04836822d047629ec36e84631832171426385c30266323260cc46328312f16396950696e70a34aad4b038a2617124f7cbc513de31d46418b0316124e345b94b03990631d45e289ef114230645814e7f90a640d442a88330972525c92f4c8d868241b41d9823b20e652fc643c117027d320e6348bc511422a2c1d989090652319c0d991da98331cb437088fb0b520f642728eb105f6236a5e2c8a118ea31a418e8b6f9d620f6447d4af1877a3aa2549c65f26452a3e1de890894f70d041d9926293df2f1463a86e113de2dbc19a909b02522a3c9b58c8293df22841a08a8f191a320ca498eab19fe4daca8b89ee92230f6474f490f8cc25312450c8a114f62f0c450890f152a441c42f87e307be1d24330866b0cca4aa41828a47152253e4549490f952e22864878c6b18ea2f0c48881b30dce441c42a8833190e306c5aa938d15e239fc1ec88a107a6129c146829d2436306273fd10710a640d43a4935b24be198460b94f91831321e429903510aa20cc3e281b3003e48242be9235212e429c36a828d094e1ccc92e921b1cfe11e4094801d21122e02488cc15220e214c3e690350dce0f7c9df9209099e)) (q (ReplayFast.packedGroup 6 0x4aa1a9ca8b2aba2a7a095c15d0c421c0c37383c5061a37f481788550f8a110c0958ff10a4e42244ad430d82824084787955d056f501c52b412b8dce31a4aae812a851f0d44152865d2b460a34147817124f6512c15b428f9e423cb47938e4303f20b5495980f30f261e5c86187bd04a638a41864203861e5724146865b205e21544198e4d199e16cc31b867319ad07f65f28be3118e2b820c7cfe10e0a216c3a28bdb15be231c5eb415d83fa18ac112830f02ba11ec3128fe10e0a216c3a2882f10aa0d44147850b11c62f6c9938bd517ae1d9c71481a9109656a421c843d08b2080c96b8527138e217c3f1885d0efa41fc0a5818e851f3f84382885b0e8a20bc42a828f17c107f60ae8bcf02ba271c312862b044a057423d861d0a161b94385885d0efa216c3a2882f10aa20cc5ea90410b5e56a49118439087a212c5a38bdb11be2f5c1a981fd067211640d481932596006a0c8c5d517a905760ae89fb044a05740c8830f0c5611ec312837887b732d44638b0e86f30d44817885b0e8a20bc42a86e719660a3e41990410b5e56a421e8cb9196a231c7148663262607ec2f3950103eb088c3cc87ee8323057481788550f8a52cc5bb415d844a057418781910c562654285862514060d44817885b0e8a1ebc199833d067607d451688c71c5223444d5828d05f608d4981948d07a907d6817885510661b9c82095a9244610e421e85d503d30a94111889523d90646315815d08f61894112902f10a620240a88f5f0a160c3c0c8893519ca07a419e833b03ea04a429a94be83eb142c0a8902f10ba1df442a88050dce14a40c78043190507a63738151205e214c404853709961f3442d874510aa421c425837903ea0f6c2db85b912e65494184869e83231b9c112902f061e216c417885510663df406e9081211e1b9c0a8902f10a6202428585371ebe132c42e877d2b5210f429381e882bb142c147861d0c4a06444df815d145106462d981908f5728d44e083350f5d0a3e31582250c3a40bc42a87c5296611ec5c180dd16fd06469f989ba81bb0544817885d0efa216c3a2882f0dce16cc7be8459118e38a433188d1035217a41848069049a036414781e70f5603740c88751007e57e2112d4410e0a215440f89e3044a2ecc98e8bb90c262ecc5db94410e0a216c4178bbb005618845de42258e065104382885513c6207c112830f078a186430989ef111a1ae498e8c32911b4c744ee4225a8821c1442a89e310b61d14417881f111a304c61a931d0b6630cc4eb8351047a188461b81a90cc608942f38f91090a0a2472c488da8821c144f188531012216c417888d13be274c285836f8b661ebc22a85eb06de3d7a446d4410e0a214c4f1888d0e0620240a886b904fe26dc31785cf1ebe2d646144b9b973614a25acc35128821c1442d8745105e115460d8225005e545c79049b78c4205443828853101240d442a8833103e142c7af89b7182e4c7462449b78f5e11541999277183d223638183c50d72277c4db850b11191ae679195290d71278e5da861d08f65104382885b0e8a20bc42a88330c56278c61a8c370b66198c98988d10352179c25e950101f6414a4f1c62b28821894614870510a620244f18151185a38a414687a90a1614dc541857d212e30f24ebc9d71f062d62112c5b31efa38a433188d1035207ec71680fb06164b1411249e393c61ea44ee4f238d72545c7914e4d8dba4902446c5b3281d19d6726888c83d3054406e818f03ce07a489b44598b6619d422c85e69efb16cc33b94f4911b22344cf4c838e0a21743be88531012054406e8539031e07a420b8c829e3b393c5e44eff97c21f245704c078e0a216c3a294850cca301a64dd27719353a6e2ea802f047a351273fc2c9059e40a4a8d4e4f8b6638a433188d1051a17a417d82c70496546a446c88d01b92ff60748bfc8d430d043504d31ab6a3fa22ddc5bb1e3927be38189ee8483455c12040cba602032a445d3011115189e980862689f71ca427d40a581d202925cbc0f9172d2d8607c8b608bff03c42ff45938b26168a691c7272add00ce01a80329a0f0244727489d871a22720a5c0670295323608994bc930b53644c24c8380ca4a12640c33f2b950ae604b82b890171bcc405497fa2ae25fa5fec049222d1246242849088db010c2364bfb81ee553a00ac1cd00291efe07b87be978b195cad24a139426341a5cec2e321592e5e25f952096c307340f843d7a60a0f5a015c6ef005508ce119834294f70c3c38183c50c32184c4508a7b16c22e5c858825e972f1b9caae4b61866a1c2c42a8b6126d228aa5b0c44308763fc253dc6e71702557453d495b92322df22d8c95b145910de21b85b10ba12cde52a8a61175a299253dcba9169e2e9c5d68b5c93db2e0c5ab8b47175a2e1a2e2c5650ac2274a1b9c6cd13d90c3e30c8373061e211c2e29047153917161b9826b061e211c53a430f86e608d40178a7b0682455c13586130dba186430e8b37061e04d426385c50e061e948ab8eb7110e33043858ccb198e39fc6624b3786e618641358a7b14e9171660c8e9b0b892a4eadd93a086e7184c1b94a75973a2a921b9c61906e524465ea8cb302a228022b3ca9f0b2e3302202ca8b0b2e319a1bfcaa90b2e332a1b9c37f06e643d42028aa486ff0dcc1dc84050e06159c81e89110682417ca4a82170c3a) (q (ReplayFast.packedGroup 6 0x34b48458d24844b1b9c382885f0fc6214c81a865d25ce08945d6834106fd0896152822502bf4824645908b27964aa433c867b039a24d44bc815e844b3adc69641fd83ea064c0ae81fd0c261b9c3828853206a216c3a288550f8a080c5d6821916be231c56d4219866a4224a59851f0f5e28e2101c203211252cc28f87aa83fb1c0c1e281f50dce064c3828853206a216c41788550f8a057411c86130c4a0d4c37381fd040741e49df8bb083fb393c5af41f58dce064c3828853206a2154419815d002207d418781fd04220d0467f8c3f24ee31120fec23d0dce1c1442a88330e06197497381fd04060a149268233084247ec6114203836e189432e88dd2b4602ac14683d724a247ec621944f187d07f639786fa83eb00440fa86e70e0a21543e28cff03f907d60fa821083fb2d6ca5989d883eb1c0c1e286e703261c14429903510b620bc0ae80110472197430986251cfe0bec0fa8c5318c2310ca3c93f483eb393c86b8c56832718840aec6e703ea080c0fe870510b61d140ae8219061e2a0c55e8a4b118e2ae20aec20303fa064c0f38b37061e05745d68aa8840707f41018a9e84331b9c38288550f8a0892101c1fd0dce55743158a8a83fb1b9c0fe830f04061c1442a8853106640d412f8c49200a3142101c1f50ba907f60fa86e7002214ac382885510a6217c3e290350fc617540fe82032412322c33c867b27964aa434b80f70b0620544968931018d080e5d494b3146107d610c830f03ea080c12fcce121163362112d32f2112297210cc1f5043242c466e42198e061864039821721ee2df20fac2030022086418781e70dce56a4820955d0b5e40bc42d82a50a5607d4190865b0c5653ac63a867319f907d60fa8ce9175a33920fad02f10b61d1441786e7211633cc02686631c5206a42f381fb03ea213210cc1e70dce55745b3862b13d9079e81788530dce079a101c19304062a0c1878c490dce1c14429903518a219cc95d83d91eed080e373870510aa1f140fec9dd29662d720c9c193061e1b9c0fe955d182107f63158c2d0f5230a20c9c6e70e0a215440f931d0326187430c89ee8327064c0fe4073878a18ac03941fd8dce1c144298a5503cf0cd459941938dce1c1442985af16ae30a4a07850918462e4425393491861063e1a0856682bb2b3c8458ac280e70c8432d8e7e802301cc0088bd880e7004465b801100e60c3c0c7815d18562814285823d1fc21c1442e877d10a6202442a880502a23d7c31286b90c420a140c98455173604a474d8ac083272c1c651802f060a545c796418f80e60c3c008815d03ce064c0c78fe10e0a079c429880902a23d7c0fe85d5154507f66a28455192d079e68085d5155d064e008815d032628ac2ea899e83270044039830f1fc21c1442a881f10a60574285847b0326217c3f1880910b61d140a88f5f0a6e01ac265862b03fa2aec56088bb149e19d4563907f03ce1db4828902a83fb3f843828853206a17546a28d4d10fe35420c9cc4b0baa2a1a0c7c9f3146628ac21d87f282bb004465b8011140a0044039830f1fc21c1428588531012054429b857d1546189c662412b8f2a089a06ed4b3145501ce0088bd900221c2c42a8b810f8a52cc5024011844a0044039830f01ba04ac310818e82570374039830f1fc21c1442d882f10aa20cc008815d0cba18840c981fd17ca04ac5f141fd97ae16cc3db802b0ce630320c9cbc7179204ae468944f05f60a34ad140dd80e60c3c7f0870510aa207c008815d02562f0a039c0110e06057411283c50e16216c3a280730c2618847f080dd03fa080c10c8b51139a064c9c342198e16216c417802b180e2ba20c9c50b0e1621743be88531012216c4178855100a2d444e688ed18062bac09685b308b21edc22a8219043a064c29486771ebe10d40a54203978e2b744638bc881bb184c7f086210b9e1c2c42d882f0472197406e8be51c9e2f8a06ec70b10b620bc7f080dd1f220a9473f828704e239f47d8804103f2089c3c990c304aa25242d986770f6d037678e8bc680e70894385885f0fc6215440f801102ba037410189ef263a097c4748be111ce2b9c3728e2b060a1d0c86b80728407004406e870302ba0f1430c8fe103220c3206ec70b10aa207c0ae801101ba27bc095d31d17a9037638183c51bfa186432d83211fc2221473f821720822fd2008c15d044a40bc42d874502560de41878203047a004406e828f07b632e2147d02f10ba1df4429880910b620bc42a8805051e1b9c285802f02521d9c5018b9b0a710a3e28586e706dd0376817885b0e8a037463888c718d9037658289a715fe0374584401186f2080c187812b044a40bc42d882f10aa2014373815d0b6e16e4008902f047a197442d882f05120a1413a82c9051e0a343cc8ab11c522ab23ccc151134200ac4ce40118dce40bc42a880510b620bc2dc823d036e0a24142827511ba0a3c05583d728d6111400884230ece2e44657476782a2281c0158a028b7308f41b59365025210cc8388e4f213916de2db8a951522264c06e8a8c8b6f4c1475b8c6686f3080c309812b205e21543e289ed06a70cd484490ab0a3e1eba101c12b02ba1c0c53d862e825718840ae812b0dce0d4a095c20302560c3c817885310121b9c0ae83792aba33644888cb308aa3d7a1bcc853206a215441983410baa326c4f842038406) (ReplayFast.packedGroup 6 0x18cea2c92b88c2f03ac85d45b78b6e398a2e6cfeb1e6e0dc47d9454798f634342aa8ca480c7018c2a345b9806a009409f45b79f7612047df45b188e207da1f9c33f0dfa0e5c1f9833f0dfa3b722b3c5f923e2082427c45479cc2397423e8e5e80c7018c24584851f6d018e0318fbc87af3cfc1eb41f381e207ca206c547081914de26a85a48a371994303437f8eee0dfc9cd8e7a892340047fd86331f9110d621a8e7b090639da21ac48712b90f6e0fc86a52b190c9e1938ff087af327c655437fa42a11f473a435386c60d9402e9056864f39f42408ff6861b10ec28590b285bf327465341938dfe059c4554191a82a1c1a0afc1b3172211e469e40118022057c5ec401182be0d4c0c9801106a6057c5da81910c422f3c5ed8adf0aae0c1486b8bde83231b6c44288870e0e216c4178bcf17b618943098bc300562f5a02cc66505be50e2008c01102be0d4c0c8830d00b22f7c53591fb094e441c42a883327d60c3c5384059908e0162186c15f14d2057c5ea8327032306440af8bd48323057c1a981910327064c534419186a6057c1bf830d10aa207c98d8a690a4206421bfc5af14d22f3c5e886e52aba142c3838bc310aa216c27a884b03662f6c19983d5037e2f7c15f88ac864f004419385af1166410a1bcc2170d750d4e0af8bd2864f0c3c7f0430d8e0e1b9477f944c82bf0c9c0af8011154604e4186432782be2e0419a86e7213604a4551830da6d6331210cc09b012e0b3202cc139038600bc02c90cd019e2cc462e415f82be29d4186815f84321ca40af86e70b4a15f42c583530e0e214c81a920919950c3637383270e0e217c3f18853206a057c10c801102ee33fc66583df277e4824a4392a9134619ec33c8939127a03dc18642cb8cb6026c04b95ad05950c9e10c815f184647ec9ee858b0a224ef425386e706a61c1c42a8833185a4c4c1938c5686a71ca4759432790a640d442d87450cca4e5c16fc57d04b21a7210cca9d04222a74008884704321b9c38388550f8a097c5bd4219953a084454e8011108e0862147c3410b2d08665bd83530c4243dc10b865d043107a68e683272ad603920afc28f0022057c0f482df0c4229d216fc28f02be00440f483b90dce29b454f41e98272070c0f481bc851f057c48b8010840708f444941fda4461c2490d82df28e107a68b48d0e83cf15842ab8b6882bf079c0af855716ed079e373870710aa1f14844852302bf057c0f48a7482bf079c0af862113d9057e00881e70dce080c38388550f8a05dc84481290c42057c1478bad16361b9c38388530f9a0cd4a8f885f0fc6216c3a288550f6649247159485060a40ac07c86690cce07f43a1428fa6d6331a0afc6e70e0e21543e290890252217c3f18853206a0a940de861302be2eb40d98cca82bf057c67942198c26334c667821927ca311a10ccccf11a2334a0f4c62103cf00440f381e9051e155c5c541e98dce1c1c42a87c504324224094836f03d241ba1b7c56118f1079e1b78a5903ce2a7a1b7c36f16fa0dbc1a9837909ea27b21bcc6e72aba2d9a1b7c6e70e0e21543e290890252079c9b58cc086a733340f38b7a86770f740a983768647032406a8330840729f4008832306fa004419d931704064dac61142038dce080c382433b8dce07a438382038252080a191c011064607a437393170e0a215440f8c27263a3042191c12902721b9c383820390aa1f148448b5683d34cac93d81bc802300440f482030aca272a101c1e904061b9c4f0870710be1f8c4299035114a229c51e83df277e482426792a92b0203dc16c830d839a466a0f4c1e90406271a0f4c203132a080c0f4830d042233fc4fe430d80221c0c3d2830d0c4a3c52186c011051f1b9c77a42258ac227d20f4c20303d2265210cc6e70e0e21543e28225211107a63738011051e1c1c4299035040607a431086250ac227d47cc89f883d30c34008821903d23a742b089ee83d3080c373870710a640d400882190c5616c4373870710aa20cc1a885af24464aac821804d0872146c425833d067607a2186c20313fd0a3e10189d484331b9c00882190e0e214c81a8203051e26e44e183df277e497c33989c10c2e26fa147c0110dce1c1c42a87c504bf148c84442258a4a4aaa10cc20300221c0c4f289db19fe2762101c565002107f61ee919a831f00cc0d9948a80e71994a8e401180e629a4008818f00e6064e67f8bd0831f01cc5e9415d8cca435c9c1943929821a72039c07302ba2a8a039c18f061e064c0ae80730dce1c14429903519d6338c43f8cee831f1b9c0ae870510aa1f145c09089025200440c78cff1989063e9b58d1481bb105c248407382ba2a8c310801100e603742ea818e81bb01cc373815d0e0a21543e28b812112443c0fe93f101ba1b6c32c832283fb52cc4d7407382ba01cc55141f58b9a04fa039c32125d605740398eb7198901ce373815d0e0a21543e2870317024fbc10b861900e5064e615815d82ba0c3c0fa81931542422c554419383ea29f20aec1f502ba07f411281930c261b9c3828853206a216c3a288550f8a080c5d68ac50432231c52142258e0607d40ae82390c2601cc53a41fd8dce1c1442a87c503ea29544c8908883eb0574373801103261c1442d874503ea07f4187822504be2eb41088cff165a231c693425f802205740c981f503fa0c3c112821119fe)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4024741848720151416a15939c88cb18542d243a1891a11fc742436b8f4a402a14fc4a724a5090e35783a101361932101c84504061b743948f428407080c1a0926320be0a7c03682430c5a004411683438b56332214fc3410dba080c8ab8fe3108a090c316865f06d61c04212933b23e201b482f823b24c60d0c1e883cf03560a7c1dbc91b0a090d0e5988643219a0d0a1b5d05f047a080c42282430c5a01b432f8341297e49941d9926322ae3f8c2cb84650a96117c772925d03762254772857d050218b410b81d1076e0a7c1e783d905d621744238e9906d63bea1dbc91b01ca09ec08442438cbe0d0482f8845047a498c1218b410c5d090e1a094bf040649941d9806d108a455c7f187ef111a237c47087250486224c5988675076e1404767488d840652fc09a905f0476455c3578fe30cbe0d04422823d07b20f3c46f88e10e4a4f1431f888d24f24db42d3488d88861c9444648e1a0be08f432f862e91bf417c32f8845047a44043174243848656dc7eb488da5fa10c232fc20300da223430d834120be52fc9319265045a545c32f80110b56237a32fc61b0406455c7f1865f0fde332246fc28103a2287a459d5b70b51224e1e881bb1165197e446820306824994a5f813520be08ec11686130c3601b436e861d04f60a0413687a51142197c59886750886140444948b39ce63db479795431dd922560088cc8911b080c36e91570682417ca5f8fe3047604d458148458406455c1a08fe324c6084465f87ef8366145c258857886870d0c3b3c3cb037d19d607193d08cbf0ecc0e887668c87466417c93d08c7b34ec69b865f1a7d176e11e81228b27033c068869487431a3435786430c7a03541d04429850207da101c845153a080c31684290116176a214d1570d4200d41a0806d112a19d48fd84b10eed080e54e87ef06821b748ab88450d4247c42148427006a080c03685f90b264404392936d08ee22cc81186748b2718bc38086b10b2647ec33a47ef908a2234101844320be1b7414086b10fdd22ce77285a2911b21141018443153a417c140888d22022a2c45681f6911b417c14088450406110c44691570d4200d401b834100da1b743178f6b0eda224c456d53b2739229e2588430914b0c14a89489588ca4062449c2810ace07da2edd0370bb5223611d92c0910f00443538d5d18aa4efc60248778876337a422c06d0682417c11d88451dca417c11d94bf027e4f8454d485d947e28dcaa88a2e908f26b44d889ab21e626d2422c341297e321c92e47f3914230745e583df19591fbe0fb8a8a8eef00445534553a4ba038477285528edb22846394767a8063a944e246b981be03341984675837249721d9cf1923060f4213cce890902403a036c3b304f201b448446679aae19946a7465f8cd634d22edc34107a249ec0d0451387b22a7c5528aa121e62aa213cc3b304f252fa282c28109490f5e97a824e8743172432682090d290e6e2b28a2686d74054a08901284f31db48ab835f047608b454e8279197e34f40aa43438b92194213cc76d046a455c1168a9d00e208ec2318211197e12c45c842338cc640ea018c23300620ecc143890884874abc046805106d508ce1d98a9d006208cc09c88471ec508ce8ab8fe3004a00d45c480310466013c04680cf0652104c205871320be06fc11a821115960f2c357800e836f0f5c5e5403187661ae47548b89036e54340db823307660cfc13c91e30dba090c37f91b30192035c282803118d207dc37f826d232a0e6a121c1b704f20cfc11986b907660e8409a91e30ece09ec33341b78d720ecc75486b9076608cc2ed865f0a26090c0db9365260a2474a1083630686107c3678bae8cbf1cac7454513a2ae176c35c88470bb61ae41d982331fc608d4931831d006e00d428986cf0ce9176e81c865f0e56176c35c465f8d720ecc1a08365027a04d41b1915704661b743b386f724c224bc28986d70b92197a3b3c6dd0c5e2c0c7f146758ece0a2c5d785fb0c5d10368e1840c8c673ccc7f383711f5d185626a85008bb723ac10843d7995a32941eb8ca88baf14ec2d145158b7a19543d1440d8b863f1c581803887e74d0c30a43d78dda146a119c3b304660a0482f43b783ca2382119c2330a2a0edc2ed9260876f08cc39383b70a2a2e2430d86b91d5219d482d8217088613f495c877685df3d0494a8e4284671ae433a83b31d5208cc22185dd13fe08cc35c867523c641d40b881d085573b2c2eb8eda84670fcc7ad83f30d720ecc8ab82330b7e0aac389823d0bbd0aae1f986b907664d948ab8233004a00dc3f7855f28b2173c319823d0c26048c926840d07ae0b0c1388e7d1ffa3e447e58ef11f620aac177463387661fbc2af86328fdf1ae47ce8b8909f90fce35c83f30ceb04e4a3743f397121fbc3f9862f07660fcc39686330ce91fce39684fc8fdf0ecc422876c8f5741a41f68679a9860e5221ac4350cf11ea682e92b5229519de33b8e5a87e709941f943d78546033c06f80e312fd0b7e1eb82de8f333ec40c18f24864f21dc193477d93de27da3bbcc7518e231b49868c6a8d731ae43b6c3b320bd1d9e393861b08191ae61d9827b12122a7233dcfbf1f7611f47e146799fee385473e46779f5612147d7467593de31ca007c00f0c9519a6326904f001e1724104464d8c96193404e86ae8ccf0edc32cc7270825) (ReplayFast.packedGroup 6 0x44602888716720f7c9b742a18542088c036801104060eec56842a1854218940db42a1836e08f4017834100da088c10183b9077609e419e805f0022321c1e883d507b20a34150935b10d620cca278ac8867b088c036801104060eec1348567036e08f40178203077216e4111806d00220eec13c86a70d1a09a41a08361050a0a2419e81a711ba1b443658057190e49742a980e11dca1e94273857b1efe3a847a2817f143d0cf600886a705420b969ad886f0e8a521458c42a18022339a13cc613036d09a60368203044600441dd8c2e844701b410183bb044609a456684ad1a5509a6111806d04d22b3c2568d2c84d301b410183b9036e176c312823d0b7a0d04150822304d212b46634269805e017c1a0827904d21d2213cc02f00be19848a5907512f5088e0db85db047a00bc02f806d0b7a0d04150836b2b4e1894309820307760ee4111827920ea25ec01c84230b722e44697427980da080c1dd83b9036e184c2ed823d06d600bc2de83410542088c1b08289050a09e419e835d060a5214172883f206a4efc71c89ce86bb01b410183bb036e184c2ed836b047a00bc2de834105420ee41118b18867b19ac673427980da080c1dd83b9036e184c2ed823d06d600bc2de83410542088c617426987b2321c1e8422380be515c383885b10be1d143f1822304d209e44bd914b0cc2521458d4279868204d408b83d107b2131a134c05f2b4e09a401c85b90fde3112134c1351511088ea2b870710a640d442d8745044609a4a4293bf15bd09a6a2b82230e0e217c3f1805f06821984335914b12f604d408b83d107b20ffc1828a4c8447017c1a095a704461d241ec83d1022e00e42dc87ef1845088e02f86610cd6452c4bd8135150906de134806d06ba004410183bb0d4e09e411a828d036e357c6ad8d5318be302c6b286e91f1106de0368203077606dc134835d04f208d414682a500221a9c23d835107ca358c6ae898d1aae26246318c0f0b6652b49e786f1106a20cc40d87d1104221049368f7d0bce17a40d4869f009a105c25f81f90612088c3c987e725a61fd444b833d06750f960368203077609a41ae8279046a0a34152834122ae004435383e509b2141c15585350acf0f7c53b45358dd24dcc5644507980a35643768f8889b3353c6a48bff0b66521c857955a846b08d4017834100da2a4c1ea80cf06220b1c0dd917887cb004462d8c55189e2efc47f890307ca21ac437881f10661d14936944f03520f9ead8869e87cb49dc9ad93ad10660f9c1f28841035242a434f427986820044353827909b2357c6ad8c5f1816359437483df26e62b341468be907a913660088cf506821364008850729763322283cce7159229dc52894870a0e231a26cc011185d131e1ff830514a50ece550866b15490d76036835d095a0ecc03684ad0977080c1dd8cc8895b0d040d9901f11150ece134836b00da332ca2b870710be1f8c4299035198e2f4461192a910fe0c1458a436b868201b411a829d11060c4454942a18c020a8412d8a9286c33c6492e81e107a10d761348203077601b45548aa706b3515c3838853206a2a845528a7d10fe29a2170c01119bd0aae75b8cc884f3004433388931aa62cd45ff8d57189e4dbc9df42698c3a06de10183bb036e18ba10ad257231a1922103c0e304d106de10182890886081c11a802f040613641038847046a0a1413a806d00220eec09a813d06ba17841dc86dd22ae0ecc75b84c7042a30643d2856705561394446953b036e0f4404182790b6e211432042ab83ee3222103c2ab09b2080c1ae806d040e00441dd85ef07720a1417084e5036e0ecc1ac41b78fe606da1acc0110c82158c2ea8b6d1aa6313c1828b3485c30d7436e801105c207dc2d18ca9193232b45e58ca50afa0d6425d42e18bf247c4170847109be168a170c5d720c1081e10382ab8a6a080a103c77d09b2080c1ae836100da0eec1dc828504ea04d409e88a10b861b748ab83b30c0201c460c85670f4a081c43b888d01621c041b542078b6e1fbc1d984e50b86178444a85ed086212b4aa9888d2a7614042ce80e7199609e4170820720363e4c155876d23c922563f781290b861424366860b0cc21c2c42d87450d3a225469048a193de32a460e8cad17962c2c1829371191215f4445477d89b2080c1ae836100da0eec1dc828504ea1df244ac43b0e8d1df609a813d0b861b748ab83b30c0230642b387a503ee1df44f78ca9183a2c2c1828b6c9127313c5ff885d87be355a423c34122ae170c11a888324520a7418f95bb0d11199e3338d5289b3080c13f802f040609d414285ef07720eec03684d8908b0b8415544d986ba1b7426c8aa68e033eec5fb8f3906e22bb2320ca3b147e28bc52087010c810aae7ac82ab16da07e435282528e0310ec51744d987661c042dc801111421364a9d925d078e211c42e854b111a1e94422488d966219d4280485d8bf222ac8d24847914213542c585010f4a581c59888458b6e09e44228fd91d1e3de47248f38908b29a43b6c8f306e2120479e44d98b8607dc2fa85f90dae136432487130b5117be10183bb0c5e080c144820304ea09fc03683bb0dba13f4221876d03ee17bc2fa85f919aa00449a38341005e18048f8807115391c062dc941a8c87015404642438b96090a1d0d4c7066109e632183a104f1197e31184428c87)) (q (ReplayFast.packedGroup 6 0x334c6688ccf11a20a8c71441558caa088c381862102aa08b639786db0e2d05560aa8223197d055611e862104461b6c32a87170246569c0d987ef1cde2514698801d02aa0d84206919d08120bdc0df91690515088e36d82230cba0d8c1ae82238446188411686e70022157c2728cc711b60bec75883d911f6332a111c6e7047a1b6c32a93230c421c1c42f87e30b7a048c11683430c4a184c83a83f301c6034419891f704464c5c53c8d111d4e0aaa111c655024618942de8613042a0fcc12d85910446152c0e18195032e0a2a116c3430c4208f41a980110e5a213c2c58af1187208b48354363a64600421aed07d04790d0e1a1823d0cba1b6c991907d00210d0e1ae80110e5a18841a18cc71996541c662434386ba08f41a1801086c316f4300861304b50d7632a86db264618841a98cc70dce1c1442990351846332c43f861319850d4e32a823d0db6569c091932303661fbc737801d070a2fca1a1c211036606fc23c80b10abd0cfe01994d1036610bc0d38441087e24fc19ec9452acd0cb6a838b7486334e0c9dc8ac0861f1974172c6db264508f6310823c84d714142d2423d953a2a94135823d14e62aa2161c02b14b10a8e1538b1284fb0594a76425b8caa16f481482f704b6003a111c5bd0caa0fcc070816d0446152c271914a84d72a7432a86db264608f2134cbc500b60d9a11ec6130c420d64554423b83f21a942cf423588be0fca112c565044908b6a83868684470fccaa280e1254d080e8488853206a2a6c5518eb9154107a62b0856513f106de4de8e2e82df170c486413982720ed4922841323a2070a09ac65b03d100be368864880571b74134802f22ae0d0482f94bf1fc6498ca4a822d047604d40158203036e4404773402b805609a41a0926320be08b40178343005e09a4015816f199104f609e81be83eb18a466a41b78df209b4a52413da2d20b0c145402f84d2417c0178203153a0ec409e4189a90a292209ec6f9067e0d4c591413b83ea00e2017caa7005700bc135802a805f00bc11e813a816701041c0402f805e1864059802b04d2088c017813d0dfe50941fa833f20be08b40db82110e521cf42d4413d844600ac13480b30dfe52fc82f833f20e6045c8ab823b045a00e436e933d046a47ec54e40b3844600ac19f826920be08b40db94bf20e6045c10b802f0e0602cc87a8211027a1ca41fa873d031209f2059c269005600bc111833f20be08b40db94bf20e6045c8ab823b00721b7411a80b31a7a18ac2218a9d0d6241cc39485a124f215bc2c6843106321b2ca12828102123b4213ec2470e0a21544298833206a0a8c3828855103e41049368ce284c319e41e8422384c2088c017426184d200bc32986dd248205bc65f425984fa192a0facd3d114d05a621d8a9e827709a482f41338c9a026c3578eb5007101b650780e4805f04cc015833f04d21b7401786fd04ca0c3c2e187bb00da28541d2406d861e099437e86dd0b861eec19f839707b250240f087030276428c8ab905f129a0fac30e91f128b229e4155860b0dc21984344857104b2181a017c13300560cfc134870300da1b74017816904c21bfc8ab905f297e41cca128ef9089608ec0fa81ab07ea10948f88211076e18ba170d0f32a2221ea130ce8d04c10aae2ab856118f900be099802b067e09a403686dd22ae417c10b822d047605a413083d70b923f8c01742618e061a1c78a89e5135241ac4528a1282df455c3f78fe282d300ac87a802f84d2417c10b802e827b0cfc82f822d036e3254130839c826700ac19f8269026643d41b1813d0dfa0994a04839703c205bc8ab8168827b00ac19f826902660d8c1168217144a04f409a806d0dba455c79a82e10baa16ac155885b0e8a348461e8b25065a5212170c6af0fde093c123870510aa330440f926d19850aae84890a11a950a8e78d8ce0826700ac19f826902660a8c132835328110a8e099802b067e09a482f94bf1902085c08b851307a10a862d685e8826700ac19f82690dba04ec8ab905f297e1a84116813305421bf49ef826510fa0c3c2ca91f11c6600741ec860b0cc2429455942a180da09a4015813b297e417c116821722ae1a8419f86dd05424f6411a828d0b92093c123870510aa1ecc5408a49204e2a92150c02b0276455c134905f297e04cc10b833f0dba0a8437f819307d62adc6668cd10dc64102150c247153e1c1442a881f24da2a82147c66b290909a61d1802a805f2a7ca088aa08057080c1dd802b06d601b40089157055609a2015c02b0c4200ac13486dd005e0844036820307760b8448c8341077218ac3d2859700da00bc00884ba805f01b436e82690056194c920802e84f3152c3d2426984060eec036802b04461dda11ad423036e0f1a111c6dd07122a720dbc0df054656ea017c4ad197d00ae13c81b7047a00bc1a08203077601b411180110056317c6b28c0b1abe1a343538d5b277e16cc435883304d251dc11a4269a77e21cc3f1886b10660f7c6af8b3f0c6e0a341ff83d5054e0aa456681bb1dbd00ae0db8625054209a48ab806d0446004410183bb04f21a9c1728d5d195a00ac5a18eb71a5d00ae0088d63290a210c6978821051e00ac68942e5844601b4008820307760a848ab82ab00da080c1dd822304d20a8413c80110d4e0cf417283d907be3a7c5f842e580da00441dd82e4867b) (ReplayFast.packedGroup 6 0x29f4373870710a6217c81a87cd0fc622dc55490f7066a421441892a907be482483b866f03ae505cac04359955200ec1ac41478076004477581470056085610a8b86828f00ac0a38a5886a7194c06f82f104b100ee01d8a9c86871b842b08c69011618741458ccf049616b433585e8863316b4a144313887627a2172c023153d09ae33587b6828f4e34524403b80462a7c01d82e5028e09aa172c3a70e5a0fb490f426b8076478c52c4225877a1cb4045826a8077008c01d904705862a7c0a3c7c9149100ee011803b028e2a7c0158a590d76086c1108a6915461b9c19a85af0e0e3994955885510b6214c419884b0e8a1f34911810f0836547c39b87f92a3a1994554414780462a7c16187c9005629a43738e65028e263a01dc03b1549051e18e888280772a6c30c82250c56411c32d93230d8600ec30288ab0b163c640a342258c320892166d5a70a290ae63788f7c8547019c646427981f24412134d2df1569097698087e084b70344590422d81fe0ae201dc225107240a419587db224218ac14583bd0cb60a9434c802b00464c8c0a0844300762afc4d28d691b2636646c880430876409201dc72b0076198435593610afa169a01dc2250cb64c8c41c902906561f6c890862b0046110c15286991c7a13ec27980af004a00ec239822d044a20e4814832b0fb6448414583bd005629645348aa126ee19ccac9422d9b0a37c47098e191bae12048124225953a0cac54782250056008c315822c844b45d40118a9f28ae1c1442a802b044a08d65c3829316350896015822528ae263c5228e6514b108960158224845b07a47258a9f044b4e3452c416982d21742092c65711060d9c9c98097015604944bb8e270da61abc0d7923c824b0a7409283d329d21374189400f8cae0a7491495bb0d12003a10ac7c91635067e48d88a88313492c22d415583664f9c38b857d0d9248e474c410989ee021c08440238c26008a09ec66519c5008e381802304b60624310813d0e5e1bec108413d8e06188432a825b004608b2091c3471d760f42011c625004503be0778e4480470624091802302aa0d1c12d801f027a067c123870710a640d442a8833198608d4665413d836610bc1ea81a705320d4c7378d3c8047096c0918621033e091c383885b0e8a04f40c4815500560d1c0118268827b0aac98b8279290a3442011c347006625940d985ab07ee0fd48ea802328d61d0410581bd02860eb409e419f82aa1bfc31081230312096c1a3801f033e197412e8279042a069c36885bf05463ca411281e9137a02ac9a89430842b08540c4425d831233fc0cf81550dfe097466581a70b7e1704310825b0312007c0aa82cd12fa0f641728cc6859b19740558479059a0b3c1e5828506b909760c48155068e085636d842523d2537405581c2833f062467f825b003e05541a386ff0c42048c36d8269042a0a8c36b9473033e097409b846284d3332c3858853206a21544198cc3046b49dc66242159ac2171411281e92866392a101c5370b51048e32a818920fa16f43108203024600ac3129075042a53241f994430385080e0aa8655024616f43108203046a091c383885b0e8a0624310812304b641f431282151a220aac53c9317051e330a11ac1890b7a1884091865504b6055483e8625075a085461183f3198603446638ccb27720e849fb42158fde53749b542038dfe059c45582348313062410a85571531062610a824704b618840c482a50056080c54c8aa90a161c1c42d882f14fa29645518aa515420d0c18c88b5275e311c22c830907c60cdc06c42038406062210aca9d02aa06241bd820384d2048a0c4c25b03120e0410186250429080e1c083630e06080c30f87a484070e041b1818902aa2a8c5508a9b0e16215442d8853155220cc4179035068e19cc35193eb0e36429412584a70afa0f6410185770d9a3aea1c0c18902aa2a741bdcebf15350d8e3128a9d0312096c0aa8621042a1bfc0b3837b153509e62b082de842b1c0c1238381262e151c6888a790556199474a4189953a189412d8703070a18841ce825b07120e14310815507ea0d1c091946b0caa16f410a95a70db61c0c992824f07e6015406885910662062413c838306c506260c4870a870b0e2409190750056240412d815507ee18841d6819f070a0a1c8ff419f875a3d5c13b819e8713055412d83890c42048c2de86550db61c0c1cc839d8f4a0e021ccc3470dfe4c9436b83f301c240c41e84389824600ac480815507120a1c1d681a2871305541a381230056240412d8621075a0e641c2c381262e344415583050a463c1a1c0c2470e0a062642d874514fa2a9455483b30311098637f826084b7189412d43618abe0d84427436b88ca157a1b1c38f05150d86083861486872a8c55290d71551096e1a1831d04b50d762ef827101b50d4e2bc94510ae9096e1a1825b02aa49c4a1e946b0b82177c1d387131d790d0e0aa833f874e0fb420542f7a6f657fc1ca42e5a772330a151c1670b75096e0aa822304b6565465f425b84462a7211ec5650aae27ea111c65505c905560aa8bd302aa088c008872d0c422f6c5ef950717b1088e0aa8bd302aa0d4c5e84155844632fc0aa823d04b60044111865d272606cc19f842f034e39bc22284231309096e11e907d02ab00ac11181550c2600447fc86e70e0e21543e28b7b27de))) (q (q (ReplayFast.packedGroup 6 0x2aca97834b048604ea220c66b0cae20bc410886f10864eb434f857d05f606c412e80ab059d10fe3168442886b188c66644318db21be454e91cf03660d1c1ea8299085e11e471743e7889a2c4a1d4cf510e350e862ab856118c90e560e587f4870f39a484b4315862a425a195d25f10de1d149b994af07ce146a177c3a724cd09061b1922705f20902130c0f12335066e05c87fc82e3135476240b788f60e8457b847526da00d40b882ee80eb0a1c0cd83bd065601d423d843509aa02dc10686a880eb0ef4194832b00ea135405b820d0a0502de96f891e80eb02dc03a83bd050e391a05bc075077a02dc1438e7703374b7c0cd42139e2e084a05bc07504c20ef4194831706560e5405b82871d0217941388e5a816f0e1c0bb83fb2a7e1fb43c780b6872b0e54494809704250e5693784e3081e1a4c38991c30d1247140ef81bf08f24af20cdc3bd063a0ca426f819b13150e1e03a8261077a39e203ac3bd02ee0fec1c391250ea61e3c05b8177077a01d41c391250e9e1d6c94783950752138c4c580971da50ea61de8f74872b05dc1de8075070e44943a7875b251e0e547b78ed309be025c4c54395877a2e741388f5c80eb01d41de831d0652066e0ef81e3033652a21c3c0f101ea3dc2130c31d0652027426d898b03be476a11ac0db042101b64c5806c81b70fb41d3820d153a56547718235074e3aac1f6840f08161c4c17d838704c2091c383885b0e8a09c406d86490cc21a7c68b4261868e0e9c1f6826108150e1e1d58387153909861d48260846b0cfc138833f072a0e9c1a38f8d20d20fb411a4395ab2a2e843968cbe846b08d41ca8f2b276e12bc4c5426184e208d61f6834704c208d2211c1e51275106e1e983d10c7e56ca209c6ed06ea4e7c846440d87de43da204c23900450fce149888887e31bf436d834723d10fbe10b802287d71c1c88386e319410f962f284cd26b90f5e0358095098a43aa1e3c2d512910eee08a84250f0d0ee60468010876f00ac5bd43b588e617e4434853b09f107060e08249840a00ac12443b3842e43da162d0ef058a41321d8c5f525690e9625e88608747010c03c94e501e23d82013ce351d920e8c01381871c6d0e8e76489b31c610e8623b847501a247f21cec9f91472115450d4345868a0a2a1ccc04f269a21921c4c62319a90e1eaca8d18870b0e9c3d58271067d0e0e424860a85b73eac2658fb284af095c4d2866b14bd07fe03481ff05b6180a1c0c57d20f50dee2be924e86a71be43b243218cd6354218fd4c70cd1096669b8a2283330d1c190865b1c4a489c91e829d01520fdc1a98258801f0d1c913923d07ea0d4c007831f03310d4e2e481af0d5e2554055836686930d241a94377a7160ddc4124379868e489a1bbc8070a510d862e4895886bb2dec10f8b1282c7058c0d04353845628621a2c05d04910d0e1a48468864b1b8461d431b870e210a172c29b042908d61f69002845b03ac8dc408d8056023210ac1b104b9063e0d781310379057608a948a82ab0ef4209408d82aa335c0c7808d02aa08540ae910710b620bc42a831d0b9e334c2b289ff077a0d0c2b0821713de48fc094834482bb08540c7831d02aa023488388530f9a40d442a881f0dc20a9401d83fb17a60cd4a8f8cd302ba195cad78125053a08b410b83d904ce174a0aed10710a640d442d874512560574668422da20e215440f8657024a0a74a74821725f60f4c93681ab0d12333a10ac15516f5063e0aa818e833f06cc91a84790039063e5bd87c916250556046803b02aa0c7475883d9208e0fbc427857d1d32067c0c78cca833f4b7c32b9321053a1b2436292fb001d05f6860889b037905560aa803b042a05f410682851d6105f696f83d907e20fbc0cf8e9882ab02341b08eb107b223ec10a408d8c5608d401d917502fa173c11682cb0e0632440aa8b8714162f7c37383350e0a216c42987cd2a0a0f641bb90870292541418d91750cb61cac04685c704fe4e4a046c3f10b9e110c32d83250e5602344bb93e305ca38f43308d1b29d607dc65342e58d6613fc2a590a719f50556395803b045a196c0aa8cbf046b00ec8ba817d0b9e08b416583250c563ac411a81e912320fc41f786c90e7a38f492186191e3d08d61928b6e82fb173c01d822d059605f4315803b22ea1c0c648865b0e56049413f8dfd0e2d05f68ba865b064a1cac75888850d8a05f411a93930152532a11ac3532b0a0392116c379046a2e1c58d82e5260e08b211ac379046a13d41bd8bd306ba2dea1bdcb81271a2cba11ac379046a084401d4235a2ea0dec30c945704690dee1958b6e86f318ac01d917506561864a2b823506f2194c3958155197d0de6758890f06f108d611a81e924610de632992410d8a3ac432584fb0796476a1acc21706b10d8e14e8a9286bb1b9c732852725550b963e48b3c845b1f2457741b99256249c3b74169853a53e43458a92807700ac01d407386f2006a01dc01b042e1aec52c401b80360b92010c4a703f9006e0158a9d155200840118a5915461aec110821b0dc24aac2d788b7220e216c3a288551066207c42988b502d22ccc21c8a8b0672006c31587fb00e62a92010c03b14b21f24524834706ce2f1491e9227110608b401081dd0372389c2c684af1dad0d6691390951105051e1ec82fb0e8500ee0a3803b05860d642f08aa514d2) (ReplayFast.packedGroup 6 0x12a2053c0e7019e19148b98f81244a0a9405340619f6a01847d181031cb63d7403582b901423ebc06680b3048a216440087fd0ea202fc408883d0cfe161c0bb859b030a14ac0fa424580c23e8c7ae81cd0206396c0508faf098219b433880bf1026161205fc2b9019a43a43a8846110f220f42958f2502ee06140fa40b39cb600f47ae808f01423ebc15c80150e9a02fa030c08f00d602847d782b905b21a6c13c8f5c802700347d5806b1f660ae40508faf01fe3e8c7ae80131f5a02540308fb505b21a6c13c406181fa396c0508faf1f660ae405980611f5102ce260804325ad01867d6841d1eba073407f8fa300d602847d784c10572039c0308fa114c643a422d852d1f61018602d8fad01fa396c0508faf00c202cc15e85dd049102ce72d80b31f0101860508faf09820ae4073874d0eae1f9c401913909de178434c859280273d740e680ff1f4601ac0508faf09820ae407380130e9a1d5c3a887e71006298c03095551f4210547118fb480273d740e680ff1f4601ac0508faf09820ae40738dc9002613bcaaa86991f6a092c7d08a63048a43a4030424b9c463e5c2f9933a848b3d7407e8e5b0572002405f4061857202847d780ff1f4655547da84c101ce13bc34c80fd1cb620ec2f0859280273d7407e8e5b00d602847d784c10572039c40087fd21d2018400a824b1b0e004c0bb859b1e8e116c29594c280c303fc7d180fd1cb602847d780d105b20b4c7da8fa10c8a12d420a883b0bc210b2006cfb3001a01847d68427059e3b8407f8244859f3ecc00680611f5a109c1678e5b020609167d182d905a609147da42cf9eba06e60dc87530f1e0816a7f8fb083733d7401e82b9017d01860508faf09820ae415488010ffe1d443fb875b00c23e8c07f81031dc23d7472d803d017f31dc7d84061857202847d78dc905b20b4c7da8fa1017e3b848b98f81040a25847d480610fe2396c16781b91eb90b3e06880c9083e125c01c847320ce17f49c740bf81fa396c7da80a11f5e030405f8fa885530ae40508faf01ce13a2006c0a11f5e3ecc260800d1dc203f407f8fa301de396c7ae80a11f5e0ae4073822b0497019440087fd0ea20054001807881df0ae40508faf01ce13bcaaa869904963ed2044c52f1f6100367ae808f01423ebc7d984c10572033c167852b05c21f9400a80650002003472d81031f4602247d680ef09560a9415682a90c623e049128fa08113019472d808920b90b8615c80a11f5e039c8b342cf9f66073404780a11f5e130407394ab057202840328e5b0112168c48942b981423ebc0688dc908f63ec424784890906396c7d48fab020603f420f80c11f463b847ae84711f6a1a6c16c82e11f660b3c0e68869057214fc0338f2485c302847d78fb1091e396c0818fa309063eac2448fa901823ed416c84c308f63d7407e8ee1011e1a6c07391a71e4a019c0e484ec859f02847d78fb109123ea42478e5b00aa120c7d5841f0192251215cc0a11f5e130404780e709d909167118fa0814304040828ee11cb6091405091d2854303047d540a18e9e1d6c0828e5b02023b8401e8f5d020e3e8c07382a10396071c7d380a11e8d0a860828e5b1f621d4c3c7829fa2fa3d72125c5f50b2509160828e5b1eba08ae0c58fb08143028415483cb1f4107d60378f028373395c78141a9837230940d4802b16f609145e981f519a60c1411591a319ad08ae1158cd5005606a4152835d086908ae015822b16f507d60fa802b16f606a43e48621199909160158b7b0372309465f81a9153a08ac66a862919a60c141228ccd05261f7475683fe848b00ac5bd8389045732fc0d48a9d0e061f241158ccd10aa008c3e28217046f0d6c11ac12926d506e60d482a5153a08d40158b7b037202345e9840d199906e61db8389199a06e49308cd4837333540d4821f197e2a740dc865319a606cc20d83d919ae43cc30d8cce837306a41528f7a835306a45898cd703721134669840719a2199411b8bd30dda1c9c37d8ccd07f6348c1ec832a846f0eac0dcccd5197e2a74aca808d17a63334011802b042e43dc5bd41a9953a06a45898cd5197e06e41158853206a25940db8cd707b233443708e9924be15f46699235214e189c18a422b99aa441c66b41b9997e06a466a8b13153a00440dbc1b3053a0e1a0d4cb13197e0f9c0d441ad83660d1c83e83d5006610bc14c81b7048a39bc0d341a999a606b4668861b199e16cc1258bd300562dec19a8cd70c7a08ac6348625199a0a842be8237104620bc41b87452716241415c86352a3a06a434f84bf10a21fec07d8581037108de3768a9d0d82142491a422b8c3606b431e824b005633445e98b7b19ae333c37683350b6608ac3118ccd054215f4903843b053d08ae3118ccd061a32c20d6c24b0c46186c0158a9d05c206b4167823704560852167c657059e461405582e4835b53440158a9d05f606b42848ccd19a62f4c5bd8cd7199e1bb419a866b0b5a46ea0d6c573035a12bc75142e18afa0a866668cd317a62dec66b8ccf0dda0cd42d693ad10d6207c425851d2715092e01586f9075e188c12582170c3633346698b7b19ae333c17083332709092e30d8a9d0862335c6698623199a53441a48ccf0cd616b4374843f08822414150844f04960d2c17d869f1082207c9c5843b0c5a31a21a5c3490cae0ebc37c82cf0516)) (q (ReplayFast.packedGroup 6 0x12479280bf817e004c5fe40bf8012396a024c04900263d748db85f0816700ac7b4407d9cb6004c03e40178fce1dc422d801702ad029e0019178814303e4009883d0e9e1d6c9474009822a01440ca8008811345e4770408786be3da2041c3351f16422203fc02b2b81016e295852f08e2137c7d940538a5a14c47d98f651e4900f60ca90488053121c8ac883c8027004c7ae4015891e3ec2009c03d00263c0c0c38fb0802708ac72d8177022a00ac432400d80560502004c02b0285000e7ae80a11f5e00247d984c10006039c06681cd00263e9c0068f25002a160c40c879103da06047d84015801202247d9401380123ecc0508faf00262d841fe8fa30206081472d401380123ecc0508faf09820ae407392cb0f21003608f81cd113a0e34295816d0b0605dc40c879103d9002600182b90142039c0048f5d00b6004c7d4800d00263ea40508faf01fa3b8400180091eba016c93587590efe005444e83c91e4a4a447a3401581423ebc07e8ee100263ea4935875f0f1e040c7d18053000600247ae805b0da61b3c15c80e7019a37247d3840b002a0ff40438a7f03d600a417b8f2502a2299a029c0131f52000c0048f5d00b60ae40508faf01ce014c0098fa9000600247ae805b05720284073800d9cb600348d483a280c304447924053820603f47d18ee124d61d7c3b1878f100655547da82131f4e0ff40f8401380263ec200acfa31eba3e9c2059140802700540098e5b000600247ae805b01423ebca95879110060184029841f172e3eaa030c0a11f5e00547ae80030012016ca95878b0eb6004c0308e5a80b7072c0e48fa7113a3c92029c0fd1dc2000c36786d50192372402380451f023c0c08c8052802b3d7400480030da61b3c0668dc902ee06040148f2480273d7400480a11f5e03440098f251f6200540598faa802b14c42ff40138006002444e8fa71eba3ec40e580a123563eba006c00900061b4c36780cd1b9205dc014859a801302847d7852b00123ea400680151cb653943a687530fce1dc43c7884d1f56150c7d88f2500263e9c0ea829e802b00340048fa901ce03f400a8ee11eba3eac2a18f25014e1d7c3c785f0801b00347ae80151f56150c01ecfb103023c9200ac0091f5203f4770804901423ebc295884d0fd21d6c030400d8a5600247d480a11f5e396c0068fab00860372006c5430f3100260508faf0012130c25f82a11f6900267d88009002a396c006818b1eb9005600186cf0daa032402a80150a9e107c4a2401581fa3b8402a852b00061b3c36a82b901423ebc064838d023e150c5d78fab032a3c0c0228f9b1f5a10844a2400d801214ac00180a11f5e396c7ae80151e4a150c7d592cf0f1e54ac0e3800c803b00ac0a240159eba0ae400990650ea6449a009c52b00061e0c006c3c91e8d00267ae8fa7001a396c081805508163ec40068e5b02063e8c1fe82d703960024770808f0a56000c15c80a11f5e0334064801302ee061c0c08f031e4a150c8c08fab12d601ac20a81888027023c30b88f711de0424447400d83960024770808f00060ae40738065007a3ec40c58c770e9a1d4c3fa878f05ba1e141e68f46801302847d780fd01fe396c7d18f5d07fa072c03f8fb080070ae40508faf01ce00347d880091cb6005477080ff1f463d740c5800300b600740098c771f4e1d4c1fe81cb2a81016e6e484c3097e12f47da8fab1f5a14ec2a093328027005477080131f52016c7d880091cb63d740c580a11f5e03fc7d1800d1b9200748ec86990d363ed48d886110bd90076001852b00263ea47ae80091cb600340508faf01923724002803f00823c0c7c0801d1f5617fc79285450a7a0eea00ec0030a563d740048e5b1f62003415c80e70a863c940e482628007004c7d48fb10012396c00a8ee11eba062c0508faf01fe3e8c032800d0572039c06680c91b9202fc7d584bf003a3ed416c869b2aaa06748ec87fd1e4a000c01f804117f61fd47e28f031f023e9c0e3811507263d1c21287870ada020a00ecfb10012396c7ae818b0572449c0508faf017e3eac25f80151dc2004c7d4805b1f62002472d8f5d031603fc7d1800d01ce37243a987570f1e200c77e8699003a03147d3401d81a203242b891992ab217b42b6801c817f004c7d480d10167107c24a847080273ec40048e5b002a3b847ae818b01423ebc07f8fa3001a0ae400983a30ea61d5c3c788032aaa0e947da8fad084e03bc06181f307f60ff47d38b311e7617d48f040159eba002472d803d1f620ae463b874f0eb60052053c0a124d63eba004c0fd1dc202847d780a71f5200247d58fb11eba040c7d1800d0572039c935875f0ec61e3c40184e92aaa030c7da952b030212741d885431e49029e0048fab001a03446e4841f092e0ed2004c0a11f5e12fc7ae80fd1dc23ec415c80cd172e20043ff90e90eb6395c78180610012116c29585311e4a0654037406181fa3b8400ac0e70145004e7ae80ff1f4603f472d80a11f5e3eac25f806b0572039c06880cf0086483403c85e10e9a1d5c3a887e51006004c34c869b1f6a46c43488fa70c62072ca2d93751f4219147d6401381423ebc25f82b901ce13ba006cfb3001a3eac0098ee11eba023c03580a11f5e130415c80e700c200548b3406180c202847d784c10372396c0818fa305a63e8415487ff0fee1d6c0538fad083a) (q (ReplayFast.packedGroup 6 0x16ac644802307d6085c13f88551fe61f14a0040cf8b56319a066c041117e0f1a029c62318e6188463895a701b616f41a386db0046085c11c823f045e093c63286e5019a033c3098052819f569c2de86db068e093c3108c7108660fc463280db0dca1c1c429903510b61d1406780dd0aae142c3a38a9102524dac64240dda75a19ac9ad8451285e15fca4282d7060e13a447888ef0335033e582935b148e3ab458040538dca14ac3d4862118e21954ad385bd28aa177c13f8281042e08fc06680cf00a619ac58240cf8e0e21543e286550b7a177c10b83550d7a0d6c429903510b620bc05688f1182e4c5c2289475275a4d6c482812d025e149c16b8307097e076485c8e74819b307c0568b0c818b0a7436493a306c5030e26a94de817f16b4335886b10da21bc40f88210e8a4e2c482847d0d3902ce378866b07be2872056c70710aa216c3d98745014f409c0bd9484814b1c9c20740a1863a0cfa04cc563145902269c5881f1082207481a866b26b6074c9d6887f2a121a7a043c8e500764cba03fc217003501f6335831929061a7203cc55f109e13941c0406181b6023202ec9771da2004202dc2b714be11544cb40578dd21bbc6894053961a4d842be8b0127c204ea028c1b30cca12e4384828d094e22641ea404983b20fa2023c02b16a100fe34494f8805b036c5c040298dc606442f4401d88ae16d42f340178e464b6a00ac03f18ee43ec8be40039f62000c2918f028027177424f8442801b150c82e400581ee4572001c003000a005c7d480291f560034792811500263ebc7368e5b0092005477084c1097a025c02b80ad2b863ecc7d6813f0a86109c11885048027004c0068f25002e3ea47d880051cda396c2468046802700a47d584d3001a3c9400b8fa91f6200140098753101e007405084710a5639b472d848d0ad200140068f2500523eac238853f022a372443480870035007601484991f55003600b8fa9000a004c001801d022e3d1c016800d1cb6010c03e87530f1e45e47ae87851dc1003600e8005001a022c0148fab0006001401a805b011100b608d8119006a00a47d580171f523ec46e4847b091200b2023c005002601e200ec149000a011c0d080510039011e0a0813f00ba417a01ec04318ed00a67d880171f520014009800322f23b840148f251cda2ff472d4029807a3eb42628028807b000c00291791dc2113c7d88013007a3c94298802905b63d74023956d1e8d011e48a8784807b3ec400b80bf1f5100a60028fb1002e3ea423f80130a6247043f69065101e1e0c2b48f470036045c05940179f620014009800300c23eac03580171f5e485c770808f00fe3eb4262803d014a396c41e80e900521d343a9852b0a5a14c4029878f1f663c9426a81e31eba14143c28f470132039476882d1072a3e9a01ec0611f56001400b8faf242e3b847d88013090e396c01e8281050e3c947ae8f811f46072402382ad236901fe00b8faf0842127ca6e401780c23eac7d880050026000c25f848300fe20043fe875122f23b8441e8e5b00123c947ae85310392005a03fc0611f563ec424184bf014a01fc72d40a581420014006808b29b90286002802b130d01fe07a84e880f320f40538ee080c30184002807e8093004c7d8848f107a1d5c40187530f1e03a400284e9098212f47d98fad045201247a34061800a000c044841f092a016e08a8f25022e3d1c0e7810b1f62004c02d81570eea1e34024c7851eb900b67d784d310d1005600994e522622182002c013002a3ea40168faf000a3b847ae81bb1e8e071c07c81ed0f1a1d44a728e5b0f161e0494880cc805b00547d480051dc23d740dd8f47038e004c0018dc9005a396c02180f103da1e343a8807908f64c2c35892b0805b001477080570352000c6e4802d09a6126c86688850a0100b67d580151f52105c7d8806b000a3b847ae81bb1e8e071c04880570352000c6e490cd110a00b48f382c1257a41347c08fa11f6601340fd87eb0fd21cd40048060805b004c0018fa301ee07b43c690e90fd63ecc26a84a30a0100560028ee11eba06ec7a381c700ae06a40018dc9002a2d9401688850092396c14384a1007a3ec47d185011e4a03dc26a81110ef23eca024cfab002603c40f6878d0f1e1d440248f812a92121c7d8404996ca3724a3282bd058a3e8c7d082db0d0900560028ee11eba06ec7a381c700263ebc07c81ed0f1a1d4400a80491cb619dc89340499f5e00547d584bf1eba004c07c8fb10906031200ac0051dc2015c0d4841f002a396c24b85a3293e184c8a24015800a3b847ae81bb1e8e071c0098faf01f207b43c68751224e00547d74005800a396c7ae80491f5e0054050404981863d1c7ae80051cb601247d4805f1f6202640748013000600b47d58487107a1d3c3a9875b0f1e07b4a7f81cb1f663e9c26a877b123e3e840528fa2805b124c269802c8187027c0d281be805b1404825860d0ee500167ae80051f5e01247d480c31f62004c0168fab090612fc062c0c5019b002479240c5839217c429880170f1100b624b802c800b01247d484a1000a00b47d5400580923ea401e8f25002606a406184a11eba17c43c687750f12072403380031d523ec4047853102ae00148da82a529ba110c21087691f5a140426280e309ae1fd41988fb505b23e8a024c049018703ac7ae40499f62) (ReplayFast.packedGroup 6 0x544a78ee30119064600a897100c242020c4c02b10aa20cc3e281891ff2005446c819d11d9062606d8ee311b226040488217012a024c9ea8354805b23d401688550322065400a808d10a640d40cd88e912da25d4373829d03420f640c4895e83431c749ad86612ae224d20cec3ef27dd066e00a84090321065600a808d10660254049863912ea1bec39689668323230442a87b30126023c1598217002a023401189308123008c00a402d802a215441988f50122488c0c887c9005600b20c8c8f510aa024441992230142064203fc07f0ba5064600a8061119102460c8819503221b6c06d8091118a4c8c4b1409190aa1ecc00a808f012602420cac015012638a430989348323036c4b689750177005404a8093265a441a048c3ef056500fe01588d2802b22dc4a08015035100de05480ab036e06ac0d7829d110600fc01b80e9063d005605d8091012a024c3928191089a4f140ce82bf032a3d2c0dd8f051ece066c7e885a908f6005473384a10a4a3f320cad5310e4a0654a9893dd278a0afc0488093006606842b7858f0b161d847898f49012602447a685311241068639285a4833b54c40ce87d9036634243928194833b023c04a819d1a0e4f1415d8ee9054a0f2c77987bf1db106760df95310e4a06cc0cac4b7219d06460c8802b0329066e392952d040644ea0cac62d11a6066c0478093126223040ca890a83374f1431086550c1e24d40478093118223d449e893705621ec4a27419588764e220c8c05b1281062699086c9244d05ee1a08240828732446fe40c38136027406a80d72a9500de01b86570b960a6c0614139867a00e2061c64b0966193a05bcfd31fca0ff47b740a59b2a1c5a02dc3bf00b50266978938a80fb1d9c163405b8c5200ac04c83ab00b605ec05280990756016c5a981950e4e4b6c5a481a90c5a2d1422a807d03221a0202dc09900b6030c4dd405b87561c9c96d861b00b606543168139016e02645b3413981321c9c96d8b76816f05dc0a884550aba02dc79e95171e21029609c8099814a0262061c1a90186062204cc1430c521c9c316862303360d4402d92db033a416c75481411e1631c421d8098833b0d4402d8ecd028618a4393819b06a2016c38786cd0c364b6c68b81a1033a3c3a0d0c62d18e23b5493c9055085207dc14382772a5e5384784867b000e3c0416a879a833b48d40a0419b8c52066c0a18351032a016c393861b25b618b43118af718d6340c22a9535033a3c446998ea92b81067639392db0aaa340a0cdc5cf087d050e0a1862d0cbd062639392db075614140c441438756050c5ef8623032a050c02d872725b60eac316819d0336319405f83d9243e2b8421d889083370eac0a1862d033a066c5e1419d97ea3aa4537419b833a06520a1c62d0c361c9c96d819b02860684193936d256a4ae4740848d1fe506860d48ea91515050e0cd83ab0e4e186c38786cb032a188c19a835100b61b7c96d81a10006178c0a18c65230e42220a1c05b0e4e186c96d83ab064e11d49b68477006a009495b80e1273a050a0d0c66b0cc240a40d0832718d63cfc0f786ad1619068623a8477006e081a0cdc2870cb1030e2af80c3031106560d4861b1d522a820c4c7270b49016e0d4805b0252066a02dc05b0e4e1c3c367812906ca186c0c48a5e832315f4272924280b7016c0ca812d034206a47548191066a1c9c38786df0c5a188c54b8abf0b5a0c320d0c72725b6029450d41958352016c393870f0d9e04a41b28ea914c9016e02d819503523aa4393870f0d9e04a41b286290c5a188c5308a5714ba067621d8e9280b7065428581a91d520644393870f0d9e04a41b286df0c364b6c19a812d0c5218b4311819b1336095c02d85ad1055066e393862d0c52068c042836a832b06a475481290e4e4b6c0ca812d132e068c39392db0c5218b4311828715623194555840b07b202fa0cac1a91d521c9c38786cf02520d9496d8a5a832306241d58a6883133aa40d4417b8c462d3a052c72725b60eac0529591206d055e37e816e827300ac5c1405980b204e42ab8cb7225a32ca09cc557197901660ab823d02720df4011821700b22e3c87b8bdf03660d1c0df83d5057a41ca02cc023042e08f40ab837d0c4204e488388550f8a05ec02c8237170505ee11b8b8080b306a48838853206a216c3a2805880f3199492f807907b2259400841398352055c0bd826f141a1c1c42a87c50272283487a8cc100462de410b93ec8273004439681391982008c5e883b316f105ee0bd855719ed05ee290826f2555055e0ab817b18de156c557417b82ae05ec2d78a7900fe4cda0bdc157005606a453c836f03ce1b8431082ab02f60044396855f09ca0dec2d2417b86da1584029415782ae189454f415780362a8c554821727f505161ab8b80827f00ac1e2413b8dce403205fc0bf26b5047ea4383350dda21ac3e2884b0237147c84441199052179a08bc6c706e50076377801c800b072c002411189a621c2084c5c306c100f6246803c80af1b8c02b4103875a0d0a077c041217103ae1ef8e9881d3170c12140e78de60cea052c3c10149033e37383df0e85014e5e18c6b0c46014c63983471516008c204822f019d03766358bc300a6188c5458c6b01ba08bc0118c7281bb0d1c7c686db01ba08e420481a719121b2c0d640dd8c260d1c310868d05be))))) (q (q (q (ReplayFast.packedGroup 6 0xa1c138828504f618bc36186c704fa55e403684670a9201d400d4193818a09ec1428317063a1b6c36c862f0dba36e44658192836b35d40bf8dae832755dc0d4411f823e19cc3318d54826b35141198d46823f0c846a640c5850e0312073c0090111031614286db1aea1ad43158dfb00a2122cac5409f9aea37ec2428df6811f1c5410c832280a70f7c19a83570f8a1f7420083df0f9e1f744359077210e039c1ff9209277e0b8c07b857f03dd01460298051278a06a2029c02b16ce0144029862318d5014e028809f018a047c5868053183e01441498c931082023c815411f80a63044028809f018a2bf41f9866b00a2186c63640c58352031459d8050818b01442268c710cae014c5e18c7518de30442d7811e813f18a4638405380b60146639809f0056014c63583b900c6215440f80511702062498d407380b21752028cc73013e06a40298c6b18ea01cc35d87c915fa31ac1dc8c6f00c6215440f931b0dc2088410b87c91066214c599843918ce0ccc19c890703fa129c39981b300a206d41fa8b17026a31c2029cc73013e06a406285cf081a014a062c02b1702188463880c50e5a0cb2062c02b08122b4c5c0862118e22d5418288d10c262dc204fc1a918e6027c06289ef01b62a2c04f80c518e231cc0c989ee835b41743d185c30715064e1a3806310be1f8c635802b032633fc0db873301460e8463a83d9277231b20c9cb6b182a1f2435d83591601031604f8c6b18e6194c0d6808d0352064c72686c9018a02345e18afd16ce501420283a0835b2a2c639809f035a00ac57e82cb033106b60318855005631ac1498b66813f31cc01581ad03d2027c3108c70813f018c42d874510aa1ecc04f8023042e029c0f341e9835a0db42e7805318e600ac2048ad283cf036c5aa41bb90fe02e20d6cc73005606b442a87c51786008c10b93ef16cd06b65e68c72834720d44368afa832749040d440ed81da0ab4185416784ea37f20abc23f004505561a68e70826702c459340ff9d2e068a06ec5e50005031e03a815481734efc90484cf07be0cd43f187cb041e0ffc20093ef20ee03dc0e681ba805319ac2d6836d00c600a49dd845128221d2442d83c7105e1d143cf8905285e12fc07d81ac800b072c16b80050f1e031a051c61d014502c613293f9298655ca051ceab0c32184c05181e71a221f241b740a38c26028c5248a590f922a7a051c61304ca110c031885f0fc606cc4b283d507b2070405c8af315fa4dac1ff82fb037e11e486691690162028a05cc96507b2184c13280b917062e1c9c1874910ce2e04330857d02ae1c4c37a40b98366110c1b687c901ba4dac0df8479219a45a405880ff0147034414583ad279216c2031d10700c61c1c3728cbc813f011401140638e0e1b8c8838063013e34e2031d10701461c2c88387031a86018c1cd40a399961c2c883819320da07a204fc7070dc61c2c88390130326332a031c167207e45b2024c40307fe0ad40e5822c808b085c10287b51086029c117823f01b6012414682af05660bfc183809f0d36011461893610afa0974611404581b6085c102886d1e620c9438388550f8a0d541ad86bd066e0114031409f81b608fc1178655042e0814421869d0cc2184c04f81331845027e04f820510863cc4192870710aa1f141ad8129014650bc9e98a8881474f4c542406381b63cc4192870710b620bc1b6869b01461d743ac879f04a217a43098c5711f23ee405c93608093085c10287b51086029c06d95a70f920db4a7e91ad0cc21a7c34e82ff060e13941038f531e620c9438388550f8a0d541ad833700920acc02280a30eba1e7c12885dd00c5012610b82050f6a210c05380db0f9246b4a7e86610d3a1394103869f05fe012453e40638c4a014c47e828104da018a103c36d084e1084312827f05020dfc06e404981b6569c3188217040a21b41b68f531e620c9438388550f8a0d541ad833702520a543d687d7040e3ee40249360840f4dac6654205865e215c81641ab8356112200ac0150e7107d600a826083e700541f240ef802a03ba0f8c0151f0907be00a919a829700540a54077802a01da05cc015017107b600a94aa83d7005415141d5802a42fa0e7c015226d071e00a9480837700549ca41b9802a39020d7c01525a506b600a92c68357005439a41a7802a1cc2063c015018d069600a90ea8347005439d41a1802a1cda0cdc01520c5065600a87b8832300544314089811237f2093c4e3024d062621d8b6681772e6459587c91a410256182826f0e41024e0118cc8812300ac5bc408f89ca54b2044c5231b290186a458140807f17d4317402d8112005600a802d10aa0252016c03f00c200b41fd8925036e22da01fc03f0122085c01587c511a624941ad8235116d00fe49887b3011e024c4609011007d018649b81a9002a01849118835005a0fec00888570e1601648838ebf12ad0186030896d017618844c040bb802a01844b68023005a260c88388550f66023c04982b104722322030c01500c220d442b8095a20e251a030c061126a025405d861312e902560308935127a18344984061812a024c2d9863a805b00540168061002a23d40c4808d005a184c00a910712e9062601688f5002a1c1c3718eab126901869ed8934805b23d442a8833005a06240c88195106624c49118015011a565403088ba832b) (ReplayFast.packedGroup 6 0x17402f849f00de11ec00c809b04ea01d43a687e71b5e03c40c58df71bea48347ed87eb099a14ac6ff80431c0101d60308c7729f636b200cc0190e9a11eca7d811080330bd424f847b0fce01b400c8ddb1bba3f6c3f584172a7e14ac6f1845d1bbe0794266809d1236049c6f2406d88f636f46dd84172a7e3f6c3f5845d1b7e14ac6e184cd013a010c6e240198fce43f4032847b00c207ec00c8ded1bd6105c7ed81a70a5614c40858d9f071e578202fc499000d01760d48013007a001c01f849f00de017c23d83d909ca1b1438a84f700ea079449d864b2af205c4168805d0e2a1b1432580610592178436c86a71be237146f282a726fe053c5a1405f8bc2466201fc007093200fc6bd8d810d8a1b0c36c87150d8e134426b84d50c92360c2a4857300b214b467c403f800e126424f8013007a11ec30e91991b0a047403640078026018436d86d900a218bc2f080071ae636046b795831af211fc6bd84d30bf635c41ed913b1acd001e0098051014a001c6e0848d1b7600fc02f816a800f1b6c36c80610c5e178405285fb01ea027c01f957d00be148c0038d92813f014436d86d90c5e178405285fb01ea123405e8dcd2b1e430c3a6809e81eb134c0308def1ba60f6c89d8d8a814b014436d80a501e9047613a8d74811f01846f6958f1b9d00f601e861d011d044623d806118ee36b203dc47b0bc201846c08def1c2e127c02080f31c2201ec20b874d0fce430c22e84cd1c4217dc6e9810183f24d3a047c08f018b1b6c02880c51b0203d670b848101db110c70840c580a21b6c0528d7b08fe55ea052c0510db61234705408f80261b6c24c8051011e35bc6e0848d1b76107ca0d816a811f00f436d849900a217ec26985e1011e14042218101014a02f60308d73091a37aa052c0a5091a35c41ed8d66800f36441ed8006814b37341ed8d88813f158cab2408f80c200f42fd85e11bde374c1ed8d8b0202044201ec03d010f06a403ac7110b4901b66bc8d7b1ade06346b8403d80da004c03786db0db218bc23d8499007a027c030808f010e01d46bc8d6d1aee35ec6b7918f00d6105c6ba82751ae207e405287bd0f3e06847488e8702160db46b5819723ad029616b90db01da0a94aa98d6680eb01d42908dba80eb1b6c36c862f08f603cc03d874d21860184388841100ea36c46d782751b560334743836d1b3a065c8c440758db61b64317847b01e6126436480751c0637cc13a8dcb019a2e7416a836d1c1246240cb8da3032213147028f97079d027e6e08d811c0e385c6da80f305ae072c03d81cf0eaa133426287c11c42386c7e08f971bc1023e2918d811c0e3f7c6da408780de365c6c68d691b3601d60e583fd0316446201ec0610e2210440098deb1ae637bc6d68de91b6e00f43a690c31bce09d46e38e911d0e0db46cf91890a46065c6c9406f80de35e40268d6e80db1b6c36c849f0c5d010e38882f903ca3b0c093401384fe004a01fc6db0ee5004e01f80131be900fe6ba803f04da000c021849900a212346fe404380c2379c0798e010db61b1436186d91caa37dc23d8b9c807f0184136803f0d861b246f38d75000637dc079804305aa120420b805129f618743a6874f1bfa1f9c3f58dff23620e5c6f9806d1f2e37648c88e6b06e2042c6d081e302da05dc9008dae80db37f46ba8481008601846f380f31bf2131423681cf0a5607142988fc51b4100fe36d86d9093200fa030c09f00c21b6c22182851bea0184028806d24760a142458dfa80db0a146fb828500c201442428dfb00c255e4036406f808601046dd406d8d6a567ca9d80bc80c355e4047806101160a1403681a90e22169428281631d850186043847b00da1b64142861d04e20a1c13d8daf000635d46dc80f103f201048fa874d218601d4504806100dd01d66ba8daf00da0bec3888715048e03d40528075018903d66d7806d05f604a40de94c3018b36842c4811d0e85027e14282871ae9021e36e81410e221c5404382850149021e36d86d90dba021a03ac6dd29860572030cd751b5e1c4438a86dd00ea06140ed80a5022a0182037cdaf0e221c546ba8075030a01bc0524075836a3682036c271050e05a418b806d0c3a014403a80d701c211bc0628285013d01d60b486c900ea3e344c5407580da1874028828703d205a4069807502ee0ef44998c8f01ea37ea03ac06d0c3a01d436c8285028505ae2918d8e82d301b430c806d0d8a05a419186b904e205ac05e923b27ad03d613d85e11aea000c6dc80f5090a448c6fb874d0bea430c9a98e0082d701b430e8051050e0a146fd8d75091e37f20b4c16902d6064c0f281e10d861b1c2a6419386220fe20b4c28500da05ac18881691be6064c109820703f9084e36d86d910ba313a103c61d00d907f636d81fc83271b240c941fd80a2110c21d8df482d31b240b48193a44e00420b4c6d90d92302c6078169181219940d48e01276a47ec5f8416b832605ac03686c30d921b1c132957303ca15320c9c6c30d92064c17582e92215064e0c981e98c3201b20c9c06d04ca18740c981e7ab4206a20c9c107018a035c28040c58d8a1b0c05e838280db023c03681a8811f1b2417582e7079d01b636c86db018a09ec036808f2aee18ba03ac7112b1101b636c86db018a0a1431786dd062e01b4044814103523504abb406d83261b6436d80c5062e)) (q (ReplayFast.packedGroup 6 0x523c370803f0022018c429903524be216c3a2946d2872076426082a510aa20cc35d821b0972248c06c4043987a31043328347034500a6664800d0052017402f80431652332c030948e8087332401f87c9187a010c68f405f80be332c0068029199201d4037948e80eb332401f801100c6217c3f188550f663104594943f204e0d1c93a406f99921b8401f800d0022018c42a87c500ba00a44299035106601841828c4106aa497c1a386bd07b22dcc1e7406199921b8401f801100c6214c81a885b0e8a21544198af511862ca4180830924be51b4a1c834707b20f8c26081ed24ee0f44295813280bf0fbc664405d8052332401f800d00562d6c5c08ad700870c14a478cca805300a40158b98805333241a880bb07de00fc664800d1a5200440318853206a215441987c506aa0ccc0148d2524ee332a014ccc906a2184c05d400d998e00fc6118cc9008601743e48ccb220e214c81a885b0e8a217c0378221043606ec0068ae3118600a4593834700be1d2434e93610d3e0f641f083e301f613041e881ed0a5602c202fc0070b861bf41a386d70a1209948838855103e1b84330866f0ce2182c30e844f00a210dc03083d91d321d0c184805e80c30d1c37e8265073e0f4429f80b080bf441c42988090dc21c6491581cd03da07bc2ad814b0a7100360308a9b0cae08640078cc91996018432b82190dc200fc4418147001901766648ccb220e214c81a802b007e2d6c02f80751696421443f866100b901d6665805f005623540078a9a80bf001c01f802b16b63324883885f0fc6216c3a286e115ae0c141479467290a4aa45ca83d90cc22d2c2e18265068e1bf436b860b22aa0e7c29f81228087332c02f895119922a6c883885310be40d403a800f008501d60038cc9220e217c3f1885b0e8a00fc61e8b25060a50fc7158095051e40ac95483d907c20f8c38c86610cde347407c8beb10fa170c0cd86fd04ca0d1c1428fa50dae182c77287d480df332402f8a9b21ee1aec4a88beb00c6081442a87b50fbe1f141aa8333001e2c948139275287d018610b805f005633245bc86bb1981017e01f8c23198e024c11782171992017c0308ccb0dc202b40038cc90b7a055cad3840915c6018c42a87c506aa0d1c35e824f0c262c74593826b00db18940284061881200ac5a58ad700c6215442d87b30e8a0fbc053405f99963324204802b07be017c4a98b99165604ec06787df10da0c0c20093bf2412073426781c70f1e0fbc8729109030217c202fccc9019e3324204802b060a103456b405da9f22e52021ca9b17d600fc61e8ccb02f621fc05c8b92807f3324030803f00ba0284046403f807e036c02f403f807e00ac6648ccb0086441c199834710aa02343e28beb1726347468f811b0f5d0186755805f9992023402ec03f1981010e01f8cc919962a6c10891070e5a21544298ba1106640d40468d1d24ee347a01fc03f044606a201fc043199200ac01f86210e5a2e645d0840d17dd010e0d48cc919961cb4a83802b17022e842068bec807f332454d8409042100f63e190351f3e482200cc43b00a1004e07b8194801b004414e865707a60d9c01b801a801303dc0e68194800f001c00c8009000e004c045803d001a1b0c36c86c70512127430e82771c0237dc2a780dd1425006600382890111004e00c8051007a1b6c0098df708fe562a009c00700ba37ec082800d007e014401e86db0d861b6438a801309a637d4140827700be010c9b6405f80c2379c6dc800704ee000c0fc8177001a1b6c36286c30d921b6438a86c70a56428c0738da10a9a369c7288df303ca24ec32582c91bb20044153843b16690176028803d090612246fb80131be900fe01e80070e221b6464888b3011100f600382891bf900661448006801b001c144800d0351004e00386db2afd0036ad080070946135c00381050a021aac6fd8dfd002600346fb4013800e030424e8df509120142006c4830c560142003c00d0c56001a006c087000e03140068619235d003604380070032004c028800d091a1b6c0d48007007a110c6d280871b66072405e86ab1c260b640c180f309be1b0c295858b0aa2383426481b901de37341368dba807b018438887150d6e0304707400d807a35ac0098051010e001c36d86d9088635e423f88771af646bc00685430d06016201ec03d0026014404380070db61b0c36c87152b0635e423f8d7b0d5600fc93c9153008705bc02c8876807f01846b98007007a004c0a486ab1b0a0b64033808709aa1b0c0d4858b1ada154407b8181039235f426481ee807b004c028800700c21c4438a86b71afe120c2448d7b018235e2009cd810db603b40308def00a2122c0098e1c8033186493c4013810e029426f8065000e1b0c0098db50d56150c7108da905b205fc0e481a90b16154470d84c903e9004e30c936c800f079c009800709e206a2009c03f000e11ec01e80130032370424f84991c2201ec02181671ba5010e02080611bde53ec3a687e71c2e105c3a880f300ca1b0c36382d5019a06340d7836d1c42042c8d88e1f0a92132caf081a52382054c6d44019807e001c01e801300ba017c24f806f003211ec03a874d0fce430c036847b00c2010c6f68dc71bd6105c080404388f6563c0478dcd082e54fc7ed87eb08ba37442958dd5099a02740218dd68033004c003803d007e) (q (ReplayFast.packedGroup 6 0x3c011802b25be02940d9801126ae0f64433857d016100a60d48023004200c454f400f804610240d480790052018c42a87c500c2017403c8029001e0eb403188550f8a00cc1b68023054a01840108703000e18bc2f082650006080412a879d0f2a089c0268f86806705dc01182a500c2008423d808b247e3dcc73e8129224e0d6cab0874f008204aa007c023004215842ab805118fe01644a5800e8053008c03c92df00520234008400f8332003a014c023208e06a2011c1a90052012411180330052018488388550f8a067402f806d006601243708029008a008c522803b14cd011603080290092008c0228a4880db00a43108aa500bf00a41f78033220e21543e2806100bb01c41ad40498066441c42a87c5005201840248023042e08bc87b800d14d20d5419985aa80932e8c019910710a640d442a8833005218841a38049045e08fc00685ab00ba49fc55183a915410176883885b0e8a34f430988b9116222bc14788bc8093008c01440338052008c014805d0c4200cc0308bdf00c6217c3f188550f8a1ecc00683471746085c117835b0b5604b40978a8914a62b3c1828048806700cc014405d8052008c10b8061005201748848621004633cc5ef804516350176014856100d900ce20680608053018401080790352017c014803304d2089478a805d00f601bc4e4407ba12221543e28071211101760308021146230040ac8d0480670084670807900be004496f8033031e028a019c0610042017c5ea833500ba148c019405f80f2017c038c129010d017e03188550f8a018441981a900f200ac0108357066600348e795950e6601ec0d9805f07ee0fd48ea828d00e23364a318cda80f3008454f4061858600ac5c3800d035201f40158061170601e42be93bb005601f43098b7e80f300ac5c1807f170201e402c8565109e14444dd9237002101fe0ab8215045e008a03cd09110a640d4370863100f101f6015802116f90186010862100c101c60108ce0800b03dc002403b842e02b2010c021007601c41dc81a9000e195c061808c8043008403e80710cae030c05d80710cae018c429903510aa207c1bc829d07b2099c00680a500fd02ee010807d00e2195c0618aa9011b02940064021805600340318855103e02342e8852700e2174c10b801b087210f441987c525be008403881b312ca0f6474c857d08f2032a010c2a519de250c5c3834703660d5c1ea8339053200840af408d80c621543e286bd0b5e2a8c662936b005604a40a2407d80e2196c04981a880e301c404683a703520fb41064071835200ec038807399fe0032038c03b003e01cc03e85cf001a017e1a381b312ca067c3f7815507aa06f40af8479037e01c42b58647257e45a402f809f07220d1203ec03b003e01cc00681b3033e163c92e834f00f9028e006807d83661fbc0aa80a680f70d1c67f80a280671b8484d4031861e213c2be831d1d620f6439682ef0056411c0188e99011a30045188ba902b200347578d0480631cb4823802b063a02ec03d8eb100fa00c47aa817d077e282405e80332106009a05ecf55077e332205dc2891ea902e62aa8050816306cc76040a788f200e2052c1b3053a06dc1e9933104b625da050c1f7094a014203dc07b2995001e0038884813f001c5f3409b800e156204ac0072365024e00392408123001c9c7408f800e4b62044c007264501ee003919e80eb001c38b405f800e1b5a014c02b00be0144014870300ea110c2b0843b011d01d603a805100be05dc0488129012601ec04a808880f715840448c8b01d6133c03d4093800e00a4008805f007601d404881370cae04c40d4888501d204a404d910710a640d404993bf0cc248a204dc05f0052024c04ac6e70e0e21543e29089170d024e008803b036e2f42044c56101124eca048c087007501ee1ef86e70e0e217c3f188530f9a40d403d8ad5119e4c3c1ff869701ee0bf40f74089968e0a4c56f407580a2017c014843b0ac206a403a808900761c1442a880519fe308428582350a51023e09f8ff081131b843738bc080eb00a4611405f8052014403a802b00be309a043d36b0019017e0bb805f11ae2d3c5d483df0ac24ffc94f8867214a217c0e684cf0fc64aa407b82d903dd017e0bb856100be214c42f90350f9a2f54670807ba6ee442402583350dce547c3f193cb19160f7c43392e301724aa483b84cf05b207342f1824d01ee06940f593f280eb00a4028856100ba01860158b7c80bb01ec02e82a500c2017c42f87e310a61f3481a89c9113e40cc4ee92090376518495482d503e1017603d805f10be1f8c429903500c2272444f90331356277490483ff214a4a7c0e6830305fa133c0f7402980a200a402e807480f730047c18a3080eb0234500856100df0234030c05f10aa1f14a598bd480bf424477b405d80ba2bc40d4405d8052023400d821721ee29ba018c007264100a6046803116f90036006805b0052308a01fc33507be1f1a014c1a9007e00a402e862d00190176660800d0c52332c02e83df17a10176028800d1996186c66380bf198500f601e94b2808703dc0f6403f8c460032014cb3b001b332c6648029001a4e34048400d801a188466040299622001c006888503510036664802908120244663800d198a00fc0068cc90022018c42b8ccb0dc2010ca478309198200a4664800d1996) (ReplayFast.packedGroup 6 0x9dc00182811f1e00ec1b6801108ee11d40708675006a05d43194011801a013c92b804925b6005c38980850102188c028917f00aa3fbc80080110c92030c3578161021100ee006804f009218a4042808100a2015480082e312921e84832804101c2013423a8af7006a3fbc311828700223f5401d86a51ddd0136006805100aa400417189490f42419402080e101ae07e403492571ff6012431192ed228a1c4c7f78419009a00440d587a302161aba020c049008211dc176852b02ca07140ad8f3280ab138434a403b812e0124042925700760e2c0d68651057e45a201dc029012e0214072808108d60824081916907f200ea028c00d24ae012406a80df01c611dc239918b0c464bb42158fef0e261e8c346900100230064008404f801a3ff47fa80bf016239ec7f782871faa013c31182770502111c0018f8f1ff6015c02a83c700a23f9c17c82f120023f2424885e5102d01560068ff51ffa02fc73d862304ee0a047c780b11fde111c7fd805701c6037c00181f92a6a03f41438fd500aa0db47b8952d00b205d437b80950daa15248bb807d015d016607b80031e6618cc0e482f903e6400202bc02900ae0db42628ffd017e39ec1438fd500060b540208f7101ee016479986330a624b341fc81dd1e9d016601484c500d6010434780051fcd015e014800d1ffa02fc73d80b11fde0a1c7ea800300aa0f1c3d0906500a23f9c7b888751e661a3c37c83470129014616a805101ee3dc2028c79f07ae072c7b8404f801a3ff405f8e7b0c520a1c7298eef1faa01ac1408f8f019a09dc00182d503f20f6c35289490b3e0144800868d0c62013c17982f91f923f9c0ff83dd0f4d013e014836d00060b5434a92590cea3ffc7f381d90ed60ff47b84049801a3ff400d80491fea02fc0588e7b1fde013c32182871dde18a413b82810b263f540018f8f04764002024c0490056015c73d804f0732070a02bc00d0036495c7fe8041017a3fbc8c58af7018203440709101002e400422182cd04b101260158041137601140a089991e190116a96800c80833dc402280411cf501160158f7102ee3ff40c081871e663c3408a88648083062c7fe403b928a0a641e74039801a2cec0d44037801a1c9403f85a4806718b400640318c460032017c18916f900a602d800c804f512432b829d06ce53a4441812507a6026c01b402580062334803852f1c75007e05b80b12805006e30d800c801f18a4006c05f001a009c0d4400d80be00cc00d803b054a003c0148305001a0d1c012804100c21994375943700fa48e2007c01f001d00a600f800f00660034020801b00762b9402c401f80be188400f402580be00340398210804301f40104023866a1bb4275400d803e1954006401f8352007c011807d001a015c0aa80251f1a0f5431f81c1014a0da403c81bd007204dca45402580fa055402b86d5069e029404e80a6803f008c03e800d0e26007c36a8021014a51f40128b4c803f01f45cf401b80460122006c07d0036027406480d301aa035c00f800d0112166200dc01b011200a40aa8057005e01e4053402f805e015c0aa8023037e06f423c9169219a25f401c8b31022a063c04f81d100d900be36886d311460292014c02300521b4436986cb011d00a600d802f0126008c022800d014a1b541e883d520e6508caac802304160a341ec807f012600a4018861d022d00a601485de808b006c044802300ba00840df847921a63f74022405d803600bc03d84b4805f008c0458021001a1b54051949907a9006e03a80230422017400d80a3001a0294271802e80bb0a5c1ea83d30da6567200dc0230422015c0aa81bf037a11e44be894500720f5400d8079022a063c21181e5014a01b407e8647012204840e8405780f60234052402380fa008a018c04100de018c02e805726e600ca011c1bf035200c400f80ab0152031c0458071010e008a038c1a90062007c05580c7015201c2063c01b004201ec09c4071835200c4734808b084600cc1ec804100fa0f5436a86cf0da60d1c0528021094e4f74022920527d20bd43058062808b0f541e981e524e500a6312946a801b01f4006402795e2213c015805b008a01c401483d900b60e9c2be802700b200cc376874b211100a60148eb080e32424014c05b005200ac022402980b6213c142832900da009c063833521121f0c81a87cd0afa0ca402f92df00e208340ef83d91316423484385910051031e02f807103be031c02c40cf86262802013c05b00be213c09481bd03be009c063c72d018e4b7c1d38909131616441c240278e5a031c09481bd0062070c78c805b00da45a401340cd9dde3f541568f8e8197202c436405188a60142062c48300a102fe2438050817b123402840bb8ac60142058c47f00a102b622a8050801b15dc00640a58af20032051c4af00190236258800c8117163400640878b1e003203fc58b001901f60d9800c80f7145c00640798a320032038c03123b500560338014801f003c678406f801e337a036c00f1411018e0078ce680c3003c65d405f801e2a9a02ec00f0d4d01660078bdc8093003c58c4045801e2e12020c00f19d900ee0078c2e8067003c67a4029801e344a011d4db01c900862ba800c803706c40064011823e04d2007c00f0812008a007c00f004228040108ce100c21b842b29387042e006c00685650052)))) (q (q (ReplayFast.packedGroup 5 0xcd4209857d001e023c6994029910653a4914829d00521b4cadd40018cd60004005c031001e0162000c3350cd619fc37483df007e019c000800b016a547c87287d1044e1f7c3cb8ec707fd00fe3358041007e01b41ef83350cfa19fc374800920ee20c42f18149008a15f400987dd109614242a640138802004c1ff4041866a19f4335867f0dd2003c0204045a542004c9b84041806200441ef896f145a0024843403f801e00c4681402380c60f7c19a866b00460ffc3ee87c506ae003c008812d142d008e03186e90cfe19ac33e83df294600340348009106219cc17d8013007e085c0078d0b11062c7a009c1c90025002610787d110e61f7c38f840100120ffa006c5ad066a0f7c374802306ea104c0e687d30fa220bc3ef85eb07fe01ac0094005800a0032001c289000500ee0378002804b0a14001401f84fe000a00bc275000500460088002801b33a4679866319dd0016002866b027900166758cf30ce63392001c033008a000c007800d010206a40228003001e54ec038803b0dbe007c03180450006006c9b68085006200940a48fc500f205cc143916f02ee02e42858041002e01240308055101a006483d8fd91ef2405c26680048083007c03180b9008a000c00d936d01110096012804d04ee01140018105003e006c007804100aa140403d84d50b9900960268277008a000c082801f00c6006c9b6800f0a02135c26a802480ab15f4047404d803e018c04280450062006c9ce81d1009a015c02a80ad0b5a19ac18d869c803f003c00f8075008a000c03d8500803f007c0078045000601cc27e401f808a000c00f8105001e022a00fc0450006003c456808d2806021400f953720b6023e03885a4803f500c022800300364db405b80bf003e00c40e8839d011e14c471f8e36811f32d40e98a10811b0114001800f020e022e27e850100e2080a042c085035102260568ff6810b003c00d80850062351c0398cb5017200647c3408580e6003c04280ad197102160078073008a000c00d936d00623fdc05c8d0300320212043c07b233101162728045035102162218fec810301cc0d4400d801a13f203fc071035100a6014928880fb00a4819400d86a6003203dc0290ce901e63b0800c80eb00a45984073a2020032038c725001901be386800c80db1bdc006406380523082030c02911f1017e0148b5680bb00a4614405b8052309a02cc0291899015e01489dc80ab00a44f3405180522d8a027c02918b1013601489de809300a4624404180522eea01dc70f001900d60148af8802f00a462b401187860032001c00d0c5a003430d8ffd000639ec05e8fef0cbe0032001c029009e) (ReplayFast.packedGroup 4 0x8e0198188802f007c00b8025000600c402f8b870066110c7ec8e8f1f763e5418282d500ca07e495987932186094c0168250803b0f7c000888126b601a40fc886b10da1f143e88821211220c4025810d044e03fc3c9801d13d500865d88bab171a0004056815101964aea009c04707be0142006d0890f8a1f743e187cd206a20c40419209277e0f7c0a684cf05c60ffc0218400800300e4000866b001e2f6a000c001005619ac0078b82801700444dd40098062003c5d340018cfa19ac33f86e9066a00042d6800b007600841ef800d00d200244188149008a004c2be87dd10961424299854d00450086005836d0ce619ac330800f009e00d400f8028802b147c28e809906ad002ea5180018cd6002c0188001066a19f4335867f0dd200fc03485e3049a01044188049065e20b49f7821d00424dc4a59853303ae044c286801480430004374867f0cd619f401f8049065e4fbc10e80690bc609340208831066a20b42849089009a4a842be8021001e2af2026c1c9221a07ac03b40498dd219fc33e800100d2178c126804110620f7c3ef886d08020ffc9048303039a0cd402490890f861cfc29981ec809305e40f7404187be0cd43e7820f0fa21f1442588730fbe4fbc844810f241210041ff821d039a0c0c0e381d5102a143c2c1403f87be)) (q (ReplayFast.packedGroup 3 0x135c27080a0802b004c0058009025a00cc0188039002a016c00b8bd4802b006400a4017835201fc01e4013801600cc018800919c20064009812d002b0ddc35f801480270044505400b801e00cc01c8011001202ec0058013002e00649c588270f96097c4e84017806200445184013806602ec018803900221ba4000801300ae01f44e48a1d14420074141401380021ba400c85ad2716074c40e80c50231002e0088a06801300cc0048011017626ea004c00b001e06a400f8025003600c401c8b870066017c0098b4f00122e94059800115b2220c3468443005e4072009c01b00722e1c0198023002e011c00980370041) (q (ReplayFast.packedGroup 2 0x410f8b15042e003c008800d000600147758027010e00a2002c001001206a40038a03000a09ca005c12d0015003e0008ce8801b006c0008aa08017014c006400380360174000c00b003e0094001800f006617840098001002a00c40088443019e3f647478f95203a5594346874d0c6243f41488fcf0c12) (ReplayFast.packedGroup 1 0x6600ac018801b0072004400480030002003c00289691452002c5fc400580022f5c00c8009000a17649f740058012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32415 : (runProg 6 (evenMask 217) (s32415,get4 s32415 0) p32415).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H4_R1.H1 := by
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
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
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
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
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
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4005 := (m.poolC true [11, 37] [2] 0 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4025 := (m.poolC true [11, 49] [2] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4033 := (m.poolC true [11, 52] [2] 0 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4077 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4325 := (m.poolC true [26, 37] [2] 0 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4345 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4449 := (m.poolC true [31, 50] [2] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4521 := (m.poolC true [37, 44] [2] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4525 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4529 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4541 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4549 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4637 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4673 := (m.poolC true [49, 50] [2] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4697 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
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
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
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
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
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
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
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
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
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
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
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
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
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
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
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
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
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
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6482 := (m.poolC false [20, 46] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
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
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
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
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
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
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h28 h30 h42 h46 h64 h80 h84 h93 h94 h102 h106 h108 h116 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u29 := (R u93 Z1447 93)
  have u110 := (R u46 Z2348 46)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u45 := (R u62 (R u46 (R u42 Z2354 42) 46) 62)
  have u48 := (R u62 (R u46 (R u42 Z2360 42) 46) 62)
  have u38 := (R u62 (R u46 (R u42 Z2365 42) 46) 62)
  have u14 := (R u62 (R u46 (R u42 Z2367 42) 46) 62)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s32415 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3691,(R Z7762 u28 28),(R u1 Z3 1)⟩,⟨(R u1 Z825 1),(R (R Z4853 u38 38) u102 102),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5498 u127 127),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2655,(R Z6566 u28 28),Z2655,Z2655⟩⟩,⟨⟨(R u84 Z181 84),Z3963,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u116 (R u84 Z1012 84) 116),(R (R Z4983 u14 14) u45 45),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨Z1822,(R Z5679 u127 127),Z1822,Z1822⟩,⟨Z2848,(R Z6847 u28 28),Z2848,Z2848⟩⟩,⟨⟨(R u71 Z364 71),Z4462,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1191,(R Z5250 u45 45),Z1191,Z1191⟩,⟨(R Z2079 u102 102),Z5803,(R Z2079 u102 102),(R Z2079 u102 102)⟩,⟨(R Z3069 u127 127),(R Z7091 u108 108),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨Z553,Z4711,Z553,Z553⟩,⟨Z1372,(R (R Z5369 u38 38) u102 102),Z1372,Z1372⟩,⟨Z2420,(R Z6014 u108 108),Z2420,Z2420⟩,⟨Z3443,(R Z7491 u28 28),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z3778,(R Z7827 u108 108),(R u65 Z21 65)⟩,⟨Z884,(R (R Z4882 u45 45) u127 127),Z884,Z884⟩,⟨(R u65 Z1692 65),(R (R Z5599 u38 38) u102 102),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u116 (R u84 Z2705 84) 116),(R Z6698 u108 108),(R u116 (R u84 Z2705 84) 116),(R u116 (R u84 Z2705 84) 116)⟩⟩,⟨⟨(R Z268 u14 14),Z4026,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R u93 Z1067 93),(R (R (R Z5007 u14 14) u38 38) u102 102),(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨Z1857,(R Z5701 u127 127),Z1857,Z1857⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),(R Z6880 u108 108),(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4519 u38 38) u102 102),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u84 Z1221 84),Z5283,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u46 (R u42 Z2147 42) 46),(R Z5825 u45 45),(R u46 (R u42 Z2147 42) 46),(R u46 (R u42 Z2147 42) 46)⟩,⟨(R (R Z3235 u61 61) u64 64),(R Z7211 u108 108),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R (R Z597 u80 80) u108 108),(R Z4748 u14 14),(R (R Z597 u80 80) u108 108),(R (R Z597 u80 80) u108 108)⟩,⟨Z1421,(R Z5400 u48 48),Z1421,Z1421⟩,⟨(R (R Z2501 u108 108) u110 110),(R Z6194 u28 28),(R (R Z2501 u108 108) u110 110),(R (R Z2501 u108 108) u110 110)⟩,⟨Z3503,(R Z7568 u28 28),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3827,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z907,(R Z4903 u127 127),Z907,Z907⟩,⟨Z1754,(R Z5628 u45 45),Z1754,Z1754⟩,⟨Z2757,Z6759,Z2757,Z2757⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4211 u38 38) u102 102),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1114,(R Z5047 u14 14),Z1114,Z1114⟩,⟨(R u7 Z1986 7),(R (R (R Z5726 u38 38) u45 45) u102 102),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6900,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R Z489 u106 106),(R (R Z4547 u38 38) u102 102),(R Z489 u106 106),(R Z489 u106 106)⟩,⟨(R u121 (R u93 Z1268 93) 121),(R Z5311 u127 127),(R u121 (R u93 Z1268 93) 121),(R u121 (R u93 Z1268 93) 121)⟩,⟨Z2232,(R (R Z5851 u48 48) u127 127),Z2232,Z2232⟩,⟨Z3328,(R Z7283 u108 108),Z3328,Z3328⟩⟩,⟨⟨(R (R Z703 u94 94) u110 110),Z4796,(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨Z1439,(R Z5442 u127 127),Z1439,Z1439⟩,⟨(R u121 Z2542 121),(R Z6386 u108 108),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3550,Z7615,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3866,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z948 84),(R Z4949 u14 14),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1790,(R Z5651 u127 127),Z1790,Z1790⟩,⟨Z2825,Z6813,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4326 u38 38) u102 102),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1146 7),Z5213,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2022 71),(R (R (R Z5742 u38 38) u102 102) u127 127),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z3019 57),(R Z6961 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z523,(R Z4654 u48 48),Z523,Z523⟩,⟨Z1328,Z5348,Z1328,Z1328⟩,⟨(R u42 Z2256 42),(R Z5870 u127 127),(R u42 Z2256 42),(R u42 Z2256 42)⟩,⟨Z3378,(R Z7418 u80 80),Z3378,Z3378⟩⟩,⟨⟨(R u71 Z748 71),Z4834,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1562,Z5475,Z1562,Z1562⟩,⟨Z2613,(R Z6478 u108 108),Z2613,Z2613⟩,⟨Z3617,(R Z7723 u108 108),Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3716,Z7769,(R u1 Z7 1)⟩,⟨(R u65 Z847 65),(R (R Z4857 u38 38) u102 102),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1641,Z5504,Z1641,Z1641⟩,⟨Z2659,Z6598,Z2659,Z2659⟩⟩,⟨⟨(R u84 Z186 84),Z3982,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u116 (R u84 Z1016 84) 116),(R (R Z4990 u14 14) u127 127),(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨Z1829,(R Z5685 u45 45),Z1829,Z1829⟩,⟨Z2863,(R Z6852 u108 108),Z2863,Z2863⟩⟩,⟨⟨(R Z386 u80 80),(R (R Z4470 u38 38) u102 102),(R Z386 u80 80),(R Z386 u80 80)⟩,⟨Z1202,Z5255,Z1202,Z1202⟩,⟨Z2083,(R Z5810 u127 127),Z2083,Z2083⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z7124 u108 108),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z561,(R Z4729 u127 127),Z561,Z561⟩,⟨Z1376,(R Z5383 u48 48),Z1376,Z1376⟩,⟨(R Z2427 u45 45),Z6070,(R Z2427 u45 45),(R Z2427 u45 45)⟩,⟨Z3469,(R Z7508 u108 108),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3784,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z888 u20 20),Z4889,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u65 Z1700 65),(R (R Z5603 u38 38) u102 102),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u116 (R u84 Z2710 84) 116),Z6723,(R u116 (R u84 Z2710 84) 116),(R u116 (R u84 Z2710 84) 116)⟩⟩,⟨⟨Z287,Z4038,Z287,Z287⟩,⟨Z1079,(R (R (R (R Z5011 u14 14) u38 38) u102 102) u127 127),Z1079,Z1079⟩,⟨(R (R Z1893 u38 38) u45 45),Z5705,(R (R Z1893 u38 38) u45 45),(R (R Z1893 u38 38) u45 45)⟩,⟨(R u116 Z2909 116),Z6887,(R u116 Z2909 116),(R u116 Z2909 116)⟩⟩,⟨⟨Z440,(R (R (R Z4526 u38 38) u48 48) u102 102),Z440,Z440⟩,⟨(R u84 Z1225 84),(R Z5288 u45 45),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R (R u42 Z2160 42) u58 58),(R Z5832 u45 45),(R (R u42 Z2160 42) u58 58),(R (R u42 Z2160 42) u58 58)⟩,⟨(R u126 Z3304 126),Z7227,(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨(R (R Z625 u29 29) u45 45),Z4775,(R (R Z625 u29 29) u45 45),(R (R Z625 u29 29) u45 45)⟩,⟨Z1426,(R Z5407 u127 127),Z1426,Z1426⟩,⟨(R (R (R Z2506 u80 80) u108 108) u110 110),(R Z6218 u108 108),(R (R (R Z2506 u80 80) u108 108) u110 110),(R (R (R Z2506 u80 80) u108 108) u110 110)⟩,⟨Z3519,(R Z7589 u28 28),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3833,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z915,(R (R (R Z4926 u14 14) u38 38) u102 102),Z915,Z915⟩,⟨(R Z1762 u106 106),Z5638,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R Z2766 u125 125),(R Z6785 u80 80),(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u71 Z318 71),Z4239,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1124 u94 94),(R Z5052 u14 14),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u7 Z1993 7),(R (R (R Z5730 u38 38) u45 45) u102 102),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2953 121),Z6906,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z493,(R Z4594 u48 48),Z493,Z493⟩,⟨(R u121 Z1276 121),Z5318,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2236 u108 108),Z5855,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3339,Z7336,Z3339,Z3339⟩⟩,⟨⟨(R u7 Z710 7),Z4807,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u93 Z1485 93),Z5451,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u121 Z2550 121),(R Z6410 u28 28),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3568,(R Z7647 u28 28),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3881,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z969,(R (R (R Z4955 u14 14) u38 38) u102 102),Z969,Z969⟩,⟨Z1799,(R (R (R Z5656 u38 38) u48 48) u102 102),Z1799,Z1799⟩,⟨Z2829,(R Z6825 u108 108),Z2829,Z2829⟩⟩,⟨⟨(R u7 Z335 7),Z4347,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1161 71),Z5217,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R Z2052 u38 38) u48 48),(R (R (R Z5746 u38 38) u102 102) u127 127),(R (R Z2052 u38 38) u48 48),(R (R Z2052 u38 38) u48 48)⟩,⟨(R u57 Z3029 57),Z6986,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z535,Z4673,Z535,Z535⟩,⟨(R Z1339 u94 94),Z5354,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R Z2267 u48 48),Z5958,(R Z2267 u48 48),(R Z2267 u48 48)⟩,⟨Z3385,(R Z7437 u80 80),Z3385,Z3385⟩⟩,⟨⟨Z775,(R (R Z4838 u38 38) u102 102),Z775,Z775⟩,⟨(R Z1574 u29 29),(R (R Z5481 u45 45) u48 48),(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨(R Z2635 u52 52),Z6498,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3644,(R (R Z7737 u28 28) u108 108),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3750,Z7779,(R u1 Z13 1)⟩,⟨(R u65 Z854 65),Z4870,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R Z1656 u80 80) u94 94),(R (R Z5587 u38 38) u102 102),(R (R Z1656 u80 80) u94 94),(R (R Z1656 u80 80) u94 94)⟩,⟨(R u116 Z2695 116),(R Z6614 u108 108),(R u116 Z2695 116),(R u116 Z2695 116)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3998,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1046,(R Z4997 u14 14),Z1046,Z1046⟩,⟨(R Z1839 u52 52),(R Z5691 u48 48),(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨Z2874,Z6862,Z2874,Z2874⟩⟩,⟨⟨(R u1 Z398 1),(R Z4483 u45 45),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u84 Z1209 84),(R (R (R Z5260 u38 38) u45 45) u102 102),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u121 Z2121 121),(R Z5815 u127 127),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u126 Z3200 126),(R Z7154 u108 108),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R Z571 u28 28),(R Z4738 u14 14),(R Z571 u28 28),(R Z571 u28 28)⟩,⟨Z1385,(R (R Z5390 u45 45) u48 48),Z1385,Z1385⟩,⟨Z2432,Z6118,Z2432,Z2432⟩,⟨Z3475,(R (R Z7527 u28 28) u108 108),Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3801,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z895,(R Z4893 u127 127),Z895,Z895⟩,⟨Z1706,(R (R (R Z5607 u38 38) u102 102) u127 127),Z1706,Z1706⟩,⟨Z2719,(R Z6733 u80 80),Z2719,Z2719⟩⟩,⟨⟨(R Z296 u102 102),(R Z4072 u14 14),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5026 u14 14),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1914,(R (R (R Z5718 u38 38) u48 48) u102 102),Z1914,Z1914⟩,⟨(R u116 Z2916 116),(R Z6891 u28 28),(R u116 Z2916 116),(R u116 Z2916 116)⟩⟩,⟨⟨Z467,(R (R Z4531 u38 38) u102 102),Z467,Z467⟩,⟨Z1232,(R (R Z5297 u48 48) u127 127),Z1232,Z1232⟩,⟨Z2198,(R Z5839 u48 48),Z2198,Z2198⟩,⟨Z3317,(R Z7250 u28 28),Z3317,Z3317⟩⟩,⟨⟨Z632,Z4781,Z632,Z632⟩,⟨Z1430,(R Z5416 u127 127),Z1430,Z1430⟩,⟨(R u57 Z2515 57),(R Z6314 u80 80),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3527,(R (R Z7593 u28 28) u108 108),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3854,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z938 u20 20),(R Z4935 u14 14),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1770,(R Z5642 u127 127),Z1770,Z1770⟩,⟨(R Z2771 u125 125),Z6793,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4270 u38 38) u102 102),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1129,(R (R Z5056 u14 14) u127 127),Z1129,Z1129⟩,⟨(R u71 Z2007 71),(R (R (R Z5734 u38 38) u48 48) u102 102),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z2961 121),(R Z6934 u80 80),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z503,(R Z4628 u45 45),Z503,Z503⟩,⟨Z1288,Z5324,Z1288,Z1288⟩,⟨(R Z2240 u108 108),(R Z5859 u127 127),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3353,(R Z7398 u80 80),Z3353,Z3353⟩⟩,⟨⟨(R u7 Z719 7),(R Z4812 u127 127),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R (R Z5456 u38 38) u45 45) u102 102),(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R (R u93 Z1496 93) u94 94) u125 125)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z6426,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3575,(R Z7674 u108 108),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3885,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u116 (R u84 Z1003 84) 116),(R Z4961 u14 14),(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨Z1813,(R (R Z5660 u38 38) u102 102),Z1813,Z1813⟩,⟨Z2834,(R Z6835 u108 108),Z2834,Z2834⟩⟩,⟨⟨(R u7 Z339 7),Z4423,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1169 71),Z5235,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2061,(R (R Z5750 u38 38) u102 102),Z2061,Z2061⟩,⟨(R u57 Z3033 57),(R (R Z6997 u28 28) u108 108),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z543,Z4683,Z543,Z543⟩,⟨Z1358,Z5358,Z1358,Z1358⟩,⟨Z2339,Z5978,Z2339,Z2339⟩,⟨Z3422,(R (R Z7448 u28 28) u80 80),Z3422,Z3422⟩⟩,⟨⟨(R (R Z782 u14 14) u48 48),Z4844,(R (R Z782 u14 14) u48 48),(R (R Z782 u14 14) u48 48)⟩,⟨(R u93 Z1582 93),(R Z5486 u45 45),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u116 Z2643 116),Z6530,(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨Z3651,(R (R Z7744 u28 28) u108 108),Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3757,(R Z7808 u108 108),(R u1 Z17 1)⟩,⟨Z869,Z4874,Z869,Z869⟩,⟨(R u1 Z1666 1),Z5594,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u116 (R u84 Z2699 84) 116),Z6650,(R u116 (R u84 Z2699 84) 116),(R u116 (R u84 Z2699 84) 116)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4014,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u93 Z1054 93),(R (R (R Z5003 u14 14) u38 38) u102 102),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R u116 Z1850 116),Z5696,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨Z2878,(R Z6870 u108 108),Z2878,Z2878⟩⟩,⟨⟨(R u65 Z421 65),Z4498,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u84 Z1215 84),(R (R Z5266 u38 38) u102 102),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u121 Z2128 121),(R (R Z5821 u45 45) u48 48),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3231,(R (R Z7198 u80 80) u108 108),Z3231,Z3231⟩⟩,⟨⟨Z580,(R (R Z4744 u14 14) u48 48),Z580,Z580⟩,⟨Z1390,(R Z5394 u45 45),Z1390,Z1390⟩,⟨(R Z2451 u127 127),Z6138,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3495,(R Z7548 u108 108),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3823,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z903 84),(R Z4897 u127 127),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u42 Z1720 42),Z5623,(R u42 Z1720 42),(R u42 Z1720 42)⟩,⟨(R (R Z2743 u54 54) u61 61),Z6753,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4104 u14 14),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1105,(R Z5042 u14 14),Z1105,Z1105⟩,⟨Z1923,(R (R Z5722 u38 38) u102 102),Z1923,Z1923⟩,⟨(R u57 Z2939 57),Z6895,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z478,(R (R Z4541 u38 38) u102 102),Z478,Z478⟩,⟨(R u57 Z1245 57),Z5305,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2213,(R (R Z5846 u48 48) u127 127),Z2213,Z2213⟩,⟨Z3323,(R Z7268 u108 108),Z3323,Z3323⟩⟩,⟨⟨Z647,Z4787,Z647,Z647⟩,⟨(R u84 Z1434 84),Z5437,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R u57 Z2525 57),(R Z6362 u28 28),(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3545,Z7607,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3861,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z943,(R (R (R Z4941 u14 14) u38 38) u102 102),Z943,Z943⟩,⟨Z1782,Z5647,Z1782,Z1782⟩,⟨(R u126 Z2809 126),(R Z6802 u108 108),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u71 Z327 71),Z4303,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u7 Z1139 7),Z5202,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2016 71),(R (R Z5738 u38 38) u102 102),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6940 u80 80),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z517,(R (R Z4648 u45 45) u127 127),Z517,Z517⟩,⟨(R (R Z1312 u28 28) u58 58),Z5343,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u42 Z2246 42),Z5864,(R u42 Z2246 42),(R u42 Z2246 42)⟩,⟨Z3372,(R (R Z7407 u80 80) u108 108),Z3372,Z3372⟩⟩,⟨⟨(R u7 Z725 7),(R Z4830 u45 45),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1553,(R (R Z5460 u38 38) u102 102),Z1553,Z1553⟩,⟨(R u116 Z2598 116),(R Z6454 u28 28),(R u116 Z2598 116),(R u116 Z2598 116)⟩,⟨Z3613,(R Z7708 u108 108),Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z163,Z3927,Z163,Z163⟩,⟨(R u84 Z1007 84),(R (R Z4965 u14 14) u127 127),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1817,Z5674,Z1817,Z1817⟩,⟨Z2839,(R Z6842 u28 28),Z2839,Z2839⟩⟩,⟨⟨(R u7 Z343 7),Z4449,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u71 Z1175 71),Z5244,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2075,(R Z5794 u45 45),Z2075,Z2075⟩,⟨(R u121 Z3048 121),(R Z7043 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z547,Z4697,Z547,Z547⟩,⟨(R Z1365 u28 28),(R (R (R Z5365 u38 38) u45 45) u102 102),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R (R Z2346 u110 110) u125 125),Z5998,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3428,(R (R Z7464 u80 80) u108 108),Z3428,Z3428⟩⟩,⟨⟨(R u1 Z814 1),(R Z4848 u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1604 u127 127),Z5494,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u116 Z2647 116),(R Z6546 u28 28),(R u116 Z2647 116),(R u116 Z2647 116)⟩,⟨Z3665,(R Z7751 u28 28),Z3665,Z3665⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3696,(R (R Z7763 u28 28) u108 108),(R u1 Z4 1)⟩,⟨(R u1 Z828 1),(R (R Z4854 u38 38) u102 102),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5500,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2656,Z6574,Z2656,Z2656⟩⟩,⟨⟨Z182,Z3967,Z182,Z182⟩,⟨(R u84 Z1013 84),(R Z4985 u14 14),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1823,(R Z5681 u45 45),Z1823,Z1823⟩,⟨Z2852,Z6848,Z2852,Z2852⟩⟩,⟨⟨(R u71 Z366 71),Z4463,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1196,(R Z5251 u48 48),Z1196,Z1196⟩,⟨(R Z2080 u102 102),Z5804,(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨Z3071,(R Z7097 u28 28),Z3071,Z3071⟩⟩,⟨⟨Z555,(R Z4719 u127 127),Z555,Z555⟩,⟨Z1373,(R (R Z5370 u38 38) u102 102),Z1373,Z1373⟩,⟨(R (R Z2423 u45 45) u48 48),Z6018,(R (R Z2423 u45 45) u48 48),(R (R Z2423 u45 45) u48 48)⟩,⟨Z3445,Z7493,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3780,(R Z7843 u108 108),(R u65 Z22 65)⟩,⟨(R Z885 u20 20),(R Z4885 u48 48),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u65 Z1694 65),(R (R (R Z5600 u38 38) u45 45) u102 102),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u116 (R u84 Z2707 84) 116),Z6713,(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩⟩,⟨⟨(R (R Z269 u14 14) u38 38),Z4030,(R (R Z269 u14 14) u38 38),(R (R Z269 u14 14) u38 38)⟩,⟨Z1072,(R (R (R Z5008 u14 14) u38 38) u102 102),Z1072,Z1072⟩,⟨(R u116 Z1863 116),Z5702,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u116 Z2905 116),Z6884,(R u116 Z2905 116),(R u116 Z2905 116)⟩⟩,⟨⟨(R u65 Z430 65),(R (R (R Z4521 u38 38) u45 45) u102 102),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1222,(R (R Z5285 u45 45) u48 48),Z1222,Z1222⟩,⟨(R u46 (R u42 Z2149 42) 46),(R (R Z5827 u45 45) u127 127),(R u46 (R u42 Z2149 42) 46),(R u46 (R u42 Z2149 42) 46)⟩,⟨(R u126 Z3301 126),Z7215,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨(R (R Z598 u80 80) u108 108),(R Z4749 u14 14),(R (R Z598 u80 80) u108 108),(R (R Z598 u80 80) u108 108)⟩,⟨(R u84 Z1422 84),(R (R Z5402 u48 48) u127 127),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R (R (R Z2502 u80 80) u108 108) u110 110),Z6198,(R (R (R Z2502 u80 80) u108 108) u110 110),(R (R (R Z2502 u80 80) u108 108) u110 110)⟩,⟨Z3505,(R Z7578 u28 28),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3828,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z908,(R Z4921 u14 14),Z908,Z908⟩,⟨(R (R Z1759 u102 102) u106 106),(R Z5629 u45 45),(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,⟨Z2758,(R Z6760 u108 108),Z2758,Z2758⟩⟩,⟨⟨(R u7 Z315 7),(R Z4221 u45 45),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1118,(R Z5048 u14 14),Z1118,Z1118⟩,⟨(R u7 Z1987 7),(R (R (R Z5727 u38 38) u45 45) u102 102),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2949 121),Z6903,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R Z490 u106 106),(R (R (R Z4549 u38 38) u102 102) u127 127),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R u121 Z1270 121),(R Z5312 u127 127),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2233,(R (R Z5852 u48 48) u127 127),Z2233,Z2233⟩,⟨Z3333,(R Z7287 u108 108),Z3333,Z3333⟩⟩,⟨⟨(R (R (R Z704 u80 80) u94 94) u110 110),(R Z4798 u127 127),(R (R (R Z704 u80 80) u94 94) u110 110),(R (R (R Z704 u80 80) u94 94) u110 110)⟩,⟨(R u84 Z1440 84),(R (R Z5443 u38 38) u102 102),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u121 Z2544 121),Z6390,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3563,(R Z7623 u108 108),Z3563,Z3563⟩⟩⟩,⟨⟨⟨Z88,Z3868,Z88,Z88⟩,⟨(R u84 Z950 84),(R Z4950 u14 14),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1791,(R Z5652 u127 127),Z1791,Z1791⟩,⟨Z2826,(R Z6814 u108 108),Z2826,Z2826⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4327 u38 38) u102 102),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1148 7),(R Z5214 u45 45),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2023 71),(R (R Z5743 u38 38) u102 102),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z3020 57),Z6976,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z525,(R Z4659 u48 48),Z525,Z525⟩,⟨(R Z1336 u94 94),Z5349,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R u42 Z2257 42),(R Z5871 u127 127),(R u42 Z2257 42),(R u42 Z2257 42)⟩,⟨Z3380,(R (R Z7419 u80 80) u108 108),Z3380,Z3380⟩⟩,⟨⟨(R u71 Z749 71),Z4835,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1563,Z5476,Z1563,Z1563⟩,⟨Z2626,Z6482,Z2626,Z2626⟩,⟨Z3619,(R Z7727 u108 108),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3719,(R Z7772 u108 108),(R u1 Z10 1)⟩,⟨(R u65 Z849 65),(R (R (R Z4858 u38 38) u102 102) u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z1653 u80 80) u94 94),Z5506,(R (R Z1653 u80 80) u94 94),(R (R Z1653 u80 80) u94 94)⟩,⟨Z2665,Z6602,Z2665,Z2665⟩⟩,⟨⟨(R u84 Z187 84),Z3986,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u84 Z1017 84),(R (R (R Z4991 u14 14) u38 38) u102 102),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1831,(R (R Z5686 u45 45) u127 127),Z1831,Z1831⟩,⟨Z2864,Z6856,Z2864,Z2864⟩⟩,⟨⟨Z387,(R (R Z4471 u38 38) u102 102),Z387,Z387⟩,⟨(R Z1203 u20 20),Z5256,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u57 (R u42 Z2086 42) 57),Z5811,(R u57 (R u42 Z2086 42) 57),(R u57 (R u42 Z2086 42) 57)⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R Z7129 u28 28),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z564,(R Z4730 u127 127),Z564,Z564⟩,⟨Z1377,Z5384,Z1377,Z1377⟩,⟨Z2428,(R Z6086 u108 108),Z2428,Z2428⟩,⟨Z3470,Z7514,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3786,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z891 84),Z4890,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u65 Z1701 65),(R (R Z5604 u38 38) u102 102),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u116 (R u84 Z2711 84) 116),Z6724,(R u116 (R u84 Z2711 84) 116),(R u116 (R u84 Z2711 84) 116)⟩⟩,⟨⟨Z290,Z4042,Z290,Z290⟩,⟨Z1082,(R Z5023 u14 14),Z1082,Z1082⟩,⟨(R Z1897 u45 45),(R Z5706 u127 127),(R Z1897 u45 45),(R Z1897 u45 45)⟩,⟨(R u116 Z2910 116),Z6888,(R u116 Z2910 116),(R u116 Z2910 116)⟩⟩,⟨⟨(R u42 Z450 42),(R (R (R Z4527 u38 38) u48 48) u102 102),(R u42 Z450 42),(R u42 Z450 42)⟩,⟨(R u84 Z1226 84),(R Z5289 u45 45),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2189,(R Z5835 u45 45),Z2189,Z2189⟩,⟨(R u126 Z3305 126),(R Z7238 u28 28),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨(R u93 Z628 93),Z4778,(R u93 Z628 93),(R u93 Z628 93)⟩,⟨Z1427,Z5409,Z1427,Z1427⟩,⟨Z2507,(R Z6298 u80 80),Z2507,Z2507⟩,⟨Z3521,(R Z7590 u28 28),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3835,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z917,(R Z4931 u14 14),Z917,Z917⟩,⟨(R (R Z1763 u102 102) u106 106),Z5639,(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R Z2767 u125 125),(R Z6786 u80 80),(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u71 Z319 71),Z4248,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1126 u94 94),(R (R Z5053 u14 14) u127 127),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u7 Z1995 7),(R (R (R (R Z5731 u38 38) u45 45) u102 102) u127 127),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2955 121),(R Z6913 u108 108),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z497,Z4600,Z497,Z497⟩,⟨(R u121 Z1277 121),(R Z5319 u45 45),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2237 u108 108),(R Z5856 u127 127),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3341,Z7337,Z3341,Z3341⟩⟩,⟨⟨(R u7 Z713 7),Z4809,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u93 Z1487 93),Z5452,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u121 Z2551 121),Z6414,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3570,(R (R Z7648 u28 28) u108 108),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3882,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z998 84),(R (R Z4958 u14 14) u45 45),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1802,(R (R Z5657 u38 38) u102 102),Z1802,Z1802⟩,⟨Z2830,Z6831,Z2830,Z2830⟩⟩,⟨⟨(R u7 Z336 7),Z4350,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1163 71),Z5219,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2053 u38 38),(R (R Z5747 u38 38) u102 102),(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨(R u57 Z3030 57),(R Z6988 u108 108),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z538,Z4674,Z538,Z538⟩,⟨(R Z1340 u94 94),(R Z5355 u45 45),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2332,Z5962,Z2332,Z2332⟩,⟨Z3386,(R (R Z7440 u80 80) u108 108),Z3386,Z3386⟩⟩,⟨⟨(R Z779 u14 14),Z4840,(R Z779 u14 14),(R Z779 u14 14)⟩,⟨(R Z1579 u29 29),(R Z5482 u45 45),(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨(R Z2637 u52 52),Z6502,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3645,(R Z7738 u28 28),Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3753,(R Z7787 u108 108),(R u1 Z14 1)⟩,⟨(R u65 Z856 65),Z4871,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R Z1658 u80 80) u94 94),Z5589,(R (R Z1658 u80 80) u94 94),(R (R Z1658 u80 80) u94 94)⟩,⟨(R u116 (R u84 Z2696 84) 116),Z6626,(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4002,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1048 u29 29),(R Z4998 u14 14),(R Z1048 u29 29),(R Z1048 u29 29)⟩,⟨Z1845,(R (R Z5692 u48 48) u127 127),Z1845,Z1845⟩,⟨(R Z2875 u127 127),Z6864,(R Z2875 u127 127),(R Z2875 u127 127)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4485 u48 48),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1210,(R (R (R Z5261 u38 38) u48 48) u102 102),Z1210,Z1210⟩,⟨(R u121 Z2123 121),(R Z5816 u127 127),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u126 Z3201 126),Z7176,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R Z572 u28 28),(R Z4739 u14 14),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨Z1386,(R Z5391 u45 45),Z1386,Z1386⟩,⟨Z2434,Z6126,Z2434,Z2434⟩,⟨Z3488,(R Z7535 u108 108),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3803,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z899,Z4894,Z899,Z899⟩,⟨Z1712,Z5619,Z1712,Z1712⟩,⟨Z2735,(R Z6738 u28 28),Z2735,Z2735⟩⟩,⟨⟨(R Z298 u102 102),(R Z4074 u14 14),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R (R Z5035 u14 14) u45 45) u127 127),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R Z1919 u102 102),(R (R Z5719 u38 38) u102 102),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u116 Z2921 116),Z6892,(R u116 Z2921 116),(R u116 Z2921 116)⟩⟩,⟨⟨Z469,(R (R Z4534 u38 38) u102 102),Z469,Z469⟩,⟨Z1235,Z5299,Z1235,Z1235⟩,⟨Z2202,(R Z5840 u48 48),Z2202,Z2202⟩,⟨Z3318,(R Z7252 u28 28),Z3318,Z3318⟩⟩,⟨⟨(R u93 Z635 93),Z4782,(R u93 Z635 93),(R u93 Z635 93)⟩,⟨(R u84 Z1431 84),Z5431,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u57 Z2518 57),(R Z6318 u80 80),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3528,(R Z7594 u28 28),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3858,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z940 u20 20),(R (R Z4936 u14 14) u127 127),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1771,Z5644,Z1771,Z1771⟩,⟨(R u126 Z2800 126),Z6794,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4271 u38 38) u102 102),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u7 Z1132 7),Z5196,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2010 71),(R (R (R Z5735 u38 38) u48 48) u102 102),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u121 Z2962 121),(R (R Z6936 u28 28) u80 80),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z512,(R Z4637 u45 45),Z512,Z512⟩,⟨Z1296,(R Z5326 u127 127),Z1296,Z1296⟩,⟨Z2241,Z5860,Z2241,Z2241⟩,⟨Z3355,(R Z7399 u80 80),Z3355,Z3355⟩⟩,⟨⟨(R u7 Z720 7),Z4826,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R Z5457 u38 38) u48 48) u102 102),(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z6434 u108 108),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3577,(R Z7690 u28 28),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3886,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z1004 84),(R Z4962 u14 14),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1814,(R (R Z5661 u38 38) u102 102),Z1814,Z1814⟩,⟨Z2836,(R Z6839 u28 28),Z2836,Z2836⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4426 u38 38) u102 102),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1171 71),(R (R Z5236 u38 38) u102 102),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2064,(R (R (R Z5751 u38 38) u102 102) u127 127),Z2064,Z2064⟩,⟨(R u57 Z3034 57),Z7003,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z544,Z4688,Z544,Z544⟩,⟨(R Z1362 u28 28),Z5360,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R (R Z2342 u110 110) u125 125),Z5986,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3424,(R (R (R Z7449 u28 28) u80 80) u108 108),Z3424,Z3424⟩⟩,⟨⟨(R Z783 u48 48),Z4845,(R Z783 u48 48),(R Z783 u48 48)⟩,⟨Z1585,(R (R Z5487 u45 45) u127 127),Z1585,Z1585⟩,⟨(R u116 Z2644 116),(R Z6534 u28 28),(R u116 Z2644 116),(R u116 Z2644 116)⟩,⟨Z3653,(R Z7747 u28 28),Z3653,Z3653⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3763,(R Z7812 u108 108),(R u1 Z18 1)⟩,⟨Z873,(R Z4875 u127 127),Z873,Z873⟩,⟨(R u1 Z1668 1),Z5595,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u116 (R u84 Z2701 84) 116),(R Z6658 u108 108),(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4018 u45 45),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1056,(R (R (R (R Z5004 u14 14) u38 38) u45 45) u102 102),Z1056,Z1056⟩,⟨Z1851,(R Z5697 u127 127),Z1851,Z1851⟩,⟨Z2888,(R Z6874 u108 108),Z2888,Z2888⟩⟩,⟨⟨(R u65 Z422 65),Z4502,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1217,(R (R (R Z5267 u38 38) u102 102) u127 127),Z1217,Z1217⟩,⟨(R u42 Z2138 42),(R (R (R Z5822 u45 45) u48 48) u127 127),(R u42 Z2138 42),(R u42 Z2138 42)⟩,⟨(R (R Z3232 u61 61) u64 64),Z7202,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R Z593 u80 80),(R Z4745 u14 14),(R Z593 u80 80),(R Z593 u80 80)⟩,⟨Z1391,(R (R Z5396 u45 45) u127 127),Z1391,Z1391⟩,⟨(R Z2452 u127 127),(R Z6154 u108 108),(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3498,(R Z7557 u108 108),Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z35,Z3824,Z35,Z35⟩,⟨(R u84 Z904 84),Z4899,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u42 Z1726 42),(R Z5624 u127 127),(R u42 Z1726 42),(R u42 Z1726 42)⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z6754 u28 28),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4107 u14 14),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1106,(R Z5043 u14 14),Z1106,Z1106⟩,⟨Z1977,(R (R Z5723 u38 38) u102 102),Z1977,Z1977⟩,⟨(R u57 Z2941 57),Z6896,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z480,(R (R Z4542 u38 38) u102 102),Z480,Z480⟩,⟨(R u57 Z1250 57),Z5307,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2226,(R Z5847 u48 48),Z2226,Z2226⟩,⟨Z3325,Z7273,Z3325,Z3325⟩⟩,⟨⟨Z683,(R (R Z4788 u38 38) u102 102),Z683,Z683⟩,⟨(R u84 Z1435 84),Z5438,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u121 Z2535 121),Z6370,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3546,(R Z7608 u108 108),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3862,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z944 84),(R Z4943 u14 14),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1787,Z5648,Z1787,Z1787⟩,⟨(R u126 Z2813 126),(R Z6808 u28 28),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u71 Z328 71),Z4308,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u7 Z1141 7),(R Z5207 u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2018 71),(R (R Z5739 u38 38) u102 102),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R (R Z6942 u80 80) u108 108),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z518,(R Z4649 u48 48),Z518,Z518⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5344 u45 45),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2250,Z5866,Z2250,Z2250⟩,⟨Z3373,(R Z7411 u80 80),Z3373,Z3373⟩⟩,⟨⟨(R u71 Z742 71),(R Z4831 u48 48),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1558,(R (R Z5461 u38 38) u102 102),Z1558,Z1558⟩,⟨(R u116 Z2599 116),Z6462,(R u116 Z2599 116),(R u116 Z2599 116)⟩,⟨Z3614,Z7713,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z3931 u38 38) u102 102),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u116 (R u84 Z1009 84) 116),(R Z4979 u14 14),(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨Z1818,Z5676,Z1818,Z1818⟩,⟨Z2840,(R Z6843 u28 28),Z2840,Z2840⟩⟩,⟨⟨(R u7 Z344 7),Z4450,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1182,(R Z5246 u127 127),Z1182,Z1182⟩,⟨Z2076,(R (R Z5795 u45 45) u127 127),Z2076,Z2076⟩,⟨(R u121 Z3058 121),(R Z7049 u108 108),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z548,Z4698,Z548,Z548⟩,⟨(R Z1366 u28 28),(R (R (R Z5366 u38 38) u48 48) u102 102),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R Z2347 u125 125),Z6002,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3430,(R (R Z7470 u80 80) u108 108),Z3430,Z3430⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4850 u38 38) u102 102),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1606,Z5495,Z1606,Z1606⟩,⟨(R u116 Z2649 116),(R Z6550 u28 28),(R u116 Z2649 116),(R u116 Z2649 116)⟩,⟨Z3670,(R Z7754 u28 28),Z3670,Z3670⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3708,(R (R Z7765 u28 28) u108 108),(R u1 Z5 1)⟩,⟨(R u65 Z843 65),(R (R Z4855 u38 38) u102 102),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1637,Z5501,Z1637,Z1637⟩,⟨Z2657,Z6578,Z2657,Z2657⟩⟩,⟨⟨(R u84 Z184 84),(R Z3971 u127 127),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u116 (R u84 Z1014 84) 116),(R Z4986 u14 14),(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨Z1825,(R Z5682 u45 45),Z1825,Z1825⟩,⟨Z2854,Z6849,Z2854,Z2854⟩⟩,⟨⟨(R u71 Z367 71),(R Z4466 u127 127),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1197,Z5253,Z1197,Z1197⟩,⟨Z2081,(R Z5806 u127 127),Z2081,Z2081⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),Z7112,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z557,Z4722,Z557,Z557⟩,⟨Z1374,(R (R Z5371 u38 38) u102 102),Z1374,Z1374⟩,⟨(R (R Z2425 u45 45) u48 48),Z6026,(R (R Z2425 u45 45) u48 48),(R (R Z2425 u45 45) u48 48)⟩,⟨Z3446,(R Z7497 u108 108),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3782,(R Z7845 u108 108),(R u65 Z23 65)⟩,⟨(R Z886 u20 20),(R Z4887 u48 48),(R Z886 u20 20),(R Z886 u20 20)⟩,⟨(R u65 Z1695 65),(R (R (R Z5601 u38 38) u48 48) u102 102),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u116 (R u84 Z2708 84) 116),(R Z6716 u80 80),(R u116 (R u84 Z2708 84) 116),(R u116 (R u84 Z2708 84) 116)⟩⟩,⟨⟨(R Z270 u38 38),Z4033,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1076,(R (R (R Z5009 u14 14) u38 38) u102 102),Z1076,Z1076⟩,⟨(R Z1866 u108 108),Z5703,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2907,Z6885,Z2907,Z2907⟩⟩,⟨⟨(R u65 Z431 65),(R (R (R Z4523 u38 38) u45 45) u102 102),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1223,(R Z5286 u45 45),Z1223,Z1223⟩,⟨(R u42 Z2151 42),(R Z5829 u45 45),(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨(R u126 Z3302 126),(R Z7217 u28 28),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z599,(R (R Z4750 u14 14) u127 127),Z599,Z599⟩,⟨Z1423,Z5403,Z1423,Z1423⟩,⟨(R (R (R Z2503 u80 80) u108 108) u110 110),Z6202,(R (R (R Z2503 u80 80) u108 108) u110 110),(R (R (R Z2503 u80 80) u108 108) u110 110)⟩,⟨Z3506,Z7585,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3829,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z909,(R Z4922 u14 14),Z909,Z909⟩,⟨(R (R Z1760 u102 102) u106 106),(R (R Z5631 u45 45) u127 127),(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨Z2761,(R Z6781 u80 80),Z2761,Z2761⟩⟩,⟨⟨(R u7 Z316 7),Z4231,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1121,(R (R Z5050 u14 14) u127 127),Z1121,Z1121⟩,⟨(R u7 Z1990 7),(R (R (R Z5728 u38 38) u45 45) u102 102),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2951 121),Z6904,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R Z491 u106 106),(R (R (R Z4550 u38 38) u102 102) u127 127),(R Z491 u106 106),(R Z491 u106 106)⟩,⟨(R u121 Z1271 121),Z5315,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2234,Z5853,Z2234,Z2234⟩,⟨Z3335,(R Z7289 u108 108),Z3335,Z3335⟩⟩,⟨⟨Z705,Z4800,Z705,Z705⟩,⟨Z1443,Z5448,Z1443,Z1443⟩,⟨(R u121 Z2547 121),Z6398,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3564,(R Z7627 u108 108),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3875,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z952 84),(R (R Z4951 u14 14) u127 127),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1793,(R (R Z5654 u38 38) u102 102),Z1793,Z1793⟩,⟨Z2827,Z6818,Z2827,Z2827⟩⟩,⟨⟨(R u71 Z333 71),(R Z4342 u48 48),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u7 Z1149 7),(R Z5215 u48 48),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2030,(R (R Z5744 u38 38) u102 102),Z2030,Z2030⟩,⟨(R u57 Z3021 57),(R Z6978 u108 108),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z526,(R Z4666 u48 48),Z526,Z526⟩,⟨(R Z1337 u94 94),(R Z5351 u127 127),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R u42 Z2258 42),(R Z5872 u127 127),(R u42 Z2258 42),(R u42 Z2258 42)⟩,⟨Z3382,(R Z7423 u80 80),Z3382,Z3382⟩⟩,⟨⟨(R u71 Z751 71),Z4836,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1571,Z5478,Z1571,Z1571⟩,⟨Z2632,Z6490,Z2632,Z2632⟩,⟨Z3620,(R Z7734 u28 28),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3722,Z7777,(R u1 Z11 1)⟩,⟨(R u65 Z851 65),(R Z4868 u45 45),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1654 u94 94),(R Z5507 u127 127),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R u116 Z2693 116),Z6606,(R u116 Z2693 116),(R u116 Z2693 116)⟩⟩,⟨⟨Z189,Z3990,Z189,Z189⟩,⟨Z1023,(R Z4993 u14 14),Z1023,Z1023⟩,⟨Z1833,(R Z5687 u48 48),Z1833,Z1833⟩,⟨(R Z2872 u127 127),Z6858,(R Z2872 u127 127),(R Z2872 u127 127)⟩⟩,⟨⟨(R u1 Z389 1),Z4478,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1205 u20 20),(R Z5257 u127 127),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u57 (R u42 Z2091 42) 57),Z5812,(R u57 (R u42 Z2091 42) 57),(R u57 (R u42 Z2091 42) 57)⟩,⟨(R u116 Z3106 116),(R Z7132 u28 28),(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R Z569 u28 28),(R Z4731 u127 127),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨Z1379,Z5387,Z1379,Z1379⟩,⟨Z2429,(R Z6110 u80 80),Z2429,Z2429⟩,⟨Z3471,(R Z7518 u108 108),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3787,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z892 84),Z4891,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u65 Z1703 65),(R (R Z5605 u38 38) u102 102),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u116 (R u84 Z2712 84) 116),(R Z6727 u108 108),(R u116 (R u84 Z2712 84) 116),(R u116 (R u84 Z2712 84) 116)⟩⟩,⟨⟨Z294,(R Z4046 u127 127),Z294,Z294⟩,⟨Z1088,(R Z5024 u14 14),Z1088,Z1088⟩,⟨Z1909,(R Z5707 u127 127),Z1909,Z1909⟩,⟨(R u116 Z2911 116),Z6889,(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨(R u42 Z456 42),(R (R Z4529 u38 38) u102 102),(R u42 Z456 42),(R u42 Z456 42)⟩,⟨(R u84 Z1227 84),(R (R Z5291 u45 45) u127 127),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2194,(R (R Z5836 u45 45) u127 127),Z2194,Z2194⟩,⟨(R u126 Z3306 126),(R Z7244 u108 108),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z629,Z4779,Z629,Z629⟩,⟨(R u84 Z1428 84),(R Z5411 u127 127),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u57 Z2509 57),(R Z6306 u80 80),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3522,(R Z7591 u28 28),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3837,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z932,(R Z4932 u14 14),Z932,Z932⟩,⟨(R (R Z1764 u102 102) u106 106),Z5640,(R (R Z1764 u102 102) u106 106),(R (R Z1764 u102 102) u106 106)⟩,⟨(R Z2769 u125 125),(R Z6788 u80 80),(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R u71 Z320 71),Z4266,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1127 u94 94),(R Z5054 u14 14),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u7 Z1996 7),(R (R (R Z5732 u38 38) u48 48) u102 102),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2956 121),Z6920,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z499,Z4602,Z499,Z499⟩,⟨(R u121 (R u93 Z1279 93) 121),(R Z5320 u48 48),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨(R Z2238 u108 108),Z5857,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3351,(R Z7339 u108 108),Z3351,Z3351⟩⟩,⟨⟨(R u7 Z714 7),Z4810,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u93 Z1490 93),(R Z5453 u127 127),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2556,Z6418,Z2556,Z2556⟩,⟨Z3572,Z7661,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3883,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u116 (R u84 Z1000 84) 116),(R (R Z4959 u14 14) u48 48),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨Z1805,(R (R Z5658 u38 38) u102 102),Z1805,Z1805⟩,⟨Z2832,Z6832,Z2832,Z2832⟩⟩,⟨⟨(R u7 Z337 7),Z4359,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1165 71),Z5220,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R Z2054 u38 38) u48 48),(R (R Z5748 u38 38) u102 102),(R (R Z2054 u38 38) u48 48),(R (R Z2054 u38 38) u48 48)⟩,⟨(R u57 Z3031 57),(R Z6992 u28 28),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z540,Z4679,Z540,Z540⟩,⟨Z1341,(R Z5356 u48 48),Z1341,Z1341⟩,⟨Z2334,(R Z5970 u80 80),Z2334,Z2334⟩,⟨Z3388,(R (R Z7444 u28 28) u80 80),Z3388,Z3388⟩⟩,⟨⟨(R (R Z780 u14 14) u48 48),(R Z4842 u48 48),(R (R Z780 u14 14) u48 48),(R (R Z780 u14 14) u48 48)⟩,⟨(R u93 Z1580 93),(R Z5484 u45 45),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u116 Z2640 116),Z6506,(R u116 Z2640 116),(R u116 Z2640 116)⟩,⟨Z3647,(R Z7741 u28 28),Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3754,Z7798,(R u1 Z15 1)⟩,⟨Z859,Z4872,Z859,Z859⟩,⟨Z1659,(R Z5590 u45 45),Z1659,Z1659⟩,⟨(R u116 Z2697 116),Z6634,(R u116 Z2697 116),(R u116 Z2697 116)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4005 u38 38) u102 102),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1049 u29 29),(R Z4999 u14 14),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R u116 Z1847 116),Z5693,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R Z2876 u127 127),(R Z6865 u108 108),(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4486 u48 48),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1212,(R (R Z5263 u38 38) u102 102),Z1212,Z1212⟩,⟨(R u121 Z2125 121),(R (R Z5819 u45 45) u48 48),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u126 Z3204 126),(R (R Z7192 u28 28) u80 80),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z574,(R (R (R Z4740 u14 14) u38 38) u102 102),Z574,Z574⟩,⟨Z1388,(R Z5392 u45 45),Z1388,Z1388⟩,⟨Z2438,(R Z6130 u28 28),Z2438,Z2438⟩,⟨Z3489,(R Z7542 u108 108),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3805,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z901 84),Z4895,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u42 Z1714 42),Z5620,(R u42 Z1714 42),(R u42 Z1714 42)⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z6744 u108 108),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z303 7),(R (R (R Z4077 u14 14) u38 38) u102 102),(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R (R Z1102 u30 30) u54 54),(R (R Z5036 u14 14) u48 48),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R Z1920 u102 102),(R (R Z5720 u38 38) u102 102),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u116 Z2923 116),Z6893,(R u116 Z2923 116),(R u116 Z2923 116)⟩⟩,⟨⟨Z472,(R (R Z4535 u38 38) u102 102),Z472,Z472⟩,⟨(R u57 Z1239 57),Z5301,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2207,(R Z5843 u48 48),Z2207,Z2207⟩,⟨Z3319,(R (R Z7253 u28 28) u108 108),Z3319,Z3319⟩⟩,⟨⟨(R u93 Z641 93),(R Z4783 u127 127),(R u93 Z641 93),(R u93 Z641 93)⟩,⟨Z1432,(R (R Z5432 u38 38) u102 102),Z1432,Z1432⟩,⟨(R u57 Z2521 57),(R (R Z6334 u80 80) u108 108),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3530,(R Z7596 u28 28),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3859,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z941 u20 20),(R Z4939 u14 14),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1773,Z5645,Z1773,Z1773⟩,⟨(R u126 Z2803 126),Z6795,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4284 u45 45),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u7 Z1135 7),(R (R Z5197 u38 38) u102 102),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2012 71),(R (R (R Z5736 u38 38) u48 48) u102 102),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z2963 121),(R Z6938 u80 80),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z514,(R (R Z4646 u45 45) u127 127),Z514,Z514⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5340,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u42 Z2244 42),(R Z5861 u127 127),(R u42 Z2244 42),(R u42 Z2244 42)⟩,⟨Z3357,(R Z7400 u80 80),Z3357,Z3357⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4827 u38 38) u102 102),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R Z5458 u38 38) u102 102),(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6438,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3579,(R Z7692 u28 28),Z3579,Z3579⟩⟩⟩,⟨⟨⟨Z141,Z3895,Z141,Z141⟩,⟨(R u116 (R u84 Z1005 84) 116),(R Z4963 u14 14),(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨Z1815,(R (R (R Z5662 u38 38) u102 102) u127 127),Z1815,Z1815⟩,⟨Z2837,(R Z6840 u28 28),Z2837,Z2837⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4427 u38 38) u102 102),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u71 Z1172 71),(R Z5239 u45 45),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2073,(R (R (R Z5752 u38 38) u102 102) u127 127),Z2073,Z2073⟩,⟨(R u121 Z3046 121),(R Z7012 u108 108),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z545,(R Z4691 u127 127),Z545,Z545⟩,⟨(R Z1363 u28 28),(R Z5362 u127 127),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z5990 u28 28),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3425,(R (R Z7452 u28 28) u80 80),Z3425,Z3425⟩⟩,⟨⟨(R (R Z784 u14 14) u48 48),Z4846,(R (R Z784 u14 14) u48 48),(R (R Z784 u14 14) u48 48)⟩,⟨(R u93 Z1590 93),(R Z5488 u48 48),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u116 Z2645 116),(R Z6538 u28 28),(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨Z3661,(R Z7749 u28 28),Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3775,(R Z7814 u108 108),(R u65 Z19 65)⟩,⟨Z881,(R (R Z4876 u45 45) u48 48),Z881,Z881⟩,⟨(R u1 Z1672 1),Z5596,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u116 (R u84 Z2702 84) 116),(R Z6674 u108 108),(R u116 (R u84 Z2702 84) 116),(R u116 (R u84 Z2702 84) 116)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4022 u48 48),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u93 Z1058 93),(R (R (R (R Z5005 u14 14) u38 38) u48 48) u102 102),(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨(R u116 Z1854 116),Z5698,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),Z6875,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u65 Z424 65),Z4506,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u84 Z1219 84),(R Z5277 u45 45),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u46 (R u42 Z2141 42) 46),(R Z5823 u45 45),(R u46 (R u42 Z2141 42) 46),(R u46 (R u42 Z2141 42) 46)⟩,⟨(R (R Z3233 u61 61) u64 64),Z7203,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R (R Z594 u80 80) u108 108),(R Z4746 u14 14),(R (R Z594 u80 80) u108 108),(R (R Z594 u80 80) u108 108)⟩,⟨Z1392,(R Z5397 u48 48),Z1392,Z1392⟩,⟨(R Z2453 u127 127),(R Z6174 u80 80),(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3500,(R Z7561 u108 108),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3825,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z905 84),(R Z4900 u127 127),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u42 Z1732 42),(R Z5626 u45 45),(R u42 Z1732 42),(R u42 Z1732 42)⟩,⟨Z2746,Z6756,Z2746,Z2746⟩⟩,⟨⟨(R u7 Z309 7),(R Z4112 u14 14),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1108,(R Z5044 u14 14),Z1108,Z1108⟩,⟨(R u7 Z1981 7),(R (R (R Z5724 u38 38) u102 102) u127 127),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z2946 57),(R Z6897 u108 108),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z483,(R (R Z4543 u38 38) u102 102),Z483,Z483⟩,⟨(R u57 Z1251 57),(R Z5309 u127 127),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2228,(R Z5848 u48 48),Z2228,Z2228⟩,⟨Z3326,(R Z7274 u108 108),Z3326,Z3326⟩⟩,⟨⟨(R (R (R Z701 u80 80) u94 94) u110 110),(R Z4792 u48 48),(R (R (R Z701 u80 80) u94 94) u110 110),(R (R (R Z701 u80 80) u94 94) u110 110)⟩,⟨(R u84 Z1437 84),Z5440,(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R u121 Z2538 121),Z6374,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3547,Z7613,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3863,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z945 84),(R Z4946 u14 14),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1788,(R Z5649 u127 127),Z1788,Z1788⟩,⟨(R u126 Z2816 126),Z6810,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 Z329 71),Z4322,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1143 7),Z5210,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2019 71),(R (R Z5740 u38 38) u102 102),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z6955 u108 108),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z519,(R Z4650 u48 48),Z519,Z519⟩,⟨Z1317,Z5346,Z1317,Z1317⟩,⟨Z2251,(R Z5868 u127 127),Z2251,Z2251⟩,⟨Z3375,(R (R Z7413 u28 28) u80 80),Z3375,Z3375⟩⟩,⟨⟨(R u71 Z745 71),Z4832,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1559,(R (R Z5462 u38 38) u102 102),Z1559,Z1559⟩,⟨(R u116 Z2602 116),Z6466,(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3615,(R Z7714 u108 108),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3939,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u84 Z1010 84),(R (R (R Z4980 u14 14) u38 38) u102 102),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1819,Z5677,Z1819,Z1819⟩,⟨Z2842,(R (R Z6844 u28 28) u108 108),Z2842,Z2842⟩⟩,⟨⟨(R u71 Z361 71),Z4458,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1184,(R (R Z5247 u38 38) u102 102),Z1184,Z1184⟩,⟨(R Z2077 u102 102),(R Z5800 u48 48),(R Z2077 u102 102),(R Z2077 u102 102)⟩,⟨(R u121 Z3059 121),(R Z7075 u80 80),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z550,Z4702,Z550,Z550⟩,⟨Z1369,(R (R Z5367 u38 38) u102 102),Z1369,Z1369⟩,⟨Z2401,Z6006,Z2401,Z2401⟩,⟨Z3437,(R (R Z7479 u80 80) u108 108),Z3437,Z3437⟩⟩,⟨⟨(R u1 Z819 1),(R (R (R Z4851 u38 38) u45 45) u102 102),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1614,Z5496,Z1614,Z1614⟩,⟨Z2651,(R (R Z6554 u28 28) u108 108),Z2651,Z2651⟩,⟨Z3689,(R (R Z7759 u28 28) u108 108),Z3689,Z3689⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3713,(R Z7767 u28 28),(R u1 Z6 1)⟩,⟨(R u65 Z845 65),(R (R Z4856 u38 38) u102 102),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1639,(R Z5502 u127 127),Z1639,Z1639⟩,⟨Z2658,(R Z6586 u108 108),Z2658,Z2658⟩⟩,⟨⟨Z185,(R Z3974 u14 14),Z185,Z185⟩,⟨(R u116 (R u84 Z1015 84) 116),(R Z4987 u14 14),(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨Z1827,(R Z5684 u45 45),Z1827,Z1827⟩,⟨Z2855,Z6851,Z2855,Z2855⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4469 u38 38) u102 102),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1198,Z5254,Z1198,Z1198⟩,⟨(R Z2082 u102 102),Z5809,(R Z2082 u102 102),(R Z2082 u102 102)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z7118 u28 28),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z559,(R Z4726 u127 127),Z559,Z559⟩,⟨Z1375,(R (R (R Z5372 u38 38) u102 102) u127 127),Z1375,Z1375⟩,⟨(R Z2426 u48 48),Z6030,(R Z2426 u48 48),(R Z2426 u48 48)⟩,⟨Z3449,Z7504,Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3783,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z887 u20 20),(R (R Z4888 u48 48) u127 127),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u65 Z1698 65),(R (R Z5602 u38 38) u102 102),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u116 Z2709 116),Z6720,(R u116 Z2709 116),(R u116 Z2709 116)⟩⟩,⟨⟨(R (R Z271 u14 14) u38 38),Z4035,(R (R Z271 u14 14) u38 38),(R (R Z271 u14 14) u38 38)⟩,⟨Z1077,(R (R (R Z5010 u14 14) u38 38) u102 102),Z1077,Z1077⟩,⟨Z1871,(R Z5704 u127 127),Z1871,Z1871⟩,⟨Z2908,(R Z6886 u80 80),Z2908,Z2908⟩⟩,⟨⟨Z436,(R (R (R Z4525 u38 38) u48 48) u102 102),Z436,Z436⟩,⟨Z1224,(R Z5287 u45 45),Z1224,Z1224⟩,⟨(R u46 (R u42 Z2154 42) 46),(R (R Z5831 u45 45) u127 127),(R u46 (R u42 Z2154 42) 46),(R u46 (R u42 Z2154 42) 46)⟩,⟨(R u126 Z3303 126),(R Z7223 u108 108),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R (R Z620 u14 14) u29 29),Z4772,(R (R Z620 u14 14) u29 29),(R (R Z620 u14 14) u29 29)⟩,⟨(R u84 Z1425 84),Z5405,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R (R Z2504 u80 80) u110 110),Z6206,(R (R Z2504 u80 80) u110 110),(R (R Z2504 u80 80) u110 110)⟩,⟨Z3517,(R Z7588 u28 28),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3830,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z910,(R Z4925 u14 14),Z910,Z910⟩,⟨(R Z1761 u102 102),(R (R Z5637 u48 48) u127 127),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2764,(R (R Z6783 u28 28) u80 80),Z2764,Z2764⟩⟩,⟨⟨(R u7 Z317 7),Z4234,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1123 u94 94),(R Z5051 u14 14),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u7 Z1992 7),(R (R (R Z5729 u38 38) u45 45) u102 102),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2952 121),Z6905,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R Z492 u106 106),(R (R (R Z4551 u38 38) u102 102) u127 127),(R Z492 u106 106),(R Z492 u106 106)⟩,⟨(R u121 (R u93 Z1274 93) 121),(R (R Z5316 u38 38) u102 102),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨Z2235,Z5854,Z2235,Z2235⟩,⟨Z3337,(R Z7322 u28 28),Z3337,Z3337⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4802 u38 38) u102 102),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u93 Z1484 93),Z5449,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u121 Z2548 121),Z6406,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3566,(R Z7639 u108 108),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3880,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z958,(R Z4953 u14 14),Z958,Z958⟩,⟨Z1796,(R (R (R Z5655 u38 38) u45 45) u102 102),Z1796,Z1796⟩,⟨Z2828,Z6823,Z2828,Z2828⟩⟩,⟨⟨Z334,Z4345,Z334,Z334⟩,⟨(R u71 Z1158 71),Z5216,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2036,(R (R Z5745 u38 38) u102 102),Z2036,Z2036⟩,⟨(R u57 Z3022 57),(R Z6982 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z529,(R (R Z4671 u48 48) u127 127),Z529,Z529⟩,⟨Z1338,(R (R Z5352 u38 38) u102 102),Z1338,Z1338⟩,⟨Z2262,Z5954,Z2262,Z2262⟩,⟨Z3384,(R Z7428 u80 80),Z3384,Z3384⟩⟩,⟨⟨Z764,(R Z4837 u127 127),Z764,Z764⟩,⟨Z1572,(R Z5480 u127 127),Z1572,Z1572⟩,⟨(R Z2634 u52 52),(R Z6494 u28 28),(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3642,(R Z7736 u28 28),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3729,(R Z7778 u108 108),(R u1 Z12 1)⟩,⟨(R u65 Z853 65),(R Z4869 u48 48),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R Z1655 u80 80) u94 94),(R Z5508 u127 127),(R (R Z1655 u80 80) u94 94),(R (R Z1655 u80 80) u94 94)⟩,⟨(R u116 Z2694 116),Z6610,(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3997,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1044 u29 29),(R Z4996 u14 14),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨Z1836,(R Z5689 u48 48),Z1836,Z1836⟩,⟨(R Z2873 u127 127),(R Z6859 u108 108),(R Z2873 u127 127),(R Z2873 u127 127)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4482 u45 45),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R Z1207 u20 20),(R (R Z5259 u38 38) u102 102),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u57 Z2097 57),(R Z5813 u127 127),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R Z3120 u108 108),(R (R Z7133 u28 28) u108 108),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R Z570 u28 28),(R Z4734 u14 14),(R Z570 u28 28),(R Z570 u28 28)⟩,⟨Z1384,(R Z5389 u127 127),Z1384,Z1384⟩,⟨Z2431,Z6114,Z2431,Z2431⟩,⟨Z3472,(R Z7526 u28 28),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3789,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z894 84),Z4892,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u65 Z1704 65),(R (R Z5606 u38 38) u102 102),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u116 Z2713 116),Z6731,(R u116 Z2713 116),(R u116 Z2713 116)⟩⟩,⟨⟨(R Z295 u102 102),(R Z4056 u14 14),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5025 u14 14),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1911,(R (R (R Z5717 u38 38) u45 45) u102 102),Z1911,Z1911⟩,⟨Z2913,Z6890,Z2913,Z2913⟩⟩,⟨⟨(R u42 Z460 42),(R (R Z4530 u38 38) u102 102),(R u42 Z460 42),(R u42 Z460 42)⟩,⟨Z1228,(R Z5294 u48 48),Z1228,Z1228⟩,⟨Z2196,(R (R Z5837 u45 45) u127 127),Z2196,Z2196⟩,⟨(R Z3315 u127 127),(R Z7248 u28 28),(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨(R u93 Z631 93),Z4780,(R u93 Z631 93),(R u93 Z631 93)⟩,⟨(R u84 Z1429 84),Z5412,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u57 Z2512 57),(R (R Z6310 u28 28) u80 80),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3524,(R Z7592 u28 28),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3839,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z935,(R Z4933 u14 14),Z935,Z935⟩,⟨Z1765,Z5641,Z1765,Z1765⟩,⟨(R Z2770 u125 125),(R (R Z6789 u80 80) u108 108),(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4269 u38 38) u102 102),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1128 u94 94),(R (R Z5055 u14 14) u127 127),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u7 Z1997 7),(R (R (R Z5733 u38 38) u48 48) u102 102),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2957 121),Z6926,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z500,(R Z4627 u45 45),Z500,Z500⟩,⟨(R u121 (R u93 Z1280 93) 121),Z5321,(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨(R Z2239 u108 108),Z5858,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3352,(R Z7357 u28 28),Z3352,Z3352⟩⟩,⟨⟨(R u7 Z716 7),Z4811,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R Z5455 u38 38) u102 102),(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R (R u93 Z1495 93) u94 94) u125 125)⟩,⟨Z2560,Z6422,Z2560,Z2560⟩,⟨Z3574,(R Z7663 u108 108),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3884,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z1001 84),(R Z4960 u14 14),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1808,(R (R Z5659 u38 38) u102 102),Z1808,Z1808⟩,⟨Z2833,Z6834,Z2833,Z2833⟩⟩,⟨⟨(R u7 Z338 7),Z4421,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u71 Z1167 71),(R Z5221 u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2055 u48 48),(R (R (R Z5749 u38 38) u102 102) u127 127),(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R u57 Z3032 57),(R Z6996 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z541,Z4681,Z541,Z541⟩,⟨Z1355,Z5357,Z1355,Z1355⟩,⟨Z2336,Z5974,Z2336,Z2336⟩,⟨Z3390,(R (R Z7446 u28 28) u80 80),Z3390,Z3390⟩⟩,⟨⟨(R (R Z781 u14 14) u48 48),Z4843,(R (R Z781 u14 14) u48 48),(R (R Z781 u14 14) u48 48)⟩,⟨(R u93 Z1581 93),(R Z5485 u45 45),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u116 Z2642 116),(R Z6518 u108 108),(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨Z3649,(R Z7743 u28 28),Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3756,(R Z7799 u108 108),(R u1 Z16 1)⟩,⟨Z864,Z4873,Z864,Z864⟩,⟨(R u1 Z1663 1),Z5593,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u116 Z2698 116),(R Z6638 u108 108),(R u116 Z2698 116),(R u116 Z2698 116)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4006 u38 38) u102 102),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u93 Z1051 93),(R (R Z5001 u14 14) u127 127),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨Z1848,Z5694,Z1848,Z1848⟩,⟨(R Z2877 u127 127),Z6866,(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨(R u65 Z418 65),Z4494,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u84 Z1213 84),(R (R Z5265 u38 38) u102 102),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u121 Z2126 121),(R (R Z5820 u45 45) u48 48),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126),(R Z7195 u80 80),(R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126),(R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126)⟩⟩,⟨⟨Z575,(R Z4742 u14 14),Z575,Z575⟩,⟨Z1389,(R Z5393 u45 45),Z1389,Z1389⟩,⟨Z2440,Z6134,Z2440,Z2440⟩,⟨Z3491,Z7547,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3806,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z902 84),Z4896,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1715,Z5622,Z1715,Z1715⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z6749 u80 80),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z304 7),(R (R (R Z4079 u14 14) u38 38) u102 102),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1103,(R (R Z5037 u14 14) u48 48),Z1103,Z1103⟩,⟨(R Z1921 u102 102),(R (R Z5721 u38 38) u102 102),(R Z1921 u102 102),(R Z1921 u102 102)⟩,⟨Z2928,Z6894,Z2928,Z2928⟩⟩,⟨⟨Z477,(R (R Z4539 u38 38) u102 102),Z477,Z477⟩,⟨(R u57 Z1244 57),(R Z5302 u127 127),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2212,(R Z5844 u48 48),Z2212,Z2212⟩,⟨Z3321,(R Z7254 u28 28),Z3321,Z3321⟩⟩,⟨⟨(R u93 Z644 93),Z4786,(R u93 Z644 93),(R u93 Z644 93)⟩,⟨Z1433,Z5434,Z1433,Z1433⟩,⟨(R u57 Z2524 57),Z6358,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3534,Z7605,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3860,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z942 u20 20),(R Z4940 u14 14),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1779,(R Z5646 u127 127),Z1779,Z1779⟩,⟨(R u126 Z2807 126),Z6799,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u71 Z326 71),Z4289,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u7 Z1137 7),(R Z5200 u45 45),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2013 71),(R (R (R (R Z5737 u38 38) u48 48) u102 102) u127 127),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z6939 u80 80),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z515,(R (R Z4647 u45 45) u127 127),Z515,Z515⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R Z5341 u38 38) u102 102),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u42 Z2245 42),(R Z5862 u127 127),(R u42 Z2245 42),(R u42 Z2245 42)⟩,⟨Z3359,(R Z7404 u80 80),Z3359,Z3359⟩⟩,⟨⟨(R u7 Z723 7),Z4829,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R u93 Z1499 93) u125 125),(R (R Z5459 u38 38) u102 102),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z6446,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3610,(R (R Z7693 u28 28) u108 108),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3923,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u116 (R u84 Z1006 84) 116),(R Z4964 u14 14),(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨Z1816,(R Z5673 u48 48),Z1816,Z1816⟩,⟨Z2838,(R Z6841 u28 28),Z2838,Z2838⟩⟩,⟨⟨(R u7 Z342 7),(R Z4441 u48 48),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1174 71),Z5243,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2074,(R Z5792 u45 45),Z2074,Z2074⟩,⟨(R u121 Z3047 121),(R Z7038 u80 80),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z546,Z4694,Z546,Z546⟩,⟨(R Z1364 u28 28),(R (R Z5364 u38 38) u102 102),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R Z2345 u110 110) u125 125),Z5994,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3427,(R Z7461 u80 80),Z3427,Z3427⟩⟩,⟨⟨Z811,Z4847,Z811,Z811⟩,⟨(R u93 Z1591 93),(R (R Z5493 u48 48) u127 127),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u116 Z2646 116),(R Z6542 u28 28),(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3663,(R (R Z7750 u28 28) u108 108),Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3776,(R Z7823 u108 108),(R u65 Z20 65)⟩,⟨Z882,(R Z4881 u45 45),Z882,Z882⟩,⟨(R u65 Z1689 65),(R Z5597 u127 127),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u116 Z2704 116),(R Z6690 u108 108),(R u116 Z2704 116),(R u116 Z2704 116)⟩⟩,⟨⟨Z247,Z4025,Z247,Z247⟩,⟨(R u93 Z1064 93),(R (R (R Z5006 u14 14) u38 38) u102 102),(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨(R u116 Z1856 116),Z5699,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),(R Z6878 u108 108),(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4510 u127 127),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u84 Z1220 84),Z5282,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u46 (R u42 Z2143 42) 46),(R Z5824 u45 45),(R u46 (R u42 Z2143 42) 46),(R u46 (R u42 Z2143 42) 46)⟩,⟨(R (R Z3234 u61 61) u64 64),Z7204,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R Z596 u108 108),(R Z4747 u14 14),(R Z596 u108 108),(R Z596 u108 108)⟩,⟨Z1393,(R Z5398 u48 48),Z1393,Z1393⟩,⟨Z2488,Z6190,Z2488,Z2488⟩,⟨Z3501,(R Z7563 u108 108),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3826,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z906 84),Z4901,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1741,(R Z5627 u45 45),Z1741,Z1741⟩,⟨Z2755,Z6757,Z2755,Z2755⟩⟩,⟨⟨(R u7 Z312 7),Z4206,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1112,(R (R Z5046 u14 14) u127 127),Z1112,Z1112⟩,⟨(R u7 Z1984 7),(R (R (R (R Z5725 u38 38) u45 45) u48 48) u102 102),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z2947 57),Z6898,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z488 u106 106),(R (R Z4546 u38 38) u102 102),(R Z488 u106 106),(R Z488 u106 106)⟩,⟨(R u121 Z1265 121),Z5310,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2230,(R (R Z5849 u48 48) u127 127),Z2230,Z2230⟩,⟨Z3327,Z7275,Z3327,Z3327⟩⟩,⟨⟨(R (R (R Z702 u80 80) u94 94) u110 110),Z4794,(R (R (R Z702 u80 80) u94 94) u110 110),(R (R (R Z702 u80 80) u94 94) u110 110)⟩,⟨(R u84 Z1438 84),Z5441,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u121 Z2541 121),Z6378,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3548,(R Z7614 u108 108),Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3864,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z947 84),(R Z4947 u14 14),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1789,Z5650,Z1789,Z1789⟩,⟨(R Z2821 u102 102),Z6811,(R Z2821 u102 102),(R Z2821 u102 102)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4325 u38 38) u102 102),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1145 7),(R (R Z5211 u38 38) u102 102),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2021 71),(R (R Z5741 u38 38) u102 102),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3018,Z6958,Z3018,Z3018⟩⟩,⟨⟨Z522,(R Z4651 u48 48),Z522,Z522⟩,⟨Z1322,Z5347,Z1322,Z1322⟩,⟨Z2252,Z5869,Z2252,Z2252⟩,⟨Z3376,(R Z7416 u80 80),Z3376,Z3376⟩⟩,⟨⟨(R u71 Z746 71),Z4833,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1560,(R (R (R Z5463 u38 38) u102 102) u127 127),Z1560,Z1560⟩,⟨Z2611,Z6470,Z2611,Z2611⟩,⟨Z3616,Z7715,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z3947 u48 48),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u116 (R u84 Z1011 84) 116),(R Z4982 u14 14),(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨Z1820,Z5678,Z1820,Z1820⟩,⟨Z2843,(R Z6845 u28 28),Z2843,Z2843⟩⟩,⟨⟨(R u71 Z363 71),Z4461,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1186,Z5249,Z1186,Z1186⟩,⟨(R Z2078 u102 102),(R (R Z5801 u48 48) u127 127),(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨(R u121 Z3060 121),(R (R Z7078 u80 80) u108 108),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z551,(R Z4706 u127 127),Z551,Z551⟩,⟨Z1370,(R (R Z5368 u38 38) u102 102),Z1370,Z1370⟩,⟨Z2418,Z6010,Z2418,Z2418⟩,⟨Z3441,(R (R Z7485 u80 80) u108 108),Z3441,Z3441⟩⟩,⟨⟨(R u1 Z823 1),(R (R (R Z4852 u38 38) u48 48) u102 102),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5497,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2652,(R Z6558 u28 28),Z2652,Z2652⟩,⟨Z3690,(R Z7760 u28 28),Z3690,Z3690⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32415 ok32415)
