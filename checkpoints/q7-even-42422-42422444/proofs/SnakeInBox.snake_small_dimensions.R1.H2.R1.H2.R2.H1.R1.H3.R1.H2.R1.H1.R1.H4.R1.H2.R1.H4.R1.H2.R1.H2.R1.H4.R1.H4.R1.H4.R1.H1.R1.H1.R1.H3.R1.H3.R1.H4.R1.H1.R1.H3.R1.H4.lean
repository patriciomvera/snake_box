import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H3_R1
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
private def s27325 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 864776895194464284) (lf 155653) (lf 155653)) (node (lf 128654404575370) (lf 1035933474257109050) (lf 128654404575370) (lf 128654404575370)) (node (lf 630813) (lf 1130507971215212582) (lf 630813) (lf 630813)) (node (lf 3342673) (lf 855785095410728998) (lf 3342673) (lf 3342673))) (node (node (lf 95118293082253) (lf 819749695013699628) (lf 95118293082253) (lf 95118293082253)) (node (lf 103916265447603) (lf 105559156768832) (lf 103916265447603) (lf 103916265447603)) (node (lf 1630363545429098570) (lf 828747002958528520) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 85771235721244)) (node (node (lf 13745439023113) (lf 819754093328646196) (lf 13745439023113) (lf 13745439023113)) (node (lf 1581121) (lf 131948912230476) (lf 1581121) (lf 1581121)) (node (lf 2023603) (lf 828753600296828940) (lf 2023603) (lf 2023603)) (lf 94561892663320)) (node (node (lf 2885984291) (lf 100061329965110) (lf 2885984291) (lf 2885984291)) (node (lf 1663051) (lf 126452293894246) (lf 1663051) (lf 1663051)) (node (lf 3162391) (lf 7674593214670058078230) (lf 3162391) (lf 3162391)) (lf 128649974726680))) (node (node (node (lf 1335435) (lf 1080949679992668188) (lf 1335435) (lf 1335435)) (node (lf 130304007577741) (lf 125351037075514) (lf 130304007577741) (lf 130304007577741)) (node (lf 6913040483) (lf 1130512369932877872) (lf 6913040483) (lf 6913040483)) (node (lf 3539301) (lf 936849888971980842) (lf 3539301) (lf 3539301))) (node (node (lf 927828394321723526) (lf 94566053527596) (lf 927828394321723526) (lf 927828394321723526)) (node (lf 105015777091751) (lf 1026926276210622528) (lf 105015777091751) (lf 105015777091751)) (node (lf 16175177901) (lf 828753600028393480) (lf 16175177901) (lf 16175177901)) (lf 9328721978)) (node (node (lf 86871821664394) (lf 98964100038708) (lf 86871821664394) (lf 86871821664394)) (node (lf 141300197695665) (lf 1080992560946430028) (lf 141300197695665) (lf 141300197695665)) (node (lf 7986798679) (lf 7674728317161321299980) (lf 7986798679) (lf 7986798679)) (lf 98964502642712)) (node (node (lf 99517413499043) (lf 864791192066850870) (lf 99517413499043) (lf 99517413499043)) (node (lf 44535388872717) (lf 1130517864806744072) (lf 44535388872717) (lf 44535388872717)) (node (lf 3277089) (lf 7453367393773962166294) (lf 3277089) (lf 3277089)) (lf 131949851967512))) (node (node (node (lf 4630814725) (lf 85770363387932) (lf 4630814725) (lf 4630814725)) (node (lf 909375) (lf 8456454202) (lf 909375) (lf 909375)) (node (lf 195719848542276) (lf 1130534361105285182) (lf 195719848542276) (lf 195719848542276)) (node (lf 3375481) (lf 882809992917844030) (lf 3375481) (lf 3375481))) (node (node (lf 10134659219) (lf 94566456295468) (lf 10134659219) (lf 10134659219)) (node (lf 12953526453) (lf 128649974612040) (lf 12953526453) (lf 12953526453)) (node (lf 131407411994831) (lf 891813890416492552) (lf 131407411994831) (lf 131407411994831)) (lf 131950724382796)) (node (node (lf 103914386137229) (lf 1080962874132201524) (lf 103914386137229) (lf 103914386137229)) (node (lf 15235326147) (lf 1080990361923141718) (lf 15235326147) (lf 15235326147)) (node (lf 140754267504828) (lf 6493992585651732906004) (lf 140754267504828) (lf 140754267504828)) (lf 125351036928024)) (node (node (lf 1324114369164140578) (lf 1080963973643862070) (lf 1324114369164140578) (lf 1324114369164140578)) (node (lf 184723389907016) (lf 1130496975025029142) (lf 184723389907016) (lf 184723389907016)) (node (lf 3522871) (lf 828753601639006240) (lf 3522871) (lf 3522871)) (lf 7084360458003596869660))) (node (node (node (lf 145137145552900) (lf 1053928083168247836) (lf 145137145552900) (lf 145137145552900)) (node (lf 1466419) (lf 105558888218688) (lf 1466419) (lf 1466419)) (node (lf 16040911075) (lf 6124985639985762959368) (lf 16040911075) (lf 16040911075)) (node (lf 85771235328024) (lf 1071978769453793374) (lf 85771235328024) (lf 85771235328024))) (node (node (lf 10537312389) (lf 1080958476085837868) (lf 10537312389) (lf 10537312389)) (node (lf 1564735) (lf 8456454216) (lf 1564735) (lf 1564735)) (node (lf 16175177937) (lf 828743704692031500) (lf 16175177937) (lf 16175177937)) (lf 131950724448368)) (node (node (lf 8191210140627843104918) (lf 1035926877187555380) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1468220762355195970) (lf 1080992560946430042) (lf 1468220762355195970) (lf 1468220762355195970)) (node (lf 3547567) (lf 6272586621870053474326) (lf 3547567) (lf 3547567)) (lf 6040387608)) (node (node (lf 1450149) (lf 1026920778652483638) (lf 1450149) (lf 1450149)) (node (lf 14094467220) (lf 1130534358689366042) (lf 14094467220) (lf 14094467220)) (node (lf 3211591) (lf 8191237162221244547104) (lf 3211591) (lf 3211591)) (lf 8486322014807327686684)))) (node (node (node (node (lf 548883) (lf 8412580074508629049372) (lf 548883) (lf 548883)) (node (lf 26941055131685) (lf 105561572507706) (lf 26941055131685) (lf 26941055131685)) (node (lf 192420910940246) (lf 1130525563401519142) (lf 192420910940246) (lf 192420910940246)) (node (lf 3490135) (lf 936849888703545382) (lf 3490135) (lf 3490135))) (node (node (lf 774698310208405636) (lf 8633895976193365557292) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 103916265447573) (lf 1080969471202082880) (lf 103916265447573) (lf 103916265447573)) (node (lf 131407546245323) (lf 6493974564656153624584) (lf 131407546245323) (lf 131407546245323)) (lf 1053928084040663068)) (node (node (lf 1261025489527685128) (lf 8633895980591412068404) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 175926222913568) (lf 126450683035724) (lf 175926222913568) (lf 175926222913568)) (node (lf 1859795) (lf 7453250294686092181516) (lf 1859795) (lf 1859795)) (lf 1035922479140667416)) (node (node (lf 15235063971) (lf 1053942375476838454) (lf 15235063971) (lf 15235063971)) (node (lf 1486246156249423938) (lf 131949852033136) (lf 1486246156249423938) (lf 1486246156249423938)) (node (lf 3293463) (lf 7305703369191469744150) (lf 3293463) (lf 3293463)) (lf 1053967664244621336))) (node (node (node (lf 1597603) (lf 1026906483658948636) (lf 1597603) (lf 1597603)) (node (lf 8707709976289488486540) (lf 8053686330) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 15504023779) (lf 1130534360165761072) (lf 15504023779) (lf 15504023779)) (node (lf 3441003) (lf 7674728333653995716650) (lf 3441003) (lf 3441003))) (node (node (lf 14026940557) (lf 864785692227010604) (lf 14026940557) (lf 14026940557)) (node (lf 105015642742935) (lf 1035933475465379904) (lf 105015642742935) (lf 105015642742935)) (node (lf 62129856929895) (lf 8191102041038283653128) (lf 62129856929895) (lf 62129856929895)) (lf 9329115194)) (node (node (lf 2214830107) (lf 864790090273521716) (lf 2214830107) (lf 2214830107)) (node (lf 9445602264933595545760) (lf 131949851967564) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 16577773750) (lf 7674521155976508391444) (lf 16577773750) (lf 16577773750)) (lf 100060658843672)) (node (node (lf 11611185285) (lf 100061598515254) (lf 11611185285) (lf 11611185285)) (node (lf 14027448519) (lf 1130494775330652172) (lf 14027448519) (lf 14027448519)) (node (lf 3391789) (lf 7674737329858134196246) (lf 3391789) (lf 3391789)) (lf 774704901707366428))) (node (node (node (lf 13221568645) (lf 1080949679992815644) (lf 13221568645) (lf 13221568645)) (node (lf 7583834161) (lf 125352379449402) (lf 7583834161) (lf 7583834161)) (node (lf 15369789637) (lf 1130525565817438282) (lf 15369789637) (lf 15369789637)) (node (lf 3473785) (lf 1071961177267748926) (lf 3473785) (lf 3473785))) (node (node (lf 12013723795) (lf 1053936877918847020) (lf 12013723795) (lf 12013723795)) (node (lf 1414164371814629418) (lf 6040502344) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 131957436235982) (lf 7231979435594699227144) (lf 131957436235982) (lf 131957436235982)) (lf 131950455947350)) (node (node (lf 846763051944411276) (lf 1026919677798481972) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 14161633475) (lf 128651317035094) (lf 14161633475) (lf 14161633475)) (node (lf 1720444884563509310) (lf 6494019607249497178132) (lf 1720444884563509310) (lf 1720444884563509310)) (lf 8053538840)) (node (node (lf 1035927981061849222) (lf 1053942375477067830) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 16174948559) (lf 1130517865746268182) (lf 16174948559) (lf 16174948559)) (node (lf 3473723) (lf 828755800662294560) (lf 3473723) (lf 3473723)) (lf 810733700873879580))) (node (node (node (lf 9731907717) (lf 810742494819418156) (lf 9731907717) (lf 9731907717)) (node (lf 12282405043) (lf 1053947873035092032) (lf 12282405043) (lf 12282405043)) (node (lf 16040911015) (lf 7305577260705321746440) (lf 16040911015) (lf 16040911015)) (node (lf 9060286488) (lf 8191246185913173721150) (lf 9060286488) (lf 9060286488))) (node (node (lf 1237015) (lf 1026915281094344748) (lf 1237015) (lf 1237015)) (node (lf 4362592311) (lf 1053968763756265544) (lf 4362592311) (lf 4362592311)) (node (lf 16174948529) (lf 6493929530858903093260) (lf 16174948529) (lf 16174948529)) (lf 85765799510040)) (node (node (lf 158331889221656) (lf 98964502954036) (lf 158331889221656) (lf 158331889221656)) (node (lf 127007486173379) (lf 131949851967578) (lf 127007486173379) (lf 127007486173379)) (node (lf 3227913) (lf 828750302432985110) (lf 3227913) (lf 3227913)) (lf 8053653528)) (node (node (lf 12416589961) (lf 1035927978309894198) (lf 12416589961) (lf 12416589961)) (node (lf 12618104422856248672326) (lf 1130507970812559392) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3424585) (lf 828753601907441700) (lf 3424585) (lf 3424585)) (lf 819740902544556060)))) (node (node (node (node (lf 1138821) (lf 864776898415689756) (lf 1138821) (lf 1138821)) (node (lf 1351106279510458404) (lf 125351037042746) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 2105567) (lf 1130507971483648042) (lf 2105567) (lf 2105567)) (node (lf 3244383) (lf 7305793449980110340134) (lf 3244383) (lf 3244383))) (node (node (lf 1187975) (lf 864785690750566444) (lf 1187975) (lf 1187975)) (node (lf 828761849185206420) (lf 1035933474257322048) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 9224444023324234498218) (lf 7453205256490795139080) (lf 9224444023324234498218) (lf 9224444023324234498218)) (lf 94567328710700)) (node (node (lf 50031738724379) (lf 98960878813236) (lf 50031738724379) (lf 50031738724379)) (node (lf 106115691389105) (lf 8456454220) (lf 106115691389105) (lf 106115691389105)) (node (lf 2023543) (lf 882806691430170636) (lf 2023543) (lf 2023543)) (lf 94566456066072)) (node (node (lf 8338730055520019054755) (lf 864791188845625398) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 128656485138570) (lf 1130491476527284232) (lf 128656485138570) (lf 128656485138570)) (node (lf 3162395) (lf 891813891356016662) (lf 3162395) (lf 3162395)) (lf 1053968763756265496))) (node (node (node (lf 1409359877) (lf 85769960652828) (lf 1409359877) (lf 1409359877)) (node (lf 401447) (lf 128649974693946) (lf 401447) (lf 401447)) (node (lf 15772475619) (lf 138002669437008) (lf 15772475619) (lf 15772475619)) (node (lf 3408241) (lf 936849889374634032) (lf 3408241) (lf 3408241))) (node (node (lf 11879587985) (lf 8855301941074556616748) (lf 11879587985) (lf 11879587985)) (node (lf 9076653869361651925158) (lf 1053947874377547840) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 7584211047) (lf 7453250292487068925960) (lf 7584211047) (lf 7584211047)) (lf 9060433992)) (node (node (lf 18143888187405) (lf 8633941016587685855284) (lf 18143888187405) (lf 18143888187405)) (node (lf 1597507) (lf 8053801046) (lf 1597507) (lf 1597507)) (node (lf 3080313) (lf 7010456383720266088468) (lf 3080313) (lf 3080313)) (lf 1080963973643681816)) (node (node (lf 15369281669) (lf 1080963973643829302) (lf 15369281669) (lf 15369281669)) (node (lf 14966972619) (lf 1130507969470382092) (lf 14966972619) (lf 14966972619)) (node (lf 3391797) (lf 7010483408616565243930) (lf 3391797) (lf 3391797)) (lf 774704903586414620))) (node (node (node (lf 11074183301) (lf 8634103132980131954716) (lf 11074183301) (lf 11074183301)) (node (lf 11879686289) (lf 126452293746746) (lf 11879686289) (lf 11879686289)) (node (lf 15906676901) (lf 1130534363252768862) (lf 15906676901) (lf 15906676901)) (node (lf 3219847) (lf 999906881764573252) (lf 3219847) (lf 3219847))) (node (node (lf 7748434236364146507923) (lf 1026915279752052780) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11584834533905444192282) (lf 131948912230472) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 202317723713616) (lf 7453367386077380771848) (lf 202317723713616) (lf 202317723713616)) (lf 126453166162010)) (node (node (lf 12819112095) (lf 98964100186164) (lf 12819112095) (lf 12819112095)) (node (lf 55530505183301) (lf 1053967664244621402) (lf 55530505183301) (lf 55530505183301)) (node (lf 3162371) (lf 882806691967041556) (lf 3162371) (lf 3162371)) (lf 1026926274868150296)) (node (node (lf 1368229) (lf 1026920777310224438) (lf 1368229) (lf 1368229)) (node (lf 6107619411) (lf 1130494776270176282) (lf 6107619411) (lf 6107619411)) (node (lf 3408193) (lf 882806692772347936) (lf 3408193) (lf 3408193)) (lf 810733703289798684))) (node (node (node (lf 1400971) (lf 810742496698466348) (lf 1400971) (lf 1400971)) (node (lf 12282388627) (lf 105558888251456) (lf 12282388627) (lf 12282388627)) (node (lf 9076870067985174806694) (lf 6493929528659879837704) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 126452897726488) (lf 8781587035567761784900) (lf 126452897726488) (lf 126452897726488))) (node (node (lf 1252030384833749010) (lf 1035922480751755308) (lf 1252030384833749010) (lf 1252030384833749010)) (node (lf 69823216705591) (lf 1080992560946430024) (lf 69823216705591) (lf 69823216705591)) (node (lf 974899) (lf 7674521151578461880332) (lf 974899) (lf 974899)) (lf 1026906483658555416)) (node (node (lf 10805829789) (lf 1035926878798266420) (lf 10805829789) (lf 10805829789)) (node (lf 1035941177349128326) (lf 1053967665184194660) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 3178765) (lf 8781370837496880168982) (lf 3178765) (lf 3178765)) (lf 126450682920984)) (node (node (lf 828759099600830600) (lf 1080963974181027894) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 6376087635) (lf 1130496975964553252) (lf 6376087635) (lf 6376087635)) (node (lf 3195211) (lf 855785095276511268) (lf 3195211) (lf 3195211)) (lf 85767678803996)))) (node (node (node (node (lf 1204359) (lf 85767947354140) (lf 1204359) (lf 1204359)) (node (lf 103915460059301) (lf 8053653562) (lf 103915460059301) (lf 103915460059301)) (node (lf 1712289) (lf 1130525563669954602) (lf 1712289) (lf 1712289)) (node (lf 3391845) (lf 8191291208715307974694) (lf 3391845) (lf 3391845))) (node (node (lf 1695883) (lf 94564040261676) (lf 1695883) (lf 1695883)) (node (lf 34638307581975) (lf 105561572720704) (lf 34638307581975) (lf 34638307581975)) (node (lf 16175177963) (lf 6493992579054663139336) (lf 16175177963) (lf 16175177963)) (lf 94567329103916)) (node (node (lf 711654513434574986) (lf 1026919677798334516) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 141300197744801) (lf 1053968763756265548) (lf 141300197744801) (lf 141300197744801)) (node (lf 8121147447) (lf 1071957875780075532) (lf 8121147447) (lf 8121147447)) (lf 98962086723608)) (node (node (lf 10773348923200854310916) (lf 8412580088802280210486) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 44535388921869) (lf 1130500272620437512) (lf 44535388921869) (lf 44535388921869)) (node (lf 3326235) (lf 7231979443291280621590) (lf 3326235) (lf 3326235)) (lf 1080992560946429976))) (node (node (node (lf 2483134469) (lf 1035913683047989276) (lf 2483134469) (lf 2483134469)) (node (lf 516139) (lf 126450683035706) (lf 516139) (lf 516139)) (node (lf 15772442787) (lf 1130512370872401982) (lf 15772442787) (lf 15772442787)) (node (lf 3539313) (lf 7305793455477668479024) (lf 3539313) (lf 3539313))) (node (node (lf 1204243) (lf 94563771940908) (lf 1204243) (lf 1204243)) (node (lf 9076653868811560468630) (lf 5771984968) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8523735147) (lf 7674638242969750470664) (lf 8523735147) (lf 8523735147)) (lf 9328869452)) (node (node (lf 103914386186389) (lf 98961818452020) (lf 103914386186389) (lf 103914386186389)) (node (lf 5033746499) (lf 1080989262411497558) (lf 5033746499) (lf 5033746499)) (node (lf 2056381) (lf 7305631310497920057364) (lf 2056381) (lf 2056381)) (lf 4832313368)) (node (node (lf 125906229436549) (lf 100061598548022) (lf 125906229436549) (lf 125906229436549)) (node (lf 16040845519) (lf 1130500273425743892) (lf 16040845519) (lf 16040845519)) (node (lf 3359031) (lf 891813891624452122) (lf 3359031) (lf 3359031)) (lf 774704905868115996))) (node (node (node (lf 1237127) (lf 8634112140179386712092) (lf 1237127) (lf 1237127)) (node (lf 16174817457) (lf 131949449314362) (lf 16174817457) (lf 16174817457)) (node (lf 61029808136231) (lf 828739306377019400) (lf 61029808136231) (lf 61029808136231)) (node (lf 3408255) (lf 1071965575314260038) (lf 3408255) (lf 3408255))) (node (node (lf 99516339626131) (lf 94566053756972) (lf 99516339626131) (lf 99516339626131)) (node (lf 12685058221) (lf 126450683035720) (lf 12685058221) (lf 12685058221)) (node (lf 16175194349) (lf 7674755336560062316552) (lf 16175194349) (lf 16175194349)) (lf 125353654730852)) (node (node (lf 14966579355) (lf 1080962874132316212) (lf 14966579355) (lf 14966579355)) (node (lf 125357547602052) (lf 1053968763756265562) (lf 125357547602052) (lf 125357547602052)) (node (lf 3260675) (lf 8191237155624174780436) (lf 3260675) (lf 3260675)) (lf 105561169854488)) (node (node (lf 12416508041) (lf 100064014581814) (lf 12416508041) (lf 12416508041)) (node (lf 1728709) (lf 1130507970409906202) (lf 1728709) (lf 1728709)) (node (lf 3547567) (lf 1071957877122252832) (lf 3547567) (lf 3547567)) (lf 819740899189112860))) (node (node (node (lf 1206988891270258692) (lf 810742498980167724) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 169328347856932) (lf 1053947873035124800) (lf 169328347856932) (lf 169328347856932)) (node (lf 1974501) (lf 7305586267904576503816) (lf 1974501) (lf 1974501)) (lf 774704907143184412)) (node (node (lf 100065692762246) (lf 1080958477025542188) (lf 100065692762246) (lf 100065692762246)) (node (lf 12886466742) (lf 6040502348) (lf 12886466742) (lf 12886466742)) (node (lf 1666396739890462770) (lf 7305604284502109274124) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 85769960259608)) (node (node (lf 12953329821) (lf 1080962875072053300) (lf 12953329821) (lf 12953329821)) (node (lf 44535120437257) (lf 1053968764695822438) (lf 44535120437257) (lf 44535120437257)) (node (lf 3326221) (lf 828753600967917590) (lf 3326221) (lf 3326221)) (lf 8456339480)) (node (node (lf 58827831877675) (lf 105558217064506) (lf 58827831877675) (lf 58827831877675)) (node (lf 52232909905947) (lf 1130534359360454692) (lf 52232909905947) (lf 52232909905947)) (node (lf 3178833) (lf 828755801064947750) (lf 3178833) (lf 3178833)) (lf 1053928081825677340))))) (node (node (node (node (node (lf 286725) (lf 864776895462899740) (lf 286725) (lf 286725)) (node (lf 1053936882281627786) (lf 1053947873035026490) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 191321063653404) (lf 1130512369261789222) (lf 191321063653404) (lf 191321063653404)) (node (lf 3227987) (lf 882806693175001126) (lf 3227987) (lf 3227987))) (node (node (lf 95118293049477) (lf 819749695282135084) (lf 95118293049477) (lf 95118293049477)) (node (lf 101716973740181) (lf 1026926274868330560) (lf 101716973740181) (lf 101716973740181)) (node (lf 1630363545429098538) (lf 7231817306008113594376) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 85770967367708)) (node (node (lf 18143619768329) (lf 819754093999734836) (lf 18143619768329) (lf 18143619768329)) (node (lf 35738356162593) (lf 8053768268) (lf 35738356162593) (lf 35738356162593)) (node (lf 2056419) (lf 7305658327697637818380) (lf 2056419) (lf 2056419)) (lf 94562832187416)) (node (node (lf 11208532131) (lf 100061598400566) (lf 11208532131) (lf 11208532131)) (node (lf 58829979623499) (lf 1080992561483350122) (lf 58829979623499) (lf 58829979623499)) (node (lf 3211543) (lf 6494019608349008805910) (lf 3211543) (lf 3211543)) (lf 131948912263192))) (node (node (node (lf 1597579) (lf 85770363273244) (lf 1597579) (lf 1597579)) (node (lf 6936768500368374268044) (lf 126450682921018) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 7181475939) (lf 1130514568956166192) (lf 7181475939) (lf 7181475939)) (node (lf 3359079) (lf 999900283755282474) (lf 3359079) (lf 3359079))) (node (node (lf 9731940489) (lf 94566456180780) (lf 9731940489) (lf 9731940489)) (node (lf 105015777091735) (lf 1026926276613275712) (lf 105015777091735) (lf 105015777091735)) (node (lf 15906676909) (lf 7231871349203642138632) (lf 15906676909) (lf 15906676909)) (lf 9328869434)) (node (node (lf 1286173) (lf 98964502691892) (lf 1286173) (lf 1286173)) (node (lf 141300197630113) (lf 128650914381900) (lf 141300197630113) (lf 141300197630113)) (node (lf 7986798647) (lf 8781532961585907662860) (lf 7986798647) (lf 7986798647)) (lf 100059450884120)) (node (node (lf 125905692565667) (lf 864791192469504054) (lf 125905692565667) (lf 125905692565667)) (node (lf 5436448781) (lf 1130525561388253192) (lf 5436448781) (lf 5436448781)) (node (lf 3195173) (lf 7674728322658879438870) (lf 3195173) (lf 3195173)) (lf 8456699928))) (node (node (node (lf 9463472261) (lf 1026906483659063324) (lf 9463472261) (lf 9463472261)) (node (lf 1450033) (lf 1035953265466703930) (lf 1450033) (lf 1450033)) (node (lf 195719848542244) (lf 1130514570432561222) (lf 195719848542244) (lf 195719848542244)) (node (lf 3408249) (lf 891817192172601406) (lf 3408249) (lf 3408249))) (node (node (lf 10403094675) (lf 94563771973676) (lf 10403094675) (lf 10403094675)) (node (lf 105565532897460) (lf 131948912148552) (lf 105565532897460) (lf 105565532897460)) (node (lf 131957436268774) (lf 936849886690279432) (lf 131957436268774) (lf 131957436268774)) (lf 9329115212)) (node (node (lf 720662262378037388) (lf 98964502806580) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 13624729795) (lf 126452293746774) (lf 13624729795) (lf 13624729795)) (node (lf 69826438225983) (lf 828753600833699860) (lf 69826438225983) (lf 69826438225983)) (lf 126450682773528)) (node (node (lf 12282290339) (lf 100063611813942) (lf 12282290339) (lf 12282290339)) (node (lf 1513271052884082760) (lf 1130500273559961622) (lf 1513271052884082760) (lf 1513271052884082760)) (node (lf 3359035) (lf 7231871362397781671968) (lf 3359035) (lf 3359035)) (lf 810733699665920028))) (node (node (node (lf 1188989885655097348) (lf 1080949680529866780) (lf 1188989885655097348) (lf 1188989885655097348)) (node (lf 3691421747) (lf 105559156654144) (lf 3691421747) (lf 3691421747)) (node (lf 15504007367) (lf 6493920521460625080328) (lf 15504007367) (lf 15504007367)) (node (lf 94567060045848) (lf 7305793463174249873470) (lf 94567060045848) (lf 94567060045848))) (node (node (lf 12147990677) (lf 94566053789740) (lf 12147990677) (lf 12147990677)) (node (lf 35738356244535) (lf 1080989262411497544) (lf 35738356244535) (lf 35738356244535)) (node (lf 16175177905) (lf 7010429357724455305228) (lf 16175177905) (lf 16175177905)) (lf 9329164408)) (node (node (lf 1318945) (lf 1053941275965472820) (lf 1318945) (lf 1318945)) (node (lf 1468229558448218178) (lf 128650914381914) (lf 1468229558448218178) (lf 1468229558448218178)) (node (lf 3383707) (lf 828747003898052630) (lf 3383707) (lf 3383707)) (lf 125351037042712)) (node (node (lf 12416491657) (lf 1026920779055136822) (lf 12416491657) (lf 12416491657)) (node (lf 52232641470487) (lf 1130494776672829472) (lf 52232641470487) (lf 52232641470487)) (node (lf 3227975) (lf 8781532972581023940640) (lf 3227975) (lf 3227975)) (lf 8633895967397272535068)))) (node (node (node (node (lf 548899) (lf 8486367050803601473564) (lf 548899) (lf 548899)) (node (lf 26941055131661) (lf 5100863546) (lf 26941055131661) (lf 26941055131661)) (node (lf 192422991355994) (lf 1130534359494672422) (lf 192422991355994) (lf 192422991355994)) (node (lf 3178845) (lf 999900283486847014) (lf 3178845) (lf 3178845))) (node (node (lf 774704907479523466) (lf 8855256905078282829868) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 103915996881045) (lf 105561170034752) (lf 103915996881045) (lf 103915996881045)) (node (lf 131407411962027) (lf 828750301493461000) (lf 131407411962027) (lf 131407411962027)) (lf 85771236081692)) (node (node (lf 1261025489527668744) (lf 8855256909476329340980) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 106115691421881) (lf 128649974726732) (lf 106115691421881) (lf 106115691421881)) (node (lf 1859763) (lf 828759097855049740) (lf 1859763) (lf 1859763)) (lf 1053936877918584856)) (node (node (lf 11476983971) (lf 1080963973643714614) (lf 11476983971) (lf 11476983971)) (node (lf 129206509461699) (lf 1130480481410842632) (lf 129206509461699) (lf 129206509461699)) (node (lf 3326231) (lf 7674638250666331865110) (lf 3326231) (lf 3326231)) (lf 1080989262411497496))) (node (node (node (lf 7158066364012550996100) (lf 1035913683047907356) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8707709974640019669132) (lf 8456339514) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 15772459235) (lf 138001461477438) (lf 15772459235) (lf 15772459235)) (node (lf 3457387) (lf 855785096081817648) (lf 3457387) (lf 3457387))) (node (node (lf 10805715081) (lf 864785692495446060) (lf 10805715081) (lf 10805715081)) (node (lf 135802505322663) (lf 1035933475868033088) (lf 135802505322663) (lf 135802505322663)) (node (lf 69826572574827) (lf 6494019600652427411464) (lf 69826572574827) (lf 69826572574827)) (lf 105562445021248)) (node (node (lf 15944730714125) (lf 864790090541957172) (lf 15944730714125) (lf 15944730714125)) (node (lf 9445602264933595480224) (lf 8456699980) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 25233924214) (lf 8191029990041315360788) (lf 25233924214) (lf 25233924214)) (lf 1026920777309929496)) (node (node (lf 15369347237) (lf 1026920777310076982) (lf 15369347237) (lf 15369347237)) (node (lf 14966989007) (lf 1130496974353940492) (lf 14966989007) (lf 14966989007)) (node (lf 3440941) (lf 8191246163922941165590) (lf 3440941) (lf 3440941)) (lf 7084324429206577840156))) (node (node (node (lf 10000375941) (lf 85769960767516) (lf 10000375941) (lf 10000375941)) (node (lf 62126769446957) (lf 125352782102586) (lf 62126769446957) (lf 62126769446957)) (node (lf 15369789605) (lf 1130534361910591562) (lf 15369789605) (lf 15369789605)) (node (lf 3506553) (lf 891820490707484740) (lf 3506553) (lf 3506553))) (node (node (lf 14161207443) (lf 1080958476085723180) (lf 14161207443) (lf 14161207443)) (node (lf 1414164371814629402) (lf 125351037157448) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 131407344877774) (lf 7305766411889671651336) (lf 131407344877774) (lf 131407344877774)) (lf 9060679766)) (node (node (lf 846764701413179532) (lf 1035926877187440692) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 15235375299) (lf 131949449314390) (lf 15235375299) (lf 15235375299)) (node (lf 2105585) (lf 828755799856988180) (lf 2105585) (lf 2105585)) (lf 8456192024)) (node (node (lf 11879637157) (lf 1080963973643943990) (lf 11879637157) (lf 11879637157)) (node (lf 16174948497) (lf 1130534358420930582) (lf 16174948497) (lf 16174948497)) (node (lf 3522875) (lf 7231916398394055458848) (lf 3522875) (lf 3522875)) (lf 8412526031313100505116))) (node (node (node (lf 79174032212100) (lf 7084360466799689891884) (lf 79174032212100) (lf 79174032212100)) (node (lf 12148170915) (lf 1080969471201968192) (lf 12148170915) (lf 12148170915)) (node (lf 16577781959) (lf 7674512142180183867400) (lf 16577781959) (lf 16577781959)) (node (lf 9060319256) (lf 8191291221909447508030) (lf 9060319256) (lf 9060319256))) (node (node (lf 30238247673875) (lf 1026915281496997932) (lf 30238247673875) (lf 30238247673875)) (node (lf 69823350956087) (lf 1080990361923141704) (lf 69823350956087) (lf 69823350956087)) (node (lf 141303419117745) (lf 828744804203675660) (lf 141303419117745) (lf 141303419117745)) (lf 85766739034136)) (node (node (lf 158333969637404) (lf 8486529193584326639668) (lf 158333969637404) (lf 158333969637404)) (node (lf 113263053914246) (lf 8456699994) (lf 113263053914246) (lf 113263053914246)) (node (lf 3260681) (lf 7231844335302459260950) (lf 3260681) (lf 3260681)) (lf 8456306712)) (node (node (lf 1515697) (lf 8855491097756464660534) (lf 1515697) (lf 1515697)) (node (lf 12618104422856248672278) (lf 1130514567882424352) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3457353) (lf 7305658340891777351716) (lf 3457353) (lf 3457353)) (lf 864776894657544220)))) (node (node (node (node (lf 1204357) (lf 864776898818342940) (lf 1204357) (lf 1204357)) (node (lf 1351106279510458380) (lf 126450682888250) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 1826977) (lf 1130512369530224682) (lf 1826977) (lf 1826977)) (node (lf 3318163) (lf 7674728331454972461094) (lf 3318163) (lf 3318163))) (node (node (lf 1302673) (lf 94562832302124) (lf 1302673) (lf 1302673)) (node (lf 846776247694688404) (lf 1053947873035239488) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 9224444023324234301610) (lf 7674566185375712411656) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 94567328743468)) (node (node (lf 1270046982634954770) (lf 98961147248692) (lf 1270046982634954770) (lf 1270046982634954770)) (node (lf 106115691389089) (lf 1053967664244621388) (lf 106115691389089) (lf 106115691389089)) (node (lf 8523817079) (lf 891813890684928012) (lf 8523817079) (lf 8523817079)) (lf 98959939239960)) (node (node (lf 1351717) (lf 864791189114060854) (lf 1351717) (lf 1351717)) (node (lf 1053955576127045770) (lf 1130493675550572552) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 3195163) (lf 936849887629803542) (lf 3195163) (lf 3195163)) (lf 1080990361923141656))) (node (node (node (lf 2483101701) (lf 85770363306012) (lf 2483101701) (lf 2483101701)) (node (lf 516145) (lf 131948912230458) (lf 516145) (lf 516145)) (node (lf 15504007363) (lf 138003608961118) (lf 15504007363) (lf 15504007363)) (node (lf 3441009) (lf 999900284157935664) (lf 3441009) (lf 3441009))) (node (node (lf 14027071633) (lf 864785694508711980) (lf 14027071633) (lf 14027071633)) (node (lf 9076653869361651925142) (lf 1080969471739166784) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8523751535) (lf 828759097586614280) (lf 8523751535) (lf 8523751535)) (lf 9328869448)) (node (node (lf 2214830101) (lf 8855301945472603127860) (lf 2214830101) (lf 2214830101)) (node (lf 4765294659) (lf 8456454230) (lf 4765294659) (lf 4765294659)) (node (lf 2056427) (lf 828750302298767380) (lf 2056427) (lf 2056427)) (lf 100063611633688)) (node (node (lf 99517413499013) (lf 100063611781174) (lf 99517413499013) (lf 99517413499013)) (node (lf 16040714443) (lf 1130534357749841932) (lf 16040714443) (lf 16040714443)) (node (lf 3424565) (lf 7305631313796454940698) (lf 3424565) (lf 3424565)) (lf 774704903854850076))) (node (node (node (lf 13221666949) (lf 8855464061865049227292) (lf 13221666949) (lf 13221666949)) (node (lf 16174686381) (lf 1080992560946430010) (lf 16174686381) (lf 16174686381)) (node (lf 15369543845) (lf 6051162634893771505672) (lf 15369543845) (lf 15369543845)) (node (lf 3416479) (lf 1071964475802632260) (lf 3416479) (lf 3416479))) (node (node (lf 1220629) (lf 1035922479141011500) (lf 1220629) (lf 1220629)) (node (lf 12953559221) (lf 8053768264) (lf 12953559221) (lf 12953559221)) (node (lf 202317723713584) (lf 7674728314962298044424) (lf 202317723713584) (lf 202317723713584)) (lf 128652189450330)) (node (node (lf 14966595743) (lf 98964502839348) (lf 14966595743) (lf 14966595743)) (node (lf 11953832472922519257092) (lf 1080989262411497562) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 3187075) (lf 891813891221798932) (lf 3187075) (lf 3187075)) (lf 1035933474257109016)) (node (node (lf 12416589991) (lf 1053942375477100598) (lf 12416589991) (lf 12416589991)) (node (lf 12470404365078690807826) (lf 1130496975293464602) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 3440961) (lf 891813892027105312) (lf 3440961) (lf 3440961)) (lf 819740897981153308))) (node (node (node (lf 1663115) (lf 810742496966901804) (lf 1663115) (lf 1663115)) (node (lf 819754100241744018) (lf 105559156686912) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 16175128805) (lf 828744803935240200) (lf 16175128805) (lf 16175128805)) (node (lf 131950455947288) (lf 8191291226307494019142) (lf 131950455947288) (lf 131950455947288))) (node (node (lf 1252047977019793426) (lf 8855491092258906521644) (lf 1252047977019793426) (lf 1252047977019793426)) (node (lf 8523341883) (lf 128651317035080) (lf 8523341883) (lf 8523341883)) (node (lf 811091) (lf 6272586616372495335436) (lf 811091) (lf 811091)) (lf 1035913683047514136)) (node (node (lf 12953329823) (lf 1053941276905127988) (lf 12953329823) (lf 12953329823)) (node (lf 44535120453701) (lf 1053967665586847844) (lf 44535120453701) (lf 44535120453701)) (node (lf 3195149) (lf 6272631657866327261206) (lf 3195149) (lf 3195149)) (lf 128649974611992)) (node (node (lf 1400875) (lf 1080963974583681078) (lf 1400875) (lf 1400875)) (node (lf 6376087627) (lf 1130500274499485732) (lf 6376087627) (lf 6376087627)) (node (lf 3244363) (lf 7231979450987862016036) (lf 3244363) (lf 3244363)) (lf 85767947239452)))) (node (node (node (node (lf 1335431) (lf 1026906483658915868) (lf 1335431) (lf 1335431)) (node (lf 95119232770189) (lf 8456306746) (lf 95119232770189) (lf 95119232770189)) (node (lf 2105505) (lf 1130534359763107882) (lf 2105505) (lf 2105505)) (node (lf 3424613) (lf 828759099868315690) (lf 3424613) (lf 3424613))) (node (node (lf 1302663) (lf 1035922479140782124) (lf 1302663) (lf 1302663)) (node (lf 11437512784544503578662) (lf 8486529200181396406336) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 15906726117) (lf 828752500516749320) (lf 15906726117) (lf 15906726117)) (lf 98965106901044)) (node (node (lf 711654513434574986) (lf 1035926877187293236) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 106115557171377) (lf 1080990361923141708) (lf 106115557171377) (lf 106115557171377)) (node (lf 8523800679) (lf 7231979437793722482700) (lf 8523800679) (lf 8523800679)) (lf 1026919677798285336)) (node (node (lf 11611185315) (lf 8486367065097252634678) (lf 11611185315) (lf 11611185315)) (node (lf 5167996997) (lf 138001058430984) (lf 5167996997) (lf 5167996997)) (node (lf 3178785) (lf 7305766419586253045782) (lf 3178785) (lf 3178785)) (lf 128650914381848))) (node (node (node (lf 4630618117) (lf 1053928081825906716) (lf 4630618117) (lf 4630618117)) (node (lf 909355) (lf 128649974726714) (lf 909355) (lf 909355)) (node (lf 8634112179769926238370) (lf 1130514569895690302) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3359091) (lf 7674728336952530599984) (lf 3359091) (lf 3359091))) (node (node (lf 1543675923) (lf 1026915279751938092) (lf 1543675923) (lf 1543675923)) (node (lf 106115288719541) (lf 6040420424) (lf 106115288719541) (lf 106115288719541)) (node (lf 8523735143) (lf 8191147077034557440008) (lf 8523735143) (lf 8523735143)) (lf 125353654517836)) (node (node (lf 103914386186381) (lf 98962086887476) (lf 103914386186381) (lf 103914386186381)) (node (lf 13356277955) (lf 125352379449430) (lf 13356277955) (lf 13356277955)) (node (lf 2105581) (lf 7674566191972782178324) (lf 2105581) (lf 2105581)) (lf 5100748824)) (node (node (lf 8412526040113556504708) (lf 1026920777310109750) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8781650092566125297862) (lf 1130507970007253012) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 3408183) (lf 936849887898239002) (lf 3408183) (lf 3408183)) (lf 774704906270769180))) (node (node (node (lf 1368199) (lf 1035913684658733084) (lf 1368199) (lf 1368199)) (node (lf 16174686353) (lf 131949851967546) (lf 16174686353) (lf 16174686353)) (node (lf 13208400242012121219142) (lf 7231754255613330292744) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3441023) (lf 936859785516154954) (lf 3441023) (lf 3441023))) (node (node (lf 10537312403) (lf 94566456410156) (lf 10537312403) (lf 10537312403)) (node (lf 12685058205) (lf 128649974726728) (lf 12685058205) (lf 12685058205)) (node (lf 16175194321) (lf 8191291192222633558024) (lf 16175194321) (lf 16175194321)) (lf 1080990363466727526)) (node (node (lf 12819095703) (lf 98964100268084) (lf 12819095703) (lf 12819095703)) (node (lf 1630279) (lf 1080990361923141722) (lf 1630279) (lf 1630279)) (node (lf 3449251) (lf 7674737328758622568468) (lf 3449251) (lf 3449251)) (lf 105561572507672)) (node (node (lf 1515687) (lf 8486529194683838267446) (lf 1515687) (lf 1515687)) (node (lf 1728661) (lf 1130512368456482842) (lf 1728661) (lf 1728661)) (node (lf 3227973) (lf 7231979448788838760480) (lf 3227973) (lf 3227973)) (lf 819740899860201500))) (node (node (node (lf 1207006483456303108) (lf 810742499382820908) (lf 1207006483456303108) (lf 1207006483456303108)) (node (lf 169328347856916) (lf 1080969471202000960) (lf 169328347856916) (lf 169328347856916)) (node (lf 16108011748) (lf 7674521149379438624776) (lf 16108011748) (lf 16108011748)) (lf 810733704162213916)) (node (node (lf 100066162565254) (lf 94566456688684) (lf 100066162565254) (lf 100066162565254)) (node (lf 12886466718) (lf 125351037157452) (lf 12886466718) (lf 12886466718)) (node (lf 2056439) (lf 828750301761896460) (lf 2056439) (lf 2056439)) (lf 85770362912792)) (node (node (lf 12953329809) (lf 98964503199796) (lf 12953329809) (lf 12953329809)) (node (lf 1477224663142154308) (lf 1053968765098475622) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 3195157) (lf 7010510428015306260502) (lf 3195157) (lf 3195157)) (lf 128649974693912)) (node (node (lf 7181131819) (lf 105558888153146) (lf 7181131819) (lf 7181131819)) (node (lf 52232909840411) (lf 1130496976098770982) (lf 52232909840411) (lf 52232909840411)) (node (lf 3211601) (lf 828759099599880230) (lf 3211601) (lf 3211601)) (lf 1080949679992553500))))) (node (node (node (node (node (lf 548869) (lf 864776896133988380) (lf 548869) (lf 548869)) (node (lf 128654337392778) (lf 1080969471201902650) (lf 128654337392778) (lf 128654337392778)) (node (lf 1826911) (lf 1130514568285077542) (lf 1826911) (lf 1826911)) (node (lf 3359063) (lf 891813892429758502) (lf 3359063) (lf 3359063))) (node (node (lf 6346382602072256233604) (lf 819749695953223724) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 103915996995733) (lf 1035933474257289280) (lf 103915996995733) (lf 103915996995733)) (node (lf 1630361895557480490) (lf 7674539163777948139528) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 85771235835932)) (node (node (lf 18143619751945) (lf 819754094268170292) (lf 18143619751945) (lf 18143619751945)) (node (lf 175926223028272) (lf 8456421452) (lf 175926223028272) (lf 175926223028272)) (node (lf 2056403) (lf 828755799320117260) (lf 2056403) (lf 2056403)) (lf 94563100622872)) (node (node (lf 11476967587) (lf 1026920777309962294) (lf 11476967587) (lf 11476967587)) (node (lf 58829979607107) (lf 1080992561886003306) (lf 58829979607107) (lf 58829979607107)) (node (lf 3227927) (lf 828755799991205910) (lf 3227927) (lf 3227927)) (lf 8053800984))) (node (node (node (lf 1335443) (lf 85767678951452) (lf 1335443) (lf 1335443)) (node (lf 8707709976289488486564) (lf 128649974612026) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 6778806307) (lf 1130517867491098672) (lf 6778806307) (lf 6778806307)) (node (lf 3457383) (lf 7231979454286396899370) (lf 3457383) (lf 3457383))) (node (node (lf 10805715085) (lf 864785691287486508) (lf 10805715085) (lf 10805715085)) (node (lf 105015642841255) (lf 8634112159970596012096) (lf 105015642841255) (lf 105015642841255)) (node (lf 1080994218402152620) (lf 7305658325498614562824) (lf 1080994218402152620) (lf 1080994218402152620)) (lf 125353654517818)) (node (node (lf 18143888236565) (lf 864790089333997620) (lf 18143888236565) (lf 18143888236565)) (node (lf 7121298999747529801888) (lf 128651317035084) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 7986667575) (lf 828744804740546580) (lf 7986667575) (lf 7986667575)) (lf 864791188308672536)) (node (node (lf 125906229436579) (lf 100060658991158) (lf 125906229436579) (lf 125906229436579)) (node (lf 12248998395249496195084) (lf 1130534357481406472) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 3260711) (lf 8191237156723686408214) (lf 3260711) (lf 3260711)) (lf 6641602571436743295004))) (node (node (node (lf 10000343173) (lf 1035913683048022044) (lf 10000343173) (lf 10000343173)) (node (lf 4362477613) (lf 1053967664244621370) (lf 4362477613) (lf 4362477613)) (node (lf 1603336999258325028) (lf 1130517868967493702) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3424633) (lf 936853188446388286) (lf 3424633) (lf 3424633))) (node (node (lf 12013707411) (lf 94564040409132) (lf 12013707411) (lf 12013707411)) (node (lf 34638576115755) (lf 8053686344) (lf 34638576115755) (lf 34638576115755)) (node (lf 1080995317913796814) (lf 999900281473581064) (lf 1080995317913796814) (lf 1080995317913796814)) (lf 9060434006)) (node (node (lf 846764701413228692) (lf 98961818484788) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 14161600707) (lf 1080992560946430038) (lf 14161600707) (lf 14161600707)) (node (lf 1720444884563640414) (lf 7305658332095684329492) (lf 1720444884563640414) (lf 1720444884563640414)) (lf 128649974464536)) (node (node (lf 15503515811) (lf 100064014467126) (lf 15503515811) (lf 15503515811)) (node (lf 184725470322764) (lf 138001058545686) (lf 184725470322764) (lf 184725470322764)) (node (lf 3391803) (lf 7305658338692754096160) (lf 3391803) (lf 3391803)) (lf 810733699934355484))) (node (node (node (lf 145140366778372) (lf 1080949680932519964) (lf 145140366778372) (lf 145140366778372)) (node (lf 3959857203) (lf 1026926274868215872) (lf 3959857203) (lf 3959857203)) (node (lf 16577847527) (lf 828743704423596040) (lf 16577847527) (lf 16577847527)) (node (lf 98965106622488) (lf 7674728344649111994430) (lf 98965106622488) (lf 98965106622488))) (node (node (lf 12147925125) (lf 8634103141776224976940) (lf 12147925125) (lf 12147925125)) (node (lf 4362592315) (lf 125352379449416) (lf 4362592315) (lf 4362592315)) (node (lf 132507057660081) (lf 6051207673089068548108) (lf 132507057660081) (lf 132507057660081)) (lf 774704900767711256)) (node (node (lf 35736342732825) (lf 1080962874132348980) (lf 35736342732825) (lf 35736342732825)) (node (lf 1468229559387750471) (lf 128651317035098) (lf 1468229559387750471) (lf 1468229559387750471)) (node (lf 3178761) (lf 6125039690877872898070) (lf 3178761) (lf 3178761)) (lf 126450682888216)) (node (node (lf 1515685) (lf 8634112154473037873206) (lf 1515685) (lf 1515685)) (node (lf 52232641372183) (lf 1130496975696117792) (lf 52232641372183) (lf 52232641372183)) (node (lf 3260743) (lf 7674737335355692335136) (lf 3260743) (lf 3260743)) (lf 8855256896282189807644)))) (node (node (node (node (lf 1161964990027153412) (lf 8633941003393546321948) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 24741897609229) (lf 5771952186) (lf 24741897609229) (lf 24741897609229)) (node (lf 14966964382) (lf 1130500274902138922) (lf 14966964382) (lf 14966964382)) (node (lf 3162463) (lf 1071957877524906022) (lf 3162463) (lf 3162463))) (node (node (lf 774704907278172292) (lf 819749698234925100) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 846777897163571364) (lf 105561572687936) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 131407411765419) (lf 7231844327605877866504) (lf 131407411765419) (lf 131407411765419)) (lf 85771236130844)) (node (node (lf 1269787) (lf 819754096281436212) (lf 1269787) (lf 1269787)) (node (lf 106115691421873) (lf 131948912263244) (lf 106115691421873) (lf 106115691421873)) (node (lf 1728691) (lf 7231916387398939181068) (lf 1728691) (lf 1728691)) (lf 1080958476085461016)) (node (node (lf 12013887651) (lf 100063611666486) (lf 12013887651) (lf 12013887651)) (node (lf 113263322349706) (lf 1130485978969063432) (lf 113263322349706) (lf 113263322349706)) (node (lf 3490073) (lf 855785094336987158) (lf 3490073) (lf 3490073)) (lf 125352379449368))) (node (node (node (lf 1089541) (lf 1053928081825824796) (lf 1089541) (lf 1089541)) (node (lf 8707709976289488437388) (lf 6040502330) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 15369789635) (lf 138001998348358) (lf 15369789635) (lf 15369789635)) (node (lf 3285391) (lf 882806693846089776) (lf 3285391) (lf 3285391))) (node (node (lf 11879456905) (lf 8486367059599694495788) (lf 11879456905) (lf 11879456905)) (node (lf 135802505322647) (lf 8855491103254022799424) (lf 135802505322647) (lf 135802505322647)) (node (lf 7584211051) (lf 828755799051681800) (lf 7584211051) (lf 7584211051)) (lf 9060319304)) (node (node (lf 1946378261) (lf 8412580087702768582708) (lf 1946378261) (lf 1946378261)) (node (lf 9445602264933327044768) (lf 128649974726742) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 25233924214) (lf 8781325800401094754324) (lf 25233924214) (lf 25233924214)) (lf 1035927976698888216)) (node (node (lf 12148056197) (lf 1035927976699035702) (lf 12148056197) (lf 12148056197)) (node (lf 16040730831) (lf 1130500272888872972) (lf 16040730831) (lf 16040730831)) (node (lf 3244337) (lf 7674755344256643710998) (lf 3244337) (lf 3244337)) (lf 774704902646890524))) (node (node (node (lf 11074117765) (lf 85770363420700) (lf 11074117765) (lf 11074117765)) (node (lf 1369155863667154988) (lf 1053968763756265530) (lf 1369155863667154988) (lf 1369155863667154988)) (node (lf 125909316706469) (lf 1130525566220091472) (lf 125909316706469) (lf 125909316706469)) (node (lf 3539321) (lf 909834889216999492) (lf 3539321) (lf 3539321))) (node (node (lf 12013756563) (lf 94566053675052) (lf 12013756563) (lf 12013756563)) (node (lf 1414164371814563866) (lf 126450683002952) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 1974385) (lf 7674701293364533772296) (lf 1974385) (lf 1974385)) (lf 9060728918)) (node (node (lf 10805829787) (lf 1053941275965358132) (lf 10805829787) (lf 10805829787)) (node (lf 8338874188302428700867) (lf 131949851967574) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 17248952513) (lf 7305703368091958116372) (lf 17248952513) (lf 17248952513)) (lf 105557948629016)) (node (node (lf 12416508069) (lf 100063611895862) (lf 12416508069) (lf 12416508069)) (node (lf 131955422773392) (lf 1130491477735243802) (lf 131955422773392) (lf 131955422773392)) (node (lf 3350935) (lf 7305703374689027883040) (lf 3350935) (lf 3350935)) (lf 8486313007608072929308))) (node (node (node (lf 1155211) (lf 810742495758942252) (lf 1155211) (lf 1155211)) (node (lf 12148170899) (lf 105561169920064) (lf 12148170899) (lf 12148170899)) (node (lf 15503777959) (lf 8781316786604770230280) (lf 15503777959) (lf 15503777959)) (node (lf 9060401176) (lf 8191246189211708604484) (lf 9060401176) (lf 9060401176))) (node (node (lf 47832447000599) (lf 8634112148975479734316) (lf 47832447000599) (lf 47832447000599)) (node (lf 8523358271) (lf 126451891093576) (lf 8523358271) (lf 8523358271)) (node (lf 9445818464107209818288) (lf 7231799293808627335180) (lf 9445818464107209818288) (lf 9445818464107209818288)) (lf 85767007469592)) (node (node (lf 158333969637400) (lf 1026919679543509044) (lf 158333969637400) (lf 158333969637400)) (node (lf 126457193447558) (lf 1035953266674679908) (lf 126457193447558) (lf 126457193447558)) (node (lf 3293449) (lf 7305631311597431685142) (lf 3293449) (lf 3293449)) (lf 6040420376)) (node (node (lf 1450121) (lf 1053942376416755766) (lf 1450121) (lf 1450121)) (node (lf 12618104419007622332438) (lf 1130534359092019232) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3490121) (lf 828755800930730020) (lf 3490121) (lf 3490121)) (lf 85766739279900)))) (node (node (node (node (lf 1335429) (lf 85767007830044) (lf 1335429) (lf 1335429)) (node (lf 97318390292645) (lf 128649974579258) (lf 97318390292645) (lf 97318390292645)) (node (lf 14966988961) (lf 1130514568553513002) (lf 14966988961) (lf 14966988961)) (node (lf 3514795) (lf 8191237165519779430438) (lf 3514795) (lf 3514795))) (node (node (lf 1695889) (lf 94563100737580) (lf 1695889) (lf 1695889)) (node (lf 846777897163456660) (lf 1080969471202115648) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 9224435015574619766954) (lf 8191075019440519381000) (lf 9224435015574619766954) (lf 9224435015574619766954)) (lf 94567060389932)) (node (node (lf 1270064574820999186) (lf 98961818337332) (lf 1270064574820999186) (lf 1270064574820999186)) (node (lf 141300197744825) (lf 125352379449420) (lf 141300197744825) (lf 141300197744825)) (node (lf 8121147495) (lf 909828289194442764) (lf 8121147495) (lf 8121147495)) (lf 98960878764056)) (node (node (lf 55528894341157) (lf 864791189785149494) (lf 55528894341157) (lf 55528894341157)) (node (lf 44535388921925) (lf 1130494775062216712) (lf 44535388921925) (lf 44535388921925)) (node (lf 3244315) (lf 999900282413105174) (lf 3244315) (lf 3244315)) (lf 126451891093528))) (node (node (node (lf 4630585349) (lf 85767947468828) (lf 4630585349) (lf 4630585349)) (node (lf 909361) (lf 8456421434) (lf 909361) (lf 909361)) (node (lf 15504007331) (lf 138004682702958) (lf 15504007331) (lf 15504007331)) (node (lf 3457393) (lf 7305766433879904206896) (lf 3457393) (lf 3457393))) (node (node (lf 14027202705) (lf 864785694911365164) (lf 14027202705) (lf 14027202705)) (node (lf 9076626847213796245654) (lf 1080969472141819968) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 69826438324327) (lf 7231916385199915925512) (lf 69826438324327) (lf 69826438324327)) (lf 128652189450312)) (node (node (lf 88521223397517) (lf 864790092957876276) (lf 88521223397517) (lf 88521223397517)) (node (lf 5033730115) (lf 1035953265466703958) (lf 5033730115) (lf 5033730115)) (node (lf 2105595) (lf 7010483405318030360596) (lf 2105595) (lf 2105595)) (lf 100064014286872)) (node (node (lf 125906229502117) (lf 100064014434358) (lf 125906229502117) (lf 125906229502117)) (node (lf 14966972615) (lf 1130494775867523092) (lf 14966972615) (lf 14966972615)) (node (lf 3473717) (lf 828753601236353050) (lf 3473717) (lf 3473717)) (lf 8486276978811053899804))) (node (node (node (lf 13221798021) (lf 1026906485001322524) (lf 13221798021) (lf 13221798021)) (node (lf 132504104607917) (lf 128650914381882) (lf 132504104607917) (lf 132504104607917)) (node (lf 1062975421309026468) (lf 6272523563778688778248) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3359103) (lf 936857586492899398) (lf 3359103) (lf 3359103))) (node (node (lf 29139004497941) (lf 1053936877918928940) (lf 29139004497941) (lf 29139004497941)) (node (lf 12953559213) (lf 8456421448) (lf 12953559213) (lf 12953559213)) (node (lf 1657386792661942320) (lf 8191237149027105013768) (lf 1657386792661942320) (lf 1657386792661942320)) (lf 9329115226)) (node (node (lf 10671579287) (lf 1026919677798563892) (lf 10671579287) (lf 10671579287)) (node (lf 15369543875) (lf 125352379449434) (lf 15369543875) (lf 15369543875)) (node (lf 3195139) (lf 936849887495585812) (lf 3195139) (lf 3195139)) (lf 1053947873035026456)) (node (node (lf 11879637129) (lf 1080963973643976758) (lf 11879637129) (lf 11879637129)) (node (lf 1728707) (lf 1130500273828397082) (lf 1728707) (lf 1728707)) (node (lf 3473729) (lf 936849888300892192) (lf 3473729) (lf 3473729)) (lf 7084369465202851627036))) (node (node (node (lf 1155085) (lf 8486313016404165951532) (lf 1155085) (lf 1155085)) (node (lf 1482805) (lf 1026926274868248640) (lf 1482805) (lf 1482805)) (node (lf 1892581) (lf 7010438362724686807048) (lf 1892581) (lf 1892581)) (lf 9060679704)) (node (node (lf 1252047979033059346) (lf 1053936879261270060) (lf 1252047979033059346) (lf 1252047979033059346)) (node (lf 106115691372703) (lf 131949851967560) (lf 106115691372703) (lf 106115691372703)) (node (lf 811059) (lf 828747003226963980) (lf 811059) (lf 811059)) (lf 1053928081825431576)) (node (node (lf 106113677893777) (lf 1053941277307781172) (lf 106113677893777) (lf 106113677893777)) (node (lf 40136939708425) (lf 1080989263351119972) (lf 40136939708425) (lf 40136939708425)) (node (lf 3244301) (lf 6493992586751244533782) (lf 3244301) (lf 3244301)) (lf 131948912148504)) (node (node (lf 3959791659) (lf 100064014827574) (lf 3959791659) (lf 3959791659)) (node (lf 6376087579) (lf 138001058660388) (lf 6376087579) (lf 6376087579)) (node (lf 3342667) (lf 7674728330355460833316) (lf 3342667) (lf 3342667)) (lf 1026906483658801180)))) (node (node (node (node (lf 1597575) (lf 1035913683047874588) (lf 1597575) (lf 1597575)) (node (lf 130303739125901) (lf 5771984954) (lf 130303739125901) (lf 130303739125901)) (node (lf 140752388227232) (lf 138001058758704) (lf 140752388227232) (lf 140752388227232)) (node (lf 3457381) (lf 891813892698193962) (lf 3457381) (lf 3457381))) (node (node (lf 1695879) (lf 1053936877918699564) (lf 1695879) (lf 1695879)) (node (lf 11437512784544503578646) (lf 8634103152771341254720) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 15906726061) (lf 7231862342004387381256) (lf 15906726061) (lf 15906726061)) (lf 1026919680415924276)) (node (node (lf 86871888846986) (lf 1053941275965210676) (lf 86871888846986) (lf 86871888846986)) (node (lf 106115557105825) (lf 126451891093580) (lf 106115557105825) (lf 106115557105825)) (node (lf 8523800663) (lf 7453340366678639755276) (lf 8523800663) (lf 8523800663)) (lf 1035926877187244056)) (node (node (lf 12148056227) (lf 8633941017687197483062) (lf 12148056227) (lf 12148056227)) (node (lf 42336231399437) (lf 1130507969201946632) (lf 42336231399437) (lf 42336231399437)) (node (lf 3211553) (lf 7674701301061115166742) (lf 3211553) (lf 3211553)) (lf 128651317035032))) (node (node (node (lf 2483200005) (lf 1080949679992782876) (lf 2483200005) (lf 2483200005)) (node (lf 516135) (lf 131948912263226) (lf 516135) (lf 516135)) (node (lf 1876069) (lf 1130517868430622782) (lf 1876069) (lf 1876069)) (node (lf 3391859) (lf 8191237171017337569328) (lf 3391859) (lf 3391859))) (node (node (lf 1812111379) (lf 1035922479140896812) (lf 1812111379) (lf 1812111379)) (node (lf 12416639157) (lf 125351037075528) (lf 12416639157) (lf 12416639157)) (node (lf 132507192090855) (lf 855785093397463048) (lf 132507192090855) (lf 132507192090855)) (lf 126452897726540)) (node (node (lf 88521223348365) (lf 1026919677798449204) (lf 88521223348365) (lf 88521223348365)) (node (lf 13624713411) (lf 125352782102614) (lf 13624713411) (lf 13624713411)) (node (lf 2105533) (lf 8191075026037589147668) (lf 2105533) (lf 2105533)) (lf 5771837464)) (node (node (lf 1368103) (lf 1035927976699068470) (lf 1368103) (lf 1368103)) (node (lf 1712209) (lf 1130488178931875862) (lf 1712209) (lf 1712209)) (node (lf 3424567) (lf 7231979445490303877146) (lf 3424567) (lf 3424567)) (lf 6715425576528734748700))) (node (node (node (lf 1630343) (lf 8855491083462813499420) (lf 1630343) (lf 1630343)) (node (lf 132504104607889) (lf 8456699962) (lf 132504104607889) (lf 132504104607889)) (node (lf 13208400242012121219110) (lf 7674476113383164837896) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3473791) (lf 999910180299456586) (lf 3473791) (lf 3473791))) (node (node (lf 12147925139) (lf 1026915279752085548) (lf 12147925139) (lf 12147925139)) (node (lf 12684992669) (lf 131948912263240) (lf 12684992669) (lf 12684992669)) (node (lf 16175194289) (lf 6124985642184786214924) (lf 16175194289) (lf 16175194289)) (lf 128652189565034)) (node (node (lf 14966579351) (lf 98964502921268) (lf 14966579351) (lf 14966579351)) (node (lf 47833655337027) (lf 126451891093594) (lf 47833655337027) (lf 47833655337027)) (node (lf 3482023) (lf 8191246162823429537812) (lf 3482023) (lf 3482023)) (lf 5100863512)) (node (node (lf 1368201) (lf 8634103147273783115830) (lf 1368201) (lf 1368201)) (node (lf 14161584277) (lf 1130514567479771162) (lf 14161584277) (lf 14161584277)) (node (lf 3342661) (lf 7305793446681575456800) (lf 3342661) (lf 3342661)) (lf 819740900128636956))) (node (node (node (lf 1207006484530044932) (lf 819749694074175532) (lf 1207006484530044932) (lf 1207006484530044932)) (node (lf 1387137825643986964) (lf 105561169952832) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1925227) (lf 8191029983444245594120) (lf 1925227) (lf 1925227)) (lf 819740903416971292)) (node (node (lf 819742003734659206) (lf 7084369478396991160372) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 105565935550622) (lf 126450683002956) (lf 105565935550622) (lf 105565935550622)) (node (lf 2023651) (lf 7010483400919983849484) (lf 2023651) (lf 2023651)) (lf 810742494416699416)) (node (node (lf 864779649745649808) (lf 100060390441014) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 1477224663142154248) (lf 1080990362460094566) (lf 1477224663142154248) (lf 1477224663142154248)) (node (lf 3227925) (lf 7231871356900223533078) (lf 3227925) (lf 3227925)) (lf 131948912230424)) (node (node (lf 129204227498147) (lf 105559156588602) (lf 129204227498147) (lf 129204227498147)) (node (lf 745549) (lf 1130500274633703462) (lf 745549) (lf 745549)) (node (lf 3244369) (lf 7010555472807673069606) (lf 3244369) (lf 3244369)) (lf 85769960505372))))) (node (node (node (node (node (lf 286739) (lf 864776896402423836) (lf 286739) (lf 286739)) (node (lf 1417261) (lf 105561169854522) (lf 1417261) (lf 1417261)) (node (lf 69825364451415) (lf 1130517866820010022) (lf 69825364451415) (lf 69825364451415)) (node (lf 3424599) (lf 909828290939273254) (lf 3424599) (lf 3424599))) (node (node (lf 702640716170477700) (lf 8412535047308448284716) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 99517816152213) (lf 1053947873035206720) (lf 99517816152213) (lf 99517816152213)) (node (lf 131407546245347) (lf 6125039683181291503624) (lf 131407546245347) (lf 131407546245347)) (lf 1026906486276390940)) (node (node (lf 1261025489527685140) (lf 8412535051706494795828) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 175926223028256) (lf 125351037190220) (lf 175926223028256) (lf 175926223028256)) (node (lf 2056371) (lf 7231889365801174908940) (lf 2056371) (lf 2056371)) (lf 1026915279751708696)) (node (node (lf 12013838499) (lf 1035927976698921014) (lf 12013838499) (lf 12013838499)) (node (lf 1486237360156401730) (lf 128651317149802) (lf 1486237360156401730) (lf 1486237360156401730)) (node (lf 3277079) (lf 7010528442413815775254) (lf 3277079) (lf 3277079)) (lf 1035953265466703896))) (node (node (node (lf 1597587) (lf 85767947386908) (lf 1597587) (lf 1597587)) (node (lf 8707655931444491223180) (lf 131948912148538) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 7181492323) (lf 1130525564072607792) (lf 7181492323) (lf 7181492323)) (node (lf 3391851) (lf 8781505956480817807402) (lf 3391851) (lf 3391851))) (node (node (lf 11879456909) (lf 864785691555921964) (lf 11879456909) (lf 11879456909)) (node (lf 105015642841239) (lf 8855473088855513284672) (lf 105015642841239) (lf 105015642841239)) (node (lf 1957999) (lf 7674593206973476683784) (lf 1957999) (lf 1957999)) (lf 128652189450298)) (node (node (lf 18143888236557) (lf 864790089602433076) (lf 18143888236557) (lf 18143888236557)) (node (lf 9445602264933595545776) (lf 131949449314380) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 16577781943) (lf 7305586274501646270484) (lf 16577781943) (lf 16577781943)) (lf 100060390408216)) (node (node (lf 12148121765) (lf 100061330079798) (lf 12148121765) (lf 12148121765)) (node (lf 14027448523) (lf 1130493675819008012) (lf 14027448523) (lf 14027448523)) (node (lf 3309863) (lf 8781532967083465801750) (lf 3309863) (lf 3309863)) (lf 6715389547731715719196))) (node (node (node (lf 11074084997) (lf 1053928081825939484) (lf 11074084997) (lf 11074084997)) (node (lf 7583703085) (lf 1080989262411497530) (lf 7583703085) (lf 7583703085)) (node (lf 195719848296484) (lf 1130534361642156102) (lf 195719848296484) (lf 195719848296484)) (node (lf 3449251) (lf 999903583229689918) (lf 3449251) (lf 3449251))) (node (node (lf 10403111059) (lf 1035922479140929580) (lf 10403111059) (lf 10403111059)) (node (lf 34638576050203) (lf 8456339528) (lf 34638576050203) (lf 34638576050203)) (node (lf 131957436268750) (lf 1071957875511640072) (lf 131957436268750) (lf 131957436268750)) (lf 126452897726550)) (node (node (lf 846764701413228684) (lf 98962086920244) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 15235342531) (lf 128650914381910) (lf 15235342531) (lf 15235342531)) (node (lf 1720444884563640382) (lf 7674593213570546450452) (lf 1720444884563640382) (lf 1720444884563640382)) (lf 131948912001048)) (node (node (lf 15503646887) (lf 1026920777310191670) (lf 15503646887) (lf 15503646887)) (node (lf 184725470322760) (lf 1130507970141470742) (lf 184725470322760) (lf 184725470322760)) (node (lf 3440955) (lf 7674593220167616217120) (lf 3440955) (lf 3440955)) (lf 810733700605444124))) (node (node (node (lf 145140366901257) (lf 85770363666460) (lf 145140366901257) (lf 145140366901257)) (node (lf 3959873587) (lf 1035933474257174592) (lf 3959873587) (lf 3959873587)) (node (lf 16040911047) (lf 7231790284410349322248) (lf 16040911047) (lf 16040911047)) (node (lf 9060171800) (lf 7674737351848366751806) (lf 9060171800) (lf 9060171800))) (node (node (lf 810733704834072708) (lf 8855464070661142249516) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 69823350956091) (lf 125352782102600) (lf 69823350956091) (lf 69823350956091)) (node (lf 17248952529) (lf 6272568601973985820684) (lf 17248952529) (lf 17248952529)) (lf 810733698323546136)) (node (node (lf 1297071879269613592) (lf 98964100300852) (lf 1297071879269613592) (lf 1297071879269613592)) (node (lf 1468229559387742274) (lf 131949449314394) (lf 1468229559387742274) (lf 1468229559387742274)) (node (lf 3211529) (lf 6493974572352735019030) (lf 3211529) (lf 3211529)) (lf 128649974579224)) (node (node (lf 1351817) (lf 8855473083357955145782) (lf 1351817) (lf 1351817)) (node (lf 65426780905495) (lf 1130500274231050272) (lf 65426780905495) (lf 65426780905495)) (node (lf 3342663) (lf 8191246169420499304480) (lf 3342663) (lf 3342663)) (lf 819740902141902876)))) (node (node (node (node (lf 1106053) (lf 8855301932278463594524) (lf 1106053) (lf 1106053)) (node (lf 26941055082509) (lf 6040387642) (lf 26941055082509) (lf 26941055082509)) (node (lf 1827025) (lf 138001058709546) (lf 1827025) (lf 1827025)) (node (lf 3211615) (lf 7305766428382346068006) (lf 3211615) (lf 3211615))) (node (node (lf 1187979) (lf 819749698637578284) (lf 1187979) (lf 1187979)) (node (lf 846777897163571348) (lf 1026926274868363328) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 9224444023324234498250) (lf 7305631303900850290696) (lf 9224444023324234498250) (lf 9224444023324234498250)) (lf 94567328596012)) (node (node (lf 32437539397651) (lf 864790088797077556) (lf 32437539397651) (lf 32437539397651)) (node (lf 106115691421857) (lf 8053801036) (lf 106115691421857) (lf 106115691421857)) (node (lf 1126035161941164210) (lf 855785093665898508) (lf 1126035161941164210) (lf 1126035161941164210)) (lf 94566053412888)) (node (node (lf 15235113123) (lf 100064014319670) (lf 15235113123) (lf 15235113123)) (node (lf 128656686538890) (lf 1130488177992351752) (lf 128656686538890) (lf 128656686538890)) (node (lf 3522841) (lf 882806692101259286) (lf 3522841) (lf 3522841)) (lf 125352782102552))) (node (node (node (lf 872488965) (lf 1080949679992700956) (lf 872488965) (lf 872488965)) (node (lf 401451) (lf 125351037157434) (lf 401451) (lf 401451)) (node (lf 15369789603) (lf 138002266783818) (lf 15369789603) (lf 15369789603)) (node (lf 3375473) (lf 891813893100847152) (lf 3375473) (lf 3375473))) (node (node (lf 14026940553) (lf 8633941012189639344172) (lf 14026940553) (lf 14026940553)) (node (lf 7010591510958326464662) (lf 1053947873974894656) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 69826572574823) (lf 7231889363602151653384) (lf 69826572574823) (lf 69826572574823)) (lf 9328754760)) (node (node (lf 1946378253) (lf 8486367063997741006900) (lf 1946378253) (lf 1946378253)) (node (lf 9445602263833815416992) (lf 131948912263254) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 25233924214) (lf 828747003763834900) (lf 25233924214) (lf 25233924214)) (lf 1053942375476805656)) (node (node (lf 15369412773) (lf 1053942375476953142) (lf 15369412773) (lf 15369412773)) (node (lf 13893198023) (lf 138001058463756) (lf 13893198023) (lf 13893198023)) (node (lf 3375413) (lf 828750302701420570) (lf 3375413) (lf 3375413)) (lf 774704902915325980))) (node (node (node (lf 13221601413) (lf 8486529180390187106332) (lf 13221601413) (lf 13221601413)) (node (lf 12953460909) (lf 1080990361923141690) (lf 12953460909) (lf 12953460909)) (node (lf 15906676933) (lf 1130534362313244752) (lf 15906676933) (lf 15906676933)) (node (lf 3187075) (lf 936856486981271620) (lf 3187075) (lf 3187075))) (node (node (lf 14161240211) (lf 94566456328236) (lf 14161240211) (lf 14161240211)) (node (lf 1414162721943142426) (lf 128649974693960) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 62129856716849) (lf 8191210127429340741640) (lf 62129856716849) (lf 62129856716849)) (lf 125353654517850)) (node (node (lf 10805829783) (lf 1080962874132234292) (lf 10805829783) (lf 10805829783)) (node (lf 1613893) (lf 8456699990) (lf 1613893) (lf 1613893)) (node (lf 2105537) (lf 855785094202769428) (lf 2105537) (lf 2105537)) (lf 105558217064472)) (node (node (lf 11208532105) (lf 100064014549046) (lf 11208532105) (lf 11208532105)) (node (lf 1728595) (lf 1130493676758532122) (lf 1728595) (lf 1728595)) (node (lf 3375425) (lf 855785095008075808) (lf 3375425) (lf 3375425)) (lf 8855247889082935050268))) (node (node (node (lf 1269899) (lf 810742496027377708) (lf 1269899) (lf 1269899)) (node (lf 12282388643) (lf 105561572573248) (lf 12282388643) (lf 12282388643)) (node (lf 131407143297191) (lf 6124994647185017716744) (lf 131407143297191) (lf 131407143297191)) (node (lf 125353386082328) (lf 8191291225207982391364) (lf 125353386082328) (lf 125353386082328))) (node (node (lf 47832446984211) (lf 1035922480349102124) (lf 47832446984211) (lf 47832446984211)) (node (lf 4228341815) (lf 126452293746760) (lf 4228341815) (lf 4228341815)) (node (lf 974947) (lf 7453160222693544607756) (lf 974947) (lf 974947)) (lf 85767946993688)) (node (node (lf 106113677910173) (lf 8855473082258443518004) (lf 106113677910173) (lf 106113677910173)) (node (lf 126457663250566) (lf 8855491123045232099428) (lf 126457663250566) (lf 126457663250566)) (node (lf 3326217) (lf 7674566193072293806102) (lf 3326217) (lf 3326217)) (lf 125351037075480)) (node (node (lf 1515657) (lf 1053942376819408950) (lf 1515657) (lf 1515657)) (node (lf 12618104422856248573974) (lf 1130494776941264932) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 3162443) (lf 828759099465662500) (lf 3162443) (lf 3162443)) (lf 85767007715356)))) (node (node (node (node (lf 1597573) (lf 85767678918684) (lf 1597573) (lf 1597573)) (node (lf 97318390292621) (lf 131948912115770) (lf 97318390292621) (lf 97318390292621)) (node (lf 2105553) (lf 1130517867088445482) (lf 2105553) (lf 2105553)) (node (lf 3375461) (lf 7674737338654227218470) (lf 3375461) (lf 3375461))) (node (node (lf 1302667) (lf 94563771826220) (lf 1302667) (lf 1302667)) (node (lf 1499191) (lf 105561170067520) (lf 1499191) (lf 1499191)) (node (lf 9224444022773874507946) (lf 6272631650169745866760) (lf 9224444022773874507946) (lf 9224444022773874507946)) (lf 1053936880133685292)) (node (node (lf 87421711769747) (lf 98962086772788) (lf 87421711769747) (lf 87421711769747)) (node (lf 106115691323553) (lf 125352782102604) (lf 106115691323553) (lf 106115691323553)) (node (lf 8121147479) (lf 936849886958714892) (lf 8121147479) (lf 8121147479)) (lf 98961147199512)) (node (node (lf 55528894275589) (lf 864791190053584950) (lf 55528894275589) (lf 55528894275589)) (node (lf 5436448843) (lf 1130496974085505032) (lf 5436448843) (lf 5436448843)) (node (lf 3277083) (lf 1071957876451164182) (lf 3277083) (lf 3277083)) (lf 126452293746712))) (node (node (node (lf 1409392645) (lf 1026906483659030556) (lf 1409392645) (lf 1409392645)) (node (lf 352295) (lf 125351037190202) (lf 352295) (lf 352295)) (node (lf 15772442819) (lf 1130511271360757822) (lf 15772442819) (lf 15772442819)) (node (lf 3482023) (lf 8781505959779352690736) (lf 3482023) (lf 3482023))) (node (node (lf 7674638256168252833928) (lf 94563100852268) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 9076653869361651826838) (lf 105561572966464) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 7449960551) (lf 7305703361494888349704) (lf 7449960551) (lf 7449960551)) (lf 9060401228)) (node (node (lf 86322065875085) (lf 98961147363380) (lf 86322065875085) (lf 86322065875085)) (node (lf 5570601027) (lf 1053967664244621398) (lf 5570601027) (lf 5570601027)) (node (lf 2056429) (lf 7231844334202947633172) (lf 2056429) (lf 2056429)) (lf 105557411708952)) (node (node (lf 125905692565637) (lf 100061330112566) (lf 125905692565637) (lf 125905692565637)) (node (lf 16040714439) (lf 1130496974890811412) (lf 16040714439) (lf 16040714439)) (node (lf 3522869) (lf 7305703371390492999706) (lf 3522869) (lf 3522869)) (lf 8855211860285916020764))) (node (node (node (lf 1122439) (lf 1026906485403975708) (lf 1122439) (lf 1122439)) (node (lf 12953460881) (lf 128651317035066) (lf 12953460881) (lf 12953460881)) (node (lf 1892455) (lf 6493884492663606050824) (lf 1892455) (lf 1892455)) (node (lf 3383707) (lf 999907981276201030) (lf 3383707) (lf 3383707))) (node (node (lf 10182728842672787832836) (lf 1080958476085805100) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 12953559197) (lf 125351037190216) (lf 12953559197) (lf 12953559197)) (node (lf 202317723467824) (lf 8191246156226359771144) (lf 202317723467824) (lf 202317723467824)) (lf 9329164378)) (node (node (lf 12819095707) (lf 1035926877187522612) (lf 12819095707) (lf 12819095707)) (node (lf 15369543813) (lf 125352782102618) (lf 15369543813) (lf 15369543813)) (node (lf 3227907) (lf 7305793440084505690132) (lf 3227907) (lf 3227907)) (lf 1080969471201902616)) (node (node (lf 1450151) (lf 100063611928630) (lf 1450151) (lf 1450151)) (node (lf 1728659) (lf 138001058578458) (lf 1728659) (lf 1728659)) (node (lf 3522881) (lf 999900283084193824) (lf 3522881) (lf 3522881)) (lf 819740898920677404))) (node (node (node (lf 42334217805837) (lf 8855247897879028072492) (lf 42334217805837) (lf 42334217805837)) (node (lf 29140480991253) (lf 1035933474257207360) (lf 29140480991253) (lf 29140480991253)) (node (lf 1974503) (lf 7231799291609604079624) (lf 1974503) (lf 1974503)) (lf 9060728856)) (node (node (lf 86871553228934) (lf 1080958476622889004) (lf 86871553228934) (lf 86871553228934)) (node (lf 105565935550622) (lf 8456699976) (lf 105565935550622) (lf 105565935550622)) (node (lf 679987) (lf 7010456379322219577356) (lf 679987) (lf 679987)) (lf 1080949679992307736)) (node (node (lf 10805813393) (lf 1080962874669400116) (lf 10805813393) (lf 10805813393)) (node (lf 44535120453641) (lf 125352782266468) (lf 44535120453641) (lf 44535120453641)) (node (lf 3260685) (lf 828752501456273430) (lf 3260685) (lf 3260685)) (lf 8053686296)) (node (node (lf 7181017131) (lf 105557948629050) (lf 7181017131) (lf 7181017131)) (node (lf 6107521051) (lf 1130507971080994852) (lf 6107521051) (lf 6107521051)) (node (lf 3391821) (lf 8191291207615796346916) (lf 3391821) (lf 3391821)) (lf 1035913683047759900)))) (node (node (node (node (lf 1204363) (lf 1053928081825792028) (lf 1204363) (lf 1204363)) (node (lf 97318390243469) (lf 6040420410) (lf 97318390243469) (lf 97318390243469)) (node (lf 1859683) (lf 1130507971886301232) (lf 1859683) (lf 1859683)) (node (lf 3506533) (lf 909828291207708714) (lf 3506533) (lf 3506533))) (node (node (lf 1695903) (lf 1080958476085575724) (lf 1695903) (lf 1695903)) (node (lf 11437512780695877238806) (lf 8855464081656258527296) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 16175177957) (lf 6494001586253917896712) (lf 16175177957) (lf 16175177957)) (lf 1053942377691824182)) (node (node (lf 85772310036618) (lf 1080962874132086836) (lf 85772310036618) (lf 85772310036618)) (node (lf 106115288670369) (lf 126452293746764) (lf 106115288670369) (lf 106115288670369)) (node (lf 8523800631) (lf 7453367388276404027404) (lf 8523800631) (lf 8523800631)) (lf 1080962874132037656)) (node (node (lf 15369281699) (lf 8855301946572114755638) (lf 15369281699) (lf 15369281699)) (node (lf 5167996941) (lf 1130514566271811592) (lf 5167996941) (lf 5167996941)) (node (lf 3244321) (lf 7305793441184017317910) (lf 3244321) (lf 3244321)) (lf 131949449314328))) (node (node (node (lf 4630683653) (lf 85769960734748) (lf 4630683653) (lf 4630683653)) (node (lf 909351) (lf 8053801018) (lf 909351) (lf 909351)) (node (lf 55531981545509) (lf 1130525565012131902) (lf 55531981545509) (lf 55531981545509)) (node (lf 3252619) (lf 7674737344151785357360) (lf 3252619) (lf 3252619))) (node (node (lf 1812127763) (lf 1053936877918814252) (lf 1812127763) (lf 1812127763)) (node (lf 12953526455) (lf 126450682921032) (lf 12953526455) (lf 12953526455)) (node (lf 132507192090831) (lf 882806691161735176) (lf 132507192090831) (lf 132507192090831)) (lf 128652189450316)) (node (node (lf 103914654638221) (lf 1035926877187407924) (lf 103914654638221) (lf 103914654638221)) (node (lf 14161584323) (lf 1053968763756265558) (lf 14161584323) (lf 14161584323)) (node (lf 1941693) (lf 6272631656766815633428) (lf 1941693) (lf 1941693)) (lf 6040272920)) (node (node (lf 3691307043) (lf 1053942375476985910) (lf 3691307043) (lf 3691307043)) (node (lf 62127843418185) (lf 1130494776001740822) (lf 62127843418185) (lf 62127843418185)) (node (lf 3506487) (lf 7674584212968361459744) (lf 3506487) (lf 3506487)) (lf 810733698726395932))) (node (node (node (lf 1122313) (lf 1053928082765594652) (lf 1122313) (lf 1122313)) (node (lf 1080969475564863632) (lf 105558217130048) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 13208400238163494748198) (lf 5534689829625983565832) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3539327) (lf 1071971072872398928) (lf 3539327) (lf 3539327))) (node (node (lf 99516339626117) (lf 1053936877918961708) (lf 99516339626117) (lf 99516339626117)) (node (lf 864795044384964764) (lf 8053801032) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 132507191877809) (lf 6493920523659648335884) (lf 132507191877809) (lf 132507191877809)) (lf 128652189614186)) (node (node (lf 14966841503) (lf 1026919677798596660) (lf 14966841503) (lf 14966841503)) (node (lf 56630687899719) (lf 126452293746778) (lf 56630687899719) (lf 56630687899719)) (node (lf 3514795) (lf 8191291198819703324692) (lf 3514795) (lf 3514795)) (lf 5771952152)) (node (node (lf 11879620745) (lf 8855464076158700388406) (lf 11879620745) (lf 11879620745)) (node (lf 1613973) (lf 1130517866014703642) (lf 1613973) (lf 1613973)) (node (lf 3162439) (lf 7674728328156437577760) (lf 3162439) (lf 3162439)) (lf 8412535038512355262492))) (node (node (node (lf 1207006484530167821) (lf 7084369473998944649260) (lf 1207006484530167821) (lf 1207006484530167821)) (node (lf 169328347742228) (lf 105561572606016) (lf 169328347742228) (lf 169328347742228)) (node (lf 61030076604459) (lf 5903651732698609958920) (lf 61030076604459) (lf 61030076604459)) (lf 85771235688476)) (node (node (lf 18143619768341) (lf 819754093060210740) (lf 18143619768341) (lf 18143619768341)) (node (lf 12819284126) (lf 128649974693964) (lf 12819284126) (lf 12819284126)) (node (lf 2023635) (lf 7305631306099873546252) (lf 2023635) (lf 2023635)) (lf 819749693805658136)) (node (node (lf 2617548835) (lf 100060658876470) (lf 2617548835) (lf 2617548835)) (node (lf 1477224663142137864) (lf 1080990362862747750) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 3277077) (lf 7305658333195195957270) (lf 3277077) (lf 3277077)) (lf 8053768216)) (node (node (lf 94569476931722) (lf 1026926274868150330) (lf 94569476931722) (lf 94569476931722)) (node (lf 745501) (lf 138001058676774) (lf 745501) (lf 745501)) (node (lf 3260753) (lf 7305703377987562766374) (lf 3260753) (lf 3260753)) (lf 85770363158556))))))
set_option maxRecDepth 524288 in
private def p27325 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x27bc76589ec9213141c27d85331f0e0b8416282cf04ce09947a88eeb1f160b9c7ca8909039a3e0415c899c92133bac03785390a0e13ec29a8533056626744848329051e053406181209f2b141c27d85331f2a3e0475a82b312113e5629c85070a6624c44ce82bd05193d4610385331dea2f4a162c2c51ea207945eb4f9183ae0ac27a8cbcf04122f544bac1eb17ad0b1616282e10a7214d42998f5105e20b8c55889751f223e5c0a68f949f2f14e429a8f931f2b07ac1954f9383e60c7c2a98ba7175a08345f94f918a7214d4194814d0aa62ebc1068bf492eb01bc29c8535023a064c29982c1170e25d47c6c2790b6e17643268e829ea33bac16282e10a0e13ec2998f8b05ce3d440c98f8d039a0ae44ce8f8113da09e47c7c5131e9d3e36775806f0a72141c27d85350a663e327a8ceeb00de14e428384fb0a6a14cc7a88f8d8566267408ec329029a05e408e4f518a0e14cc7a882bd1d6a26727a8ceeb1f1614e429a85331f1a24244ce89ed0a263d44104820d03d60cac5d6814d0aa53e3628384fb1f113e2e28384fb0a6627bc1598f8983b60ae27c3c1f505993e16773832e83c707a40f18bd504122f3a775c1551dd504de03781369f0701bc017803117622eec09bc0c3026e047a7c0c2bf058224227bfc4af03953df60ab85390a6a2eb42a98f57065d3dee0ab8eeb0a72141c27d853504863d5c17f82fb056a0cbc2a981d1174d3de613382f105953b9e0528ee69eef14cc1d684db098d195632b86551db1158e13282cb0ac6170a7bacbd308fe2f7274dce9b171d2366471840711b13d8e77b8f631e5e3dba7b9c46709953d862998f609ee30eb40504f6f845e3db61188bfa9e5f090c79b85390a6a14cc7b48301065e054417f8297038e0aa426184cb099a0edc1dc8f6b049a16b431f8585045e3c7660c8c131e5e3c727b5c22f17813da617c81c70b813d9e0ad82a305fd3cf60518f3c9ecb030c7814f639eba14cc7ab809f1ec3132c23b84c69ebb090c79b4ba79eba2e9c5d54f5f820601827aec20f04162fc27adc59f1eb318fc2b44f37839608d479b4f5785f60afc17f4f55813e0bfa7a9c5331e7d3d4613c8f4f9da614b25d3c209174d3d360228ea29e9700c40304f498a0e13ec0a88f07056a0bfa621cc0508b2310a7a3c6510ae53cce79984ec811301b40444f45809a02127a1c179065d022605480889e8312ac5af4f3f80e60e3a79ec06d0086021279dc53314a212ac5264f3980e60e9c1c74f33874e3cca2f1c63f0bc53cde78f81cb1e6b08fc5fe4f3380da14cc1c7436786720f941b34f31804a081278fc1cb04763c7c78b8ef71e093cbe05c80bf1e062f4a796c061000203c2795c47f185d3ca60398f27874e0282792c63f0b093c8e03680889dcf01b409e8ee69e43193c2c04f1f80da3bcc0e5823b1e093c761f280f49e0b076c60745978c5a165a779c5331e3d072e29c85370a663bcc0e5806d1e0a3c4478e82251e3f062c1024f1d9e223c6461a4f1b88ae0d9a78cc31105420be2788cc0b03963bcc7888c29042e08dc60d4f0583963bcc10d821f1e0a306a77cc06d010d154e09a8f0a8397072c04b8ef883973bcc78b85390a6e154c60d822b046e072c6054ef99de63c5c77c82fa976719442c9455397663bcc78b8f0d17da081c2998215040a2fe4012802900723c0c5f0812700f215c42a985911e320bec04f815f02b60e4c6288bcb189602fc1fd81149e333bcc77c8f178a7214dc2998f15845208b4789c071030a0812788c23118153c3e32785de9e1b054418b82fa9de73bcc61a4f0b80de0472772c50709f6016402d82b51dc93c161178c289de73bdc60d8f0518520c4417c82a11de53c262b280609e0f054418982fa9e0b3bdc1178c1a9e07055c7704f0180c23bfe2c0864f0ac93bf62ce8efb8ca215ea77cc31118693bde2998ef580e20802779c23718153bc60bc841c9ddf1964313c6530c4d3bb629982009dd701bc06381209dd307841974ee780960212772c09b05fd18d604982fe8abb157431a4ee3835e3ad2770c06f02413a262898e888b8314cc265809f05f515862b085c09dbf0d6c20f84709dbb158c32a4edb8a2a14aa76cc5130a913b0676085c29daf099476ac52f04f63b4e32185b18ca616c22adc6450ab6174c18246058c0a158e2b186410a5d3b46290835f07d13b3e134828e9d9b034c13d4ecb8a2614ba764c5630b9d3b1e28f85489d8b158c2e783068b73195c2dc4ec384c609ea2c6c0ed0539157e2af858c9d83195c3204ebf8cae18122d9c6470b65097612e80a09d7b0094013843a9d7703b41f54eb98a3e0bac14d4219830a08640ff4e9d86863a7275bc073075e0d0c1c94eb585823ace169828c9d630b542a04eaf80ba0daa756c5e51d5718b42c34ea988c611ac2874ea7813202740154ea587720282751c0ab00d7015c035460d8c9e1832750c53314ad3a7e058825e8bf30f042ef864f0bf13a7603983af07193a6e5cf83fb17453a5e039833d1d2d3a6602b80af00d53a5e1d3838c9d2b0b742a04e9385ae1502748c18b03fd3a3e29684431d1b190c30cc6530c313a2e2898471094e3a2629685470c823a1e32b86549d0b145c297411b819e046a741c5190a5d3a061ea83d7005539fe29784f104f139f612584d69cf7099c17182c89cf3062c0e44e778496084273ac35f06f5) (q (ReplayFast.packedGroup 6 0x3e042c2863f0b2a044c08a8367071e30121b3c3fb1812057c1728c00826f025c2998157029a16245e383671f5e30045f18bf11f422fec4848205040e009408f8123026e0c0c5fe8fa31f2e18b45d4857700f104de0818bf102ce3d442d08f930c5a2ed42bb813700f22ea27d7cf91029a05640ab8fb118223e4404f85350a6609041198c1b1f5e30327d8c1571f623ece11c822f183d3ec60a6815902ae027c29a8533047208ec6208faf898e137c20e4fa99f5230fa1b3c58902b2055c1b38c09187e3e447d4c239183111be23784ca86cf2f1c2c4814d02ae025c299836718022f8c0818bf11f422fec4848205040e009408f81231f5219442b9807917523eb67cb8fab84662ff27d4c59d05d2059a7d0c58902ae3d7e11c8c0097e300bc0188ba9026e2ed21b3cbc7029a055c1b385df0c9e15945f880331f423d7c5f44fa197e200cc1b385df0c9e15947c88bc7029a08e47af8be49e37090460d4bf182ae3e840e68f1b17e13e867c88157181e074478dc23917ed2fc67c88c0f039a2fc21b3cbc702ae0a5c1b38f1b1f2208e47824f1b813e026c04b853318763adc1c98c3900520cc41f28f1b03910d9e7c8810d023a055c1b3847f048230421b3cf91178e055c04f85331f42132c7c8845706ce11bc61c823918253e86620823918352f1e2c481571dd62efc5e38f9104722f027cec09f1e5b14cc789c469099516260ab8eeb1f3a08f4789456d8ada16247964f139e26055c0a680971f062fa408180610aca15a4327863f0b02167c7d04fa793b23e9617389829f4716842c3809702063e8607880b9023e3e7e09181689e273c4c0ab8eeb1f3b08f45e34f13829a055c04b853305323e0c5f4810300c2159c3288573046208dc60f8c1112123e5c10282071762009403c8123023d2fce2998bf31e26303210ac18504293e6e02c815d01ed176e31f85da9f3317342f34f9780da14cc10b82009f2b13742634f93817a02ec5e88eeb177d3e460388ef29f1b2f3418442158a6601c410a82029f1301e40318f879eb215d27c0c0bf01e13dfe17383049ecf19642e2c6530b893d460b380f11e4a167a7a2c6011e5f17342bc4ec580da029c10f8f44979b19142e9491d89be131a34bc31105f1170e76285c28c8b191c32242c597b23bac5e341e384ca09ea08ec11d03c60b1434b8f2f123a307c1178c111de62ef61188c00974f07bc5ce491d9dd614e429a8537123a2e9c5de8f51064e0cac0a6855303ca08b25d3c6970a72141c27d853705720acc77981cd057e08947b3491d8d2e14e428384fb0a6e0c047b3891d05720acc7798bcc923b0c042998ba7123a3a827bec23317a93d462998f509ed3133c5294f678a66227447a82e7115d3d465d38a02977b14cc5de889c8d2f14e429b853300e201b411486969e5f078c5ea82c504662f62162c1e3023a0b145ea8f2f04622f42797cf631e2e01b429c85371de63cbc5e6c1cd04490b1628384fb0a6601bc77586df02ae3c0c7ab8025056a08147978c1c83c7047428384fb0a66078c1628bcd1dd61b7c0ab8f5705f60ad41278259038e23cc2618f7f11d92f3608e81e3179a0be4764c31117ad2f365e6824f1dee2f4c0eb823717a12f3608e81e30a0e13ec17d815b179a07ac15a4bcd85f6025c7b48ef3039608ec5e942c583c6141c27d853311ea093c17c82fb02b607ac0eb82b483c7078c28384fb058a2f645e6824f174e07ac7c84bcd858a2f640f1850709f614cc47a82e705e222bc44482bf1f212ef647a82f111112e9e2998ba705c60bc45584ba78a6627bc173899c858b07ac1624975860a3b242e142c59dd6078c28384fb0a660acc162824f11ea25d444442c58a0e13ec15981e30a660b144ce8ab112eb0bc461542c58a0e13ec15981e30a6630ac17382e313dd078e28384fb0a663a8444e824f1406078c4ba8eeb03d60acc7c041e385f6055c5d3411d8a0e13ec29982c51d42078c08e8bbd1dd61b7c0ab8f5705f60ad412c81c714a629342618f7e977b04740f182c5174f2f5c7868bcd0a6607a47b38bbd0e8904760f182c5023a25d248ec2eb13110476750850709f614cc77581eb0566262408e8f7d1405047629986a70a7214d408e41e3858a3a8428384fb0a66078c7a88eeb1f0e247460f8ba71f12280a5d3c207121230347758bc3183e3e1c29c85350a660afc1958989029a3e4c14c81cd17f924767c38207121214cc29c8535048a280c15f82c10656262452a891d029a098c2a98ba703263e327c5ced304f13e261758f8913113e1e7758ea10a72141c27d85350a660c9c1598a031f0326247bec2eb18553d465eb8bd50a660b14353820704022f4c10481e5179d27b626684c283c7081c2998ef713da2f4c5eb8f071ece078c3a28bcd177b2ef40818b8e93db081c77b81571ef63d5c60e42c5840e141c27d82c51dee27b47a88eeb0dbe055c7bd82b505f6075c7be8c0d041a07445f94f5193da2f5a2e0c5c11e6d27b616282071dee3d5c0ab81f517a50b161628bd9040e27b2776c26504f127b648481f5182124260378eec8dbf055c17f42c5840e14cc162890905e21b7c4f6820117a527b629986df040e3bac1008bc105323c145fd4909858a24242e186570c82081c2998f8105ce27b47a8806f0402303a7c0c2c505c23e2c7758f5093db14cc4f682bf15623b2c55749ed8a66) (ReplayFast.packedGroup 6 0xea41d68c3908e230dc22c8b5916be12ac2748b5a97532f8c5d44909824e24225f1c1c10bce0eb411e8c068ae714cc2b94bbf8ca217c22f3cba90bce0ee40e045e79752179c5df8c39076e07025dfc5e703820edc11e8c028bcf179c5d4c1370381179e2f38c0103820fdc29983b318760ce45d4857317f12ea62f086510be20e1c1cc823717623e5c60845e78382027404c80e90a66179c11c823d18122fec1f28205177e009407b45e7876602641bb8533047208f45f18bfb06723e5c10083611752081c2f383991e5e30727cec3bd1ebf14d420e457388ae137426143f78ae60fdc79dc0e908193cd61188c029e370aa417f4c439f223d7a60dc533072701cc1c94be79dca02822b9cbe707ee0ed41dc857318723cdc0748be707ee0ed478d857397ce0fdc1dc83ab0ae630f479b80e917ce0fdc1d58573187a0bec1888c308ae72f9c1fb83b9186e08ec1fb83b917ce15cc60d8f911e3e304260dc3f7077215cc5f38c37179f08d479a457397ce15cc7c88bcf182115ce5f383f7077230dc1d883b5013203a428184fb08e215cc6218c1b1f3a3e5c11f8bfa98370e6460d4c438a6630546218c3b04023cec17d8255149d306e2998a25145612d4511457397ce03a40888c1b0ae63e747cb8c1105f60c446074f9d97ce0fdc1dc8c37047e2ea260dcbe707ee0ee461b83b1047e30122b9c02f073201ec2b986510bf6306a7c9c05b01413c4e1bc83c097cf08e45f34c1b86ee0f021c7c07307620e3a5f3c24107ee2f9c60d80711de60b840e04be78a660ee47898be71eeb08cc11e8bfc9ee714cc7b94f5f881e305a5f3c3b9026d0fde5f383f507ee314611d8c5087ef2f9c1fa8c5107ee01cc60c8ef3047e302278dcc3905f60c446164c4180e614cc1d380b517e32fc41c94c3583d630d261bc1cb18813076017807c97cf14cc5f383f698170ecc7a943f787ea0fdc6244bf986720ddc1b14bf784ba0c447724bf1803a02825f6c0710a66081401483b307252f8e60a80711de62f8a5f3c07307660e3a5f1c23d18092f8629984c708de308426f8c44979f3c646074bcb9f22303a5e3c697182208ec6204bb5820203ca1b3c10301e503a607481d706cd2a6608e8f7517c124262a183fb10991a5e11c8f1a8c7b3d642fe446f8a6611ba1b3c36701d2076c60e461387ee28ea2d2cf910b49169e0818f5086cf03a47c883671e3e16967d9836b846630421b3cf9d01d3027c2998367098e03a40ad80970b4a08f4118823718220dac60f45a5813e14cc1b384c701d2056c04b8c01047208cc5fd8bfd06d7094c100436781d2056c0e0c1c1047e0d9a0e0cc0b047a3102074c0e9177e070411f8bca838303a404b809f0a6607045e08bbf0402131c1188253178507060748237177d04de2998f9481d30dac09b80e90381164e07183e08b13194c31e84f88383027c04b8533046208dc11f8c1f182231042c4820081d304dc0e080e9013e14cc7a48231046e08fc5f38be517da3bdc2c4c253098d0dae11e8137838203a409b809f012e141c27d853317a22f8c7a4815305723004604836b0ada0fec6028eb70726300c01483e5040a2fec163898105d628d22b6cfa705c60bac520436b83822f8c0a98c0901d23d24600850709f60ae409b8bd1013e025c299836b1816131c2b68bfb040a08040148393180a0fec2c082551f5516064cb8a9905e227f22b6c0e903822f8c7a48f5e86d707045f180e91e920d9e1208c0083830d9c1b581c10ada160414b869717fd16061b3836b038204dc5e881031f021604327859b02d915b61b5815f1e6e058c29a8f77083907060e0856d046208dc5f9456d820615b210ac231184d07060e0829702061a5c10a8bf50adb16142b4863f0b3e05b210ac215046e303a1b5c367020604dc2b685890462164c5ec8c1f017e3e047a885810246049c327836b176215940318ec500662fda2c9c23d0b1115b62b68589980216245d48fad0b2630022c4c13717a20d9c08180970a66049c0b385890b420b1c3168bfb0aee0804103802f00f1164e11c8bfa8b1302fc2c981128adb058c09b85390a6a0a642b681470b4a0cac7cb8237182115b614c856c86cf0c041b3829705f2162414c85a50adb0dac081856d0126025c016802f010e2ec22b6c13717b2018c2b4863f0b3e15b21b5c36b187a04dc0b180e9081e05822b6c1690126025c0928127177615b45d845a5826e0a5c17c829902c603a40b08103024605a42cf863f0ad216941b5840f18790dae04f809b06ee0de461c8c3706760daa2d2c10300cd164e2c986510b3a05a22c4c30106ce0a5c17c810318020b8c175874a8adb012c0434367820604dc1b381c117a23e042c0864f0aca15b45f78585806601822b6c093012e0184016802f17523b140428bfd04363dba0e0c137046216145ea81c1179e085411b8bd28383040c09b809f0a6605fc2b6823f0c262f842d381c08b0b08c42c281031f02160432785650b122eb42cac02f00c116260818f810b0e18b42d285810c9e159404f8533046e018411f8003006616240e0c1c108ae132a2c4cc1b042a2fe21b3c3670a72058c09b81470b0b040c2c28f810b02193c2b285870c5a1694081809f0a6601841188237047e000c0198bf303823e5c22b84cb1835161609b8231046e2f547cb8bd286cf04dc0918103013e025c2998bd1017e))) (q (q (ReplayFast.packedGroup 6 0x3d8a0fbc201023a2ee46068bad07ee3094018810103ee0ddc7c445879ed62f0a2b4c2c500de03a409080b91e16048c09b82ff052e0bec18085351e1a0e140e0823b039615cc28142c5826e03a417d8201023a14cc1628bd3045e07ec0fb8bd51e1a15cc2b484c717ee095434745698a6a140e1dc841c86230bfc150820117ad093609b80e90a0e13ec29982fb05fe0c0414b850300de3bac78581211e920ad4091802501720c44102824d0381140e09b80e905f608045e882311d922f5209bc503026e15a41b58c008adb0ee47964569826e140c351436b9f220daa1e1c4cf0785140e28185691f221a5a2b4c1371ee9140e7b0813701d214cc04c850302420094102836b9f660daa281c2011ef90e1629c85de858b080454c41c19782169c5f2413783ae070410080e90a7215cc09b8bd9187a01bc78581210032030c2d68201058a2f6403780e90242030c5dd81011f060ecc1dc83b7187630fc61c83390b4904de09b83850ae60804281856917be1b447758bc907ca2ccc1798a2c8a070edc04c82390a0515a61d980990ada08e42b4456d8ada3e441dc809d013203a42f38eeb0242009405c80c30dae115c5fc85e5047218b460c8bc1176e161c1f28bb48daf141c27d81c903a60aca2f3c56d1f22080411c8bd28adb026407485330ada04840128205047208f45fd456d840208f45e843858ae6080407485390ada2f6461e806f1e16048400c80c30b5a08041628bd900de03a409080c3177604047c1811d07660ee41db8c3b187e0e1461c45df80de3c2c0908019018616b62ef80a08adb08e42b9820101d214e42b68f91182e2f4c0378f0b0242030c2d68f930bbf029c058814a8b5b08045e98eeb178201bc074812101862edc0808031023a0ecc1dc83b70ad230642818385870a16961bb83e500c60d842c0cf0f0ac915ce1d6891c8adb04dc04c823d0ad9140e10080e90a662f6c2818c128adb0804074853317a2140c5fd4569840203a42998bdd182a140e798812088df0eb47838be6875711dc1e642158ada1602100c3ab08de3cdc10a822f042a08047bb8c1700e23bcc1188c0688df08541d585a50bcd08561d5821508de3cda10ac3ab183e0854237c3ab04023ddc61242018756080479b82010b5a08040e04215848230a2100c20101d2085417f846f1e5a0a845e5446f87560fdc23782311ee6300a237c3b71e690fde61083b71ee5085610083ab042a16941008215177a080411982158756307c61083b708de3dd2100c3bd07560fdc28184fb0a6a14dc299835b040213b42b98f1f1e2211c410a856917fa11647a08b588ae708042b985ad9f222f1a2b9c20103810856267856884030ddc1fb84a704020b845708e8915bd08061008f2d0bcd08061d582011f22085478f8bc6842b0ecc1dc82011f220ddc1d583f701d214cc10a82ff052e0aa42b9822f0b5a2cb40fd8a2c8b5b309c1f28bc28ae70d6c60c8c1517820ce478e83e50b163e641b0421587563ecc1008f910ae508061d58201042915a62998b6916c212d45ad421583822f3c788420187720eac1008215181108061d5820103e609367b7823717f9080607485e705f60c041d9809906ee0eac29986d7040a08040128185040e2ea41188c0517de00cc03285650ad2193c31f85df0b5a2fe4126845713d92ea604e83ab01d2308c5f98339006601942b2864f0bbe0d841f280f717851b5e7b68c0c8bcf0eac2f38c010d4708c460f45e787563dd22b9c3ab06d70dac60643ab8d4615cc7c8805b048603a41d585e71e1a0bec17f8301052e0aa436b8be1039608ec0748c1717ca2f0405a8103017e02847a8806d024e2eaa36bcba904761b5a5d7c2c70a86290236bc6d7189e0ea46234ba9982e0ea460946d7875a0edc62243ab8d4615cc7c883f70bce3c641d58baf03962fa45d48be30476310a1d5c5e70ae63c343518f9107ee1b5c0e58be917522f8c1d5823b182d2fa62f3857301d20bfc1548f9104762f025d4c53307ca2cb425c8b328daf14d41dc83ad08391b461dc83ad18991a8e351857317521b4436b4bb18476072a36bcf191e7630ca368c6a31e1a3042351cba90d4615cc7c88f3b1f511a8e5d4857300b60fdc07486a30da22fa405880a100da01cc5d88c3b07321ae2368c4050da11a8e2b98ba900b60fdc0748c110162028435182f30dad30462028f9c97970edc6164ba98bce2ea40e5823b0ae63c645e54be398a230625d4c5e707720ef47868f5e8da70f9407945e78bce1b4c11c8c2a8da715cc7c885e7181d1b461de853502c610722f3c1d30ae7179c07482fb06223b941fb85330ae62ea43688c07016a310448e80a1180a072c03886d308fe2fea368c5e707ee15cc5d48be3039603a417d83111dca14cc3688c2d18623adc05a8c2f014201c4369847f181d2f8e07482fb06222ebe48e8c308da32ea42b985e701d20bec1888ee507ee140c27d835b026e072c238845918621b4405a80a0975315cc2f380e91e1a14d41de85f1881a10722b9c5730bce072c07482fb062208fc5ff457381d2179c17d8311075a30c42f383b701d20bec1888c2d0bce03a417d831117fe179c1d980e905f60c4411b8573185e0ce45fc80e905f60c441fb85e10ca217c41c38399181e3e5c5d745e78bce2ea461e8be303822476299891c97c7179c5d48c3d18020fdc28184fb0a66) (ReplayFast.packedGroup 6 0x131a5f7c3b506dd2f661d78bd897d709a416d828e97d308840538f2297cf07e42558e2697cb10842214be3849e0cba5f0c1a705192f7e061811897bb12ac2a34bdb893215025ecc34303d12f5e22085ed0c512f562db827897a7142c22a42cd85ce0b325e8c41b02892f3e0da829297970b4c0d782949793152c2a04bc784c60bac14e4bc585a615025e1c26905212f06169828e977b171c2d981e2977710ac2474bb982f20ca25dbc54d04b20cba5dac6430a5d2ec6217842d00552ebe0b8841c975b14bc0bbcbcd060d05c60bb817101412eae0718292975309941674ba78c8a18a25d2c24f064d2e8e2118484974301b405280a0973f0cec7574b9d81522e6e0278ef88bc33d1c2f0436386c616040324b998862123a5cbc03506ea0d8c2c080628caf01e432b8168972b033408c4b93853203c25c8c03b074201f2328c49b0ca12e3e0278f22862310e41884b8d868e0d14287432385b60a3218ec323063a15025c5c26905192a6602c815b014128b60258f2286370c6c2a049ed805e0de41d0891d80c63e1c03d4573801e3be2275c0590ae5139627584e50a81087e053804d043e3c8a484c15f1d491b5e26484c70da310c424a46a386660d8225fc4bf01411a5e0ad80591ee11a3e07b80271d5d195e7a3859c8ca70ee4264465188561252327c4990929191e7ad81688c7f0994164463b874201ea31bc12b01ad18b61d48eae801b03cc755800c89cf139c27085408c57024c17d4315862a1502312c02906b1188e7ac80648c3b0edc30dc33b03d1185609180d68c270ccc1b14227818203f2111c2270a7e088a305c0a51e45182601280c9051e06ea303cf5900c1180e025808c8c03127411443418bae0c1a19fc341067e143a2fbc0611dfe3e0215bc5b90b5d021e0258086855f0abc28082b68ac714642b145f581d23a6a2f7c6470c0d17a632385e88b7b191c2de45ed8c8e186a2f5c6530bed16a632985a887a718fc1e945578c7e155a2bec63f0af9154632785508bb3193c2f745d78bb2175a2e5c5d90b9516de2ec85b68b1f17642c745e78c2a18222efc6150bd9177631b862a8b9b18dc31245ad8c6e17aa2d3c6370c3913e632b84f88b47195c31145a18b9a18022c8c5cd0bb9161e31685a08aab19442aa45598ca2168a27cc63b09f1100e305840287a7180c1e9400d8ab200322abc557001915562aa800c8aa31544006421980e208621c6c07307190236036808c872301cc1c844918a6612420e4c05b03910816038820483ff01c40ff457b80e23a42101c07104051256299849481f7016407d40fd80b203f2042c06d0109022e036808a81f3016407c40f780b203da249c5330925125e2998496891f14cc247411b80de046a08cc06f0231047e037811e86db01741b6436f80ba0dba2b6c0491d4515a602d8e7888df03a45cc441581d22e5a1fbc0e917290e160748b9086e303a45c6436b81d22e2a196c0e91739021e09e8086864b00c47a585670ca215ec06b431f817a04940894311886e00aa163c04b1df10ae616a82248543010c0518ef8810f01b405280868403114c1ac41e980ba0dc20ecc32d0a7a0c920eac4af16b107362e685f48383193c2c8413783aa30bc0ea8c2b026e0dac0e6810d0a0e13ec77581d50566047429a81370a720c9c0e041d5826e07bc0748b9d04662e620e9c0bb01fe03c209bc0e9026e074c0ea8b9a826f073477580e90a0e13ec15c81d9026e3bac086811d03d207b412641e9863e07a4100424d81d22e6a100c21501d22e545cf8b8d053209320ecc0e903b204da0e0c1c10429076610081e90a7214d419481cd1dd6141c27d82b9185e0854775810d023a07061c18bc503b20702126c3830381076614c8bfe838307044c941cd81d209340e68b8f03b22f5a0e6c24d01d20c4412681dd0b0e0b1c1c282a1049a3e44074841508de0fdc0e68b9a87ef03a45cc85390a6e2e4c11283f688df03a42b68e9a882b03a45cc8b9f0a6a14dc5d2846f082a13b42b44587849a3e447824385849a07541c24573829e02821c2c0e903a62e6a150c2a10b0d0c465ce81d918550a8629a853905420cac1268f910a660c446118beb182a0c0c1638a0914060e142b68c4b095612d4502847714010c4612682a10a6a14e419581dd1f2203a42998b9717320c445c842a1849a03a42d3824d01d215cc150824d03aa3e440748533174a2e5c23f82c70c250a8629982a107723e52150c24d01d20a842d3c1d517390a8612680e9054215ce0ea8b9e854309342b981d5054115ce2b98f5e8b4b012474c424d849a161e615857f81d22e9a126c24d1ee907060e082e7138915a60748533172e2e84163847f1ed1154e1da847088df03a45cb8e9b175e2e8a1fbc20911310e164fe8a091892101c4fd4311858e0c0c50189fd070627e2162c04301463c8a150c0e90a722e9474d8ba317222ebc5cb8f97028e24245c541c18a6626240e08982849b03a409b81ed040303a411e8b9483ef1f4c17587ea83830e0c4bf413783da2e72090c62d0afd03a609b81f7049a03a46058f1e81d304dc0fb824d01d20bfc154829705f60c047c880731e1a08047858121070a048c05c83b317620702100c0e9026e0c4412641f7826e093407482ff05520a8417d8f910a7214d4162806f1e163d9409185691e3e0cbc2a981751e2e11bc2c381f71ef6)) (q (ReplayFast.packedGroup 6 0x2740488057079a1b241df8c6a86370c8418d410b82c619b4365810b0b1e193429846c78d8e0f7c6904d25826a3be2690c05b00ba351411881eb1a9933fe0fc8e7a997712bc22d4c6d895e0bac61b4c699f5e0dea363c6c7093e017402c83df1aa634941f28c69083234ca634c0591a4a015c63281030cd91b1e02e805707be31946a983771aa911ce02b805b18c20174634801d001e136c1ac8c6d08e6116436345b58032003c16c82dd01cd111e2da8446996b02740488fa1079932a60f98e7a8cab19547654c47894215025e9c091001e33fa333c0570036081c0ff866718a6082462a46738a323d3c76146678416083c64b44f1841a32aa24fc057093e13c42078cc500ae199c0f58cba8ccf015c02d8231195113c624f8bd300ae199c2788cdb06e60f7c66a466b80ae32d2333c49f00ae01742788cd68ccb123410244f1813a026c206449f97a6017402d8059093e0de41ba84f11ce6385c6d484131bca040c33a866d0a2e14ac3208e870cee08f42a444f181d2017402c840f0832105c72b8dab1bce040c33a866d0a2e14ac32186410b623afc27886670a820a2413d86648ccf027404884d589c20f3224fcbd31aba103c02e849f07be3dec727449f97a6357420784111ab203a41ef866d0cea145c24f85410512199476b8666893f19d428b805b093e384c29586490aba08fc1188e7109aa1364339449f8a2e0ddc29586430c82186475f8c47088219bc2288091001e006c24f84a3093619ac3398f230cc6080c1df8d211c5208346fa4d5d80b60f7c7288e150462356e0f58e3c9ab30f7c02e80591ab20ddc7368d9f082637726accd591cde368c20981031bbd356620784191b4a040c6f04d399c9e103c7284d279c2207ac1188e3898cf08c426b4bd397a6017402b8c691ab2356c6ae80591a4e104c69c810318ce007400783590cd60efc23c86729ab301745e9840f1ab92f4e7db837506ee01645e9840f082634ec2f3805b1a8e19d411f823d1d1219da695c4e707992f4e02c8d5f1a56356420c8bd31f730274048801d001e0f341ac84730cd13ede02b8c6500ae016c630823103d6318a7dac52b09f219027d9c23119653ec6298837f1f5f177c3254e3b9c2607ac6dbc2311c7517de02e80590bee08c46c445f7820608c42fb8db69f5b16c413f4fab9b1e040c6e84fa99caa36ce1ba8e4e99ff05040424573812215ca67cccf91b6604ac67f4cf98262049467c44f189ee13c41f44ddd820637727d3c05d00b235b40808d389f47144c2a24cb583d608c465a4fa1803a003c24f83589db30b9c76c4f9d8032026c7704f9786720e1a7cac28905ae0b0a7c9c5b104f11af635b835f0d793e2621084409d373a6c2984363847e08c466384dd1965002e7bd8cc08007002c00183629f070b5412a832e9aaf015c65f4c6780ba319c1bb83791aad319e02e805718d20dcc6334f7580b2015c7ba4f7d86b20f827bdc37706f2392a5cbc333172d3dd67b98f7518ca016402b8f7781fe31ca7bac0591ee6015c6454f739ee6040c0828d249ee734cc0808d689edf31ec07f8c6a9edb04046c94d3d8206375a5e9c101020634f2338c5d70cbd179e08181051a5116fe2f385be8cd319c4334835f0cd9033625181b517a60a32062c0cd018a0512311c3c10c4617f27b5c043014601aa2f9c395070e0d4c2ed85f283d33a9c0f44f69876e07a27b2c09509953d8619e838c86970d2c2874f5f82ee14c27adc13917bd3d46321861908813ac62a78eb09e93108c2204f4186a211020a8c151180528b629f8147145a05125ebc42317ae120279dc26d01ba0a4a79ac4a9084e1202798c2eb060d3cbe027808c8da301cc03886d09e5b090c2694f1f9942380c1ba8e049e3b37e4703847f1c192f562f686328c43108c2218bd50c413c660368071094606d41154f11834e088a783c1a705293c161078d049dff0efc2684cf19dfe33c41ca8cec9dff0e641ce8da28d0b313435c868507fa1a02779ce870a8d3b9624f85409d93125424b849909913ade25385469a5f34cc697812719c13a6e32185b103c51ae620083ff0d7116d62d385b49a630b54036807104aa34c2748c26301aa09ea73fc06d00de052273cc2f11d1138be32185b11dd9389e17f81369bb714942c64c4d85ae05e46264dbd884607e41c1848488c311842874c4b85b2312a6d8c55d09a134c625082289a3b07e4167848319fb17742e44cf78846110a625c1a7045531266248c4a99c7025c00f80fc98a314646284c49989234d40958cfc9897312c6d84c4f989e0a72628c29d0a5e313e2b0864c856f1464133827b056e0a72626c06d00de051a5f1c2d517c5312e698813119ed3126092812719c5311e27784f307d131160c6818f0a1d022604482dd1df1310e0bf85509883376c0938dbc987f012c61d4c3d872a0e8468e4c3b814e085c7914c3982ae046261bc51b0a8d30ce0a880a09863054c0504c2f876e0dba616c4e918570ea41e64c29830a07fa613cdd31c5e390c0a88c25862e0bda611c6451cfd3086023806a8cab19543204c1f88463a3a60cc447182f3a342964c1588461112609c4d3182315743244c0d82ee3a0a605c421084e2772604c02f073201ea603c3fb070d044e05f8112980b181c2ba4c0380e20282600c0cd1dc12ff62aa856697f701540154bf78866149c2874bf3812a) (ReplayFast.packedGroup 6 0x104c336835d07ca38646fb8c430aca3d2a192c419037e0d3c189805706fe16b4324841319b60f9429886ca83a7015c08081d284033b742a241d383d6322402b805b0462321a0dfc313003a003c1ac847908ea1af41df86c906be1b6a099c13302d105fe05d817f1e4a167c0b4813103d63432074c0e9064a3c040bfc6d31ab504ee1bb80310176016c6e381e51b7e05fc09d858506ba2ff209dc5850aca3c84079401b8216034c09d8f7500ae0c4c02c801b18e60ddc20c8f6c8037042c069813b1eea0c4c02b8101037e006c1f281d2837f015c08580d302763dd418983631aad006e02b813b021604040698f750136024420c8cc3037e326c100817d0836015c126809d003a003c00d8359089e1adc2a0813f05ba316434a81ff07320e341068cb08403015c09d810b020209340698f75037e016c650817904020c747d9420181a614fc14a868301aa1a6a0dfc01d001e080209dc0570276042c02c8c7301761554661831306e632fc2ab8cb309e2160c77d81bf049a026c048801d001e0d642278453063a326c01e80d7024605f22abc05700b608c465044f1837e04ec02b83130216016463980bb0da6074e2098cc4837f04ec02b83130216016463980bb191613c479281d301e60d7402b805918e602ec02d8ca1046206fc6598557007a078464d44f180ae016c65080190b3e05a411e8123024a13c465e455580ae016409d8c73062619b41f2840f19890c9665a809d0122003c1e68089179104ee085803100c2159c09d810b06260ddc02c8d9301763bec018809b0032181468b80d70b1e048c08c8dba82770c9420c813a893f06ec0f843679cc2397423f8e22827704ec08580590aca3c842b3831306ee00c402d8dd51b2638240e980bb01e60d740df8554827732d42b5858700ae09340858059082e103c2a083671ad205a4098812519d604ec6b1436782161594790831301760d9c3698dd686cf042c05d85651e42159c018831300b60d9c0e9835d07ca15540df8e0a864b1594790831306ee0dd408580591c9e363c05d84191a7237441f283668627042c02c805d0626364424f810100623c24189849f0216016402e8d91020202ec192860705c2058c79080f1052e309c02e805b04623812303c05d00b6381411e8e428c0b024400786151df10c4e085849f03d6017402c83130202362402c805d00b608c46bf4079841e01e2189c49f02160c940f5805d0062016403085651e4218141188d8901762e4c1898e348c0b01740f5803100b601646bf8dff0176017402d80610aca3c8430282331c1d181602c805d00b635fc189c313052e03c2189c09b06260bda2b9c24b06110c96085805d0c0e127c04d8019064a048c31b810b093e181c2b9832580ba01646b680bb01a63e9c19243e98a2e18141f4413b8136006409d81188c0f127c08581050062198c303859e8cc7127c08581050136017400c8169024615cc31bc11919f117de20b85408ae7048c2b945b5826201ea2c7c0370c6d127e02b805d00b6329424f8cc087ef14241f0432180ba015c6468c9306e6323a09ccc5d06e6316a085c1390216017402b83f70642163c24f866b00ae16d420c823103d632222dac37300ae07ac1188cb88b1f0c8409c810b00ba015c6608cbf19160d8e1b9841919850c861fb81390216017402b8321198232fc1b98cc3013a024402b8363079913c661c8c8086430fdc09c832100ae017424fc1eb046232da190c49f080a058c09c85b50a7610742c783f709e20c822dac49f0b1e042c09c83f709e2150420b85f707ca16d22fbc05900ae31dc1b98c7a8b6b04e424f858f07ee13c42a0854b0d9a1b2c289852f0c92157436486b7077e319a2c7c405013a026c02c8057003a00641b88c1b1dc20f942fa86c489e3016402b84f103d608c463844f183ca0f9420281630a7a1074048800f011208c40f580570036318c64c8c570b6a1a540ff84f087ef04e4085849f00ba016c02c8057194a32846378c6119460f941b98ca707ee16d40f28bd303d61a543338c9e87ef015c02d83f7064302740488d2a82730274048805d00b6016407483210b1e0de409c8e051a8a35fc70b84191b8a040c695805b00ba16d40f28bd303d6198c6f58d03041e37fa09cc58f006a0c84074809b00ba01646358c5f0832105c69481391aa636442a085f71a420b647ad8bd31a4e36e40938d129a43006400780e68bef016402e8d910246349a09cc4171a4203a400c800f0a820a2407381eb02723e5414b85f69a5301746e981eb0462373262fc58f06f20c8402e8e5503d6317a693c1030c8f191c0304c6b98d6163c1bc810b013a024402e84d51f5131ae2c783790642027404881eb09aa017462fc2311c7d1b1e107807c8b1f042c190805d1c96016c69344738b5a19d41d5c6490a610c861bb83750216127c04e809100b20c84336866907ca0eac6d1432182160dd41bb809d0122016c02c83211b4635f41e684db047e369a190c32106ee0dd4085805b020607ac2398db71c2511ce04e809100b60f3426d84191b8608fc6f1432186ee0dd4085809d0122017402d8fa91c060f3411884e91c59042e00e800f07be0d6424f86c7013a024402d805902160ddc23c83cd1a52351c1f286cb0d9214c4324823f1b61042e02b83df0d8e127c202805918be0f94190854b08e6042c20e43218d6e)))) (q (q (ReplayFast.packedGroup 6 0xff44a7496387fa258a6fbc0a9171d37d63c283fd0eed0bf604982fc9bd72d8c1fe8b229bcb0e543114de386760db26f0c42309012fc61d98bf09b9b101c6e64ddf85822eda6eec54f094a2f121b1c6771a520b841b14dd78a32305a5e5c19507572f2c27a83aa9bab370c1464dd185d60c126e6c3d11d751ade25486b695d7186457549cd8a3a147c4e64dcb8ce2151a6e3cbbf0bf5371604a840c8867153412e832e827710cc09d43ab8756110a652c54d1949370e0ce81ad005536fe1fe8b149b773d141e04db98bb215c21d5c5a70755317662e8da697cb14645f24db79de618ba5f8c07317e136c608681449b53038c14746758cea369e21184828c4306543104da5849639f46d183049ac7145c6b14da38aba17526cfc0cb01f134a62558d32972734a45c94d938c16363e02781489b1712ac6164d898a362b326c0c24b09a535fe2d1862e9afb14ec1974d6d8956147c2a24c119a56304476d460b828a182c0a44d69895613426b3c24b0ab5359613185190535358e21384a9196d357e28985190a2a27a2217c42f033e11526aec4270952120a6adc5190a2e240a6acc5190a2e26526abc24b0609355606b8efd02d1354e19e83929a9b12ac7d14d4783c211526a2c1750655344e1e784f71a2510a632483bf1b6107a6217842903d134e62038fa29a67304c7654d2b895e1342694cecb0c823a1c1f98cba9a43101c2a24d139d9a0f82686cb2508022182681c35f0cc533b60ca851319d933e6633827e99db3b2c747864309ea3e4a4a8c96707fa254266dc9d7152e0bac5b54c918096029c0424b93972632422f6c5ed192133662898515163d33562138cb699a70d3c668c0d307c133067438ec68f97252420087ca986f12d46488eef186d19ae250866a8ab7156c2964c17982e3d2265dc4b50a3615125f2c2631f6918a644788db01da1c422f6c6290bda2f9265bc35f196e14ba65cc5a30c8132de32485cd08b532d621085151d1d32c6131852309f1329e21384b50d6d329612c83269947149c15a4c6f98de3a0a641cc831269327e1de84a709d9326e0ca834b84c609e21a4c3490695324621384b5090132260268ef8990f071c2384c8584860892641c4b5125d32060548ef898ff11047468eca98f7145c5464c73874e0ecc27643418682197a638c1ab044931be1318f8a8d070b543414c6b8a62190c2d881e304f6098c4c446c98d9214ba365c6cb1d11319e769853098c714ac76585170a32273a239c0730056039c2394c6182ca311a322c6450b8d317e15f82ae98bb18a42f68f4898b30b8c6064c4785d63032621cf8d0a5d30e6129822c985b147c1758546984f109c28a8fb498370b9c7658ec10c7d2f4e7c781e2884b1094102435d8a2a0d7479a4a499492191432d4bcb9f1614c25ddc3b3098d2e4e289835c95d718c42684a498a3612bc2a246db924a0bac47f46cd895612d457546cb895612d44b746c99f5a190a363c4070ca91b162a5841c8d7b0b9c2a346b786be116a34dc4ab02711a561738a488d07093c116417f82fe2bc233bc4ab1d1119d62ee865d0a8d19163228eca8cdf12bc61b466d829a0282335c25501d119a62898e8e8ccf062c102460981821822331c51b197517ce19a85f280af01b402b464780721b1a31bc0b5185916d601b85b48c2b15347c14607829e03da302c15b1e35163e1758ec6811302a4044455785822f2a2aac49b177515460ac809a89e30b6478c44d5809a06ea239c33d07c110d604a8203084b00a41c943e7876a2e7a1b1c24306550d765d3852e864b135c60885308643143415a43138152022a100c3b3091a13120e9c5210a2e14745c041bf82fe2bbc2548af282ff12bc2558ae880af015c0518ea4827710d401541398a260802085c33b0c5903a62a684ec819f0cd41ca8386819b119c7b4409d8316080a04dc0cf1dc1024616c80cc80f30b7402dc54b188d0166024806a803b3ac40be401b8a2a10847a8852c803304c403c400f8032006c189810b003a026c007841700b2015c1b8809d012213542a0400f8832016402d800f1aca07ac1188d66801f0dd408280e90122016400780891f7233b2074c105006204c4323409b8032006c02b80590135007602c801900ae007400d809b83d631c402d823118dd007600c831300b20ddc00d801d03d6362a00ec01900b20c4c1bb805b0462360200cc01b062600641ba83770276007402d8e3a803b1064085801902020c4c1ba8031027602ec00d805b081e007404d8e15046203a40bf409b82160064080831307ca19b200ec05b1b8607ac1188dca8033042c189813b037e03fc02b81d30642104c00c837319aa0f943628373013a024402b801d001e1adc1c68cd107320fec09c8d2519050066209809d0136015c00e801919b6334c1f286c50d6e0e3466c83fb073a321409c81350231074e04e8057003a10642078c9507ca1b147ce8c7f07f60e3464841bf8cea04ec189810b01a6017402d866d0cd20f941f383e10a5613fc284864108e23a1c25385450ced04ee085834f037e04ec07f86751f6204ec085803101fe19d41a780bb062619b4334835d07ce14ac321861900c211d42b2866f0aa21094220413b8036042c0df832503a60d3c09d847306fd04ee085831300360c940e98fb902750c9600d81bf0626042c20c81e5064a040401880bb00b6) (q (ReplayFast.packedGroup 6 0x266c52882e313d139ce4f18aa305c6292a4ffce7320ba006c4ccd05f13320bc44ff505f85d60b9c4c2505d93360bac173898690fb21f443f889105e222d243ec87d111e0b8c4514e8f9f423a3c3ad4fa19f421cd282dce731ed935d674189e299d3108422f4ce599ca08341048ce899cb33941058d74a0b30d141f0400980120d827d0cfa10e49415e0578fbe9e9f0bac7a74ec1946a273c1718a8c9b1314746c44d09934a10043eb4cf38bae3dfa327c07300e2193a625ce831d8239ea353c1f90d4d1b3e036807118951a9e039806d00e201bc03b8d0919e60e0c08886a68d771aec1fe86cea0ab0b6c0718e7e99f733ec2c7460180da01c43004d41841a082c6a04d4f893a1b4264cc6d70925315e6e781031b1931560808d4e98a7315464c8c530412315a64cc20b041a3262829c09705f541460fc8dec9d93026403980711d9132ae0938168992f008c0088358974b0b545d24c5598aa325c1078caaa09f0b4c79d504d8a2e305a825c07100e61942824c2d9034e08926e5c2e71b963d6a2f7c51d01da0bac18285ef0ba53e1e7c38c1ca08f02ac6105045838e11ea821c47108f5410627a82788b0316047f5503f839207c281ec3990c4540ee13281f9059d40e624e8431092140de1608ca4990b0b8c73d830503e6321281acc171e330d3c7eb4cd185620ad40ad8f1901ed189600a862484fb334413e503387fa20926aac0bb1aa940c61788267059140be25584829b5f08bc6d34cf58772131a5c5d02f1b5e33d20a1c2bd171502260a18089028940be0988cf4a05b0a3c29c850e9da713fc769499b95562804178899a9e630ea41b749759cf60b8c4ba45ef8b7a17bc14e84f789ee0fb267dc6711e6133d667d812519e936be0958daea05700cc0315029804a039a813c3fd0f6540961fe8782a0470b5c0a34d27805e349a810c4532001407e62281fea03b00bc031501b8126027c1e64d53874e354a807c013201d4066013801309360d6280bc2670595405613082caa027057407d501197661672226c44d2001403e01383588fbb1f741fe87d8a01b381414c8e428b2316442bc500b81f603e40499009802601aa7f2c49b1fc9401e11190059ed607c215cc4a10571400e06080f8a00301540dd4fff81c62faa2a2c515096a1512307c409022a2ecc3074ffd895e39e25eac3bf06a213445ea84409ff73a247e68d329ff312ac60b8de1072a13427e6c2e11f993fde17a81d89a570efc6954c6998d214aa7e9c2d31fa53fd612384d29fe70eb426442bb85763b3a7e9c2bb1715169e21185a70bba3f4c2214ff185aa09542a6832a9fdf01547b14f27829a01bc0598f269fdb053408c4fa7822a3e9c0314feb86720d827f4c0bd0229063e77a81ff031e123a18cc319061e15027f3c0a9074e3be400b838c9fcb10ac24842e585ca0c126cac10d1fbd34f61718fde998b365469e8cc49fc712341c94fe184c63ee27efc26505953f7616b81189fb7142c27e82b49fb3099427c4fd78b62099468984f897fb2ff40324fd584ce0b8c14d4fd39b4e064c0f982249fa33be41164fcf8a1e0f6c1494fcd84860c9a7e5c4a307ee11527e4cc450409006601b80189f8f03fc0794ddf85a6377a778c54f1de1015e0af80569f8b03043034fc386f23f0601a80629f7f01140354be185b22f827dec2d90a8110ce12e84330a7e13b27ddc2651f73035476a4fb78fc63ed620089be9f67027c2634fb1892215ec2384faf85ae05e45db4fa985ce2442159c50b09fa0aca7d3cbb30acd3e8e16b817902953e8617387229ddf0d5c7774f77829a3b827b6cf6d156d395e79f813683a7074c72b4f739eca13b2645c205045531961348bf6986f3dcc6458f7718c910561c18c3686d711bc20a836a9f3b31cc09b4f9384120c12782c35507aa0f8270dc2090c7d37b670d8f051bd93d8e0398f9290fb0bac173887c9def0b9c1654d1d884e12d468e4df19c56343c1078df0882b3bdc7b1820b082918ee01d863a9f2b055406380fc9f270cf40154f8f872210b419e845481e702ec0794f8d84aa08b27c5c97310f1060e1f084ff0a1a0f5c74081831f070ad41588f7582b603da728c42b1ca137160498dc487f317142c483f90595045e08b8145029e03425e3c51f178d3db652e82e313e93d6e17383069ea303dc1574c7398e63cfa627c513189e3b2a76ec5271de6143a739ce731db93d3e173897c9e970b8c52b4f458062018a78dc33b1df93c6615a8f098196143a4b9c92103f225ca780c1ff0929036606c802a9dfb09ac136802a9ddf0b6c1aa8eee9de709bc7794e519ca21242779c27100553bbe0718c829dbb281c17889a099073cec149826b005524c664189309daf038c14a4ed187a2101c7684ed38a1a0ac2738ca1b14a239c473a8a349d9b0b9c17589809d770efc73a4ea585ce0b22747c2e30e953a36294850e9ce70bac173898c9ce3286c51583bf14b5273628989cc9cdf09c41584e6d9dc2050a730c2f11c8d38be7178eca9ca310ac24e849507660b740d5822509ba394272ec2e70cdd395e28a8b429ca311d42644e4b893a14cc7584e3f895638f61758e889c77196430c8f48888f111c13c4e3994c22644076874c9c5326743aa80ed150d2b6e56083fd15b5386649d83fd126d385e2118f409c2b2ca4709c3fd16d13846289851913e5383e2038d4c9bff) (ReplayFast.packedGroup 6 0x3c5d84f27801e3c9a219c00f08653d8e0078f628307003c0c14efd801e3bf2777c00f1ddd3bce0078ef29b87003c6e14473801e11ca0a8c00f02a12e860078ba082e3003c0b84909801e2422050c00f014100ae007802a9d03003c74051059d3a11c2881c2db17b52ebe007809f20362eba05fc267218e0b8c6288307017e04a408a81c1080536562e28d95028922ee171851904ca3b542b1855b181a034c086824b02c641dc45d4fb188623ec25ebc2c117710e0e1c18bd6a2030ff456b50ff9e9a0cba87ec40107fe2aea188c00f062137560078dd49b4715cc6d18d80a0cf07cc83350fb893a150287cc2dd11253dde7bb814a8bc30f942f040d9801e037c06c4429885214aa87bc0c101ed3c2678480f68d6f109c35b435386660d4a7a1c54f05ae3d0a87ac6ad05251ac607186b098bb07e462e50f389523602358cbab0d5b14341f0400f801e1ab41fe86b0a1e3128c74a50ef834e2eaa7c9c2e31f2639ea876c5150952304a875c4a3190943a607182db21cf0f84286828ea01b40346cd50e589423ef26c7c0531b1d410e0e89042a18b407c24a4dad88021fd2240c48109a130761cc8c1c8cdb01bc3364d839002044453149cf8a2e273a678ce8107c133be6788d8319de0e846d641cb839604da82fd0970e3d3f8e1e584ec98ab315465e4f0785b23c1a5c8c3b31fc5178682f85e1172107de0fb90c50ffd12061ca8480974f3b6c5d38d5c85530aa40e44d419a823372871c031020a0182848c1e7052937668488dd897d70af45f550e185823eba86fc50d07aa0f5c6e18baa86830d0433750dd9062436e1fe884aa12b423c2384c9f86be148429e853f0c2e187c2d185df212a327c73a45c385c6170c86350d99e9e286a86bc7ed01aa1ce286ace7b045e0c12328c6511fca434e1d9838ca1a301b41114bcd979a0c1a867c1f320714336866880707fa200a866c3ff080229ca865c7eb07fe27f20fbd0c503ed43260cd81a900554316862881305e21f520bbc16502ed294628a8a5092ef25dc3cf50c785c6405a862c2e705c61fa2861ce451c56133c7244f679ef23d9c76350c183ae199c11150bfa01e0f8285ec23d047237e285dcfbb100542e60928f5a9ce70b9c32a4999933239ca85bc2e71fbd42d628085070a1a3f2284ec3f50ca940d62119034939f146428989ce8a4b273429289f49edb127480f84969e2f02cc84e4d4585ae3512670c3951ed9113616c8ce086d73c5c1b541898312113215cc255057142ce01780649fd304947f44f8d89423e32780c4991e0142c628b8cb69b9b14746e64609802618220e9c51303a53e3616a8f8c83d310b40f450af86764162856c0a5173534960528d249cab013c19e83589807055c601432189fe0c82005c00b1ca942ae7ad8bcd979a3b2a854c3bd09ad429e2508e94a14b0b8c850410781da041a851c2d704ae05d419750a184ce376a338c51d05ce3dfc33885489827304c2964db181a636c262fc1651eb5258e0e38c5e929b258c4a6509f895e146c673509d875a30ca84dc4a11d6142662108f40a12f05947428bcd1eb54256210845a98e3128c16a824f18e1424e28a801b069e3b6c3218fd70c8142468488b7d096a2e0a848c4ab095e2de26eccb81171212a45c34c5798ae32f26cbcdd91b2e040c6634aeb89562bac7a44db78992123a6b9c54f1789339e6db84d099cb35cc6728ce6a0f337046bc81031941418624d9060a0830b8483c4eb784ce16222c8c03b06a6164403d4443832a18642d890410885107e20f84ef1d6e124212ec25d0a9a073278dc257065d36862a68bda887741cc21d8ebd002a039a223c265088d017602e8f1a9b0733c46d04d7380ea33946b9820f1b05423e5c68eae9c7702940454d6d9c7635b2846c4ab1b4d422e17182f114dd42261d3838ca10f051c025814499fb07e46ae4483890633f41645085976206d48344c8385b206d46414c8180963202841c54b17b542067668994a0ff12541d98f609c63126424e825e9c5b0efc1924cb3996638c41bc8e2c987312840d48c38a0fb0b8c83dc16518192f6e2998bdaa0f307cc1644f5f82ca3d7a83bc2dd0289041e29881070abe192a599c5130a2e2cca5e7c2d9179d41d616c81a7028541ce013801701cd30c603983b1186125de43180d512ed41c629d853f064d41be0ac8ee09773153c16b8bb8a0db10c4215847a99eb12841e641cb8a6633d40e5506b89521342834c4a308a9419e2538fe497570b6c5d5506589563bfa7d0c2f104ce313e0768c4e9e5b07e48184e8f893a40e411284a71e5933860d980e50525166605480848b2f142c27e82b08aef3e8474782eb05e21cda0e6c2d7065500161cc83fb022a16642cb81cd0aee0e1c002807a85770b4c15d4cdf898613241d9849499bb3374670823103d6337a07ac03506f20192000c3e501ea3fac0008f990ade418e1bb80648c270dcc30944338a9a10ca830c42b08a93dc6233861b019a131423d834709361152756c33b019933a605a8f7099bb33a466e40f581ea3ab47f5505f86e61a8a82ec34301990d961f283649edb0cd41c44f0981923c225fdc33f17f534be0098ea299d3076c6704bbd977a3f7a230c46508c12c1e1ff8b069717215c1ff8b5695431284129904894a33b6c65c8ce893ff2e2c69746958d2a2a824cdc9ff1ce6266c00d8f6c9337))) (q (q (ReplayFast.packedGroup 6 0x203a485c88b133e242c4c58e1b13e5239e5b789df11ce291c8a08a9ea2a7371420e5151938210043f2514f929e10043e74bed86aa09ac5734aa1a1ca2a845f68136a29b1f141fe87c8a29710041ff89b8a293271420087e8a28f26ec1fe89d0a28b1f7c20089baa2873ecc17f4e3d897238f25b9caa316e623ac525914183f2312a67accf5083944fe8908a44a27b03047cd45978b2e3c22026c04d00a2052a89dcafd080220e289cc4010ee144de200881c862b0f541eb8314a26b153c7495133835e050a898c24f1e850c560d8819f00550c2e1858314a25f0dac09b51299aee1072892c2db1791447e04f83b902fa1072889c31d0839438616f9082a1b30ffc2008b08991310043e14229991208a2867c7cd0802252a70dcecb0c9a175c32185c505ce38bc70d8f7ea1530ff45af508780263c8a81bcfc5055d40568438f2320453d3e1c68e73805207fa6cac16f0651063e0c784929b070a8c15a4d65808a0f82151c269054603dc060828e95cf039457346bd894e1af26aac3a9211d34262038ed88f070ffc3c14ae781ba00aa56fc17b057e095c0ec4ad790860ff44144ac990122b061ff8a8e94230ff458b49ab81b600aa45dc0c10569206617a80a08ec7144c7a18bb904860b8429586550c9210142ae90a91de11d860bd8f1a8ebf2b04393c401103d1b1e3d68401116d16fe07f8d5487c716fc15bc2b70d8e0f8c76586430b8a1c9c3af82f1202e04443b08fa115911d7e56b87278fda1bac7d0881687c71b1c39383e3056e1d7c17088230a321dac5da85b11d221c544a1475f9436208c133876b15aa376c2dd85c5202e0444570471585a640da363c2b71a110f8e15b90fd1a123d3c76586430b8a0f8c80b88191b050fe62e28129202d0f8e4fb87ed18c21ce215bc8bb0e4e1b1c15b8a111d9619042dc86430a320b5c84181230caa24f4133829d0ec643841fc87670ebe1c5421183e317c90fe613385c50a323e840758acf1272108c7ef83f90c1d1d8e3b18fa115950ade50d89ab05c20b5c3b5817921c2250c56a826701da376c15b85bb01a63652363c8bb0e4e26d44d582e10d8d284617089ab84b244aa4d4d05521bd22ee739893d1e9e22ec40c874d1f42298249eca0b07fa283a45dca1b0ed6099c62880ed15a9206674186430c9a17142eb9031045e3dfa33ac1f90ce91c9e39385bf94322bdc56f89b30ed22b4c1788dcd0b7e4282393c8bb103224f4393826713520bc486c86430b8a405c57390149353146441189431daa03543b54727927a26d447f87d717a60354393493d92fa244428c826321ae3b5245dc819117626a449e89ab14224404573c4b31cf128464d5894321b22f2c32088c10b72093c895876b05c244924d5c9b5136226ac17088ff19da2204127912a935723fc4da90d919da424c7448643110226b425384ab0b8a26bc867863e927b0b5c57389ab127a0bc42b18bd3021a034c89749a99422285c4be8911143633b44499129049e269e170912a917720647a788bb21b2190c32085c50b72269c4d4851904ce447c16449a9a1b2190c2e289b511fe26a46768bd31fbe058c44080d317af043483b49a7a1b219042dc8f4f12fa24444fb85191aca08c42ad481997ae269c889881905e243f64118401158d206689885190a56195432185c5202e0fd487e8818a2631dac86c86410b72449280ac82102222b725ebcd09134f269c88990150a32038c16d852b0c8619042e285b917ae3de4086912f82f205125ebc76b17ae44968508ad4a02b269c88980e305b63d3c28c852b0c86171480b810d028a058c62c8a6f0caa0fd453149a7a22626c480a8bd7134d40567a789b51d9619342eb86430b8a264407182db13523dfc0b1824b028a2204086901521dd444e8898a1b225e44945ebc2e117ad44be50d8f4f224b4494507512d849e4014341512b8a9e05e40e651299d961904743851917ba392c50a512785823c1a892c655080e2832891c1f3083d448617882670a263a0c32186410b8a16e4818911f846e0a6a86cc52d1d9614644da49a9936a26cc5e68990934f26d44d986c793521b1c4d3508b898202827a7cf4f13223d3c84589f69ce726d44d9899112fa26a44d384071ce53d3e86c82e31e9e26d2882d105173144766228202a23716e4852511988022ae240ad0fd1029424e2109092a22f1bac200875ca22b429473d88b903f22b3a803c1650ae5205640c83fd102906ce182863f048607cc80341a185b20f8487a83d707aa06cc0d0802aa2271fb456bc4011415094612880a09037206c1ff8ad69eef2004727c40114bd39360a780fa9aef025404f817c99d733ac6bb820d1b09188613286209a2f0c4424b4d159a2e344668a8399072a344268ace4d0742345268bcd171cb60e7472741499eee0522888cee12045443e56283fd15bd440656e83fd1585363e1a78d1317c92af68808abc95c7363c1ac48bb94222b945718a65135622ec49e4beb81c62faa886ccb5127d4256284850d2129442e2b68f6b0295442604b8baea20f095c0504cf1814e022a007c00f19e119b6007866ca1bf003c86f50c9801e432278bc00f1e2d300e0078c029907003c6415085801e4212618c00f186104ee007813a84bb003c12e44bf801e12fa794c00f1e512fee0078bfa9fdf003c7f74ce9801e33a2619c00f18653b760078edc9763) (ReplayFast.packedGroup 6 0x1e044a685310c8216e41618bcb075609dc4ea87f914a71c2c44488d5214a22724eac5310c8216e46ac8e29133a275462847f985ba034c29886430b8a1fe44e489eb137e145c4f784b308511fe63fc816318b2311c52b485387fa2d923fcc14b028a3dac0868f95218e30dc3a24781929a14c432185b10c3219cc13d89dd09ea3d044df46b1877e39f2344c9071c2e2402340c5310c8616c430c84231b1e3d2233ed16b12690a8e23b867d054619f423a83e30d022664358867710a50a8e03a82a30d111ae606a883b101a42943fc42a38a62190475f82a28cfb01d423a83e30cfa2532344cc6b12991a0621185310c8618642d88e171e920d3c6898be522961f6233ecd5b0a56190c30c87cb1c2e199c3e242a3854603541ff87808ccf0ffc4a345eb929e249c4808e3f12a5113680180f904da2f021d2d0551ddd0a8e43086f50fc620ec6e6884684271dcc20086f480eb084c03a813b849e449c16081a705b21e7407283a52182199c77c80a51afa412203ac21320ea01d40d3879d08ea11dc1f1813b074a090c15143a597c2069c0f88f6b216a3c4209dc21300ea3c1c0d3879d2182199c0eb8087058e3204824853b22a504e6344882c80eb084c83a847508ee0b640ed83e315c643bc33e8213034e0b6423a907508ee076c79d8ae307c643bc226813b00ea06440f991570612273c29686410b72190c313861922ce2b5c1a886b9211a2e1203ac21305b2069c79d847520ea11dc0ed8ae3089a04ec14983db07c643bc1518681061207ac015820520923c4429b853b00ea021c6408fcf083a11ac202834d070204e45298e431c7a455209cc9cf061214b432085b90c8617ac09c84cf18c210041d281f706a219543584c61939e14b432085b90d721a6c5c24139827210a45c2c25d14fd2b8e1f185010a160a0c5c2834f0d0231842538471215e2e7c571809f1801280e0b881448547273c29583090c9a175c15188e722aa34a48908a0298c314c4321861918c2294c7a489991d122dd2630c9cf08521ae47a48b17227e26ea35ccb25144a44844df4681869e273c29686430c32459a33ec67d0d761ae41a88680970b143414183e0842711d41094a098a1a0f5c1ea8dc305210c268a2914914121004184899294131f6c3f187d906a24132184c4010e5226dc84b897e85470c24151830491cf204c2008a7e842711dc10942a3941215da109c21311ce09a429382bd038e0ac415a815b0545239e3b1821290a72a7c3c58f5f10a522d63d08ab5169a429452d421391ce084c708852b0c86171445a80d301c6268c2008a2722a21e0c1ff8e4711f22d3452d8b85020e099c0fc8b3d82520b3a45ac2c1116a2f024d1c7fb10ba1f943db8f2d10c9239e1098e110a5a190c30c88e71346415407190df07c20d3c7a48a5394a627aa4d1ce110a5a190c2e28b071346267c398898b13e62cb61738f5e94a72e148908a52934731848aa479d85b63b5a109c21304d2149c15e81c705620ad40ad876305470b4c151476384d2149c15e81c705620ad40ad82fa8d631e3c5518f5f10ad084e1f189cf0a56190c2e282130d620b4c160854f0ec61e7459689a31f6d2cb63fc84011449268e1788f790caa0fd43c08fa116591e7633b8fcd1a511ac64e7852b0c9a175c8ba916f139e14ac32685d72242280c7a5889c8427273c358821313de278c60b83511389084e160852b0c8216e41098a570f3a2d241338ddb05c22ee4686421385820b4c29586430b8a16a41098c1f03263ad445ac5071bb9084e2a78b3d0f1e23ac52580ed04ce07e462882cf05c22ee41938857048604bc10946b1939e14ac32685d722c622d44f78735111e268c60b8c1f04960d3c0c983050ae61ac4504c16503ed22d6295864d0bae19042dc88b522ee305c60f834f03261ac48bc875b141245cc5465179a28215cc3ff81650e9545de558864d0bae19042dc8f4b116945d676586430c4e19dc2558d291b5e26628b7c98922de222289fc9990cee44fa8b9c2671fa145c65738dc3052945be4ce824b1efd22d645a88a30e22429446d4f4b84960c146e88f4aa2db0b9c33b516b8a3214ac321862722d3108c817cd29045e40ba27bc0ed09ee376a6eac2c105a614341eb83d51ba9459e56b8f491baf1a2442383fd10591a261ff8401161519f635d86b90d12375c33e5165a282431c1718c5902521ec485086e49a8b024c17f8d44a04705e47d180c320453f462dc80ed1bb6275611e829e837327541fe89c0834b038c35883e103720692723cfa1165d2c1e3f2885d0f6e203c67f87fa95af2b5c2008b069c872ca42008864987310043fd4981833608122f0ce451c8636347208d0f0bc2391a48ac9150b6e193429785190a2a276a48aceed06962612481c2dd010630e20cdc01503363f4244bca2f112e326c4c04871929a24a448a887119fe240a8b1cb7313c545865ef828e84bb1de458290a51455037e4d18a8d141242843ad40d981be06b40ce80d881bf0b6c191829501be3bf206cc2db01b23bf41474175812602540ba82ff04b944e60fc89848de744e4379515f8fc210044de515d88f20ada114c22904493e4e2e285d71f2506960d28e809a7b31640928d3ca2b72c045948dcd161940968128774a2b329ec1fe8a94a2af455c41783fd1091455e20083ff16193186200877518c22ca28aaca7b0802)) (q (ReplayFast.packedGroup 6 0x69c3bd83e1034a0d3c7a48121061214841af8a470f160b8c27b430996722bec2548efe82431e1c59a90a5148500f605f82dd0366357c29586430b6200f425082530ef60b0c4a6834b032603be112822d0ad2401201ec0bf05ba048c0d98d5f0a5619042dc86490aba16b432185b106120b0c4a6834b1d86034c01e829907e20d7c1e780ed01de035c3b9879902420efc2b5858506f90f3e3208ebf0c8616c41f683cf1a26378c6c8811781f203ec064811687e32d1457f84b11dfd0c2632085b90c9216b40d989a901c6069c1f081a5069e0a6400d8b13166e3aec5b74299967e0c243c84109925224bc2908932820f1c743408786817f06cc08380bf05320422174c40113250a666af852b0c9217347da8401134a26dc4de852108f24542084c0bf03661f6c3f087e30fae109c85884b50fd102fe05f8107021206cc6af852b05320ba472781b31abe11e429586490b9a10048aa8a770a4229c2174c6490aba100423c82e907e222dc8798ac287e3190c20086410b7219242e685c522ca0ba4513852114390ba63b8816507e10a6605f81090366357c29586430b8a0a6440087ad19fe1fb205fc40b05d202fc534440b85d2207a1f8c64d0bae2c6c2b988c685330ba40d98d5f0532202c402842708150a66084810705d206cc6af852b07e211e429582990c910fc632185c50f6a33fc3fb42e98366357c29586411d7e16e41f882e9150e1d5471483ef86be13dc1f783ed09e632dc2a18ab085d306cc6af852b0c820ba405fc1b31abe14ac32685d70c86171420083ff017e28921f8cb3f0f222a94184d0a514990ba675f85b9101a1bd442c883b06be13dc1758860820f041c18482b6837b42644df4107821206cc0de82b705d20fc45608d5f0a56190c30c8e170e9e14ac32186191e920d3c70b84230b8a27e475b83cf07c2034c13388a714e207e459e810685d3357c29586430c8216e41f884010b8a459439d82e91ebd102e65b84b510250fc66af852b0c86157c15b852b0c8618641f886f11c2e1bb21f8c52b0c823afc2dc86430c320fc484c880887e3109c412835f01da42c41f783ed096a0fc4205860d0805157e30c881d109e385c4154299853215742e684a90a4236043d842998a56190c2e28b06837b06cc6af852b0c8618640de8a69154a23f454e41bd9abe14ac0de86430c320a646af852b0c823afc83e816507c629345228a3100360d7c0768107069e0fb406983cf07c10a663c88767115e1e220dec6430c32207c42c8851213220b2084c71f08f21e0c0d98d5f0a56190c30c83e3021206f414c86890802157c391872b21261cb22afcd5f1f7625fa14cc7bd0fc21f7c84987d2837b25343f1872f1f762622084c71f07c61e0c16181b31abe14ac32085b90d721f1c0848193183e245448c8955125a429438d41098a56190c2e281090ce61adc34087411a7a1d42084c52b0802094c325855f0c9217345298427153e06f40f8805f1ed6088c0f9892718961c4c0b28f5f0532042254fc45f06be251252bc4a1045a2f247b5824c94a724bc52b871c8f8f1f1c34088098de220dc40490a50fe91f1e3e387c10dce42943df46b98a5619042dc86430b6218644a68ae30ce6294c35c88ae8f071c7c3bdc4a1034e094c16c822d0a962f2417c813715423cca38fcb6505862a7c0d581b31abe14ac32485cd0ef61c7c8af8427178226c44cf87e513961cc465b82411ebd1c7e29586410b72190c2d88b850e3e2f94748878297cb20f440786f7214a1fea38fc9330f9e1c7c83e891e970b06ac29586410c9217345e08b85227613e43794bc1884e2e9c25490ed03e611741218223037a40125c2c92f0e3a295c3e6477b9abe14ac32485cd129a1dec4d787e313ca27ac39789c906be3ee44f784f50cc51dee33980d30ef6294c7e5834f170a2f043cc86b710b92f0632485ad1d761d7a5c2c7730d6e20b25b2ca9f035617ac37ec35506ae0f7c37e45eb85b23cec2f580e521e92b8e42887891d22253254fc1b308f5295e83e891a94a7216406a87908ef720ec06a877a93bf277c4ed89dd0a42271a4eaca9b153e148454148fda13229e2457d0990ee514962a58fe2874b145c29241a5874a41540d247f982ae3c2a383d07f092100061bb8000876f0edc7b846fd89e2320a35bc5191fc119f624e8e508bd713c484245218a421ada256c5310c8216e45e58a53115d0a8e37e8cff0e2506ce23b81b284ef406c07d41b388ea0f8c15185eb0cfa09dc0d989df138e145c4dd84290956278a0d9c07505460f8c2f5867d04ee14c43208519036612b43a884f9150512b638386410c92157432185c519fe12b427c8740895b2ce42568d808e0f1c1c3c088d0836714641f182770a6206cc3a88781150506ce63781930a320f8c13b85310c9a175c32085b90c86171416187f91faa0b8c0de81b28ff31d0451787818c8213e61318fd084ef14c432185b10c3219042118f4919ee385c340834f04ee344c27c8517136d19f62f583e3054614c432185b10ce609ec27a867d13be14c43218627205e278a33ec5310c863a6c33986191c2e25fa2f5c075054617ac499892d0cfa23f22f5c3e30bd601d429886410b72241c38d8955214a24622f5c5310c8618641518e1700ea17ac151c47500ea253429886410b720a8c54e8b3713ba1e2413182e91bb50a8e03a82a307c6) (ReplayFast.packedGroup 6 0x2bca27bc4f715dd13e629e8bd089ef2dfc47886b1163d117e65c852c8807205420184ad090a13c422f8ca707fe20ca278caf907fe2092256c3fd0802213441a8ca71089121686c882a88bf2c4455d8ca71611102e2058401204d102e3d783ff11890c2620584010611102e50f83ff0fdd100e28b8b3307fe40ca1f8cdad14410e1e20185d9070d0fbe28b8cd487db42dc85c81e2879f064c1d5422b80e201b41154397972a45821becde104762e8a184c3fd0fe50ba68a684010ccd06d627881b50bd62f3c78283571df90a8e88c8816853f0ff438b429981c2036c5d8421585d21f520decd29046619da0d9cf37026d03be12984a101dd069687988c28243452c3ee410789523cd41cb84d0817f26a42c9403d817e06cc6af852b0c9215742e6803d020e26444d689af056e04241618121110243cc23c89b0824306ac23c8bc11361041e01e81b31abe14ac32485cd034a04840de8107132a148423c899e820f06cc01e81a5024206f423c803d034a04840d98d5f0a5619242e6855d020e0b0c0de8215053214844854299910a43cc23c89ca842b109c6af81ab08f22f044e590b1096a27ca0decd5f0a56109c321855f0c32271c70b89b68243069401e80bf0366357c29586490aba16b44ce89c9024206f4444821508f227aa10acd81095e27ba0dec69f037a11e41a789eb1d7626fa090cd5f024214aa0d2c03d0366357c29586430c3206944f28d5f0a5619242ae847913ce26f477f84ab13d106f625181ab20d23f2c217842d01c226aa0d2c9e513b6385c4de4107817e06cc6af852b0c9217342d686430c4e18644d480e302120f841a78107181604847a489c713be39d43bd888713760e5c89c84848243190c30c81bd13b9041e4ed8f4913c900f605f81b31abe14ac3218627007a041c09081a5124a29a44528a670d02299423c8a6b19fa27da0d2c1b3017e00f408381211abe14ac10a81a5056e0a7c23c86490aba0a6214fc6410b72190c2e29141222a1c0a14cc89321e6285a0d2cd5f0a5619042dc86430b8a1d9c88a8a148243042415b4107807a02fc0d98d5f0a5619040908107034a0df414c829f08f2109c29586490b9a0d7c22f85210c823afc2dc8757047a13da14fc107084e357c65b8931084e357c295864119620f443408a8e8533190c31385c511520a7c54189fb08f233f454441a58a56190c30c89a901c604241f0834f1e922a6c5418427196e12d45514121853211e40d28121084e00f40d98d5f0a5619042dc86490b9a0a8c29090b1096a22d2151cd5f0a5619242ae86430b8a0a8c25484291b02230a151c8d719fe28ca14cc299034a0484213803d0366357c295855f0c8617142d8829f11a2255467f8896853f1a044384299834a0484213803d017e06cc6af852b0c86171430c89a901c604241f0834f1e920a6485884b516e50a664688cff145d04860d2803d017e06cc6af852b02420a6423c852b0c921574320829f054613e43c987091cfa0efc3b842a38c9215744b788751cfa0efc4a5429f8c9215744698b411cfa0efc57e42998a5619042dc86430b8a102c14c86810546429448d42998f0e13e44b541218c8216e432186191352038c08483e1069e3d2409041a5807a02fc0d98d5f0a5619042dc86430b8a0694161894d0ce612b40698299053e11e432085b90f122cdc8528a44853f19242ae847b1e0a0db414f835f061203b438587730d621e62184cd91079e03e407d90130a7a007c5d7429f91aa2d143588afe834b26a407182db07c20d3c14c81091b26006c08690c7148904260d781a4807b02fc0d98d5f0a5619042dc86490b9a0b7401e810914d2299c71c830905862494131829f07da1284129847914ca08fc2d343ed856e29ac0d58bc08613069c0d282b6821300f405f81b31abe14ac320810922ba0b7432685d70c92173432185c51abe0adc0d584a3034a321416182151782285a10ac93f0eca1e0456641098b723a1c0d98ae9159e1d9c07681090ef625345e38af282132bc46368af2807b02fc0d98d5f0a56190c30c8641007a041c184810908f20fb421383ef06be32dc10a84b50eb50fbe5418e1714e10fb66af852b0c820df61be892e821306cc6af852b017e00f40838309058619242e6810904c60fb461383ef0a420f4454a43ef87e22a221f6c1b31abe14ac32485cd017e00f40838309021219041bec75309f22a12184c6490b9a190c30c905501c6069c3bd81a1034a0d3c7a489d4820f357c29586411d7e16e43aa8e29150e0fbc552403d817e0b740d98d5f0a56190475f85b90c9215742e686430c3200f418482c306fa094c23c8107084e16142b4835f216212d439082159d7e16e407683ed09ee0f4410a45858c8616c41a5819314ad15a64aa8e171289041e23c810708f2357c29586410b72102c85287811235102e4ab868116690df61be81b31abe14ac32186190c9217342ae86410b723afc05f803d06120b0c6af840b084e157e25b90b088170fc471e8b4c87e3109c29586490aba1734254906b1782116c214819303560dcc60c8afa86fb06cc01e837d0f2638fc3cb437d86fa06cc6af852b0c86186432485cd0aba19042dc8ebf017e00f418482c30f0225bc4a58d5f0a56190c30c8e1705ba19042dc86490aba0efc26b8243024206ac25180ee86fb06cc01e8b411c7e2d0a184c9a901c6))))) (q (q (q (ReplayFast.packedGroup 6 0xa1c6e18713068e0ef4207803d05f216141b5872707490d1e04282f900160d0c1a381370a1e11ac294471381ba17c4143819d032602141f1900307be0f6c07285330622143c28885290dee002c1de87130aee102c8ab8da521991c4e17c8c570d3f07dc4cc871308021a7a389cc190a560d443208309219a048488d84f08def14cc38945f187c60f7c1ed80e501ba0a3477e847b0be21bda396c5f700151bde14685070a024474042803d20060be408f85850dee0ef4207836b0e5a0e9662b83a48e5b00f439346f7807a1614801800b0686122464887830bda37d22f8c0e504d611ec77e850b0a02141c04283e320060f7c1ed80dd05f202342f886f7016a07fc244872d0aee37c4205472d85f2315c43e8c5319ca040c7d583751ba51bde80d81ff0ded17c6042800b06860da424490c50e2a14ec2f8466199c601b40378c370aee3124330472b8d3e30f46208d1a8e4f07dc1ff8cda831f3da45ec818e8e43136c249471b9ec63c0238ac09304bd1bf612f903e8deb2cac20088668d7307fc35a46af9a2a1a86418869f87fe2c3a348c3af092d1a2637c84010eed17b62f68d1501da2c0a342c1e103a240dc0ec4667886e124c75384c88bd70e943cf4557844608b424e8fc88aab01cc0368d150d5d138e62a8d8c894b14cc72b448988da07c2237c26b039111a6299912b08de450c7ae43b78dfa316a09dc3b702760dd41bc8e66876f399466483771cc50e2e48480e886cf3d846db42d3a08e1a82160c15f2211021604282d3058205e45dc80e31ffe1b7c0a243279dea0642042c2c1010906fe0768ce48277332c1b98ccc810b0b4c042844d0d01021616980851b4202140df813a857711a40f841bfa0da14cc16983df0a9e35cc22682950576449c2ab8c97203206740f08fef064e3d543c0413b810a41b409d906108f60b4c759826b052a03947e986850cce140428685331ae612740df81ff0e5e0d342448470837f11342a781d7071605cc197413b835e1e2423d82d3033a06b43428667004e07840d781a70f0e1ae48738287037e1e42085ce9d185e1552042c2d3027602147e98eb3052a1a14283826b1ae6042c5f686910949042e0428eb30a0e35cc38a81f109c60d9c5dd813b010a3f4c169829501ca3acc38a81f102160d9c74e85071ae6138c2a7869f0a161404238838f083a002c18b817f0ec2394c68c83a11cbd0d9e0858715010a07c475985071ae6138c169854f02760a54072869f0a1a1a1413586670406142c1a684a5076e11d45f78dd70d120d9c68887550dea074c390852a82171c5404281f11d66141c6b984e302763f4c2f58f3100ea11d41f1810b0b091c5604282d31fa6153c0eb832f064e05cc17f436b8f3e1b3466242b596aa101c59d40858f261c5412c81ad02760b4c226808506d61a142738bc909b2067433382b506760cf46ef817308260eec05043818e56328215ac2b5035e0f8c3c982b508ee14a41c045ed99de20c451488cd161e07e40888d6087030b4c873828702761e4c6ef868504b2067438a81ad089a02141b584190cce2e3400542b585760f7c0d7879305a61c5409d854f05761e2c12c836b1792377c17080dd0c0e10640ce82030e3609a40c984d903a20ad4288872d0f8e34541c087270bda14ac321861919ee206a2f6caf715da17b457247c7958a2b1c3aa86548e5b1cb43e38d1502711f1e65982311e391ef668a8b228f271e4c09d80550f791c6e0e3871a8f7b0b4c1ef828f0d0a141c77e8d7306aa12923c9c2d30276153c873878b035e0b4c2a781e1065e0c9c1b584a506311e4600583e28f0b236447d477f8efe1e1420387a28f173b147c2478988f6074438d47878a9e106477447839a2a270a0dfce9d225e1c4a0bfc1bf02fd199e77e86668deb1bd42c2478183fe125429d8c33065d1a0e24e86828ee30adc3b44761934a2b1c5058e610eab2b1c55d840715711d465778acd080e2b621c5c38b01423d54838472f9d3a119c24b472d9d3a002a1c5d08b17320e2c05046f7879a0eb479480991a2d1bb637b86f91c5a1bb2395ce0506ee382235accdf09211ace74e84670aa9124e248849300e60c42350cf4d05291a4612c8477207d19fe35a86af0d421a4433f86a70d651c8632485cd08051c7e1b480a088ff341c68f847f1a451c7625285f68e370b4c134852705620bd413485271b051c4e2358b8d1d4e423a306c031005e33720dfc1bf0c191bf6657820d19391bd6160810a8d9b2d2c5b3840717111a06610806b01ca0a52226c54f0ec1042e2a782d30216079c0f690ff0529042e09d854f05a6093436683bd0dea3cc4316810b08ce11ac1ea8c65215e2e3435c84190d021134143832905c21c241d28d9709562d3c4fa86fd11f50e963bf87a3074a1c2e2558ce68e131e7c5a588f713e21bf60768cea8deb153c1268bc50bd7153c16985eb08320cbc0f0904f1d661434285826b0d0a45c4378cf3906991b362a7824d178a04ec2f5800b1d3a12942ab8ee308ea0f6c2808c2f223a37643448cc706f2394a35cc54f05a601b46ea83e101ca1a7e7738f1b010917ae22784a48017002c2f58db319851a2672f8e5b08fe3882340c0711baa4472333cae7051d192e28e8ca68c1b1b3457a45eb9ef60dcc65f459382be0bfa2c2c85f07fe2d8a2b4cbef0699024637e80908abf0f6c287417f82fe) (q (ReplayFast.packedGroup 6 0x3cbc28582fd1aee15a47b090c485fb130408f8c48852b0a141a3808501220be416d81c5086a00f4037806d011e025c82d868b02fa3122142c3df01ba03e41a380910a52021429f82db004e0a2c23c83e301ca0be416c85390a7a0a1401e905b07ba02341ed813b223a16642528294850b024429f802701ca037414285390a7a0e5c82b81ed00d613b404783db05f90e5e1a380910a52021429f82db004e11e41f180e501ba0a1417c8539074a0f6c1cb850f092601c418843dda0ae07b47b9806a872f136c617813a868f11dc01342958e1e1e343bb83510ce907160e283e1033a06b41cb418b8872062a0c8c03d11f600f45c38a5d156e33fc4fa408d97de3cc4894836e804f02340d7802708f50236013808505f202341a38027012214e4836847b1d920d5c1aa8efd05220f74746408d804e021404882d90a7e071407280dd0322023423d8bb108a90646013866708f5009e013847507c5009e01381e7010a02440c882d9011a009c145819d035e06b4007900f01220a2c0d6819d001e0d3c0d7819305b60214236408d807a026414a40278122064429e8085004e02341c9c0491d461694143d15300d5023601e905b05f20f7c148826d01f211ba013c091032214f40428027038a0394046806b1e9a0a1a0e2c6ad0521023601e905b05b20be416d80e5200602341de84a50389023601e808d0d5d009e0488085032200f482d82d905f20b6c0398e9d004e0e4c21aca0907c10e4e8058f3d007a416c17c80e520ae01ac5f98435015a430c384402782760ef41d381c5094a03e40138392894b106462b41c58bd61e6a0c8c475012214fc36882d9032228241f081c5033a12948078fee894b10c46148494838b02440c8853f0da228241f0808507c610c417c82d905b614e4148850104d609b486280f91e5e3d8c74e80491f620aec12187151d3e2e5461b857718921bb20c8c0910a7e14e416c8285010a039425282f9032207143128e40838b024404282db07490646048853f0516039429c82d9050a12940e28431032202141f182db15ae400c1a8868107b607cc17c8c4508d61b3c80683730dae233453e8da5164d1b5e8668c4b181a1fbc0b2873a8d9f1f644e187291ebe264a340d05b0bde3a1432085b90c16452412e88e68c17182c17882eb13f1182e4bf82e71325129621886d11d021184243c1ff09210a3e8528b0284bf0e5c1f0425186b210dc35c418b8622121c038849281b3025435a825f031607c2048c09101b2420c34081af034e12940d6808504a20be401e905b01c643a4147860b2216098408684e30e921e6c3d1870f1a3a1e52128c47701b105c63628dc520de28b206cc17101b2130c042803d05f2094206cc09101b236a2143d05722a5036604881710a163b2406c8017050e1a063ce80908ceb38946f9820d1a3506fe4d08759116606fc5454287850e069c2f8c26d02921b843054171812205c46d444c78f361d243c687a30cea1c3a260ccbd1b9e36346938d0e82e302440b8905501b10a5626386ce82e3024434084750a16140404886d71e0e0a5482181711f660244783826d002e17c20b8c26d002e008c26081711406052c370cf2301263b8236bc0e301211b3e03882f90dba1a6435486e30dc2416c5f3469f89fe13f41a64681867643a2333c1af20c1122e04a84c8890f130c24584870ccd198621b8f008be33b8430545ef8bde3b021a4cf53069117be84082f11d9a27ea2f6cccf1cd20ddc7354077965601dc43345e18e021c4489086fe894b182407c43978a123b2474042fd862212f474642d393e203b45a5428d964e2c0c4e188cd165629f412585ee812302443408095010a0bf47b584a5015a0a345f081a70a1a14042ab428d81220b4c0f3828c85a7024434080af05a60e5c244cdc50d890e5e048909101221a0428680af010a3dac280808f00d23bf42858093072e402c05682d3050e025417e84a5203e024c04a83df05fa12241a1840d083a14ec36b8495007a416c72290c30e56218a244c3df05fa37141d28df10bc10e9618490cd05c60482048c091010a025c047817d013210341d286cf0a7633d21d2c0850122023c01083a5035e11d423c86fc874b02440118099010a0be404b808f02fa198475783df07c60e941b4c3cd00150d1e261803d04a3416c6ec8e4882c32e7480d8ce90aad02461a38f0717c2141c042877b01220f7c1f1847b02c235dc20c841b1f7a021c24e803d1e7e1aba0b0c0850ef63c1c801809105f2058401e905b18ae1e6c3c687a30f3e108c2558bd50eed05860d38f0720060f7c5f0826b15ce09b4283808505f2127408f85410bee1044005816109120da41284569807a37d21a3c085068e0a5414790e7032606bc136834f08db03e417c846d20b611be2718df488db273c60c8ad6868f021417c80dd01ca0f6c1ef9003068e35dc20c8fed1dce106c252846d007a3bd482d85691dca06bc23a8e9f051a11bc0f84569807a0f8c09d8e9d0f0637d42f687bc88db021417c8d77094a15041888bdb09363a7c1f1846d03260674143850f0a2214a437b813b0d3e15da236c3e303e211ec236800a868f0d1c1d2c085210600f417c900320b6315c344434787be0f6c07280dd068e06bc830847517621154146853b1dfa0dae1b5841d071e15a21b5cf310de10d1e80183df07b6037404283e30be2) (ReplayFast.packedGroup 6 0x2140b0412980ba021401e853309324494473808500ba1dec02e8085007a14cc24c9125042a021402e803d0a661264892826b0c8a405c094909d100d04a6042802700ba00f4299849904d64494322901705f204a4096812f21060a2469a8e3b19b909ae89290ca83ef07e41228974836b1fbc4fc8f5f0e7504265b88b1516da2ddc20a8b5481bf3d94292405d810a01740d780df007a04245c1879f156627c45c4851f14b211d46ec8c2d1b96196432f81650b8a175c4318f2d05b643ac47b410980ba042404280df007a1bd404282f9004e037c01e905b036a130c6ec81f703d6092471b41f7807a2684536851f050506d623a805c82c329f4200881081bf0174042847501be05845be879f156627c45c48a590a3606d40b28284836b3d6c6e585d1094e17146548fe482c3037c042805d08ea357c29686430c9a17142eb816114b62ad44f982e321a90586042802700ba11d46af852d0c86171406f82f90cce10ac24d816103d606d41358e89094e3f940f9810904d62f341368e7b0e623d7c3f241b58a5a19042dc8aa7133e281473c82f104ce0a6c22c82351c69037e04282f900ba11d4333802703b607ac1a781f720b606d457b8a5d17021e8c55b89f504ce148c14788fb01be07cc16485c70b8a16f42f485d1053a0c1c081837f077e2caa0dac085004e07dc82d82f900ba11d433381db03d60a3408483df036a0a04147c24b060a37f42ea855d047e3602140c8ef0f7212bc140428da0b629b455484af0cde19742ae8eff14f907de02e8109051e0a34042805d08ea357c296864d0bae199c1ef81b503ed0a3e146808500ba11d43338109051d0a4e8338e88851f357c296864d0bae190474386490aba0f7c0da828f049636047bf8dd1095e261a147c87d0bc219bc7af87b4851b021402e810921990a1608488628507339c1df8a7c85030a0c399828111190a0e1758c6d068219740b2855d1b021c3a140c1651b4509b63a381650ff507de136887d0aee401c0fb426d860a0c1c125871102ca1eea135c2e705d6262a0dfcb6707fa2c9a0d3c03d155e26844598f2d140d063e3fe84011451017602e847a82c32f6430e848e81bf1274824405d804e07bc0b0818f01be069c16d81bf052614041408027010a00f482d826d0a1609841f18e7f069e076c0a4808300ba11c42538fb30506104c0a2810d04d62ddc5c48b871656108c5ea426b939a151c32c865d0b8a15741428eff04d62962142ca291dee29f2141c03d20b60be46008145083217b4366828316ee2e1c5b5838316550a0e4e68547056a339c32c83bf0c323d24591428181be063c0d382db037e0a4c283849d1f7a09b4285850104c21434042802707c60be40f581db209207cc27c846f0bee104423680f9021a129c140905b0bda1b3414182fd16560efc6ce4283939a151c6738659077e17141688a288503273c29786430c82171474385b9050217bc14182cf145610a452d42838c1634e4214839305e228f2140ce8b05a228d43a58ddb131d09ae165901709ea27c44f08bd5138506fe07180de831f058406f82db004e0794071829304da063a0b0c0bf01bd04ee6df8b5481bf009c04281eb03ca076c14182f901be416c196816102760d3c1ec81bf094e11847d98bf304d62e540be820517363c4462485850ffa215462e87b8837f04ec17c905b065a0f641a7905b07c6403c3128c9701f2047c14a81bf05b23cbc101839719ca102a0dfd05b05f20a4c280850b08e20d6c5cf805d1aee013c2ab8c4921b60a3209dc2f920b60cb41f183e121ea0f5c29e80f90b0a06fc233813b086a0ef417e89cd08d506fe28484ff212a11c41da8d77075210720b0c085004e079414182f901be416c19683e303b607ac23183d9201e189464b80f9090e129c230846508ce098414081bf093a3ef4824841103e60a140b086cd0bd90a1682d86f5139a151c6738659077e17141648a28837f416c17c8f2f203e06fc14282fd05a627342a38ce70cb60efc2de8a2913860a3c3bb448787b210c42378501052614fc16c848688df10c4236847088c710c41f090f509fe0f541eb853f01f2441425380cd027610d41de82fd05a6273467340df810a0e9406f43939f4a265a06fc027010a0794141846307b20214298864d0bae0e4c013900f01f2021401e843103ca076c0f582930a0211b474580df093a0d1c82440df8a6219042dc80df0c9a175c01e853305f2407c18282850c52092c721446d886214cc2338e9d1eda4412231c5310c9a175c87a839385b20e4a141c02703ca0214141828907be400c17c83e308da00f482d832d08c604ec1de843505fa0b4c4e6870b0b0911ae17e870b05a5118e231846b1f9d11b61f182f920060f6c1ef8533086211847e7846b08da416c09d85f7093a10d482d839688db11b481c834783e60d1a236c5310c9a175c1d2839285a70b4c3cf44359b3231d41ba8d9a87bb1f9c20089c2872f102c6fa812122ae43340768da5077e13c217ecb4f05fa1e8a1c9c40b22ae355c866434782420c2462590cc85fb03b44fa42958f361e7c3c687a30e661dfc6b6418f85b6063c2f842859af608dc6c3418f809e0522048cbd9031e00a43304027852a0d3c1428347004e021404882f905b20b6c29c853d0a7e11e464b8625201e266c504852905220e4c17e429197f60a4217ec0f909c6))) (q (q (ReplayFast.packedGroup 6 0x11e470a84790a3214ac06f86411d7e19242e6902522b60ff45b08b2f15ba11d46538b5a833b11d44b84191955629fc5378ebb1519063e4fc89f713f63aec50041719246246c636890e82c341a414c8fca828702b4116412992860efc4a940eb81d604a423c8139849e11d42518eb10a663e3c26181b2825311e400781290272253c4e0882f0d6e1dd209cc1291c2214ac32185c501be10044d1412988ea04a2087cc630c823a1c0a1813909e2043c4198e0f104d043e1ff810e8287318c324855d07fa2054200884720ca2132094c0df025104b62548d5d07de134c4a288c3136e082463741299abe044640a8111027212146b184f0822310041fe8429108a12a442340dfa0c211e423a849b085614cc06f80d8821f26e44a386b70ed904267c3859481d700f48308355068e1942072c7fb0802289a06fc6b9031a1ad206ec8770f6e222c748870c81b30f64746409d83fa19f2048c8cf14fe2c7c8798b24804f022c7b28026811b29cc69c8a7080ef225420087a880bb10c4882402799e20c4c276400f80ba02143b180eb001e2fac0134075839e084c0354053811e01aa007c08500ea014c03b81af001e03ac013907501ca0a040ce8e8101ba370c0c98269013a02442a583df011a07447c1408d811a13f40b8869e8123042412f86190c6237640884077810a01d4075802720ea014c140800f01ca024423c809d025237d40a1853f0c06037c035810f038604b479c84db083201da04ec109102a0d443504077813a102c18490cd00ee19d41548fab076d01de06c82e700ee11fa096c53f01be14f40968160821f003c1ed80eb004e050c029853d01ba09a483a80851f0613f41938ae7021e05c61b58d771e7d04a61ef800e81b32e1c55782e714a90246075800f00a611ec01381430a7e039406e807520ea0a045d8826c801f03ac013805317863b3c048807520ea0a040d781ad033a14e4134800f02520d3c2888ad7102a064c12f86170b4607a40f080d9193e12b458e412da23e132a084c1d7021102460758027178606bc23d40538a66063c029849903ee03ac013907500a6063c072808501ba04b41888269034e1c6c0b88191102a0774075802720ea1264048800a83af1a545bb417183ae07fc1288170834f126401481c3034e136c26e81f104a33d34244806a80a703ac013907500a611ea0e2c1c30d71063e075802720ea014c7678bc30a7e06740d681c5031e0942141c509086e3df2140c6dd0d161aa434c86c30d4e1b52136c3df08a909ae350840121b5097e2228c1508422de212dc5e71edd07a658183fd166103665bc8b47193e3e2203ac07520ea017203ac07508ea01d40d7805d057a0364899853f04b610bc22a8479178609a4191842d01ca03740f4425b80ea06bc02e82bd07be2f0a0f4cae703d23a9c047867f00d60da206cc07500ba014e0d782bd178644cc333842b00a611e4825853f010a0d545738367012a01ac06c40338066418a097cd411a7d01d603a8477025d084e31582b081bf096c06f412f810a03ac02e812f03a614ac32485cd0c8618647ff8ad70806084c3af826b04be29e2135c4012132216212fcb2515fe20b484b8a24825f04bc0ce81ad00ea1264299818f04be07de1458bc8831f0d648078f630cc104be02e80eb178601d424c8269010a039406e812d0622063c0c881d7005204ba0ebd05703fe05c20c8c4990af61c820c7c05d01d62f0c06e80e5010a04b418881430a7a01d424c818f0052070c0d384dd032207c20d3c48f071a027c17d8f50831f01740758bc301ba0394042812d0622050c29e807504d20c8c0158f0103fe0cf41a1818f02e206467518286831f07740bbc00b102905c624c8f8303e213f426e849082c314f40eb84ec825f422426d848e825b025c8298ec901ee0aca03ac05d04d203ac23d8527038e01d4299843119a104a6504800f205a3af414841118816455c6c090cc821f0f7c046834c81d70af402e40bf84ce0b8c628405d80ba11e404280bf00ba416c01e84990a6644941d240bf810a01743bd812d00ba152c04280bf14ba2ddc47d86f5220606445c38b2b0b9217746de8b6a817f04b405f89c307fa275a05fc05d004e021417c810f0222048c097812902c203ac0b1805d05b6038c05f814b201e37dc0b840eb84ce147c18385c319f6174c1fa85bd21420a74075860e82c304b451483fd147d04462bf9124821f04b41ee812f025204b402e810f031e044442f81f70f7104460b283070b86174c08885bd21422cc2087c499031e437428f8165060e170c67d85d10ba6173c08781110c3217142de8e87206242840f98409083e18445aa84411d6e0cdc1e9412f825a0174399851f025e0b6c841879b0972131a097c689025b01742a58085007a14cc872805d010a00f424c8533224a04a423b812d025e1cd44f487e902ee3b6a097c161025e069c83d87bb10b63b6c65a86431f2619320d3d07b10ad04be37d812f0f2d05863a5907b0ffd04b602e8085007a126429991250242021402e8129007a1264299912508ee4484096412f9db6190c1fc8c0c825b04b439187d302ca2f32096c12d025e30340b287f71db6190c30c87ef21320f8a097d07b0fe904b637484010e7504a602e80850ef601740948533093244940964129810a04a44d08a07156e1d640d385c70b7a4284545412d8252) (ReplayFast.packedGroup 6 0x14b432186410c3216c475f822d04260ada116c70511063a443d7421388023d0421486e50f4e1ec427984f501da313c2a183ea8413223c3dd86b70e21073e00782e881bb003c06e8e4b039e384429586430c3216c41048f49034e1dd44e08e91105d08263cc885d1d2227aa0e7c00f229d0376708914f176a16c422180dc834f0d4415b418f9d96190c205844305d103be839836d07220eea075c477013a069c15c82d501de08242538d5f05aa0964295818f05c203aa0c7c6430b8a16c430c864903e612840078e89031e073c2d3863f1d422f22075cd31094209647f8817302f612fc5f880ea84130b5425082590cd6153c20c832b1e6e0c2a0fbc54f2225075629d82c0832318640c841a7813a003c56b8d5f0a56190c30c81a70323064422181d483d3189413941d591e2230484c88ce839f003c0c8c19112e1069e2058ad719da0ba20c8c00f12a642644a1418f8f1e215c4b68e9113c5058620c84ec822312ac240408b862638ec096808a820f10043e840d98f4a1004437409d88ea0232048c00b0aa9023606c818f08f2027404884a305ba041c0b0834f03a614b432186490c82189c2d685cd0aba3a1c75f8191011a069c0ea8110834f2d245798b7b1d762c92046c09d03a614b432485cd0c823a1c75f819103a614b43208e870c92157406c82dd094602740d38d4d1a5212ac121822503e62e9c3a88eff011a08b457e41a78a5a190475f86490aba073a0c8c1d30322384c0d381e907fa2b745ad8ca7165d07a65a28b611a122ab2083c02100da322a048c0d9031e11e404e8123001e074c29686430c92189c2e6855d03d202440e9852d0c823afc324855d0b9a190c31381cf0d3612ac083820920ca1d42083c107084e0d7422d8339035f0fcc1c34091835e02440eac1072151073e56d81cf1dfe0ff40ea41e99c2a06441fe8add165e2d6c6538b6083232c045948b211586329c58d418fa0c20d3c29980d9013a003c23c81d30a5a190c32485c50b5a0644878867d03e60f7c20d9077021a063c5d481f7059a07a20c7c1d30a5a19242d68e710a5a19242d6818f0c823afc32185c5034e084c1fe8a0f147212bc21442139446287c12884071491069e5198a4f142e3b4451e419188f241841a7809d001e09b40b181d30a5a19342eb86411d0e19242ae85ad0322097c0c78c43034e15cc10988928323064427b8e150ae6236c4678ebb1181097e855915904be0824257808c84bf0ff45318a811d762a42109c89b031e097c2678eff042509b62158479093609b4140c0250d7109b606c842b08f2418424d83df06ce025404f8b8f1cd9063e0c78a0483d307a44bc41f7925207dc492425f84be135c608818f0496226a12fca33149e39d450b4111960a2c7c2908ac681b3074c06c811084a3251485b8a1c845b288c6848b08839f2c645858ed115fd036683081d308f214b432485ad069e003c0e780d903ae07a42008a2b1f761de20f4c953128625c475d895c83af25e43d08fbb14b506460c88ab4839f41840e9809d08f214b432685d70c823a1c32185c50b620d3c00781cf03ae07a411682511416397455f42518a5a19047438401226e39743f6422d942e0fb441041e99282244472e893e83af1d3449289f71f7620020e7c1d70a5a19342eb86411d0e19242e685ad0c8617142d881cf03d208b41288a2312960fb4415425186be397433189130fde1cec27a8fb8845b289c4a783ed105d07a64fc81f721761d3a0e7c1d70a5a19242d686430b8a07a411684010fee073c3e6422d9d7608b461c81cf84ca073a116c91f20be1f3a0f4c1f703d23aec0c787531f76202a0f4c80f0eae3eec50241d78a5a190474386490aba08b40eb8f77141a397456641d783d2075c1df8401182220e2116ca33107a25647dd877c8427232c72e88948413231c511894b1c3629da0fbc933124e3aec49741e995122a146958a7083af2bf472e8a1c839f3a941738292838b142414c83e08273253443d8cfd124503ae16a854f065604dc0b9817b0039031600980e102910276062847901d6027409c82bf04ae2ee40dcc1b305ea3c0c06fd08701bd06ce0bc82d72029031623a80c4825b153c8a940eb88ea0314075809c818b03140e9811188f204448ab40eb857e3d0a06fc17920464442062c0c50139036642d88651046210441983bf06be31a2062c2bf093611d423c90610a9e14cc2a08eb1085607141b386b9018a027c012830d1ea1031615f81c506ce07c404a8058813b04b404e80eb08f200f40bc854f05ae06e406c83fd018903664df8363138903164e9836313b10276299849b01d641841ab83550856412c06f82dd1d2a0274015841b08ea031406c41ad932624044bf8c1b138905c64a986b1128504b623c812d094605c401e8f8f1d6204dc8a1824f1e6d05c609684a301d60b7423c853320c210ac383913521e207cc0b8847506ce027c33980d3083641dc60080d882e3128c28c852b0c9a175c3208e870c86171400781ad08ea05c464289351ffa24ba0d6c9331896247a0d3ca3d07fa289a096c1ad0a32037c0d3852b0c9215743218627001e06bc0d98ac7025a11d458f41b38c921574321862707fa041c23a8b5e835f214c59241ad81be03ac0d3803d05ae05e42a783630a3214ac3208ebf15b606b458587731b9a2bfa0d6c3fd085212bc23a8b58834f)) (q (ReplayFast.packedGroup 6 0xc5c04585270386071c17a817b03e202dc1448205035205e414b841308323a0406e8ca304e20a2c23980ef1c46388470e8cad1c3e00046c240ef846e08bc6fd40dd9f8a181c8078182816f0afc17a81bb2042004c02881d08117009c06e808b03da022c15f82f5053a11ec16880af0911022e17a82bf02c2153c5f1829d1e8611ec16883cb011602da06ec02705ea0afc0bd80dd01de08367a6806b0092004c0e8c0f706420f82077c02705ea05ec05082bf062e037418781f108f60f240bc854f08262f245ed909b09b205940e8832101de0f820e8c6090c0d0376013830f062e05e42a7841308f62f6c84d8e3b1dea0742013c54f057e009c0ec8259041a149c0e380dd12c639bc20e901b01ed083615f816103b1009e15f81730826009c29381c70b2e258a013c02702c3096423d402782e6153c15f8ba5177241c423d81611dea009c0e882af21ee0ac20e8c2bf03a201dc171822f1bde38cc685820d0f090b8e7118ded0f090b7e03580591ac90b6e1da841c85a7128c0d58c71225a3e4475841d783ae2192168c0a107920e2c36242cf83ce1152140c28101cd0b36299849b22690b2e21586b48523149c14842c199ba35041078d48857b10c484580a10d2211c215ad073215d0ac61578ed3217e03da146c7b901aa1c3a0b0c49904b20a342a78adf03b212fc0b042a99e123af407b429d8a7614fc197412d82f604b214dc2d705ea36520dcc54f1772428c0dc42998a1214346684295918206544a1429380a206ea148cca301823e0a147c51318f5069e29981a6818b14cc87d408381060312146c1731fed0a2e38f90c8851312746a7908b00b90a1e03890d08387009413781c31f050a162d885c504bd06be19a81ae821f003c087426d8be63782133c2ff0651097e0f18db11fbd043e087824f04bd043e10a8c4d0a9e043c12f82570366037c0ac8bae81bf06cc06f8ee084bf0854087912b0b2608b6626854f175e0bfa087c21504b20b5c6d0854d2256043c8538f371eaa11dc265410f845a273c087422d842a096489582e10a9a3a2432a84a7080a3cdc77884e11d25088e21090b0842b003c06c82e882cb189480040d9879e01de00780d9013a2e2c06c809d02ca01dc53a894910523b2c10a83f082cb036404e8b8b02ca027406c8401106e145c29686411d0e20dc3fa8d0910850856321864d0b6217142eb83ec833707cc111416580ee027456480d9801e03640b28953106628ac132819b0413145c582419b9daa03543bc416581b201dc0b28ecb0c9a175c32185c50b621904289819b07fe085410483ed143d066e41687c5206a1fba0b2c07701b2066c10a8ecb0c9a175c32185c50b6208241f6873b02ca0bb45e64215924e27e45e980d50e9d066e76586411d0e190c30c851300ee200c3e2819b093a1fbc10a8f190881066e0cd87c48413244c596871681b3003c06c410781aa3a6a06cc2e901b2041c2008309041208b460b85170a262102116c861036b306c173823b1d11041e03b80d90802239c40685130412305a06cc2e9036a036410481068447129c81c41a788623b72083c1072126100424e81a70a62190c32086191d0e1104277821510b6149c0e3847700ba390c253842921f9085660d82e7224508261a88814820f100424e81a70ffe3b2c324855d020e006c3fb8527038e11dc3f6805d04261fea083c3510fd9036606c8bcb081503660da807705be0824083851308020b9c06c8d6721061f3a104c4010f7d06d603b81a7036a082424e84010f82424c4058527038e239c765864908ee3ddc02e855d22aa084e2538efe841310043f541b580ee10043e08bcb0f5506b60f98ea4834f06d40d3800f039e06b403b8212835b01dc1d5803d0a263b2c10486430c82193424e86190b8a3a1c2dc822d0bae182c22084f5083e07cc16481ad04be27e20d3c223001e069c28985192291069e200807705d200f4218809d0a5a190c32086190b72069c22084f51daa08548a4881310821bec85287fe842b0eac0cb8bcb013a0adc29686410b7219242ae840100ee08548668bc705d616fc6064215880201dc01e9151042a1e9c77f849d094e12443e981f31835097e1318dd104a308c475c422d8b620d3c21f8fd71a261624131897e8447027423d42099d96190c2d88ced045906d603b800f036a0824109c953138a29fc4198a2b0a32098c1718c0d0ac6049476a4209813a0adc23b83510036100442d41b59d9619042dc807705f2144c00782c30412182c10982531c5606d4367826704620a6a109c07721c200f2104cecb0c86186404e840108ee0adc84c88390fc21bcc7d087f683372f2c3d7418f8842340a0a8c3bf1e8203ae29381c7094e3b7c1bd407780ee027456b40dd857e071c4b18e6f1f3501de03b80dd013a03ac0a8818f1796233c20087ba831f03747e9818e832312bc858415181ba3f4c17440eb857e0b54127844d01d641140f840eb849e0a840358683044600541024077813a2b5c0a880dd1fa611dc07581d300ee06445da407799da1b1c0cd88c7212601da0cdcecb0c861864676840121321ed20a8c0dd1fa603ac0c7895d0a2e043e29584770322190a075c259057e153c2508d3105720b545d28615089a066c17a8151040a12fc1e4866a81bb027456b80eb013a03740e782091c960374007810e841302745e589cf0412) (ReplayFast.packedGroup 6 0x37a40c2866485070e845c8833d1c05059e00c80af1c1202541e083c7073213340b38e06843702bc7048019043617f41d183c08437017c0b180190126086a09cc3df1c0503d60578e090032383411a8dfb016202b46e08ca10272381c19c8399078217f42fd80f5177e0a0a09cce0d046a37ec0568ca10162370400c80af1c12024c09c83c70bfa086e7ac830f203904e60578e0900320254258813904033d8470140f58032024c2f18f5906ca407417d8d788067033c70280a71bf603d40598e07014632840578e09003208040198e02840300d46f24033814e37ec17a804f1c0e028c65080af1c12080401981b98436114c0dc4033994200cc6f44201815e382400c85650ade3c3c2d08bf9078e115c266848a82cf2e441008465069103d60538dfb012a08d41178e0d1bf2123421240cf9c160bf40578e090032024c0b385fd0bf63d645df8f47019e37ec05380b1015a34046e08ca1073216d480e8d4321ee41e2067c0af1c1208cc11a8e0101ea340406782e31c05033e067863b07f6048c3fc8db485c702545cf40f58146328470680af1c123ab407a8e0282cf00640578e0907820e641ca8d011c06029c6fd82351d5a383205acca1005e02bc704903d003300640578e09012a02d475684671c060b8c5ec80ad0146381c6888dfb1a02059c2b885d919c211f426540b58032025470680b5173e380a05ac0af1c120de465080ad05e500660578e090702381405683731bf6380c00c80b3846a383200cc0ad1bf6028c68080af1c1202ac6e08019016a15e42d083c5099a02ca05ac0af1c120e6405a8e0685eb08bc6fc40198092059c1cc8e07067a006417c41678c8e079c6f440b38166059c703401986b200642298de882cf02b46fd80b5867a08bc5c88df88167028c68080ad1bf602bc704809517fe0e6419c81e71bd2191c2b885d9045e0e246fc847d098a42d41ec8460815f02a40578d0119420c442ca831105ea383405780b31b8202a468080950aca176405a83171a860c341ef8e0309b6119c0668bd9098a0cc4703847d073a0e2205ac167016a381a0b3c0a91a0202cc6e082f51c1a0c4418b8d4320ba0c4a05ac0b31b8202a46808311062e350c2b58587012602d40b381098246049c5ef8db4816b02d46fd8311015e32840548d01048a0e7c08443178ad6161c09881688627381418880930aca103c705800921ee35e2188c0af194202cc6e08093061f41e417dc10505f50c361ef8f1e861741e4082913d1a850c1e7758d7885fb3a7470342fba1ee350a17cc3df1a850bd605a82f3846a37ea171cca11c120e041bc861b1c05089e6e08ca120f204141138d42859307e425582c90906172c277865f17b90b6e32c8163050903466bb866d09d603420d0c0e303410b4e15f8be285a32d741fe8b1c859714742558d2085831b6c4a142bb801e2532159c335073a301c6dc807a825f0b0409742b1802a40a2151cd71020a34b2141c4b70711025e825800f0a660142037c00f0a66014404b800f0022007c0118c4d2096039c03782a30506193c1ac83f685470b543004283812e31348258011001e007c073806f004206ec151807300e2125c008801f01ce412c14142a381320afc2648053057501be036806f057e003c1278f0d13fe1a1c33d86790d1a33b4345428999d2140a04bc2bf001e14cc028801f012e03dc15989631d9104460888288853b0a2c6374111853a2b2c23c82a315a22b545698111159a12bc74482e11b120ac45308c13048644aa158c2b115a90af60d5809c85630ac4506429d95aa283414e82b1836a2b4a14eca0d04ca044421e8ad51b122b345308ad307c614b47178ced0c86064c45c82bf0b8a0b5414c8ad1194a410415c4299895e0bcc7444289801e24e2088cad505122b4408884a715a634cc1198e8885130a6423a8ad51596044425384bd159e2b4c28982891d1214b40c986430c4e369c0f982b914c20b9c50642999172003c49c847515962b546768ad282232b4c0078939022222e423a8bcb15950a2e0c9809c8223044424e847515a6044415b8527038e0172088cad302220a2423a8aca85132b3c211866915a904465698acf03260274565842315aa144c76586430c92305c313855d08ee2b440888ab880a7004402942818bae16dc2e583ec841b14b4765851515dd06de7d48924834706dc0d1802a83c302ec07841d78c1a018a0e9c15b21ed0746087803c8373061400781ba835b13d40d6841e830733cc31c417b825a371c0674139874217e4309412d872a3c4a004cf211e1e0f9400486d281df423c6aa82da81bb34ec64981011add02de15a836c811b41cc0738ef3117501460008479057e0004169805108ea02340e982bf032606c40f0844b08a2114c7a181830502034c342852b05c2190c2d8862704fe253436581d7027225c2045c49b0595014615f800105a606e4135402789fe0a62000c051004e0afc0458001038e0bd405b832105be02bc09640b78a9e03dc009806b015e454a028c027057e022c29381c30a9e00045f181ff08ee071c17a805104ae0c3488382bd016e3f6c06e871d083903761dc8552816f009c17a80f7019643dc85f4051857e153c5f185270386071c1978f4303e2064c0dd84d50026014407b8fdd186e27fc37c86e90df638bc37340018116071c01382f5057e05ec10682bf004e)))) (q (q (q (ReplayFast.packedGroup 6 0x3f9c6804087805e438c6a1407f82c600bc6a1800300fe328401880870b3e3d640318e971e3d021e0178d431b6a0494040c00302d101fe6da802f003201fc680804301123be201cc005005e350c0018019026205a42cf8f291e4a055401c407f805e350c01b8003025610646e08cab0cae16741038bb3063e07d48448e731bf1019600c80711212382c0178d4300063c5c1d68dc1180636d409283fb02d240447f440399af202ec3694035805e350c001815302b237046da812502d100ce7e1863d025900be09c80191f7e32840328d01005e00e47048419081e370470580351c0e01fc6da80c30066047a03fc127056500d674e8034807300647df80391941019600c8033058d00d600c8fbf194200d47048039027100d609c84191b82103c70580191f7e3284702800306ea00d403185650ad600242c38d7902da074c70082ed0ed500e6019800300723f0c31e8f128067000c00c81230066340409e8dc107be380c0328e0902d2167c7ac8fc31f7e3282032c3df1c0600cc680813d1b820504091800300322ffc82b8ca1006a05a42cf8f5900c63c7c2738c2a806700cc09c405580063c840e08f8102260bbc14b82f71c0100ee1798e0c806700647df803b069e048c0018ca113da382420c8dc102d2195c2cf8f59203a3c7c31b80331bf5011600c8235046638344848e00807300641d082c71a0100ce103820b041e37e46148de8803b003c02880fa800b10646e040038066370400184191c11000e00c800300663704002801d02f900160018005054200cc01c8dc0803b000c00280331b8238ec5ff801900663704002800302e6007410e8221008900e60a78d79000a32840808038805b2ffc0168319063a033c700402d809e00645c78be90059011617a8dfa800700140198dc1027e00645ff841b0a82000c701804f17d23c8c016cdfb043a0bd2001c0050066370409a8db5027a350c0228ca1020235e40a78031005a0ef41c080bd1c0a0ccc032862317fa15bc1ca80030b422e8470383c7076612c470640459ed60012016c0051ed600140198dc1005a00e60438d42805b32840168e03006637040808d79029e3bac6da8e9d0d1e381c1da8e0b07f605ea016c005006637045ff80871a8604046bc814f043603ec0138ea91bc5001600c80391c0600146bc805902cd00160228d01006637040a78fc501f603dc7758d43004a02e46da812b0826382c0028e0700aa0ab401640559e1a39ba022c0391c0600cc6e0856d0072380c0f8845300aa32840228d01016a0e641008358808b0ef40198dc100322ffc02c8ca107020cec1ec83df1a8604046bc821b008900e600c803906e60de47028ca100d607b400b8dfb019a02ca01ccd01007232841d0803b0c450116754836c8073340401c8017008e01146f440678c0e35e2022c3a1007607b46fd86470aea15e42ed85a10786383406683531c0900ce0198d7901fe01146a1403380663284025c019201207b46fd82331eea3802022c0331942011401cc01900d500ce0b1805f020a41e46a180c1006600e407c80f70522027c1b7403980be058c0568e0b020a350c83c80c11c0a019c6da807f00720f7c7018f1f006a0ccc00780e720e6012c6808127056616441d08e072112382201cc3df1c0600d4091815b1c02027c6da8e0b02c600e4680814705660b7485e8f4f1c0d01fe02f8163061d019e02f81631dd641e2019c05f02c602b40828d4320f200cc6808067054e09bc1ef8e0300fe3bac6da407f805e382c09382b31c0e00b60168e0080fb0904706406780be058c0828d43200641e2019c05f02c604146a19079006600e60ad8e01217a08cc61f8dfa8067142c280907917fe3c22016c2391bf209043328e0c8033023c04980330a0201f46e080391a02028c650802d0246006408282271a8609a4025808c803300e468080a31942029c6fd807d1b8202bc704801900ce15ac2b785870b4205b412483c6805b00e468080a71bf6028c650801900fe167c7ac822f1bf202047e0902b00c6380c6f4802d0371020601980391a02028c65080a71bf601f46e0822f1bf2063405280c9012604141138d4304d2012c0ff808101cd01fe01c8d01014a029c6fd80a300fa3704019809302d605a41818e01054e089a01cc07d1b8202bc704801901ea0f042fd85ff1e8e161c058816b00f600e40178de91942077c6fd824500fd02c60588d4300fa37040498108816302bc704807d1b82006401b8131030a380c0588dbb00f502c60578e09012a0e647b08e0680fb00cc03e8187012602545d08d01015632840588dfb015e382400c90b30ace08d41178f471c1a37e485a81ff091a081c60e8e0680fb024c04a8ba11a0202ac650802f016237ec0578e09003237a4859820f0ace08d41178f471c1a37e460e807d0506381a10dc0c90c0d06161d08dbb0c7502960528dc1014641e40b4859f1eb20612100c33d1c0d0616650801900cd059e650810105f103d605783a31c11033e1198dfa8067371401940b5a16615bc2d083c0815b37041858ca08067382c0678e05006634040568dc1015603d405a8e0681eb02ac650802f015e382400c8623015e382404a83a1040102b607a80af1c12006410d8ca1015a37ec1178df902ce17f42fd85e3177e3d1c0c28e0706720e647f58c0707ca0b8e1838db4830b02bc70482830c8e) (ReplayFast.packedGroup 6 0x11d423c910100ca0832033c2bd22020b5c2a782cd057e017c23a817f1ff5019632185b100c6286c4fb8893049600ec23a8a1280c70a2c7764061851638ba02fd10114362304579847503f22e9c5774057957a26d44d9809d032638bc4be40558a9a0ae40f9863f05c20afc5d2404b8a5a190c32485a90aba011673b90671b01010e17882c8807f403c0f4403b895e34ca01cc2d5018900de0c98076806b003c019c29f0e3100c66e48d050262352a017c8c9096a231a016d0031b3e045a00fcc1712990066037894c802f37fc4b2400d880e2a3a004c2850c85001e28a845f08b900161738e88800700340018eaf068a002401783e0800700247018005194200340038e0700060ea40198e088013003419d8eaf019a378c0048dc117fe005c10d8e4d004e3aa200bce0d05e635e4706809f001237040178d430006005c2b28f210482078470082971849005e0028ca1005e350c018800300c1001600280091b8200bc6a180191ed634040448123025636d40a6811b05bd003600b80091b8200340a7802f00322ffc303801f0196032400e80d0802f00246e0800d000e381c0178d430006048c00b8ca10062019c0528db508261064705838107f63e9a00bc0091b8200340a78019201203da006ce05001237046bc802d002e00340178d43000e381c70280091b8200d42c18bbf1e8e3e5c01c8e0b07f636d401d8123026a340401b807a807700246e0814d1a5e046201cc0090826370201acd79005e350c00180f2802f35e470280071c0e00bc6a18003006a00e400b8fea807300246e08419070100d66bc8e0500123704016c3e5014d005e2f28eab01e500366bc800d1c1200160048004801b001c70380091b8200641cc83951a02380c02790ad171e34940918db5005e350c05d80091b82001c703800d0b062ecc08a83fb1c16054c5d083b91c1a08d411d8dfb042e37e2006c3bd005e350c05d8e050012370400186d31c16054c2b68ca1070200c4031802d00aa1592004c003003200240568d01001a380c5cd812302d2167c00b8009015a34040068e03009e0cec1ac84751bc5005e00480ad1a02381400b8f6b0701005e0038e0706723d642f1802f1a86000c1b080351e8a3282006c009015a340470480071c0e000c0198f6b194100260048ca1001a006401a8e050c5a005c0354035806a0f94025400980be00e400c80091e3e0ea401d83cc801300e40178e03006a002470290590c590026001802f1a8600fc0318565172e002422b8d79008637ec02284df1fe5011670684b100764402006c02f1a8600e4701803f000e381c001800d1af2011465080571c0a3c7c046405780320ea4316836f00462a64700846700f901160068d79015e010e00c8233045e08d47008df91c1a01c434b400d800e381c01c8e03066a00bc6a1803f000602ec7e3800d008a328403f8d010086015c6fd40438086077c6f481810161015e0038e07046608bc11a8e011bf2019470640459d5615ac04340398b4a32840178d430072438c2b58587010100e60178d43024604c45ce8d00806b382c01a8039008a02b41c08d0103da37ec1198e0100ae02ca022c40f1c1500e6705840f000600bc6a18e0b0146328401880630aca07047908039015a3404027806d1af202ec078804502b2057c6da8e0105de0c7a036ce0b007202b4680804f02ba01160368019008a02846fd83b91c1a08ec058cc3b1bf1028e0518038815b00bc6a18131011100e670180071c0e00bc6a18003081e38241ca8033078232842fd85ff1e8e161c2da8d011f3e0a8201ac3b51d5e0d1401783e707c1001e0178d43015a37040038d01026200e40444007815a37040178d430006006401c8e09000e027c1d880b102d2048c0928ef91b6a004c08c4007816a001c65082a1058a0b7420880c5071d001e00180391c12001c7018fc30ad6161c05a8035081902d60568dc1007238240178d43000604cc058c0b10b3602d400180071c06167c7ac8fc31942382c004804b809635e205ac0071c060dcc05840ad8832382405680b19d3a3812056c0ad1a0202c46bc8607029e004c039801901420ecc706823b046a37e461d8dfa8163019c00180071c0602c46508fc30aca3c8400c86d31862382a033c02f1a8602e405d8066816302b47b58d00815b00bc6a180ad1b6a04ac20c8088815b3c9c05640af83da37ea056c0a51af2104c705802f1a8602ec0038e030006006470480ad1c0a0ebc33640ad86e61b4c1f2858b1f321a8a003c02f1a86000c0038d011d3a381401c8089026204ac6e08db50ada32841c081d70aca02946bc8009014f104c70540a5818e181a01cce9d0071001e02780191df22e3c5ff8e5521e2001c20b8e08800f00645c7804f1df20cf472a843d005e350c0518ca10062048c74e8e05040e01cc001837700c6159c77d855901ae02e400381a3033237a2046c58100c500ee27484db00750226704802f1a8600dc001808d194202247038c05181102260468ca11c1200bc6a1803700063a741c08088811b0234051c01900b10236704802f1a8600dc0018e030c7615d42be80d7005e350c05d80bd05c502261d1891c807300e4002407f805e350c7e385831e8e0e7c2da40399c0a0e9c00c8bff00fe0224650840f079a382c01c8d0100863c8c03c82a0811300bc6a180870ad6161c04081230262)) (q (ReplayFast.packedGroup 6 0x15c05b843d053a017a05bc4792202003c4a681bd1285015e8878057056e01bc0078e19016e2b1c1fe8072816f443c02b8abd1796037405b80e914be0ff453140e985ba14c432185c50b6224f404bd0ab02c6025a06ed10f00ae03740079101157a03a407688230f8620043f68007183600140cd881c81db003c200893701b22af2074d10f00ae14c43268abd001e02e4074840101da21b44608281114903b65e5893681d31eb45e587c281cf3dac7df814a81bb015c88780dd056d02de007910f10da230405b80b881bb443c02b8abd017702ac02a409785ce097a02bd10f001e015c06e809708f2440204bc5310c92157432185a9017602740c98045012d037602b8297087a017c887800f057a21b204bc0971249015e23c800f221e440406e805701ce02740c985190a5e0c04321864d0b62175c1a582c11aad039e887800f00ae02740c981ab18de21b202bc43d00ad0376887800f01ba190c2d8843d00ae02740c9834b124a24dc1668c8881bb443c007843d1d06015a06bc2e918de0482068c49b059d033e24d8d46819b14c432185b1019700dc77640c999ae36ac0818de6818f2604114405780ae23fa061c27f1dda1fdc06a874280770bac13185d70ac209441824007895e1084003823100750306286826104f902fe289824b009634a44a640bd82e224d205dc0b5013902e6449800f14322af450d8ced1221011e283804717e902d60c980b50b5602e40f98247042102e60c980b50c663f942538ff4816b16cc61140b3986e37d2058c0ab22022f2c03782bf01660f3c05840b3917e06f446040b1a26201da055c0b3016214cc055854b001e02d414a90a71436041c41140b5816212642998bc9015602cc0ca806f016a152c03b807b21f202de0da88a4816702c423b820d0c823a1c037800f124a044449d89431a122442058c477041a1904743800f0162250c4a6893f19760444203893a816302ac05a854b032a01dc05888bd2126224a058c4a1214e0b741298903014e31cc1268137057e1702055c3ab001e250c76586430156420c0598477016102d6007819308ee02d40558643041902d623b8193001e14cc24c8bc901620eac059c00f128621b416e8e4b0f8624940db8f5e81632f2c88640ab8c3216c40408cf71dda2852006c00d1545025623c8a36812725944708bcb16a501ce5708b6b001e2ccc29786430b6225a40398b57013a064c7768a4080e72dac599852f0c861864588909916be11dc5b483bf085208d4192406b85b6372a034c219092101263218530806334c40384015802a312a015c3d707aa00a403a802a804703b405f4015846e3f52009cfaf08ee00540098031049a11e420c8051016e0044011835902ed00c67d7847907c60054009824d08ee106484d80b7001609643128165207d004e00a824d08ee11e412c854d176e2f8c0ec82d700260ac421d829303e2072415582a50abd004e1268c3702b6004c15682a88027056c07e80250026181424f401584b2079c7b58f8d009200545db81d905ae0b8477a807700d201ac01889ff00e63e2c08688a1051a2ef2035c6351f7d00560f38f6b1f1a02ac0358015040601647a6847900920f8c12c8faf00ee01a40398879119a23a414683511aa101ce6f6812f01aa25ca034c85f0f7241443fe404983ce11dc0398069012a136c1d98f6b009234547d78092812b096404a9071079203a204ac05304b23cdc028406984b211dc039806900a6077440c81d909d60aba049c0770d4101ce0298e9900d6024c04a80ab099610ca038c07100e6026464c40af84b60372014c029093a10e40fe80ac808f011c12640ad8922434c24a40a79ed6050c03540a582de0732051c43108ce3a7424740a1856a3aba046c52700b902260078016810f079483040839ad632340808d36810333dc4a6407fa0aa068203dc2dd018900d639e874b0e7e101c3a4874b00f601fc01a8747010612bc3a18431094e1cf41e8852707d20d6c643407b8e9202043a0807b0c823a1c39e874b0e46043c39b858f080e1cfa042c00f0585020e3a4807b0e961904743873d1a721cfa03fc08100fe1d02040c055006a1d1c03d86490aba1cec3a58d2b08ea1d0a01ac4790e8200d403fc74500f6190c30c80551c2e1cea01ac4990a66152c3a08749006a1c047de80330e923a5406c4035979600d203dc74b1d961d2202ac07b2202015423c8abc80ab0154381807f0e9a0214019876b19da1da202ac07f0e9a0214019876b00f644043b4810f1d961ce43218e2f0b8a064c02a407f8ed200d43b58ecb0c9a175c39c807d9efe08bc60d407b806a1da403e8abd0ed63b2c32685d70c8617142d8807b0ece33b4381849d0ee20eac0c9873917a6034c03f874d05320afc89681c70ec901fe7ad83ed216e058c5eb86ea80fb1da4145876918ce3bb439c407b806a01ec8808479222e1da455e876b1d962f2c324870305ba128412984770b4e12d43b2407b8ed201ec55e876b1d96108c28984ab0c86192460b86270aba12043ae407ba22e1da421e876b1d9612ac69486411d12090c74382e122561d346c5805e80eb0b740414047808e01d2036c4310315019e047817480cb0b9c0d6405f957a015c887806700be025c04e81ab00c9017e23c82bd00bd019e8878ecb0c8616c4033809d032638bc86b827e80cf11e415e806700cb) (ReplayFast.packedGroup 6 0x12e0879146808b3b2c6ba4043850a292a01bc35506ae3bca004c0730086002402e8ced0159002602284cd00960254025803701260b7402185310c8617142d88009015a3bb40c9809d012e2a3a056c04b001e011423c895e8097003c02580430a62190c30c80b5016e02b44a340b78096010c29886430c323d241a784230c82144c7eb40b58096010c29886430c32287c056ce170081024e44c80091156010c298864d0bae02367bf82350009012e046804b0086024c05b82ba8127017402580450012010c01b85330932024c4558ced224a24aa049c045093214cc02180370096024c44c81b5224a21ca049c045093214cc021803700ba14c432685d719da449448b82451efd0176046804300ba14c2046c479008901760048a8f001e28dc4af82650171012e022803705ba012c02e908316a101760218045006e11dc16e85310c8618648418b0b16b24264020404b857a010a022c04300960af402e8045001e257a022c04300e6144c02e85310c9215743218627008a003c4b28ff9128d011602e80450575017602180450a62190c313861900ba2d845a98f49161a0e6c1be405d808a017451d805d146e010c03980619a5214c43218627045e423202ec04300e6144c004803700960b7402285310c92157432186270b8a16c404b8a8f15263fe4539404b80860024022804b011a018402e88ab11be01cc255800511310176021800917962a3c02e8b5080c3024c03980450096010c29886430b6202347768a3b1a52010c29886430b620234776827500962264125806081270a2c021408d8096010c0048045001e24ac4a6887300bb092c69480728097012c00789648097010c13a80930516010c29886430b62012a022c00f008a25940048a95008614c451e8265017201ca022c0370012010c02280ad1796017445582dd00e63b2c324855d0c861714046800713fa2a445e98e8f01a607cc06280b19752043420d907680bb010c02280ad179601cc02e81b511310176022804300e602b476586490aba190c2e285b1006e0b7424e80970162001c50f8a39038e149c020821300b902c602180731d96190c2e285b1015a00dc16e80970c9a00ec4c140ad808601cc765864d0bae190c2e2808d001e002401b892b015a0b7424e80b1120a321448b40b1808a01cc056849d001e00244958043000e245c4b082e70862071c29380a31d1502b6004800f1256010c765864d0bae21cc1258f7f122d0116039804500122a3c0218a3700d70b9c035408d832602340218045075614c432185b11dda28da046c19300e6003c4a3804512be010c289805518310116007800900860af40228a95125622ac05a808c808b010c04e8043008a14c432185b1001e25940c9804b9dda28f2022c08d0326010c02280730a26012c02182bd1c5e2262046c09d0085011615e800f10e614c432186490b521574145804480c300244958eed13f9017e215849b185202b2004c061049e017c0468a37001e257c0218073006e0b5c0bc912b05c20024765406180be023451b800f12be010c039803705ae23740bc8061011a017c058806f13a102c601b817900be023451b800f12be010c039851305ae0bc41428bb480c301845a8408d808600dc16b810f057e153c898844d0536037a02fc037059a017c0218037057a10f4007807305ae11e40bc896511c22d8404a80619d96190c2e28bd31b6240ea02fc04300e600dc00782d70a9e05e41b1894d00c228ea02ac3510081010e6fa804313ae28fc03982f1006e015459882dd001e259c132805f0b7616f414285d302c605e47ad8a96808701cc02a8041011a168c02180bb05a1010e01b8b3105ba010c5aa864b031e02c205dca3f00aa02347438b0f00862d540208351166214742938477038e2d9c1df8aeb16c61274037805d0d7a2a5a046c041161e010c5aa86170c5e42641688477038e2d9c1df906509a22d8c253849d011901560208b0f00862d541a8800f12ce238c0ca8447147d010e0078a3f08ea0b4405d8b6308f22d9c4b38043006e0b747258a9700aa01ca05dc0bb08f22d9a05dc47505a22c3c0398b31008214846bf8d2a808700dc471847916ce28fc03980bb16c6003c4b382650592010c17082e713ae2a5c15f8bb8817711e45b38b0f01760efc02040bb91c611e45b38037059a2a5c1258073147e060c73e40b98c9a175c32185c51efe08bc7524037806e1bbc200876d006f010413580b9039e035459980370d9102e605c884b001e1f2423a80d9108502e641a884b108a0d7c599852f0c92173405c8843044608fc52840b9801e1f2423c88490a42211c04e81ab016a1eca04ac095147902de46f8ced16a102c65b3908316c502ae007821500ee064c63787ca80d712cc744405f8a3a0bc42c64057801e014202ac4af0a360b9c0358e5c8083443c02b800f00be2af40e885310c86186402a8081128625347a480410a62190c30c86411d0e19242ae86270222037405d910080ab443c02b805f157a074429886411d0e19242ae86430c4e17142d886190756065c05b80d901720b740888055015602c488080dd14d2025c50a40dd9e9212ac6b482cb04d902e6887805700be2af405b8513179614c432186190c8222fc7a48423069e3f5c05c40b7957a14c4321861915e63d241a784230b62190468981110a2e3f6450d405fa21e))) (q (q (ReplayFast.packedGroup 6 0xa658f8a231a122bf2013c5310c823a1c001801b099a009c0038029093a01c4015800900ea00bc5118afd1a1229da017c53317ee069a014c027003614c400786430c4e186400182dd024600647a484ab0d3606bc6f04027804e000c16e800f003214c4321802700060b7421e800f12a60eac0c980290b6214cc0158a2b03c6424c0698b1f07c22fdc03a83588053023c35f822b1c620a1a013c5310c86186467b81931756254c29886430c323d241a78423145614c4321864104123f5a00dc01b0006009c16e8029094211dc0258a7f14e229dc76586411d0e2f242998a790012101c2a240298006009c00d804b14f5009e0078309019a0ba200dc027003628aa013c01b004e2ca423b9093163d009e00d800f12a5006e0018ecb0c9a175c00d8027036a14cc007801700f21f1462f8032804f006c2998ecb0c86000c513805b00f20b6403b87ef1226064c7d680d50069006e765864d0bae006c0468a2480373b2c3208e870c8617142d8861900063d2467b834f032601dc03f801b00f211dc004850507c22e4c0698a2303c6252a00dca27003e005a00cc5310c8617142d88a25129a29e404b8b24800b288c776894a8007001408780030036006400782bf0a62190c2d8806f1f5e2534065889c8033003c00d8005021e14c432184430031006e001800504b2043c15f85310c86186467b81931e8601da001c01b0a62190c30c8641001e000c00b88f90a26009c2118f49069e3f5c44f402780360014001810f00de23ca001c0490006006c21e8457007600a2001c049005e001408782bf003614c432185b10c3201340f180d3000623c447a81c71e920d3c1f08505004d000e0178005021e14c4321801b00920afc2e2843d00c2000c014404d8092006c29886430c4e228c8b4889c80930014037810e8007071c0018237047a18fa017c005021e003c00d887b10d2006429886430c4e07ec846401b800a043c29886430886006c017800f057e01bc4a684ab095225c40e3823f000500be29886430886022200dc5310c86110c0448005001e043c29886490aba134c32184430c4e01bc6d7894c800b006c0028bcb00bd007e85b805d1db1006e00d88a7000a006c007886b1122007c29886430c9216b430c88b121260154456828f088201040368428803f006c21e804d10fd006e002805f000a14c432685d70036228c47c824905c9006e289801b05da156a00dc0050a6219342eb807d0492227a002c21508ee006c002800880370124221801e800b006c1fe8065119e22540178004803701042998499224a14c402486190036110c0328069112a426423b889a80d3099405c909308ee23c2032c01f1796224423b90931159007e007801b88ee019400f8927003624ba032c95312e2006e02a801a803f01a4289804106a214c400d801f18fe190c320891b09321714743806480d3244c4a582e709763a2202fc00f0a6219242ae801700be02f443d405f80be14c432180170c9215742d686190a26001c020806900d6249c497842900aa0542036c3bf01d501a6434890f0d62244a02fc43d001901761fa8008809b0a5c006404b82f2153c169824f22563d540bc854f05a6093c8958635049e44ac0bc854f05a644c472582d701ce012c03c84a118e61b7c7ab800902be17d2025c1790a9e0b4c16b824f2256039c23483cd1d623bc40ea840c808b14cc77a8c0e808729744bd8b7711f618845c3403d92b6035441f403b974e08bc876402991da23cc472800711e9008e0f3824c8017003c00580230326035a00ac35500bd002e006803b059a00340118453001a00ec8258023062a003401d8029010a126c21585330046064c00a800f00820f8406981e70e5a002c29883bd0c8619242d8855d00d209fc25384d1002d00ee00682bd001a003c01e803b0086253429886490aba0114094906b0339011669486770486269a021c023007a064c67c80d305ae05e4026854f1f463c8c10f8d448077005400780230326005c708852d0c8616c4776898b002a003c00b829d001900a6359810a80470274006401588f20036007800d00523b2c32685d70c860054016802300760bac021886f048a0c12021c2eb1d9619042dc86430b62110c5e38ec30e0a03fc5e6403b9202110c4414023805a00340148ecb0c8617142d8864d002a085416e80231202025c4bf4023807600cc4a28023122500b61fe80088053005400485310c8216e41fe825d13890056004800d009600b4014821501c60052014c00d042a00b40258085007a1274299807900e200ac07080db00da00a416e80e304e6143c29483df0bee127402080a30016079c053402d801e012c00680091ab2085401e8533010a14ac32185c5002a127403d82dd00f201c4016802b07c2106c8858145186e043439280351ef21d6a00acd590a56190c2d883fd1326249c64d88a6801b012c00a899915062a8c0068654802b010c02e8519008a19042dc801514950176021800f00ba24640198fa112a90176741803b0c99010e007804313c6221c4838e1b1309010e02180ab2289010e00782dd008a190c2d885c50086241c4f180971309010e4e782dd001e14b432186411d0e01745d6816300e60254021896c812b3b1c049c407001101ce4aa8285145d01764cc804b821e0024508810f1d96012c00486411d7e0ff457d8dcd0edd) (ReplayFast.packedGroup 6 0x1c00080051e860afc116912a800f00147a182bf2256000477883cb0dbe0122000c00f000a101400c82bf004e000489582e10c6a0124086800b000e00547b380168017004c5de85af002233040054019800a3d0c0134013807a09ea002c01303d6096412b802700922ee40868159000a0bfa009c05b03d6004c12b824f04b2003c017854f083a0f3480d83a70132010c0f6824d00ae00747aa826718ae365c662853f0a862e6423a80368027058412b824f04b2003c0098019004214cc166806f0936011c045831b063a016401281fe8033006401181eb1cbe07b42278cc7009a394a011c25704b207ac0f6844f1856331c72980511cb1006661a80228027130c3298ff30a66126c0fb40058096313415f8f43220e0ec402b811d03963cac022400181a6153c000803b004e3e8c0bc82d7028a00143628df707c2141404d84e502ae0292002c00101a6009c0bc800505ae05147d1803b0aa20f8415f8067171d00060698001004e00167d1817905ae3dac0a28eeb0061000602d854f00a6107415f82770a9e014c20e80d3005e003c00083e109fe141428680091aaa001403081ef00b900161f0850d0a9e107427f85051aaa002428483bd1f4600cc05483cd075a07ac0ed912b08e20b84014909f00070ff40094001857e014c017854f083a034c1ec834f077a406c02a80050a0214a423a8461000200d40018f490012187c2ef804107fa040415180190956004a01ac54f01a6107401c8df700bd00162a7841d203601540078005007e113c011d135004d00161ec834f005e003c069850f067e41b4224800300020d647a48009009e185c7d18e87004600d4165800480c300d4203800480bb032402e8c7d01fe325202ec0d300a20414041405380a60afc80940538a9e034c017840f00ba0f8427f85050a1a03bc0f780af00c2020c0268053191d018608280ff18ee014c63c405d81a601747b5805f9f46009a02ec0d3005e009c7d1805d070a03fc1b8405d809e153c7498be922560afc2c9405b82f2009a002c00701aa001202ac5331aa6389a020c37f0081014e1b9804080a30dd4020404d86f20102021c09f0085012602581b2808f10ac067404381320a22012c025056203e4018403d84ca098c005403b80760b5412a84a100b6420c78a8f6b057e093201dc04b05aa09542a684a100b6420c7ce8635018d0006000813a806f00040214035800200f2019c001037d00c600080b2805f00046fa402b80022542014c00105a1009e000826a804700044bb40218002376200fc0011605006e0008a7c8033000459340178002248200ac0011219004e0008b2a8023000452e400d800228a2005c0011319001e000897a800b000443340039bd600060058011000601dc0c985310c8616c400784750082001c0008063001a030c13f827901aa13d43f881910ffd000629886411d0e000c000800f0032005a001c0050a6601040018011057a0274215849b08ea0054085808701a21cb2001c00305ba0084009801b005a2c5a00dc47700820b7429886411d7e008c00d801f0002003c0018a9b036a25aa00dc001001e000c4aa801b11a1008e23b8041000614c43208ebf145e290c00fced10011004e00f80130011008616e853f000a0274215847908ea067c35c401f8a6219242ae80410002000c5ba8b1711d61ac45514005800a002e23c8010800b002400180050d760af41fe80010d561b040138692800b00240088021013a06c40cf8e8103260af400585310c8616c400783fd003e008c293802900c600145128b93145500a6000800f002e249c43780bf12a5008e011850e803f02740c982bd001614c432185b10002003c01b80c1002e253400f89268047064c005800103ca011a010c09d057a003c0c481c4803f14c4324855d0b9a010423a801f0a42069200fc5310c8616c400780048027000c00783fd1292000453a85310c823a1c32185c5003e2882008c009000214c43208e870c861714001800f07fa29d45108949003e2c5a000c00b001e00440288c4d0001004615f85050a72093422682de8003002c03785310c8616c415f8001001e01dc0c98007002600440118050802301dc00780210022023c04c805303760f34050845301210006005800f000214cc24e803100a1000615e800f000600a40c981a900021a9434e8e2f0db1000615f800f000214d41268ea305a500a615f82d5049e003c14380010a6e13ec11281c30409009e29886490c9a15742eb8d810482355a00dc0031506386c51740198032433c20087d10f8239743df40199296254c4898e5d124d003629886430b623bb40724007806a3bb40194003805a0034001804b000d003603b81930756003c03b8193000e14c432186190006392c0404007842a10f4006800305ba006c29886430c3216c4013850d04c209a4003802900323d241a783e101a6078c493916d12a500a64898a2504f6334c7a4400780061274013826904e2142c28685310c823a1c32185b105ba10f4004800714e229fc49389f91a72078c25380d3091e0f8472a8148800f006c0018027001209a413085310c823a1c324855d0c8617142d882dd000e00a40158a1d096634e2015cd09012e2512014c00300f60b7400d895314560eac0f1819301a63a3c0f980b0800f002429886411d0e190c66c80290842001c2c483d11609)) (q (ReplayFast.packedGroup 1 0xb400d40058012002c00283fd003e0b9c003400b805a0032003c00b0a3a001c04985488017024c33840078cb21714117863e800b003c0154001804e) (ReplayFast.packedGroup 0 0x100060022000c001000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27325 : (runProg 6 (evenMask 217) (s27325,get4 s27325 0) p27325).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H3_R1.H4 := by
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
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
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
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
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2901 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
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
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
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
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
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
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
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
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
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
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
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
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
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
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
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
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  intro h23 h28 h30 h46 h64 h84 h93 h102 h106 h108 h109 h112 h116 h127
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u8 := (R u23 (R u7 Z305 7) 23)
  have u5 := (R u23 (R u7 Z309 7) 23)
  have u3 := (R u23 (R u7 Z312 7) 23)
  have u15 := (R u23 (R u7 Z314 7) 23)
  have u39 := (R u23 (R u7 Z316 7) 23)
  have u20 := (R u84 Z970 84)
  have u87 := (R u23 Z1129 23)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u107 := (R u112 (R u108 (R u106 Z2269 106) 108) 112)
  have u100 := (R u112 (R u108 (R u106 Z2279 106) 108) 112)
  have u124 := (R u112 (R u108 (R u106 Z2280 106) 108) 112)
  have u76 := (R u112 (R u108 (R u106 Z2281 106) 108) 112)
  have u110 := (R u46 Z2348 46)
  have u48 := (R u112 Z2454 112)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have good : Claims4 f s27325 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4979 u100 100),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z1073 u87 87) u93 93),(R Z5516 u93 93),(R (R Z1073 u87 87) u93 93),(R (R Z1073 u87 87) u93 93)⟩,⟨(R u62 (R u46 Z2368 46) 62),Z6416,(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,⟨Z3696,(R Z7588 u28 28),Z3696,Z3696⟩⟩,⟨⟨Z287,(R Z5210 u100 100),Z287,Z287⟩,⟨Z1315,(R (R Z5617 u107 107) u109 109),Z1315,Z1315⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z6769 u28 28),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,(R Z4080 u102 102)⟩,⟨⟨Z548,(R Z5316 u102 102),Z548,Z548⟩,⟨Z1606,(R (R Z5722 u102 102) u107 107),Z1606,Z1606⟩,⟨(R u121 Z2957 121),(R Z6961 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R (R Z4770 u76 76) u93 93)⟩,⟨⟨(R u1 Z817 1),(R (R Z5422 u93 93) u107 107),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1871,(R (R Z5868 u124 124) u127 127),Z1871,Z1871⟩,⟨Z3422,Z7222,Z3422,Z3422⟩,(R (R Z4879 u76 76) u109 109)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4999 u100 100),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1118,(R (R Z5536 u93 93) u102 102),Z1118,Z1118⟩,⟨(R u57 Z2509 57),Z6508,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3783,(R Z7647 u28 28),Z3783,Z3783⟩⟩,⟨⟨(R (R u71 Z333 71) u87 87),(R (R Z5233 u93 93) u124 124),(R (R u71 Z333 71) u87 87),(R (R u71 Z333 71) u87 87)⟩,⟨Z1372,(R Z5641 u124 124),Z1372,Z1372⟩,⟨(R u126 Z2813 126),(R Z6808 u28 28),(R u126 Z2813 126),(R u126 Z2813 126)⟩,(R (R Z4376 u93 93) u100 100)⟩,⟨⟨(R (R Z651 u93 93) u109 109),(R (R Z5338 u93 93) u124 124),(R (R Z651 u93 93) u109 109),(R (R Z651 u93 93) u109 109)⟩,⟨Z1650,(R Z5747 u102 102),Z1650,Z1650⟩,⟨(R u57 Z3032 57),Z7011,(R u57 Z3032 57),(R u57 Z3032 57)⟩,(R (R Z4798 u76 76) u127 127)⟩,⟨⟨Z895,(R Z5441 u124 124),Z895,Z895⟩,⟨Z1937,Z6012,Z1937,Z1937⟩,⟨Z3472,Z7266,Z3472,Z3472⟩,(R (R Z4902 u76 76) u127 127)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5028 u107 107) u127 127),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u23 (R u7 Z1149 7) 23),(R (R (R Z5565 u93 93) u109 109) u127 127),(R u23 (R u7 Z1149 7) 23),(R u23 (R u7 Z1149 7) 23)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z6600,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3858,(R Z7733 u28 28),Z3858,Z3858⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z5257 u100 100) u127 127),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u84 Z1431 84),(R (R Z5659 u100 100) u102 102),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2863,(R Z6841 u28 28),Z2863,Z2863⟩,(R Z4544 u102 102)⟩,⟨⟨Z695,(R Z5360 u100 100),Z695,Z695⟩,⟨(R u65 Z1695 65),(R Z5808 u107 107),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u126 (R (R Z3210 u110 110) u122 122) 126),Z7084,(R u126 (R (R Z3210 u110 110) u122 122) 126),(R u126 (R (R Z3210 u110 110) u122 122) 126)⟩,(R (R Z4820 u76 76) u93 93)⟩,⟨⟨(R (R Z941 u3 3) u20 20),(R Z5461 u102 102),(R (R Z941 u3 3) u20 20),(R (R Z941 u3 3) u20 20)⟩,⟨(R (R (R Z2052 u8 8) u39 39) u48 48),Z6188,(R (R (R Z2052 u8 8) u39 39) u48 48),(R (R (R Z2052 u8 8) u39 39) u48 48)⟩,⟨Z3579,(R Z7413 u28 28),Z3579,Z3579⟩,Z4939⟩⟩,⟨⟨⟨(R (R (R Z162 u3 3) u8 8) u20 20),(R Z5053 u127 127),(R (R (R Z162 u3 3) u8 8) u20 20),(R (R (R Z162 u3 3) u8 8) u20 20)⟩,⟨Z1235,(R (R Z5589 u100 100) u107 107),Z1235,Z1235⟩,⟨(R u116 Z2640 116),Z6735,(R u116 Z2640 116),(R u116 Z2640 116)⟩,⟨(R Z3976 u76 76),(R Z7767 u28 28),(R Z3976 u76 76),(R Z3976 u76 76)⟩⟩,⟨⟨(R u106 Z484 106),(R Z5289 u109 109),(R u106 Z484 106),(R u106 Z484 106)⟩,⟨Z1553,(R (R (R Z5686 u100 100) u109 109) u127 127),Z1553,Z1553⟩,⟨(R u116 Z2916 116),(R Z6891 u28 28),(R u116 Z2916 116),(R u116 Z2916 116)⟩,(R Z4724 u124 124)⟩,⟨⟨Z754,(R Z5392 u109 109),Z754,Z754⟩,⟨(R (R Z1787 u3 3) u39 39),(R Z5832 u109 109),(R (R Z1787 u3 3) u39 39),(R (R Z1787 u3 3) u39 39)⟩,⟨Z3339,Z7176,Z3339,Z3339⟩,(R (R (R Z4841 u76 76) u100 100) u109 109)⟩,⟨⟨(R u116 (R u84 Z1009 84) 116),(R Z5497 u124 124),(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),Z6292,(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,⟨Z3644,Z7465,Z3644,Z3644⟩,Z4961⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4985,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1077,(R (R Z5520 u93 93) u127 127),Z1077,Z1077⟩,⟨(R (R (R Z2423 u15 15) u39 39) u48 48),Z6440,(R (R (R Z2423 u15 15) u39 39) u48 48),(R (R (R Z2423 u15 15) u39 39) u48 48)⟩,⟨Z3722,(R Z7592 u28 28),Z3722,Z3722⟩⟩,⟨⟨(R Z296 u102 102),Z5218,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1326,(R Z5622 u107 107),Z1326,Z1326⟩,⟨Z2748,Z6782,Z2748,Z2748⟩,Z4108⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z5323,(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z5727 u102 102) u109 109),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2961 121),Z6976,(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R Z4779 u76 76)⟩,⟨⟨(R u65 Z847 65),(R Z5427 u93 93),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R Z1894 u5 5) u39 39),(R (R Z5872 u124 124) u127 127),(R (R Z1894 u5 5) u39 39),(R (R Z1894 u5 5) u39 39)⟩,⟨Z3428,Z7241,Z3428,Z3428⟩,(R Z4890 u76 76)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z5006 u102 102),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1126,(R (R (R Z5540 u93 93) u102 102) u124 124),Z1126,Z1126⟩,⟨(R u121 Z2535 121),Z6532,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3805,Z7662,Z3805,Z3805⟩⟩,⟨⟨(R u71 Z364 71),(R Z5238 u107 107),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1384,(R Z5645 u124 124),Z1384,Z1384⟩,⟨Z2826,Z6815,Z2826,Z2826⟩,(R (R Z4416 u93 93) u124 124)⟩,⟨⟨(R u46 Z656 46),(R Z5343 u107 107),(R u46 Z656 46),(R u46 Z656 46)⟩,⟨Z1655,(R (R Z5751 u102 102) u127 127),Z1655,Z1655⟩,⟨(R (R (R Z3069 u107 107) u124 124) u127 127),Z7048,(R (R (R Z3069 u107 107) u124 124) u127 127),(R (R (R Z3069 u107 107) u124 124) u127 127)⟩,(R (R Z4802 u76 76) u102 102)⟩,⟨⟨(R u84 Z902 84),(R (R Z5446 u100 100) u109 109),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u71 Z2010 71),Z6052,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3528,Z7273,Z3528,Z3528⟩,(R Z4923 u93 93)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5033 u109 109),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u23 Z1191 23),(R (R Z5575 u93 93) u124 124),(R u23 Z1191 23),(R u23 Z1191 23)⟩,⟨(R u116 Z2589 116),Z6664,(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3862,(R Z7740 u28 28),Z3862,Z3862⟩⟩,⟨⟨(R u65 Z427 65),(R Z5264 u102 102),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R (R Z5672 u100 100) u107 107) u109 109),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R (R Z2876 u87 87) u127 127),Z6848,(R (R Z2876 u87 87) u127 127),(R (R Z2876 u87 87) u127 127)⟩,(R Z4610 u107 107)⟩,⟨⟨(R Z703 u110 110),(R Z5367 u102 102),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R u65 Z1703 65),(R (R Z5813 u107 107) u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z3234 u61 61) u64 64),Z7107,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩,(R (R (R Z4824 u76 76) u93 93) u124 124)⟩,⟨⟨(R Z969 u87 87),(R Z5477 u107 107),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R u112 Z2064 112),Z6216,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3594,(R Z7424 u28 28),Z3594,Z3594⟩,(R Z4944 u109 109)⟩⟩,⟨⟨⟨(R u84 Z179 84),(R Z5194 u93 93),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u121 Z1265 121),(R Z5594 u100 100),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u116 Z2646 116),Z6741,(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨(R (R Z4002 u76 76) u100 100),Z7779,(R (R Z4002 u76 76) u100 100),(R (R Z4002 u76 76) u100 100)⟩⟩,⟨⟨Z493,(R Z5301 u124 124),Z493,Z493⟩,⟨(R u23 Z1558 23),(R Z5698 u100 100),(R u23 Z1558 23),(R u23 Z1558 23)⟩,⟨(R u116 Z2923 116),Z6906,(R u116 Z2923 116),(R u116 Z2923 116)⟩,(R (R Z4737 u76 76) u93 93)⟩,⟨⟨(R (R (R Z780 u8 8) u15 15) u48 48),(R (R Z5396 u109 109) u127 127),(R (R (R Z780 u8 8) u15 15) u48 48),(R (R (R Z780 u8 8) u15 15) u48 48)⟩,⟨Z1803,(R (R Z5836 u109 109) u127 127),Z1803,Z1803⟩,⟨Z3353,(R Z7192 u28 28),Z3353,Z3353⟩,(R (R (R Z4847 u76 76) u100 100) u124 124)⟩,⟨⟨(R u84 Z1013 84),(R Z5502 u127 127),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R Z2210 u44 44),Z6316,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3654,(R Z7491 u28 28),Z3654,Z3654⟩,(R Z4965 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4989 u124 124),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R Z5526 u93 93) u100 100),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u112 (R u108 Z2486 108) 112),Z6460,(R u112 (R u108 Z2486 108) 112),(R u112 (R u108 Z2486 108) 112)⟩,⟨Z3753,Z7605,Z3753,Z3753⟩⟩,⟨⟨(R u71 Z319 71),(R Z5222 u93 93),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1338 u122 122),(R Z5627 u109 109),(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨Z2767,Z6787,Z2767,Z2767⟩,(R Z4208 u100 100)⟩,⟨⟨Z609,(R (R Z5328 u93 93) u100 100),Z609,Z609⟩,⟨Z1637,(R (R (R Z5731 u102 102) u109 109) u127 127),Z1637,Z1637⟩,⟨Z3018,(R Z6993 u28 28),Z3018,Z3018⟩,(R (R Z4783 u76 76) u127 127)⟩,⟨⟨Z859,(R Z5431 u100 100),Z859,Z859⟩,⟨(R (R Z1922 u102 102) u109 109),Z5972,(R (R Z1922 u102 102) u109 109),(R (R Z1922 u102 102) u109 109)⟩,⟨Z3441,(R Z7250 u28 28),Z3441,Z3441⟩,(R Z4894 u76 76)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z5010 u102 102) u124 124),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u23 (R u7 Z1135 7) 23),(R (R Z5555 u93 93) u107 107),(R u23 (R u7 Z1135 7) 23),(R u23 (R u7 Z1135 7) 23)⟩,⟨(R u121 Z2544 121),(R Z6552 u28 28),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3827,(R Z7692 u28 28),Z3827,Z3827⟩⟩,⟨⟨(R u71 Z368 71),Z5244,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1389,(R Z5649 u127 127),Z1389,Z1389⟩,⟨(R u23 Z2832 23),Z6823,(R u23 Z2832 23),(R u23 Z2832 23)⟩,(R (R Z4482 u100 100) u109 109)⟩,⟨⟨Z663,Z5348,Z663,Z663⟩,⟨Z1659,(R (R (R Z5794 u107 107) u109 109) u124 124),Z1659,Z1659⟩,⟨(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),Z7059,(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64)⟩,(R Z4810 u76 76)⟩,⟨⟨(R u84 Z906 84),(R Z5451 u100 100),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u71 Z2018 71),Z6068,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3564,Z7298,Z3564,Z3564⟩,(R Z4928 u107 107)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5043,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z1220 84),(R (R Z5580 u93 93) u127 127),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u116 Z2599 116),Z6708,(R u116 Z2599 116),(R u116 Z2599 116)⟩,⟨Z3868,(R Z7745 u28 28),Z3868,Z3868⟩⟩,⟨⟨Z436,(R Z5279 u107 107),Z436,Z436⟩,⟨(R Z1473 u61 61),(R (R Z5677 u100 100) u107 107),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),Z6857,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩,(R Z4632 u109 109)⟩,⟨⟨(R u71 Z739 71),(R (R Z5371 u102 102) u124 124),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1724,(R Z5824 u109 109),Z1724,Z1724⟩,⟨Z3317,(R Z7129 u28 28),Z3317,Z3317⟩,(R Z4832 u76 76)⟩,⟨⟨(R u116 (R u84 Z1000 84) 116),(R Z5482 u109 109),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨(R u57 Z2095 57),Z6244,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3615,(R Z7445 u28 28),Z3615,Z3615⟩,(R Z4951 u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z5199 u107 107),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u121 Z1277 121),(R (R Z5599 u102 102) u107 107),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2665,Z6753,Z2665,Z2665⟩,⟨(R Z4030 u76 76),Z7811,(R Z4030 u76 76),(R Z4030 u76 76)⟩⟩,⟨⟨(R (R Z514 u3 3) u15 15),(R Z5306 u127 127),(R (R Z514 u3 3) u15 15),(R (R Z514 u3 3) u15 15)⟩,⟨Z1566,(R Z5702 u100 100),Z1566,Z1566⟩,⟨(R u57 Z2941 57),Z6912,(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R Z4745 u76 76)⟩,⟨⟨(R u112 Z788 112),(R Z5411 u127 127),(R u112 Z788 112),(R u112 Z788 112)⟩,⟨(R Z1817 u107 107),(R Z5858 u124 124),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z3372,Z7201,Z3372,Z3372⟩,(R (R Z4854 u76 76) u102 102)⟩,⟨⟨(R u84 Z1017 84),(R Z5506 u124 124),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u46 Z2296 46),Z6356,(R u46 Z2296 46),(R u46 Z2296 46)⟩,⟨Z3663,(R Z7522 u28 28),Z3663,Z3663⟩,(R (R Z4970 u93 93) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4994 u100 100) u109 109),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1107,(R (R (R Z5530 u93 93) u100 100) u124 124),Z1107,Z1107⟩,⟨(R u112 (R u108 Z2498 108) 112),Z6484,(R u112 (R u108 Z2498 108) 112),(R u112 (R u108 Z2498 108) 112)⟩,⟨Z3776,Z7624,Z3776,Z3776⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z5227 u93 93) u109 109),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1358,(R (R Z5631 u109 109) u127 127),Z1358,Z1358⟩,⟨(R u126 Z2800 126),Z6795,(R u126 Z2800 126),(R u126 Z2800 126)⟩,(R Z4248 u124 124)⟩,⟨⟨(R Z646 u93 93),(R Z5334 u93 93),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1642,(R Z5743 u102 102),Z1642,Z1642⟩,⟨(R u57 Z3022 57),(R Z7000 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R (R Z4791 u76 76) u109 109)⟩,⟨⟨(R Z887 u20 20),Z5437,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1928,Z5988,Z1928,Z1928⟩,⟨Z3449,Z7257,Z3449,Z3449⟩,(R Z4898 u76 76)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5024 u107 107),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u23 (R u7 Z1143 7) 23),(R (R Z5561 u93 93) u109 109),(R u23 (R u7 Z1143 7) 23),(R u23 (R u7 Z1143 7) 23)⟩,⟨(R u121 Z2551 121),Z6576,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3832,Z7705,Z3832,Z3832⟩⟩,⟨⟨Z387,(R (R Z5249 u100 100) u107 107),Z387,Z387⟩,⟨Z1393,(R (R (R Z5654 u100 100) u102 102) u107 107),Z1393,Z1393⟩,⟨(R u23 Z2840 23),Z6834,(R u23 Z2840 23),(R u23 Z2840 23)⟩,(R (R Z4524 u102 102) u109 109)⟩,⟨⟨Z684,(R (R Z5354 u100 100) u107 107),Z684,Z684⟩,⟨(R u1 Z1672 1),(R Z5804 u107 107),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u126 Z3199 126),Z7075,(R u126 Z3199 126),(R u126 Z3199 126)⟩,(R (R (R Z4814 u76 76) u93 93) u100 100)⟩,⟨⟨Z910,(R (R Z5456 u102 102) u109 109),Z910,Z910⟩,⟨(R u71 Z2023 71),Z6128,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3572,(R Z7355 u28 28),Z3572,Z3572⟩,(R Z4935 u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z5047,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z1226 84),(R (R Z5584 u93 93) u124 124),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2632,(R Z6721 u28 28),Z2632,Z2632⟩,⟨Z3882,(R Z7753 u28 28),Z3882,Z3882⟩⟩,⟨⟨Z472,(R (R Z5283 u107 107) u124 124),Z472,Z472⟩,⟨(R u126 Z1544 126),(R (R Z5682 u100 100) u109 109),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u116 Z2905 116),Z6869,(R u116 Z2905 116),(R u116 Z2905 116)⟩,(R Z4692 u127 127)⟩,⟨⟨(R u71 Z746 71),(R Z5387 u107 107),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R Z1761 u100 100) u102 102),(R Z5828 u109 109),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨Z3323,Z7149,Z3323,Z3323⟩,(R (R Z4836 u76 76) u124 124)⟩,⟨⟨(R u84 Z1004 84),(R (R Z5487 u109 109) u127 127),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u108 (R u106 Z2164 106) 108),Z6260,(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,⟨Z3620,(R Z7452 u28 28),Z3620,Z3620⟩,(R Z4955 u102 102)⟩⟩,⟨⟨⟨(R (R Z268 u5 5) u8 8),(R Z5206 u124 124),(R (R Z268 u5 5) u8 8),(R (R Z268 u5 5) u8 8)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5604 u102 102),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u116 (R u84 Z2705 84) 116),Z6757,(R u116 (R u84 Z2705 84) 116),(R u116 (R u84 Z2705 84) 116)⟩,Z4056⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R Z5311 u127 127),(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨(R (R (R Z1601 u87 87) u93 93) u127 127),(R (R (R Z5717 u102 102) u107 107) u109 109),(R (R (R Z1601 u87 87) u93 93) u127 127),(R (R (R Z1601 u87 87) u93 93) u127 127)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6925,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,(R (R Z4749 u76 76) u124 124)⟩,⟨⟨(R u112 Z800 112),(R Z5416 u127 127),(R u112 Z800 112),(R u112 Z800 112)⟩,⟨Z1831,(R Z5864 u124 124),Z1831,Z1831⟩,⟨Z3380,(R Z7217 u28 28),Z3380,Z3380⟩,(R (R (R Z4858 u76 76) u102 102) u127 127)⟩,⟨⟨Z1032,(R (R Z5510 u93 93) u102 102),Z1032,Z1032⟩,⟨Z2308,Z6400,Z2308,Z2308⟩,⟨Z3689,(R Z7568 u28 28),Z3689,Z3689⟩,(R Z4975 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4980 u102 102),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z1074 u93 93),(R Z5517 u93 93),(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨(R (R u46 (R Z2370 u42 42) 46) u48 48),Z6424,(R (R u46 (R Z2370 u42 42) 46) u48 48),(R (R u46 (R Z2370 u42 42) 46) u48 48)⟩,⟨Z3701,(R Z7589 u28 28),Z3701,Z3701⟩⟩,⟨⟨Z290,(R Z5211 u102 102),Z290,Z290⟩,⟨Z1317,(R Z5619 u107 107),Z1317,Z1317⟩,⟨(R (R Z2741 u54 54) u61 61),Z6771,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,(R Z4086 u107 107)⟩,⟨⟨Z551,(R Z5318 u107 107),Z551,Z551⟩,⟨Z1614,(R (R (R Z5723 u102 102) u107 107) u124 124),Z1614,Z1614⟩,⟨(R u121 Z2958 121),Z6964,(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R (R Z4772 u76 76) u100 100)⟩,⟨⟨(R u65 Z840 65),(R (R Z5423 u93 93) u109 109),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1879,(R Z5869 u124 124),Z1879,Z1879⟩,⟨Z3424,Z7227,Z3424,Z3424⟩,(R (R Z4880 u76 76) u109 109)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z5001 u100 100) u127 127),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1123,(R (R Z5537 u93 93) u102 102),Z1123,Z1123⟩,⟨(R u57 Z2512 57),Z6512,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3784,(R Z7649 u28 28),Z3784,Z3784⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z5234 u93 93) u127 127),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1373,(R Z5642 u127 127),Z1373,Z1373⟩,⟨(R u126 Z2816 126),Z6810,(R u126 Z2816 126),(R u126 Z2816 126)⟩,(R (R Z4392 u93 93) u109 109)⟩,⟨⟨Z652,(R (R Z5339 u93 93) u127 127),Z652,Z652⟩,⟨Z1652,(R (R Z5748 u102 102) u124 124),Z1652,Z1652⟩,⟨(R u57 Z3033 57),Z7015,(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R (R Z4799 u76 76) u93 93)⟩,⟨⟨Z897,(R Z5442 u127 127),Z897,Z897⟩,⟨(R u46 Z1939 46),Z6020,(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨Z3489,Z7267,Z3489,Z3489⟩,(R (R (R Z4903 u76 76) u124 124) u127 127)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5030 u109 109),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1182,(R Z5572 u93 93),Z1182,Z1182⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6632,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3859,(R Z7734 u28 28),Z3859,Z3859⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z5259 u102 102) u107 107),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1443 u76 76) u124 124),(R (R Z5660 u100 100) u102 102),(R (R Z1443 u76 76) u124 124),(R (R Z1443 u76 76) u124 124)⟩,⟨(R (R Z2873 u87 87) u127 127),(R Z6843 u28 28),(R (R Z2873 u87 87) u127 127),(R (R Z2873 u87 87) u127 127)⟩,(R (R Z4548 u102 102) u124 124)⟩,⟨⟨(R Z700 u110 110),(R (R Z5362 u100 100) u127 127),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R u65 Z1698 65),(R (R Z5810 u107 107) u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z3231,(R Z7097 u28 28),Z3231,Z3231⟩,(R (R Z4821 u76 76) u93 93)⟩,⟨⟨(R u84 Z945 84),(R (R Z5462 u102 102) u124 124),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R (R Z2053 u8 8) u39 39),Z6192,(R (R Z2053 u8 8) u39 39),(R (R Z2053 u8 8) u39 39)⟩,⟨Z3589,Z7415,Z3589,Z3589⟩,(R Z4940 u100 100)⟩⟩,⟨⟨⟨(R (R Z163 u3 3) u8 8),(R Z5054 u124 124),(R (R Z163 u3 3) u8 8),(R (R Z163 u3 3) u8 8)⟩,⟨(R u57 Z1239 57),(R (R Z5590 u100 100) u109 109),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u116 Z2642 116),Z6737,(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨(R Z3982 u76 76),Z7769,(R Z3982 u76 76),(R Z3982 u76 76)⟩⟩,⟨⟨(R u106 Z485 106),(R (R Z5290 u109 109) u124 124),(R u106 Z485 106),(R u106 Z485 106)⟩,⟨Z1554,(R Z5695 u100 100),Z1554,Z1554⟩,⟨(R u116 Z2917 116),Z6892,(R u116 Z2917 116),(R u116 Z2917 116)⟩,(R (R Z4732 u124 124) u127 127)⟩,⟨⟨Z758,(R Z5393 u109 109),Z758,Z758⟩,⟨(R (R Z1788 u3 3) u39 39),(R (R Z5833 u109 109) u124 124),(R (R Z1788 u3 3) u39 39),(R (R Z1788 u3 3) u39 39)⟩,⟨Z3341,(R Z7178 u28 28),Z3341,Z3341⟩,(R (R Z4843 u76 76) u100 100)⟩,⟨⟨(R u84 Z1010 84),(R Z5498 u127 127),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z2202,Z6300,Z2202,Z2202⟩,⟨Z3645,Z7467,Z3645,Z3645⟩,Z4962⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4986,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1079,(R (R (R Z5521 u93 93) u100 100) u102 102),Z1079,Z1079⟩,⟨(R (R (R Z2425 u15 15) u39 39) u48 48),Z6448,(R (R (R Z2425 u15 15) u39 39) u48 48),(R (R (R Z2425 u15 15) u39 39) u48 48)⟩,⟨Z3742,(R Z7594 u28 28),Z3742,Z3742⟩⟩,⟨⟨(R Z297 u102 102),Z5219,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1331,(R (R Z5623 u107 107) u124 124),Z1331,Z1331⟩,⟨Z2758,(R Z6783 u28 28),Z2758,Z2758⟩,(R Z4116 u124 124)⟩,⟨⟨(R (R Z572 u28 28) u44 44),Z5324,(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨Z1633,(R (R Z5728 u102 102) u109 109),Z1633,Z1633⟩,⟨(R u121 Z2962 121),(R Z6982 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R Z4780 u76 76)⟩,⟨⟨(R u65 Z849 65),(R Z5428 u93 93),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1909,Z5956,Z1909,Z1909⟩,⟨Z3430,Z7243,Z3430,Z3430⟩,(R Z4891 u76 76)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5007 u102 102),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1127,(R (R (R Z5541 u93 93) u102 102) u127 127),Z1127,Z1127⟩,⟨(R u121 Z2538 121),(R Z6536 u28 28),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3806,(R Z7688 u28 28),Z3806,Z3806⟩⟩,⟨⟨(R u71 Z365 71),(R Z5239 u109 109),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1385,(R Z5646 u127 127),Z1385,Z1385⟩,⟨Z2827,Z6818,Z2827,Z2827⟩,(R Z4428 u102 102)⟩,⟨⟨Z657,(R Z5344 u109 109),Z657,Z657⟩,⟨Z1656,(R (R (R Z5752 u102 102) u124 124) u127 127),Z1656,Z1656⟩,⟨(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),Z7050,(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64)⟩,(R Z4807 u76 76)⟩,⟨⟨(R u84 Z903 84),(R Z5448 u100 100),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u71 Z2012 71),Z6056,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3530,Z7275,Z3530,Z3530⟩,Z4924⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5034 u109 109) u124 124),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1197,(R (R Z5576 u93 93) u127 127),Z1197,Z1197⟩,⟨(R u116 Z2590 116),Z6672,(R u116 Z2590 116),(R u116 Z2590 116)⟩,⟨Z3863,(R Z7741 u28 28),Z3863,Z3863⟩⟩,⟨⟨(R u65 Z428 65),(R Z5265 u102 102),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z5674 u100 100) u107 107),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R (R Z2877 u87 87) u127 127),Z6849,(R (R Z2877 u87 87) u127 127),(R (R Z2877 u87 87) u127 127)⟩,(R (R Z4614 u107 107) u124 124)⟩,⟨⟨(R Z704 u110 110),(R Z5368 u102 102),(R Z704 u110 110),(R Z704 u110 110)⟩,⟨(R u65 Z1704 65),(R (R Z5814 u107 107) u124 124),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u126 (R u112 Z3304 112) 126),(R Z7108 u28 28),(R u126 (R u112 Z3304 112) 126),(R u126 (R u112 Z3304 112) 126)⟩,(R (R (R Z4825 u76 76) u93 93) u127 127)⟩,⟨⟨(R u84 Z997 84),(R Z5478 u107 107),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u112 Z2076 112),Z6232,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3596,Z7436,Z3596,Z3596⟩,Z4946⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z5195,(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨(R u121 Z1270 121),(R Z5595 u100 100),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u116 Z2647 116),Z6743,(R u116 Z2647 116),(R u116 Z2647 116)⟩,⟨(R (R Z4006 u76 76) u102 102),Z7788,(R (R Z4006 u76 76) u102 102),(R (R Z4006 u76 76) u102 102)⟩⟩,⟨⟨Z496,(R Z5302 u127 127),Z496,Z496⟩,⟨Z1560,(R Z5699 u100 100),Z1560,Z1560⟩,⟨Z2924,(R Z6907 u28 28),Z2924,Z2924⟩,(R (R Z4739 u76 76) u100 100)⟩,⟨⟨(R (R (R Z782 u8 8) u15 15) u48 48),Z5403,(R (R (R Z782 u8 8) u15 15) u48 48),(R (R (R Z782 u8 8) u15 15) u48 48)⟩,⟨(R (R Z1813 u100 100) u107 107),(R (R (R Z5837 u109 109) u124 124) u127 127),(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨Z3355,Z7194,Z3355,Z3355⟩,(R (R (R Z4848 u76 76) u100 100) u127 127)⟩,⟨⟨(R u116 (R u84 Z1014 84) 116),Z5503,(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨(R Z2212 u44 44),Z6328,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3656,Z7494,Z3656,Z3656⟩,(R Z4966 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4990 u127 127),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z1100 u30 30) u54 54),(R (R Z5527 u93 93) u100 100),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u112 (R u108 Z2487 108) 112),Z6468,(R u112 (R u108 Z2487 108) 112),(R u112 (R u108 Z2487 108) 112)⟩,⟨Z3756,Z7607,Z3756,Z3756⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z5223 u93 93) u100 100),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1339 u122 122),(R Z5628 u109 109),(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨Z2769,Z6788,Z2769,Z2769⟩,(R Z4212 u102 102)⟩,⟨⟨(R (R Z620 u5 5) u15 15),(R (R Z5329 u93 93) u102 102),(R (R Z620 u5 5) u15 15),(R (R Z620 u5 5) u15 15)⟩,⟨Z1638,(R Z5739 u102 102),Z1638,Z1638⟩,⟨(R u57 Z3019 57),(R Z6994 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩,(R (R Z4785 u76 76) u93 93)⟩,⟨⟨Z864,(R Z5432 u102 102),Z864,Z864⟩,⟨(R Z1923 u109 109),Z5976,(R Z1923 u109 109),(R Z1923 u109 109)⟩,⟨Z3443,(R Z7252 u28 28),Z3443,Z3443⟩,(R Z4895 u76 76)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5011 u102 102) u127 127),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u23 (R u7 Z1137 7) 23),(R (R Z5556 u93 93) u107 107),(R u23 (R u7 Z1137 7) 23),(R u23 (R u7 Z1137 7) 23)⟩,⟨(R u121 Z2547 121),(R Z6560 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3828,(R Z7694 u28 28),Z3828,Z3828⟩⟩,⟨⟨(R u71 Z369 71),(R Z5245 u124 124),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1390,(R Z5650 u124 124),Z1390,Z1390⟩,⟨(R u23 Z2834 23),(R Z6829 u28 28),(R u23 Z2834 23),(R u23 Z2834 23)⟩,(R (R Z4484 u100 100) u109 109)⟩,⟨⟨(R u46 Z665 46),Z5349,(R u46 Z665 46),(R u46 Z665 46)⟩,⟨(R u1 Z1663 1),(R (R (R Z5795 u107 107) u109 109) u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u126 (R u121 Z3155 121) 126),(R Z7072 u28 28),(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩,(R (R Z4811 u76 76) u124 124)⟩,⟨⟨Z907,(R (R Z5452 u100 100) u124 124),Z907,Z907⟩,⟨(R u71 Z2019 71),Z6100,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3566,Z7300,Z3566,Z3566⟩,(R Z4929 u109 109)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5044,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z1221 84),(R Z5581 u93 93),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u116 Z2602 116),Z6717,(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3875,(R Z7747 u28 28),Z3875,Z3875⟩⟩,⟨⟨Z440,(R Z5280 u107 107),Z440,Z440⟩,⟨(R u126 Z1539 126),(R (R (R Z5678 u100 100) u107 107) u124 124),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z6858,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩,(R Z4636 u109 109)⟩,⟨⟨(R u71 Z740 71),(R (R Z5372 u102 102) u127 127),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z1734 u42 42),(R Z5825 u109 109),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z3318,(R Z7130 u28 28),Z3318,Z3318⟩,(R Z4833 u76 76)⟩,⟨⟨(R u84 Z1001 84),(R Z5484 u109 109),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R Z2105 u42 42),Z6248,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨Z3616,(R Z7446 u28 28),Z3616,Z3616⟩,(R Z4952 u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5200 u109 109),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1282 u93 93),(R (R Z5600 u102 102) u109 109),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R u116 Z2693 116),(R Z6754 u28 28),(R u116 Z2693 116),(R u116 Z2693 116)⟩,⟨(R Z4038 u76 76),Z7824,(R Z4038 u76 76),(R Z4038 u76 76)⟩⟩,⟨⟨(R (R Z515 u3 3) u15 15),Z5307,(R (R Z515 u3 3) u15 15),(R (R Z515 u3 3) u15 15)⟩,⟨(R u23 Z1568 23),(R (R Z5704 u100 100) u127 127),(R u23 Z1568 23),(R u23 Z1568 23)⟩,⟨(R u57 Z2945 57),Z6920,(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4746 u76 76)⟩,⟨⟨(R u112 Z794 112),(R Z5413 u124 124),(R u112 Z794 112),(R u112 Z794 112)⟩,⟨Z1819,(R Z5859 u127 127),Z1819,Z1819⟩,⟨Z3373,Z7203,Z3373,Z3373⟩,(R (R Z4855 u76 76) u102 102)⟩,⟨⟨Z1023,(R Z5507 u127 127),Z1023,Z1023⟩,⟨(R u46 Z2297 46),Z6360,(R u46 Z2297 46),(R u46 Z2297 46)⟩,⟨Z3665,Z7531,Z3665,Z3665⟩,(R (R Z4971 u93 93) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4996 u100 100),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1108,(R (R (R Z5531 u93 93) u100 100) u127 127),Z1108,Z1108⟩,⟨(R u112 (R u108 Z2499 108) 112),Z6492,(R u112 (R u108 Z2499 108) 112),(R u112 (R u108 Z2499 108) 112)⟩,⟨Z3778,(R Z7633 u28 28),Z3778,Z3778⟩⟩,⟨⟨(R u71 Z327 71),(R Z5230 u93 93),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1363 u28 28),Z5638,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u126 Z2803 126),(R Z6796 u28 28),(R u126 Z2803 126),(R u126 Z2803 126)⟩,(R Z4278 u107 107)⟩,⟨⟨(R Z647 u109 109),(R Z5335 u93 93),(R Z647 u109 109),(R Z647 u109 109)⟩,⟨Z1643,(R Z5744 u102 102),Z1643,Z1643⟩,⟨(R u57 Z3029 57),Z7001,(R u57 Z3029 57),(R u57 Z3029 57)⟩,(R Z4793 u76 76)⟩,⟨⟨(R u84 Z891 84),Z5438,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u46 Z1929 46),(R Z5992 u28 28),(R u46 Z1929 46),(R u46 Z1929 46)⟩,⟨Z3469,Z7258,Z3469,Z3469⟩,(R (R Z4899 u76 76) u124 124)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5025 u107 107),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u23 (R u7 Z1145 7) 23),(R (R Z5562 u93 93) u109 109),(R u23 (R u7 Z1145 7) 23),(R u23 (R u7 Z1145 7) 23)⟩,⟨Z2556,Z6580,Z2556,Z2556⟩,⟨Z3833,Z7707,Z3833,Z3833⟩⟩,⟨⟨(R u1 Z389 1),(R Z5252 u100 100),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1421,(R (R (R Z5655 u100 100) u102 102) u109 109),Z1421,Z1421⟩,⟨(R u23 Z2843 23),Z6836,(R u23 Z2843 23),(R u23 Z2843 23)⟩,(R Z4532 u102 102)⟩,⟨⟨Z686,(R (R Z5355 u100 100) u109 109),Z686,Z686⟩,⟨(R u65 Z1689 65),(R (R Z5805 u107 107) u124 124),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u126 Z3201 126),Z7077,(R u126 Z3201 126),(R u126 Z3201 126)⟩,(R (R (R Z4815 u76 76) u93 93) u102 102)⟩,⟨⟨Z915,(R Z5458 u102 102),Z915,Z915⟩,⟨Z2024,Z6136,Z2024,Z2024⟩,⟨Z3574,(R Z7357 u28 28),Z3574,Z3574⟩,(R Z4936 u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z5050 u127 127),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z1227 84),(R (R Z5585 u93 93) u127 127),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R Z2634 u52 52),Z6723,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3883,(R Z7754 u28 28),Z3883,Z3883⟩⟩,⟨⟨(R u106 Z473 106),(R (R Z5284 u107 107) u127 127),(R u106 Z473 106),(R u106 Z473 106)⟩,⟨(R u126 Z1545 126),(R (R Z5683 u100 100) u109 109),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u116 Z2910 116),Z6875,(R u116 Z2910 116),(R u116 Z2910 116)⟩,Z4698⟩,⟨⟨(R u71 Z748 71),(R (R Z5388 u107 107) u124 124),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1765,(R Z5829 u109 109),Z1765,Z1765⟩,⟨Z3333,Z7153,Z3333,Z3333⟩,(R (R Z4837 u76 76) u127 127)⟩,⟨⟨(R u116 (R u84 Z1005 84) 116),Z5494,(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨(R u108 (R u106 Z2166 106) 108),Z6268,(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,⟨Z3635,Z7453,Z3635,Z3635⟩,(R Z4957 u107 107)⟩⟩,⟨⟨⟨(R (R Z269 u5 5) u8 8),(R Z5207 u127 127),(R (R Z269 u5 5) u8 8),(R (R Z269 u5 5) u8 8)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5605 u102 102),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R (R u116 (R Z2713 u100 100) 116) u124 124),Z6759,(R (R u116 (R Z2713 u100 100) 116) u124 124),(R (R u116 (R Z2713 u100 100) 116) u124 124)⟩,Z4060⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R (R Z5312 u124 124) u127 127),(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨(R (R (R Z1603 u87 87) u93 93) u127 127),(R (R Z5719 u102 102) u107 107),(R (R (R Z1603 u87 87) u93 93) u127 127),(R (R (R Z1603 u87 87) u93 93) u127 127)⟩,⟨(R u121 Z2954 121),(R Z6936 u28 28),(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R (R Z4750 u76 76) u127 127)⟩,⟨⟨(R u112 Z804 112),(R (R Z5417 u124 124) u127 127),(R u112 Z804 112),(R u112 Z804 112)⟩,⟨(R (R Z1839 u44 44) u52 52),(R Z5865 u127 127),(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨Z3413,Z7218,Z3413,Z3413⟩,(R (R Z4872 u76 76) u107 107)⟩,⟨⟨(R u23 Z1038 23),(R (R Z5512 u93 93) u107 107),(R u23 Z1038 23),(R u23 Z1038 23)⟩,⟨Z2310,Z6404,Z2310,Z2310⟩,⟨Z3690,(R Z7578 u28 28),Z3690,Z3690⟩,(R Z4976 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4982 u107 107),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R Z1075 u87 87) u93 93),(R Z5518 u93 93),(R (R Z1075 u87 87) u93 93),(R (R Z1075 u87 87) u93 93)⟩,⟨Z2401,Z6428,Z2401,Z2401⟩,⟨Z3716,(R Z7590 u28 28),Z3716,Z3716⟩⟩,⟨⟨Z294,(R Z5213 u107 107),Z294,Z294⟩,⟨Z1320,(R Z5620 u107 107),Z1320,Z1320⟩,⟨(R (R Z2744 u54 54) u61 61),Z6774,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,(R Z4092 u109 109)⟩,⟨⟨Z557,(R Z5319 u109 109),Z557,Z557⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z5724 u102 102) u107 107) u127 127),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2959 121),(R Z6972 u28 28),(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R (R Z4773 u76 76) u102 102)⟩,⟨⟨(R u65 Z843 65),(R Z5425 u93 93),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1888,(R Z5870 u127 127),Z1888,Z1888⟩,⟨Z3425,(R Z7228 u28 28),Z3425,Z3425⟩,(R (R (R Z4881 u76 76) u109 109) u124 124)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z5003 u102 102) u107 107),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1124,(R (R Z5538 u93 93) u102 102),Z1124,Z1124⟩,⟨(R u57 Z2516 57),Z6516,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3789,Z7652,Z3789,Z3789⟩⟩,⟨⟨(R u71 Z362 71),(R Z5235 u100 100),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1378,Z5643,Z1378,Z1378⟩,⟨(R Z2821 u102 102),Z6811,(R Z2821 u102 102),(R Z2821 u102 102)⟩,(R Z4400 u93 93)⟩,⟨⟨Z653,(R Z5340 u100 100),Z653,Z653⟩,⟨Z1653,(R (R Z5749 u102 102) u127 127),Z1653,Z1653⟩,⟨(R u57 Z3034 57),(R Z7043 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩,(R Z4800 u76 76)⟩,⟨⟨Z899,(R (R Z5443 u100 100) u102 102),Z899,Z899⟩,⟨(R Z1947 u54 54),Z6028,(R Z1947 u54 54),(R Z1947 u54 54)⟩,⟨Z3503,Z7269,Z3503,Z3503⟩,Z4921⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5031 u109 109),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u23 Z1184 23),(R Z5573 u93 93),(R u23 Z1184 23),(R u23 Z1184 23)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6636,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3860,(R Z7736 u28 28),Z3860,Z3860⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z5260 u102 102) u109 109),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1458,(R (R (R Z5661 u100 100) u102 102) u124 124),Z1458,Z1458⟩,⟨(R Z2874 u87 87),(R Z6845 u28 28),(R Z2874 u87 87),(R Z2874 u87 87)⟩,(R (R Z4590 u107 107) u109 109)⟩,⟨⟨(R Z701 u110 110),(R (R Z5364 u102 102) u107 107),(R Z701 u110 110),(R Z701 u110 110)⟩,⟨(R u65 Z1700 65),(R Z5811 u107 107),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z3232 u61 61) u64 64),Z7100,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩,(R (R Z4822 u76 76) u93 93)⟩,⟨⟨(R u84 Z947 84),(R (R Z5463 u102 102) u127 127),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R (R (R Z2054 u8 8) u39 39) u48 48),(R Z6196 u28 28),(R (R (R Z2054 u8 8) u39 39) u48 48),(R (R (R Z2054 u8 8) u39 39) u48 48)⟩,⟨Z3591,Z7416,Z3591,Z3591⟩,(R Z4941 u102 102)⟩⟩,⟨⟨⟨(R (R (R Z164 u3 3) u8 8) u20 20),(R Z5055 u127 127),(R (R (R Z164 u3 3) u8 8) u20 20),(R (R (R Z164 u3 3) u8 8) u20 20)⟩,⟨(R u57 Z1242 57),(R Z5592 u100 100),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u116 Z2644 116),(R Z6738 u28 28),(R u116 Z2644 116),(R u116 Z2644 116)⟩,⟨(R Z3986 u76 76),Z7771,(R Z3986 u76 76),(R Z3986 u76 76)⟩⟩,⟨⟨(R u106 Z486 106),Z5299,(R u106 Z486 106),(R u106 Z486 106)⟩,⟨(R u23 Z1555 23),(R (R Z5696 u100 100) u124 124),(R u23 Z1555 23),(R u23 Z1555 23)⟩,⟨Z2920,Z6903,Z2920,Z2920⟩,(R Z4734 u76 76)⟩,⟨⟨Z770,(R Z5394 u109 109),Z770,Z770⟩,⟨(R (R Z1790 u3 3) u39 39),(R (R Z5834 u109 109) u127 127),(R (R Z1790 u3 3) u39 39),(R (R Z1790 u3 3) u39 39)⟩,⟨Z3351,Z7189,Z3351,Z3351⟩,(R (R Z4844 u76 76) u100 100)⟩,⟨⟨(R u116 (R u84 Z1011 84) 116),Z5499,(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨Z2207,Z6304,Z2207,Z2207⟩,⟨Z3647,Z7469,Z3647,Z3647⟩,Z4963⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),Z4987,(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨Z1082,(R (R (R Z5523 u93 93) u100 100) u107 107),Z1082,Z1082⟩,⟨(R (R (R Z2453 u107 107) u109 109) u127 127),Z6452,(R (R (R Z2453 u107 107) u109 109) u127 127),(R (R (R Z2453 u107 107) u109 109) u127 127)⟩,⟨Z3750,(R Z7596 u28 28),Z3750,Z3750⟩⟩,⟨⟨(R Z298 u102 102),(R Z5220 u124 124),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R Z1336 u122 122),(R (R Z5624 u107 107) u127 127),(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨Z2761,Z6785,Z2761,Z2761⟩,(R Z4120 u127 127)⟩,⟨⟨Z599,(R Z5325 u124 124),Z599,Z599⟩,⟨Z1634,(R (R Z5729 u102 102) u109 109),Z1634,Z1634⟩,⟨(R u121 Z2963 121),Z6984,(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R Z4781 u76 76)⟩,⟨⟨(R u65 Z854 65),(R (R Z5429 u93 93) u124 124),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R Z1919 u102 102) u109 109),Z5964,(R (R Z1919 u102 102) u109 109),(R (R Z1919 u102 102) u109 109)⟩,⟨Z3437,(R Z7248 u28 28),Z3437,Z3437⟩,(R (R Z4892 u76 76) u124 124)⟩⟩,⟨⟨⟨Z35,(R Z5008 u102 102),Z35,Z35⟩,⟨Z1128,(R (R (R Z5551 u93 93) u107 107) u109 109),Z1128,Z1128⟩,⟨(R u121 Z2541 121),(R Z6544 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3823,(R Z7689 u28 28),Z3823,Z3823⟩⟩,⟨⟨(R u71 Z366 71),Z5242,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1386,Z5647,Z1386,Z1386⟩,⟨(R u23 Z2829 23),(R Z6819 u28 28),(R u23 Z2829 23),(R u23 Z2829 23)⟩,(R (R Z4470 u100 100) u102 102)⟩,⟨⟨(R u46 Z659 46),Z5346,(R u46 Z659 46),(R u46 Z659 46)⟩,⟨Z1657,(R (R Z5792 u107 107) u109 109),Z1657,Z1657⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z7052,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩,(R Z4808 u76 76)⟩,⟨⟨(R u84 Z904 84),(R Z5449 u100 100),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u71 Z2013 71),Z6060,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3547,Z7278,Z3547,Z3547⟩,(R Z4925 u100 100)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5035 u109 109) u127 127),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1208 u8 8) u20 20),(R Z5577 u93 93),(R (R Z1208 u8 8) u20 20),(R (R Z1208 u8 8) u20 20)⟩,⟨Z2596,Z6680,Z2596,Z2596⟩,⟨Z3864,(R Z7742 u28 28),Z3864,Z3864⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z5266 u102 102) u124 124),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1471 u30 30) u61 61),(R (R Z5675 u100 100) u107 107),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2878,Z6851,Z2878,Z2878⟩,(R (R Z4618 u107 107) u127 127)⟩,⟨⟨(R u71 Z733 71),(R Z5369 u102 102),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1706,(R (R Z5815 u107 107) u127 127),Z1706,Z1706⟩,⟨(R u126 Z3305 126),Z7121,(R u126 Z3305 126),(R u126 Z3305 126)⟩,(R (R Z4826 u76 76) u100 100)⟩,⟨⟨(R u84 Z998 84),(R (R Z5479 u107 107) u124 124),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R (R Z2079 u100 100) u102 102),Z6236,(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,⟨Z3613,Z7437,Z3613,Z3613⟩,Z4947⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z5196 u100 100),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u121 Z1271 121),(R (R Z5596 u100 100) u124 124),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u116 Z2649 116),Z6747,(R u116 Z2649 116),(R u116 Z2649 116)⟩,⟨(R (R Z4014 u76 76) u107 107),Z7800,(R (R Z4014 u76 76) u107 107),(R (R Z4014 u76 76) u107 107)⟩⟩,⟨⟨Z503,Z5303,Z503,Z503⟩,⟨(R u23 Z1562 23),(R (R Z5700 u100 100) u124 124),(R u23 Z1562 23),(R u23 Z1562 23)⟩,⟨Z2928,Z6909,Z2928,Z2928⟩,(R (R Z4740 u76 76) u102 102)⟩,⟨⟨(R (R (R Z783 u8 8) u15 15) u48 48),(R Z5407 u127 127),(R (R (R Z783 u8 8) u15 15) u48 48),(R (R (R Z783 u8 8) u15 15) u48 48)⟩,⟨(R (R Z1815 u100 100) u107 107),(R Z5855 u124 124),(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨Z3357,Z7195,Z3357,Z3357⟩,(R (R (R Z4851 u76 76) u102 102) u109 109)⟩,⟨⟨(R u116 (R u84 Z1015 84) 116),(R Z5504 u124 124),(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨(R Z2213 u44 44),Z6348,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3658,(R Z7502 u28 28),Z3658,Z3658⟩,(R (R Z4967 u93 93) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4991 u100 100) u102 102),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1103,(R (R Z5528 u93 93) u100 100),Z1103,Z1103⟩,⟨(R u112 Z2489 112),Z6472,(R u112 Z2489 112),(R u112 Z2489 112)⟩,⟨Z3763,Z7609,Z3763,Z3763⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z5224 u93 93) u102 102),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1340 u122 122),(R Z5629 u109 109),(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨Z2770,Z6790,Z2770,Z2770⟩,(R Z4218 u107 107)⟩,⟨⟨(R (R Z621 u5 5) u15 15),(R (R Z5331 u93 93) u107 107),(R (R Z621 u5 5) u15 15),(R (R Z621 u5 5) u15 15)⟩,⟨Z1639,(R (R Z5741 u102 102) u124 124),Z1639,Z1639⟩,⟨(R u57 Z3020 57),(R Z6995 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R (R Z4787 u76 76) u100 100)⟩,⟨⟨Z882,(R Z5434 u107 107),Z882,Z882⟩,⟨Z1925,Z5980,Z1925,Z1925⟩,⟨Z3445,(R Z7254 u28 28),Z3445,Z3445⟩,(R (R Z4896 u76 76) u124 124)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5021 u107 107) u109 109),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u23 (R u7 Z1139 7) 23),(R (R (R Z5558 u93 93) u107 107) u127 127),(R u23 (R u7 Z1139 7) 23),(R u23 (R u7 Z1139 7) 23)⟩,⟨(R u121 Z2548 121),(R Z6568 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3829,Z7698,Z3829,Z3829⟩⟩,⟨⟨(R u71 Z370 71),(R Z5246 u127 127),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1391,(R Z5651 u127 127),Z1391,Z1391⟩,⟨Z2836,Z6831,Z2836,Z2836⟩,(R Z4500 u100 100)⟩,⟨⟨Z680,(R Z5351 u127 127),Z680,Z680⟩,⟨(R u1 Z1666 1),(R Z5802 u107 107),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u126 Z3195 126),Z7073,(R u126 Z3195 126),(R u126 Z3195 126)⟩,(R (R Z4812 u76 76) u127 127)⟩,⟨⟨Z908,(R (R Z5453 u100 100) u127 127),Z908,Z908⟩,⟨(R u71 Z2021 71),Z6120,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3568,(R Z7322 u28 28),Z3568,Z3568⟩,Z4932⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5045 u124 124),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1223,(R (R Z5582 u93 93) u124 124),Z1223,Z1223⟩,⟨(R Z2611 u122 122),Z6719,(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3880,(R Z7749 u28 28),Z3880,Z3880⟩⟩,⟨⟨Z452,(R Z5281 u107 107),Z452,Z452⟩,⟨(R u126 Z1541 126),(R (R (R Z5679 u100 100) u107 107) u127 127),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R (R Z2901 u52 52) u54 54),Z6860,(R (R Z2901 u52 52) u54 54),(R (R Z2901 u52 52) u54 54)⟩,(R (R Z4644 u109 109) u124 124)⟩,⟨⟨(R u71 Z742 71),(R Z5384 u107 107),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u106 Z1746 106),(R (R Z5826 u109 109) u124 124),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z3319,(R Z7132 u28 28),Z3319,Z3319⟩,(R Z4834 u76 76)⟩,⟨⟨(R u84 Z1002 84),(R Z5485 u109 109),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6252,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨Z3617,(R Z7448 u28 28),Z3617,Z3617⟩,Z4953⟩⟩,⟨⟨⟨Z247,Z5203,Z247,Z247⟩,⟨Z1288,(R Z5602 u102 102),Z1288,Z1288⟩,⟨(R u116 (R u84 Z2696 84) 116),Z6755,(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩,(R (R Z4042 u76 76) u124 124)⟩,⟨⟨(R (R Z519 u3 3) u15 15),(R Z5309 u127 127),(R (R Z519 u3 3) u15 15),(R (R Z519 u3 3) u15 15)⟩,⟨Z1585,(R (R Z5706 u100 100) u127 127),Z1585,Z1585⟩,⟨(R u57 Z2946 57),(R Z6922 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R Z4747 u76 76)⟩,⟨⟨Z798,(R Z5414 u127 127),Z798,Z798⟩,⟨Z1822,(R Z5861 u127 127),Z1822,Z1822⟩,⟨Z3375,Z7204,Z3375,Z3375⟩,(R (R Z4856 u76 76) u102 102)⟩,⟨⟨(R u23 Z1025 23),(R (R Z5508 u124 124) u127 127),(R u23 Z1025 23),(R u23 Z1025 23)⟩,⟨(R u46 Z2299 46),(R Z6364 u28 28),(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨Z3670,Z7541,Z3670,Z3670⟩,(R Z4973 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4997 u100 100),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1112,(R (R (R Z5533 u93 93) u102 102) u107 107),Z1112,Z1112⟩,⟨(R u112 (R Z2504 u110 110) 112),(R Z6496 u28 28),(R u112 (R Z2504 u110 110) 112),(R u112 (R Z2504 u110 110) 112)⟩,⟨Z3780,(R Z7645 u28 28),Z3780,Z3780⟩⟩,⟨⟨(R u71 Z329 71),(R Z5231 u93 93),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1364 u28 28),Z5639,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u126 Z2807 126),Z6798,(R u126 Z2807 126),(R u126 Z2807 126)⟩,Z4292⟩,⟨⟨(R (R Z649 u93 93) u109 109),(R Z5336 u93 93),(R (R Z649 u93 93) u109 109),(R (R Z649 u93 93) u109 109)⟩,⟨Z1646,(R (R Z5745 u102 102) u124 124),Z1646,Z1646⟩,⟨(R u57 Z3030 57),Z7003,(R u57 Z3030 57),(R u57 Z3030 57)⟩,(R Z4794 u76 76)⟩,⟨⟨(R u84 Z892 84),Z5439,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1931,Z5996,Z1931,Z1931⟩,⟨Z3470,Z7260,Z3470,Z3470⟩,(R (R Z4900 u76 76) u127 127)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5026 u107 107),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u23 (R u7 Z1146 7) 23),(R (R Z5563 u93 93) u109 109),(R u23 (R u7 Z1146 7) 23),(R u23 (R u7 Z1146 7) 23)⟩,⟨Z2560,Z6584,Z2560,Z2560⟩,⟨Z3835,Z7709,Z3835,Z3835⟩⟩,⟨⟨(R u1 Z392 1),(R Z5253 u100 100),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u84 Z1422 84),(R (R Z5657 u100 100) u102 102),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2852,(R Z6839 u28 28),Z2852,Z2852⟩,(R Z4534 u102 102)⟩,⟨⟨Z689,(R Z5357 u100 100),Z689,Z689⟩,⟨(R u65 Z1692 65),(R (R Z5806 u107 107) u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u126 Z3203 126),Z7079,(R u126 Z3203 126),(R u126 Z3203 126)⟩,(R (R (R Z4817 u76 76) u93 93) u107 107)⟩,⟨⟨Z917,(R Z5459 u102 102),Z917,Z917⟩,⟨Z2030,Z6172,Z2030,Z2030⟩,⟨Z3575,Z7362,Z3575,Z3575⟩,Z4937⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z5051,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1228,(R (R (R Z5586 u93 93) u124 124) u127 127),Z1228,Z1228⟩,⟨(R Z2635 u52 52),Z6726,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3884,(R Z7756 u28 28),Z3884,Z3884⟩⟩,⟨⟨(R u106 Z476 106),(R Z5286 u109 109),(R u106 Z476 106),(R u106 Z476 106)⟩,⟨(R u126 Z1546 126),(R (R Z5684 u100 100) u109 109),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u116 Z2911 116),Z6888,(R u116 Z2911 116),(R u116 Z2911 116)⟩,(R Z4716 u124 124)⟩,⟨⟨(R u71 Z749 71),(R (R Z5389 u107 107) u127 127),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1767,(R (R Z5830 u109 109) u124 124),Z1767,Z1767⟩,⟨Z3335,Z7155,Z3335,Z3335⟩,(R (R (R Z4838 u76 76) u100 100) u102 102)⟩,⟨⟨(R u116 (R u84 Z1006 84) 116),Z5495,(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨(R u106 Z2171 106),Z6272,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z3641,Z7461,Z3641,Z3641⟩,(R Z4958 u109 109)⟩⟩,⟨⟨⟨(R (R Z270 u5 5) u8 8),(R Z5208 u93 93),(R (R Z270 u5 5) u8 8),(R (R Z270 u5 5) u8 8)⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R Z5606 u102 102) u124 124),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2719,Z6761,Z2719,Z2719⟩,Z4064⟩,⟨⟨(R Z545 u107 107),Z5314,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R (R Z1604 u87 87) u127 127),(R (R Z5720 u102 102) u107 107),(R (R Z1604 u87 87) u127 127),(R (R Z1604 u87 87) u127 127)⟩,⟨(R u121 Z2955 121),Z6937,(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z4768 u76 76)⟩,⟨⟨(R Z805 u76 76),(R (R Z5419 u93 93) u100 100),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R (R Z1843 u44 44) u52 52),(R Z5866 u124 124),(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,⟨Z3415,Z7219,Z3415,Z3415⟩,(R (R Z4873 u76 76) u107 107)⟩,⟨⟨Z1056,(R (R Z5513 u93 93) u109 109),Z1056,Z1056⟩,⟨(R u62 (R u46 Z2356 46) 62),Z6408,(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,⟨Z3691,Z7579,Z3691,Z3691⟩,(R (R Z4977 u93 93) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z4983 u109 109),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1076,(R (R Z5519 u93 93) u124 124),Z1076,Z1076⟩,⟨Z2413,Z6432,Z2413,Z2413⟩,⟨Z3719,(R Z7591 u28 28),Z3719,Z3719⟩⟩,⟨⟨(R Z295 u102 102),Z5216,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1322,(R Z5621 u107 107),Z1322,Z1322⟩,⟨Z2746,Z6780,Z2746,Z2746⟩,Z4100⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z5321,(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5726 u102 102) u109 109),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2960 121),Z6974,(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R Z4778 u76 76)⟩,⟨⟨(R u65 Z845 65),(R Z5426 u93 93),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R Z1893 u5 5) u39 39),(R (R Z5871 u124 124) u127 127),(R (R Z1893 u5 5) u39 39),(R (R Z1893 u5 5) u39 39)⟩,⟨Z3427,Z7229,Z3427,Z3427⟩,(R Z4889 u76 76)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z5004 u102 102) u109 109),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1125,(R (R Z5539 u93 93) u102 102),Z1125,Z1125⟩,⟨(R u57 Z2518 57),Z6524,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3803,Z7659,Z3803,Z3803⟩⟩,⟨⟨(R u71 Z363 71),(R Z5236 u102 102),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1379,Z5644,Z1379,Z1379⟩,⟨Z2825,Z6813,Z2825,Z2825⟩,(R Z4408 u93 93)⟩,⟨⟨Z654,(R Z5341 u102 102),Z654,Z654⟩,⟨Z1654,(R (R Z5750 u102 102) u124 124),Z1654,Z1654⟩,⟨(R u121 Z3059 121),Z7046,(R u121 Z3059 121),(R u121 Z3059 121)⟩,(R (R Z4801 u76 76) u100 100)⟩,⟨⟨(R u84 Z901 84),(R (R Z5445 u100 100) u107 107),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u71 Z2007 71),Z6048,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3505,Z7271,Z3505,Z3505⟩,Z4922⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5032 u109 109),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u23 Z1186 23),(R Z5574 u93 93),(R u23 Z1186 23),(R u23 Z1186 23)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z6652,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3861,(R Z7738 u28 28),Z3861,Z3861⟩⟩,⟨⟨(R u65 Z424 65),(R Z5263 u102 102),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1461,(R (R (R Z5662 u100 100) u102 102) u127 127),Z1461,Z1461⟩,⟨(R (R Z2875 u87 87) u127 127),(R Z6847 u28 28),(R (R Z2875 u87 87) u127 127),(R (R Z2875 u87 87) u127 127)⟩,(R Z4602 u107 107)⟩,⟨⟨(R Z702 u110 110),(R (R Z5365 u102 102) u109 109),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨(R u65 Z1701 65),(R (R Z5812 u107 107) u124 124),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R Z3233 u61 61) u64 64),Z7102,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩,(R (R Z4823 u76 76) u93 93)⟩,⟨⟨(R u84 Z952 84),(R Z5475 u107 107),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R (R (R Z2055 u8 8) u39 39) u48 48),Z6200,(R (R (R Z2055 u8 8) u39 39) u48 48),(R (R (R Z2055 u8 8) u39 39) u48 48)⟩,⟨Z3593,Z7418,Z3593,Z3593⟩,(R Z4943 u107 107)⟩⟩,⟨⟨⟨(R (R (R Z166 u3 3) u8 8) u20 20),(R (R Z5056 u124 124) u127 127),(R (R (R Z166 u3 3) u8 8) u20 20),(R (R (R Z166 u3 3) u8 8) u20 20)⟩,⟨(R u57 Z1248 57),(R Z5593 u100 100),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u116 Z2645 116),Z6740,(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨(R (R Z3994 u76 76) u93 93),Z7777,(R (R Z3994 u76 76) u93 93),(R (R Z3994 u76 76) u93 93)⟩⟩,⟨⟨(R Z487 u76 76),Z5300,(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1557,(R (R Z5697 u100 100) u127 127),Z1557,Z1557⟩,⟨(R u116 Z2921 116),Z6905,(R u116 Z2921 116),(R u116 Z2921 116)⟩,(R Z4735 u76 76)⟩,⟨⟨(R (R Z779 u8 8) u15 15),(R (R Z5395 u109 109) u124 124),(R (R Z779 u8 8) u15 15),(R (R Z779 u8 8) u15 15)⟩,⟨(R (R Z1791 u3 3) u39 39),(R (R Z5835 u109 109) u124 124),(R (R Z1791 u3 3) u39 39),(R (R Z1791 u3 3) u39 39)⟩,⟨Z3352,Z7191,Z3352,Z3352⟩,(R (R Z4845 u76 76) u100 100)⟩,⟨⟨(R u116 (R u84 Z1012 84) 116),Z5500,(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨Z2209,Z6308,Z2209,Z2209⟩,⟨Z3651,Z7471,Z3651,Z3651⟩,(R Z4964 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4988,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1088,(R (R (R Z5524 u93 93) u100 100) u109 109),Z1088,Z1088⟩,⟨(R u112 (R u108 Z2485 108) 112),(R Z6456 u28 28),(R u112 (R u108 Z2485 108) 112),(R u112 (R u108 Z2485 108) 112)⟩,⟨Z3752,Z7598,Z3752,Z3752⟩⟩,⟨⟨(R u71 Z318 71),(R Z5221 u127 127),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1337 u122 122),(R Z5626 u109 109),(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨Z2766,Z6786,Z2766,Z2766⟩,(R Z4200 u93 93)⟩,⟨⟨Z605,(R Z5327 u93 93),Z605,Z605⟩,⟨Z1635,(R (R (R Z5730 u102 102) u109 109) u124 124),Z1635,Z1635⟩,⟨(R (R u121 Z2964 121) u122 122),(R Z6992 u28 28),(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩,(R (R Z4782 u76 76) u124 124)⟩,⟨⟨(R u65 Z856 65),(R (R Z5430 u93 93) u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R Z1921 u102 102) u109 109),Z5968,(R (R Z1921 u102 102) u109 109),(R (R Z1921 u102 102) u109 109)⟩,⟨Z3439,(R Z7249 u28 28),Z3439,Z3439⟩,(R (R Z4893 u76 76) u127 127)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5009 u102 102),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u23 (R u7 Z1132 7) 23),(R (R Z5553 u93 93) u107 107),(R u23 (R u7 Z1132 7) 23),(R u23 (R u7 Z1132 7) 23)⟩,⟨(R u121 Z2542 121),(R Z6548 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3826,(R Z7690 u28 28),Z3826,Z3826⟩⟩,⟨⟨(R u71 Z367 71),Z5243,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1388,(R Z5648 u124 124),Z1388,Z1388⟩,⟨Z2830,Z6821,Z2830,Z2830⟩,(R (R Z4472 u100 100) u102 102)⟩,⟨⟨(R u46 Z661 46),Z5347,(R u46 Z661 46),(R u46 Z661 46)⟩,⟨Z1658,(R (R Z5793 u107 107) u109 109),Z1658,Z1658⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R Z7058 u28 28),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩,(R Z4809 u76 76)⟩,⟨⟨(R u84 Z905 84),(R Z5450 u100 100),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u71 Z2016 71),(R Z6064 u28 28),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3563,(R Z7297 u28 28),Z3563,Z3563⟩,(R Z4926 u102 102)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5042,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z1219 84),(R Z5578 u93 93),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u116 Z2598 116),Z6688,(R u116 Z2598 116),(R u116 Z2598 116)⟩,⟨Z3866,(R Z7743 u28 28),Z3866,Z3866⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z5267 u102 102) u127 127),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z5676 u100 100) u107 107),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2888,Z6853,Z2888,Z2888⟩,(R Z4628 u109 109)⟩,⟨⟨(R u71 Z736 71),(R Z5370 u102 102),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1712,(R (R (R Z5816 u107 107) u124 124) u127 127),Z1712,Z1712⟩,⟨(R u126 (R u112 Z3306 112) 126),(R Z7128 u28 28),(R u126 (R u112 Z3306 112) 126),(R u126 (R u112 Z3306 112) 126)⟩,(R (R Z4827 u76 76) u102 102)⟩,⟨⟨(R u84 Z999 84),(R (R Z5480 u107 107) u127 127),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z2083,Z6240,Z2083,Z2083⟩,⟨Z3614,(R Z7444 u28 28),Z3614,Z3614⟩,Z4949⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z5197 u102 102),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u121 Z1276 121),(R (R Z5597 u100 100) u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2658,Z6751,Z2658,Z2658⟩,⟨(R Z4026 u76 76),Z7809,(R Z4026 u76 76),(R Z4026 u76 76)⟩⟩,⟨⟨Z509,(R Z5305 u124 124),Z509,Z509⟩,⟨(R u23 Z1564 23),(R (R Z5701 u100 100) u127 127),(R u23 Z1564 23),(R u23 Z1564 23)⟩,⟨(R u57 Z2939 57),Z6911,(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R (R Z4743 u76 76) u109 109)⟩,⟨⟨Z787,Z5409,Z787,Z787⟩,⟨(R (R Z1816 u100 100) u107 107),Z5857,(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨Z3359,Z7197,Z3359,Z3359⟩,(R (R Z4853 u76 76) u102 102)⟩,⟨⟨(R u116 (R u84 Z1016 84) 116),(R Z5505 u127 127),(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨(R Z2214 u44 44),Z6352,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3661,(R Z7512 u28 28),Z3661,Z3661⟩,(R (R Z4968 u93 93) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4993 u100 100) u107 107),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1105,(R (R Z5529 u93 93) u100 100),Z1105,Z1105⟩,⟨(R u112 (R u108 Z2497 108) 112),Z6476,(R u112 (R u108 Z2497 108) 112),(R u112 (R u108 Z2497 108) 112)⟩,⟨Z3775,Z7613,Z3775,Z3775⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z5226 u93 93) u107 107),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1341,(R (R Z5630 u109 109) u124 124),Z1341,Z1341⟩,⟨Z2771,Z6794,Z2771,Z2771⟩,Z4240⟩,⟨⟨Z626,(R (R Z5332 u93 93) u109 109),Z626,Z626⟩,⟨Z1640,(R (R Z5742 u102 102) u127 127),Z1640,Z1640⟩,⟨(R u57 Z3021 57),(R Z6996 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R (R Z4788 u76 76) u102 102)⟩,⟨⟨Z884,(R Z5435 u109 109),Z884,Z884⟩,⟨(R u46 Z1926 46),Z5984,(R u46 Z1926 46),(R u46 Z1926 46)⟩,⟨Z3446,(R Z7256 u28 28),Z3446,Z3446⟩,(R (R Z4897 u76 76) u127 127)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5023 u107 107),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u23 (R u7 Z1141 7) 23),(R (R Z5560 u93 93) u109 109),(R u23 (R u7 Z1141 7) 23),(R u23 (R u7 Z1141 7) 23)⟩,⟨(R u121 Z2550 121),Z6572,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3830,Z7704,Z3830,Z3830⟩⟩,⟨⟨Z386,(R (R Z5247 u100 100) u102 102),Z386,Z386⟩,⟨Z1392,(R (R Z5652 u124 124) u127 127),Z1392,Z1392⟩,⟨(R u23 Z2838 23),Z6832,(R u23 Z2838 23),(R u23 Z2838 23)⟩,(R (R Z4518 u102 102) u107 107)⟩,⟨⟨Z683,(R (R Z5352 u100 100) u102 102),Z683,Z683⟩,⟨(R u1 Z1668 1),(R Z5803 u107 107),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u126 Z3197 126),Z7074,(R u126 Z3197 126),(R u126 Z3197 126)⟩,(R (R Z4813 u76 76) u93 93)⟩,⟨⟨Z909,(R (R Z5455 u102 102) u107 107),Z909,Z909⟩,⟨(R u71 Z2022 71),Z6124,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3570,Z7346,Z3570,Z3570⟩,Z4934⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z5046 u127 127),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z1225 84),(R (R Z5583 u93 93) u127 127),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2613,Z6720,Z2613,Z2613⟩,⟨Z3881,(R Z7751 u28 28),Z3881,Z3881⟩⟩,⟨⟨(R Z462 u42 42),(R Z5282 u107 107),(R Z462 u42 42),(R Z462 u42 42)⟩,⟨(R u126 Z1542 126),(R (R Z5681 u100 100) u109 109),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z6866,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩,(R (R Z4648 u109 109) u127 127)⟩,⟨⟨(R u71 Z745 71),(R Z5385 u107 107),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u106 Z1758 106),(R (R Z5827 u109 109) u127 127),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨Z3321,Z7145,Z3321,Z3321⟩,(R Z4835 u76 76)⟩,⟨⟨(R u116 (R u84 Z1003 84) 116),(R (R Z5486 u109 109) u124 124),(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z6256 u28 28),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨Z3619,(R Z7450 u28 28),Z3619,Z3619⟩,(R Z4954 u100 100)⟩⟩,⟨⟨⟨Z267,Z5205,Z267,Z267⟩,⟨Z1296,(R Z5603 u102 102),Z1296,Z1296⟩,⟨(R u116 (R u84 Z2699 84) 116),Z6756,(R u116 (R u84 Z2699 84) 116),(R u116 (R u84 Z2699 84) 116)⟩,(R (R Z4046 u76 76) u127 127)⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R Z5310 u124 124),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R (R Z1600 u87 87) u93 93),(R (R (R Z5707 u100 100) u124 124) u127 127),(R (R Z1600 u87 87) u93 93),(R (R Z1600 u87 87) u93 93)⟩,⟨(R u57 Z2947 57),Z6923,(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4748 u76 76)⟩,⟨⟨(R u112 Z799 112),(R Z5415 u124 124),(R u112 Z799 112),(R u112 Z799 112)⟩,⟨Z1825,(R (R Z5862 u124 124) u127 127),Z1825,Z1825⟩,⟨Z3376,(R Z7205 u28 28),Z3376,Z3376⟩,(R (R (R Z4857 u76 76) u102 102) u124 124)⟩,⟨⟨(R u23 Z1027 23),(R (R Z5509 u93 93) u100 100),(R u23 Z1027 23),(R u23 Z1027 23)⟩,⟨(R u46 Z2304 46),Z6368,(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3672,Z7558,Z3672,Z3672⟩,(R Z4974 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4998 u100 100),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1114,(R (R (R Z5534 u93 93) u102 102) u109 109),Z1114,Z1114⟩,⟨Z2507,Z6500,Z2507,Z2507⟩,⟨Z3782,(R Z7646 u28 28),Z3782,Z3782⟩⟩,⟨⟨(R u71 Z331 71),(R Z5232 u93 93),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1365 u28 28),Z5640,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u126 Z2809 126),Z6807,(R u126 Z2809 126),(R u126 Z2809 126)⟩,Z4356⟩,⟨⟨(R (R Z650 u93 93) u109 109),(R Z5337 u93 93),(R (R Z650 u93 93) u109 109),(R (R Z650 u93 93) u109 109)⟩,⟨Z1649,(R (R Z5746 u102 102) u127 127),Z1649,Z1649⟩,⟨(R u57 Z3031 57),Z7010,(R u57 Z3031 57),(R u57 Z3031 57)⟩,(R Z4796 u76 76)⟩,⟨⟨(R u84 Z894 84),Z5440,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u46 Z1933 46),Z6008,(R u46 Z1933 46),(R u46 Z1933 46)⟩,⟨Z3471,Z7265,Z3471,Z3471⟩,(R (R Z4901 u76 76) u124 124)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5027 u107 107) u124 124),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u23 (R u7 Z1148 7) 23),(R (R (R Z5564 u93 93) u109 109) u124 124),(R u23 (R u7 Z1148 7) 23),(R u23 (R u7 Z1148 7) 23)⟩,⟨Z2570,Z6592,Z2570,Z2570⟩,⟨Z3854,Z7713,Z3854,Z3854⟩⟩,⟨⟨(R u1 Z398 1),(R Z5254 u100 100),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u84 Z1425 84),(R (R Z5658 u100 100) u102 102),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2854,(R Z6840 u28 28),Z2854,Z2854⟩,(R Z4540 u102 102)⟩,⟨⟨Z692,(R Z5358 u100 100),Z692,Z692⟩,⟨(R u65 Z1694 65),(R Z5807 u107 107),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u126 Z3208 126),Z7083,(R u126 Z3208 126),(R u126 Z3208 126)⟩,(R (R (R Z4818 u76 76) u93 93) u109 109)⟩,⟨⟨(R u23 Z928 23),(R Z5460 u102 102),(R u23 Z928 23),(R u23 Z928 23)⟩,⟨Z2042,Z6184,Z2042,Z2042⟩,⟨Z3578,Z7406,Z3578,Z3578⟩,(R Z4938 u93 93)⟩⟩,⟨⟨⟨Z141,(R Z5052 u124 124),Z141,Z141⟩,⟨(R Z1232 u87 87),(R (R Z5587 u100 100) u102 102),(R Z1232 u87 87),(R Z1232 u87 87)⟩,⟨(R Z2637 u52 52),Z6731,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3886,(R Z7762 u28 28),Z3886,Z3886⟩⟩,⟨⟨Z483,(R Z5288 u109 109),Z483,Z483⟩,⟨(R Z1547 u93 93),(R (R (R Z5685 u100 100) u109 109) u124 124),(R Z1547 u93 93),(R Z1547 u93 93)⟩,⟨Z2914,Z6890,Z2914,Z2914⟩,(R Z4720 u127 127)⟩,⟨⟨(R u71 Z751 71),(R Z5391 u109 109),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1773,(R (R Z5831 u109 109) u127 127),Z1773,Z1773⟩,⟨Z3337,Z7164,Z3337,Z3337⟩,(R (R (R Z4840 u76 76) u100 100) u107 107)⟩,⟨⟨(R u84 Z1008 84),Z5496,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u108 (R u106 Z2177 106) 108),Z6276,(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,⟨Z3642,Z7463,Z3642,Z3642⟩,Z4960⟩⟩,⟨⟨⟨(R (R Z271 u5 5) u8 8),Z5209,(R (R Z271 u5 5) u8 8),(R (R Z271 u5 5) u8 8)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R Z5607 u102 102) u127 127),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2735,Z6764,Z2735,Z2735⟩,(R Z4076 u100 100)⟩,⟨⟨Z547,(R Z5315 u100 100),Z547,Z547⟩,⟨(R (R (R Z1605 u87 87) u93 93) u127 127),(R (R Z5721 u102 102) u107 107),(R (R (R Z1605 u87 87) u93 93) u127 127),(R (R (R Z1605 u87 87) u93 93) u127 127)⟩,⟨(R u121 Z2956 121),Z6939,(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R Z4769 u76 76)⟩,⟨⟨(R u1 Z814 1),(R (R Z5420 u93 93) u102 102),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1844 u44 44) u52 52),(R Z5867 u127 127),(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨Z3417,Z7220,Z3417,Z3417⟩,(R (R (R Z4874 u76 76) u107 107) u124 124)⟩,⟨⟨(R (R Z1070 u87 87) u93 93),(R Z5515 u93 93),(R (R Z1070 u87 87) u93 93),(R (R Z1070 u87 87) u93 93)⟩,⟨(R u62 (R u46 Z2358 46) 62),(R Z6412 u28 28),(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,⟨Z3692,Z7581,Z3692,Z3692⟩,(R (R Z4978 u93 93) u127 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27325 ok27325)
