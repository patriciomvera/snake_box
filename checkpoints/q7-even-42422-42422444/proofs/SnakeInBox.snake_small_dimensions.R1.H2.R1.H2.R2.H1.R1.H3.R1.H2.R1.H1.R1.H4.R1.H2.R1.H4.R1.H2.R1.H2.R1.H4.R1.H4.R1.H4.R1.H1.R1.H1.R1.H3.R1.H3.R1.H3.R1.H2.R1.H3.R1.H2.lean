import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H3_R1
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
private def s25858 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3424567) (lf 57349) (lf 57349)) (node (lf 14966841503) (lf 1080949679992766492) (lf 14966841503) (lf 14966841503)) (node (lf 1548461) (lf 1103473177297993736) (lf 1548461) (lf 1548461)) (node (lf 131407143526599) (lf 1071957877390688292) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 614411) (lf 3416479) (lf 614411) (lf 614411)) (node (lf 10846928735012479320070) (lf 864790089602433076) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1613893) (lf 7453151213295266594824) (lf 1613893) (lf 1613893)) (node (lf 132507192090855) (lf 909834882237677636) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 14161191059) (lf 125351037075467) (lf 14161191059) (lf 14161191059)) (node (lf 3288719399) (lf 9150611981338590085174) (lf 3288719399) (lf 3288719399)) (node (lf 7449731143) (lf 7305604284502109274124) (lf 7449731143) (lf 7449731143)) (lf 7986798679)) (node (node (lf 10268893321) (lf 83568521478168) (lf 10268893321) (lf 10268893321)) (node (lf 101716973740181) (lf 1144046255204073548) (lf 101716973740181) (lf 101716973740181)) (node (lf 745557) (lf 999880487445594132) (lf 745557) (lf 745557)) (lf 3227913))) (node (node (node (lf 1204359) (lf 3195211) (lf 1204359) (lf 1204359)) (node (lf 10805813401) (lf 810742496564248620) (lf 10805813401) (lf 10805813401)) (node (lf 11732696719070564040734) (lf 134702523645972) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 8121098343) (lf 101166210482214) (lf 8121098343) (lf 8121098343))) (node (node (lf 774704907278172292) (lf 819740897712504843) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 12416589989) (lf 981883680853753908) (lf 12416589989) (lf 12416589989)) (node (lf 127008023109831) (lf 828752500516749320) (lf 127008023109831) (lf 127008023109831)) (lf 9372026984762366017742)) (node (node (lf 99516071190675) (lf 136347495596043) (lf 99516071190675) (lf 99516071190675)) (node (lf 12819226791) (lf 1035933474257272896) (lf 12819226791) (lf 12819226791)) (node (lf 6107586627) (lf 828753600296828940) (lf 6107586627) (lf 6107586627)) (lf 17249018041)) (node (node (lf 87421711769747) (lf 1143997876692221976) (lf 87421711769747) (lf 87421711769747)) (node (lf 105015777091735) (lf 1053967664244621396) (lf 105015777091735) (lf 105015777091735)) (node (lf 17114587355) (lf 909828289865531414) (lf 17114587355) (lf 17114587355)) (lf 3227927))) (node (node (node (lf 2483200005) (lf 3342687) (lf 2483200005) (lf 2483200005)) (node (lf 11476967587) (lf 981879282807177260) (lf 11476967587) (lf 11476967587)) (node (lf 1581121) (lf 1103512761596231716) (lf 1581121) (lf 1581121)) (node (lf 131407546245291) (lf 882798990822244394) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 1433735) (lf 94563637493771) (lf 1433735) (lf 1433735)) (node (lf 11611234467) (lf 8855473082258443518004) (lf 11611234467) (lf 11611234467)) (node (lf 1663051) (lf 855758701360300040) (lf 1663051) (lf 1663051)) (lf 1153054011731837104)) (node (node (lf 84023517438318590189256710) (lf 7084252369413516525592) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 132503030849709) (lf 119852807913548) (lf 132503030849709) (lf 132503030849709)) (node (lf 12618104422856248573974) (lf 1071957875780075532) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 140204310388959)) (node (node (lf 10477894764999764770828) (lf 810733699934355484) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 12953526455) (lf 8855419057754612645974) (lf 12953526455) (lf 12953526455)) (node (lf 2105505) (lf 765696604417376282) (lf 2105505) (lf 2105505)) (lf 3277089))) (node (node (node (lf 319495) (lf 3342703) (lf 319495) (lf 319495)) (node (lf 11611185315) (lf 9150548925446248644652) (lf 11611185315) (lf 11611185315)) (node (lf 9445602264933595480224) (lf 1103490773510832196) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 1080994218402152620) (lf 107764488208452) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 9731940489) (lf 100064618512438) (lf 9731940489) (lf 9731940489)) (node (lf 97318390292621) (lf 963870381587464246) (lf 97318390292621) (lf 97318390292621)) (node (lf 44535388921925) (lf 7010429357724455305228) (lf 44535388921925) (lf 44535388921925)) (lf 2023603)) (node (node (lf 18143619768341) (lf 6715425574329711493144) (lf 18143619768341) (lf 18143619768341)) (node (lf 3691421747) (lf 1080983764853276748) (lf 3691421747) (lf 3691421747)) (node (lf 16711868569) (lf 6272631656766815633428) (lf 16711868569) (lf 16711868569)) (lf 17248952513)) (node (node (lf 6375612447) (lf 864776895999770652) (lf 6375612447) (lf 6375612447)) (node (lf 12819341491) (lf 8855473108646722584676) (lf 12819341491) (lf 12819341491)) (node (lf 6778560549) (lf 891800692518862880) (lf 6778560549) (lf 6778560549)) (lf 3440941)))) (node (node (node (node (lf 286727) (lf 3326271) (lf 286727) (lf 286727)) (node (lf 35736342700049) (lf 8412697168098940895260) (lf 35736342700049) (lf 35736342700049)) (node (lf 12953559197) (lf 1103490769484300296) (lf 12953559197) (lf 12953559197)) (node (lf 135805726941351) (lf 882795692287361060) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 1663115) (lf 3441023) (lf 1663115) (lf 1663115)) (node (lf 15503515811) (lf 8855301945472603127860) (lf 15503515811) (lf 15503515811)) (node (lf 6778691653) (lf 7231799291609604079624) (lf 6778691653) (lf 6778691653)) (lf 140203907735783)) (node (node (lf 12013756563) (lf 136347495530507) (lf 12013756563) (lf 12013756563)) (node (lf 4228243499) (lf 9150639002936354357302) (lf 4228243499) (lf 4228243499)) (node (lf 16040714443) (lf 6493974566855176880140) (lf 16040714443) (lf 16040714443)) (lf 16712130791)) (node (node (lf 10805780629) (lf 1035911484024651800) (lf 10805780629) (lf 10805780629)) (node (lf 9002839869819446395028) (lf 1035945568885194836) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 696349) (lf 720658409120333846) (lf 696349) (lf 696349)) (lf 3260685))) (node (node (node (lf 1597579) (lf 3375445) (lf 1597579) (lf 1597579)) (node (lf 106113677861009) (lf 819749695282135084) (lf 106113677861009) (lf 106113677861009)) (node (lf 17114341567) (lf 1103478675795738646) (lf 17114341567) (lf 17114341567)) (node (lf 925797) (lf 7453340380972290916390) (lf 925797) (lf 925797))) (node (node (lf 647179) (lf 85767544340487) (lf 647179) (lf 647179)) (node (lf 828759099600830600) (lf 1080962874132299828) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 1035945575865442438) (lf 828755799051681800) (lf 1035945575865442438) (lf 1035945575865442438)) (lf 9372026984762097385646)) (node (node (lf 99516071190661) (lf 1026940568519524359) (lf 99516071190661) (lf 99516071190661)) (node (lf 1450033) (lf 1144019866924777536) (lf 1450033) (lf 1450033)) (node (lf 14698569923) (lf 7231889365801174908940) (lf 14698569923) (lf 14698569923)) (lf 2105533)) (node (node (lf 120407060603027) (lf 9371972893730832941080) (lf 120407060603027) (lf 120407060603027)) (node (lf 105015642742935) (lf 1053968763756265556) (lf 105015642742935) (lf 105015642742935)) (node (lf 14967038111) (lf 7453367393773962166294) (lf 14967038111) (lf 14967038111)) (lf 3424537))) (node (node (node (lf 10000343173) (lf 3424613) (lf 10000343173) (lf 10000343173)) (node (lf 12013854883) (lf 1116987273641558060) (lf 12013854883) (lf 12013854883)) (node (lf 175926222913568) (lf 1103490771497566246) (lf 175926222913568) (lf 175926222913568)) (node (lf 131407411765419) (lf 855780691592855600) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 1695919) (lf 1144008871808172043) (lf 1695919) (lf 1695919)) (node (lf 15771984035) (lf 9372026952319524274228) (lf 15771984035) (lf 15771984035)) (node (lf 99740291179273090748661770) (lf 8191237149027105013768) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 974931)) (node (node (lf 118207768879251) (lf 8412417942723020161048) (lf 118207768879251) (lf 118207768879251)) (node (lf 12953460909) (lf 131948912214092) (lf 12953460909) (lf 12953460909)) (node (lf 14967038103) (lf 7305793435686459179020) (lf 14967038103) (lf 14967038103)) (lf 1153061708850118878)) (node (node (lf 86322065875085) (lf 8486313007608072929308) (lf 86322065875085) (lf 86322065875085)) (node (lf 16711622839) (lf 8855473100950141190230) (lf 16711622839) (lf 16711622839)) (node (lf 7181475939) (lf 855768596964950042) (lf 7181475939) (lf 7181475939)) (lf 3309861))) (node (node (node (lf 1368199) (lf 3359091) (lf 1368199) (lf 1368199)) (node (lf 12148121765) (lf 9150611975841031946284) (lf 12148121765) (lf 12148121765)) (node (lf 5033730115) (lf 5460866824533992112136) (lf 5033730115) (lf 5033730115)) (node (lf 62129856929839) (lf 111063023091786) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 11879456905) (lf 1080963973643681803) (lf 11879456905) (lf 11879456905)) (node (lf 97318390243469) (lf 1053942375477051446) (lf 97318390243469) (lf 97318390243469)) (node (lf 5436448837) (lf 666609716033650700) (lf 5436448837) (lf 5436448837)) (lf 1108019663920054450)) (node (node (lf 1261025489527685140) (lf 8412526029114077249560) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 12148170915) (lf 1053967664244621388) (lf 12148170915) (lf 12148170915)) (node (lf 6376087635) (lf 6494019607249497178132) (lf 6376087635) (lf 6376087635)) (lf 3227907)) (node (node (lf 4228112407) (lf 963856087936237596) (lf 4228112407) (lf 4228112407)) (node (lf 12684976283) (lf 9150639028225121796196) (lf 12684976283) (lf 12684976283)) (node (lf 1099008066820260036) (lf 6494019616045590200356) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3211569)))) (node (node (node (node (lf 548899) (lf 3440961) (lf 548899) (lf 548899)) (node (lf 10625612834976808763408) (lf 9371972895929856196636) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 1564735) (lf 1103472078054785036) (lf 1564735) (lf 1564735)) (node (lf 1108016365720846502) (lf 828755801064947750) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 81000834017446539126980612) (lf 702645106632753163) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 127005875298467) (lf 981883680853688372) (lf 127005875298467) (lf 127005875298467)) (node (lf 125357547602052) (lf 693629114774667272) (lf 125357547602052) (lf 125357547602052)) (lf 140203907735727)) (node (node (lf 46730922074131) (lf 119852807913483) (lf 46730922074131) (lf 46730922074131)) (node (lf 7449600047) (lf 105558754033728) (lf 7449600047) (lf 7449600047)) (node (lf 7583965261) (lf 6125057699778824273932) (lf 7583965261) (lf 7583965261)) (lf 17114783959)) (node (node (lf 101715631349897) (lf 1143997876692156440) (lf 101715631349897) (lf 101715631349897)) (node (lf 34638307581975) (lf 1144031961552699476) (lf 34638307581975) (lf 34638307581975)) (node (lf 69825364451407) (lf 738672807629848598) (lf 69825364451407) (lf 69825364451407)) (lf 3244303))) (node (node (node (lf 7158066364012550996100) (lf 3539285) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 7084274890716363292816) (lf 9150404810258172526636) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 12819292335) (lf 134702523744288) (lf 12819292335) (lf 12819292335)) (node (lf 1925227) (lf 7231916403891613597738) (lf 1925227) (lf 1925227))) (node (node (lf 81605370723245044590002182) (lf 1026906483658555399) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 101166882275464) (lf 8855401024664405458996) (lf 101166882275464) (lf 101166882275464)) (node (lf 4765294601) (lf 792708306576998408) (lf 4765294601) (lf 4765294601)) (lf 7584210993)) (node (node (lf 810731505810817156) (lf 1035953265466703879) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 35737416605713) (lf 8855464081656258527296) (lf 35737416605713) (lf 35737416605713)) (node (lf 5704818709) (lf 7010555458514021908492) (lf 5704818709) (lf 5704818709)) (lf 140753864851644)) (node (node (lf 14698111123) (lf 9150666008041444212760) (lf 14698111123) (lf 14698111123)) (node (lf 9076653869361651925142) (lf 1080992560946430036) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 140202699612375) (lf 1071939182068891670) (lf 140202699612375) (lf 140202699612375)) (lf 3277083))) (node (node (node (lf 11074117765) (lf 3228009) (lf 11074117765) (lf 11074117765)) (node (lf 8338730055520019054755) (lf 1026915279752036396) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 106115691389089) (lf 1103490771766001706) (lf 106115691389089) (lf 106115691389089)) (node (lf 1062978719843958954) (lf 909823887121399856) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 2214731789) (lf 98961684070411) (lf 2214731789) (lf 2214731789)) (node (lf 26941055131661) (lf 100061195894838) (lf 26941055131661) (lf 26941055131661)) (node (lf 129206509461699) (lf 5534689831825006821388) (lf 129206509461699) (lf 129206509461699)) (lf 679987)) (node (node (lf 118208171532435) (lf 9371648634557661675544) (lf 118208171532435) (lf 118208171532435)) (node (lf 132504104607917) (lf 1026938369496236108) (lf 132504104607917) (lf 132504104607917)) (node (lf 122609976631447) (lf 828744804740546580) (lf 122609976631447) (lf 122609976631447)) (lf 17249067257)) (node (node (lf 846764701413228692) (lf 819740899189112860) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 136902151184565) (lf 9372062999808240975958) (lf 136902151184565) (lf 136902151184565)) (node (lf 15369789635) (lf 828753601639006240) (lf 15369789635) (lf 15369789635)) (lf 3260711))) (node (node (node (lf 9739988966106397196292) (lf 3252619) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 15369412773) (lf 7084369478396991160372) (lf 15369412773) (lf 15369412773)) (node (lf 14161584323) (lf 828739306377019400) (lf 14161584323) (lf 14161584323)) (node (lf 69826438324271) (lf 7305793463174249873470) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 1543675923) (lf 105558753935371) (lf 1543675923) (lf 1543675923)) (node (lf 6936768500368374268044) (lf 9150548930943806783542) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 5436465227) (lf 6272568601973985820684) (lf 5436465227) (lf 5436465227)) (lf 2023543)) (node (node (lf 88520954929301) (lf 9371756720948718764056) (lf 88520954929301) (lf 88520954929301)) (node (lf 12282388627) (lf 1053968763756265548) (lf 12282388627) (lf 12282388627)) (node (lf 122610245066955) (lf 909828289731313684) (lf 122610245066955) (lf 122610245066955)) (lf 3350935)) (node (node (lf 10805829783) (lf 1053928081825824796) (lf 10805829783) (lf 10805829783)) (node (lf 12013887643) (lf 9150639029324633423974) (lf 12013887643) (lf 12013887643)) (node (lf 1099008066820014244) (lf 765702101975515172) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3375413)))) (node (node (node (node (lf 1204357) (lf 3211591) (lf 1204357) (lf 1204357)) (node (lf 106113677910169) (lf 9150638988642703196188) (lf 106113677910169) (lf 106113677910169)) (node (lf 69823216672815) (lf 1103489670241091596) (lf 69823216672815) (lf 69823216672815)) (node (lf 9076870067985174806694) (lf 855785095410728998) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 6346382602072256233604) (lf 83568521052171) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11208532105) (lf 1080962874132234292) (lf 11208532105) (lf 11208532105)) (node (lf 6912925767) (lf 7305631303900850290696) (lf 6912925767) (lf 6912925767)) (lf 140203773485263)) (node (node (lf 46732801155093) (lf 126450682986507) (lf 46732801155093) (lf 46732801155093)) (node (lf 16040468655) (lf 1116998268757835840) (lf 16040468655) (lf 16040468655)) (node (lf 6107603027) (lf 738667310071709708) (lf 6107603027) (lf 6107603027)) (lf 16577650871)) (node (node (lf 6789122479188201341064) (lf 1035911484024717336) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 11437512780695877238806) (lf 1080983764853276756) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 12913288357382577569822) (lf 792716003158392854) (lf 12913288357382577569822) (lf 12913288357382577569822)) (lf 3195157))) (node (node (node (lf 2483101701) (lf 3490135) (lf 2483101701) (lf 2483101701)) (node (lf 2886000675) (lf 8855301941074556616748) (lf 2886000675) (lf 2886000675)) (node (lf 17114325151) (lf 134702523777060) (lf 17114325151) (lf 17114325151)) (node (lf 1630363545428901930) (lf 101166478917674) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 1695889) (lf 1144000075715018763) (lf 1695889) (lf 1695889)) (node (lf 10994466657705893576714) (lf 8486529193584326639668) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 663621) (lf 101164197216264) (lf 663621) (lf 663621)) (lf 132507192107185)) (node (node (lf 30238650343447) (lf 1144039658134208523) (lf 30238650343447) (lf 30238650343447)) (node (lf 11216124826914795126800) (lf 9150620994035402981440) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 52232641372183) (lf 882806691430170636) (lf 52232641372183) (lf 52232641372183)) (lf 1720444884563640382)) (node (node (lf 18143888236557) (lf 8412490002516081475612) (lf 18143888236557) (lf 18143888236557)) (node (lf 106115288719541) (lf 1144046255204073556) (lf 106115288719541) (lf 106115288719541)) (node (lf 9371950412022486253726) (lf 828753601236353050) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 3522845))) (node (node (node (lf 13221798021) (lf 3457387) (lf 13221798021) (lf 13221798021)) (node (lf 55528894341157) (lf 1116987273641623596) (lf 55528894341157) (lf 55528894341157)) (node (lf 141300197630113) (lf 134703463465030) (lf 141300197630113) (lf 141300197630113)) (node (lf 15906726061) (lf 891817192172601406) (lf 15906726061) (lf 15906726061))) (node (node (lf 3288473609) (lf 1026919677798285323) (lf 3288473609) (lf 3288473609)) (node (lf 1351106279510458404) (lf 1053942375476985910) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 1053955576127045770) (lf 6124985642184786214924) (lf 1053955576127045770) (lf 1053955576127045770)) (lf 2007251)) (node (node (lf 7896026202252887867526) (lf 8043555118842196099096) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 16174686353) (lf 1144031961552699468) (lf 16174686353) (lf 16174686353)) (node (lf 135804116066455) (lf 693635711844433940) (lf 135804116066455) (lf 135804116066455)) (lf 17249018097)) (node (node (lf 1302559) (lf 8633895967397272535068) (lf 1302559) (lf 1302559)) (node (lf 12953526425) (lf 9371972930014716657754) (lf 12953526425) (lf 12953526425)) (node (lf 15504007331) (lf 101165807829024) (lf 15504007331) (lf 15504007331)) (lf 3260715))) (node (node (node (lf 1138699) (lf 3449251) (lf 1138699) (lf 1138699)) (node (lf 125906229436549) (lf 8412535051706494795828) (lf 125906229436549) (lf 125906229436549)) (node (lf 15235342531) (lf 6493920521460625080328) (lf 15235342531) (lf 15235342531)) (node (lf 110620845065368920025317422) (lf 8781541996272953114686) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 5570224147) (lf 9328820300) (lf 5570224147) (lf 5570224147)) (node (lf 8707709974640019669132) (lf 8855419040162426601526) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 5302214727) (lf 7453160222693544607756) (lf 5302214727) (lf 5302214727)) (lf 8121147447)) (node (node (lf 88520954929289) (lf 864774696439644184) (lf 88520954929289) (lf 88520954929289)) (node (lf 169328347856932) (lf 1080992560946430028) (lf 169328347856932) (lf 169328347856932)) (node (lf 122060489244874) (lf 7453367392674450538516) (lf 122060489244874) (lf 122060489244874)) (lf 3547567)) (node (node (lf 12819095707) (lf 981870486714220572) (lf 12819095707) (lf 12819095707)) (node (lf 103366039781530) (lf 9150666053121420951658) (lf 103366039781530) (lf 103366039781530)) (node (lf 6912794663) (lf 882806693040783396) (lf 6912794663) (lf 6912794663)) (lf 3506485))))) (node (node (node (node (node (lf 155653) (lf 3522871) (lf 155653) (lf 155653)) (node (lf 1318945) (lf 1116978477548601372) (lf 1318945) (lf 1318945)) (node (lf 1548445) (lf 1103475376321282056) (lf 1548445) (lf 1548445)) (node (lf 131407143526567) (lf 7231979450987862016036) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1155211) (lf 3359103) (lf 1155211) (lf 1155211)) (node (lf 10847144907794593103878) (lf 864790090139303988) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 5704818755) (lf 666607517010395144) (lf 5704818755) (lf 5704818755)) (node (lf 140203907735787) (lf 999906875724660804) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 10403111059) (lf 126450682920971) (lf 10403111059) (lf 10403111059)) (node (lf 4228259887) (lf 9371972910223507357750) (lf 4228259887) (lf 4228259887)) (node (lf 7449862223) (lf 693631313797922828) (lf 7449862223) (lf 7449862223)) (lf 7986798647)) (node (node (lf 12416393367) (lf 963853888912982040) (lf 12416393367) (lf 12416393367)) (node (lf 99517816152213) (lf 1144050653250650188) (lf 99517816152213) (lf 99517816152213)) (node (lf 745549) (lf 828747003898052630) (lf 745549) (lf 745549)) (lf 3178765))) (node (node (node (lf 1597575) (lf 3342667) (lf 1597575) (lf 1597575)) (node (lf 106113677893777) (lf 7896017206044386557996) (lf 106113677893777) (lf 106113677893777)) (node (lf 12953575607) (lf 1103489670777962516) (lf 12953575607) (lf 12953575607)) (node (lf 925799) (lf 999900283486847014) (lf 925799) (lf 925799))) (node (node (lf 139271) (lf 864776894657298443) (lf 139271) (lf 139271)) (node (lf 11879620745) (lf 1026919677798547508) (lf 11879620745) (lf 11879620745)) (node (lf 963883583311200390) (lf 828753600028393480) (lf 963883583311200390) (lf 963883583311200390)) (lf 9372026984762366017710)) (node (node (lf 99516339626131) (lf 139646433132555) (lf 99516339626131) (lf 99516339626131)) (node (lf 16040452263) (lf 1053947873035190336) (lf 16040452263) (lf 16040452263)) (node (lf 14698602707) (lf 7010510422517748121612) (lf 14698602707) (lf 14698602707)) (lf 1153058410315284664)) (node (node (lf 10671595675) (lf 8486529178191163850776) (lf 10671595675) (lf 10671595675)) (node (lf 101717107859607) (lf 1080989262411497556) (lf 101717107859607) (lf 101717107859607)) (node (lf 14967070879) (lf 101165136740374) (lf 14967070879) (lf 14967070879)) (lf 3277079))) (node (node (node (lf 4630683653) (lf 3514795) (lf 4630683653) (lf 4630683653)) (node (lf 12013838499) (lf 1026915279751970860) (lf 12013838499) (lf 12013838499)) (node (lf 35738356162593) (lf 1103478676869480486) (lf 35738356162593) (lf 35738356162593)) (node (lf 130307900137643) (lf 909828291610361904) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 1695879) (lf 981879282806915079) (lf 1695879) (lf 1695879)) (node (lf 129204227498147) (lf 9150620987438333214772) (lf 129204227498147) (lf 129204227498147)) (node (lf 58829040083011) (lf 7305793433487435923464) (lf 58829040083011) (lf 58829040083011)) (lf 140753663541424)) (node (node (lf 84023517546408279848181766) (lf 702645109854011416) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 12953460911) (lf 125351037141068) (lf 12953460911) (lf 12953460911)) (node (lf 14430134471) (lf 7231979437793722482700) (lf 14430134471) (lf 14430134471)) (lf 140204310388927)) (node (node (lf 88521223397525) (lf 810733700471226396) (lf 88521223397525) (lf 88521223397525)) (node (lf 106115288719513) (lf 9150566962934502342742) (lf 106115288719513) (lf 106115288719513)) (node (lf 17181687968) (lf 7231916395095520575514) (lf 17181687968) (lf 17181687968)) (lf 3293473))) (node (node (node (lf 581639) (lf 3375473) (lf 581639) (lf 581639)) (node (lf 12148056227) (lf 8486484153190006341676) (lf 12148056227) (lf 12148056227)) (node (lf 9445602264933327044768) (lf 134703328395332) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 1957999) (lf 1071964475802632260) (lf 1957999) (lf 1957999))) (node (node (lf 10805715085) (lf 100061195714571) (lf 10805715085) (lf 10805715085)) (node (lf 130304007577771) (lf 981884780365381686) (lf 130304007577771) (lf 130304007577771)) (node (lf 5436448843) (lf 7231790286609372577804) (lf 5436448843) (lf 5436448843)) (lf 1859795)) (node (node (lf 13745439023113) (lf 810731500911099928) (lf 13745439023113) (lf 13745439023113)) (node (lf 3691405347) (lf 1117012562409111628) (lf 3691405347) (lf 3691405347)) (node (lf 2039961) (lf 6493992585651732906004) (lf 2039961) (lf 2039961)) (lf 2105537)) (node (node (lf 2080595991) (lf 8412580074508629049372) (lf 2080595991) (lf 2080595991)) (node (lf 12819341483) (lf 9150621013826612281444) (lf 12819341483) (lf 12819341483)) (node (lf 1603336999258325028) (lf 909815091028377632) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3457325)))) (node (node (node (node (lf 155659) (lf 3350935) (lf 155659) (lf 155659)) (node (lf 87045020344130017658339344) (lf 8855419025868775440412) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 12685058221) (lf 134699301863432) (lf 12685058221) (lf 12685058221)) (node (lf 131407143297191) (lf 891802891542118436) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1155085) (lf 3473791) (lf 1155085) (lf 1155085)) (node (lf 12282355879) (lf 9150449850652492824628) (lf 12282355879) (lf 12282355879)) (node (lf 55531042086981) (lf 7305586267904576503816) (lf 55531042086981) (lf 55531042086981)) (lf 132507192058063)) (node (node (lf 14161240211) (lf 139646433067019) (lf 14161240211) (lf 14161240211)) (node (lf 7449468971) (lf 9150666024534118629430) (lf 7449468971) (lf 7449468971)) (node (lf 14966972615) (lf 828750301761896460) (lf 14966972615) (lf 14966972615)) (lf 16712130775)) (node (node (lf 101715094446217) (lf 1053925882802569240) (lf 101715094446217) (lf 101715094446217)) (node (lf 9002857884217955877012) (lf 1053959967663112276) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 630813) (lf 8191075027137100775446) (lf 630813) (lf 630813)) (lf 3293453))) (node (node (node (lf 1335443) (lf 3391829) (lf 1335443) (lf 1335443)) (node (lf 10805780625) (lf 819749695819005996) (lf 10805780625) (lf 10805780625)) (node (lf 106115691372719) (lf 134702523662358) (lf 106115691372719) (lf 106115691372719)) (node (lf 991333) (lf 882796791798988838) (lf 991333) (lf 991333))) (node (node (lf 385055) (lf 85767544340491) (lf 385055) (lf 385055)) (node (lf 101166882275492) (lf 1116991671688134708) (lf 101166882275492) (lf 101166882275492)) (node (lf 8486466157489704943750) (lf 7231916385199915925512) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 9372022478413690945710)) (node (node (lf 99516339626117) (lf 1026940570868416602) (lf 99516339626117) (lf 99516339626117)) (node (lf 35737416622125) (lf 8412679173491640680512) (lf 35737416622125) (lf 35737416622125)) (node (lf 14698569875) (lf 7305676342096147333132) (lf 14698569875) (lf 14698569875)) (lf 2007277)) (node (node (lf 14698127515) (lf 8855473066865280729112) (lf 14698127515) (lf 14698127515)) (node (lf 135802505322647) (lf 1080990361923141716) (lf 135802505322647) (lf 135802505322647)) (node (lf 17114587343) (lf 882787995705966614) (lf 17114587343) (lf 17114587343)) (lf 3490073))) (node (node (node (lf 11074084997) (lf 3457381) (lf 11074084997) (lf 11074084997)) (node (lf 15235080355) (lf 1144008871808434220) (lf 15235080355) (lf 15235080355)) (node (lf 106115691421873) (lf 1103512761730449446) (lf 106115691421873) (lf 106115691421873)) (node (lf 1071986469458690250) (lf 7305793455477668479024) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 7600842271574581133446) (lf 819754097556504628) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 8633859947400709554314) (lf 9372062981116543303732) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 99740291233317385855918090) (lf 891787498379329544) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 974899)) (node (node (lf 100615985504407) (lf 8486204919017992585240) (lf 100615985504407) (lf 100615985504407)) (node (lf 11879686289) (lf 136347495596108) (lf 11879686289) (lf 11879686289)) (node (lf 16577650887) (lf 882782498147827724) (lf 16577650887) (lf 16577650887)) (lf 1153061708850118846)) (node (node (lf 103914654638229) (lf 8855247889082935050268) (lf 103914654638229) (lf 103914654638229)) (node (lf 136901614297241) (lf 9371981935014948159574) (lf 136901614297241) (lf 136901614297241)) (node (lf 7181492323) (lf 882790194729222170) (lf 7181492323) (lf 7181492323)) (lf 3162407))) (node (node (node (lf 1630343) (lf 3391859) (lf 1630343) (lf 1630343)) (node (lf 11611185285) (lf 9150620983040286703660) (lf 11611185285) (lf 11611185285)) (node (lf 5033746499) (lf 6051162634893771505672) (lf 5033746499) (lf 5033746499)) (node (lf 69826572574823) (lf 999910180299456586) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 11879587985) (lf 1116992772475125814) (lf 11879587985) (lf 11879587985)) (node (lf 130304007577765) (lf 1080963973643927606) (lf 130304007577765) (lf 130304007577765)) (node (lf 44535388872717) (lf 8191020978444014092300) (lf 44535388872717) (lf 44535388872717)) (lf 2040053)) (node (node (lf 1261021641035644936) (lf 8486313005409049673752) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 12148170899) (lf 1080989262411497548) (lf 12148170899) (lf 12148170899)) (node (lf 6376087627) (lf 855785094202769428) (lf 6376087627) (lf 6376087627)) (lf 3260675)) (node (node (lf 6375596055) (lf 981870486714155036) (lf 6375596055) (lf 6375596055)) (node (lf 12819259563) (lf 9150666049822886068324) (lf 12819259563) (lf 12819259563)) (node (lf 1099008066820260004) (lf 828755800930730020) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3244337)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473729) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 88521357631641) (lf 8634112140179386712092) (lf 88521357631641) (lf 88521357631641)) (node (lf 35738356211759) (lf 1103473177566429196) (lf 35738356211759) (lf 35738356211759)) (node (lf 1071983720075411622) (lf 828759099599880230) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 86321394720901) (lf 83567984181255) (lf 86321394720901) (lf 86321394720901)) (node (lf 8486322024707295297670) (lf 1026919677798481972) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 125357547602052) (lf 6493974564656153624584) (lf 125357547602052) (lf 125357547602052)) (lf 140203773485287)) (node (node (lf 29139004497941) (lf 119856096297044) (lf 29139004497941) (lf 29139004497941)) (node (lf 11879702699) (lf 963875879145537600) (lf 11879702699) (lf 11879702699)) (node (lf 12396716465226540220432) (lf 6493992581253686394892) (lf 12396716465226540220432) (lf 12396716465226540220432)) (lf 17114783927)) (node (node (lf 10805780617) (lf 963853888913047576) (lf 10805780617) (lf 10805780617)) (node (lf 11437260579116744491030) (lf 1026940568519524436) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 69825364418639) (lf 828753600967917590) (lf 69825364418639) (lf 69825364418639)) (lf 3260687))) (node (node (node (lf 1089541) (lf 3359063) (lf 1089541) (lf 1089541)) (node (lf 1335331) (lf 864785691555921964) (lf 1335331) (lf 1335331)) (node (lf 12819292319) (lf 1103473179177041956) (lf 12819292319) (lf 12819292319)) (node (lf 61030076604459) (lf 792726998274670634) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1187979) (lf 1026906483658555403) (lf 1187979) (lf 1187979)) (node (lf 101166882259080) (lf 9150548929844295155764) (lf 101166882259080) (lf 101166882259080)) (node (lf 663623) (lf 855785093397463048) (lf 663623) (lf 663623)) (lf 62129856716849)) (node (node (lf 810733704834072708) (lf 1053967664244621323) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 62126769446957) (lf 9150611986836148224064) (lf 62126769446957) (lf 62126769446957)) (node (lf 1531270608053633044) (lf 7305703363693911605260) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 2089087)) (node (node (lf 8043492070650799079562) (lf 6641602571436743295004) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 9076626847213796245654) (lf 1117021358502264916) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 122610245099679) (lf 828750302701420570) (lf 122610245099679) (lf 122610245099679)) (lf 3293467))) (node (node (node (lf 13221601413) (lf 3359083) (lf 13221601413) (lf 13221601413)) (node (lf 1351717) (lf 1035922479140995116) (lf 1351717) (lf 1351717)) (node (lf 106115691323553) (lf 1103489672657010736) (lf 106115691323553) (lf 106115691323553)) (node (lf 1071985919098699946) (lf 999895880608383024) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 3288473613) (lf 98965375320116) (lf 3288473613) (lf 3288473613)) (node (lf 24741897609229) (lf 981884780365316150) (lf 24741897609229) (lf 24741897609229)) (node (lf 129207314800843) (lf 5682263784414951669772) (lf 129207314800843) (lf 129207314800843)) (lf 1666396739890462770)) (node (node (lf 118209782210711) (lf 6641602569237720039448) (lf 118209782210711) (lf 118209782210711)) (node (lf 132503030833297) (lf 1035945568885194828) (lf 132503030833297) (lf 132503030833297)) (node (lf 118211661586583) (lf 7231799298206673846292) (lf 118211661586583) (lf 118211661586583)) (lf 17249067249)) (node (node (lf 846764701413228684) (lf 819740899725983772) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 12416622745) (lf 8486529214475047567450) (lf 12416622745) (lf 12416622745)) (node (lf 15369789603) (lf 855785095008075808) (lf 15369789603) (lf 15369789603)) (lf 3309863))) (node (node (node (lf 10268778629) (lf 3375481) (lf 10268778629) (lf 10268778629)) (node (lf 15369281669) (lf 819754093328646196) (lf 15369281669) (lf 15369281669)) (node (lf 15235326147) (lf 7231754255613330292744) (lf 15235326147) (lf 15235326147)) (node (lf 69826438291535) (lf 882809985938522174) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 1812111379) (lf 1080969473014235200) (lf 1812111379) (lf 1812111379)) (node (lf 8707709976289488486564) (lf 9371909859828724056118) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 5436465223) (lf 6493929530858903093260) (lf 5436465223) (lf 5436465223)) (lf 8523817079)) (node (node (lf 84122774184073) (lf 819738700165857304) (lf 84122774184073) (lf 84122774184073)) (node (lf 1466531) (lf 1080990361923141708) (lf 1466531) (lf 1466531)) (node (lf 122610245066907) (lf 101165002522644) (lf 122610245066907) (lf 122610245066907)) (lf 3449251)) (node (node (lf 12819112095) (lf 1080949679992700956) (lf 12819112095) (lf 12819112095)) (node (lf 104466222563498) (lf 9150666050922397696102) (lf 104466222563498) (lf 104466222563498)) (node (lf 1892455) (lf 828759099465662500) (lf 1892455) (lf 1892455)) (lf 3391797)))) (node (node (node (node (lf 1335429) (lf 3227975) (lf 1335429) (lf 1335429)) (node (lf 12953329823) (lf 9150666010240467468316) (lf 12953329823) (lf 12953329823)) (node (lf 69823216672799) (lf 134699570298892) (lf 69823216672799) (lf 69823216672799)) (node (lf 7584145509) (lf 882806693175001126) (lf 7584145509) (lf 7584145509))) (node (node (lf 702640716170477700) (lf 1026904284635267079) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 12416589991) (lf 1116991671688069172) (lf 12416589991) (lf 12416589991)) (node (lf 98531217821735768159698950) (lf 720650712538939400) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 140203773485231)) (node (node (lf 46732801187861) (lf 128649974677515) (lf 46732801187861) (lf 46732801187861)) (node (lf 11745452199) (lf 963875879145603136) (lf 11745452199) (lf 11745452199)) (node (lf 6107619411) (lf 8781388846397831544844) (lf 6107619411) (lf 6107619411)) (lf 2039929)) (node (node (lf 10404098780955983101962) (lf 1053925882802634776) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 11437512784544503480342) (lf 1117012562409111636) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 105785658223678075989245982) (lf 855785094336987158) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3227925))) (node (node (node (lf 1409392645) (lf 3539287) (lf 1409392645) (lf 1409392645)) (node (lf 3422871587) (lf 9150449846254446313516) (lf 3422871587) (lf 3422871587)) (node (lf 140200551833775) (lf 1103489671851704356) (lf 140200551833775) (lf 140200551833775)) (node (lf 1630361895557480490) (lf 999900283755282474) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 1302667) (lf 810742494416699403) (lf 1302667) (lf 1302667)) (node (lf 90068884478223274941366282) (lf 8855464075059188760628) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5436383241) (lf 1071957875511640072) (lf 5436383241) (lf 5436383241)) (lf 141303419363505)) (node (node (lf 47832447000599) (lf 1080992560946429963) (lf 47832447000599) (lf 47832447000599)) (node (lf 11216124835161333678096) (lf 8855491103254022799424) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 12618104422856248672326) (lf 891813890684928012) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 1720444884563509310)) (node (node (lf 15944730714125) (lf 8633850931400998748188) (lf 15944730714125) (lf 15944730714125)) (node (lf 12416639157) (lf 1144050653250650196) (lf 12416639157) (lf 12416639157)) (node (lf 2105567) (lf 7231871359099246788634) (lf 2105567) (lf 2105567)) (lf 3178785))) (node (node (node (lf 7231862348606289805445) (lf 3539307) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 55528894275589) (lf 1144008871808499756) (lf 55528894275589) (lf 55528894275589)) (node (lf 7121298999747529801888) (lf 16443179088) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 16175177957) (lf 104465953325118) (lf 16175177957) (lf 16175177957))) (node (node (lf 5435957257) (lf 1080962874132037643) (lf 5435957257) (lf 5435957257)) (node (lf 1351106279510458380) (lf 1080963973643862070) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 1053962173398212746) (lf 6272559594774731063308) (lf 1053962173398212746) (lf 1053962173398212746)) (lf 2007219)) (node (node (lf 7896026205551489900678) (lf 8412490000317058220056) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 132504104607889) (lf 1026940568519524428) (lf 132504104607889) (lf 132504104607889)) (node (lf 9076798001593970114710) (lf 6493974571253223391252) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 2105593)) (node (node (lf 2214846491) (lf 8855256896282189807644) (lf 2214846491) (lf 2214846491)) (node (lf 16711688377) (lf 8634112174264247173210) (lf 16711688377) (lf 16711688377)) (node (lf 15772442819) (lf 855771895499833376) (lf 15772442819) (lf 15772442819)) (lf 3309867))) (node (node (node (lf 106507) (lf 3539321) (lf 106507) (lf 106507)) (node (lf 8412526040113556504708) (lf 8486322028001467220020) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 14161633475) (lf 828743704423596040) (lf 14161633475) (lf 14161633475)) (node (lf 110621361578709332567638062) (lf 909831583702794302) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 10134659219) (lf 119852807847947) (lf 10134659219) (lf 10134659219)) (node (lf 8707709976289488437388) (lf 9150566945342316298294) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 6375989323) (lf 675616915288408076) (lf 6375989323) (lf 6375989323)) (lf 8523800679)) (node (node (lf 101715631349911) (lf 864774696976515096) (lf 101715631349911) (lf 101715631349911)) (node (lf 169328347856916) (lf 1117021358502264908) (lf 169328347856916) (lf 169328347856916)) (node (lf 122060489244826) (lf 882786896194338836) (lf 122060489244826) (lf 122060489244826)) (lf 3383707)) (node (node (lf 14966579355) (lf 1026906483659014172) (lf 14966579355) (lf 14966579355)) (node (lf 104465551409306) (lf 9372063010803357253738) (lf 104465551409306) (lf 104465551409306)) (node (lf 61029808365607) (lf 891813892295540772) (lf 61029808365607) (lf 61029808365607)) (lf 3522869))))) (node (node (node (node (node (lf 286725) (lf 3244351) (lf 286725) (lf 286725)) (node (lf 35736342749209) (lf 1144000075715477532) (lf 35736342749209) (lf 35736342749209)) (node (lf 12953559221) (lf 134702523547656) (lf 12953559221) (lf 12953559221)) (node (lf 127008828350631) (lf 855774094523088932) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1269899) (lf 3383707) (lf 1269899) (lf 1269899)) (node (lf 10847144912193109417990) (lf 8412580087702768582708) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 5704884293) (lf 6493929528659879837704) (lf 5704884293) (lf 5704884293)) (node (lf 132507192090831) (lf 8781650087062056714310) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 12013723795) (lf 128649974611979) (lf 12013723795) (lf 12013723795)) (node (lf 7449485359) (lf 8855473083357955145782) (lf 7449485359) (lf 7449485359)) (node (lf 13893198023) (lf 8781343810401557757964) (lf 13893198023) (lf 13893198023)) (lf 7986667575)) (node (node (lf 88520954912905) (lf 981868287690899480) (lf 88520954912905) (lf 88520954912905)) (node (lf 9002857885867424759972) (lf 981902372551442516) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 745501) (lf 6493974572352735019030) (lf 745501) (lf 745501)) (lf 3195149))) (node (node (node (lf 1204363) (lf 3244369) (lf 1204363) (lf 1204363)) (node (lf 10805813393) (lf 8855247897879028072492) (lf 10805813393) (lf 10805813393)) (node (lf 12953575599) (lf 1103472078725873686) (lf 12953575599) (lf 12953575599)) (node (lf 991335) (lf 1071957877524906022) (lf 991335) (lf 991335))) (node (node (lf 385041) (lf 85767007469579) (lf 385041) (lf 385041)) (node (lf 12416491657) (lf 1035926877187506228) (lf 12416491657) (lf 12416491657)) (node (lf 1035941177349128326) (lf 747672310303211528) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 8855513644349823500462)) (node (node (lf 86321931657349) (lf 1026938369496236043) (lf 86321931657349) (lf 86321931657349)) (node (lf 16040583343) (lf 1080969471202066496) (lf 16040583343) (lf 16040583343)) (node (lf 14430134467) (lf 6494019602851450667020) (lf 14430134467) (lf 14430134467)) (lf 2105589)) (node (node (lf 120407194837147) (lf 8634103130781108699160) (lf 120407194837147) (lf 120407194837147)) (node (lf 105015642841255) (lf 1117018059967332436) (lf 105015642841255) (lf 105015642841255)) (node (lf 14967038159) (lf 999900282413105174) (lf 14967038159) (lf 14967038159)) (lf 3326231))) (node (node (node (lf 4630814725) (lf 3375461) (lf 4630814725) (lf 4630814725)) (node (lf 15235063971) (lf 1035922479140929580) (lf 15235063971) (lf 15235063971)) (node (lf 175926223028272) (lf 134702523793446) (lf 175926223028272) (lf 175926223028272)) (node (lf 131407411962059) (lf 1071957878195994672) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 1433759) (lf 1026915279751708683) (lf 1433759) (lf 1433759)) (node (lf 15772000427) (lf 9371981916323250487348) (lf 15772000427) (lf 15772000427)) (node (lf 58829979623499) (lf 7453367386077380771848) (lf 58829979623499) (lf 58829979623499)) (lf 140753663525040)) (node (node (lf 84023517546408279781031942) (lf 702645110390882328) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 16174686383) (lf 126450682986572) (lf 16174686383) (lf 16174686383)) (node (lf 14430134423) (lf 7305766414088694906892) (lf 14430134423) (lf 14430134423)) (lf 140204310257855)) (node (node (lf 88521223397517) (lf 7896017197248293535772) (lf 88521223397517) (lf 88521223397517)) (node (lf 136902151184567) (lf 8855464093750886432854) (lf 136902151184567) (lf 136902151184567)) (node (lf 1859683) (lf 882806692369694746) (lf 1859683) (lf 1859683)) (lf 3326241))) (node (node (node (lf 1122439) (lf 3457393) (lf 1122439) (lf 1122439)) (node (lf 15369281699) (lf 8486529189186280128556) (lf 15369281699) (lf 15369281699)) (node (lf 9445602263833815416992) (lf 134703462613062) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 62129856929895) (lf 108863999836230) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 11879456909) (lf 981884780365135883) (lf 11879456909) (lf 11879456909)) (node (lf 130303739125925) (lf 1026920777310175286) (lf 130303739125925) (lf 130303739125925)) (node (lf 44535388921869) (lf 7305577262904345001996) (lf 44535388921869) (lf 44535388921869)) (lf 1859763)) (node (node (lf 18143619768329) (lf 810731501447970840) (lf 18143619768329) (lf 18143619768329)) (node (lf 12282405043) (lf 1144034160575987788) (lf 12282405043) (lf 12282405043)) (node (lf 16644751512) (lf 7231862348601457147924) (lf 16644751512) (lf 16644751512)) (lf 3162371)) (node (node (lf 4228112411) (lf 8855301932278463594524) (lf 4228112411) (lf 4228112411)) (node (lf 12819341467) (lf 9371981942711529554020) (lf 12819341467) (lf 12819341467)) (node (lf 125909316706469) (lf 6272640672762163413028) (lf 125909316706469) (lf 125909316706469)) (lf 3522861)))) (node (node (node (node (lf 286731) (lf 3375425) (lf 286731) (lf 286731)) (node (lf 10625473221738958618640) (lf 8634103132980131954716) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 12685058205) (lf 1103512759717183496) (lf 12685058205) (lf 12685058205)) (node (lf 135805189808295) (lf 999889283538616356) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 80999653353768227677749252) (lf 3506559) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 15503581351) (lf 98961684267060) (lf 15503581351) (lf 15503581351)) (node (lf 15302435010) (lf 675614716265152520) (lf 15302435010) (lf 15302435010)) (lf 132507192058031)) (node (node (lf 7748434236364146507923) (lf 117653516222471) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4228243495) (lf 9372026953419035902006) (lf 4228243495) (lf 4228243495)) (node (lf 16040714439) (lf 7305631306099873546252) (lf 16040714439) (lf 16040714439)) (lf 16712130743)) (node (node (lf 10268876937) (lf 1080947480969445400) (lf 10268876937) (lf 10268876937)) (node (lf 9002857885867424645268) (lf 1080981565829988436) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1826911) (lf 6272631657866327261206) (lf 1826911) (lf 1826911)) (lf 3162383))) (node (node (node (lf 1597587) (lf 3473749) (lf 1597587) (lf 1597587)) (node (lf 12953329817) (lf 8043600165833586163756) (lf 12953329817) (lf 12953329817)) (node (lf 106115691372703) (lf 1103472079396962336) (lf 106115691372703) (lf 106115691372703)) (node (lf 991345) (lf 999890383050244134) (lf 991345) (lf 991345))) (node (node (lf 647199) (lf 85771235786780) (lf 647199) (lf 647199)) (node (lf 96768164659336) (lf 1144013269855010868) (lf 96768164659336) (lf 96768164659336)) (node (lf 5436399685) (lf 7305703361494888349704) (lf 5436399685) (lf 5436399685)) (lf 1974385)) (node (node (lf 702645114753925252) (lf 1026940568519524363) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 62125695688749) (lf 8412697187890150195264) (lf 62125695688749) (lf 62125695688749)) (node (lf 981902380672499858) (lf 765688907835981836) (lf 981902380672499858) (lf 981902380672499858)) (lf 2007229)) (node (node (lf 10671579283) (lf 8855491081263790243864) (lf 10671579283) (lf 10671579283)) (node (lf 7010591510958326464662) (lf 1117019159478976596) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 17114587295) (lf 909809593470238742) (lf 17114587295) (lf 17114587295)) (lf 3522841))) (node (node (node (lf 13221568645) (lf 3539301) (lf 13221568645) (lf 13221568645)) (node (lf 12013887651) (lf 963864884029325356) (lf 12013887651) (lf 12013887651)) (node (lf 106115691421857) (lf 1103478677137915946) (lf 106115691421857) (lf 106115691421857)) (node (lf 1071986469458690218) (lf 882802289357127728) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 1187857) (lf 98961147199495) (lf 1187857) (lf 1187857)) (node (lf 1417261) (lf 864791189114060854) (lf 1417261) (lf 1417261)) (node (lf 99740291233317385788735498) (lf 909801896888844296) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 811091)) (node (node (lf 118208171548823) (lf 8855139800492854706200) (lf 118208171548823) (lf 118208171548823)) (node (lf 16174686381) (lf 139646433132620) (lf 16174686381) (lf 16174686381)) (node (lf 14430036119) (lf 891789697402585100) (lf 14430036119) (lf 14430036119)) (lf 1153061708849987774)) (node (node (lf 103914654638221) (lf 9150395794262824747036) (lf 103914654638221) (lf 103914654638221)) (node (lf 12953526453) (lf 9150666042126304673878) (lf 12953526453) (lf 12953526453)) (node (lf 15504023779) (lf 6272631663363885400096) (lf 15504023779) (lf 15504023779)) (lf 3211559))) (node (node (node (lf 1122313) (lf 3424627) (lf 1122313) (lf 1122313)) (node (lf 15369347237) (lf 9150666019036560490540) (lf 15369347237) (lf 15369347237)) (node (lf 13356277955) (lf 6272523563778688778248) (lf 13356277955) (lf 13356277955)) (node (lf 69826438324327) (lf 122058139484240) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 792721505079361672) (lf 105558217064459) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 130304007577741) (lf 1116992771199762486) (lf 130304007577741) (lf 130304007577741)) (node (lf 5167947789) (lf 8781316788803793485836) (lf 5167947789) (lf 5167947789)) (lf 2007269)) (node (node (lf 1261025489527685128) (lf 8855247886883911794712) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 1499315) (lf 1117018059967332428) (lf 1499315) (lf 1499315)) (node (lf 6107521051) (lf 882806691967041556) (lf 6107521051) (lf 6107521051)) (lf 3293443)) (node (node (lf 6375858207) (lf 1026906483658948636) (lf 6375858207) (lf 6375858207)) (node (lf 12819259547) (lf 9372026978707803340900) (lf 12819259547) (lf 12819259547)) (node (lf 1099004218327990436) (lf 7010528450110397169700) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3260721)))) (node (node (node (node (lf 1106053) (lf 3522881) (lf 1106053) (lf 1106053)) (node (lf 106113677910173) (lf 8855473069064303984668) (lf 106113677910173) (lf 106113677910173)) (node (lf 35738356211743) (lf 1103475376589717516) (lf 35738356211743) (lf 35738356211743)) (node (lf 1108012517094375590) (lf 7231916401692590342182) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 95118293082253) (lf 83567984181259) (lf 95118293082253) (lf 95118293082253)) (node (lf 11879637157) (lf 1035926877187440692) (lf 11879637157) (lf 11879637157)) (node (lf 15302434948) (lf 828750301493461000) (lf 15302434948) (lf 15302434948)) (lf 131407411994831)) (node (node (lf 46731190542357) (lf 125351037140999) (lf 46731190542357) (lf 46731190542357)) (node (lf 11879702695) (lf 981890277923455040) (lf 11879702695) (lf 11879702695)) (node (lf 1728595) (lf 828752500785184780) (lf 1728595) (lf 1728595)) (lf 16577781975)) (node (node (lf 12416458905) (lf 981868287690965016) (lf 12416458905) (lf 12416458905)) (node (lf 11437512784544503578662) (lf 1035947767908483156) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 69825364418591) (lf 747680006884605974) (lf 69825364418591) (lf 69825364418591)) (lf 3293455))) (node (node (node (lf 872488965) (lf 3408215) (lf 872488965) (lf 872488965)) (node (lf 2617548835) (lf 864785692092792876) (lf 2617548835) (lf 2617548835)) (node (lf 17114325175) (lf 1103475378200330276) (lf 17114325175) (lf 17114325175)) (node (lf 1630363545429098570) (lf 882806693443436586) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 1302673) (lf 1053928081825431563) (lf 1302673) (lf 1302673)) (node (lf 1400875) (lf 8412697181293080428596) (lf 1400875) (lf 1400875)) (node (lf 5436399625) (lf 882806691161735176) (lf 5436399625) (lf 5436399625)) (lf 7583965233)) (node (node (lf 810733705035423876) (lf 1080989262411497479) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 62126769446929) (lf 9371972915721065496640) (lf 62126769446929) (lf 62126769446929)) (node (lf 1761367) (lf 7453277316283856453644) (lf 1761367) (lf 1761367)) (lf 69826438225983)) (node (node (lf 1286173) (lf 774704902915325980) (lf 1286173) (lf 1286173)) (node (lf 9076653869361651826838) (lf 1144042956669141076) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 140202699579599) (lf 720660608143589402) (lf 140202699579599) (lf 140202699579599)) (lf 3326235))) (node (node (node (lf 11074183301) (lf 3391851) (lf 11074183301) (lf 11074183301)) (node (lf 29140078338083) (lf 1053936877918912556) (lf 29140078338083) (lf 29140078338083)) (node (lf 141300197744817) (lf 134702926594110) (lf 141300197744817) (lf 141300197744817)) (node (lf 16175177963) (lf 1071953475720052784) (lf 16175177963) (lf 16175177963))) (node (node (lf 5435957261) (lf 981883680853491723) (lf 5435957261) (lf 5435957261)) (node (lf 26941055082509) (lf 1026920777310109750) (lf 26941055082509) (lf 26941055082509)) (node (lf 129207314768067) (lf 5903624713299868942348) (lf 129207314768067) (lf 129207314768067)) (lf 2023669)) (node (node (lf 6715326495144419672198) (lf 774702703892070424) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12953460881) (lf 1080981565829988428) (lf 12953460881) (lf 12953460881)) (node (lf 122609976533143) (lf 675621313334919188) (lf 122609976533143) (lf 122609976533143)) (lf 2105599)) (node (node (lf 846763051944411276) (lf 8412535038512355262492) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 16711622837) (lf 8855464095949909688410) (lf 16711622837) (lf 16711622837)) (node (lf 15772475619) (lf 882806692772347936) (lf 15772475619) (lf 15772475619)) (lf 3326247))) (node (node (node (lf 10268844169) (lf 3408249) (lf 10268844169) (lf 10268844169)) (node (lf 99517413499013) (lf 819754093865517108) (lf 99517413499013) (lf 99517413499013)) (node (lf 13624729795) (lf 7453115184498247565320) (lf 13624729795) (lf 13624729795)) (node (lf 69826438291503) (lf 8781532989073698357310) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 5570207763) (lf 1144019866924613639) (lf 5570207763) (lf 5570207763)) (node (lf 8707655931444491223180) (lf 8412697182392592056374) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 6376005711) (lf 828744804203675660) (lf 6376005711) (lf 6376005711)) (lf 8121147495)) (node (node (lf 101715094462613) (lf 819738700702728216) (lf 101715094462613) (lf 101715094462613)) (node (lf 1466515) (lf 1117019159478976588) (lf 1466515) (lf 1466515)) (node (lf 122610245001371) (lf 999900282278887444) (lf 122610245001371) (lf 122610245001371)) (lf 3482023)) (node (node (lf 14966595743) (lf 1116978477548535836) (lf 14966595743) (lf 14966595743)) (node (lf 104466222563482) (lf 9372026979807314968678) (lf 104466222563482) (lf 104466222563482)) (node (lf 7449927751) (lf 7231916400593078714404) (lf 7449927751) (lf 7449927751)) (lf 3424565)))) (node (node (node (node (lf 1597573) (lf 3293511) (lf 1597573) (lf 1597573)) (node (lf 88521223381137) (lf 9372062967922403770396) (lf 88521223381137) (lf 88521223381137)) (node (lf 11732696719620923834398) (lf 1103472078591655956) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 8121016421) (lf 891813892429758502) (lf 8121016421) (lf 8121016421))) (node (node (lf 774698310208405636) (lf 774704900767711243) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 11879637129) (lf 1144013269854945332) (lf 11879637129) (lf 11879637129)) (node (lf 127007486173379) (lf 6272631650169745866760) (lf 127007486173379) (lf 127007486173379)) (lf 140203773452495)) (node (node (lf 83418980732527781374738436) (lf 131948912214027) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12819226795) (lf 981890277923520576) (lf 12819226795) (lf 12819226795)) (node (lf 5839151171) (lf 6272640659568023879692) (lf 5839151171) (lf 5839151171)) (lf 25233924214)) (node (node (lf 85232590831888008332066826) (lf 1080947480969510936) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 105015777091763) (lf 1144034160575987796) (lf 105015777091763) (lf 105015777091763)) (node (lf 14967070935) (lf 882806692101259286) (lf 14967070935) (lf 14967070935)) (lf 3162391))) (node (node (node (lf 2483134469) (lf 3277151) (lf 2483134469) (lf 2483134469)) (node (lf 6644097059) (lf 94563637755948) (lf 6644097059) (lf 6644097059)) (node (lf 140200551833759) (lf 1103490771363348516) (lf 140200551833759) (lf 140200551833759)) (node (lf 131407546245347) (lf 1071957877793341482) (lf 131407546245347) (lf 131407546245347))) (node (node (lf 1433739) (lf 819749693805658123) (lf 1433739) (lf 1433739)) (node (lf 10994736874783047434250) (lf 9150611980239078457396) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 565257) (lf 7231979435594699227144) (lf 565257) (lf 565257)) (lf 140753663541484)) (node (node (lf 47832447049751) (lf 6346382606463792283672) (lf 47832447049751) (lf 47832447049751)) (node (lf 11879702701) (lf 9150666030031676768320) (lf 11879702701) (lf 11879702701)) (node (lf 12618104422856248672278) (lf 909828289194442764) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 14093884494345342271550)) (node (node (lf 18143888187405) (lf 6715425576528734748700) (lf 18143888187405) (lf 18143888187405)) (node (lf 101717107974297) (lf 8412697199984778100822) (lf 101717107974297) (lf 101717107974297)) (node (lf 1826977) (lf 7453232287984164061210) (lf 1826977) (lf 1826977)) (lf 3211553))) (node (node (node (lf 73735) (lf 3285391) (lf 73735) (lf 73735)) (node (lf 10773348923200854310916) (lf 8043744281021662281772) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 9445602264933595545776) (lf 134705074077790) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 16175177901) (lf 891820490707484740) (lf 16175177901) (lf 16175177901))) (node (node (lf 3288604689) (lf 1116991672963498036) (lf 3288604689) (lf 3288604689)) (node (lf 1351104630041640972) (lf 1116992771199696950) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 1053962173196812426) (lf 6493920523659648335884) (lf 1053962173196812426) (lf 1053962173196812426)) (lf 2023651)) (node (node (lf 7896026205551422750854) (lf 8633850929201975492632) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 8855301943827497320592) (lf 1035947767908483148) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 2040023) (lf 828750302298767380) (lf 2040023) (lf 2040023)) (lf 17249018049)) (node (node (lf 2214846487) (lf 9371765730346996776988) (lf 2214846487) (lf 2214846487)) (node (lf 16711622809) (lf 8855473103149164445786) (lf 16711622809) (lf 16711622809)) (node (lf 15772442787) (lf 7305793446681575456800) (lf 15772442787) (lf 15772442787)) (lf 3375405))) (node (node (node (lf 221195) (lf 3187075) (lf 221195) (lf 221195)) (node (lf 1368103) (lf 8855256909476329340980) (lf 1368103) (lf 1368103)) (node (lf 15235375299) (lf 7231790284410349322248) (lf 15235375299) (lf 15235375299)) (node (lf 110621361578709332299202606) (lf 1071961172301447230) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 10403094675) (lf 119856096297036) (lf 10403094675) (lf 10403094675)) (node (lf 1433647) (lf 8486529194683838267446) (lf 1433647) (lf 1433647)) (node (lf 7449731147) (lf 6125012663782550487052) (lf 7449731147) (lf 7449731147)) (lf 8523800663)) (node (node (lf 10805780631) (lf 8412580072309605793816) (lf 10805780631) (lf 10805780631)) (node (lf 1387137825643986964) (lf 1144042956669141068) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 122060489179290) (lf 891794095449096212) (lf 122060489179290) (lf 122060489179290)) (lf 3178761)) (node (node (lf 12819095703) (lf 1035913683047972892) (lf 12819095703) (lf 12819095703)) (node (lf 1581245) (lf 9372063014101892137072) (lf 1581245) (lf 1581245)) (node (lf 56631493189671) (lf 909828290805055524) (lf 56631493189671) (lf 56631493189671)) (lf 3359031))))) (node (node (node (node (node (lf 548869) (lf 3309887) (lf 548869) (lf 548869)) (node (lf 35736342732825) (lf 8412679153700431380508) (lf 35736342732825) (lf 35736342732825)) (node (lf 12953559213) (lf 1103489669972656136) (lf 12953559213) (lf 12953559213)) (node (lf 135805726941383) (lf 7305793448880598712356) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 1400971) (lf 3408255) (lf 1400971) (lf 1400971)) (node (lf 88859811120685952352403462) (lf 8486367063997741006900) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 6778626117) (lf 828744803935240200) (lf 6778626117) (lf 6778626117)) (lf 132507192090799)) (node (node (lf 14161207443) (lf 131948912148491) (lf 14161207443) (lf 14161207443)) (node (lf 3154468903) (lf 9150620988537844842550) (lf 3154468903) (lf 3154468903)) (node (lf 14966972619) (lf 6125039685380314759180) (lf 14966972619) (lf 14966972619)) (lf 17114800375)) (node (node (lf 101715631349909) (lf 1026904284635693080) (lf 101715631349909) (lf 101715631349909)) (node (lf 9002857885867424759956) (lf 1026938369496236116) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 696397) (lf 828750302432985110) (lf 696397) (lf 696397)) (lf 3244301))) (node (node (node (lf 1335435) (lf 3342673) (lf 1335435) (lf 1335435)) (node (lf 12953329821) (lf 9150395803058917769260) (lf 12953329821) (lf 12953329821)) (node (lf 12953575583) (lf 1103473178237517846) (lf 12953575583) (lf 12953575583)) (node (lf 8121098341) (lf 7231979452087373643814) (lf 8121098341) (lf 8121098341))) (node (node (lf 385035) (lf 85771235721244) (lf 385035) (lf 385035)) (node (lf 12416589961) (lf 1053941275965423668) (lf 12416589961) (lf 12416589961)) (node (lf 1035945575395639430) (lf 6494019600652427411464) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 9372026984762365821102)) (node (node (lf 99516339658901) (lf 1035945568885194759) (lf 99516339658901) (lf 99516339658901)) (node (lf 8781505959783715651750) (lf 1116998268757901376) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14430134419) (lf 828755799320117260) (lf 14430134419) (lf 14430134419)) (lf 2105581)) (node (node (lf 10537361555) (lf 8855464059666025971736) (lf 10537361555) (lf 10537361555)) (node (lf 105015642841239) (lf 1144039658134208596) (lf 105015642841239) (lf 105015642841239)) (node (lf 17114587351) (lf 855766397941694486) (lf 17114587351) (lf 17114587351)) (lf 3408153))) (node (node (node (lf 9463472261) (lf 3391845) (lf 9463472261) (lf 9463472261)) (node (lf 11476983971) (lf 1080958476085723180) (lf 11476983971) (lf 11476983971)) (node (lf 175926223028256) (lf 1103489671985922086) (lf 175926223028256) (lf 175926223028256)) (node (lf 131407411962027) (lf 7231979457584931782704) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 1695903) (lf 1053936877918584843) (lf 1695903) (lf 1695903)) (node (lf 15772016811) (lf 9150666023434607001652) (lf 15772016811) (lf 15772016811)) (node (lf 99739700883462732043010058) (lf 882780299124572168) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 974947)) (node (node (lf 100615582834835) (lf 7895909108658213191704) (lf 100615582834835) (lf 100615582834835)) (node (lf 132504104607919) (lf 128649974677580) (lf 132504104607919) (lf 132504104607919)) (node (lf 14967038151) (lf 855760900383555596) (lf 14967038151) (lf 14967038151)) (lf 140203773386943)) (node (node (lf 103914654638235) (lf 8412526031313100505116) (lf 103914654638235) (lf 103914654638235)) (node (lf 12416639129) (lf 9371972927815693402198) (lf 12416639129) (lf 12416639129)) (node (lf 6913040483) (lf 101165405175834) (lf 6913040483) (lf 6913040483)) (lf 3227941))) (node (node (node (lf 1237127) (lf 3482023) (lf 1237127) (lf 1237127)) (node (lf 125905692565667) (lf 8855464070661142249516) (lf 125905692565667) (lf 125905692565667)) (node (lf 1597507) (lf 1103512763877933126) (lf 1597507) (lf 1597507)) (node (lf 69826572574827) (lf 1071965575314260038) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 10805715081) (lf 1026920777309929483) (lf 10805715081) (lf 10805715081)) (node (lf 130303739125901) (lf 1035927976699134006) (lf 130303739125901) (lf 130303739125901)) (node (lf 42336231399437) (lf 7453151215494289850380) (lf 42336231399437) (lf 42336231399437)) (lf 1728691)) (node (node (lf 18143619751945) (lf 7896017195049270280216) (lf 18143619751945) (lf 18143619751945)) (node (lf 1482931) (lf 1035953265466703948) (lf 1482931) (lf 1482931)) (node (lf 1794139) (lf 828753600833699860) (lf 1794139) (lf 1794139)) (lf 3195139)) (node (node (lf 6375596059) (lf 85767544733724) (lf 6375596059) (lf 6375596059)) (node (lf 12685041819) (lf 8855491123045232099428) (lf 12685041819) (lf 12685041819)) (node (lf 130307497435301) (lf 6494001601647080685604) (lf 130307497435301) (lf 130307497435301)) (lf 3178801)))) (node (node (node (node (lf 286739) (lf 3408193) (lf 286739) (lf 286739)) (node (lf 10625612834976808796176) (lf 8855464061865049227292) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 12684992669) (lf 1103463281961631756) (lf 12684992669) (lf 12684992669)) (node (lf 1108016365720846534) (lf 6494019617145101828134) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 81000833945388945089052676) (lf 3539327) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 15503646887) (lf 963869282075770932) (lf 15503646887) (lf 15503646887)) (node (lf 13222035588) (lf 7231817306008113594376) (lf 13222035588) (lf 13222035588)) (lf 140203907735759)) (node (node (lf 1220629) (lf 117653516222475) (lf 1220629) (lf 1220629)) (node (lf 7449468967) (lf 9372062982216054931510) (lf 7449468967) (lf 7449468967)) (node (lf 16040845519) (lf 720652911562194956) (lf 16040845519) (lf 16040845519)) (lf 17114783975)) (node (node (lf 12416393365) (lf 1116976278525280280) (lf 12416393365) (lf 12416393365)) (node (lf 1499191) (lf 1117010363385823316) (lf 1499191) (lf 1499191)) (node (lf 69825364451415) (lf 6493992586751244533782) (lf 69825364451415) (lf 69825364451415)) (lf 3211535))) (node (node (node (lf 1597603) (lf 3490133) (lf 1597603) (lf 1597603)) (node (lf 12953329809) (lf 8855256905078282829868) (lf 12953329809) (lf 12953329809)) (node (lf 140200686117047) (lf 1103473178908606496) (lf 140200686117047) (lf 140200686117047)) (node (lf 1621361844068073572) (lf 828759099868315690) (lf 1621361844068073572) (lf 1621361844068073572))) (node (node (lf 647215) (lf 981870486713761803) (lf 647215) (lf 647215)) (node (lf 101166211170440) (lf 8412679166894570913844) (lf 101166211170440) (lf 101166211170440)) (node (lf 581701) (lf 7453277314084833198088) (lf 581701) (lf 581701)) (lf 7584211025)) (node (node (lf 810733705035423890) (lf 1035947770123173978) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 62126769446959) (lf 8634103152771341254720) (lf 62126769446959) (lf 62126769446959)) (node (lf 5704933445) (lf 828759097855049740) (lf 5704933445) (lf 5704933445)) (lf 1941693)) (node (node (lf 120407194820755) (lf 9150638986443679940632) (lf 120407194820755) (lf 120407194820755)) (node (lf 9076653869361651925158) (lf 1144040757645852756) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 122610245099727) (lf 999881586957221910) (lf 122610245099727) (lf 122610245099727)) (lf 3195163))) (node (node (node (lf 10000375941) (lf 3178857) (lf 10000375941) (lf 10000375941)) (node (lf 15235113123) (lf 981879282807242796) (lf 15235113123) (lf 15235113123)) (node (lf 106115691389105) (lf 1103489672254357546) (lf 106115691389105) (lf 106115691389105)) (node (lf 1071986469458493610) (lf 891809488611885104) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 1140957193) (lf 98961147199499) (lf 1140957193) (lf 1140957193)) (node (lf 26941055131685) (lf 864791189650931766) (lf 26941055131685) (lf 26941055131685)) (node (lf 120410416439491) (lf 999873890375827464) (lf 120410416439491) (lf 120410416439491)) (lf 811059)) (node (node (lf 118209782161559) (lf 9150287705672744402968) (lf 118209782161559) (lf 118209782161559)) (node (lf 106114751766673) (lf 981902372551442508) (lf 106114751766673) (lf 106114751766673)) (node (lf 122609976631495) (lf 6493929535256949604372) (lf 122609976631495) (lf 122609976631495)) (lf 1153061708313116862)) (node (node (lf 720662262378037388) (lf 9371756723147742019612) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 106115288703129) (lf 9372026971011221946454) (lf 106115288703129) (lf 106115288703129)) (node (lf 15772459235) (lf 6272640670563140157472) (lf 15772459235) (lf 15772459235)) (lf 3227943))) (node (node (node (lf 1677860873) (lf 3539315) (lf 1677860873) (lf 1677860873)) (node (lf 12148056197) (lf 9372062976718496792620) (lf 12148056197) (lf 12148056197)) (node (lf 13624713411) (lf 6493884492663606050824) (lf 13624713411) (lf 13624713411)) (node (lf 69826438324303) (lf 1071978769453793374) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1204243) (lf 105562176651328) (lf 1204243) (lf 1204243)) (node (lf 130303739076749) (lf 1144014369366638646) (lf 130303739076749) (lf 130303739076749)) (node (lf 1695823) (lf 6051207673089068548108) (lf 1695823) (lf 1695823)) (lf 2007221)) (node (node (lf 1261025489527668744) (lf 9150395792063801491480) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 12282388643) (lf 1144039658134208588) (lf 12282388643) (lf 12282388643)) (node (lf 52232909840411) (lf 891813891221798932) (lf 52232909840411) (lf 52232909840411)) (lf 3318163)) (node (node (lf 10805829787) (lf 1035913683047907356) (lf 10805829787) (lf 10805829787)) (node (lf 12819194011) (lf 9372063007504822370404) (lf 12819194011) (lf 12819194011)) (node (lf 9003074083391570215076) (lf 7231889378995314442276) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3309873)))) (node (node (node (node (lf 1138821) (lf 3547567) (lf 1138821) (lf 1138821)) (node (lf 10805829789) (lf 9150620974244193681436) (lf 10805829789) (lf 10805829789)) (node (lf 69823350956087) (lf 1103478675124649996) (lf 69823350956087) (lf 69823350956087)) (node (lf 1108016365720617126) (lf 7453277330577507614758) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 95118293049477) (lf 83568521052167) (lf 95118293049477) (lf 95118293049477)) (node (lf 12416508069) (lf 1053941275965358132) (lf 12416508069) (lf 12416508069)) (node (lf 1630279) (lf 7231844327605877866504) (lf 1630279) (lf 1630279)) (lf 131407411994799)) (node (node (lf 46730922074117) (lf 125351037141003) (lf 46730922074117) (lf 46730922074117)) (node (lf 12819243183) (lf 1026926274868248640) (lf 12819243183) (lf 12819243183)) (node (lf 5839167571) (lf 7305649320498383061004) (lf 5839167571) (lf 5839167571)) (lf 16577781943)) (node (node (lf 12416393353) (lf 1026904284635758616) (lf 12416393353) (lf 12416393353)) (node (lf 11437512784544503578646) (lf 1053962166686400596) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 12913148743045081579550) (lf 6494019608349008805910) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3326223))) (node (node (node (lf 1409359877) (lf 3424599) (lf 1409359877) (lf 1409359877)) (node (lf 2885984291) (lf 8412580083304722071596) (lf 2885984291) (lf 2885984291)) (node (lf 17114325167) (lf 1103478676735262756) (lf 17114325167) (lf 17114325167)) (node (lf 1630363545429098538) (lf 891813892698193962) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 1433745) (lf 1080949679992307723) (lf 1433745) (lf 1433745)) (node (lf 58826892337187) (lf 8486484157588052852788) (lf 58826892337187) (lf 58826892337187)) (node (lf 581641) (lf 891813890416492552) (lf 581641) (lf 581641)) (lf 1657386792661942320)) (node (node (lf 1237015) (lf 1080989262411497483) (lf 1237015) (lf 1237015)) (node (lf 11215908654132681342992) (lf 8855473088855513284672) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 52232641470487) (lf 855785093665898508) (lf 52232641470487) (lf 52232641470487)) (lf 1720444884563640414)) (node (node (lf 18143888236565) (lf 774704903452196892) (lf 18143888236565) (lf 18143888236565)) (node (lf 9076653868811560468630) (lf 1117024657037197396) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 140202699579551) (lf 8191075029336124031002) (lf 140202699579551) (lf 140202699579551)) (lf 3440925))) (node (node (node (lf 13221666949) (lf 3441003) (lf 13221666949) (lf 13221666949)) (node (lf 29140078338053) (lf 1080958476085788716) (lf 29140078338053) (lf 29140078338053)) (node (lf 106115288670369) (lf 134703329247300) (lf 106115288670369) (lf 106115288670369)) (node (lf 15906726117) (lf 882809992917844030) (lf 15906726117) (lf 15906726117))) (node (node (lf 2214731785) (lf 1026919677798285319) (lf 2214731785) (lf 2214731785)) (node (lf 11068262641749675245580) (lf 1035927976699068470) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 981897982089117834) (lf 6051198665889813790732) (lf 981897982089117834) (lf 981897982089117834)) (lf 2007267)) (node (node (lf 7895918115861830975622) (lf 774702704428941336) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 16174817457) (lf 1117010363385823308) (lf 16174817457) (lf 16174817457)) (node (lf 135804653068439) (lf 828747003763834900) (lf 135804653068439) (lf 135804653068439)) (lf 17249067201)) (node (node (lf 846764701413179532) (lf 8486322014807327686684) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 136901614280857) (lf 9150612001129799385178) (lf 136901614280857) (lf 136901614280857)) (node (lf 15504007363) (lf 891813892027105312) (lf 15504007363) (lf 15504007363)) (lf 3195179))) (node (node (node (lf 684626317392527492) (lf 3424633) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 125905692565637) (lf 7896026217641687826484) (lf 125905692565637) (lf 125905692565637)) (node (lf 14161600707) (lf 630578719991365640) (lf 14161600707) (lf 14161600707)) (node (lf 110621361578709332567834670) (lf 891817185193279550) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 1812127763) (lf 5637767179) (lf 1812127763) (lf 1812127763)) (node (lf 8707709976289488486540) (lf 8486484158687564480566) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 7449747535) (lf 7231799293808627335180) (lf 7449747535) (lf 7449747535)) (lf 8121147479)) (node (node (lf 10268893333) (lf 8412535036313332006936) (lf 10268893333) (lf 10268893333)) (node (lf 1482805) (lf 1144040757645852748) (lf 1482805) (lf 1482805)) (node (lf 120410684874907) (lf 855765298430066708) (lf 120410684874907) (lf 120410684874907)) (lf 3514795)) (node (node (lf 10671579287) (lf 1144000075715411996) (lf 10671579287) (lf 10671579287)) (node (lf 104466222497946) (lf 9372063008604333998182) (lf 104466222497946) (lf 104466222497946)) (node (lf 7449927719) (lf 792723699739787300) (lf 7449927719) (lf 7449927719)) (lf 3473717)))) (node (node (node (node (lf 1138823) (lf 3162443) (lf 1138823) (lf 1138823)) (node (lf 106113677893785) (lf 810742496027377708) (lf 106113677893785) (lf 106113677893785)) (node (lf 96114251527134608588390430) (lf 1103478675661520916) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 843877) (lf 909828290939273254) (lf 843877) (lf 843877))) (node (node (lf 774704907479523466) (lf 810733698323546123) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 12416508041) (lf 963869282075836468) (lf 12416508041) (lf 12416508041)) (node (lf 127008023044291) (lf 6493992579054663139336) (lf 127008023044291) (lf 127008023044291)) (lf 140203773452463)) (node (node (lf 86321931657363) (lf 136348502523988) (lf 86321931657363) (lf 86321931657363)) (node (lf 16040452267) (lf 1026926274868314176) (lf 16040452267) (lf 16040452267)) (node (lf 5839151123) (lf 6494001588452941152268) (lf 5839151123) (lf 5839151123)) (lf 16712130745)) (node (node (lf 10404368998033136959498) (lf 1116976278525345816) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 105015777091751) (lf 1035953265466703956) (lf 105015777091751) (lf 105015777091751)) (node (lf 14967070927) (lf 891813891356016662) (lf 14967070927) (lf 14967070927)) (lf 3211543))) (node (node (node (lf 4630618117) (lf 3318163) (lf 4630618117) (lf 4630618117)) (node (lf 11208532131) (lf 963864884029259820) (lf 11208532131) (lf 11208532131)) (node (lf 9371810785588483047582) (lf 134701180911652) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 131407546245323) (lf 7305793452179133595690) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 1695883) (lf 94563100622859) (lf 1695883) (lf 1695883)) (node (lf 11745468587) (lf 9371972909123995729972) (lf 11745468587) (lf 11745468587)) (node (lf 663561) (lf 7305766411889671651336) (lf 663561) (lf 663561)) (lf 1153054011731837104)) (node (node (lf 84022336846697872777953286) (lf 6715317487938654404632) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 106114751783085) (lf 117653516222540) (lf 106114751783085) (lf 106114751783085)) (node (lf 12618104419007622332438) (lf 101164465651724) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 141304358887615)) (node (node (lf 2214830101) (lf 7084360458003596869660) (lf 2214830101) (lf 2214830101)) (node (lf 136901614297269) (lf 8486484176279750525014) (lf 136901614297269) (lf 136901614297269)) (node (lf 17248805025) (lf 7231889373497756303386) (lf 17248805025) (lf 17248805025)) (lf 3244321))) (node (node (node (lf 188423) (lf 3309935) (lf 188423) (lf 188423)) (node (lf 88255274414894044026257412) (lf 8855401020266358947884) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 9445602264933595545760) (lf 134706147819630) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 15906676909) (lf 909834889216999492) (lf 15906676909) (lf 15906676909))) (node (node (lf 5436088337) (lf 100060658843659) (lf 5436088337) (lf 5436088337)) (node (lf 97318390292645) (lf 1144014369366573110) (lf 97318390292645) (lf 97318390292645)) (node (lf 8634058124478159274122) (lf 828743704692031500) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 2023635)) (node (node (lf 1253401) (lf 9150359763266782461976) (lf 1253401) (lf 1253401)) (node (lf 1466419) (lf 1053962166686400588) (lf 1466419) (lf 1466419)) (node (lf 1761433) (lf 720657309608706068) (lf 1761433) (lf 1761433)) (lf 2105585)) (node (node (lf 4228128799) (lf 864776895462899740) (lf 4228128799) (lf 4228128799)) (node (lf 9150449853405433594008) (lf 9150621008329054142554) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 1876069) (lf 882793493264105504) (lf 1876069) (lf 1876069)) (lf 3391789))) (node (node (node (lf 352267) (lf 3219847) (lf 352267) (lf 352267)) (node (lf 56628540137507) (lf 9150404814656219037748) (lf 56628540137507) (lf 56628540137507)) (node (lf 8338874188302428700867) (lf 7305577260705321746440) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 110621361574202983892762670) (lf 891820483728162884) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 12013707411) (lf 125351037075463) (lf 12013707411) (lf 12013707411)) (node (lf 3288719403) (lf 8855464076158700388406) (lf 3288719403) (lf 3288719403)) (node (lf 6375989319) (lf 828747003226963980) (lf 6375989319) (lf 6375989319)) (lf 8523800631)) (node (node (lf 101715094462601) (lf 8855301930079440338968) (lf 101715094462601) (lf 101715094462601)) (node (lf 169328347742228) (lf 1117024657037197388) (lf 169328347742228) (lf 169328347742228)) (node (lf 120410617757850) (lf 909808493958610964) (lf 120410617757850) (lf 120410617757850)) (lf 3211529)) (node (node (lf 14966579351) (lf 1053928081825890332) (lf 14966579351) (lf 14966579351)) (node (lf 1548469) (lf 1103472077786349576) (lf 1548469) (lf 1548469)) (node (lf 61029808136231) (lf 101166076264484) (lf 61029808136231) (lf 61029808136231)) (lf 3408183))))))
set_option maxRecDepth 524288 in
private def p25858 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x126a143c061050d0a160308284828b017c0a2414180be05020a1c05f028504fe02f813e898f020426344cb8102132a047c07b011d0af603f82bc899b0204266484990f221b241bc879106d200643c88008f5321e43d4484390f221223efc8810fbd1da64388768903f21c442847c790e21f1a3cdc8710f351e3643e878c8ecb21f43b2481790fa207a40ac81710291fee40b87fa8fcb205c3f247b9902e1ee23d6c8170f5920be421882e90b3219c42c484b90ce212a3b5c8850ed5214e44288529017202c430484190162102413c80b104d20fe41f885e8f9320fc3e4483d90ba20f23e0c85d0f811d9e43f87668da721bc369476b90d21b4a009c76b00251da63b480128ecf1d9c00947658eca004a105c0d700ba082a432c06110c93c7e0f98f1e9d9b021c7664ec7810e3b1a762c6eb1d89135e04484d68143020c05045eb8dda17aa1c4c6ef07110e2e377838a9d2b01a474a44d98112136226ec08909b90a4e03482928597021c16544a580d612920aac06702a9056e033815a82bb019c0ae407780ca01da04fc083013d0566033815882af019c0ab45e98dda17a22f8c6ed0be117b637685ec8bdf1bb42f743878dde0e1a1c6c6ef07190e1637783848e471bac39141b3810a06ca253c06b094d12a603584a8894701ac251417582ea3c82757c6ef1d5d3aae23a8eaa9ec701347514e8980d23a227b0c7550e613d7e03381f102f60552105c20b00e13be60f8806702e23be27aec5db00613d6e16e87e38fee219c3f14f59809e026a0bcc06703e205e40aa4f058606037422183368faf3c143eb4f57808e038404d44ab80d612aa799c5230afd201e34188058ea61d3a3e9c83f100d1f3e79987d288c71f3c438880488b7118c394845a9047202c4114f5580f6034c16a803d01191db6009876d0fa53d4e0f880ca9e3b3c7415e428380c20a0a3c9c0651ea502c63c980b09ea7157c03b4f51808e038404e4f4f80c20e444014f4d8686032a7a5c34501953d2640b8815089120663d788189e8f0f1c1d7478f816220843c74f299e520842401c803016121961838864904321fc410435386a6032a7a2c7350b353c060588f010281137e04484de9e8701a418a80ca89b7022428384da9e83151c30a4f3f8112142426d47978f2e02c2210c73508411e363c680b09de33bc4141486b910221ac3694f3d88da123a01cc05d00713cee0c781d0807300e40384f3988860cea401c80305093bf600980b11dfa1d9a3edc83f0fb53cde18c86aa9e6b019c0ff854902ad3c8607d8f209e6720fc3d94f318f1e02c277fc0b11dfe066a797c3190d793cb6446844884173c641054f2b8f021e1a15cc07f05713ca63d087be9e4f1f6c41f878a8133020c07282e90131223643b88108ee31dc4413476d907e1db243bc87910ed1e563ca80b0907320e4421888c905722044154f2582c20dea774cee906f13c8e43d8e8c9ddb0de43fd881710f61c72441c88511063bb2790c06703fa0e840aa4f1f8322114407382309e3b02c477e87d69e3721c43e74f198f7e1e0643887809e17017c0588f010289061602481848f0b21fc3c247e78fce0ce23bdc77b11061cea04cc05101310aee03f806104723c2c15d87cd1e2f21fc3eb480390061f3a78ac22708c93c4e0308f0a9e23022426d4f0f81a60b5419c4f0d808e01240ea477181621dc43cb47918f2202c240dc87110353c2e11c82829e1311ac29c849a9e0f1e14782c87f0fd13c0e78080b08fdf1fbc05847a190e21e82780c7a1100721c43c847ef8f263ac409f476f8ede1fba04ec08301391e7643e879c8efb01c405888030ef91ec642e87b08137020c04d47cb90fa1f2a3d7c87f0f5d3bfe3d78efd90fe1e3a77dc7bb04193be607d81548f471e8c42e87d08f331ef443f87989d5302247544ef78ede1f4a77ac2270b853bce443885591022152778c7d301621dbc3ca486584720a023f3c0b10fce200e43e878c8eeb1dd443247798ea61a243a5424b8ef2200a124c24904961ba2773cee711053bbe0a783b29ddb1bcc39d4eeb8e3a0dec774c8750fe722043f94ee58dde3b923b9c8770ee620442224ee78ef621cc38e4ee586ca0e1a771c6eb0eb21c8a770c6f30e393b7e37f873a9db7100c0938eda9dbb20343fec8850ff93b6e375836707ae0e1a3fac7f5088e1dcc4084ed9910622143f84ed786c20dea76ac13b072d21b643686d28f571c1c3a547778eee1eaa769c44f0d853b463b98801072d20ce44288329d9f0fd41fb837305950d6e43c87f4868f0d6c1a380ca9d9b093c18f82ca9d9704ec29e4ec9866a08242244ec786360b2a762c7510e453b0e37f841707293b0600c802d091d3afe1fa83f9010e090418e82ca8a9f15542a7810c9d3711d474d4ebd8112141423a84de9d771bbc1e6840507093ae620083f89d6f1d5c75ac4070e613ace03584a50e2a128a0c2c06501ce061403b4eb190ba1e8a757c3ff06ce0e12756c08707f1091605f80c30061090e12182450dd13aae035850509453aa628384de9d4f1af436283191d4b143c0654ea381ce01940c980769d4303ec0964e9f81d60d7274ec3190d513a6e044850509ad3a6637782710be13a5e2048730908f22044234e958c163a22749c73910e63a4644288829d1f1bdc38e4e8d8df21c72745c71d0d960de2744c24706360a4a743c33305b1) (q (ReplayFast.packedGroup 6 0x2132836c269071920a641488330a791de63878778a0d710141c2506985aa349a833c089010a15f267bd06719f6138467b506789ca139c6d5420b83b6082a832c7090e45418e2358efca0c31d74391505f845a1192456c5890b1623e2453c8ad0b0e229a82ec65b0e61411604180852089416e08c8eeaa0b3212c3fb505786c2044c1bd5055810602140ea504f8812020c042904ea0a719f441f8794a0a3022404285a10af9413e11381d2a09b131431a504b9bda36341c88de49dab1c1476a50498df24122768ced11111411e8238396a0930e5c38e9047849621ea799c089010a3cca822c409043e074a821c3b5072d340e0de81b71a05403e203900ea083093412786e8a07f1ba412783f88ecb018411a8764a07b03dc7804dbd826a137a6ddcdbd09ce36ea81dc04f05c30394170809ca0731bec39c503781d640d60f980caa06703ac5efc1f5019524be28684a8923f111c477c80f10221fcc43b8e8a8183012c03b40678aba07cc11880670b7a03043888462818307cc2de817507be0d9c206843f017a03041908317063a0fe40e181a7071609bc13182710062247c47786c38ebe1b0a477c8ef12571894315862d17c123be4778bdf0b022eb248fc7150bae1842477c6230c3e2faa441c88310e523865a585831735019e0f982311d5a019c0bac5231fb9019e0f98325087e1c44756873f0aba0f7c1b38231081a1044101806710a223847e990310a1a1a6434e88ef071605d409181c3025606142ad83f90a4a3a2401882ad05820d72477c40d0dde07cc39f873104d209c433048e191c223bc365891e80cf07cc20686ef0e7e1cc4192843f00ce1a3c344865b125640c2172c5c90bc5019e0f98325087e1c4420686ef0e7e1cc475682e50cbe195c138835d00ce0e2c81881c3030a1a741fc8e8905590b960f9840d0dde1cfc3988325087e0b941fc808503860e2c13486610d321a4c065892b8b0224bc30f892aa063408c065808507f1019e033806900d6030c2ad86a50dc61852320c4e509c2338a172c1f30c82198417282e30716061415680691d121a74811502f972e40b62c18b46911b161c5b146cb911a3a321cdc0e319d10e4e1c986cb073540ae01a84e5011d40a62b784c69e4f0b44793502780aa04c2793c08d1e4e0ae2812c60b052521fe43f87869e573cac0465023810e0c74065502181e203dc6694f0180be3c0280fc0590061118e3aa8748883f118c20f47d7817202dc3a386a6866f0bfc19b87d7057140767838338a037151c801c50b09513c0e2829002828707747818142a0330d942068386a02f0fb47c1501581ca0272809c42320230db41f943d787ae0e1a807c34908c940360938386a01709a41c241358a4615ea097c135003204ba804c6670e71401e18e843ea00b1954398500388ea1292800c7590e613ffe1be8ffd8d9e178a24ac65b0d891236246801d09293fee0298ff988de123a7fbc7fb06f13fd61b383f89fe70f3c1c64ff18ec20d5c35f4fef8ebe1cc27f6c361082e0e5a238c6e30bd617a402c8471091d3fae1b283889fd310141c34fe790a61f727f2c2c51d7118e633386389fc7173c3254fe1844e117a7efc41107e93f760d5857a9fb71d841ab84649fb321d438e4fd78ba617440184353810201fc31c434186820d4a7eac4010e613f4e348868f1fa33f342e14fcf8d22032a446c88d088d3f3611282170195246619982da9207240c2c389189f971f9416e4fc98822111a7e3c6d70c953f16162864c9f870b141f94fc184820b2a7dfc08100fe3eea3a2c74507e93ef643b871c9f77172431d4fb98a121a9240ec061103a206c77b8791001a0a0a7dbc08301c6032a7dac46d0945026e029809a9f67175432545af8b5e148c2bc4fb18a4616742bc4faf8a9205727d6c46d0aaa3dba7b8c6571ee13eae029809c9ebb17747ae4fa98c02181c3744fa7862e0d727d2c1f304613e8e23c84770dd13bfe03f83091dfd3e8620683849e3b01fc1848f1c9f3f21c42474f9d8d1e1d227cdc54d02b13e6636e87229f2f0d941c24f958a1612aa7c9c06703fa032a7c8c04f01393e3e38887550b4e1d327c6c17b04613e2e76e84449f13173c2f44f83887e100c7c14f5380ce3d4a7c3c5c70bc53e162b3819e9f070db41fc4f81884e032a752c2011d493dfe2ea86509efb1a140654f7b80b2123a7bcc157005a128a7bbc20d011e1e143de4f7590e21242105c0350372082a7b6c50f1ed93dce18085f70d6219e2752c3251d493dc62e786509e333c641064f6f8a16128a7b6c7471ecd3dae275808e9d630de43f9880f0889004e0a08eb100253da62bf85b89df7151c251478d8f1a3bea7b3c3250d513d96091826300613d162a4815a9e7311b42554f218e8e16e2121c24304f53c2637786eb07bd3bc63b587f09da707f407d815485eb0c9428680ca85e30bd439782f09d5b1d1c192843e910b038c04e4881805604141c3827a90ff1e04038487d88da124243cc815088d21c623984710dd11cfe192873f087d21be3aa87110b4e1d22436c395076b1ff43f843ad875a1b841da486980c23bc2401c0611005219e3b18ed290c30c0c79c485f8a063d1242ec4fb1e1121460428eac85770c1c15d407180ba01c20cdc07d03350a060308280812301ec048419d80fa06720cfc07d033d023603d808c89930204264449b80c6) (ReplayFast.packedGroup 6 0x2eaa4a8c11b02322542844c47b005a1bac385855b21120db40aa513f8cce19b456046178c2e21d289ec03106ea44ee29386e8a2731c1c3ed51358fb61d4c89a4941823604644a050018dd6400289bc75f0b8544d636a8730a2670d3c17d5131887e061c1d9512f8cca2eba441c8830e3908f611e8e8ca25b18e4333912b90b2222c39c512986c2212442b5127845a1592892c66b207144460f780ca8287017c0a1510d84da17ba87ec26d0bd543b618f86c2a1bb1c1c3a650cb863e1a9a001c30300053ebe0ff8fae9ecb09bc7b24eff83ca3bfa78ec1e51e39220607d8880a1270344865508d8cb243b2048c03d01211d9e0308766a06f079c8464f6b81aa3daa812c317206d40663af86c490c30374430485f83da217a42ec06310b94036206900c9fff00ec86e417183e205c27f1c10321253efe19190249d9b105c76f4ead84023ab26e0c36721f936fe32b8fe29a53049c80c4d278ea63ffa67ec6471d991eae3a887aa85cf190c173910a89d3440403d807f0cba195432d8fe70b163efc67e8dbf09d2136428485051a4e34aa274cdbf0cba1954880865b1fce162c7df8cfd00f601fc2378d2909d234b26dfc65d0caa440432d8fe70b163efc67e807d00fe44442838f1109b215d42378dbf09d2370267ec72f223e442c67e85071e2213642ba802f08fa11d48864fbf80f601fc45a889d1f7e22ca7f3c65b0d5a3f9c48051118cba195488591110172027c04e9117003a1372888c65d0caa442c78884d9222e0074050510ba222447c04e4d2780f601fc69684b51a4d33f603e807b048e448c06485090a0a0b2c017824f09ba06ac2bd8cfd1a0a340436f910aa2473c4426c847b1fb9349e6368d2722430a9c361511f8036007488ec2cb0192136288dc7270e921d3c36f83ef0af544660d5857ca22f1cbc88ac1ab222715ec37383f8a22302dc05c82cb005e1362887c50f063e032a886c07d00f6091c16580b7063a0c7c04e83f51a0a340467e86e1221717fc30c8902a213142c2a38fb4a20f1b841f9510584b20b72463d105118a195c46351058cbe19644994fcb8e461844307850b0a8e3ed414b85ec9f7f3efc12c8fcb10b53f9e882807b00fe241c45f865504b2241416e8fe71f7d441632e8906a2070db41d75101919e161c46850ff88521d2a87ec3ff07e543ee3728614a1f3173c32b85ea80cf114403350f786ce0ffc1fa50f58a120c7c32486a4a1e71d543a649eb8b0216242c389eaa1e343c42c08587130943c64ca858512892f8e31486230c5a2f8a877c3f905be3afa795c0351e550a0611a830d050143462ec80309d8f10fc1fe83f8848f091c7634f2b819e3cac03846a3881e1d7c868423f847e0a4a350c6a101921a8a876c2c505e53e762ff8f9ca1d71b6436a855aa1d315ec26f4ee79dce1cda865c03b2195439e3e682829cdf06fc1064e6b8a5a1ba271dce6f1cd618cc71d50e583d614e40a050e38666112273fc4bd1cfd07360e68730a1bf12f46304f1983ba035c78c50dd837a43723b3c07f04721d9a86ec0d1011d432e0de8f769997432c6658cc2a19b433465b4015a1ba0054035806521be330c032806b199712e466550e18e4e170a86fc01521ba0194865c4b321953c660b28f1900e1437625e90dc81230b5404850dd896e00540358e7f897e39fa86dc65b20f11e962cb88410f4943661c78802a1af20ac29947718ee2144a86ac66b082e40e2869c23910d13c4e1838f12a1a319743984c77999a139c63b50cf83560db41fa50cd895e32d211ec8750fe63b5a00ac023002a123a11dc23d04761daa865c4af198d43262e685eaa18f1d8483f46178fe60dfa309c6170dba184a862cd9d02ca3752861c4b11cc143063798736a17f08d484c478f810211ac3c784c68187030c01190baa17b11ac263503d83c640f285dc65509b142e685a8cb690531c1428b88290a6542de32d85e8a16b12d425d8e5c9d6f197c75b50b38e1a0f1483050b18cbe1cc2758c3611d6142be20883b6990f05846434d51a15e05940b38d50a15f35740b18d86828b0a1c3d18144a15b32340b08c82a157105c76f90a9888a429e40a888ea14b100c0d581d0a1471fcc1bd50a182ca059c6aa509f885242761fe846080d301ac034909b8b9a1852762c7071d8942661808868a12f0b2c1b6909588020fd2849c1f7212315340c08156a11f08d47cec30f0505011e02380e100ed3c9e28684a48fb71d4c7ce47b38d2a175430742b988de135a0cdc7130e95000e16882b90336000c0078f2685731ecc3d887db0f120ae4002808ca11b15bc0cf442183da0c442104f2785fe3c9a845c05f03d61e52844c52508fa1ba20b8c17102ad124e02b849296ab2d547c786f9086a169c84489db02ea4212844cb550df23e3c21a858915d5421e284864508fa1362842d0830b0616045a45083973242062c38b6096ab1bdc5c6858716a9404e1fe9012929342048418949023227ea841c1130236265a840c969138e0454551507f87fa1cc27ffc6891d6b1c3c3a448318ec63ad2416c489105a14cc36686d10bc641641bd482d905a20c442587fb1ffd40661de9018a0fb148c2bc8f030ab541ee1ed90609f231cbc0e98f9103a141e62e685e8a0ef17ac2f480591ff141d620b8446a0e7014c0504f7f8112021c7bf50719946386c2588e1ca0df1c248304ff79fee))) (q (q (ReplayFast.packedGroup 6 0x21125b2c059092127b62c0858716c927668a984dc92e31044808484d86c221ac7ec484b851e462a422c5871521178e8c28f1089d3454c8c184de878b04544b842b78daa1b5c307424d849a1c9c395865b13da0adc6938eed222e0f144fd89fd0c3a280a1e2c9d922fd0ade4f6824d0cba464c8bd911b049a19748c989ed056e2814260865b13f619744db82590b92279c24385e3108a213442987fb09da18d474589fd0cc6455c4e942b7a33e446c126865d232627b48b5865b09d213044dd919d0b1609642e4865d169a2d2c15b8b11078a2b441b08563025e2604089837b0fee212c42c82e509da18d425e84af168a198c63f8d6f053e184a15bc2590b921c9c1f38ad106c23a2c20b87f70fe21fcc75888591d221ff4407833109da3eec31a8ecd1d8641d415b866f03c242628cfc9ed049a196c31589baa33b19748ccc58b1479446e126865d232627b47e9ca8d0b16270a4f6c24d13da445c393872b1dda16247e989f58b0e27d27e9cd27018602247e985872331445e88b91230a12446a8ccc61d13dd3f4e32d91150e4e445c7e9911a9ddb1c1c86e91390e921364843847b0af60fb437449ed8b0e46748cc824d0cba464c2c4865b13da0964416811912863bb42b189f49ddb27b412c89f70de63bb28cec24d0cba464c2c3919c878b0db480984230e1a0f1412383aea33b19742c489b4a3370d5c3615199849a19748c991978b0e16244e051958b0e29ca8c9c187222d46462c38a92a31f161c54e5157a2d6455a8c4caed15ca18745734fc984063f228bcc3590d8945ce379871d10f6205422483290d8944d61ab845ca263198c88e5059a0b20dfa797cf2f0d8944a685491589e6f3cdc362511f86da3ff638b83b29e9703141184f498b920d8437f8e8b0fee1fc4425876b0a5e0b92776c71d10ea211c3f9837f06f214c47fe4d059a0a3a32509c3611dd927fe1ac80ca8db3100c0d586d893d31d641f34877848e440a2e3c3591e950f9e38683c90e4509368bc84c1049a1d4c693917113d221dc2e383e7136e27fc4fe89d313f6270c12c85cb1d161fdc42c86350c3a198c50188578e0e1d221f3d179049a27a43a988770b8e215c8bd875322e213044ec89bb0b16172451e8ad107ce2d2a4eccd271376162c30e8b449377162c5a14857849a1d4c43b85c70b162a322e3d179049a27a43a991711a4e16247a4885713e226ec50989d9141a122c12c85c706c23fdc2f1485789821d4c8b889e910ae1d4c88a85870b9226d44e889f507cf09641b0870707ce0de288ac58713d93d264f48587138127a6201913522450f9e3fb88590e92198c31a424d8ebe21dc12682d986ae4062126d179049a210c1f382d913f645ec26089e913c10b663af887722f209341f3858b151a28f4421917b09822d0c2e489e922fa404c88f87f710b20b624f4c5c90ebe406435e91370652198c1018f490c690f9e42185870b1227043af83e710ef454c8c184d887cf210c2c4858713ee27c426089ed0b9221dc4fa86eb2002461426c847b08fa15742bd89e907ce145c37e86e90e1a1c244e89129222921de2c488578b0e27b42e4875f10ee215c31a86630d79447e5a18ff115a1447619486c2a22b27dc27689ee9fe30964745c36106f10b6616c86349087100c88a47e584b20dfa276c5cb0cda18d21f4c72305361afa16cc6631fe1093e1019136849b45e426082b5223a093c1f482d92322061c27689fe830f447488f910b048e02248918403035605d40e980c9018e133c122857b03aa3b3c12686df026205c40c3821f1d1513b64db89e713f609647dd885710b6210c3f282e509da0b7216cc1b50b1645ec51e8a8d16863eec12c885b0fca0b64194901887d30fa42c38589231244c48b989f0a31327d48b9c40303561d7c36cc57b0db21cc2898c4c1056a45e4885911f223a093c2c3858923123eec42b871b22621d848c79172a263442c88f911d0b0e16248c98247011221dc8918403035605d40e980c9018e133c122857b03aa3b3c12686df026205c48984e8b876610fa43bc87706b616242c389b504b23a2a8c4d18913d9464e8c489c0a32345e488e911f221646244e1518f835641fc36c857aa31b0ff41b6842307e9462e38b9102a313100c0d581d503a6461e110813087d3461426c847b20020fa42bd51858eb2460e28486bca23b00ac016911c849f447c8a984d9049e09128c0ca0322ff162c5a5517d9622162c4f0517b968e162c4ff5179869a40621bed05906f90d461a886c4a29b105c8a64f499e92216a8bbc5090d8145d629581b10af545ce43b89f51dc227da8b8c4350e261d328b7c34d0d8945b638a860ea2d711d428284d890f321e4447510d88de4432883d1070e994526571841717393ba675c83f303f206ca682c3611dd1340603d807d1a0a34048a485f5120545a638886e88c2f185c38e51678d9e18ea742c66d1d094596063843ea2c71d4486e5161882e1b2a8afc02d003a04c28aec6eb0eb61cc28adc52500613cb6796871ca2b31bfc20b87388427084c0655157851e184a8aac7551d69454e23e846f0bd1093e12782410bd545461d8914f83ee040c0d9514d8fea3b5a8a5c5090d4d45262e691449d0b163c7424bb18df619ac39b4ba997522ec28a3c2b105be0aba8a2c7090c1d3a1624c8e84975319ac5d4514386b60dfa8a0c6670cda) (ReplayFast.packedGroup 6 0x3b6c0ab83bf249e491c91e92538b0249462c18b3ea47b160428d858f0b062b444c0923d1621491e9238b85970a161c5a752479db649442c3898515a604ec2468489248d494676d8ae3132a04ec5a0848d090e491a927d007035627b64f6918a877f1d6c38683bf0e452e764f68b9ca00f100c8ae8ebf07ea4524803856323e60efc1c2524d8dfa48ec39b524b8cce0ccc8d45249a47a486c4cd8edb154d491e1ea8d9ca48b105c43c9158968f02e42dc437d86fa2d1c446c88d0b023592446c88d17352d1e1be85518dd6154492285810b062d1c51e8ad1167e172428d8ef1240e2a32922c6eb0aa249142c38b5f15a62d3c52085c90a2e3bc49038a90a48b1bac2a89243240e2a82921cb97149e2b8c5a0825906c2121c7fb51178a32146c5c7437d8eaa168488c91170db10b9612c837d05c949063b0834708c948de38a86e921a3175c8684847910e22244238837246e0b928edc5d923b542be4198e910a36163c29e873b026e42ba91fc1ab07e948f637e813b1d9a48ee41c853c91071bcc4415239878244d63b091349fef3fdc1724ef184b20d847785237895e14ea91ac26304de00c2919cebf03860e1a918c43f064a0c84309522b880606ac915522f87b23f6a8ecc71923b148b63ef880ea4573afc1dd8eaea453160c5b652278ea61a2435e4817902e1e0a426c6f9109948961da837aa253105c3339128a33b0dec8ce853ca44702c441e8596905b046441650a9866642a28dcc403005646e2803c403200d48862c78ecc9de31c147788e8aa43f0d8408c837aa43b0f6c837521b9d9a3b6474552198dfa1bfc53b512ba256485e2e48636a28709648a182dca07f40fc8a441878356061c2be5215955a2a9c2748aa4a4272f542c08ba2a4230f6c22f520f863e1eaa906c7f30f4d482e00d802b02614826017852ca40f0f5476251f3803600ac8f9520583a2074c901c04f02613a4e749871c9f9717347e55201820e05628ffc70f0e9547f633184110f5547ee1b391f987a640328fbc3cf201947d613885ec84f304ac13c838aa3e704c444251f187b63f6a8f7c58d0822458a8f6c885233f014c0ea51838cce4562803cf3b016a07cc7c84f3b87f2401c1fa4cfd832a3cea2a8c75108060db421a9183233e45c43d583cb19fa15448b451eb86620cac05851e99536161c55551e78cce1bfc39b51e5887e3b3a8f1c50709b1478637986671dcd477e29191a4a3bb0ad431b51db851218528ecc3c71ddd475e2e685eca3ab16343a651d38cb64322442c1d1110a07528e8c01b005e123a8e7c04d055916c62d88174a39b1ff413e91cb86c21be41ca51c9810a007c8de51c7a36e0fca788cf110a0e142442b51c58b96199431b51c38c2a183c14686a6a383117c1508460a37f100c8a481d103aa006c111809ca37b0fd41fb8087236d46ee042808707ed46e60d39148a36f0dcc1ba8030a36b0c4c165518386da10d43899183076d46ce1f98cfd0dd11e6608e8799041946c63ab84290e9946be23784d8a35b1bb41b985d30dd146ae38b828f0b9a18428d4d0a90e71469e2c790c0a34b185430891a38a1a128a8d0d159082e42a27ddc2b51f750f2e386836d08060fcc1fa82470346069c1e55143a2861f828cfc36d086a0fca43bd013084621da8cec7f31069215e3a8885697cf18b43158be6a3370ccc12c8eb0a20719747ea43cb876e440c1e58156a29b044c103914ca3131c5c2ec86e8a307091c1f942918dc61b7c148514987f20fd418e82caa1130d84775502f853a1b0a148c2910c313eee20883f69d0b1b941f94e798ba609942f5484b8e2a1ba2402c3c71095178e82c82e489db037485f44dd9526162c4e3424d849a178c817824d100a1372274c66d09da3bcc81c44dd849a3c4406484e92272031c26e847b08fa3eec21f85091d7a45142f1908923163a1458e8b9522922e1433684991cf13a162c18b451d0a2cfa7ddc6eb06da1c3437444e989d20934402c8051e2127662c189e691c32b442c18ae2900b14248cd44e989d2178c126918289d327643a9824d09d227642f1824d0ea645c46938f110a12201420888e1226e462410186ca93b309347dd865b13b13eee2f1824d1f76460e58e91778b062c427ddc24d0bc63eec4705157887e0fca7ddd183049a178c3af8ebd09823c4426e850908fa462c379861d232644dc101871d10ea21ec42a88151f76112422382b5065210448bb872f22ad464e5ca85831689462e5ce91858b062d328c1c24d0bc645fe5c991738b062d0a808c36d07f53cfe12c8eed882e3ac26b2c583169525c655085831519178e2f18d6512e2093489c8f109acb1d4c12684291e7e1d3a5e1c58913c525c612685e312e23c425b1c517178525c6284880508221d4c8b89137040616042c38ad3162a1b2c5b144e98cb613a22f1c24d0bc625c442284dd003a00b42b1865d005e196c13d846f1dda04c45ad858704b216044c284891ac92d6e2c0858716b53bb612685e30cba161c8084d65823235924b8ceed049a178c393872f0cba196c788913713da080c06484dd005e0b2c2c0858713d62d8c5208b5b1dea096458a9161123e25c4569515787e61b8430750898ac2422288dc1190c2d3f662c0858716bd178e7ec824d0bc540462c08a409fb309343af89ed0b02161c4f5913716c6080c113917316293bb612688458b02)) (q (ReplayFast.packedGroup 6 0x353e0b381651a9d4a962e7864ca5471a0c32651d588224752950c5d50ed94a7e37383f48e8b1b8436f81ab1fba100c3a2529d88060fd294dc64909b14a6608d8ed6a52f058422352958dca1b741d95293994617fc65b419b8ea6066a948d2670dca0eda7e1c4011f853f163b682c51d091db632c8fc4850308d43b68280a51f058494750fd881a43f25afc40516bd09e620682789deb1d8c77a508d88024232048c0d3012143763a890dca4b30ffc92c417181f605c23f7c05f0fdd3f2e3848fcaa51f077492a503d80fa40f21a7c68109b10cfe1a7833f01954a063aa9280a51b015c760812ca517175c25150dd8e0e1d2419290dca513012403b500b8816402a56ccae90b0e2b62943c057091d4a162d685c2a5070afc1fb4fcf8d1e3f3a819c31920654a062d085c29e6f3cdc35e5133812a44ca93fc0b701721a9a93ec0c5018e1a9a93dc085011215fa93cc7290d8949de1d88297076d49d60a383b2a2db1284345916ca4e70d1434686c2a393100c0428087017602f47c191c8a4e31c5c14791a4a4df10241138fda992b325458acb150b0e2c7247ec5810b0e23f2642c16702c232123bfc7af0efd49b60c083ac8c131824374526b8812089c0eb52698cb643242e6828f24ce09cc79e45af8af215fc2d781fb0195499e38b8614a4cb1bb432d8feea4c7015c09851778062069c8de4d51881a075c0e9812324c532562c09176990f354464a8c8718f53fbe2018feea2771c5489d5263810a00c2834c72903ad38be32d85ea9bd738bc8348dea90130224404526184020fd28efc6df23bd01a60d48068a4bf0c4c18c864ca4bb07dc0ab525b80b217a27b5c03f1ed549661b38386a4af07dc0818154a3ef0d9c8fb480988de00c233dc67b1016202292ac0f10281494e1d983af03fa055a71bce35195212c471b47f58fea0de25a3c0b5168d49460a983b2a49f0c9435541a1834207440f8810ca22f1bfc7f64b9b8a5606a45cd91e30afd2e6e2bc857b09b206a41224b63a22e2d8c5cd43b59d160ed47f641a5834a15ea823c6f3208e3b827d7cfaf0331492e1d99249820e1ba2923c4b3097e32da921c7192275174e2f586e50ba2174c1c5923d824600c2919c36906d600c2915c36f06e200c2749c6f31d253b9e3798ee6a2271c6429383710dd13bbe38c8eeea21b053c1d650fd824e0e32863c6e7075d3e064008888843b03fc08086e8842708741094f6d882e29ca78ec5cf0cb243f217bc2391e3901a6295857a8047103c2e78659058a19340118f810356444c1fb83250e8e08047c140238b9e1964162864d0ca21424044840f0dda0bdc01186e11f0206ac88983f7218e3a940348f6c9f030b142e786590ca21934284910d09ad10962128f80a42b196441840238112103c75c83f3034606ac21280cb0046135a17bc40f012a0d3c17b51f3880648cc1c251f18b0626028f2c52909b1401e0129006a37f1c543084bcf8de61bdc5e74b0d8de61be458651b98c3a189c560518b8b062a728c3c21703863cea8a2c6b30ee1448e20190af8cc24572700c0b7016a10fa545c321055128ee5458259147537f66f58e010c6637f2816c46d094d3f663148ac69de3172431a4ecb856203041554cfd8c3e2fca5c5c6fd215d0f2e2c783ca96bf0f347ed4aa78b02161c56940c38c56030a550c317087d1de621a877893ff349c34487790b561b0c21b89fe94ab29542c085870c4e2d8252ac6271732160c5a44845a46a0e123b9c4170889061e20b81868797146c76541878ee63a32061c403030e1b9c36d837506ce0f2c422875f0e62295444681ab0afe030c8278227080606ac7ee85a30b3e481467e924094ab1b6c201875f0e621b9c52a9123111929565af888c9483169c6934845830e0f2c36d84030cc21cc444687630eaa0db4373840303563f742bf85a30b3e16fc04484d903a6479400e8551816e02721e5c55d080645743308aa10aa22114201915d22460f2c7ec840322ba21142a883cb22460d9c2c08a408797100c8ae912306da490c1e58b8b176a2c8c52a8ae90b1e146c12c9248879717241b6840322ba448c921836724a20f2c28d8a5b1de22bba2a8c6e716be1542422c40322ba19845508367152e100c8ae902d22460d9c4228aa6a2470db41b383750dce100c0d58fdd0afe168c2cf808923ca136405b801d1f22461c4424aa788064574330902d06ce2a34553858314812a9e1b3836d14ea2ab4541841711a6100c37286e703563f742bf85a3098245ac8f292150d1a451254bca970b0e2a9a816c6e716be0d9c4b8c84512e1401e00b813120a92d7e2d08fdc830f061c2ae83bf911a0df62ce8174831f1bfc20b924a830f0df41df8187031e06ac446418f8ec6089c2018ebf22920fe48df81d300360b84232818f1d7647ca0c3c88d080606ac5af8f3b2456100c0d59149003622141fc8247005e47cc0c3859f09b205dc0c7857f0dbe0eca76dc58716fd2d7e06385a3224644621dfc40322ba19841df8aa1844e47c21dfc3bf200e06ac42385812059211e5af8587172d0efe80381ab077e29049298aa10b020f2e2c786fd0a363b6c1e584110b061cec51e8a8d04b2211a76dc51b0b92160c5688a3d1de22a32550d007035616048c54a41970a17243ad8aa107ce145c2c3884514823bc45694aa18eb62a841f39242877f401c0d581a32372) (ReplayFast.packedGroup 6 0x5760fe815c9ea703ac7a944c989e211a426442f5853e337a143cf63028b338c25c8ce8801f007c2fc85f719ca0bd4676400d83d2017c1c8800b0f223c2c78d800f050d002e005800d02894cae2a38ceaa49304149245329896e3392993c4f719d14c9610087470c923da2987d30f19ad4c8e03280e90195407e438901ea64307fc0ab5319a6320e6a98fc30319c14c7666e82a719bd4c6e2fc8282a63312d42568c691ec6338a87ac31f0a12192435590f509b21d4c017910305950e8e1d18cdea62f052c1d8439f873e337a33bc0610f2e21a4411801109990b7e1f5873301720f8c18e82df21de0d7431886990d5a19dc67650d380fe434a98ac4f319d14c4e35885f7046601fc03e8cdb07de334a119c30100c221a43ca87e7046608e441f82cd19b619e41f183ef0c620fac8a453118a0a01ac35885f70602408c66d8f130faa202c33c863122d54c3e1528cde9ebf100c0eb4f4583fa169e7a2818319bd05ee0ec930f19aa3d7c0bd810302b6334c0f381e519d6338422880670b4e3802987c1db19a64c360c19256a6171abc674420f9e0a110c0ef820e8ab716f42ad42f38cba0d34179454b8a96150c3744d8f847e0aca677ce8d160525462008950936726cc16982cf19e526ce67782d11b1d254e1e289a08ab31564374493d927a254c4db81191365254e0898115144124f64ab893d0236254a984d0c519694c1e3208d7aa60b4c146bf84e719d14c1627584e119cd34c669283091a614c0e4c3811915251f6e2d587daa60315340b18c2a9897312c2fb85f918cd312e62585f518914bfe25984bf18114bf6384845b8d02116a4a8ceb903f20fca4a5c94b13fa04644e443c592a20f144e74feb8dca191c7634db38caa1d6434186bc91f316242c58b44914f0a3c158401f90ba007a099c3bd1fd5007e0418025002e0214453801f0266100c0e9401f803e08844538025002e04ca453c8f90106021445349138112021c04283fb0dce15fa00fc8f9003d22b613891d2803f020c042801f114f073c45688a691fb160c24048f99b6623f4489858311f136ce2de90669aa336cc766401f803e020c0148025002e009c0968d5102614bee25f84bd1af5358e16982d11ac5418e1fe8850a0870d3435f4d6b82c635aa73fc7050276410a64fc4b71cfd31be27c906298db065c03b4c6b98da327c63582cf18dd327e16882d3193d4be615285eaa1f71b8487d52f78ea20f9a7fac28f0c2a1b941d74ca7810e021464ec3fd07ed2176043808507fe3fd240cc85d103240da636cc6d193a0b5465350018cba40020d8c5cf005a0b141ba876d1ee23ae428481b109ad4bd604380891ee10bce205826905e54bce07380c092c325844ba811b127d4bc6392872b0d8946e68dc8ab90c422aea977c6ed0dde18ac3128ab8828303c40f581409e873d0c30852ed8b162602975c301050531862468c60a5d3123462b52e78db61cb4428487d809a21f2972c48d180d3a9e06387250e563a9a501ca0302322732971cba5176e186c5d652e18c42189c5cf4967974618745d5494792ce251c08d8992a5bf1c5c1db52dd8cb217543265135879a44d296dc5471d554b6610e8030a083410416552d785823ae296ac26d0cbe17aa7e5c7511f96215a969c7530d124b3a819c50f20654b463498856a59f196c35e52cd8a1e141c7d9526183f64982965c70f0d2618420e6c6ed039a197c7d54d8b83c6076c0f38d8aa593100c1fc838106ea04c291dc6fd24761cea3ccc0f103ba1e62962c6670c6d33fe28787ec8f934b143e48cfea58f0eec7cb52c5837a33fa142c30d0509431e36f90c6a5870b4c2738480a5831a84352850f0e994afe1e0828f055520de4008837072e429e368853e9b67429c83a4cff9a1606dc67f47c9837636ca3c5c7c90f151fb619286a6841f083c3e087eca57b03dc0ce52bb8812074a794c507057100d601a8f189a9f159c0d94c8583fe056a63ccd4f190a31e219bc237059e0cda3b3c3070ecd04fe0ee8f29027d4ae60268076a55f197c2f452ab881e19648ae525d82064972952c049026148be0ad8159016a489600c8076a3ab141423a84aaa1cf004443450d78cae4a92851c5030cfd3fb602f806107311d9e3b390e68ed31e843b4851d24a93bbe1ec9134948f16842bd4a4381f6056251fc1fd02b528f608c90a29453087c204922e9427175c9158eee89034aac50f8481149218b4523862b14861894522865b244e292c37991d304a6436c5099269145128ce1298d04890312042ae8a3e890312049558a1f147a145c1ee83c912aa28a408c813b06c21c14519837b14961fc438387510ffa20cc1cb91d50a7928ce1b083dd07b62554519813b244a3fb2378c68b0c21120651e875b0e461c2c51f8709148a1c3451486f10dba4aac50f85170ac6255409d81190c46187c24c8a47148614fc32d85e9106a120486b52aba55629243ad92ab14924ab452183d50e461c2430f8a44a55b0f5413892ad070a1cbc3948f990bd54ab637086e50e461c9c2f552aba55a4abc95552b7a46600c40908386a56b105c74952b386ce3aea958c3ff07154abe13891d30c5a291a956c62514894aae3158a428baf175c24f861488b717543084219843210b422d52a9880a4aa2772c4d50af10ee61dc8ee4a5530ee47cb43b58dfe0ed2768c6ff1da23b7a953c6492195)))) (q (q (q (ReplayFast.packedGroup 6 0x1fa43d7903719d6155c0574677981e029c0818105020e060c67086090c82339c2f98fa90ada3392320c6450c9205ec374460985ee051c0c18ce1020e04140168c0f249e17cc7d48ce50ada1364673456d804a00840538147019603340c18ce1073e33640818cd3007203bc27c84cd19d615640ed931919a9156603e8803071e3d12266c06100fa0c1e0f3830685ef009401080a7028e032c066818319c20e7c66c80610206334c03e8107020a00e4077802d181e1d0c3a386e919d6079c17b83e399ce13ec183c0b10f6240da17bc64521d105ee3a183ab1d8d051e052818319c2051c66f83a102f5051e00c81470a0a339467480b9096a31a40c08076828f040c669807d007213bc1cf8cd900c202c43d880b903063384077801919ce40dc675850b19ca33a425a8c691e8a051c03b41838206334c077818307c61ec417b850f0a120d0217bc3e30f62060c052810319a60794208839f19b201f40838105007200ac0538c0f05ee17cc7d48ce50996336c1d183070c6219246758ce709fe15bc33b44cb83ca00e4077802d0472434c789819f09f21f342b38ce71e2e137c31882bc860f0e8c32386490dd215fc26642f787c61ec40c180a50206334c0f2839f19b2041c08280ef005a132c183855919ce0bdc7c28ea88ab3040c66981e507c61ec4077856d033d13363a085570b710c1e0c180a50206334c1cf8cd9005a041408384cb07c61ec40778ceb060e334c87482f780c218c432482f719b5132e60784cb19d613fc27d8ce519ce07f699681fd0ab1132e23a931519c911d62aa932c87c7060c052810319a607941cf8cd900c201f408381050072303c05883e319d633a427984f119ca339c2aa8fa923a90f8e27a8ce883070294676810319a607941cf8cd900c201f401c8475099602c43c8883d1036060c29a83e319ca17fc873849a87c714d40818cd30aaa33ac42f85670ade3a6c67341838206334c03e803903ca0e7c66c806109961e5441f818319d617dc39a8039214618c41f14183899600b47ca8ce519be13340c18c84899b0e7c66c85ff0206334c03e803903ca4362265c1050206140c28084fd19d63394673854f23a911d6676839f19b2018408185f308ea1c5438783e3264e18c42f98ced19a60794208807d007200b400c80210f2a02c441f87b10cfe1cd467584cb259a1cbc8de44cb83ca03bc0538f850b710f8e0818cd303ca10441cf8cd900c2041401c802b07c511d62f98ced0206334c0f28411073e33640308107020a00e40158c0f0dd217541f1c3a319b608e41f182bd0c66339c869802d09de13621f1c07d007203bc3ec8f170f623cc40cf850109fa159c6728ebd19cd0e8e84a82ca873f0e8c08381050056303c149933519ca0c26302860d0dd1029606d8ce88073084401c83e3073e0dc40528039005a303c188830919da336c305864724864cb21f1c03900563efc1f1446b897e31a2052c039014a0f8e67683050fa90d066758307a06e339a148c4b319c90296148802505fa008405380cb007200b400c802b181e46dc05280ab05261a943558359086a4c7c66e40ab8c061822052c02d004a008400c91b700720bf4077802b014e041c295810b0a4e334426f8cd319ce02942f9860b19ca02ac40c8f2119d502ae84a824707f5029614986ab086a425c8084039814a0bf4077802d00320084012802b014e3364187830d06020c1c6768ce119ba336c23a902501964c8c66a8c69236e0fbc1f18cd301560b2c877834119ae1f5c3528ceb08d6041c2958cd109be059467380390efe40da235cc0f1f524ca2055ccd9060e336c1868ce107de00b40128021003246dc23a830f19da00ac0538c0f0c8e02ac67580af0a4e44f42ab810c815f1d1c992852b0b7102ae66c830719b60c3c676864919ce18c41868ce107de334c23a8ce9015e02ac077856f206e1ed44118841099a132c2cb846b0c8214d47da8ce488eb33641878ced05231434108d33519c907f628486451b7907de1b782912311050e1438cd50a1a07dc2f984a508da050a0fbc30101ba077411a82830fa23bdc41e81f719d613d484590d30102336c67386491d563af429a85670b2d07de8848142828b04fc2368144827f142c77d40a7a662336467480db262231a41438cd5014e33ac0ff820103f633446709021072204fc0538ceb262231a499a8ce5018e02d40af8077003a3bea053d31118d233a405a80a702be01dc02681438972338a053cce9262231a41438cd509ea036c9988cd900c207640538cd103fa07dc6708cd3061a01f405887c108ea0842053cce909ea4c44634828719aa036c99a8ce5266233640638c6d03f233841868391014e17cc2548f030a6a339c040814298db4c44634933119b231b4180931c98db334c67484f5262231a406d933519ca031c05a903d0a6a128c66f801d18d904fe23a813e9e9f007403b447588864c72053d33119b233a406d80a703b20c347a740a799d2036c99a8ce526623364063808100fa029c6738cd308ea07dc0fc8cd119c2003429a84a281b7036c06f9332a66b12cc67440d981ba0364999ccd5050e31a2035c30500d50e7e1cf8ce0a6630bd4997cc69262312fc67447d599ba0a6c66f406b8d620cea007c06b003e032c81182fd06420c5c66d8cd919ba08e400782830faa202c7b986332622339a996c50d0955) (ReplayFast.packedGroup 6 0x4ac00742f59d163b648ac42df8ec219741a842d78d0e3df215ec4051fe50a461b283bd02520e22143c40f03a10a0e2f5872f1f2d09d62058269258d08ce13a800e8423161c5ae41fd83fa045408c89ca83fb28040898aa8833f02242838bde833b067416882d31bea13ac6fb419d833a0b5471884eb1c6506766f784eb1be1060e393872f08b905ee6d18d7302c632e20a4c3fd08bd051e3b184091fc1051616b81438fc60de209fc0dd0fcd043688e844482131044749410386c228f443a8e8e81b71964162865081b31b9436e83ae8163197c13690c8815f0c9481a40a982be04bc643400d81ba0032053cd83037233d2052c0f107220a02035c40908c1001e27a80d509ca15bc0ce87b50f62208c3c484c7000e023a033c405077100e635086a90a121942010c4b71af9004629c8d80801f0d9c9584005800a4cba006c3050f21001698e8ce900d60014053800d19a212cc8488ce4801b0a441438cd503ba0c0403086b501b2003400787950ede21846708cdf26260a94676814319ad003e27884f519ce4b6c675400d8102339c03e8cd300fe336c054830101b23aac78185350be600341f78ce0801705f40ab400584220014668805f00ce303c008800b19b202b466981e3007201f40528795107e3cc43d7860b19da183430285f301de00b400c8021004a00ac053930b236e44f4184852b033e19f433c800f0c623af439985b9068102b6084810b0611002e0028cd1005a002c0f5813f19d5002e0168025004200640028cd100160e446708039002217cc03380ad071e029c66f80af19ba113c8db8ce901b610fc02f90d319b60fbc669810d00fa149c4348795046a20fc66b82df094502be00880af0c02181c286802d00320084012802b181e44f425140af81b2019c0028cd100160e44670931319d902b618b831d19ba336c06c90d280d70bd466c4067828a33a427a8cea802300b4252800b071e0014668803901de00b400c802b019202e4277850b0a0a0a4c6758ce719d233640f5808101b60e446708cdf00223c040af84a700ee019c634816519a900460168535094d002e005850b19d6001466884ef03d633a406d80ef0072141467380810fde057c05c801900ee11aa005cce9005a128c99580db005a12942f984a30a4e14d40028cd1007203bc60781eb09ea3c2c03e800b19a633640848308801f142c2828ceb0ade339a002c03901de00b46078103020a041c669807d015e003c0028ced06320c8c66e8cd901b20184035801119ca11d467581fd07c50046057800519da0c8c66c8011063e336c11c803926350046057800519da0c8c66c80610206334c18f8cdb04720c6466e80d9001e032403e803901de00b43e68f1b1e2e1ebc3c882bd033e13e4318801080d702bc0028ced0646336418f8cdb04720c6466e80d9064a3384064810319a6041c0828039181e17cc7d48ce509961f3c1414005815e001466e8103062e0c4c08283fa8023159c26f8ce6800b0044672800519b202bc064802d051a15342554011800a33640088c6900ba040c66980af0642338418d8cdb01b2003c05b807d007203bc05385010f2a3bfc3b781b500d611042218cd51f1a337a035c0d900d50046057800519b20c8418d8cdb19c20a1c66a844301b20cdc14c8cd6800b0364007810319a601f40568ceb0a06001463485f701b242fc9874005801e01840818cd300fa00e43c8881b0f2a3bdc05380b119ca17fc7ce8803002200141c7849b0efa14d40af815a816302bc06480a7016215347bc40b1805a052425140ada64e0364007810319a601f401c80af019200b405380b119ca17fc401838f0b4d003e05780c9016e040c6698021004a02b40f381db03ca33ac66a8ce11d4a0a1c6768c692652029c00740af8206334c016814705ee339405781e719d602c62aa84a2815f009401080a7028e032c0588cd5073602bc6768f5319ba1acc27b80cd030633841cf8cd90206334c03e817b046502c60578ced264e02c20bdc2f719ca05ec67385f30a9a4752058c10319a6076c1cf8cd9015e33b42fb839f19b201840818cd300fa00e40128021014e051c06580cd0f2a20fc05887b102f6339c0578ced01de00b40cf856709be18c4985867885ef05ec67380af19da009401080a7028e032c066818319c20e7c66c80610206334c03e8107007203bc01685ff0a024c6466a81db01621e542ac881d10d21ec441f8ceb21d20044318849b0cfe163c0cf417b815e33b40128021014e051c06580cd030633841cf8cd900c2040c669807d007203bc27e817b19ca17fc98c8cd503b602c42ac87b1206e33aa0bdc147005a128c0bd8733015e33b427e80250042029c0a380cb019a0e7c66c80610206334c03e8105007214d42a78ceb03ce15bc058883d0b3505ee0578ced09fa009401080a7028e032c066839f19b201840818cd300fa041401c80ef02f6339417b854f060e33aa17bc0af19da13f426080250042029c0a380cb019a0e7c66c810319a6041c01c80ef099a3da4675417b815e33b41cf8cd90bfe15b2057c0a7030633841cf8cd90206041c0828039181e0bdc3048631015e1ba43238feb19b60e3c11c88650f9a3c5c15e40af85ee051c33b86a90d5a303c0538103020a041c0c18ce10c12190467380250042032c0668cd3007203bc1d5817b087e11041a38cdd0676)) (q (ReplayFast.packedGroup 6 0x20c01886050c1a16cc0568f5703260a1c7a8411f80ca01cc14480a7010600c414680750c0a183425080cb023e44f4293872d0db606847ab411f823e3d5a053c289051a01d40398065014e128c00f8031019615840d78e9a8ac30a64305829d014e128c00f828900e6181430680650ac218cc7d9872b227918ce1238401227a1cac17d45618c0a0a7c14c860b053a029c251856118de475c32989f1103218ac178862d14ce37f43208deb059e18ca40cc29918de475c14f80a70946158430586050ca60a744f882f110322fac53486411bd61ac4319c6331c85206614c8c6f23ae0a7c05384a30ac2182c30286530c1a01cc14e8289003e01944f880310a4e0cec40c862905e229b412c8dfc93e32f9c5f4862917f11f260429110814f064c0c08c6f053a01cc14f8299031a0a2412280ef0a0a182c285860521c2192c2e187250e5241a405682fb048e336466b87c919b6029c66e8c0f13e1337625c8dc499b738e47308dff258639a24f8c9f10972397a4f8c4e5000e38ec4f84cd9800a355c6b98d751aba35c46c581b9000d335e69f84b91a713356392872d08c9334e0c0922e99a30b3c68a4c6f809a3cf20f4c1dd03d2376a3f4c6f70fd12fc65f88a0098db197480c4c698dd20ef629585290061076e67b83bd19f213ac6d640a79b0e360c6d08cf51b4a029c0ed8006981f04dc0ee8d8b03d636da5fdc5b90eaa1d2a5f8c9eb17c7162c5a44be188de435c26c4bdf81d6114c1ae4b9b81b614243b64b6b9ad632ca205c40b20d92d16284929a95e7021c8874a1d968a12245b345b380ca012496c41af835e16cc09a49f5827627124b6c9f5230125ae269896a929b07f44a6811b12d9280e2c58b4c93eb16244fa49e19ac600124eccbf717fa186c5f749b3a36e3cea4b7ca6b14da186c534496b8b3e15f2304c74b20661d32038c03701ae059c03845af8c1216ba4a9c3cd24dd21e643c9124929f1b8437286108aaf155c223409181223c1c787494b8a12135a440c08305e10f161e28953140a044c55648658c562cb2135c26104d600c2430c62b1421217e4ec89f8903b2074501811502262aaa40ec99f129e046c4b7481b943a16245dd48198c563f62401d0870af10576082815c8fdf146c2c7853a8fd31be43798af28fc746ec76747d98852329a3d2c02b0f491f5e20491328f131b8c3c440c38bbe030a27cc4f92179132627084c886a31b5c1a847d5831a4a22005c1f100151f463a38cfe8f9f175496545d78e2a175a3e6c509254d0f0e32a92a284330f0c10c477d80521df226fc75509bd0e7e0e1839e8f83195c7c445d3881a174a3d8c40322ed1ebe1b8924a869f1a2c1a747a580322e6a3c4c52923bd1e0e1b391f287971bf41e5477f803222023bec017239111563d292548897363c15840d388961154398408d81a6407404641ed83da1cd4829476fa17239921a8c6dd0dca0d423b3c80107291d962088ed489970f04265422388120d5411184648e871bb482e47418e12432414b909a8d77103c80046b98442170a359c6ed21611a1e7c780af10dd19fe93490da8cfb168442b46778ada3a241f946419c7a35041688e448c1318245f9866d17f11826333866b17e116be5fb8bfd0cca2fea0d2c5af09a6032c2d981a48c0f100c0d58884866f0cdc4d98cf08c0304ec1cc45ff80ae3b0409845a7880606ac8a4459b9ba2364c0b28ca285530aa42b6c321052515660fc843e847308e43b345579dba0e52265c4cb2361155611485488a9f2dac2c38ba28a930d54232453983ba0832283c6bb0d721cc2280c549190913f6089811913c113ce3ac904289bf1c3c2d584cd8d3a1d22265c75708be1174819874a8923331c2728cc4877b33dc6d443ab80ae457c2484337811626cc6c682d51b2d08de04582d11bd507967d184a2833b006c015812c808b02dc7a5403f8256048c86840038e1217cc3ad86eb008e0614024921d00ee157439180b7017203340748a43054a0a7c1ea812f22be4a940da85c3234a128c01580ef01fe03f42ea85cd0c263dd40e990871d5a103c1d18045000600fc0f28237033a120410784eb075506760ce82d505a237348258443159908de11b848105aa0b446f6423789d6139c73d41e583ca0b4478987cd1e361e143f582371eaa3c1470142379bbe12cc6ee41e59c8212cc71f403f80c200fc7268e4b1c8e38c46e184f31dfd00fe01f84b91ca100fe01f807b08d2139c04787870f063c6c3b28f131bd1000e0018e171bce38549618e0e8007079424080031c4e139c71441e585aa0b446f240038902083c6dd8dcf03ca000a022c4cb046e01146838d111a46347c19b8d1c846f345c6998d451a1a0cdc695404580c213346928d311a12344c6798d35046e01140ee83bc899b12cc68c8d0f1a8e0cdc69644cb9a9612cc6a444c79296131c08a811b12d5131e4cc8113154912ae3b1907e8937199c90b44758e1e1d3219bc0dd08860cda235c4fb205111860e9804f03a10f8e02a805103a90ef60408c6e820304048ad402388020b140d880231dd10ee607e81b28757378c2738d0e873f03f40f781b28737044c0b4920d1dad0d467d184a686831d7c802433b8dde48cc374431b8caa19641ae430797c60c1c315862517c10c1e5f1830717d50c262d181a4860f177c5f18cfc85f31964162840105f108ce095823285ef) (ReplayFast.packedGroup 6 0x4a4275ec28f0b1a3b9c33186130a163a9271fcee110e62cac38b8e3f129e18443098b8b0dc63aac2bc88649c7f37fc3af801f0d161a346c141379bfe08644778b2b0ef22cd41bb828f078e04dc43287891c7e184c7528eab0a1615e271fc68b1c820f1c38b828f08b6007c3c48ebb0b4638fc6864ebb849a15e275acc75226d23be4778ea69d5316e42e14ea78e361592752c28f0e2e253c30886130dae0792477cdff051e0f1c720841111de060488f4e85a32e3f4a72fd18f155931b66fa8ba696b30d3463646f1a5da25121b7cb910b0e2d6210cc28f0e2e0f041ab82df257e229c025821906de4bcc5af827a84330f041ab88a7257e012c1478717003e383c720821900ea35d421586f1019539463158aae9c8b18ac5514e438c562afa084c66302112cae3158b2a9bdf18ac5d34b358c562cd21b7c02b06de0ebc6f783b29c830f1c1478717003e3d1c7fa83ad129e14340a5868d019638fe2e38075114d14ee1e3828f0e2e383c00f853a86731fac19c48ef851e229c157832904a623ba71ec58117b937c639783f48a771bbc1b282911aea37c209bc51b0e2e04dc2c786e50a7537fe3158dfe9c772aa471cc587153138ce7e490a490730db42119151231914ee379871724ce184424b86630a7620e486047ef845602ba37bc58f0dee3a4441990c10bea1fba718c7550b4245c20a4c423029138a61b683b724ba425209bc58f0a360ebc1d98411026e48ea713c7170a2a1b8c3739267076e125c09b853e941316242c08a0884eb0eec13a4e178b12271a70ac5892229383e1b892749bff18b42a74dfd8b0e261a6fbc587162d37d62c38b6e8d3b1a7c34e80ca9bdf10b40ab48ef91de11123bfc6b1088909d6757826f04ea0ffc377836d003e1c5c14783b30efe21146ba8fa324cd019e1b280671bde03ec1d94df1a4ce3e8c938429184de0a426f7cd23255137b62008fc49bd30f3492c83671d76098c1378dcf0dde04044258d71007e17540908de4909704044254de78a4a35c22a4c22f0a9137961b383fd1d760f341378ebf24b2378e07e812c9bbb0f646d24dcf86ce0f34805479982c21e62119c1ab08060d9c2d9823304023cea6e1c36b1b85373620291349b8708840eb86a31ea23ebc89b477b8ef61fc26dec7f31fe136ee0f085030ce236de1048581244536b609d858f1da136a63b1822700d536963b1905e9b43123423f46958d2a1a5c06547b38d2a1ecc2828fb28737081c1cd4d97a5821d2a6c7c33d0696032a6c6c0b7064601dc1564c7783e2056a63ac0b9018e08c219fc1a3067d16d62da80ca8e231c4463a84e509c234e263ace5f09d634f2248c49118ee13842758c748e2334fc73484e71cc1133638885b509992fa63828be89b170abc15580e900ed0bb602382ed0559341e05d80c51a0d361e0ce838a9a8b329c4ffc3551a8918362d0860c8ac3349c2d689fe813f039404f4015802a1582579c01515e51f2600a87c898d3005463443bd802a0ef208fc015023d182600a860884d7005413549b3802a26ca343c0150d0d069600a81a48b8f00542e3419f802a067a080c0150201360e00a8fd09aeb00548684d71802a48da01fc015007d284e00a8a128677005419d42d7802a0b5a6b5c015203d02be00a80ae9ac700547eb4d5d802a44f26abc0151d4d351600a8f4c9a8300548e3433f802a0cfa69ac015256d34ce00a8fce9a63005481947b1802a1ec2109c0150425174e00a85d2901300544044425802a10924ffc01513fd34b600a92329a5700549154d25802a4902691c0152469347e00a91b69a3b00548de4d19802a408a68bc0152061345600a90249a2700547db4d11802a3f32687c0151ec9343600a8ea4868f00541a340cb802a032a018c0150061342620186a30682030a673c4351f1d201e42e85a119cd1a0e672876c8c8b168452391e50af90f0e34185a108c6191440386df07860fbc52343a1874228fa683c015018e3f4267fc7130997005421784ca88170f34202834904d2102a67ec5470c2513ce32e84f299f319543418cf78ea61af2205c40b056606142324cf580564822679c5d50d26194a293c4010a4d33c61628e8501b533b61e98eae99d708848524ce7802a0ffc0d58ce71fba04ac2b04ce9802a0ef4772803099cf003c1b383ff03560f8c7f288848c8b168437186dd0af2191423146d9a2321b643218842900b10d44024ce5802a3d7266fc6932541118e2d08462846708cc66f4845802a2112306d1b10daa1b7c3ab842908ea1d3c1fe860d220d04d62b28711026a495c83e4ce38d263ad2670c6590e61337e00a88431fba0b041de4cdd83de070c1184cdb802a04ac91e4cd98ebe1af266bc0fb02ad31ce9248156892312446394c6f879e1014607c763045a117a5f5c76308123c525f4c13b06c246725f3c6410461299e20190ce90330d8437f841722b2221c44492450fe6200479283968e7f09c487c4641881e197c8ae46338eaa47fa306d0f50af116ce1b3923e8ac31b9c1de855585920fe22a0c057233d149e32c82c51fca0fdc36d86e506da0804398873f0ed90fc61f886e8850f0f642aa41b98a0228fc8b141afa3de150208fc6ed235a44f2032c60b205e0192056c0ad037606e46af40ad800a06dc68740a78e561c9435e4065814e047c251850b00ca1c9435c8f5680cb01940398289014e))) (q (q (ReplayFast.packedGroup 6 0x2bd20a4c3d902662aec57f8ba32532051c50741339dde0d5c12741079aea184206cc36120b501ce20283cf084e10941148d2480970524389804b0dda007c03985cf0cae43e43e08e7901b20dc43748107086a49da06cc6ed142501ce025807304e20eec0a4871306ca0e240998fa11c521cbc74c8057025a03ec1d8801f100a10ec0ce8729087a0a2c0cd8e3301b10a2e00f91791a6633da0cdc5a108c60ef47dc857882ff1b8c2d0880308c503668c9862117e101d620786b280e701cc3538ea680e7012c0a48073052209cc1298755156a0f1c40287130dda007c0bf80d90bca179c7cf847120ee0a2c208842f08760e9c26d84cb00ea032c2d5819a85172014025814905221d541e387131b2e0e94145926c81b3012c0398149052220143538273086a0362265c2830332080c110891f099618b44f2811b1649136e08784cb8c2e0a0a0bfc1490c5a2d5206cc755078e1c4c00f90f31b2e0e942d0900309b60a2c0bf80d9218e11fc69542918eaa2ad4389801f0fb61a420cdc6b916cd01ce02581490e2620140cd829100e61d5414584351b2d0ea69968f950e910e963898d970e960a2c18c82b080e70f1c00f8e0f055e01cc6b14291878e1c4c376801f25aa17ac2f687270e5e132c14882af055601d41ae831908761d2a148c7130516365c1d483a510e20a420cdc65b19ee1a3c0cd8753078e1c4c00f8e2f22f21b94065843d262d20163538ea7100a052259bc21d02590146028805503ad084e10981d68def173484d846d23491a9e67381488d23171c24a4291878e123c943804d03320abc159828b1d3d066e21d869103350a0e31686251581052e2c58b72829318b40a4814b0096389c0258d8d050504ce14883c7003e09c409942838292052c71c413382660a0c0908d62829318b40a446858b0e2d4a0a4c3770d4e052c02586ed003e2f3c34285cf0cae43e496a8e7904a609cc0a4911b17722e34770861710e6043c0fe836d166e2eac37b860717312cde38b828f18d22e2c5cc41498d0a052c71f8e3d0c4a1a1471f804b21f2094c353814b179e26ac5e481490b123a3c30b8a1510f6043c40a814b166e16042248bdc82930f1c3b1822d029138fe02587c10cae1a9c38b828f0f663ed484d48a78b0e2e02342c14b0d0a229c71ec6251755229e312814b0b0e2dca3f6c7631d2d1a16353814b00961bb400f87170b9a0a3c8d5909b24fe49f428680cb0fda0c64453836d0d09229e14783c7075a06044534e3387760d941388fa113d538a613892c69c4f2aa46c6c3bb04e23aba639c34917d51a9e316804b02961a9c3128c729ad726742c3898c98e72eac639858906fa2852639ce3d1755284e1b68d6a8d4f1c64376801f0b9a0a3c8d5909b0bae12848898a1318e637fc32b8d8d0d4d37fe13982650061363618c91d7029e3632639c01f219239e4139803094271c64147909b094246ac00f83c7221a284c3f6827321f11b162c090808d57409c93185ec8d0b1c5c93e87ed18e64b7a33fc2010b8508662d185c28297012c3af865b003e389c36292cf06b20a5415082190cfe1a1416b824302960eb210cce270096196c3af86c505420a541ac92cf003e1c6433f8685043119fe025865b0ebe3cbc96792650cfe11c435585091bfd23e631288f89c4f012c32d85eb24ca19fc87c84710ebe4b3c79b90871bff143c5b3c57916cd37c625b84b31905052e38d814b0ac933563af835709292d9e4f5862523252cd6165831321d92cae5c3858117792ad6389843d0b5a1d3254ace151375299e2c08b2c937726ec4fd49ef97862c7a4f6c58716ed27262c488ef8b0e27ba432c8f913f91de62c489c880971894025868d8c562e7c2c38b668aa72a542c38aa48a770d3484644499c66299a0bac175156910ce1fe8423247110c63128be4875f118404e92ba83071d840c186be869f1e242bc43478ec2007c36183470436170a127c72f24f105fe1d7817f076d090e2188433019508661b683af076610c47c9417d88da468a09bcda302ca32e2084c6130c22142c9454067842604940cc404b8e2e37fc00f828f0212175c09b821907820d5c03382df0556229c0258d2b076605f49798cd5048508666ff8109051e08643448cfd1a4d08666ff8109051e175c38b845b0432093c30984a109b23ec41a7424f843237fc084828f0bae1c5c22d824f069f21942c082758c562c7a127c68b09b23ec210cc24f043237fc0848ee110f6205413a8411021909d6147894f0c26153496f42199bfe042414786130942175c38b845b09b20862127cdff02120a3c2eb86630d161a3413a8ee11d263b9c43d84110b1a205412785d70e2e116c3af84d91f62007c1b692df0d8a360c8a78df0849f0ca4127844884eb0d3c10ccfb113d905f6371855324cd053e02c91ce826f0a3c0a783c7223d04266ff8219026e09d4084862b150904266ff8779026e042413a8e511d1e21cc4198e431d7a1bcc3af828f02fa1b0c19485c304063cb20bec6f31ca237fc38b845b0cc61a3474984111c4e0db471492df24ba1f8c1fd872d208104266ff8109078e0a3c38b894f0c263a941d9850b02fa44da084cdff0ef204dc29d8e430212390209bcdff043223bc3bc8b35051e04dc75e8e3f1656198c75a8ea496573b8443988331d222cac37987171d26469c20888651c4e15e42bd8eab24ba) (ReplayFast.packedGroup 6 0x1bb438d801f04ea0bca1a3c17500e618b40258aeb155228cc027807302ea18b40258aeb1552475c864872f1692162c5008b4906c21be47758583021e2e640d591ec85e718b4143cbe3140109d68e8800f06ce0bdc0938255909615920bac175009e09c4027807302ea18b48eb90c90e5e474408685870b022d840d58367229105d6039862d021a09543168073009e012c0ba858716aa2b6c682908904a6043c8eb90c90e5e47b40d586c482eb012c586858704ea422408c898d044205d213ac04b15b50956039862d1c7108a60978004833b161c56d41758b022c342c38adb16c24224090c10f214904362c4858713e5040e3f887fd1d8501ce02791d304e2013c8e9807302064b4c12992650cb6012c086875f0d7a198c7498ee70b1a0934238917d0af2105c470410d955a34145774103809e22b43af804f25a649948e982530cb6012c35e8663020616244ee8d05139d040e32d8ee70b1a0934238857913d501ce66a804f8c5618b42a7804f003e1582027c04f00961c6c03989f10c5618b45f68bc517462bfc49b8935021a0b340818b31082e4ad41d8888282072bfc20383490ec6102c55d81031bba269a086c04b00e618ac3168bed15fe2e8c0868b31082e220c2c485810b1a283c5ea88431fba091c3c4410d80961c6c039862b0c5a2e8c02787e90aca012c316862b15fe043455d90890b12043c2c08a0f17aa087c852410d87b2007c202876318de369414392591d5e0d9c8fb8427084a0484094826321de0a541dc859f048a133c1a740738c5601cc32e804b05be05d45728def021a09d20bac62b1bea01cc31582df045219741a68587033a2c5a086d2b50cc61d7c8214073809e3a9c3158073021a05d48fd8255055737bc2c4886084ab057c4dd8bc3082e4ad474686cb1106140c43d81e1102a111418280dd0b1222cc458878c82eb012c572829102930f4c37791f9081a049c6e14073821a01cc5af83cd0f063792039c10d080a0f3c1b38eaf00e63afa086c04f0e361594315810d009e17cc02587e902661c7443a87f3029237bc7219299211228440878581044242945ec4149829208841a3871d10e63a44844810f214a2cac5ad827524422e4a0a4c1490e3a21ec40a88730ffa3a4443a87f31a0a42240ba929904ea06fc8b0417586c2281c4dc88b313c6095495a91611d9a1dcc761850301ba165484c410d809e1c6c086856482670814572410d8c56012c02787e902661044514810d0293385c722410d80960dc41b082ab1dd637bc08d886080e7007c1e7836720d6496402a81211aea0ffc6e68b5f108a01cc1cf8529093a133c6d0404f809e18b4315810d174616242c08a0f0b622f52086ca41009f0524377810d0802007c0ba82f304d218ac3168bed0cba013a179c62b02920434166804b0e3618b417989f115fe24dc49a8e8d10e63a446e78b31256a3b341d8c671027d0bce0ba81490dde0434200801f05e5013e1a682fb008e0ab41448367001e013c08080ab03350bce32e836704d20d34179800f05f60b04027804710960ab430186c2874b007c6f4413f9d1a21ec40a92b50a0645843b981e1027d036637c80d887133b5c88b816122c10df66fb8b1e8453012c102c58715a9067695a866303371d7c35f410d821a37bc3158589045104360ba81490a6a012c38d801f0c5637a41028411033604344f8862d166224dc49a8ba306fa269a086c04b033614d40868917122a265c5d08275256a458444186710cde07841049173244504360ce92b51d1a198c43d8815021906760ce8bc286fb4ad48b08dbb11050816025862b003e37a41be8dc1048e175c15a90f70e2a14d41d28389122e24544cb82751d1a105c95a916110ea220c33186710cde081410488550c22488c2e2856b0c750e9600f8b2f134a4ad48b082070cc6283430881a7007e348c007438980960df46e08247056a1c5429a8389082e4ad474691611106198c338866f10ea21ec2c3858103c2184442a88150b8a111431d80dd010223fc911438987fe16244f185810b662cb21bec3ff15ca16242c089d50b662bd2145c0b7051a3b2a0bac149003e0f4c37783671d5e4964131826f024235d44254149829205d46f742298b0228441be8bd882eb18ac6fa4149829217cc145862b1dc221ec40a84111d26220c2818535045205d47228a9711b2235c5428671088e07846db428b8c5a18ac1458347a3223912145c04b0c563b8443987fd0822220c2c68e930cc6066c8e5827d0c2612848b58fb1068e484a0bac41100960a2c72288830b1216042c68175138d0a2e145819a85570f64025835714520dc46828ee104a621cc8e682aa86e32b94148c58913a905260a485350be6012c3158ee1052221cc74882291c8a25a454b8a7911b2235c54292b522c236ec766422980961bcc0cd83611dd608a41459161082e05848244291809618ac31686f305222aec57f8ba301b2269a148c357052239146d48e168523012c0cd836106ae1bcc7758da9129105260af85350be6012c315862d1dc221d4439887b0fe63a4440a814903360a2c7228a9711b2235c542916122b23b343b981e10b0219bc33880dd24450a2e77088730ffa3a4443a87f30a6a0d84682837b0452456476691171d8607ac92a87a3211d08a677088750fe62c7c94c89e3033b0df4533419b95ca16244ea837d0b02)) (q (ReplayFast.packedGroup 6 0xa541d940ab880a0f341d28da50ec6119411782c110ba0264154826304de0f441c3810101550f4604c83cd074a0aa4202876308ca08bc1608da50dce02ae0558eca874b0d5c160d2b304e202642ae83a5060d0aa642e906b0dc21b9c202838d0ec611941548ef90582156a1e7ca690c5229b21c1c5a90b850b0637782b300aa0e0c13182c10c0a0ac2154c40505510e1638a85d50a961852160d13b1bce00c2093d305260e35e204cc405024e0f3404c83d707090af697983ce81330f34093809917d60a8c87e856482bb080468341278132049c1e882bd255a057215ecbeb044e10141c682c124d5057604c812b0246049c24683d1028e2fac18b904f044e1d740ae84050dde12d41c182bd03a607e439882eb0cc23394830906f0dbe0fbc10585491a1e345c268847e896b0f44757412781321d8c093856484bf00f416a8f550f16097a0aec9530131049e10f812702b9102e92e83ac84173aac4e44129896a328a055c3571b9a098c37783670ada02ac3614099880a1bbc1e68099025241ac1c686e10dca01240c68b368253026409489c70ac904a6205809981320f341598263013204a41e684050e52159204cc3cd025210141a1809925520f1c1058293055d082e90e8564813304a42b2826f079a04a420290610dc20e1c09680fd0132114c87b4199833217dc2fc8e66833338742fa8e24813304a41e6840520c21b841c3826f025a03f490e802d094e09c424680990332110486684bd04150dae859856482530f34757836b080a1bbc0948761200904a61e6840502523692394c75d216648744dd412984e2158c1aa8129080a31bc246885d0e520c1c0ba849d084927264978652896b387425a8e208073182c74e80390bb60912305c64d0c9e022467243cf830a0e321b4c60b125d05761e7840502ba117a154d06b06d20aa2067c0cf01ae342a4e3c3cd080a0e1683086e10a9203041c243d7879e1014830818d0dc20f5a205c3cf080a0a8c6d2436b809e102a0ccc40506d60d944d2415d870e05740cc49bb856215b422e42a9855211724d5c297234925364a684bf097232d22a4c7630a91082e69c90c51baa082c6e2476f8ede26ac8618cb89373400c4978856881726e43b1840b1bc926e62b1896c935742d42568cb4934b0e141c380551d41263605c84a892d3015c249802d0259253665c84bd1cc1250e38483d50e4525068cc89b6926f3444230493584a60b72470caa711c10c8e191874a923f09c467649158dda197c7ea4913a3222a8a20ac587144104f620a813d072d23fe05980bd06b923e600b8029091d23be2d091548d1b1a344ba45d38ba61bc2458c58912ad13f64a084fd12f522b60ac8c8690cb1b7c87941fd929a07f44ce48618cbe1bb47b045b7887628122dac5b70b69217e2c3898a909712242994841862a0a4a346c58712e5174e2c385891285166642085810b310fee2c3896284f309c432d82790ba50e8e1d183fa83432c6c2c38b12820b05640ad8105034106b6828868c804b00940d644db9226136a0a4cd29029109d63708274906f100467847a5862e2f7a3b4c0b910950e9e01687a482bb0e9c0ae428181f21da2052c061014908de0308280841f1c1441b41a58a4606920f3c329046d073606e820e800f079c00340e381c60732425c0bf1aad21163af910290071004401436b948605641b58fe8900b081c83a480392a2455a13ac6e704ea291a3f4cd1103a11e8e244848713011e2679985231ae11e0e09d90a71da91ca61e98d2d0e511de60d590a5240a00ac07f914884a30a2412847539f024022338c70f0ce1181e08786068cbb161432e47299a6a00ac42246f3833a2baa362cbed0c3a2fd2353c1ab1e751a362d084df0eaa455434f8d8285d304ec88b42c180a20af61749014825309bc09482bc84a30b0412846718d3e1842337c9eb0cba162c2c28b408cbb27ac42f410d821a0a1a30bc9a912ee105c4be46038c0626ec31382868c0704343138e14835b100401680191a82347415f81ad01951796126857c8b670f7c22545b196b645fa2b5c61d047f2724432418386ae0acc158823f06460c840c1455995be161c577454f8b46171a267c29b0d8510f6267826f04c610f226dc4031a3e48fa267c40d1f420e340958d2c8997336c1c5443d881a336c6968386887716245014435a2fa16242c389de83db140c0f6442f86ce0ffc757842f0ab23afa217c36707fe3abc7e083f2878f0da46c3414b82960ec6568858b13a5052e2c4858713a1013e027814b0c5a18945b985871755052e0a5801f07620f1c32d82710ba638bc3728278878f013c312868c8763189402788f911de27f21a7c65d1fde0d3497842838cba45ba0a5c6250c56013c0a58ab925de0a0c552865b1fde1de20a5c6250c5a013c025834f160a2eac37c8361029616047758bdd021e046485282211355052e316862502950d3e312862b009e012c3af834f08061d0c5cf8afd0df20d847758581021e04645e98ceb13450d3e1a78625009e21921a7c625009e012c1d8834e8773121450e43b186c21be4775811b11dd05fe36e817e873f161c56b414b829628521a7c58913ad0d1e1a389f30b06282a1a3c58b0b0a2d8213ac5a104e90bce5a385c284eb0fb48794175993e332a039d247197212dc732404f809e02c4027817500e617341a391f504e2) (ReplayFast.packedGroup 6 0xc5474f4459936a16244a04455843e11921d7c22708120eba21ec8a7177108ce1b683fd0846404c1238232885b063435443098fda100c0d586471ec2150400a83091365102e37684aa87ff197c376883087ab003c74243d38ec61cc21c3c6550a910bde0f58454849333d412442f38d361a640654263832a4a020e4c7c1009d05260a482ac807f3e9c3a74035906a14fa007c00f007e00d4903803f807e003c1b3900b1d5e098c17b82f305ee003c01f81c9111902ce059807685ef0e1c00782f7006b0f1c01a4387801e0e1a1e3c70d0e510d961b28b7e877714243a443879d8a0bda007c367078e0eec1c3800f0dde148c0bf9168878f0f541e98564864742848564293852615b4191438d83e61d321c3c3d5007e22321c0c64d0c9e176c26b42f7807e25b213ccc791ab6324c0b18d8484e30584644403f807e09c4137d0f9009d09a64f08d6084ab21c4735403f809600fa119c40b07e900fe01f800f042333e402741c990ba191c21e4135a3261604108403f8096003c027885d007e3abc131826f026a1d8201fc3bb009e1c6c37783ff0682003c01f88070ec104d62d0917519d100fe007875507a619bc2d08ce30269003e1b3885d001e072413c800f039200fc377803507aa34241c641c9807e013c01a83d512d9048e32a8cd8807f003c1ff86ef0681003e091803f04e2003c1b383ff006a0f5404c842d009e08cc59e8bfd16160f4c4d88bf90d4216bc5f991590b96221c42a81c923ba09a20e4d159111e20544438855082e2fe45368637248a0ad4222820707f20b3c1688a1b0392346a091c12308fd08ce12a842d009e00d41ea81230466188c5fb4233885a0264027803507aa095442e8233013200d41ea842d070209540918623009e2c1c22c8a6b082e42a2091c03f04e2003c09182f706ce217401a83d307aa1bbc8eb848f1bce159212ac255085a013c01a83d5103509561c0803f04e2003c1b383ff085a00d41e983d508fe095402b804f1bc60fd41fc8411056a0e1c8928887111e215440a91c5161226bc4028a1884ab00d423f836707fe00fc13883d3078e19dc01a83d307fe00fc13883c7001e0d9c21680990dde47d474c86e30dba197c81f8de3009209521c3c04f070d11fe01f8271001e00d41e9928d23ad0e0604c8035085a013c1ea8380885b1cfc01f426984d2003c1b383ff0132200c1fc80b7067a0bc40e48f58880b2eb42c38b74877326442c389a0871b013c1c5cba50b0e2db2119c2331119095615691b504aa0fca1c2c3f3070a10fa0edc1270922058c0ed438587e607e41fc4381964e161c58c428996ae161c5c742559c023e9a01fc03507aa00fc183420b86a2082a095c0c9052500fe01a83d307aa04ac152829f05120954007804900ee02cc93f803f237e159212ac40d008e09540eb838b20aa085c1128695129d0a2601a812b054a0f541e9829f07ae003c12ac381077104ae1448269001e00d4216828904d20f54095838107a61bbc42e803f04a20952144c42d05120e14027803507aa0d9c00782630b4e030c1c64385851210b4091812b006a0e041e983d50dde013c2b280c30f120e32144c385006a0f5421683d30aca04ac37785d507021c54374852510ba10141448d5c885f105c5f74337866e058c635442d806a0f544b6842d009e0e1601a83d307aa1bbc1b3800f052e0e12216c0350702013c2ea83d507a61bbc4b481750a961592202c38107a60f541dcc6ef070b0e142b243a5925e1af2145c42b085a18941dc4149809a45e403b41018bba040201ac3ff0069040667283a5010e182a01ac0990dde101401a8341108a10bc1b38eaf068a02dc131814902020a2a1e6c4bd097e39ca179c5a711190af64aa858712ad00d636283671d5e09c48058035215e0c1a01ac36724b2101480683cd0132461c42e843d0c8e11fc17987670eb60af401a863d02ba3aa223fc40524b2048c757826f10ba339421e86470d8a0d9c806809904e2402c20883f3058e0bcc3b3875b22ba0af4321848d08fd1e2e80185c288ff1c8c22586df06ba263423f476786ce1d9c20242f39d5e1b14138855d060d0af608082bd05e51ca63ad87228d8b1014362872906ce1d9e8068564806b06d41fa81c900691d8684286270b6100d66598dd31b3600d469b47298eb6250a362c4050dde21741b38eaf24b210f413781231bcd191e0d5852909aa15fa31ec0c922c9156e2ad914117510e963508ce50c8e18f405e83a48d533d440c981d68c0b0c641ae45f58dfe1ce43b388888ab72ee48978bb4885b18943158b9e880b101492c891f031a12344a6442b885610b45d245498d023362268c967176d12d61598841055d116602785af17ee2ce48ac8b06885b12142448b6c8857121c2448b4a880b02641b38eaf04de10149308eaf04de496409691750cdd0ece1d989d8880b0d9c92c8de31e750a2e158828b0ced0f5e027896c87a3031405a835c879b495c76983f487671b14310862717c90e962ed860b048a1aa21c6d22917ad0e1e5ba858b142d0d962458bb68583116495d42a99db62eda055c98f0b0e267a04cc0ab013210141e685490abe0406060807700920e32055c099079a04040558147085610b482784050a92032c2d28ef4845f2dac6cd410181560f3408084050ec6108c22e410181560f3404c855f0e320d949548405134a))))) (q (q (q (ReplayFast.packedGroup 6 0x3d5c6514055825e04b402a8eae81f712ec65140d181a203ec70d805709ee123a081cca3097e3882068c0fb1c360bfc06840ff81aa388207dc2ff0faa259c65140f781f601240b9895881df0d840818ed681a306343a940079c42001c0af8047011f12fc651400782be311425c8e1b01de364c00380bb018e055c65181631ace015c047846d1f6a124c75984a50a86173419d821d24c5023e690808f1ba2001c0f78db903ea388c0ab80ef1b26328c0b18d6701ee07cc70c81b70176034402f80d500f6057c62280ff02e206d40e582151dfe141c1e891471c2105c687b812e82af023c6e884b91ec6386a07fce2503321abc0f640078972386c0db80ef02e2364c690808f1ba2057c17f8c450ea6328c0b18d6700ae03fc0ab823119ba06d40e585bd1b72388c07b80071c3e11bc68e4157988a0bfc0af808f1ba212e470d81b701de05c46c987531946058c6b380ff028e263207fc31708a610fc007823119ba100c9318f61005603fc18d815707f105c66c9815f05fe311494a800f02e21c4c3d7875324c6250c6514171875a364c0af82ff011e374422982310806311400783170ea61704651873102c60c6c6b38cdd24c63e0c015815785c646d2077c4b91c36055c077812882af023c7b18dd081df023c6e8859b02e2359c690815f24ba36e40dd81f102ae03bc25c8e1b1f5a3aac71180071c3d166e2a6881689ef11b409442b181f6498a0dbc4b91c36023c6e88f630561034627b84f51c4a34c4711408f85fe166c651808f1b2605843ea8d66811f057c047859b19460bfc7f187531c3a12bc70d408f8b36328c0af871705fe489479a8e231ace0bfc3a98e1b008636e40db80471a4203440478e1f1c3625a44c7ceab12b925a62a6895d895e38723a9c04d1b160a8c76547178b36328c0af80fb001e4a922cdc20302be01b40b3859b1ace03ec4ae87530a9a3e6c0ab8717018e3ce44b4498d801e04ba3a9c06d0406059c6b3859b01f6057c3a9495d86da25724b4ce1b12cf12ec710495d80da080c0b38d670b3603ec0af8f9b0ea5256600781309287058c6b347718d6a388217fce210172311441c84bf0972328c70d80e901c2039c2368fb52212384c6908dd1094a14d42a685431c461ad40f08d9300be1dc4181830505fe38647128e1107d63ea23b8ce2109ea01ec0668771244613942b38e9b1c3d20e67108817896638723c4cff91c3d1e0e0bb8cd68ea741c400792628e7f094c87c47198e06105c33591a888bb06ac162845c8cf7184430a850d2195139e1998eec88d71c2438a856488d314542bf8b6288bf34645798bfa88bb149c42143d98dda1cfa1a1c3c1201d0cde7bf869485831c0c37d8b0e811f11a4273846b102e023a134c7831579087e19b81ff8f1209a2039c073096e12cc64d40739bc212fc64c40678692019c204842c80cf019c1ec807280cf411410f83d908120d241aa83430a1627fc10081fb03fe117c033809d058111363b1844d0b85108628785c2833f0ff421183c1033e051c607836b0e323ec441c431196ea2dfc5d88b82833f1d8c80983fd06da418c67f84330f9a190c1e082c7084618c422f845d06aa067c1e08423071e41fc62f8c5d18b6315435783110a06108439a867a8d43080468c46498eae089c8e045758dfe0e547c08ede8a9f173438489aa89c709b413744958d6e138c31a43bd84a609ba1cec6ff0ea60e52059c01701650ae61ce83de848309dc133803083af022432d875f092a1af47978509210e42dc2f582b900b2075c2ba86a1226d075e2a7857b04ca0ef2043c1d703a603f4952405184821d7c2018743128601441128217166a1d7c04386550682192416b8fc692a73c9c35e494f87c6250a324c6550c921af24a1c241001e09ea48fc259123d24be12c8f86923f003c53f48a796de2b5420b8b16910307cc0fa916290ef1a9c2dc43cd879a330425c8cbc90e3325c25f8dde90bb12fc2598cbe908325644aa84c512b920de18b87aa9063357c64d81631b11206e25484a701723d3a403cd3b18e212c469c406380ba018c65b4749a00624bc3a444d789ae37e2402c02b003209ea401c1fd078a19ac26340ad815a36d40568d031ab11f663ad83e68e7f195c3f6435186a240b42f44039a4be00e238bc7170e7d1f5e32a82d70d791e2600289e105aa35a2119c8770e3208ca3c1cac70c362b0a3b3c48d02e91d8634a86108e7f3ff407d92528e1b44fc54b46c58912121c58846a9810e2202350c0eb0f911a660688f768d2f069c1fc454980d21522349c4a30a163bd21ddc19f0775115620483d908a900560d58fdd08c20052327c375240918762148da88c0716045754385858a4a8434b83848bb7189c30e810d009e0e1c11f42d98caa0b622b5c6030ad6176a319c589114915ae02783870ad5182e4c38485132d180e1378a948bb709bc30145d986aa0d0c3ec80ca8b4f2a8c76b8ae4886318ac218454b8eaa4a12128c5d904a10bbe38287828503017c1404213a0aa084a033c01700cd0bb617782ec83db0c440f640a580820292128c37304a10576393815c8a93419c6744415882a287a212c6930c650cfe32c908d05f21f5c0418097067e10945cd86e519ca069c7f2433f858a20dc64e8ded0a120cfa292ca4b0b0e296a26bcca1096237ea255c305228912462308d1e88ff199c5b84315855e) (q (ReplayFast.packedGroup 6 0x4bf432a83e882071c2432b87b30205043638486f70bd9026e3768eb6807f0d8473f8ed6802335f40088d548043026c01085a10eaa00fc67183d6813706b401f4021a5ee00fc26f90510aba1c3c3759281013609d40f288ef0d3e043406580e71a2616843aa84750312158c67182e103723b14007817f0c8a1ba430a83ef0aee0a5c1788219127a00140fa848109ca008464142e3811e07fa10cc21f0ba506260759280821b1d544408218807f00fc940408f929218a4086403fa0a216843aa803f031208940e18a470afa1b7c04783bb0135062601f800f031204ba170c563131908ae4af8a270232296201fce3120a2168401f822b05c244e42ae867d22c626e405780e70ecd0b8611582e105c607cc007860d0456414434783251a661fbc68a80e70b650b8600783c30b420b8423142e3801e08ac1e185a121e60b8636f8eba845700fc11585a122c60c1a131c81d0bb62522115c03f04c60b8405b822b01ce0b8c2ae89b90ecd0b8e306800f0b650b860f9803f0c1a41442d082e105c602ba170c1f3007e10dc43785a108c61b7c2bc91d5148e183482880cb05c20cea131c60d20a21684075826303e6345418b886f08c61b7c3a2857904624754170431783e618342d082e38a12143488c823105c3064c3b3426381d616843aa90f30e9e1b7c18c85790a120b8a01fc60d0b421d540eb826301d62454302803e84c7075c376860d0b421d541318fb10afa15e436f86e70a521d34047846307520fbc0d583e51ee21cc43528c75032a064c3b791d10bce19dc15742638b421d54170874f062e064c21b826308950cee0d58c74862f18342d082e110ae003c1ef87550e9e118c36f8a4707de435c027886f23aa06ac63a881d17c20bfe6b98d6f095a35b2170c1d70a120b8435285cf0c7e41da17ec4fd137d0b8e82885a10f9202bc4328a4685c3142482880b70d0e023c36f8a470c1a1a6c8ea80c5235e06ac118826303261dba160c2f30d0506de0db8a3085631d5c84f41ed880645720ebc1ed0cb611c40eb85790b3e168c93d875f0d2109de2f885e90ba237fa134c4c70932251a133c161191508a64b2897b13420bd44ba42158b0e26520facd7f097e32020f8d25b0bd507b6932866e83b31bec3808bd08397109c84e417782ee0ac20ddc7310db60fca0dbc91f160106c62d685d8820b290c90081048333003c53e417d8d2a4a820b9c00f14ed05c640e8228828312e463e412d822a044c53a4129808e021a08ec85d1cee12dc66040db8b9e036c13382770362135401841038b9a17a47da874081ff0fec4b240fb805e007413d40f3a37209a206fd29319750166384907921921c8c3a080591e79035620b91a881a3495c64292010af5026e688808f8b42118c19290f280bb1bd41604043816e0c647a140079c42023c0218dd101e603446b3800703263d8c0238d210e22003c06a896302362602021c0d11ace001c17f804303c2388407f80df1a4204b470d809b036a08343df87a100ba3874094810280bb38840968e1b00ba03cc70f846d01f5017607f8d21023a017c02e8d9302e6328a08ec0431c42037c0798e1f09f6078404080d11ace001c08e81bf0f1904760968e1b0282364c09481711c4a0c1408e8e12825303fc690812902e70604023417188da15348d141418086388406f81e101a2359c00381711c26047471281410f421efc737414181a2359c078812d1c36010c0038140823b03fc690812d1c36014c185811c82e303446b380f1025a386c0218e2101be03cc70f84fb03c2020400384ab1c4a1dc428988250f42050694790e50a6a05f470e412d89723882021ce23008620e208ec2e11c2103fe06880ff1acd010e2a3804281ff06f406a40f39c4204b470d80f3023a151c0b940f381fe374471080df01a2359c0038e2303c239bc3dd8141025a03cc70d40ff9c4204b470d84bb1946064c07f4141825a386c3ce84ad1c3a151c0a08e2281ff03fc0238d2081ff04b470d895d01fe04742a68d930a8e388c2828535025a386c0688d6701aa06ec6dc8e2109d613d40b8411d825a263c70d40f3895a3aac70e408d85aa0c14358808c81ab388406a80d11ace00ec003811d194603cc70f887f205503ce09680f2823b03cc71080d11ace001c17f804d1ec61d4c6e881811b261e240ee84e5212503ce71080d11ace00ec0038e1b09763dac65187870f3603cc298811c81e703446b380f101e6364c6dc8fe302e712b470e414181a2359c00385350a9a05046c9412d82e611bc096812882e74b6c7118eab1d36159c710853501a2359c00384f50a9a0bdc6c9417180f603446b3800705fe03c40f58f0124aa0bf43cf87c90f0a3ffc6e841578eb24192081cd9301e24392021c04308da040c096c04d091d03ee272848f00a63482021ce211c36010c07d81d9018e386c71080d11ace001c17f8eab0946387c00e808109e2138475180771ba2060406f90931b26348402f8f57036a14e43c6854b0f7a1f1441088270992144c31886690d5a49f471240439c36388402185c10976328c0c9856520ca206a021ce1b01a2359c2988e211ba2037c0688d671c36010c003812d1c46078425d8ca31d56387c27090931a42011c0c08d930f3206d47ab412d9c363884285812d1b2603ec0c08f78825b38846e880df01a2359c70d80430f3206d40de8d210976) (ReplayFast.packedGroup 6 0x1fcc0d688d11d16238a03fc07d0df2238a03cc07902260204220807f08ba134203fc5810fe601f40e08e8b0096239203dc58100f2044c040844100fa15ac2c3845d11f501e63ef800f00f6003c089825300f22304468825921f2245a03cc25300fa09bc2c3807880f70b743f9807d11763a2c02588bc8047008c47b802300f616040898081088223ec2c4845d114901ee03c82c300f61604129800f0fe609cc46788fb0b120dfc30388a480f701e43ef808100f601fc460891903ae247203cc9010fbe01ec03f88bf220a003c46740238136161c3f987df022601f403c891704de094c16e88c1001e2344745802311c5026e4398e910fbe020403e807b00fe161c08f85db11c6026c8ac87330cc60514460910509e105160898081088219641628ded08ba0e0208fc58710f620540898081088201e403d807f06da11c42c588ab08ba191c20181ab089223041fc810f22860b2466d88d08137248c01084708103026c03e871d00fa012c03e86f9010223942c188de810301f40d681bb010223a437c809b0e39020603e826100fa06b4315809b00f205142918715033e02c413785cd04e6047c2eb829700fa020403d804f0c8e13540508d3c833f067c03e414580fa18ac04d81451d1e24920a2c14507fa01f437683d30cae013a130c621120506ee0dd8433028906ee04d814500fa18ac66a819f9d1a239a04dc1450136067c0dd862b00f906ee48b85871201067e007887510aa1fcc0cf8cd500fa236c13088e8833f067c21988db12760b0c129808100fe459c1bc409b90ea051403e81ad0c560b6c1a983a701361d5c16688c7080e24cc21482c503750e9e43a82db06a601f431588731d220e9c473893312721be4162840b082210da205c739224a198c96e8902874f01f427182da86a7101c03e862b10aa020403f8639238a0d4c4818663081624e43b186b285b701f4315887510aa020403f82db0c7247141a989030cc60e9c2058938874f01f4137825310aa0d4c331807f238a240c0408639074e2324205c7570e1e43fa1d3c7df05bb01ec03f82dc85b701f431582db118a231c20542db874e003c16d43a780fa18ac43a87df00f601fc16e8253074e118c3ef807f00f60b74129807d0c561fcc2b5826f0812239c76b81ab021e089c0e8446380fa09bc49643a780fa160c137890085b701f431588750fbe01ec03f88d9126a0b0e137807c838323442c088d4835b012c03e414591da161c4784113809e01f60d6807d09c2051203ec07d09ca0e9c25588c080fb118c0a2807d0b12158c44c407d85b60514231807d00f601fc10381130586450c0e087b706b6415c27a89e903ae239a27ac7d911d10b6e00781450b1223420a2c3a7028a22843ec8462828b0e9c007889f035a228c272889d00f601fc0a282db1eb63a2a16dc333116e09640eb88b2828b0e9c272889d001e227c1b088ab08c6020403d807f028a094c12c88b321f222d416d87e10fba0d6c429921f0c7622442e285cb07ba17ac481872720c9139627283a709ea22bc2c088aa89eb16142c588fa870318f41c044e58042139427a858b121513d627283a7004222e2278c00f11a11396272865908c613ae200915c89cb0e9c27284eb09e2118c1d3808100fe18e442d88590f72222c8c184f50b161f6445044f588c60e9c03e807b114a158c44a800f040e440408981c089e322d42c5890489d7100423186eb09d6211448344eb88c60e9c800858b116d13961d381ad114613862c588ec874f0e9c48483a70b0e2482256c3330e310b0e03d807f095905f632f907882033f94162837507ee10e41604039812a025c22e81a3034e0b14846817d0586040401c43a789c20e9a264c0211e210e9e0d6800f074d11c62c18910874f100c8ae91010ac60e9c10185bd08e2161c7f3807b00fe23b445f8907095b246491690e288e345743ad88f70b06244401081ab0db2446442185e50cc245ac3e682e71a010e9e8808471118223dc2c18911035612b490289170cae0e9a238d10100f601fc2c38581117e225423881190cae450c48041ad88c606b426484e11182161c45f44e18c821aec27089170c522472270c587120218a448344c9899213462c386328957162444e41ad895606b4264c8ab0b1623da0d6c0990956157448788d1010201fc11388f70b06244401089230dfa12b448b83d903ae246c48e81ad225912b603d807f0242450a255c0992202158c2558587112912ae2c482cd00f601fc08c91430b02161c45280990ac62404113840907b211c63bc88fa88df045407f44639242161c4844437a42a1b6c7e143fb825e0fa613183bc81c3061403b80e103a50c8e191883087cb38ac25e8ca4858700bc32c85dd05860f0a1efc0311a3e4b5a1ebcb450c250f0e326894b0ca10ef66108730825b258409689d3023226f2095c4a7095200bc09543bb9a2a18221d6c2a10d850ea60078e3a871b134497092e28677189c20243258eaa16b41c6854a86330c6441b405581fa070c02a4271864612fc25c827118f90a0e3ac8282862f0d844368ed685c3103c6704275801e0f7a130c3bd1d1509462e6810c84674164497417f8d0205fa10cc631009d07d60cf823283b31bd40ec41e383c64af209ec26104a104062ea810081b71c1409e402386da036c01141ad88220f6c0a341898b9641320bfc7090eb2))) (q (q (ReplayFast.packedGroup 6 0xa8c07d8b65129902f605e80f70abe1bac07480aa81ef1bac52c8bbb1e7e2bb2074c6ed0e5a1c9439586ef023212241de83ab18ad02f637586ef23d1010e05e805111fe0f44021835d01d202ec07584aa80871b5c36a8042817b02ec0288725017a4b9c07b81f30cfd03de19e8d8f099a10fa05ec0bd017603ae2af8f08817b0cf41a580510e4a02f423a801f0b6902f602880bb06960cf405e8c5501ee054407581538dda1bac2178b3282a31bac5938417177503ae37680ea81ef1b6c07b40eb891a122462b40bd8db602f407580f79f86013a075c6eb0db61cb45858aed161e0e14584866718be16048a58fb115f502f639286eb01a211d447585b4817702f40a980c70176014436d8725051e4b7c68a867e817b014436b86d501d602f4021c0c9008503ae02886d70daa1b6c39686ef01ee03ac14791d90462401c065814d8942185207bc7250b86014414786d70daa3d02028c051014f1bb4375830680a3007c07b80510b8e1da405390ea80a303dc02880e909da1c9437582a70a9a316400385f9080a1f5c02740f7818a014407484ed0dda1cb439286eb0e561bbc15381a504c6053407b815102aa0fa2131c7250e5616a48758793003a254a0d2c6d50db64942028c3570abe13b43758051003e101405581a504a60abc7848263180209d41db85c7014f143405343b78daa1b6c0638153076e309c68a8165185d09d625b8c4884c70d5c2af84ed0dd6014400f84050156069412982af1e1217e42fb826302a6171c13a854d097e319213acc090a1a3032131c6eb00a210142fb85f909da157c1ab8359003e02ac0d28253055e3c2436a86db076e098c6338d0d21d5098e392872b0d7a13b436d86d506ae157c3758051003e101405581a504a60abc78483b706b2143412141a5869a1b5436d81a51e120a845ff8c330bf217dc61e8c410a1a171c0a98c25076e05940f98c2c834b1bb439687250e561bbc1578c05000e20142fc902718b24c041de405189da157c1ab8359068a1bac1a686ed0dae1cb4392872b0dde007c025804f04ea0abc07d8805204e0ef41318051034a0f0a06ac6ed0dd62ccc58080d517dd13c625f8c6289db0a74272c29b0957301425f8c5a82ab1cb40aa9257018e1fa2212c41706c20dec3f9880f088e16241f1c4170ffe203c4438ec31daa036c2228ecd22b20c3c06e8593074d0e364408be6858304ec13dd1831f02445a139d0d505dd08466f884aa828b09cc137411f87c609ea080c3730aa9020e2018083012a025c08081a703460b02068c4e501a208443aa804f19be01d449540d1842213940688021009e18b4315814517a9034602784e5028a1604025804f042206b400780d109da2b945288ba315460ccc38d8211071a1f3c212827d0822047a276c211004229520a2c6ed0cae0512270d1270b850a4e01085b084930924149407f9bd601fc6688d2e835b139427081ad04dd1396010866e89c71d34287874a89c3008422ac62b0b6101ae113875700d616ac2e1406780ce1152035cd4500d5134607f89c1022a2a32267c635152d12ae6be8471897e31fa231c1f31541117e0af926311590bbe8ac8ecd0a06105c1b088150ff6092c22284471d163b0c06e81e105dd11264938bbf00422f2c766841720ea4564281844501ba0784182837e88831a145c44427a2ba25b20bfc0d1084e1f6459340d181a22c940bf8623164105fe0bf8437964e109e068862d164905fe0688b2502fe18a458f417f884e1d6c2ae817e884f034459280b1146a2b3c0078a8306c217cc591842716521bfc333855d1636158c4bd813b086e1cdc926888711121b3428e851f0fe6215440092c51d160e6412b8238886f109c594855d16361d6c2c6858f163a016421a872f1fba06ac68384338dce3cea0bfc10320c903460eb8b1f01a2187c59040d181a22c9c1c3804e81a305fc00785630aba2c8c4f4897b16362b3c09d8a8306c21bac0eb8b1f162212343628583163a03447fb8259146a1a8c09784fd1aa5109e0108c9488170a7c12844078e0a04ec3fe88331daa47bc29e43d386c23b5c5f487f10b1a1ff43b290f284cf0c8c03984bf0966099c63f402380422232009c023002504fe011813e874f008c3c64381804613b2006c0230019029601180a486ff008c911428180460a0211bc023046d0de60118efc86a7008c8f542ef804642fa16ec02321150b6e0118f0085a3008c3cb42c380461e42130c0230f29079e01188688397008c3f341bb8b56117a0a1c36106663ac47dd8142821315740dd81cb021226e438381bb0bbe072c77182a70ecd04260ab829b0d12349c67e81088397187c0f3800f156e06ec0e581e713d22bda0f3c1e70375072e0dd83610396079e34486c2839706ec6d981e717b6298c12c81cb1fed07e60fc81fb22c504263838d270d1204220f3c2830375072e2438b5c83831c1c7718d270d12133c08441af90661ff4382813b035e0bba0ddc629210906b61fe84290c91067e2de92048287050c743414588063d8208fcf8b2395044e7de881081371514900408181020b4c16a8c4c810330d41688c3680ff37ac0f382d31be501f6368923a80f7102421381a3039607440e9903b193901e607e9262804701f4025802311be161c4714023804621d4746807c8047003c03e804b00f2094c03d802300fa01fc38e407980f2) (ReplayFast.packedGroup 6 0xa4206acee119dd02ee38d80bb0ec6157c03384e08177027c2b582531a0a18ac1b840a58b0201d204fc099013e18ac3168aba813f001404c862b009e19543f684dc80eb027c03a8b14813f027c0748563042a029204fc09f01d20f6c63980a50eba088c1d78409044e03ac0d3814707de158c2ae8105013204a4643845f22be480c81393090d26201c2428e3709ae0b4c52740a581d202643ae809f081203ac113855d0ac62b4c5488b41169e26141b08705027628f43ff83970822484203ac00f12e201d42b180e880eb05240a880eb017603a403a86ad03ae03544948b93023210940a6407581d623840a980e90292054403a80bb082e055408c921f01de1fcc030880f0aba1094222833301490556074875b17262e648328333225215740818b9682a703ac03a80bb02a62e645ca84ad15c5054e07588e101d2052408c81510176487c07787f10fe60184748880f0aba10948ac84490cd602920a8c15101d21d6c03a8259017605244168b9909ce0f9c5714151800a342404f410986c2105c3fa4075817601d40758a2d1186052408480e880eb01d407580050b6203a43ad809f05c2103c800815102a618a457c4153a10a02ec0a48b850582211a0a8c55d01d105362ae8bbc80eb03a404f875b00ea03a40a480eb0176230c5168109949e0464212855d14b902ee074809f173a1d440758109029a02ec03a8a2c817705440a680e902922e74084809f06c21904527921f0a2e02ea0a8c14d021203a404f855d0c8229720a6c0e90212075c8418149173a15745c280e901d623841b083330e0e04ec382814d168214440a887fd035e0e64311849704fa426c5ca4151901a218c22291fd0d6d053608c851707a504260748b9d021216c20a4c215130903de06e837e81d71f64074c00501d2223402786551fde027a074d0830c5a223206acaf503ae2be205dc4070fe1029e05381d7068d029e08c8517243e1fe4504882f109502965de81d71781027e4f58b410b1627e2048c5db13de034415581870c4a105c02786311d1a4ad4441916110e61ac418281e10a0603743fe867900cb202c41f82d105ba01841c9405181ba07840e54043861a107c1424005800a010c392872b0d7e0144002809f0dda1bac0c085650a9a0adc183405181aa014404f86eb22124b6c2a38565032e1cac00286d70c961bb4375804f0856315a028c005013e1b5c36a872500a243ac048849f0c22128403280b30b860a3414f8d110175024600280430e4a1cac36080a680a3027c39286eb0aca064c2e1400581d2027c0cb8051012203a404f80430dda1cb439286eb0e561bbc152804702520bec40e80f702e2307460f82d5053e00140a483ce80a30244074809f00861bb439686eb0e561bbc0738191054a061403b80b3008e006c02682fb000a08ac40e80511e1a0c7c16581ef05ae0cdc18340058e56010c39682fb0dda1bac60e8c1f184600142f082d514d10246074809f01d6080c0c8809101a2027c03686ed0dde012c3158ba713522afc581811902de1eb479140918cc603a4749809f01d60a940c880e7030a01dc0238019009a0a7c02581790c5a18940a68091187612e461f4091808602446298c29183e310c24180a481230c0c0a88c47182612140484151846a4bac78d87eb1e1e3064298800481d703ac2c680d10cc61bb4773862d009e18ac218868117d90536376862d009e18ac3128ba30d022e7a07bc09f0dde062c09740eb8e4a170a074c09f0dda316c25c84b318ae21f462c409f8dda03a425f809f0dda1232074c0eb25c902f614680ca8103186c19d40518086020460b8c11059e3052021c04301ee014406a850d1f6a02f40758c06817b0a9c62d804300a20354153850d1f6a02f206ac0d501d1014607b8051053a0a6c6024051829a010c37687250dd61cac02883a5060d01460a680510dda1bac1838c4b069a10143158a64829b1b5c36a8611056e1cac36b80431d56192c07b86ed0dd60a74027848d0856301a07bc6ed091a01b425f809f81d6318a028c0430dda1b5c36a86ef059a014407d82a316ca0a548d284a7013e437c604409f895e12dc6034051829a01441538c5a80a3053402880f7059a027c60584b718c9053602880f7059a3d4497f809f81ca010c375809d013e00747b785650e4a1ae207bc6ed183612e42468c1880a31bb4246805101d613c460340eb897a12e460540518dda010c045805101aa03a424683130dae1b5439686eb053a0a9c62b828b085646942b58565031a127410940e98dda319425c8c6081ab1bb425784b3091a318a028c6ed091a014402186ed0dae1bac395842b01d203547558651009d03a625882cd00861bb439686eb085615ac07582d301d22ffa075c0430e5a1bac60180e9885a159206acc3d05a63142028cc3b05a6313a021c0d509ca014436b86d5029a010c36d872d01d221444ff40e980861c9410d838281ab010c1aa82a70abe4a2405d804724d502f625c8c5681771bb439687250dd61cac37783fa808702ec075805100861bb436a80bd009e116c14e8c05097a4ba205ec0510176010c1a68359003e0d1436b916d0e56489c0748c390d5a17cc29a83290dda1bac37781b7017a2af4599862f02a62fbc4278c550dfe1e743e58f931a2a03548478c2b18624a3c07740bd8dd61bbc05e8a3a81d3010c1a686ed0dde)) (q (ReplayFast.packedGroup 6 0x177c3e085e923ae3f2c39782970e8e1a7434f83cd0fc603340d981b5011e01c425e84b919620f9464d8c8d03d2110c1c8804280e321c40ef820d0f7e1e0440f80710c5e32ac35a8cc6811f0c8c13884bf0972325a039c0170ac615740508005009a014c80d85ab1ede003c8af875b005215840a092db01f60794679866103da023a029c04d000a02842ae817500a600a47b74053863202842d685ab0196039402680050b7a15742b18021001e05d480d8f6f1ef200b423c915f01da073c762856105360a840868134809b02842d585ad0ac602cc02683192645013602685631d8a0a940598047000a02842de855d002e003c80d92db1ede475c14f8561005e00b423c915f0f9e03b433881cf05960b8c49e81270901013600b802100ea00142b180471d8a0a9447e804d097207dc259817c809b01342578e4d1c120b546a5404d9a9a393c16a8e0a800b158c0538047002e1574246804d035a029c7d580b7019a1c1c029815101ca06d447c856301423b0499085df001e17fc0108f29221216f42d587330eb61c6c1f3821100e6099c0f684030bce1fa415683ed000a04742f981df041a1efc3e18781103e1f4c03880ad0c5e02fc221832d083902fe65884b3195902b60e68841195d029e026800f0ac617fc76080a10b7a03b40e7404d8ac602842ae8ec1264244242de85ab0b5a005c010875b029e013423980b71d8206cc83988f9091a075c00785ff23a201d4383814326460f9c76292f9054a0a7c32b86f7059606ec05f82bd08b2029c28880ac837707fc0dcc4c70323188c0fe404d891e01340a1414f814216f42b18ec10042442495c855d2642050a0a6c49324c6173c0a64135825e072c09791090269050e007812f026b099c87840a18376053c3e085630e0e41ec0eb855d25ee06e486e885721e6005c007875b099204d40ba8749234614340c291d7005200748af8d8307da0f841298141014207f4096893d028603fc0ed84d08287050c27e41358376053c76281d700420a948eb90850c4604d20a7c1bb1d8a158c38381d70aba4bdc0dc885721e6437400b8021001e1d6c2e183250f4a3d8c76085ff029e0a5c1b4800521f2084426f85cd2192091c68981910e5e0fb40ea893d043e43c20a7c14f055a05442f383e101b106ee2b1855d21ba1c1c879875b1d8a06ec3ed8d27137212340ba80b31b0607020ddc48d0ac6215c00b800f0eb607cc2e182250806401c0dd41f390ae1c1c879855d002e1d6c38d81f30e92468c96880e90cc20f8421341f39d8a1c1c879875b02ea070678f85c2837722041799122814f295c52f8a25014e28ba0bece0705aa3522076c02103f23d7c0d940bf8b0626d205ecc8f0ade331200bc017017a0a9476240bd8aba02f44dc84df1f6a05f400b855d017a26e426f84010e0e06143728563001e128c8af80291f6a0a0c7628141052e0a84338816f05da0c9406580ed044a023a05ec76704da005e05e834b017a005c2b187070eb602fc2d584e30376170c226840f18e9005e2ae85630382005c01480b30946123c0ba41c186321c1c3ad80cb0776152a0ddd0dd10ae1c1c879875b0d6606ec06580af0a9506ee42b850d0ece0a9c76240bd8e0e1d6c05e82f10aba07cc0dd90f310ae158c0e0850d0b8646c420083ef18ea0e340ea848d251205d20e0c6a9017a1c1c178855d03e606ec8798439038106ee01085ad037507ce007802103e6039c2b1807509d61cbc094865c83ef12cc72541f3817202f42ae82f10eb607dc3b381e58e0e06141f383eb055a3a543d541c18196346490740bd8d521c1c3ad855d0ac6011c0fb848d038207941928175012a103c4dc80d909be02f417641c180421c1c3ad81c113d207ca0f2c55d0ac6011c0f281f780421c1c3ad87d9016207ce00282ac83cb003c0978047091a072e0478141a5f6050464141b7803a3dbc0ba41af84b208ca0d6c65703d9069601080a4800b00141244197800a0b820c9c005061106460028254831b00143f6418b800a34220c3c00507e1034e00280d2830b00140f24181800a0d020bcc0050a0d05c600281f682df00147b04155800a35720a9c0051fdd05460028f9e829b001410e413f800a46ca090c005207d03a60028fa281b30014398409f8e0a180204cc58123e102468528074808318ac04c809f001e01040488370808301041be40d5a14a0292020c1b502be034402088d714f22afc20b8e8d0d96220c749887b03c2140c40a877301ba0c141d3404182be034406a887310f63a443fe813301a231b411e8d0500820d8437c8fed102a458495a84171106411c17787731d86140c18281e10bf609fc06e82c30502213204fc099013e02ee0078912813f034406a88730ffa21d43f9809f01b20b3407480bb15ca0e240bf40e981aa21ec40a88730ffa3a444bb889b0c2e25f4766827323961dcc180813e81b3034404f837701aa21d43f980e9036a21ec40a88731d2203644bb889b0c2e256c4be8ecd088a3a4c36581e106620cac075c503074d036606880d510f6205443987fd10ea1fcc05d817f15ca445c83a81611dad02ee06880ea813f034406c40998132027c05d812081b32c0c4d480d9174d04863158121029337f44cb412188aa18ac0d680d510ea1fcc074822702922b94090823c829306b431580eb81aa21d43f9921f040903a64a485a71dae) (ReplayFast.packedGroup 6 0x1fc474887fd011602dc05680938b060872045c0e50dfe1cf48f383950326053c13e85cd237d00fe6d4841100e200fc069408380660084041861d0365020e007803300d60f042c680ab01061044045811d014203b42c1821d04ce050a045c06300d6020c228841100660f042c68071011604d405b86ff0ef63b5a045c3fd00d60f042c68033015601c42c1821d035607440e984610116024c05f808f04ce01ea049c1e922860ad496440838066008413a406b804200cc5f581b2804300cc04180210366003c08e817d06aa084c0fd89ff0b0608ca010c03300d6020c0108355015601c404983611dae1fc474887fd0b1a0d540d9904f0426051c0fd841113fe3b7c76a85a50159024e0d9821303f6024c067813481bf02dc2c380a48107020c3b185c2819b160c089408380660a2a010c0210536115c2278ca701060d5401987630b8607ec10981b281071d8c4ff84210c26142c2e1406b80421d8c26f8429036211d2010c021006606cc3b1806a80c700cc0d94021804200cc102405d819a161c09340218066003c03181ff039a0d24010805d0106034e06880a78b0e04d2041c1cd0cae03942e58357032601c476b83610fee1fc43b588591d22145431a84c10106014c28c81890281020e32b858d039a03942e5835703260d24038802100ba072c0418ed706c21fdc3f8876b10b218d40c484c1043a08cc11881c9010a27fa041c0831762029a067c5830355018e019834906ae003c0f481cd00e2077c0798081038206ba026c7a30c1500ce2ae921d07b6003c0388763006641ec36e8191025e1aac11180fd042500ce0c1855d243a0f6c00780710ec606b40da82270812413c021812917d6051c11180d306d6057408282130cc212344ff81a707de18c410584ef0842018c0198d6d1baa32d46ce93091cc638d490181dd019e0132019c00f037204c48139203003600cc2b68007045a32a406f8ca118e20b4c15d422d8962375c78c8d9e837331ec2588d6e835b157490e83db001e01c40978191832235b48168d6f096635ca0c8c4b91ae5060e2ae921d07b6003c03881d724de27a40978183091a206c17f407180e2003c0c8822d035a487426381b903ae187c4a441b980e2003c0c8822d035a48740dc419180e20a3c1ed921d0ac60ff400784c71fb60642147c0710365099e09d807d80fa3b420dbc21500a501c63b182270b86043c113840903a207ec03880938ec6019c82783c117d627fc2d2836a80e31d8c033800f0126043c113840903a2010c9359257036e02ac7a8832304ce04640a0851100e1099e71d8511023906de3b18067008649ac1ed855d0446011c04e8fab036d024e2048763021e49ac113828f06ae11946d4904f04ce024c686886684cf1024087926b0086089c0e8828f013a02e40fd81d703ea062c0d581e90aba099a147c227226d0a2e11381b28513368c0b08dd8850b39b42b78dc684eb36a40d94273841e2222138c00f150d09be2b2875b04db1594235872284cf159c2dc42658ace14b203ac57d00e9098e2bf807484ab134c03a42498ae201d211ec4d500e908ce2cf80748463168c03a422b8ae601d210ec59d00e906ae0d58074843714a403a42198a5601d210ac52300e9023620684ca807b00f4046421380860eba108c45308c508361498ba683e7100c0f9401380be004a102c18d036507fe0758587023907e620b880f07c6111a0fbc0fb0b0e10da0fac005004507ce1ba86968353160c2c08140821b06a403a40e581ca161c0864015802a35920f4c0150715079600a83be83bf00544b74023802a008a0e7c015055102ae00a80aa839b005420241cb802a0c420e4c01508d1070600a83648377005414441b3802a25b20d6c0151039064e00a85ae82fb005446e4151802a2e3a0a7c0151799051600a8af0828700545594141802a2d2a09ac01515b9049e00a8a48823b005454d4113802a2d5a086c01516f503ee00a8b1881db005453f40eb802a2aaa072c0151765034600a8aec819b005452c40bf802a29ba05dc01517f902de00a8b82815b00545e840a7802a2c3a052c0151775028600a8aca811f00545184083802a2c2a03dc01514c101ce00a89cc80e300545db406b844e10a403d806a80d34a0c065404f8af601d2025c06900e9010606e830501d50056020804f25ea195c038804b039200542c0819300e900563168071002a010413782530096075c2c48d0513b501c602081d70096010400a826f04a634143168aea8083012c020401587aa003c0688e5f001e023c00780711c7601cc04183d902fe012c53a801512e1020e0528073001e01c471d80830b1a478454b804b00e64bd432b81930f81020e0078083011f086454b4083828a1524132826e80e7003c315891280e318ac0eb80ba80a715e403a40218782108c1fe8c0f03e9005602780d100420e3c201877d0356191c00a858d0b4635443538203092100560d5896b0806210c00a82c71a210086068804f0df21174323852502260082026c30b074d010e1ff8c73044e1d8c1a1804105be0f6c1c58629055100a633384452352203c40986c710aa1dd424a4021866606ac20190e3088a080c208846109b5005e04182f8800b0014026817500a6013400280a10b7a16ac2d6855d0ac6005c010800f0e661c6c80d8f6f1ef217cc014802d08f2457c762814100e6)))) (q (q (q (ReplayFast.packedGroup 6 0x100c31e8e01040216f4350804903e60fb49024049806618f4201887680170054019801f07ba03fc1e48a75153e04ec469875b0e6601bc4e1807d0b1a163c2e1804b001608946d3863d015e08446d88d990d861ac455440218ac6005200fc0150ac600cc00a8055001e01246b98073003e31d42ae80ab095209a4732401f804239840398055003e12f465c92f31d460064026801504ee17b43938f98804301cc7b18cb9036a015401085bd08da01e469f8ffb038a02fa03cc0331e560b342468f7b03ae0c541594073802a003c3ad80ab00e6170c80d8e65012e100c0944073802a02ac2ae807300f23982055c0150aba09ba03cc0491ae601540078269205a3992039c0150aba1d6c0248d73001e01cc0fe826d0c46131a039c05503ae0132024c015001e457c02487090e510126024800f20363c0c05584a701721f5465c84bd036e398403c80728157457c25240499cca003c04b84af0092398405b926280ab02ac65c808d00aa3aac0104055815a376405e80ab02f6057c2de8055017f01cc03a40bd802a15740568dd902be31dc05dc3c7002902b600780ab1972057c0b381371ae605dc3b7854d0f06031c8af84a28157003c05580ad051235cc024815f254a02de09780fd08060382056c0150aba00540af83c7245d02ae00a80e702be1d6c2ae80772572007473084af1cca09b42534005814a0054002843a814b00542b180a7014a01bc2e98033014e05fc8a6814a80df00cc00786fd02fe29d407f84170276081c03e90750b261654408880d0f5220041078e9102da0e5c1c9849922b201bc1b1830f03cd00b67da8eab0946007423b8ea3005a014a053c7d9002902962c58b3f011b157400a408b87920052019c0150ac600ca02ec097205a0172034c02b100a12d2016ceab0946010c016806881071b8c09f4067897e12e42598cc28087019c041808b097a010c648408b9d0215bc6e54083897e12e405e406780ce12fc25c8cc880cf333c25e8e8280bb32dc010c097004100e60d5929c802f100c8dd8659002e0b1417c8ded211a0cfc1fb8179007100c68168e570976396a010c4bf1cc900560d980150ec6008403386b88047145c37e876a802b06cc01180df00ba07dc018808b0666100c00a836d0106039401481bb0cce050437e8581235206ac7ef40318062073a045c031039e07d400a80e500ba0294046801501ca0174045818f014d0296052817f031e0342018c1b30806054c01887270e8502860858264812f12dc2598cb8812b08c402740938356013a046c587016d022e2c380fa81030d8437f855680d307bc6a74043999a15bc66740158062195c00a4031812606a4018403f816a085c0d18f90802b020400a4031807e100c0d5804301160404034885107ea0fe418e8643129e01ac131808d046608643f48d11006204949024069880606ac080808b0086060401f86e706ce0dd40278263023e08cc044864300620fdc2308f0d044e088468887a500d1024e0f4803f0185017601f805c8053100c0148411019e0fd2040c5810085005600a80438356010a03dc5810355010e0408043031a1df2021c40301b2024c0218101011601ec373821907ea0fe4018831d126d01ee2dd804e808700fc20180430dc61b9436e81208087100c01f807b00d6098c37383f507f23afc01f8247056a104436f821d02a602042f5867b008501ee0c6840301b2020401f8095009e16fc0e984612216154403d40958126086c26c4093831a054c2018081007e031c119804f00d61b8c373821504aa141428483f507f23cec75f914908220ad40b885eb0085023e94f804e8117086c11e82628103100c0b7403f83ea00fa038c66720123bcc778403f807e06a40d5406985722a2a021c0e503d207340c981d922560eca01fc1a9080600fc0e982210086013c10a85648087010c3be8403007e074c0348217044a08cc03882430866098a034c40307ee0fd415f86e71a2208cc027403f80861df42018097012a0204119803f046201a201fc0430efa025c0408233012a100c1008071048600fc4d940818096013c10d83de80e3010c3be8071069e07a420185270466478c3e8820122d6090c350847d01963cec04583210dc202ec30c80808117104407281ab08060fe437386e10dca0db4131804f098245ac03d8ead09d20c8430c81cc80e306a4038407b88060fe41fb8201202d01c603d80430efa100c0d580710d6608c411985bf08c2074c04a80cb057e07cc1fc8d630dce0dcc1318809255d01ee201886080e70a1473440718356100c035804b009e0224371847b0cbe0f7c12085410bdd01ae0d5807480c7026c027403f8436098a010c0631dea00cc01080430365008603583c1006601c401f81d703d201cc16c80e5011609642f18021026a122c068402180e200cc01f81d703d201cc055808b0fca1fc43fe82d901ca01ec01083611daa104413a408b806601ac1e0803f015601cc16c80e500f600840388763011e0d8476b87f10ffa3b5420885bd213901ee0398033007e075c0f4806b078201c4045821d028a044c03d836105ca122c0a8408b80660334019808383ca06ca039c033007e075c0f4818b0066003c039858901d500fe019800f03fe00cc0d9808300d60f0401080330156089c01f82b1011604d4049814481170d846d483d90fa210442c680711dae) (ReplayFast.packedGroup 6 0x1a4062834d089500960468021004900be0218074804b0394003815b018e056404a80d9018a28fc05a802f0896009408b402f811a334c003401f95ce046453d40058b120012003c151005e023401081f5000e206c2548113006232ca003c021001e007c02e81f5078a00bc04680070076019c07f8269196e396401b80f3026a375c78c811b00ad019e0078021003e04bc0fa80a9045e03cc09a403b800e0174017801f011a00840fa800f1b3e366c13480f3026a02a2003c021001e007c02e84c7005e019c00385f9003e00840fa803b1b3d019e023800f1d120a6414e807f05e224f201dc04700da396469d80f3007604d40a18dd702c206f40ee8945090a1a6202ec00f0042007c097808d032100be007801f004204bc04681f5032200ae1e2812d082e0434019846f0195007e043805d02a20234043801f0ede03943c5401f810e007c0a8808d03ea019c0158113095100ae00f82250b7a0544046802101ca025403386df0dc23aac25384a9025600ac01780c91d960abc02181c7002a0fcc08082eb0595021e010808d02a2206c023800f0806021c112801f0972053a0a8c08d004209ba0a7c06d004212cc0a1405d811a0084072826d00b9051e5bc8b810cda2dca0a2c1131ecd050e72e92b9196d00ae755900300a5009e06c909a803700ac013801b19ca0b2432641418b02032a09fc0d923b500ce01982fc826f00cc138401583da005209ac0331f49040e08180148263055c00a412984a20052093c0331541016602c8014824b00cc11441218a9e005208fc033114d04760198616822f00cc1e84113806618f2088cee30029043601984fc821700cc63a41058c820052080c0330635000e001801481fb13cc00a40458066011207dd2ab002903ce0198e0081db00cc91840eb80663cea074c033086903963ad801481c31c7c00a40df8e16005206cc7090029034e3ac801481a300cc59740cf80662b32066c0330341032e019817e818300cc47940bf80662a0205ec033162d02e60198b30816f00cc21f40af806625e2056c03312f902ae019897e814b00cc544409b80662cea04bc03314e10256391801480f300cc51b4077806628e2039c03311e9013e39080148093005400f83dd079201cc046804f03ae0a1c4ce8aeb00922e32027c015009e007c1ee83c9011a015c572899713f601245c34073802a015c00f83c907ba013c0398ae5132e27ec024855d170d01ce00a855d00ae007c1e483dd0c4601cc03b8ae680e700cc00a855d003e0f240bf80b100f6023c03c833300e628aa047c015054a102a03dc01505360a84128407980661ccc65884b7097a393c726846d23463ed48848e550c7a394c39a8e48809f0054027801f07ba0f2402b806f0c5228044ce80490aba2e3203bc999088201244fe4073802a015c00f83dd12ae26dc024855d149901be3148aea809f005400f83c900ae013c0c589d2809f00cc00a80570506007c1ee804f001605fc1b080730092225c037895680930054019817f082e002c1b0801f07920f7429a83770e6604ec6d6804900c6369a039c03306c205fc45489b700df36f40fc4057836a0292027c00b003e013c00a83c90aba2b82027c033002a05fc20b82830aba293412c8eb122620bd200cc1ab1d71004620181ab07ed002e00780150aba0054039801f0792002c03b83dd08060414465804b082203fc00881290646457c90587b100f61182008c015003e0f2403b83dd00e6002c201810502e6012c20880ff0b7a0064008804f0b1e01ba027c0150222045c2de801f07ba36bc0b18ccf1ec64bcc14f8e831c1a38b42418236803316f420188cb22be070c90587b107ea006402b86e70dca1aac0278a790b1e122474140119b0200442c78eab00d501de00a803300e6007c1e4817314e20f7407f812f137a04b402a82071abe16f463a802d002101ce00a8033003e0f7407f800b082e0f24025808d034204ec208805500e616342de85891b1226fc2018129191a12f40b3882880e700cc09d8daf0b1e16244df840300df06ac0474055802a1d6c2808c770b85012e019817f082e29d2005c0150aba005400f83dd01fe0f24399800b00de160402480631b4e01cc0868055009616f46ed816502c233049528d76809700543ad85c300a6012c7558e7680ab00543ad86e704560152039c0150e66007c1ee83c900de03fc00585810092018c6d38587036a1d6c6e481e30f6a208c03986e700ee01562e1822500a901de10d82491ede39ec27c8e7680e70054399801f07ba0f2403780ff0016160402480631b4e1c7c90c804f04c616342de84c11d561cec6ed8e77110e05940b084af105621546608d771ce614cc15381290006457c0a686cd049e1c342674063802a0f241ee930d0a02018a024c01500661d6c02484030356170c0278217086501be00a8033003e0f74097800b01fe0f24399806f0742380431e8fa506460a9c02382a5053e01dc95c801d094601cc03c8d7b095e35f203cc0ff022a27d409640739aaa366467d8d911b2a36ac08a82350912097a037c015003e0f7409780ff00160f246bb8115025a271409d8da700fa4c340ad809b0b1e025202ac015009639dc00f871f036a0614074850d1cfa01346608163097a35dc9438e72809b007c1538047018239246a3803d1c09012e25784b71ce63d8c66040498066)) (q (ReplayFast.packedGroup 6 0x6ac00a8403007e013407540458092011401180010b0e0414053862915a9012600080a7029501160118001014e0672011c0230002057c0538aeb076200540148ae90cae0112014caeb009228ac19983b108060ddc5688583005206ac026c6e706ea067c049404987620414022c62915c9010e5758ad10a22012201ec06f15c9008e0fa8001014e1562000c1f506c20004065802300e60234066813b0e0a145c51e87a70ffe20d40b4816b1daa027c29e853f03c2035c18684ff0b320b42011c0010196008c3f8921e80471bfc00080cb06c21ff4419808d019a008c09d8ed5013e145c51e853d0836106411d853f0f4e164c2fe816902d6035c0f3400180023b5c3fc87770fe21ff41b0837702be07d4046803d02763b5488b839b02d2104450282030806010428d81ab0c9e00e2020ced70ff21ddc09d816904120d843f887fd1daa104c06d809f0e0a20cc3fd823b0da62fa429f84ff0bfa079a01eced70fe6203c3f887fd1d222e445c6890d222e03bc37f8ecd22b2105c7649125003604e42c88569061e08ec0f340019dae1fe441787f10ffa0d840fa8581011a000429986c90a2e3fb41b7801b9dae1fcc40787f10ffa3a4488b80ef1d9a456420b81390a060c3c22280f7088d00060468ed70fe23a443fd83610a5e00b400d803d01de1bfc8ac827d0da6198c00085c50c22110201ec08d03ea0dba00dc7f90eee1fc4419813b0e0a14fc258816a801b000433680a715b2198c09180a7000219ac3794001801e0034000866d0cd6198c54b8123014900360468001001e008407f84170cd60034558813b0932039403e820f0b1a204422382030b850036000800f0cda2a5c32a80151d09000630f800d0002198c33580b90cda048c0684013811a0332006c0010cd619b40eb809b0cc6195c00687f100361ff42e78dbf01820d848a981f1004202ac00980cd01be0552009c5f7013d003639f8e8a800319b433585f30e660004010800d06c21fc41ad87fd00863b0a006c1d71d16094c87c89ad243e156a000c00106c219b4339866b0cea1bec331803d00c217ec13f8041222e010c1ad88491d163b5c12b800d2156011429b81eb01f2004c29082f6808b42ac2c68515229a487c4fd85690125003600086630df619d433586730cda00f4021835b1d16095c03085fb04fe010488b8361109203e428a8ed706520cc40068d510b1a07ac29b856906f20b6c049805308ce45345078a0d04aa42ec0cd400d83ba3c94140800c80871bec33a8673000201842fd827f0082445c20b88111112111c2228ecd066207841b080431dae1fc43b585370ad20dfa021c161037e0e9a020c41706c21ffc12588010fe621ac44788111d163b5c07a8ecd088e111412b81e106620d4c1bc883d0a3a14842cb403d882e0d8418b8ec3010215d43ff88010b1a1fcc4088445065206fc010803d134e487c5d1403d86ee034c35f8655049a28345b4858300d500268468ded0eda0b1409386e512a10006336866b0cc6000400480b901fa01e2004c1d701363c7403b400186c219ac33a86fb082e00f402f80010012028c7f683b51002097440887c70672111201ec66b082e0d8433986750df600f42fb8ec2807b092c400888f10221cec2238051088900c61b088871112223c3f98801102a0dec94b9116804b00940184007811e001a01dc07b000d00be0318006805b03840034027854a001a001c027091a000a00ec4b308e1000e00380d9032a000c085808d0b7a00b409f804502ea0a7c78f80e70c2a43ec3e485d50745000e003808b004e065402780d903ea023402e803b032e2d64017804700060a7c15382a51d460bc400e867b0dc600f475583d6807b001c0ca8047081e075415382a505e20fbc5ac85bd00ce08940fa81b500a60afc688803d0a1a010402184b9095e39da021ce73096639c201ec007054a0a9c0238041008612e46a18e031cea00f47234043809a39f2020c007011601042c1811e8083001c0458629087a180c20b8140805f001c01d819501b216f402e8067042e022c046805503ea013c10181751d5600bc0e181c5027a069c0218041093a0914135805a8083001c0ba8eab011607d4035800f1b06363c14682bf064e0ab433182530081010e08983ed030900ee003805d042e023406c81f50116100c01d8eab02ea03b414f86130c2a43ec041403b880601742de806b0076015c75180428077001c00a803b032a03642de805d00ce009c0e181c5034e19849398d110d16448436183ad0536016c083403b800e065406c85bd00ba019c1128217011a175434a803b0c1e0a7c1468eab1a22194c035849d008602840c34067810a0224059802e80bb009c24640579e1a010a013c1f5000e075c0ca85cd01b202342de8103004e042c01691c2804f001c027808b01b2023402c808f00f6040c0ca8055016217341018217044a009c8d28121051a091c8eb9287016e00440718056804f001c397808f00f602c4007801d22be027444281ab004e04a412380578132087c47e4027800e023c045800f0b9a036412982970bce009c3088eab0cc60106020858102490106003808b03b616040658ad1248a2d3201dc0d90baa1d8201bc10924360ed417a8eed03c2017c020403196ee2e043328b7c804b051c335847e800f02ec01080250262075c003800f0222037c669815b02b2) (ReplayFast.packedGroup 5 0xc140f580dd070201947a486788007174c000c00f014e001c00081f502be000c1e28011000204640fa810f100220440658015230a02447e4800a80230004003811903ea000c577808d17220d840af83c5021e3b542088015230a002e2018039002206ac37381d505ce098a001c00700020464005801915d600040038119019600c48ac800d1756000c177883b02be07f4087808d171a0f2c04840198016001c0008119019600640b080430062456488b880110221dfa00cc001000e0464065800b011a03942238879102220344008e910032000c00e858d0b85007639d8edf0dfa2b8200cc1190196007c17484408017001c0008119019607d40af802b082e00540148ae90cae00f2003c00703ea002c0538097005a29d2005c1f500322b2401181f5071e057c003800100560114087800a803307d4003838f02be00040158045021e012420b8623026e002e00180d4800f057c00581f50002043c00c801d0276001c0fe8ac900fa163c0484007803207d400080072316057c1e2810f0121001e005801d0276023400c815f0002043c03e858f005e188c0488fd3098e045401980070c522522003c10f02be001c058803b04f20ccc49e401d811a0064000810f15622a7c311801d0b0200ba00ec441019a18a45578007016200ec13c833314450066046800b000607d400c801d0047188c562401d83ea002c04680030032057c000802310060034386813701f60072011c0030406188c922813680332b245608ab1001a126409d82732071002e00580a714e9002e053919480030004053800f0046023400780a7000207d40058027152e00fc72f921900962aa47e98a9f0cce4024443888910aa200476a86cf06be18d431b8a8d098a0ad400c404b811a003c053800103ea002c0138a97007e397c00780a72432161c54785810b0e145c09d923b0b2616547428a99017e2334082900922522a4c4448335065e01c43c7820e807f011401f8045005b161c01640498332105c052404580962ab2016cf6d1539009e0078001001603ec742400b80020ea4005800f0002009c3148aa2804f002c00780010c524642005c00f0015008e8ca8a74803b00741998414803b1c642a9400b800207d472f80010046029c022808d01ca057c0058511003a012454b401d8f82195c87c8059004e0d4400e802d22be0532005c00100150126539818f143d011600080cb007f161c05f4023814e00040cc80010046023407281f5001e2b245548ab1082e16042c4813b00fa272c2c684030356024c68386e701d5008e00780a48003029c01180010196161c0674023814e0114011800103ea052c1bb815f0b02))) (q (q (ReplayFast.packedGroup 4 0x14000800d047e2a54008800b070e029c00a85d303ea1ab400581190b0e274400389f6802b07d42db89e70de245ec1d8848706c220647fb866304b203f44a04013884a006a008c00101d2062c06585870179003630f8011001600541b081f50006029c01089a9015a047400682f5234245642fa82530652221c447827d0fe620541568ed7088e011c087894904063d7a008c0150006002c00980cb00220832009c00b002a07d40018019002602345e340138016005400c80110025006638183610a2e04ec24c8a3d00690056053800302660004053818b02950046006881880173a1400081d70316244a001c1d70003008400081f50772002c00880030002003c07f8019014e007c129801d0cae008c4ba8589002a24fa011c4e7116200da00fc0a70002000c008800b003243e400ec01d057a063c346401d90be266a00cc003000204142e9401180020042001c00b000607d4000800f01fe029c008808d077205240da8019130225cc4c1889306c2105c37f851703f2466c43589550b9203ec4c54019836a161c4ba889713260d8420b86ff006e07e48cd825b0fe621544ab8ed701f6266c13d861b073a01c424d84c301e208e2008c0cb0b0e02ba005c0011ad5001e20b8ed701de1fc43f98e910ffa203c8ac8ecd222e1114223800d0a06) (ReplayFast.packedGroup 3 0x4405380210016265c572841700623b7c2c68b430b0609340354007801a001c00480211331002600381f5000a00345d78b9f0022002c0538ae71032198c00480fd14a609641da813b011a1102004c011001a2ebc5738417173e002c5d5855b233603ec5294007834a029c010800b0022003400380091262268c0098afc801300341cf8007001600441b0800924363bb417a81091e920ed474581e10a060c1406e805f0fe209843fe883f1ee63b0a004c00b001a096400485871489002612980070042001400880150a76005c0a28008802b0034005858716b226240128818802704642c08012800f00344f640058042)) (q (ReplayFast.packedGroup 1 0x440059303130e2d4428b8041014e2b52000c001000a0d3c0038001000a0e1c0614009800e0014000800903160832004c001070e00240c580008013) (ReplayFast.packedGroup 0 0x7800300120004010808d0b0e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25858 : (runProg 6 (evenMask 217) (s25858,get4 s25858 0) p25858).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H3_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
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
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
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
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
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
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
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
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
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
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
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
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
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
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z4005 := (m.poolC true [11, 37] [2] 0 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4009 := (m.poolC true [11, 41] [2] 0 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4025 := (m.poolC true [11, 49] [2] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4081 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4097 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4529 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4553 := (m.poolC true [41, 42] [2] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4601 := (m.poolC true [42, 50] [2] 0 0 (by decide))
  have Z4625 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4673 := (m.poolC true [49, 50] [2] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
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
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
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
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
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
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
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
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  intro h28 h30 h36 h46 h52 h64 h84 h93 h102 h104 h106 h108 h112 h116
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u29 := (R u93 Z1447 93)
  have u100 := (R u36 Z1818 36)
  have u44 := (R u108 Z2242 108)
  have u110 := (R u46 Z2348 46)
  have u48 := (R u112 Z2454 112)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s25858 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3575,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u71 Z751 71),(R Z5018 u106 106),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u126 (R u93 Z1535 93) 126),Z5978,(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨Z2651,(R Z7530 u28 28),Z2651,Z2651⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3875,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z938 u20 20),(R Z5341 u102 102),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1712,Z6742,Z1712,Z1712⟩,⟨Z2852,(R Z7803 u104 104),Z2852,Z2852⟩⟩,⟨⟨(R u65 Z422 65),(R Z4531 u102 102),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u7 Z1135 7),Z5497,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1996 7),Z6925,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u57 Z3032 57)⟩,⟨⟨(R u108 Z581 108),(R (R Z4849 u102 102) u106 106),(R u108 Z581 108),(R u108 Z581 108)⟩,⟨Z1317,(R Z5751 u102 102),Z1317,Z1317⟩,⟨(R u62 (R u46 Z2354 46) 62),(R Z7164 u104 104),(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,Z3353⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3663,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u112 Z797 112),(R Z5198 u106 106),(R u112 Z797 112),(R u112 Z797 112)⟩,⟨(R Z1579 u29 29),(R Z6130 u28 28),(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨(R u52 Z2671 52),(R (R Z7592 u28 28) u104 104),(R u52 Z2671 52),(R u52 Z2671 52)⟩⟩,⟨⟨(R Z298 u102 102),Z4063,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u84 Z1007 84),(R Z5374 u106 106),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1808,(R Z6796 u28 28),Z1808,Z1808⟩,Z2872⟩,⟨⟨Z469,(R Z4583 u106 106),Z469,Z469⟩,⟨(R u71 Z1172 71),(R Z5612 u106 106),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u57 Z2100 57),(R Z6961 u28 28),(R u57 Z2100 57),(R u57 Z2100 57)⟩,(R u108 Z3116 108)⟩,⟨⟨Z626,(R Z4867 u106 106),Z626,Z626⟩,⟨Z1373,(R Z5775 u106 106),Z1373,Z1373⟩,⟨(R u112 Z2430 112),(R Z7251 u28 28),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3425⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3757,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u65 Z843 65),(R Z5260 u102 102),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1606,Z6398,Z1606,Z1606⟩,⟨Z2749,(R Z7662 u104 104),Z2749,Z2749⟩⟩,⟨⟨(R u71 Z328 71),(R Z4215 u106 106),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u93 Z1054 93),Z5409,(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨Z1871,(R Z6851 u104 104),Z1871,Z1871⟩,(R Z2928 u104 104)⟩,⟨⟨Z515,Z4738,Z515,Z515⟩,⟨Z1212,(R (R Z5709 u102 102) u106 106),Z1212,Z1212⟩,⟨(R Z2214 u44 44),(R Z7000 u28 28),(R Z2214 u44 44),(R Z2214 u44 44)⟩,Z3254⟩,⟨⟨(R Z673 u30 30),(R Z4941 u102 102),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨(R u84 Z1425 84),Z5793,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u112 (R u108 Z2499 108) 112),(R Z7338 u104 104),(R u112 (R u108 Z2499 108) 112),(R u112 (R u108 Z2499 108) 112)⟩,Z3472⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3825,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z891 84),Z5283,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1656,Z6602,Z1656,Z1656⟩,⟨(R Z2821 u102 102),(R (R Z7743 u28 28) u104 104),(R Z2821 u102 102),(R Z2821 u102 102)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4330 u106 106),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1105,(R Z5464 u106 106),Z1105,Z1105⟩,⟨Z1925,Z6892,Z1925,Z1925⟩,(R u121 Z2957 121)⟩,⟨⟨Z547,Z4784,Z547,Z547⟩,⟨(R u57 Z1239 57),(R Z5729 u102 102),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u108 Z2278 108),Z7083,(R u108 Z2278 108),(R u108 Z2278 108)⟩,(R u126 Z3305 126)⟩,⟨⟨(R u7 Z714 7),(R Z4981 u106 106),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u93 Z1474 93),Z5854,(R u93 Z1474 93),(R u93 Z1474 93)⟩,⟨(R u52 Z2576 52),(R Z7469 u104 104),(R u52 Z2576 52),(R u52 Z2576 52)⟩,Z3530⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3612,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z775,Z5030,Z775,Z775⟩,⟨(R u126 Z1542 126),Z6002,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2657,(R Z7541 u104 104),Z2657,Z2657⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3883,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u84 Z947 84),Z5349,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u36 Z1726 36),Z6756,(R u36 Z1726 36),(R u36 Z1726 36)⟩,Z2856⟩,⟨⟨(R u65 Z430 65),(R Z4547 u102 102),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u7 Z1143 7),Z5504,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2019 71),Z6935,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u121 Z3046 121)⟩,⟨⟨(R u108 Z585 108),(R Z4854 u102 102),(R u108 Z585 108),(R u108 Z585 108)⟩,⟨Z1338,(R Z5756 u106 106),Z1338,Z1338⟩,⟨(R u62 (R u46 Z2367 46) 62),(R Z7197 u104 104),(R u62 (R u46 Z2367 46) 62),(R u62 (R u46 Z2367 46) 62)⟩,Z3376⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3707,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z801,(R Z5211 u102 102),Z801,Z801⟩,⟨(R u93 Z1583 93),Z6190,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u52 (R u36 Z2678 36) 52),Z7599,(R u52 (R u36 Z2678 36) 52),(R u52 (R u36 Z2678 36) 52)⟩⟩,⟨⟨(R u7 Z310 7),(R Z4081 u106 106),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u84 Z1017 84),(R Z5379 u106 106),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R Z1816 u100 100),(R Z6819 u28 28),(R Z1816 u100 100),(R Z1816 u100 100)⟩,Z2876⟩,⟨⟨Z480,Z4625,Z480,Z480⟩,⟨Z1182,(R Z5616 u106 106),Z1182,Z1182⟩,⟨(R u121 Z2126 121),Z6974,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u126 Z3203 126)⟩,⟨⟨Z632,Z4893,Z632,Z632⟩,⟨Z1384,(R Z5779 u106 106),Z1384,Z1384⟩,⟨(R u112 Z2434 112),Z7266,(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3434⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3778,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u65 Z851 65),(R Z5266 u102 102),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z6422,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2761,(R Z7700 u104 104),Z2761,Z2761⟩⟩,⟨⟨(R u71 Z332 71),Z4251,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u93 Z1067 93),Z5416,(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨Z1894,Z6860,Z1894,Z1894⟩,(R u57 Z2940 57)⟩,⟨⟨Z523,Z4745,Z523,Z523⟩,⟨(R u84 Z1219 84),(R (R Z5714 u102 102) u106 106),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u108 Z2222 108),Z7009,(R u108 Z2222 108),(R u108 Z2222 108)⟩,(R Z3258 u125 125)⟩,⟨⟨Z683,Z4947,Z683,Z683⟩,⟨(R u84 Z1429 84),Z5808,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u57 Z2512 57),(R Z7365 u104 104),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3495⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3833,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z901 84),Z5301,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u1 Z1666 1),Z6713,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2829,(R (R Z7754 u28 28) u104 104),Z2829,Z2829⟩⟩,⟨⟨(R u71 Z366 71),Z4359,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1114,(R Z5469 u106 106),Z1114,Z1114⟩,⟨(R u46 Z1935 46),(R Z6896 u104 104),(R u46 Z1935 46),(R u46 Z1935 46)⟩,(R (R u121 Z2964 121) u125 125)⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z4793,(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨(R u121 Z1270 121),(R Z5739 u102 102),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u46 Z2296 46),Z7107,(R u46 Z2296 46),(R u46 Z2296 46)⟩,Z3321⟩,⟨⟨(R u7 Z722 7),(R Z5003 u102 102),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u93 Z1481 93),Z5858,(R u93 Z1481 93),(R u93 Z1481 93)⟩,⟨(R Z2607 u116 116),Z7501,(R Z2607 u116 116),(R Z2607 u116 116)⟩,Z3546⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3616,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z783 u48 48),Z5046,(R Z783 u48 48),(R Z783 u48 48)⟩,⟨Z1553,Z6046,Z1553,Z1553⟩,⟨(R Z2661 u116 116),(R Z7568 u28 28),(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨Z270,Z3975,Z270,Z270⟩,⟨Z958,(R Z5365 u102 102),Z958,Z958⟩,⟨(R (R Z1762 u100 100) u106 106),(R Z6774 u104 104),(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,Z2860⟩,⟨⟨Z444,(R Z4559 u106 106),Z444,Z444⟩,⟨(R u7 Z1149 7),(R (R Z5598 u102 102) u106 106),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u36 Z2042 36),Z6946,(R u36 Z2042 36),(R u36 Z2042 36)⟩,(R u121 Z3056 121)⟩,⟨⟨Z589,(R Z4858 u102 102),Z589,Z589⟩,⟨Z1358,(R Z5760 u106 106),Z1358,Z1358⟩,⟨Z2415,(R Z7210 u104 104),Z2415,Z2415⟩,Z3385⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3715,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z805,Z5220,Z805,Z805⟩,⟨(R u93 Z1590 93),(R Z6310 u28 28),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2719,Z7635,Z2719,Z2719⟩⟩,⟨⟨(R u7 Z317 7),Z4097,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R u84 Z1021 84) u116 116),Z5387,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R u36 Z1822 36),(R Z6834 u104 104),(R u36 Z1822 36),(R u36 Z1822 36)⟩,(R u52 Z2885 52)⟩,⟨⟨(R Z490 u106 106),Z4673,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1196,Z5640,Z1196,Z1196⟩,⟨(R u46 Z2154 46),Z6983,(R u46 Z2154 46),(R u46 Z2154 46)⟩,(R u126 (R (R Z3210 u110 110) u125 125) 126)⟩,⟨⟨(R u93 Z644 93),Z4901,(R u93 Z644 93),(R u93 Z644 93)⟩,⟨Z1390,(R Z5783 u106 106),Z1390,Z1390⟩,⟨Z2439,(R Z7286 u104 104),Z2439,Z2439⟩,Z3446⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3795,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z859,(R Z5271 u106 106),Z859,Z859⟩,⟨Z1638,Z6466,Z1638,Z1638⟩,⟨(R Z2770 u125 125),(R Z7718 u104 104),(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4275 u106 106),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1079,(R (R Z5454 u102 102) u106 106),Z1079,Z1079⟩,⟨Z1909,Z6884,Z1909,Z1909⟩,(R u57 Z2947 57)⟩,⟨⟨Z532,Z4750,Z532,Z532⟩,⟨Z1223,(R Z5719 u102 102),Z1223,Z1223⟩,⟨Z2228,(R Z7043 u28 28),Z2228,Z2228⟩,(R u126 Z3291 126)⟩,⟨⟨(R Z701 u110 110),(R Z4955 u102 102),(R Z701 u110 110),(R Z701 u110 110)⟩,⟨Z1433,Z5816,Z1433,Z1433⟩,⟨(R u121 Z2541 121),(R Z7413 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3503⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3854,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u84 Z905 84),Z5314,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u65 Z1694 65),(R Z6721 u28 28),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2840,Z7769,Z2840,Z2840⟩⟩,⟨⟨(R u1 Z389 1),(R Z4431 u106 106),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1123,Z5479,Z1123,Z1123⟩,⟨(R u7 Z1981 7),Z6905,(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3018⟩,⟨⟨Z573,Z4798,Z573,Z573⟩,⟨(R u121 Z1277 121),(R Z5743 u102 102),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2332,(R Z7131 u28 28),Z2332,Z2332⟩,Z3328⟩,⟨⟨(R u71 Z736 71),(R Z5008 u102 102),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u93 Z1490 93),Z5864,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R Z2612 u116 116),(R Z7507 u104 104),(R Z2612 u116 116),(R Z2612 u116 116)⟩,Z3563⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3644,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z790,Z5052,Z790,Z790⟩,⟨Z1571,Z6070,Z1571,Z1571⟩,⟨Z2665,(R Z7588 u28 28),Z2665,Z2665⟩⟩,⟨⟨Z294,(R Z4011 u106 106),Z294,Z294⟩,⟨(R u84 Z999 84),(R Z5370 u102 102),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u36 Z1773 36),Z6786,(R u36 Z1773 36),(R u36 Z1773 36)⟩,Z2865⟩,⟨⟨Z456,(R Z4571 u106 106),Z456,Z456⟩,⟨(R u71 Z1165 71),(R Z5606 u102 102),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u57 Z2089 57),(R Z6954 u104 104),(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u121 Z3060 121)⟩,⟨⟨Z593,(R Z4863 u106 106),Z593,Z593⟩,⟨(R Z1365 u28 28),(R Z5765 u106 106),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R Z2425 u48 48),(R Z7243 u104 104),(R Z2425 u48 48),(R Z2425 u48 48)⟩,Z3413⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3722,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u1 Z823 1),Z5244,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u93 Z1595 93),(R Z6362 u28 28),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R (R Z2743 u54 54) u61 61),(R (R Z7647 u28 28) u104 104),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z322 71),Z4119,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1044 u29 29),Z5403,(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R u52 (R u36 Z1830 36) 52),(R (R Z6843 u28 28) u104 104),(R u52 (R u36 Z1830 36) 52),(R u52 (R u36 Z1830 36) 52)⟩,Z2908⟩,⟨⟨Z499,Z4691,Z499,Z499⟩,⟨(R Z1205 u20 20),Z5645,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2207,(R Z6993 u28 28),Z2207,Z2207⟩,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨Z654,Z4931,Z654,Z654⟩,⟨Z1421,(R Z5787 u106 106),Z1421,Z1421⟩,⟨Z2453,(R Z7322 u28 28),Z2453,Z2453⟩,Z3458⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3806,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z882,(R Z5275 u106 106),Z882,Z882⟩,⟨Z1652,(R Z6542 u28 28),Z1652,Z1652⟩,⟨(R u126 Z2807 126),(R Z7734 u28 28),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u7 Z340 7),Z4291,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5460 u102 102),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R Z1920 u102 102),Z6888,(R Z1920 u102 102),(R Z1920 u102 102)⟩,(R u121 Z2952 121)⟩,⟨⟨Z543,Z4776,Z543,Z543⟩,⟨(R u84 Z1227 84),(R Z5724 u102 102),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2235,(R Z7063 u104 104),Z2235,Z2235⟩,(R u126 Z3301 126)⟩,⟨⟨Z705,Z4962,Z705,Z705⟩,⟨(R u84 Z1437 84),Z5827,(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R u121 Z2548 121),(R (R Z7448 u28 28) u104 104),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3522⟩⟩,⟨⟨⟨Z194,Z3861,Z194,Z194⟩,⟨Z910,Z5321,Z910,Z910⟩,⟨(R u65 Z1701 65),Z6737,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2848,Z7781,Z2848,Z2848⟩⟩,⟨⟨(R u1 Z402 1),(R (R Z4516 u102 102) u106 106),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1127,Z5485,Z1127,Z1127⟩,⟨(R u7 Z1990 7),Z6911,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u57 Z3022 57)⟩,⟨⟨Z577,(R Z4827 u102 102),Z577,Z577⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5747 u102 102),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R (R Z2342 u110 110) u125 125),Z7146,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3339⟩,⟨⟨(R u71 Z745 71),(R Z5013 u106 106),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R u93 Z1498 93) u125 125),Z5869,(R (R u93 Z1498 93) u125 125),(R (R u93 Z1498 93) u125 125)⟩,⟨(R u52 Z2623 52),(R Z7523 u28 28),(R u52 Z2623 52),(R u52 Z2623 52)⟩,Z3569⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3579,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z758,(R Z5019 u106 106),Z758,Z758⟩,⟨(R u126 (R u93 Z1536 93) 126),Z5982,(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨Z2652,Z7531,Z2652,Z2652⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3880,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z940 u20 20),(R Z5342 u106 106),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u36 Z1714 36),(R Z6743 u104 104),(R u36 Z1714 36),(R u36 Z1714 36)⟩,⟨Z2853,(R Z7809 u104 104),Z2853,Z2853⟩⟩,⟨⟨(R u65 Z424 65),(R Z4535 u102 102),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u7 Z1137 7),Z5498,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1997 7),(R Z6927 u104 104),(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u57 Z3033 57)⟩,⟨⟨(R u108 Z582 108),(R Z4850 u102 102),(R u108 Z582 108),(R u108 Z582 108)⟩,⟨Z1322,(R Z5752 u102 102),Z1322,Z1322⟩,⟨(R u62 (R u46 Z2356 46) 62),(R Z7178 u28 28),(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,Z3372⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3670,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z798,Z5199,Z798,Z798⟩,⟨(R u93 Z1580 93),Z6138,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u52 (R u36 Z2672 36) 52),(R Z7594 u28 28),(R u52 (R u36 Z2672 36) 52),(R u52 (R u36 Z2672 36) 52)⟩⟩,⟨⟨(R u7 Z303 7),Z4071,(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R u84 Z1008 84),(R Z5376 u106 106),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R Z1813 u100 100),(R Z6808 u28 28),(R Z1813 u100 100),(R Z1813 u100 100)⟩,Z2873⟩,⟨⟨Z472,(R Z4587 u106 106),Z472,Z472⟩,⟨(R u71 Z1174 71),(R Z5613 u106 106),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2121 121),Z6962,(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R Z3119 u116 116)⟩,⟨⟨(R u93 Z628 93),Z4889,(R u93 Z628 93),(R u93 Z628 93)⟩,⟨Z1375,(R Z5776 u106 106),Z1375,Z1375⟩,⟨(R u112 Z2431 112),(R (R Z7252 u28 28) u104 104),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3427⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3763,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u65 Z845 65),(R Z5262 u102 102),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1614,Z6406,Z1614,Z1614⟩,⟨Z2755,(R Z7691 u28 28),Z2755,Z2755⟩⟩,⟨⟨(R u71 Z329 71),Z4221,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1056,Z5410,Z1056,Z1056⟩,⟨Z1877,Z6856,Z1877,Z1877⟩,(R (R Z2929 u104 104) u116 116)⟩,⟨⟨Z518,(R Z4740 u102 102),Z518,Z518⟩,⟨(R u84 Z1213 84),(R (R Z5711 u102 102) u106 106),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u108 Z2217 108),Z7001,(R u108 Z2217 108),(R u108 Z2217 108)⟩,Z3255⟩,⟨⟨Z679,(R Z4942 u106 106),Z679,Z679⟩,⟨Z1426,Z5794,Z1426,Z1426⟩,⟨(R u112 (R (R Z2504 u104 104) u110 110) 112),Z7345,(R u112 (R (R Z2504 u104 104) u110 110) 112),(R u112 (R (R Z2504 u104 104) u110 110) 112)⟩,Z3473⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3826,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z892 84),Z5287,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1657,(R Z6610 u104 104),Z1657,Z1657⟩,⟨Z2825,(R Z7747 u28 28),Z2825,Z2825⟩⟩,⟨⟨(R u71 Z362 71),(R Z4331 u106 106),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1106,(R Z5465 u106 106),Z1106,Z1106⟩,⟨(R u46 Z1926 46),Z6893,(R u46 Z1926 46),(R u46 Z1926 46)⟩,(R u121 Z2961 121)⟩,⟨⟨Z548,(R Z4788 u102 102),Z548,Z548⟩,⟨(R u57 Z1250 57),(R Z5730 u102 102),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u112 (R u108 Z2287 108) 112),Z7084,(R u112 (R u108 Z2287 108) 112),(R u112 (R u108 Z2287 108) 112)⟩,(R u126 (R u112 Z3306 112) 126)⟩,⟨⟨(R u7 Z716 7),Z4985,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u93 Z1475 93),Z5855,(R u93 Z1475 93),(R u93 Z1475 93)⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z7474 u104 104),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3531⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3613,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z779,Z5033,Z779,Z779⟩,⟨(R u126 Z1544 126),(R Z6010 u104 104),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2658,(R Z7547 u104 104),Z2658,Z2658⟩⟩,⟨⟨Z247,Z3884,Z247,Z247⟩,⟨(R u84 Z948 84),Z5350,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1729,Z6757,Z1729,Z1729⟩,Z2857⟩,⟨⟨(R u65 Z431 65),(R Z4551 u102 102),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u7 Z1145 7),Z5506,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2021 71),(R Z6936 u28 28),(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u121 Z3047 121)⟩,⟨⟨Z586,(R Z4855 u102 102),Z586,Z586⟩,⟨Z1339,(R Z5757 u106 106),Z1339,Z1339⟩,⟨(R u62 (R u46 Z2368 46) 62),Z7199,(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,Z3378⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3708,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u112 Z802 112),(R Z5212 u106 106),(R u112 Z802 112),(R u112 Z802 112)⟩,⟨Z1584,(R Z6194 u28 28),Z1584,Z1584⟩,⟨(R u52 (R u36 Z2680 36) 52),(R Z7607 u104 104),(R u52 (R u36 Z2680 36) 52),(R u52 (R u36 Z2680 36) 52)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4083 u106 106),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R (R u84 Z1018 84) u116 116),(R Z5380 u106 106),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1817,Z6831,Z1817,Z1817⟩,Z2877⟩,⟨⟨Z483,Z4626,Z483,Z483⟩,⟨Z1184,Z5619,Z1184,Z1184⟩,⟨(R u121 Z2128 121),Z6975,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u126 Z3204 126)⟩,⟨⟨(R u93 Z635 93),Z4895,(R u93 Z635 93),(R u93 Z635 93)⟩,⟨Z1386,(R Z5780 u106 106),Z1386,Z1386⟩,⟨(R u112 Z2435 112),(R Z7267 u104 104),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3437⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3780,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u65 Z853 65),(R Z5267 u102 102),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1634,Z6446,Z1634,Z1634⟩,⟨(R Z2766 u125 125),Z7705,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u71 Z333 71),Z4256,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1072,Z5417,Z1072,Z1072⟩,⟨Z1895,(R Z6864 u104 104),Z1895,Z1895⟩,(R u57 Z2941 57)⟩,⟨⟨Z525,Z4746,Z525,Z525⟩,⟨(R u84 Z1220 84),(R (R Z5715 u102 102) u106 106),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u108 Z2223 108),(R Z7011 u104 104),(R u108 Z2223 108),(R u108 Z2223 108)⟩,(R Z3259 u125 125)⟩,⟨⟨Z690,Z4949,Z690,Z690⟩,⟨Z1430,Z5810,Z1430,Z1430⟩,⟨(R u57 Z2518 57),(R Z7372 u104 104),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3498⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3835,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z902 84),Z5305,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u1 Z1672 1),Z6717,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2830,(R Z7756 u28 28),Z2830,Z2830⟩⟩,⟨⟨(R u71 Z368 71),Z4364,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1115,(R Z5470 u106 106),Z1115,Z1115⟩,⟨Z1937,Z6898,Z1937,Z1937⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨(R (R Z570 u28 28) u44 44),Z4794,(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,⟨(R u121 Z1271 121),(R Z5740 u102 102),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u46 Z2297 46),(R Z7128 u28 28),(R u46 Z2297 46),(R u46 Z2297 46)⟩,Z3323⟩,⟨⟨(R u7 Z723 7),(R Z5004 u102 102),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u93 Z1484 93),Z5860,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R Z2608 u116 116),(R Z7502 u28 28),(R Z2608 u116 116),(R Z2608 u116 116)⟩,Z3547⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3617,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z785,Z5047,Z785,Z785⟩,⟨Z1558,Z6050,Z1558,Z1558⟩,⟨(R Z2662 u116 116),(R Z7578 u28 28),(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨Z284,(R Z4005 u102 102),Z284,Z284⟩,⟨Z969,(R Z5367 u102 102),Z969,Z969⟩,⟨(R (R Z1763 u102 102) u106 106),Z6782,(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,Z2862⟩,⟨⟨Z452,(R Z4560 u106 106),Z452,Z452⟩,⟨(R u71 Z1158 71),(R Z5599 u102 102),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2054 u48 48),Z6948,(R Z2054 u48 48),(R Z2054 u48 48)⟩,(R u121 Z3057 121)⟩,⟨⟨(R u108 Z590 108),(R Z4859 u106 106),(R u108 Z590 108),(R u108 Z590 108)⟩,⟨(R Z1362 u28 28),(R Z5762 u106 106),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2418,(R Z7217 u28 28),Z2418,Z2418⟩,Z3386⟩⟩,⟨⟨⟨Z35,Z3716,Z35,Z35⟩,⟨Z811,(R Z5236 u102 102),Z811,Z811⟩,⟨(R u93 Z1591 93),Z6350,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2735,(R Z7638 u104 104),Z2735,Z2735⟩⟩,⟨⟨(R u71 Z318 71),Z4099,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R u84 Z1022 84) u116 116),Z5388,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R u52 (R u36 Z1824 36) 52),(R Z6839 u28 28),(R u52 (R u36 Z1824 36) 52),(R u52 (R u36 Z1824 36) 52)⟩,Z2888⟩,⟨⟨(R Z491 u106 106),Z4679,(R Z491 u106 106),(R Z491 u106 106)⟩,⟨Z1197,Z5641,Z1197,Z1197⟩,⟨(R (R Z2160 u44 44) u58 58),Z6985,(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,Z3211⟩,⟨⟨Z647,Z4921,Z647,Z647⟩,⟨Z1391,(R Z5784 u106 106),Z1391,Z1391⟩,⟨Z2440,(R Z7297 u28 28),Z2440,Z2440⟩,Z3447⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3801,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z864,(R Z5272 u106 106),Z864,Z864⟩,⟨Z1640,Z6502,Z1640,Z1640⟩,⟨(R Z2771 u125 125),(R Z7724 u104 104),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4276 u106 106),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1082,(R Z5456 u102 102),Z1082,Z1082⟩,⟨Z1911,Z6885,Z1911,Z1911⟩,(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨⟨Z538,Z4768,Z538,Z538⟩,⟨Z1224,(R Z5720 u102 102),Z1224,Z1224⟩,⟨Z2230,Z7045,Z2230,Z2230⟩,(R u126 Z3292 126)⟩,⟨⟨(R Z702 u110 110),(R Z4956 u106 106),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨(R u84 Z1434 84),Z5823,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R u121 Z2542 121),(R Z7444 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3505⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3858,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u84 Z906 84),(R Z5316 u102 102),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u65 Z1695 65),Z6723,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2842,(R Z7771 u104 104),Z2842,Z2842⟩⟩,⟨⟨(R u1 Z392 1),Z4460,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1124,Z5480,Z1124,Z1124⟩,⟨(R u7 Z1984 7),Z6906,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u57 Z3019 57)⟩,⟨⟨Z574,(R Z4802 u102 102),Z574,Z574⟩,⟨(R u121 (R u93 Z1279 93) 121),(R Z5744 u102 102),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨Z2334,(R (R Z7132 u28 28) u104 104),Z2334,Z2334⟩,Z3333⟩,⟨⟨(R u71 Z739 71),(R Z5009 u102 102),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R (R u93 Z1495 93) u125 125),Z5866,(R (R u93 Z1495 93) u125 125),(R (R u93 Z1495 93) u125 125)⟩,⟨Z2613,(R Z7512 u28 28),Z2613,Z2613⟩,Z3564⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3645,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u112 Z794 112),Z5054,(R u112 Z794 112),(R u112 Z794 112)⟩,⟨Z1572,(R Z6082 u104 104),Z1572,Z1572⟩,⟨(R u52 Z2667 52),(R Z7589 u28 28),(R u52 Z2667 52),(R u52 Z2667 52)⟩⟩,⟨⟨(R Z295 u102 102),Z4025,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u84 Z1001 84),(R Z5371 u102 102),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1791,(R Z6788 u104 104),Z1791,Z1791⟩,Z2866⟩,⟨⟨Z459,(R Z4575 u106 106),Z459,Z459⟩,⟨(R u71 Z1167 71),(R Z5608 u106 106),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u57 Z2095 57),Z6958,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3071⟩,⟨⟨(R Z620 u29 29),(R Z4864 u106 106),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨(R Z1366 u28 28),(R Z5766 u106 106),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2427,(R Z7248 u28 28),Z2427,Z2427⟩,Z3415⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3724,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u1 Z825 1),Z5245,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1597,Z6370,Z1597,Z1597⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z7649 u28 28),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z324 71),Z4191,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1046,Z5405,Z1046,Z1046⟩,⟨(R u36 Z1831 36),(R Z6847 u28 28),(R u36 Z1831 36),(R u36 Z1831 36)⟩,Z2913⟩,⟨⟨Z503,Z4711,Z503,Z503⟩,⟨(R Z1207 u20 20),Z5647,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R Z2210 u44 44),(R Z6994 u28 28),(R Z2210 u44 44),(R Z2210 u44 44)⟩,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨Z657,Z4933,Z657,Z657⟩,⟨(R u84 Z1422 84),(R Z5788 u106 106),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u112 (R u108 Z2486 108) 112),Z7324,(R u112 (R u108 Z2486 108) 112),(R u112 (R u108 Z2486 108) 112)⟩,Z3469⟩⟩,⟨⟨⟨Z87,Z3809,Z87,Z87⟩,⟨Z884,(R Z5276 u106 106),Z884,Z884⟩,⟨Z1653,(R (R Z6550 u28 28) u104 104),Z1653,Z1653⟩,⟨(R u126 Z2809 126),(R (R Z7736 u28 28) u104 104),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u7 Z341 7),Z4303,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5461 u102 102),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R Z1921 u102 102),Z6889,(R Z1921 u102 102),(R Z1921 u102 102)⟩,(R u121 Z2953 121)⟩,⟨⟨Z544,Z4778,Z544,Z544⟩,⟨Z1228,(R Z5726 u102 102),Z1228,Z1228⟩,⟨Z2241,Z7071,Z2241,Z2241⟩,(R u126 (R u112 Z3302 112) 126)⟩,⟨⟨(R u7 Z707 7),Z4963,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u84 Z1438 84),Z5828,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u121 Z2550 121),(R Z7456 u104 104),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3524⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3864,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z915,Z5322,Z915,Z915⟩,⟨(R u65 Z1703 65),(R Z6738 u28 28),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2849,(R Z7782 u104 104),Z2849,Z2849⟩⟩,⟨⟨(R u65 Z415 65),(R Z4523 u102 102),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1128,Z5486,Z1128,Z1128⟩,⟨(R u7 Z1992 7),(R Z6912 u104 104),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u57 Z3029 57)⟩,⟨⟨Z578,(R Z4828 u106 106),Z578,Z578⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5748 u102 102),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z7147 u104 104),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3341⟩,⟨⟨(R u71 Z746 71),(R Z5015 u106 106),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R u93 Z1499 93) u125 125),Z5871,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨Z2626,(R Z7524 u28 28),Z2626,Z2626⟩,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3609,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z764,(R Z5020 u106 106),Z764,Z764⟩,⟨(R u126 Z1539 126),(R Z5990 u28 28),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2655,(R Z7534 u104 104),Z2655,Z2655⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3881,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z942 u20 20),Z5346,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u36 Z1723 36),Z6753,(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨Z2854,Z7831,Z2854,Z2854⟩⟩,⟨⟨(R u65 Z427 65),(R Z4539 u102 102),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u7 Z1139 7),Z5500,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2016 71),Z6931,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u57 Z3034 57)⟩,⟨⟨Z583,(R Z4851 u102 102),Z583,Z583⟩,⟨Z1336,(R Z5753 u106 106),Z1336,Z1336⟩,⟨(R u62 (R u46 Z2358 46) 62),Z7191,(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,Z3373⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3691,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u112 Z799 112),Z5205,(R u112 Z799 112),(R u112 Z799 112)⟩,⟨(R u93 Z1581 93),Z6178,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u52 (R u36 Z2674 36) 52),(R Z7596 u28 28),(R u52 (R u36 Z2674 36) 52),(R u52 (R u36 Z2674 36) 52)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4079 u102 102),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u84 Z1010 84),(R Z5377 u106 106),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R Z1814 u100 100),(R Z6813 u104 104),(R Z1814 u100 100),(R Z1814 u100 100)⟩,Z2874⟩,⟨⟨Z477,Z4599,Z477,Z477⟩,⟨(R u71 Z1175 71),(R Z5614 u106 106),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 Z2123 121),Z6971,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u126 Z3200 126)⟩,⟨⟨Z629,Z4890,Z629,Z629⟩,⟨Z1378,(R Z5777 u106 106),Z1378,Z1378⟩,⟨(R u112 Z2432 112),(R Z7254 u28 28),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3430⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3775,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u65 Z847 65),(R Z5263 u102 102),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z6410 u28 28),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2757,(R Z7696 u28 28),Z2757,Z2757⟩⟩,⟨⟨(R u71 Z330 71),Z4231,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u93 Z1058 93),Z5411,(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨Z1879,Z6857,Z1879,Z1879⟩,(R (R Z2930 u104 104) u116 116)⟩,⟨⟨Z519,(R Z4741 u106 106),Z519,Z519⟩,⟨(R u84 Z1215 84),(R (R Z5712 u102 102) u106 106),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u108 Z2219 108),Z7002,(R u108 Z2219 108),(R u108 Z2219 108)⟩,Z3256⟩,⟨⟨Z680,Z4943,Z680,Z680⟩,⟨Z1427,Z5804,Z1427,Z1427⟩,⟨Z2507,(R Z7354 u28 28),Z2507,Z2507⟩,Z3475⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3829,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z894 84),Z5298,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1658,(R Z6634 u104 104),Z1658,Z1658⟩,⟨Z2826,(R (R Z7749 u28 28) u104 104),Z2826,Z2826⟩⟩,⟨⟨(R u71 Z363 71),Z4339,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1109,(R Z5467 u106 106),Z1109,Z1109⟩,⟨Z1928,Z6894,Z1928,Z1928⟩,(R u121 Z2962 121)⟩,⟨⟨Z551,(R Z4789 u106 106),Z551,Z551⟩,⟨(R u121 Z1265 121),(R Z5731 u102 102),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u108 (R (R Z2292 u100 100) u106 106) 108),Z7087,(R u108 (R (R Z2292 u100 100) u106 106) 108),(R u108 (R (R Z2292 u100 100) u106 106) 108)⟩,Z3317⟩,⟨⟨(R u7 Z719 7),Z4988,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u93 Z1476 93),Z5856,(R u93 Z1476 93),(R u93 Z1476 93)⟩,⟨Z2596,Z7489,Z2596,Z2596⟩,Z3534⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3614,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z780 u48 48),Z5043,(R Z780 u48 48),(R Z780 u48 48)⟩,⟨(R u126 Z1545 126),Z6026,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2659,(R Z7558 u104 104),Z2659,Z2659⟩⟩,⟨⟨Z268,Z3885,Z268,Z268⟩,⟨(R u84 Z950 84),(R (R Z5363 u102 102) u106 106),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R (R (R Z1759 u100 100) u102 102) u106 106),(R Z6759 u104 104),(R (R (R Z1759 u100 100) u102 102) u106 106),(R (R (R Z1759 u100 100) u102 102) u106 106)⟩,Z2858⟩,⟨⟨Z436,(R Z4553 u106 106),Z436,Z436⟩,⟨(R u7 Z1146 7),Z5507,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2022 71),Z6939,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u121 Z3048 121)⟩,⟨⟨(R u108 Z587 108),(R Z4856 u102 102),(R u108 Z587 108),(R u108 Z587 108)⟩,⟨Z1340,(R Z5758 u106 106),Z1340,Z1340⟩,⟨Z2401,Z7203,Z2401,Z2401⟩,Z3382⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3712,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u112 Z803 112),Z5214,(R u112 Z803 112),(R u112 Z803 112)⟩,⟨Z1585,Z6294,Z1585,Z1585⟩,⟨(R u52 (R u36 Z2683 36) 52),(R Z7624 u104 104),(R u52 (R u36 Z2683 36) 52),(R u52 (R u36 Z2683 36) 52)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4084 u106 106),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R u84 Z1019 84) u116 116),(R Z5381 u106 106),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R u36 Z1819 36),Z6832,(R u36 Z1819 36),(R u36 Z1819 36)⟩,Z2878⟩,⟨⟨(R Z488 u106 106),Z4627,(R Z488 u106 106),(R Z488 u106 106)⟩,⟨Z1186,Z5626,Z1186,Z1186⟩,⟨(R Z2131 u106 106),(R Z6977 u104 104),(R Z2131 u106 106),(R Z2131 u106 106)⟩,(R u126 Z3206 126)⟩,⟨⟨(R u93 Z637 93),Z4898,(R u93 Z637 93),(R u93 Z637 93)⟩,⟨Z1388,(R Z5781 u106 106),Z1388,Z1388⟩,⟨(R u112 Z2437 112),(R Z7278 u104 104),(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3439⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3783,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u65 Z854 65),(R Z5268 u106 106),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1635,Z6450,Z1635,Z1635⟩,⟨(R Z2767 u125 125),(R Z7707 u104 104),(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨Z334,(R Z4269 u102 102),Z334,Z334⟩,⟨Z1076,(R Z5432 u102 102),Z1076,Z1076⟩,⟨Z1897,(R Z6869 u104 104),Z1897,Z1897⟩,(R u57 Z2945 57)⟩,⟨⟨Z526,Z4748,Z526,Z526⟩,⟨(R u84 Z1221 84),(R (R Z5716 u102 102) u106 106),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u108 Z2224 108),(R Z7017 u104 104),(R u108 Z2224 108),(R u108 Z2224 108)⟩,(R Z3260 u125 125)⟩,⟨⟨Z692,Z4950,Z692,Z692⟩,⟨(R u84 Z1431 84),Z5814,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u121 Z2535 121),Z7399,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3500⟩⟩,⟨⟨⟨Z141,Z3837,Z141,Z141⟩,⟨(R u84 Z903 84),Z5310,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u65 Z1689 65),Z6719,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2836,(R (R Z7760 u28 28) u104 104),Z2836,Z2836⟩⟩,⟨⟨(R Z386 u104 104),(R Z4427 u102 102),(R Z386 u104 104),(R Z386 u104 104)⟩,⟨Z1118,(R Z5471 u106 106),Z1118,Z1118⟩,⟨(R u46 Z1942 46),Z6900,(R u46 Z1942 46),(R u46 Z1942 46)⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z4796,(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨(R u121 (R u93 Z1274 93) 121),(R Z5741 u102 102),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨(R u46 Z2304 46),(R Z7129 u28 28),(R u46 Z2304 46),(R u46 Z2304 46)⟩,Z3325⟩,⟨⟨(R u7 Z725 7),(R Z5006 u102 102),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u93 Z1485 93),Z5861,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R Z2610 u116 116),Z7503,(R Z2610 u116 116),(R Z2610 u116 116)⟩,Z3548⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3619,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z787,Z5048,Z787,Z787⟩,⟨Z1559,Z6054,Z1559,Z1559⟩,⟨(R Z2663 u116 116),Z7580,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨Z287,(R Z4007 u102 102),Z287,Z287⟩,⟨(R u84 Z997 84),(R Z5368 u102 102),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R (R (R Z1764 u100 100) u102 102) u106 106),(R Z6783 u28 28),(R (R (R Z1764 u100 100) u102 102) u106 106),(R (R (R Z1764 u100 100) u102 102) u106 106)⟩,Z2863⟩,⟨⟨Z453,(R Z4565 u106 106),Z453,Z453⟩,⟨(R u71 Z1161 71),(R Z5600 u102 102),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2083,(R Z6949 u28 28),Z2083,Z2083⟩,(R u121 Z3058 121)⟩,⟨⟨(R u108 Z591 108),(R Z4860 u106 106),(R u108 Z591 108),(R u108 Z591 108)⟩,⟨(R Z1363 u28 28),(R Z5763 u106 106),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2420,(R Z7222 u104 104),Z2420,Z2420⟩,Z3388⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3718,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u1 Z814 1),(R Z5237 u106 106),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u93 Z1592 93),Z6354,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z7644 u28 28),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z320 71),Z4107,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1023,Z5391,Z1023,Z1023⟩,⟨(R u36 Z1825 36),(R Z6840 u28 28),(R u36 Z1825 36),(R u36 Z1825 36)⟩,(R u52 Z2897 52)⟩,⟨⟨(R Z492 u106 106),Z4681,(R Z492 u106 106),(R Z492 u106 106)⟩,⟨Z1202,Z5642,Z1202,Z1202⟩,⟨Z2189,Z6986,Z2189,Z2189⟩,Z3231⟩,⟨⟨Z652,(R Z4926 u102 102),Z652,Z652⟩,⟨Z1392,(R Z5785 u106 106),Z1392,Z1392⟩,⟨Z2444,(R Z7302 u104 104),Z2444,Z2444⟩,Z3449⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3803,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z869,(R Z5273 u106 106),Z869,Z869⟩,⟨Z1641,(R Z6534 u28 28),Z1641,Z1641⟩,⟨(R u126 Z2800 126),(R Z7726 u104 104),(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u7 Z338 7),Z4283,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1088,(R Z5458 u102 102),Z1088,Z1088⟩,⟨Z1914,Z6886,Z1914,Z1914⟩,(R u121 Z2949 121)⟩,⟨⟨Z540,(R Z4773 u102 102),Z540,Z540⟩,⟨(R u84 Z1225 84),(R Z5722 u102 102),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2233,(R Z7048 u104 104),Z2233,Z2233⟩,(R u126 (R u112 Z3293 112) 126)⟩,⟨⟨(R Z703 u110 110),Z4960,(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R u84 Z1435 84),Z5825,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u121 Z2544 121),(R Z7445 u28 28),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3506⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3859,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z907,(R Z5317 u106 106),Z907,Z907⟩,⟨(R u65 Z1698 65),Z6725,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2843,Z7775,Z2843,Z2843⟩⟩,⟨⟨(R u1 Z396 1),Z4465,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1125,Z5482,Z1125,Z1125⟩,⟨(R u7 Z1986 7),(R Z6907 u28 28),(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u57 Z3020 57)⟩,⟨⟨Z575,(R Z4803 u106 106),Z575,Z575⟩,⟨(R u121 (R u93 Z1280 93) 121),(R Z5745 u102 102),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨Z2336,(R Z7134 u28 28),Z2336,Z2336⟩,Z3335⟩,⟨⟨(R u71 Z740 71),(R Z5010 u102 102),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R (R u93 Z1496 93) u125 125),Z5867,(R (R u93 Z1496 93) u125 125),(R (R u93 Z1496 93) u125 125)⟩,⟨(R u52 Z2619 52),Z7514,(R u52 Z2619 52),(R u52 Z2619 52)⟩,Z3566⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3649,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z795,Z5056,Z795,Z795⟩,⟨(R Z1577 u29 29),Z6114,(R Z1577 u29 29),(R Z1577 u29 29)⟩,⟨(R u52 Z2668 52),(R Z7590 u28 28),(R u52 Z2668 52),(R u52 Z2668 52)⟩⟩,⟨⟨(R Z296 u102 102),Z4055,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u84 Z1002 84),(R Z5372 u102 102),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1803,Z6794,Z1803,Z1803⟩,Z2868⟩,⟨⟨Z462,(R Z4579 u106 106),Z462,Z462⟩,⟨(R u71 Z1169 71),(R Z5609 u106 106),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u57 Z2097 57),Z6959,(R u57 Z2097 57),(R u57 Z2097 57)⟩,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩,⟨⟨Z621,(R Z4865 u106 106),Z621,Z621⟩,⟨Z1368,(R Z5767 u106 106),Z1368,Z1368⟩,⟨(R u112 Z2428 112),(R Z7249 u28 28),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3422⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3754,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u1 Z827 1),(R (R Z5258 u102 102) u106 106),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1598,Z6374,Z1598,Z1598⟩,⟨Z2746,(R Z7651 u28 28),Z2746,Z2746⟩⟩,⟨⟨(R u71 Z325 71),Z4195,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1049 u29 29),Z5406,(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R u52 (R u36 Z1834 36) 52),Z6848,(R u52 (R u36 Z1834 36) 52),(R u52 (R u36 Z1834 36) 52)⟩,(R (R Z2925 u104 104) u116 116)⟩,⟨⟨Z512,Z4734,Z512,Z512⟩,⟨(R u84 Z1209 84),Z5650,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R Z2212 u44 44),(R Z6995 u28 28),(R Z2212 u44 44),(R Z2212 u44 44)⟩,(R Z3237 u61 61)⟩,⟨⟨Z663,Z4937,Z663,Z663⟩,⟨Z1423,Z5790,Z1423,Z1423⟩,⟨(R u112 (R u108 Z2487 108) 112),Z7326,(R u112 (R u108 Z2487 108) 112),(R u112 (R u108 Z2487 108) 112)⟩,Z3470⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3823,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z887 u20 20),Z5277,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1654,(R Z6558 u28 28),Z1654,Z1654⟩,⟨(R u126 Z2813 126),(R Z7741 u28 28),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u7 Z342 7),Z4308,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5462 u102 102),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R Z1922 u102 102),Z6890,(R Z1922 u102 102),(R Z1922 u102 102)⟩,(R u121 Z2955 121)⟩,⟨⟨Z545,Z4780,Z545,Z545⟩,⟨Z1232,(R Z5727 u102 102),Z1232,Z1232⟩,⟨(R u112 (R u108 Z2274 108) 112),(R Z7072 u28 28),(R u112 (R u108 Z2274 108) 112),(R u112 (R u108 Z2274 108) 112)⟩,(R u126 Z3303 126)⟩,⟨⟨(R u7 Z710 7),Z4965,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u84 Z1440 84),Z5829,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u121 Z2551 121),Z7461,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3527⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3866,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z917,Z5324,Z917,Z917⟩,⟨(R u65 Z1704 65),Z6740,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2850,(R Z7790 u104 104),Z2850,Z2850⟩⟩,⟨⟨(R u65 Z418 65),(R Z4524 u102 102),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1129,Z5494,Z1129,Z1129⟩,⟨(R u7 Z1993 7),Z6919,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u57 Z3030 57)⟩,⟨⟨(R u108 Z579 108),Z4832,(R u108 Z579 108),(R u108 Z579 108)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5749 u102 102),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z7153 u104 104),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3351⟩,⟨⟨(R u71 Z748 71),(R Z5016 u106 106),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u126 (R u93 Z1530 93) 126),Z5872,(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨Z2629,(R Z7525 u28 28),Z2629,Z2629⟩,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3611,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z770,Z5023,Z770,Z770⟩,⟨(R u126 Z1541 126),Z5998,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2656,Z7539,Z2656,Z2656⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3882,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z943,Z5347,Z943,Z943⟩,⟨(R u36 Z1724 36),(R Z6754 u28 28),(R u36 Z1724 36),(R u36 Z1724 36)⟩,Z2855⟩,⟨⟨(R u65 Z428 65),(R Z4543 u102 102),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u7 Z1141 7),Z5501,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2018 71),Z6933,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u121 Z3045 121)⟩,⟨⟨Z584,(R Z4853 u102 102),Z584,Z584⟩,⟨Z1337,(R Z5755 u106 106),Z1337,Z1337⟩,⟨(R u62 (R u46 Z2365 46) 62),(R Z7192 u28 28),(R u62 (R u46 Z2365 46) 62),(R u62 (R u46 Z2365 46) 62)⟩,Z3375⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3696,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u112 Z800 112),Z5206,(R u112 Z800 112),(R u112 Z800 112)⟩,⟨(R u93 Z1582 93),Z6182,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u52 Z2677 52),Z7597,(R u52 Z2677 52),(R u52 Z2677 52)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4080 u102 102),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u84 Z1013 84),(R Z5378 u106 106),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R Z1815 u100 100),Z6818,(R Z1815 u100 100),(R Z1815 u100 100)⟩,Z2875⟩,⟨⟨Z478,Z4601,Z478,Z478⟩,⟨Z1177,(R Z5615 u106 106),Z1177,Z1177⟩,⟨(R u121 Z2125 121),(R Z6972 u28 28),(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u126 Z3201 126)⟩,⟨⟨(R u93 Z631 93),Z4891,(R u93 Z631 93),(R u93 Z631 93)⟩,⟨Z1379,(R Z5778 u106 106),Z1379,Z1379⟩,⟨(R u112 Z2433 112),(R Z7260 u104 104),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3433⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3776,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u65 Z849 65),(R Z5265 u102 102),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z6418,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2758,Z7697,Z2758,Z2758⟩⟩,⟨⟨(R u71 Z331 71),Z4239,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u93 Z1064 93),Z5415,(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨Z1893,(R Z6858 u104 104),Z1893,Z1893⟩,(R u57 Z2939 57)⟩,⟨⟨Z522,Z4742,Z522,Z522⟩,⟨Z1217,(R (R Z5713 u102 102) u106 106),Z1217,Z1217⟩,⟨(R u108 Z2220 108),(R Z7004 u104 104),(R u108 Z2220 108),(R u108 Z2220 108)⟩,Z3257⟩,⟨⟨Z681,Z4946,Z681,Z681⟩,⟨(R u84 Z1428 84),Z5806,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u57 Z2509 57),(R (R Z7357 u28 28) u104 104),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3491⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3830,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z897,Z5300,Z897,Z897⟩,⟨Z1659,Z6650,Z1659,Z1659⟩,⟨Z2827,(R Z7753 u28 28),Z2827,Z2827⟩⟩,⟨⟨(R u71 Z365 71),Z4347,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1112,(R Z5468 u106 106),Z1112,Z1112⟩,⟨Z1931,Z6895,Z1931,Z1931⟩,(R u121 Z2963 121)⟩,⟨⟨Z557,Z4790,Z557,Z557⟩,⟨(R u121 (R u93 Z1268 93) 121),(R Z5738 u102 102),(R u121 (R u93 Z1268 93) 121),(R u121 (R u93 Z1268 93) 121)⟩,⟨Z2295,(R Z7097 u28 28),Z2295,Z2295⟩,Z3319⟩,⟨⟨(R u7 Z720 7),(R (R Z5002 u102 102) u106 106),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u93 Z1479 93),Z5857,(R u93 Z1479 93),(R u93 Z1479 93)⟩,⟨Z2605,Z7490,Z2605,Z2605⟩,Z3545⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3615,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z782 u48 48),Z5044,(R Z782 u48 48),(R Z782 u48 48)⟩,⟨(R u126 Z1546 126),Z6030,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R Z2660 u116 116),Z7567,(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨Z269,Z3886,Z269,Z269⟩,⟨(R u84 Z952 84),(R Z5364 u102 102),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R (R (R Z1760 u100 100) u102 102) u106 106),Z6771,(R (R (R Z1760 u100 100) u102 102) u106 106),(R (R (R Z1760 u100 100) u102 102) u106 106)⟩,Z2859⟩,⟨⟨Z440,(R Z4555 u106 106),Z440,Z440⟩,⟨(R u7 Z1148 7),Z5508,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2023 71),(R Z6941 u104 104),(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u121 Z3055 121)⟩,⟨⟨(R u108 Z588 108),(R Z4857 u102 102),(R u108 Z588 108),(R u108 Z588 108)⟩,⟨Z1341,(R Z5759 u106 106),Z1341,Z1341⟩,⟨Z2413,Z7204,Z2413,Z2413⟩,Z3384⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3713,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u112 Z804 112),Z5219,(R u112 Z804 112),(R u112 Z804 112)⟩,⟨Z1586,Z6298,Z1586,Z1586⟩,⟨(R u52 (R Z2688 u20 20) 52),(R Z7633 u28 28),(R u52 (R Z2688 u20 20) 52),(R u52 (R Z2688 u20 20) 52)⟩⟩,⟨⟨(R u7 Z316 7),Z4091,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R u84 Z1020 84) u116 116),Z5384,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R u52 (R u36 Z1821 36) 52),Z6833,(R u52 (R u36 Z1821 36) 52),(R u52 (R u36 Z1821 36) 52)⟩,(R u52 Z2884 52)⟩,⟨⟨(R Z489 u106 106),Z4630,(R Z489 u106 106),(R Z489 u106 106)⟩,⟨Z1191,Z5639,Z1191,Z1191⟩,⟨(R u46 Z2141 46),(R Z6982 u28 28),(R u46 Z2141 46),(R u46 Z2141 46)⟩,(R u126 Z3208 126)⟩,⟨⟨Z638,Z4899,Z638,Z638⟩,⟨Z1389,(R Z5782 u106 106),Z1389,Z1389⟩,⟨Z2438,(R Z7284 u104 104),Z2438,Z2438⟩,Z3443⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3793,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u65 Z856 65),(R Z5269 u106 106),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1637,Z6462,Z1637,Z1637⟩,⟨(R Z2769 u125 125),(R Z7713 u104 104),(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4271 u102 102),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1077,(R Z5433 u106 106),Z1077,Z1077⟩,⟨Z1908,(R Z6875 u104 104),Z1908,Z1908⟩,(R u57 Z2946 57)⟩,⟨⟨Z529,Z4749,Z529,Z529⟩,⟨Z1222,(R Z5717 u102 102),Z1222,Z1222⟩,⟨Z2226,Z7042,Z2226,Z2226⟩,(R Z3261 u125 125)⟩,⟨⟨(R Z700 u110 110),Z4951,(R Z700 u110 110),(R Z700 u110 110)⟩,⟨Z1432,Z5815,Z1432,Z1432⟩,⟨(R u121 Z2538 121),Z7411,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3501⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3841,(R u36 Z159 36),(R u36 Z159 36)⟩,⟨(R u84 Z904 84),Z5312,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u65 Z1692 65),Z6720,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2839,(R Z7767 u28 28),Z2839,Z2839⟩⟩,⟨⟨Z387,(R Z4430 u106 106),Z387,Z387⟩,⟨Z1121,(R Z5472 u106 106),Z1121,Z1121⟩,⟨Z1977,Z6903,Z1977,Z1977⟩,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨(R (R Z572 u28 28) u44 44),Z4797,(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨(R u121 Z1276 121),(R Z5742 u102 102),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2310,(R Z7130 u28 28),Z2310,Z2310⟩,Z3326⟩,⟨⟨(R u71 Z733 71),(R Z5007 u102 102),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u93 Z1487 93),Z5862,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2611,Z7504,Z2611,Z2611⟩,Z3550⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3620,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u112 Z788 112),Z5049,(R u112 Z788 112),(R u112 Z788 112)⟩,⟨Z1560,Z6058,Z1560,Z1560⟩,⟨(R Z2664 u116 116),Z7582,(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨Z290,(R Z4009 u106 106),Z290,Z290⟩,⟨(R u84 Z998 84),(R Z5369 u102 102),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1765,Z6785,Z1765,Z1765⟩,Z2864⟩,⟨⟨Z455,(R Z4567 u106 106),Z455,Z455⟩,⟨(R u71 Z1163 71),(R Z5602 u102 102),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u57 Z2086 57),Z6952,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u121 Z3059 121)⟩,⟨⟨(R u108 Z592 108),(R Z4862 u106 106),(R u108 Z592 108),(R u108 Z592 108)⟩,⟨(R Z1364 u28 28),(R Z5764 u106 106),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2423 u48 48),Z7227,(R Z2423 u48 48),(R Z2423 u48 48)⟩,Z3390⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3719,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u1 Z817 1),Z5241,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u93 Z1594 93),Z6358,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z7645 u28 28),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z321 71),Z4111,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1030,Z5392,Z1030,Z1030⟩,⟨(R u52 (R u36 Z1828 36) 52),(R Z6841 u28 28),(R u52 (R u36 Z1828 36) 52),(R u52 (R u36 Z1828 36) 52)⟩,(R (R Z2902 u54 54) u64 64)⟩,⟨⟨Z493,Z4683,Z493,Z493⟩,⟨(R Z1203 u20 20),Z5644,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2202,(R Z6992 u28 28),Z2202,Z2202⟩,(R (R Z3232 u61 61) u64 64)⟩,⟨⟨Z653,(R Z4927 u106 106),Z653,Z653⟩,⟨Z1393,(R Z5786 u106 106),Z1393,Z1393⟩,⟨Z2446,Z7304,Z2446,Z2446⟩,Z3454⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3805,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z881,(R Z5274 u106 106),Z881,Z881⟩,⟨Z1649,(R Z6538 u28 28),Z1649,Z1649⟩,⟨(R u126 Z2803 126),(R Z7733 u28 28),(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u7 Z339 7),Z4289,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1097 u30 30),(R Z5459 u102 102),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R Z1919 u102 102),Z6887,(R Z1919 u102 102),(R Z1919 u102 102)⟩,(R u121 Z2951 121)⟩,⟨⟨Z541,(R Z4774 u106 106),Z541,Z541⟩,⟨(R u84 Z1226 84),(R Z5723 u102 102),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2234,(R Z7058 u28 28),Z2234,Z2234⟩,(R u126 Z3294 126)⟩,⟨⟨(R Z704 u110 110),Z4961,(R Z704 u110 110),(R Z704 u110 110)⟩,⟨Z1436,Z5826,Z1436,Z1436⟩,⟨(R u121 Z2547 121),(R Z7446 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3519⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3860,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z909,Z5318,Z909,Z909⟩,⟨(R u65 Z1700 65),(R Z6726 u104 104),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2847,(R Z7777 u104 104),Z2847,Z2847⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4515 u102 102) u106 106),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1126,Z5483,Z1126,Z1126⟩,⟨(R u7 Z1987 7),Z6909,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u57 Z3021 57)⟩,⟨⟨(R u108 Z576 108),Z4807,(R u108 Z576 108),(R u108 Z576 108)⟩,⟨Z1288,(R Z5746 u102 102),Z1288,Z1288⟩,⟨Z2339,(R Z7140 u104 104),Z2339,Z2339⟩,Z3337⟩,⟨⟨(R u71 Z742 71),(R Z5011 u102 102),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R u93 Z1497 93) u125 125),Z5868,(R (R u93 Z1497 93) u125 125),(R (R u93 Z1497 93) u125 125)⟩,⟨(R u52 Z2620 52),(R Z7517 u104 104),(R u52 Z2620 52),(R u52 Z2620 52)⟩,Z3568⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3661,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z796,(R Z5197 u102 102),Z796,Z796⟩,⟨Z1578,Z6126,Z1578,Z1578⟩,⟨(R u52 (R u36 Z2669 36) 52),(R Z7591 u28 28),(R u52 (R u36 Z2669 36) 52),(R u52 (R u36 Z2669 36) 52)⟩⟩,⟨⟨(R Z297 u102 102),Z4059,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R u84 Z1004 84),(R Z5373 u106 106),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1805,Z6795,Z1805,Z1805⟩,Z2869⟩,⟨⟨Z467,(R Z4582 u106 106),Z467,Z467⟩,⟨(R u71 Z1171 71),(R Z5611 u106 106),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u57 Z2099 57),Z6960,(R u57 Z2099 57),(R u57 Z2099 57)⟩,(R u108 Z3107 108)⟩,⟨⟨(R Z625 u29 29),(R Z4866 u106 106),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨Z1372,(R Z5774 u106 106),Z1372,Z1372⟩,⟨(R u112 Z2429 112),(R Z7250 u28 28),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3424⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3756,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u65 Z840 65),(R Z5259 u102 102),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1604,(R Z6382 u104 104),Z1604,Z1604⟩,⟨Z2748,Z7660,Z2748,Z2748⟩⟩,⟨⟨(R u71 Z326 71),(R Z4211 u102 102),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u93 Z1051 93),Z5407,(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R u52 (R u36 Z1837 36) 52),Z6849,(R u52 (R u36 Z1837 36) 52),(R u52 (R u36 Z1837 36) 52)⟩,(R Z2926 u116 116)⟩,⟨⟨Z514,Z4736,Z514,Z514⟩,⟨Z1210,(R (R Z5708 u102 102) u106 106),Z1210,Z1210⟩,⟨(R Z2213 u44 44),(R (R Z6996 u28 28) u104 104),(R Z2213 u44 44),(R Z2213 u44 44)⟩,Z3246⟩,⟨⟨(R u46 Z665 46),Z4939,(R u46 Z665 46),(R u46 Z665 46)⟩,⟨Z1424,Z5791,Z1424,Z1424⟩,⟨(R u112 Z2490 112),Z7335,(R u112 Z2490 112),(R u112 Z2490 112)⟩,Z3471⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3824,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z889,Z5282,Z889,Z889⟩,⟨Z1655,(R Z6566 u28 28),Z1655,Z1655⟩,⟨(R u126 Z2816 126),(R Z7742 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4327 u102 102),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1103,(R Z5463 u102 102),Z1103,Z1103⟩,⟨Z1923,(R Z6891 u28 28),Z1923,Z1923⟩,(R u121 Z2956 121)⟩,⟨⟨Z546,Z4782,Z546,Z546⟩,⟨Z1235,(R Z5728 u102 102),Z1235,Z1235⟩,⟨(R u112 (R u108 Z2275 108) 112),(R Z7077 u104 104),(R u112 (R u108 Z2275 108) 112),(R u112 (R u108 Z2275 108) 112)⟩,(R u126 (R u112 Z3304 112) 126)⟩,⟨⟨(R u7 Z713 7),(R Z4980 u102 102),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1443,Z5830,Z1443,Z1443⟩,⟨Z2560,(R Z7463 u104 104),Z2560,Z2560⟩,Z3528⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3868,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z932,Z5325,Z932,Z932⟩,⟨Z1706,Z6741,Z1706,Z1706⟩,⟨Z2851,(R Z7798 u104 104),Z2851,Z2851⟩⟩,⟨⟨(R u65 Z421 65),(R Z4529 u102 102),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u7 Z1132 7),Z5496,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1995 7),(R Z6922 u28 28),(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u57 Z3031 57)⟩,⟨⟨Z580,Z4835,Z580,Z580⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5750 u102 102),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z7158 u104 104),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3352⟩,⟨⟨(R u71 Z749 71),(R Z5017 u106 106),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u126 (R u93 Z1533 93) 126),Z5974,(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨Z2632,(R (R Z7526 u28 28) u104 104),Z2632,Z2632⟩,Z3574⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25858 ok25858)
