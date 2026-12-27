import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s31785 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3408241) (lf 155653) (lf 155653)) (node (lf 11879620745) (lf 9150539923744552026166) (lf 11879620745) (lf 11879620745)) (node (lf 44535120437257) (lf 1103492970386636836) (lf 44535120437257) (lf 44535120437257)) (lf 9224435015574619766954)) (node (node (lf 112711552835717) (lf 16107044875) (lf 112711552835717) (lf 112711552835717)) (node (lf 16040468655) (lf 112163608428616) (lf 16040468655) (lf 16040468655)) (node (lf 7449862223) (lf 138001460691006) (lf 7449862223) (lf 7449862223)) (lf 2007267)) (node (node (lf 954862087519223940) (lf 8633913981795782049820) (lf 954862087519223940) (lf 954862087519223940)) (node (lf 34638307581975) (lf 9150593986731289870426) (lf 34638307581975) (lf 34638307581975)) (node (lf 1826967) (lf 855760900920426508) (lf 1826967) (lf 1826967)) (lf 3449251)) (node (node (lf 123158188490904) (lf 8043600170231632674868) (lf 123158188490904) (lf 123158188490904)) (node (lf 105015844192430) (lf 137997836812296) (lf 105015844192430) (lf 105015844192430)) (node (lf 15504007331) (lf 7674728344649111994430) (lf 15504007331) (lf 15504007331)) (lf 3391803))) (node (node (node (lf 106663500726404) (lf 3375485) (lf 106663500726404) (lf 106663500726404)) (node (lf 96218878664867) (lf 9150449853951027707962) (lf 96218878664867) (lf 96218878664867)) (node (lf 99739700883462732043010058) (lf 1103496269055787046) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 110620845065368920025317422)) (node (node (lf 13825851536) (lf 98966247473176) (lf 13825851536) (lf 13825851536)) (node (lf 11216124826914795126800) (lf 9150639012831959007304) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 53331750363153) (lf 1130525566220091472) (lf 53331750363153) (lf 53331750363153)) (lf 958549)) (node (node (lf 10268893321) (lf 136349911810076) (lf 10268893321) (lf 10268893321)) (node (lf 106115288719541) (lf 9150639026026098540640) (lf 106115288719541) (lf 106115288719541)) (node (lf 52232909905947) (lf 8781505953182282924068) (lf 52232909905947) (lf 52232909905947)) (lf 3162383)) (node (node (lf 15235113123) (lf 8633977045384704884788) (lf 15235113123) (lf 15235113123)) (node (lf 1597507) (lf 134702523580428) (lf 1597507) (lf 1597507)) (lf 61029808365607) (lf 3195211))) (node (node (node (lf 1613957) (lf 1026915279751708683) (lf 1613957) (lf 1613957)) (node (lf 26941055131685) (lf 9150611983537613340730) (lf 26941055131685) (lf 26941055131685)) (node (lf 1053962173398221003) (lf 134701583630378) (lf 1053962173398221003) (lf 1053962173398221003)) (lf 62129856716849)) (node (node (lf 1712273) (lf 109961363914776) (lf 1712273) (lf 1712273)) (node (lf 16174817457) (lf 123158993305676) (lf 16174817457) (lf 16174817457)) (node (lf 132505178579089) (lf 7674611221371986198536) (lf 132505178579089) (lf 132505178579089)) (lf 206716307161204)) (node (node (lf 120409073868947) (lf 102266124582956) (lf 120409073868947) (lf 120409073868947)) (node (lf 16711622809) (lf 136354877866086) (lf 16711622809) (lf 16711622809)) (node (lf 12913153249393756454942) (lf 936839987864404006) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3440925)) (node (node (lf 12148056197) (lf 119858847760436) (lf 12148056197) (lf 12148056197)) (node (lf 55531042054213) (lf 1130500273559961622) (lf 55531042054213) (lf 55531042054213)) (lf 1974503) (lf 3490133))) (node (node (node (lf 106507) (lf 1053962166686400519) (lf 106507) (lf 106507)) (node (lf 1062944631225090188) (lf 8634058116775067467840) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 112713566560397) (lf 134702926594110) (lf 112713566560397) (lf 112713566560397)) (lf 132507057660081)) (node (node (lf 14295474323) (lf 9150593950447406153752) (lf 14295474323) (lf 14295474323)) (node (lf 12282388627) (lf 8634085149367948017748) (lf 12282388627) (lf 12282388627)) (node (lf 14295916691) (lf 7453178237092054122508) (lf 14295916691) (lf 14295916691)) (lf 17249018097)) (node (node (lf 4228112411) (lf 8412697176895033917484) (lf 4228112411) (lf 4228112411)) (node (lf 1126004372998013082) (lf 1103473177297993736) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 15101321425) (lf 882809992917844030) (lf 15101321425) (lf 15101321425)) (lf 3309867)) (node (node (lf 12282355879) (lf 9150422830154240180278) (lf 12282355879) (lf 12282355879)) (node (lf 7822338331541218279556) (lf 1130514567479771162) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 61030076801067) (lf 3424613)))) (node (node (node (node (lf 155659) (lf 3539313) (lf 155659) (lf 155659)) (node (lf 1351817) (lf 8634085132875273601078) (lf 1351817) (lf 1351817)) (node (lf 1646789) (lf 134701180977188) (lf 1646789) (lf 1646789)) (lf 15906726093)) (node (node (lf 918828891648401540) (lf 7379472332187444281368) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 12819226791) (lf 8855392028460266979400) (lf 12819226791) (lf 12819226791)) (node (lf 16040730831) (lf 1130514570298343492) (lf 16040730831) (lf 16040730831)) (lf 2023651)) (node (node (lf 10256524826167014998022) (lf 8633977032190565351452) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 105015777091735) (lf 126458467762266) (lf 105015777091735) (lf 105015777091735)) (node (lf 53332287332377) (lf 101165136805910) (lf 53332287332377) (lf 53332287332377)) (lf 3178761)) (node (node (lf 2617548835) (lf 100067638165556) (lf 2617548835) (lf 2617548835)) (node (lf 175926223028272) (lf 1130534357481406472) (lf 175926223028272) (lf 175926223028272)) (node (lf 1876069) (lf 8781587032269226901566) (lf 1876069) (lf 1876069)) (lf 3244351))) (node (node (node (lf 4630585349) (lf 3473789) (lf 4630585349) (lf 4630585349)) (node (lf 129204227498147) (lf 7822338323837052616762) (lf 129204227498147) (lf 129204227498147)) (node (lf 113813212455107) (lf 1130525563401519142) (lf 113813212455107) (lf 113813212455107)) (lf 132507192090855)) (node (node (lf 5435957261) (lf 102264782405656) (lf 5435957261) (lf 5435957261)) (node (lf 106114751783085) (lf 136352864600136) (lf 106114751783085) (lf 106114751783085)) (node (lf 101553901350691461298454544) (lf 134706147213400) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 2007253)) (node (node (lf 12416393353) (lf 9150395803058917769260) (lf 12416393353) (lf 12416393353)) (node (lf 12953526455) (lf 136354475212896) (lf 12953526455) (lf 12953526455)) (node (lf 1558297154224275482) (lf 855785095410728998) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3293455)) (node (node (lf 55528357404677) (lf 8265060178308352278580) (lf 55528357404677) (lf 55528357404677)) (node (lf 14161584323) (lf 1103489670241091596) (lf 14161584323) (lf 14161584323)) (lf 1892579) (lf 3375437))) (node (node (node (lf 319495) (lf 12080021515) (lf 319495) (lf 319495)) (node (lf 1351106279510458404) (lf 128655343566906) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 44535388921925) (lf 134702523875376) (lf 44535388921925) (lf 44535388921925)) (lf 202317723467824)) (node (node (lf 1237139) (lf 8265096191712208519192) (lf 1237139) (lf 1237139)) (node (lf 1466419) (lf 8634112166567665778764) (lf 1466419) (lf 1466419)) (node (lf 8855446076609906966728) (lf 855785093397463048) (lf 8855446076609906966728) (lf 8855446076609906966728)) (lf 17249018041)) (node (node (lf 119859250946194) (lf 7822320301741961707564) (lf 119859250946194) (lf 119859250946194)) (node (lf 34638576115739) (lf 136355548954736) (lf 34638576115739) (lf 34638576115739)) (node (lf 15101321435) (lf 7674701312056231444522) (lf 15101321435) (lf 15101321435)) (lf 3195173)) (node (node (lf 125905692565637) (lf 8486529193584326639668) (lf 125905692565637) (lf 125905692565637)) (node (lf 117111747289283) (lf 1130517865746268182) (lf 117111747289283) (lf 117111747289283)) (lf 16175112393) (lf 3342681))) (node (node (node (lf 1155085) (lf 1026943867054456843) (lf 1155085) (lf 1155085)) (node (lf 3288719399) (lf 9150611986836148224064) (lf 3288719399) (lf 3288719399)) (node (lf 130305886822541) (lf 134704134553680) (lf 130305886822541) (lf 130305886822541)) (lf 141303419117745)) (node (node (lf 14295474329) (lf 9150638986443679940632) (lf 14295474329) (lf 14295474329)) (node (lf 1482805) (lf 8634103163766457532500) (lf 1482805) (lf 1482805)) (node (lf 14698569923) (lf 828755799320117260) (lf 14698569923) (lf 14698569923)) (lf 17248952513)) (node (node (lf 6375858207) (lf 123156845821996) (lf 6375858207) (lf 6375858207)) (node (lf 35738356244535) (lf 1103478674856214536) (lf 35738356244535) (lf 35738356244535)) (node (lf 1859683) (lf 909834889216999492) (lf 1859683) (lf 1859683)) (lf 3522861)) (node (node (lf 1035927981531652258) (lf 7822320307239519846454) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 8412670172896167501956) (lf 1130525562596212762) (lf 8412670172896167501956) (lf 8412670172896167501956)) (lf 1630363545429098538) (lf 3408231)))) (node (node (node (node (lf 548899) (lf 3408249) (lf 548899) (lf 548899)) (node (lf 1515657) (lf 9150611981338590085174) (lf 1515657) (lf 1515657)) (node (lf 1646729) (lf 1130496976098770982) (lf 1646729) (lf 1646729)) (lf 16175177901)) (node (node (lf 253969) (lf 8264916047727113371672) (lf 253969) (lf 253969)) (node (lf 1450033) (lf 119860189937736) (lf 1450033) (lf 1450033)) (node (lf 1827023) (lf 1130534361507938372) (lf 1827023) (lf 1827023)) (lf 2056371)) (node (node (lf 12282175639) (lf 123155772080156) (lf 12282175639) (lf 12282175639)) (node (lf 105015642742935) (lf 9150666044325327929434) (lf 105015642742935) (lf 105015642742935)) (node (lf 66526963769417) (lf 101165405241370) (lf 66526963769417) (lf 66526963769417)) (lf 3293449)) (node (node (lf 6644097059) (lf 8412580087702768582708) (lf 6644097059) (lf 6644097059)) (node (lf 141300197744825) (lf 1103472078054785036) (lf 141300197744825) (lf 141300197744825)) (node (lf 1603345245796859940) (lf 8781587038866296668234) (lf 1603345245796859940) (lf 1603345245796859940)) (lf 3375425))) (node (node (node (lf 9463472261) (lf 1053928081825431563) (lf 9463472261) (lf 9463472261)) (node (lf 129205167055019) (lf 8412670162993851039802) (lf 129205167055019) (lf 129205167055019)) (node (lf 129206375243971) (lf 1130500274902138922) (lf 129206375243971) (lf 129206375243971)) (lf 131407411994799)) (node (node (lf 9731940489) (lf 105563317338136) (lf 9731940489) (lf 9731940489)) (node (lf 132504104607919) (lf 8855392030659290234956) (lf 132504104607919) (lf 132504104607919)) (node (lf 123709085573321) (lf 7674476113383164837896) (lf 123709085573321) (lf 123709085573321)) (lf 7986798647)) (node (node (lf 50031738740763) (lf 8043600165833586163756) (lf 50031738740763) (lf 50031738740763)) (node (lf 16711622839) (lf 126459138850916) (lf 16711622839) (lf 16711622839)) (node (lf 122610245066907) (lf 101166210547750) (lf 122610245066907) (lf 122610245066907)) (lf 3277079)) (node (node (lf 11611185315) (lf 8412670159695316156468) (lf 11611185315) (lf 11611185315)) (node (lf 1859779) (lf 1130517865075179532) (lf 1859779) (lf 1859779)) (lf 2023655) (lf 3211601))) (node (node (node (lf 9740205143286557491204) (lf 1026926274868150283) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 97318390292645) (lf 7822320312737077985344) (lf 97318390292645) (lf 97318390292645)) (node (lf 1495239061920104516) (lf 1130511270421233712) (lf 1495239061920104516) (lf 1495239061920104516)) (lf 17248952559)) (node (node (lf 10403111059) (lf 9150539907251877609496) (lf 10403111059) (lf 10403111059)) (node (lf 3557187603) (lf 128656551526476) (lf 3557187603) (lf 3557187603)) (node (lf 8855446076609906933904) (lf 101164197281800) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 2056379)) (node (node (lf 156132597514252) (lf 109962706092076) (lf 156132597514252) (lf 156132597514252)) (node (lf 1414164371814629402) (lf 138003608412254) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 123160269373646) (lf 1071957878195994672) (lf 123160269373646) (lf 123160269373646)) (lf 3211559)) (node (node (lf 10846928735012479320070) (lf 126455917625396) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 125907840344261) (lf 1130493676758532122) (lf 125907840344261) (lf 125907840344261)) (lf 1876169) (lf 3244383))) (node (node (node (lf 81000833945388945089052676) (lf 1080989262411497483) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 4228243499) (lf 9150639008433912496192) (lf 4228243499) (lf 4228243499)) (node (lf 1062962225558880396) (lf 138003608961118) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 974931)) (node (node (lf 12147990661) (lf 136349643374616) (lf 12147990661) (lf 12147990661)) (node (lf 12416622771) (lf 8634112170965712289876) (lf 12416622771) (lf 12416622771)) (node (lf 12544308436063486623812) (lf 792710506137124876) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 3195139)) (node (node (lf 12953297041) (lf 9150638997438796218412) (lf 12953297041) (lf 12953297041)) (node (lf 106115691405495) (lf 1103486371437723656) (lf 106115691405495) (lf 106115691405495)) (node (lf 6778806307) (lf 1071964475802632260) (lf 6778806307) (lf 6778806307)) (lf 3309873)) (node (node (lf 1368229) (lf 9150485880549023481910) (lf 1368229) (lf 1368229)) (node (lf 15503843529) (lf 1103475378200330276) (lf 15503843529) (lf 15503843529)) (lf 131407546245291) (lf 3441003)))) (node (node (node (node (lf 1597573) (lf 3506553) (lf 1597573) (lf 1597573)) (node (lf 90067113590792198824411146) (lf 131953610063926) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1663051) (lf 138001058676774) (lf 1663051) (lf 1663051)) (lf 8855504637150434525356)) (node (node (lf 81605370723245044590002182) (lf 7527082313574408159256) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 62125695672337) (lf 9150611991234194735176) (lf 62125695672337) (lf 62125695672337)) (node (lf 53331750395977) (lf 1130525565817438282) (lf 53331750395977) (lf 53331750395977)) (lf 9224480056518695862450)) (node (node (lf 48929945346057) (lf 126454307012636) (lf 48929945346057) (lf 48929945346057)) (node (lf 9076653869361651925142) (lf 125359358771296) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12691792317210304249880) (lf 101166076330020) (lf 12691792317210304249880) (lf 12691792317210304249880)) (lf 3244301)) (node (node (lf 11476983971) (lf 105565196386356) (lf 11476983971) (lf 11476983971)) (node (lf 12953526449) (lf 1130496974353940492) (lf 12953526449) (lf 12953526449)) (lf 15369543845) (lf 3522881))) (node (node (node (lf 1155205) (lf 918828887084204043) (lf 1155205) (lf 1155205)) (node (lf 1053944579064430763) (lf 8634058113476532584506) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 129207314800843) (lf 1130507971483648042) (lf 129207314800843) (lf 129207314800843)) (lf 1080995317913600174)) (node (node (lf 1187977) (lf 8412616101106624823320) (lf 1187977) (lf 1187977)) (node (lf 106114751766673) (lf 119860458373196) (lf 106114751766673) (lf 106114751766673)) (node (lf 132505178579145) (lf 7231871349203642138632) (lf 132505178579145) (lf 132505178579145)) (lf 16577781943)) (node (node (lf 85232590957989897410068490) (lf 7527109346167288709164) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 16711622837) (lf 131956697071716) (lf 16711622837) (lf 16711622837)) (node (lf 1126021967331868826) (lf 855775194571587622) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 3244315)) (node (node (lf 125906229436579) (lf 116560312827956) (lf 125906229436579) (lf 125906229436579)) (node (lf 55530505150531) (lf 1130488178931875862) (lf 55530505150531) (lf 55530505150531)) (lf 15504023753) (lf 3375445))) (node (node (node (lf 13490004101) (lf 1053954470104891403) (lf 13490004101) (lf 13490004101)) (node (lf 97318390243469) (lf 112163071557696) (lf 97318390243469) (lf 97318390243469)) (node (lf 114912724082885) (lf 134701986283568) (lf 114912724082885) (lf 114912724082885)) (lf 141303419363505)) (node (node (lf 10537345171) (lf 8412724187497681911832) (lf 10537345171) (lf 10537345171)) (node (lf 12148170915) (lf 8412697198885266473044) (lf 12148170915) (lf 12148170915)) (node (lf 5704933395) (lf 855758701897170952) (lf 5704933395) (lf 5704933395)) (lf 2105589)) (node (node (lf 10537361549) (lf 8265096202707324796972) (lf 10537361549) (lf 10537361549)) (node (lf 105015911211163) (lf 1130485978969063432) (lf 105015911211163) (lf 105015911211163)) (node (lf 193520556818520) (lf 7674728336952530599984) (lf 193520556818520) (lf 193520556818520)) (lf 3162411)) (node (node (lf 88859811120685952352403462) (lf 131953475846196) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 117111747289221) (lf 134702523695130) (lf 117111747289221) (lf 117111747289221)) (lf 2040009) (lf 3408225))) (node (node (node (lf 112710479126669) (lf 1080992560946429959) (lf 112710479126669) (lf 112710479126669)) (node (lf 7449600047) (lf 136352327729216) (lf 7449600047) (lf 7449600047)) (node (lf 6376005711) (lf 1130514569895690302) (lf 6376005711) (lf 6376005711)) (lf 679987)) (node (node (lf 810733705035399300) (lf 8633886960198017777692) (lf 810733705035399300) (lf 810733705035399300)) (node (lf 1499191) (lf 128657088397396) (lf 1499191) (lf 1499191)) (node (lf 14295916741) (lf 101164465717260) (lf 14295916741) (lf 14295916741)) (lf 3285391)) (node (node (lf 15101075609) (lf 136350985551916) (lf 15101075609) (lf 15101075609)) (node (lf 864796144299327662) (lf 1130514566271811592) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 15369789635) (lf 1071971072872398928) (lf 15369789635) (lf 15369789635)) (lf 3424565)) (node (node (lf 12416508041) (lf 9150503894947532996662) (lf 12416508041) (lf 12416508041)) (node (lf 1892559) (lf 134702523777060) (lf 1892559) (lf 1892559)) (lf 129207851638955) (lf 3244399))))) (node (node (node (node (node (lf 286725) (lf 3441009) (lf 286725) (lf 286725)) (node (lf 1450149) (lf 116560447045686) (lf 1450149) (lf 1450149)) (node (lf 48933166948361) (lf 1130514568150859812) (lf 48933166948361) (lf 48933166948361)) (lf 9224444022773874507946)) (node (node (lf 112711552966797) (lf 16643981319) (lf 112711552966797) (lf 112711552966797)) (node (lf 11745452199) (lf 8265096218100487585864) (lf 11745452199) (lf 11745452199)) (node (lf 14027448523) (lf 1130525565012131902) (lf 14027448523) (lf 14027448523)) (lf 2007251)) (node (node (lf 954862087519273092) (lf 9150422815860589019164) (lf 954862087519273092) (lf 954862087519273092)) (node (lf 65425170161703) (lf 123159932829786) (lf 65425170161703) (lf 65425170161703)) (node (lf 135254830104726) (lf 8781505939988143390732) (lf 135254830104726) (lf 135254830104726)) (lf 3482023)) (node (node (lf 123158188490896) (lf 8264961099116549947444) (lf 123158188490896) (lf 123158188490896)) (node (lf 1581121) (lf 1103503963624030216) (lf 1581121) (lf 1581121)) (node (lf 15772442819) (lf 882809986475393086) (lf 15772442819) (lf 15772442819)) (lf 3473723))) (node (node (node (lf 1089541) (lf 3391869) (lf 1089541) (lf 1089541)) (node (lf 102816082665643) (lf 7527172404258653405242) (lf 102816082665643) (lf 102816082665643)) (node (lf 99740291179273090748661770) (lf 1130517866820010022) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 13503521126143666798638)) (node (node (lf 1187857) (lf 8412535036313332006936) (lf 1187857) (lf 1187857)) (node (lf 11216124835161333678096) (lf 128656283091016) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 101553310987325458780586000) (lf 1130534362313244752) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 958517)) (node (node (lf 12416393367) (lf 7527082324569524437036) (lf 12416393367) (lf 12416393367)) (node (lf 12416639157) (lf 128657893703776) (lf 12416639157) (lf 12416639157)) (node (lf 52232909840411) (lf 828755801064947750) (lf 52232909840411) (lf 52232909840411)) (lf 3211535)) (node (node (lf 8338730055520019054755) (lf 9150485879449511854132) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 5033730115) (lf 138001058463756) (lf 5033730115) (lf 5033730115)) (lf 65428391780391) (lf 3244363))) (node (node (node (lf 13221798021) (lf 1053936877918584843) (lf 13221798021) (lf 13221798021)) (node (lf 26941055131661) (lf 125356808634426) (lf 26941055131661) (lf 26941055131661)) (node (lf 1053962173263995074) (lf 138000118513706) (lf 1053962173263995074) (lf 1053962173263995074)) (lf 202317723713616)) (node (node (lf 14027202705) (lf 8265060162915189489688) (lf 14027202705) (lf 14027202705)) (node (lf 16174686353) (lf 8855464088253328293964) (lf 16174686353) (lf 16174686353)) (node (lf 132506252353737) (lf 7231916385199915925512) (lf 132506252353737) (lf 132506252353737)) (lf 1693419988264583256)) (node (node (lf 102265051635858) (lf 9150449846254446313516) (lf 102265051635858) (lf 102265051635858)) (node (lf 9150449853405433594008) (lf 9150666053121420951658) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 12913153249393756454942) (lf 792726998811541546) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3490077)) (node (node (lf 15369412773) (lf 8486511179185817124916) (lf 15369412773) (lf 15369412773)) (node (lf 55531042086981) (lf 138001058545686) (lf 55531042086981) (lf 55531042086981)) (lf 2040039) (lf 3539285))) (node (node (node (lf 221195) (lf 1053962166686400523) (lf 221195) (lf 221195)) (node (lf 1062946280693858444) (lf 119859653066816) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 130306155323589) (lf 138001461477438) (lf 130306155323589) (lf 130306155323589)) (lf 17248952529)) (node (node (lf 14295670931) (lf 123155503644696) (lf 14295670931) (lf 14295670931)) (node (lf 12550824099) (lf 8855446078252865290324) (lf 12550824099) (lf 12550824099)) (node (lf 1794259) (lf 7674539165976971395084) (lf 1794259) (lf 1794259)) (lf 17249018081)) (node (node (lf 6375596059) (lf 8634058105779951190060) (lf 6375596059) (lf 6375596059)) (node (lf 1126002723126591642) (lf 1130494775062216712) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 17248821471) (lf 936853188446388286) (lf 17248821471) (lf 17248821471)) (lf 3375405)) (node (node (lf 15503581351) (lf 102266795671606) (lf 15503581351) (lf 15503581351)) (node (lf 8412634141899923931268) (lf 1130517866014703642) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 61030076604459) (lf 3457381)))) (node (node (node (node (lf 286731) (lf 3359091) (lf 286731) (lf 286731)) (node (lf 12416589961) (lf 9150593966940080570422) (lf 12416589961) (lf 12416589961)) (node (lf 13490495625) (lf 1130525563267301412) (lf 13490495625) (lf 13490495625)) (lf 15906726061)) (node (node (lf 918828892453732493) (lf 7527046284777389129752) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 16040452263) (lf 9150539933640156676168) (lf 16040452263) (lf 16040452263)) (node (lf 1695947) (lf 1103496271069052996) (lf 1695947) (lf 1695947)) (lf 2023603)) (node (node (lf 10256632915856673923078) (lf 9150503880653881835548) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 135802505339063) (lf 8855491117547673960538) (lf 135802505339063) (lf 135802505339063)) (node (lf 66526426865737) (lf 828753601236353050) (lf 66526426865737) (lf 66526426865737)) (lf 3211529)) (node (node (lf 2885984291) (lf 8412553066105004310580) (lf 2885984291) (lf 2885984291)) (node (lf 21475369008) (lf 1103464381473275916) (lf 21475369008) (lf 21475369008)) (node (lf 1603345245797105732) (lf 1071961172301512766) (lf 1603345245797105732) (lf 1603345245797105732)) (lf 3277119))) (node (node (node (lf 2483134469) (lf 3506557) (lf 2483134469) (lf 2483134469)) (node (lf 129205167038635) (lf 8043699252721969889338) (lf 129205167038635) (lf 129205167038635)) (node (lf 120410416455883) (lf 1103512761730449446) (lf 120410416455883) (lf 120410416455883)) (lf 132507192090831)) (node (node (lf 3288473609) (lf 7379562404179991855128) (lf 3288473609) (lf 3288473609)) (node (lf 132503030849709) (lf 8265096220299510841420) (lf 132503030849709) (lf 132503030849709)) (node (lf 114912858317001) (lf 138004682096728) (lf 114912858317001) (lf 114912858317001)) (lf 2007221)) (node (node (lf 12416393353) (lf 98967589650476) (lf 12416393353) (lf 12416393353)) (node (lf 106115288719513) (lf 8634112179761805312100) (lf 106115288719513) (lf 106115288719513)) (node (lf 1558297154224209946) (lf 882806693175001126) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3326223)) (node (node (lf 10773132750418740527108) (lf 9150503893848021368884) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 15235326147) (lf 909804098395127820) (lf 15235326147) (lf 15235326147)) (lf 15504007335) (lf 3457357))) (node (node (node (lf 9739988966106397196292) (lf 837769590141796359) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1351106279510458380) (lf 9150666026733141884986) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 44535388921869) (lf 138001058758704) (lf 44535388921869) (lf 44535388921869)) (lf 16175194349)) (node (node (lf 1269907) (lf 8412670144302153367576) (lf 1269907) (lf 1269907)) (node (lf 3691421747) (lf 9150621000632472748108) (lf 3691421747) (lf 3691421747)) (node (lf 8265082710607389065360) (lf 882806691161735176) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 1153058410315284664)) (node (node (lf 1286173) (lf 8265042159511796252716) (lf 1286173) (lf 1286173)) (node (lf 34638576050203) (lf 137998776573974) (lf 34638576050203) (lf 34638576050203)) (node (lf 123710025195727) (lf 855777393594843178) (lf 123710025195727) (lf 123710025195727)) (lf 3227941)) (node (node (lf 125906229436549) (lf 9150611980239078457396) (lf 125906229436549) (lf 125906229436549)) (node (lf 125907840311491) (lf 134700241453078) (lf 125907840311491) (lf 125907840311491)) (lf 1974501) (lf 3359067))) (node (node (node (lf 24740152582149) (lf 1053965465221333003) (lf 24740152582149) (lf 24740152582149)) (node (lf 4228259887) (lf 125357211287616) (lf 4228259887) (lf 4228259887)) (node (lf 1062963875027697860) (lf 138002669437008) (lf 1062963875027697860) (lf 1062963875027697860)) (lf 9445818464107209818288)) (node (node (lf 12147957893) (lf 128653061865496) (lf 12147957893) (lf 12147957893)) (node (lf 1387172460461703204) (lf 8855464092651374805076) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 14698569875) (lf 7453250294686092181516) (lf 14698569875) (lf 14698569875)) (lf 17248821441)) (node (node (lf 10537345169) (lf 9150611975841031946284) (lf 10537345169) (lf 10537345169)) (node (lf 35738356244511) (lf 1130500272620437512) (lf 35738356244511) (lf 35738356244511)) (node (lf 6913040483) (lf 936856486981271620) (lf 6913040483) (lf 6913040483)) (lf 3178801)) (node (node (lf 11879637157) (lf 8043681236124437119030) (lf 11879637157) (lf 11879637157)) (node (lf 13893181635) (lf 1130534358689366042) (lf 13893181635) (lf 13893181635)) (lf 1630363545428901930) (lf 3424615)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424633) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 828759099600830600) (lf 125356540198966) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 14027399365) (lf 1103478676869480486) (lf 14027399365) (lf 14027399365)) (lf 15906676941)) (node (node (lf 385041) (lf 9150359763266782461976) (lf 385041) (lf 385041)) (node (lf 62126769446959) (lf 8412724213885960978504) (lf 62126769446959) (lf 62126769446959)) (node (lf 1958095) (lf 1130517869235929162) (lf 1958095) (lf 1958095)) (lf 1859795)) (node (node (lf 12282159251) (lf 9150611967044938924060) (lf 12282159251) (lf 12282159251)) (node (lf 135802505322663) (lf 131956025983066) (lf 135802505322663) (lf 135802505322663)) (node (lf 53332287234073) (lf 828753601907441700) (lf 53332287234073) (lf 53332287234073)) (lf 3326217)) (node (node (lf 11476967587) (lf 8486367063997741006900) (lf 11476967587) (lf 11476967587)) (node (lf 12953575601) (lf 1130493675819008012) (lf 12953575601) (lf 12953575601)) (lf 15369789637) (lf 3408193))) (node (node (node (lf 1122437) (lf 10469212171) (lf 1122437) (lf 1122437)) (node (lf 129205167022243) (lf 8486457139288823463994) (lf 129205167022243) (lf 129205167022243)) (node (lf 129207314784459) (lf 134702523826218) (lf 129207314784459) (lf 129207314784459)) (lf 1080995317913796814)) (node (node (lf 1187981) (lf 7527172385566955733016) (lf 1187981) (lf 1187981)) (node (lf 12953460909) (lf 9150539935839179931724) (lf 12953460909) (lf 12953460909)) (node (lf 132505178595529) (lf 7231799291609604079624) (lf 132505178595529) (lf 132505178595529)) (lf 2040055)) (node (node (lf 85231410240267290920763402) (lf 8264961094718503436332) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 136901614297241) (lf 9150639028225121796196) (lf 136901614297241) (lf 136901614297241)) (node (lf 122610245001371) (lf 999900283486847014) (lf 122610245001371) (lf 122610245001371)) (lf 3293463)) (node (node (lf 12148056227) (lf 8486457135990288580660) (lf 12148056227) (lf 12148056227)) (node (lf 14161633475) (lf 134699570364428) (lf 14161633475) (lf 14161633475)) (lf 1892519) (lf 3244369))) (node (node (node (lf 9740205143287027277830) (lf 1053947873035026443) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 97318390292621) (lf 109964048269376) (lf 97318390292621) (lf 97318390292621)) (node (lf 1495239061920104460) (lf 1130514568956166192) (lf 1495239061920104460) (lf 1495239061920104460)) (lf 16175194321)) (node (node (lf 14161207443) (lf 116558433779736) (lf 14161207443) (lf 14161207443)) (node (lf 3959873587) (lf 9150666036628746534988) (lf 3959873587) (lf 3959873587)) (node (lf 8855446076609772716176) (lf 999900281473581064) (lf 8855446076609772716176) (lf 8855446076609772716176)) (lf 3113076)) (node (node (lf 156132597514252) (lf 7822338316140471222316) (lf 156132597514252) (lf 156132597514252)) (node (lf 1414162721943142426) (lf 1103458883646619656) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1843297) (lf 7231979457584931782704) (lf 1843297) (lf 1843297)) (lf 3227943)) (node (node (lf 10847144907794593103878) (lf 9150639001836842729524) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 112713432342661) (lf 1130494776270176282) (lf 112713432342661) (lf 112713432342661)) (lf 16712081609) (lf 3277151))) (node (node (node (lf 81000834017446539126980612) (lf 15301640203) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 7449468971) (lf 128655746220096) (lf 7449468971) (lf 7449468971)) (node (lf 1062963875027648652) (lf 134706147819630) (lf 1062963875027648652) (lf 1062963875027648652)) (lf 974899)) (node (node (lf 14295474309) (lf 8633850931400998748188) (lf 14295474309) (lf 14295474309)) (node (lf 12148170917) (lf 9150621005030519259220) (lf 12148170917) (lf 12148170917)) (node (lf 1531287650886656082) (lf 882806691430170636) (lf 1531287650886656082) (lf 1531287650886656082)) (lf 3219847)) (node (node (lf 15100780689) (lf 128654404042796) (lf 15100780689) (lf 15100780689)) (node (lf 106115691405487) (lf 1130507969201946632) (lf 106115691405487) (lf 106115691405487)) (node (lf 7181492323) (lf 936859785516154954) (lf 7181492323) (lf 7181492323)) (lf 3326257)) (node (node (lf 12416589991) (lf 109963377180726) (lf 12416589991) (lf 12416589991)) (node (lf 1892553) (lf 1130496975964553252) (lf 1892553) (lf 1892553)) (lf 130307900334283) (lf 3457387)))) (node (node (node (node (lf 1335443) (lf 3539321) (lf 1335443) (lf 1335443)) (node (lf 90068884478223274941366282) (lf 136351656640566) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 58829979623499) (lf 1130507971215212582) (lf 58829979623499) (lf 58829979623499)) (lf 1957999)) (node (node (lf 1433745) (lf 8043591147639215128600) (lf 1433745) (lf 1433745)) (node (lf 62126769446929) (lf 125357748158536) (lf 62126769446929) (lf 62126769446929)) (node (lf 62127843418185) (lf 1130534361910591562) (lf 62127843418185) (lf 62127843418185)) (lf 2007157)) (node (node (lf 1253527) (lf 9150638988642703196188) (lf 1253527) (lf 1253527)) (node (lf 9076626847213796245654) (lf 8634112177562782056544) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 12691900407449987383320) (lf 7231979450987862016036) (lf 12691900407449987383320) (lf 12691900407449987383320)) (lf 3260685)) (node (node (lf 12013854883) (lf 7822320306140008218676) (lf 12013854883) (lf 12013854883)) (node (lf 17248559289) (lf 1103478675124649996) (lf 17248559289) (lf 17248559289)) (lf 130307497435301) (lf 3547567))) (node (node (node (lf 11074117765) (lf 954857684640038923) (lf 11074117765) (lf 11074117765)) (node (lf 1053944578930204834) (lf 8855419042361449857082) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 129207314768067) (lf 1130511270018580522) (lf 129207314768067) (lf 129207314768067)) (lf 1080995317645164718)) (node (node (lf 11879456905) (lf 8633977029991542095896) (lf 11879456905) (lf 11879456905)) (node (lf 132504104607917) (lf 8412724216084984234060) (lf 132504104607917) (lf 132504104607917)) (node (lf 114912724066449) (lf 7674593206973476683784) (lf 114912724066449) (lf 114912724066449)) (lf 2023607)) (node (node (lf 102814874558611) (lf 8043618180232095678508) (lf 102814874558611) (lf 102814874558611)) (node (lf 12953526425) (lf 136354743648356) (lf 12953526425) (lf 12953526425)) (node (lf 1126021967331803290) (lf 8781505954281794551846) (lf 1126021967331803290) (lf 1126021967331803290)) (lf 3277083)) (node (node (lf 12148121765) (lf 8265123228703135580212) (lf 12148121765) (lf 12148121765)) (node (lf 55531042021443) (lf 1130493676490096662) (lf 55531042021443) (lf 55531042021443)) (lf 1892581) (lf 3391829))) (node (node (node (lf 10268844169) (lf 13690830859) (lf 10268844169) (lf 10268844169)) (node (lf 792728653582860428) (lf 8412670166292385923136) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 130306155323595) (lf 138000521166896) (lf 130306155323595) (lf 130306155323595)) (lf 132507191877809)) (node (node (lf 12147957907) (lf 8486511163792654336024) (lf 12147957907) (lf 12147957907)) (node (lf 12148170899) (lf 119860995244116) (lf 12148170899) (lf 12148170899)) (node (lf 1745107) (lf 8781505937789120135176) (lf 1745107) (lf 1745107)) (lf 2105581)) (node (node (lf 10537361549) (lf 8412670155297269645356) (lf 10537361549) (lf 10537361549)) (node (lf 102816351084699) (lf 1130488177992351752) (lf 102816351084699) (lf 102816351084699)) (node (lf 193520556818512) (lf 882802289893998640) (lf 193520556818512) (lf 193520556818512)) (lf 3195179)) (node (node (lf 11745419427) (lf 136351522422836) (lf 11745419427) (lf 11745419427)) (node (lf 125907840311429) (lf 138001058578458) (lf 125907840311429) (lf 125907840311429)) (lf 1117024664420122824) (lf 3440993))) (node (node (node (lf 112711552868493) (lf 1080992560946429963) (lf 112711552868493) (lf 112711552868493)) (node (lf 11879702699) (lf 8633995070778330677320) (lf 11879702699) (lf 11879702699)) (node (lf 7449747535) (lf 936853183950094398) (lf 7449747535) (lf 7449747535)) (lf 13651122103079349665842)) (node (node (lf 954848893111255172) (lf 9150395794262824747036) (lf 954848893111255172) (lf 954848893111255172)) (node (lf 34638307680295) (lf 9150666041026793046100) (lf 34638307680295) (lf 34638307680295)) (node (lf 134154714497220) (lf 1071957875780075532) (lf 134154714497220) (lf 134154714497220)) (lf 3318163)) (node (node (lf 15101075601) (lf 7379517383576880857140) (lf 15101075601) (lf 15101075601)) (node (lf 105565935583414) (lf 1103496267042521096) (lf 105565935583414) (lf 105565935583414)) (node (lf 15369789603) (lf 122058139484248) (lf 15369789603) (lf 15369789603)) (lf 3473717)) (node (node (lf 1515687) (lf 8265096208204882935862) (lf 1515687) (lf 1515687)) (node (lf 126457663258818) (lf 138001058660388) (lf 126457663258818) (lf 126457663258818)) (lf 9224444023324234498250) (lf 3285391))))) (node (node (node (node (node (lf 548869) (lf 3457393) (lf 548869) (lf 548869)) (node (lf 12416491657) (lf 119858981978166) (lf 12416491657) (lf 12416491657)) (node (lf 48933703852041) (lf 1103496268921569316) (lf 48933703852041) (lf 48933703852041)) (lf 16175177963)) (node (node (lf 774704907479523460) (lf 16643981323) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 12819226795) (lf 8412670170690432434248) (lf 12819226795) (lf 12819226795)) (node (lf 1712335) (lf 1103512763341062206) (lf 1712335) (lf 1712335)) (lf 2007219)) (node (node (lf 1237015) (lf 102265050841116) (lf 1237015) (lf 1237015)) (node (lf 65425170161687) (lf 125358956118106) (lf 65425170161687) (lf 65425170161687)) (node (lf 53332287332425) (lf 828753600967917590) (lf 53332287332425) (lf 53332287332425)) (lf 3514795)) (node (node (lf 123158188458128) (lf 8633895980591412068404) (lf 123158188458128) (lf 123158188458128)) (node (lf 175926223028272) (lf 1130525561388253192) (lf 175926223028272) (lf 175926223028272)) (node (lf 15772442787) (lf 8781532989073698357310) (lf 15772442787) (lf 15772442787)) (lf 3506491))) (node (node (node (lf 872488965) (lf 3416479) (lf 872488965) (lf 872488965)) (node (lf 129204361732267) (lf 8043681238323460374586) (lf 129204361732267) (lf 129204361732267)) (node (lf 99740291233317385855918090) (lf 134701315194918) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 13503521126143398363182)) (node (node (lf 1140957193) (lf 100065759117336) (lf 1140957193) (lf 1140957193)) (node (lf 11216124835161333661712) (lf 9150666034429723279432) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 101553901283135817486237712) (lf 134705073340504) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 2040053)) (node (node (lf 1253513) (lf 7822230229749414133804) (lf 1253513) (lf 1253513)) (node (lf 101717107974297) (lf 9150666047623862812768) (lf 101717107974297) (lf 101717107974297)) (node (lf 50033349713947) (lf 8781415882289246978086) (lf 50033349713947) (lf 50033349713947)) (lf 3244303)) (node (node (lf 1351717) (lf 109963242962996) (lf 1351717) (lf 1351717)) (node (lf 1614019) (lf 1103486371706159116) (lf 1614019) (lf 1614019)) (lf 1612353545167495266) (lf 3293515))) (node (node (node (lf 73735) (lf 1080958476085461003) (lf 73735) (lf 73735)) (node (lf 24741897609229) (lf 126456320278586) (lf 24741897609229) (lf 24741897609229)) (node (lf 1053962173398212802) (lf 1130525563669954602) (lf 1053962173398212802) (lf 1053962173398212802)) (lf 202317723713584)) (node (node (lf 1204243) (lf 8855355973274968883224) (lf 1204243) (lf 1204243)) (node (lf 132504104607889) (lf 9150611993433217990732) (lf 132504104607889) (lf 132504104607889)) (node (lf 123709085524113) (lf 7674638242969750470664) (lf 123709085524113) (lf 123709085524113)) (lf 206716307144792)) (node (node (lf 119857237680274) (lf 105564659515436) (lf 119857237680274) (lf 119857237680274)) (node (lf 1531963) (lf 131957099724906) (lf 1531963) (lf 1531963)) (node (lf 1576312652513787934) (lf 1071957877793341482) (lf 1576312652513787934) (lf 1576312652513787934)) (lf 3522845)) (node (node (lf 15369281669) (lf 9150593965840568942644) (lf 15369281669) (lf 15369281669)) (node (lf 97926090784102505085681668) (lf 1130507970141470742) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 1892553) (lf 3178841))) (node (node (node (lf 352267) (lf 14630469639) (lf 352267) (lf 352267)) (node (lf 1433647) (lf 123158187999296) (lf 1433647) (lf 1433647)) (node (lf 114912724033677) (lf 134703329247300) (lf 114912724033677) (lf 114912724033677)) (lf 17248952497)) (node (node (lf 10537345157) (lf 125354526933016) (lf 10537345157) (lf 10537345157)) (node (lf 12550824083) (lf 9150593983432754987092) (lf 12550824083) (lf 12550824083)) (node (lf 1728707) (lf 738667310608580620) (lf 1728707) (lf 1728707)) (lf 17249018049)) (node (node (lf 4228112407) (lf 119858310889516) (lf 4228112407) (lf 4228112407)) (node (lf 9224227823600260169882) (lf 1103475376321282056) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 17248821457) (lf 104465953390654) (lf 17248821457) (lf 17248821457)) (lf 3457325)) (node (node (lf 15503646887) (lf 7379562420672666271798) (lf 15503646887) (lf 15503646887)) (node (lf 8412670170696942895236) (lf 134700509888538) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 58830516477995) (lf 3506533)))) (node (node (node (node (lf 286739) (lf 3252619) (lf 286739) (lf 286739)) (node (lf 1515697) (lf 123157516910646) (lf 1515697) (lf 1515697)) (node (lf 1712329) (lf 1103512761596231716) (lf 1712329) (lf 1712329)) (lf 16175177957)) (node (node (lf 918828892453707908) (lf 7822194189957278826520) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 16040583343) (lf 116561655005256) (lf 16040583343) (lf 16040583343)) (node (lf 14966972619) (lf 134703328460868) (lf 14966972619) (lf 14966972619)) (lf 2056419)) (node (node (lf 10256632915856606773254) (lf 116558702215196) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 105015642841255) (lf 9150639022727563657306) (lf 105015642841255) (lf 105015642841255)) (node (lf 48933972287513) (lf 7674611231267590848538) (lf 48933972287513) (lf 48933972287513)) (lf 3227913)) (node (node (lf 2886000675) (lf 8633913994989921583156) (lf 2886000675) (lf 2886000675)) (node (lf 106115691389105) (lf 1130485979237498892) (lf 106115691389105) (lf 106115691389105)) (node (lf 1603345245797105700) (lf 936856480538820676) (lf 1603345245797105700) (lf 1603345245797105700)) (lf 3326271))) (node (node (node (lf 4630618117) (lf 3539325) (lf 4630618117) (lf 4630618117)) (node (lf 102816082649251) (lf 9150503897146556252218) (lf 102816082649251) (lf 102816082649251)) (node (lf 129206509478091) (lf 1130534359494672422) (lf 129206509478091) (lf 129206509478091)) (lf 132507192090799)) (node (node (lf 5435957257) (lf 7822284261949826400280) (lf 5435957257) (lf 5435957257)) (node (lf 12953460911) (lf 8412670172889455689804) (lf 12953460911) (lf 12953460911)) (node (lf 123709085573325) (lf 1130534363252768862) (lf 123709085573325) (lf 123709085573325)) (lf 8121147495)) (node (node (lf 1269787) (lf 7379517379178834346028) (lf 1269787) (lf 1269787)) (node (lf 136902151184567) (lf 8855473108646722584676) (lf 136902151184567) (lf 136902151184567)) (node (lf 1558295504352788506) (lf 909828290939273254) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3162391)) (node (node (lf 10773348923200854310916) (lf 112162266251316) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1663171) (lf 1130514566540247052) (lf 1663171) (lf 1663171)) (lf 1958119) (lf 3490125))) (node (node (node (lf 79791760533807327459983364) (lf 12214255627) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1351104630041640972) (lf 131953878499386) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 42336231399437) (lf 1130507971886301232) (lf 42336231399437) (lf 42336231399437)) (lf 132507192107217)) (node (node (lf 1466515) (lf 8486457120597125791768) (lf 1466515) (lf 1466515)) (node (lf 3959857203) (lf 126457528238156) (lf 3959857203) (lf 3959857203)) (node (lf 8855378520966094717072) (lf 909828288926007304) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 2056427)) (node (node (lf 156132597514252) (lf 8633977040986658373676) (lf 156132597514252) (lf 156132597514252)) (node (lf 32439015923739) (lf 137999045009434) (lf 32439015923739) (lf 32439015923739)) (node (lf 15101321423) (lf 8781505956480817807402) (lf 15101321423) (lf 15101321423)) (lf 3309861)) (node (node (lf 8412526040113556504708) (lf 125356405981236) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 125908377182403) (lf 1130525562327777302) (lf 125908377182403) (lf 125908377182403)) (lf 16711983305) (lf 3440987))) (node (node (node (lf 42334217805837) (lf 15033171979) (lf 42334217805837) (lf 42334217805837)) (node (lf 7449485359) (lf 9150620994035402981440) (lf 7449485359) (lf 7449485359)) (node (lf 936861435992506508) (lf 16443179096) (lf 936861435992506508) (lf 936861435992506508)) (lf 974965)) (node (node (lf 14295441541) (lf 9150666008041444212760) (lf 14295441541) (lf 14295441541)) (node (lf 169332575739954) (lf 9150611997831264501844) (lf 169332575739954) (lf 169332575739954)) (node (lf 1744981) (lf 765688908372852748) (lf 1744981) (lf 1744981)) (lf 1157561459784024256)) (node (node (lf 12953297049) (lf 125355869110316) (lf 12953297049) (lf 12953297049)) (node (lf 11732417495893935505438) (lf 134702523547656) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 7181475939) (lf 107764488273988) (lf 7181475939) (lf 7181475939)) (lf 3211569)) (node (node (lf 12416508069) (lf 8265042165009354391606) (lf 12416508069) (lf 12416508069)) (node (lf 1646787) (lf 1103473179177041956) (lf 1646787) (lf 1646787)) (lf 1630361895557480490) (lf 3359083)))) (node (node (node (node (lf 1204357) (lf 3449251) (lf 1204357) (lf 1204357)) (node (lf 1400875) (lf 126456051843126) (lf 1400875) (lf 1400875)) (node (lf 13490495625) (lf 1130500274633703462) (lf 13490495625) (lf 13490495625)) (lf 15906676909)) (node (node (lf 385055) (lf 94568200896536) (lf 385055) (lf 385055)) (node (lf 35737416605713) (lf 9150593976835685220424) (lf 35737416605713) (lf 35737416605713)) (node (lf 16040845519) (lf 134703731114058) (lf 16040845519) (lf 16040845519)) (lf 1859763)) (node (node (lf 100065759912082) (lf 125354795368476) (lf 100065759912082) (lf 100065759912082)) (node (lf 7010591510958326464662) (lf 136354072559706) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 66526963769369) (lf 765702102512386084) (lf 66526963769369) (lf 66526963769369)) (lf 3178765)) (node (node (lf 12013838499) (lf 8633941016587685855284) (lf 12013838499) (lf 12013838499)) (node (lf 141300197744817) (lf 1103473177566429196) (lf 141300197744817) (lf 141300197744817)) (lf 125909316706469) (lf 3440961))) (node (node (node (lf 11074084997) (lf 837764092583575559) (lf 11074084997) (lf 11074084997)) (node (lf 837765199746654370) (lf 9150539925943575281722) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 120410416439491) (lf 138001058709546) (lf 120410416439491) (lf 120410416439491)) (lf 1080995317913796782)) (node (node (lf 11879456909) (lf 7822320290746845429784) (lf 11879456909) (lf 11879456909)) (node (lf 11879686289) (lf 116561923440716) (lf 11879686289) (lf 11879686289)) (node (lf 132506252353743) (lf 828747002958528520) (lf 132506252353743) (lf 132506252353743)) (lf 16712130743)) (node (node (lf 85232590831888008332066826) (lf 9150404810258172526636) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12953526453) (lf 128658162139236) (lf 12953526453) (lf 12953526453)) (node (lf 120410684874907) (lf 1071957877524906022) (lf 120410684874907) (lf 120410684874907)) (lf 3326231)) (node (node (lf 15369281699) (lf 8634031088580233429044) (lf 15369281699) (lf 15369281699)) (node (lf 15235375299) (lf 1130525561656688652) (lf 15235375299) (lf 15235375299)) (lf 16175128805) (lf 3293521))) (node (node (node (lf 9731907717) (lf 12885426187) (lf 9731907717) (lf 9731907717)) (node (lf 95119232770189) (lf 7822338327135587500096) (lf 95119232770189) (lf 95119232770189)) (node (lf 1495237412451287052) (lf 1103496269726875696) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 16175194289)) (node (node (lf 12013756563) (lf 8634058094784834912280) (lf 12013756563) (lf 12013756563)) (node (lf 12282405043) (lf 131955086458956) (lf 12282405043) (lf 12282405043)) (node (lf 1728595) (lf 1071957875511640072) (lf 1728595) (lf 1728595)) (lf 2105595)) (node (node (lf 19059154956) (lf 9150503889449974857772) (lf 19059154956) (lf 19059154956)) (node (lf 105015911276715) (lf 1130480481410842632) (lf 105015911276715) (lf 105015911276715)) (node (lf 53332690018385) (lf 855780692129726512) (lf 53332690018385) (lf 53332690018385)) (lf 3260711)) (node (node (lf 10847144912192639614982) (lf 128654940913716) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 125908377215173) (lf 1130496975293464602) (lf 125908377215173) (lf 125908377215173)) (lf 2040049) (lf 3293535))) (node (node (node (lf 112709673787525) (lf 1053968763756265479) (lf 112709673787525) (lf 112709673787525)) (node (lf 4228243495) (lf 9150666030031676768320) (lf 4228243495) (lf 4228243495)) (node (lf 1695823) (lf 138004682702958) (lf 1695823) (lf 1695823)) (lf 811091)) (node (node (lf 14295670941) (lf 9150359765465805717532) (lf 14295670941) (lf 14295670941)) (node (lf 12416622757) (lf 126458065109076) (lf 12416622757) (lf 12416622757)) (node (lf 1531287650685304900) (lf 909828289194442764) (lf 1531287650685304900) (lf 1531287650685304900)) (lf 3252619)) (node (node (lf 15101075613) (lf 9150666019036560490540) (lf 15101075613) (lf 15101075613)) (node (lf 106115691372719) (lf 1103489669972656136) (lf 106115691372719) (lf 106115691372719)) (node (lf 15504023779) (lf 114361558040656) (lf 15504023779) (lf 15504023779)) (lf 3375413)) (node (node (lf 11879637129) (lf 7822338321638029361206) (lf 11879637129) (lf 11879637129)) (node (lf 1695939) (lf 1103478676735262756) (lf 1695939) (lf 1695939)) (lf 130307900137643) (lf 3506539)))) (node (node (node (node (lf 1597587) (lf 3187075) (lf 1597587) (lf 1597587)) (node (lf 90068884532267570048622602) (lf 7379562422871689527354) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 58829979639883) (lf 1103489671985922086) (lf 58829979639883) (lf 58829979639883)) (lf 62129856929895)) (node (node (lf 1695889) (lf 8412526029114077249560) (lf 1695889) (lf 1695889)) (node (lf 11215908654132681342992) (lf 9150620998433449492552) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 62128917192781) (lf 134704133767248) (lf 62128917192781) (lf 62128917192781)) (lf 991349)) (node (node (lf 10268893321) (lf 128653330300956) (lf 10268893321) (lf 10268893321)) (node (lf 9076653869361651826838) (lf 9150621011627589025888) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1794139) (lf 7674701308757696561188) (lf 1794139) (lf 1794139)) (lf 3293453)) (node (node (lf 15235080355) (lf 8043681235024925491252) (lf 15235080355) (lf 15235080355)) (node (lf 17248559281) (lf 1130500272888872972) (lf 17248559281) (lf 17248559281)) (lf 9003074083391570215076) (lf 3342661))) (node (node (node (lf 13221601413) (lf 981879282806915083) (lf 13221601413) (lf 13221601413)) (node (lf 1053944579064422562) (lf 119859250413626) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 981897982156300482) (lf 1130514568553513002) (lf 981897982156300482) (lf 981897982156300482)) (lf 1076488969238724782)) (node (node (lf 14026940553) (lf 8855337958876459368472) (lf 14026940553) (lf 14026940553)) (node (lf 132503030833297) (lf 8486511192379956658252) (lf 132503030833297) (lf 132503030833297)) (node (lf 132506252353741) (lf 747672310840082440) (lf 132506252353741) (lf 132506252353741)) (lf 2039929)) (node (node (lf 120407060603027) (lf 8633913990591875072044) (lf 120407060603027) (lf 120407060603027)) (node (lf 16711688377) (lf 9150639029324633423974) (lf 16711688377) (lf 16711688377)) (node (lf 1126020317460381850) (lf 7674728331454972461094) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3293467)) (node (node (lf 11611185285) (lf 8486484157588052852788) (lf 11611185285) (lf 11611185285)) (node (lf 46734412161093) (lf 1130494776001740822) (lf 46734412161093) (lf 46734412161093)) (lf 16712081639) (lf 3424597))) (node (node (node (lf 13490135177) (lf 1053958868151468043) (lf 13490135177) (lf 13490135177)) (node (lf 1062946280693907620) (lf 9150539929242110165056) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 114912724082829) (lf 1130525564072607792) (lf 114912724082829) (lf 114912724082829)) (lf 16175177937)) (node (node (lf 14295441555) (lf 8634085116382599184408) (lf 14295441555) (lf 14295441555)) (node (lf 12550856883) (lf 8412724220483030745172) (lf 12550856883) (lf 12550856883)) (node (lf 14698586323) (lf 8191237149027105013768) (lf 14698586323) (lf 14698586323)) (lf 2007277)) (node (node (lf 1286285) (lf 9150539918246993887276) (lf 1286285) (lf 1286285)) (node (lf 1126004372998078634) (lf 1103472077786349576) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 193520556769360) (lf 936845485422542896) (lf 193520556769360) (lf 193520556769360)) (lf 3244331)) (node (node (lf 12282290339) (lf 8043618185729653817398) (lf 12282290339) (lf 12282290339)) (node (lf 125908377182341) (lf 1130507970409906202) (lf 125908377182341) (lf 125908377182341)) (lf 1925227) (lf 3514795))) (node (node (node (lf 95118293049477) (lf 15704342539) (lf 95118293049477) (lf 95118293049477)) (node (lf 11879702695) (lf 8855355999663247949896) (lf 11879702695) (lf 11879702695)) (node (lf 6375989323) (lf 1130517868430622782) (lf 6375989323) (lf 6375989323)) (lf 2023669)) (node (node (lf 954862087519273106) (lf 98966515908636) (lf 954862087519273106) (lf 954862087519273106)) (node (lf 34638307680279) (lf 131955623329876) (lf 34638307680279) (lf 34638307680279)) (node (lf 1827027) (lf 7231979437793722482700) (lf 1827027) (lf 1827027)) (lf 3350935)) (node (node (lf 105563586494608) (lf 7527091336166825705524) (lf 105563586494608) (lf 105563586494608)) (node (lf 105565935583406) (lf 1130517864806744072) (lf 105565935583406) (lf 105565935583406)) (node (lf 15772475619) (lf 130854232637528) (lf 15772475619) (lf 15772475619)) (lf 3522869)) (node (node (lf 1368201) (lf 8412670160794827784246) (lf 1368201) (lf 1368201)) (node (lf 1646665) (lf 1130507971080994852) (lf 1646665) (lf 1646665)) (lf 9224444023324234498218) (lf 3309935))))) (node (node (node (node (node (lf 286727) (lf 3482023) (lf 286727) (lf 286727)) (node (lf 1515685) (lf 8412724203990356328502) (lf 1515685) (lf 1515685)) (node (lf 14027399365) (lf 1130517866685792292) (lf 14027399365) (lf 14027399365)) (lf 15906726117)) (node (node (lf 918820095555379332) (lf 6641602569237720039448) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 16040452267) (lf 8634031099575349706824) (lf 16040452267) (lf 16040452267)) (node (lf 14966989007) (lf 1130534361105285182) (lf 14966989007) (lf 14966989007)) (lf 2056439)) (node (node (lf 84022336846697872777953286) (lf 8265042150715703230492) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 105015777091751) (lf 8634112174264247173210) (lf 105015777091751) (lf 105015777091751)) (node (lf 66526963769429) (lf 855785094336987158) (lf 66526963769429) (lf 66526963769429)) (lf 3383707)) (node (node (lf 1335331) (lf 9150404814656219037748) (lf 1335331) (lf 1335331)) (node (lf 21475369022) (lf 1103512759717183496) (lf 21475369022) (lf 21475369022)) (node (lf 8634112179769926238370) (lf 936853182003937342) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3522875))) (node (node (node (lf 2483101701) (lf 3441021) (lf 2483101701) (lf 2483101701)) (node (lf 102815948431523) (lf 109963645616186) (lf 102815948431523) (lf 102815948431523)) (node (lf 99740291233317385788735498) (lf 137999850078246) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 13503516619794991923246)) (node (node (lf 3288473613) (lf 8633913979596758794264) (lf 3288473613) (lf 3288473613)) (node (lf 11879702701) (lf 131954818023496) (lf 11879702701) (lf 11879702701)) (node (lf 101553901350691461298487312) (lf 138003608223832) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 2007269)) (node (node (lf 1515673) (lf 8043591158634331406380) (lf 1515673) (lf 1515673)) (node (lf 136901614297269) (lf 131956428636256) (lf 136901614297269) (lf 136901614297269)) (node (lf 1558297154224275530) (lf 828759099599880230) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3260687)) (node (node (lf 55528894341157) (lf 8043699249423435006004) (lf 55528894341157) (lf 55528894341157)) (node (lf 13624713411) (lf 1130507969470382092) (lf 13624713411) (lf 13624713411)) (lf 13208400242012121219110) (lf 3342667))) (node (node (node (lf 188423) (lf 11543085067) (lf 188423) (lf 188423)) (node (lf 26941055082509) (lf 8855491099955487916090) (lf 26941055082509) (lf 26941055082509)) (node (lf 1679437) (lf 1130534359763107882) (lf 1679437) (lf 1679437)) (lf 1657386792661942320)) (node (node (lf 1812127763) (lf 112160387203096) (lf 1812127763) (lf 1812127763)) (node (lf 8855301943827497320592) (lf 125358016593996) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 132506252353681) (lf 792708307113869320) (lf 132506252353681) (lf 132506252353681)) (lf 17249018103)) (node (node (lf 119859250954395) (lf 7527172396562072010796) (lf 119859250954395) (lf 119859250954395)) (node (lf 34638576115755) (lf 136355146301546) (lf 34638576115755) (lf 34638576115755)) (node (lf 1576312102422429726) (lf 7231979454286396899370) (lf 1576312102422429726) (lf 1576312102422429726)) (lf 3178789)) (node (node (lf 125906229502117) (lf 123157382692916) (lf 125906229502117) (lf 125906229502117)) (node (lf 117111478853827) (lf 1130514567211335702) (lf 117111478853827) (lf 117111478853827)) (lf 16712081637) (lf 3277145))) (node (node (node (lf 614411) (lf 14630469643) (lf 614411) (lf 614411)) (node (lf 3288719403) (lf 8486529200181396406336) (lf 3288719403) (lf 3288719403)) (node (lf 130306155323533) (lf 138002266783818) (lf 130306155323533) (lf 130306155323533)) (lf 16174948529)) (node (node (lf 12147990681) (lf 126454038577176) (lf 12147990681) (lf 12147990681)) (node (lf 6863008549520194945170) (lf 123159530176596) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1728659) (lf 828753600296828940) (lf 1728659) (lf 1728659)) (lf 17248952545)) (node (node (lf 6375596055) (lf 9150593961442522431532) (lf 6375596055) (lf 6375596055)) (node (lf 1564735) (lf 1130496974085505032) (lf 1564735) (lf 1564735)) (node (lf 140752589668560) (lf 1071961177267748926) (lf 140752589668560) (lf 140752589668560)) (lf 3506477)) (node (node (lf 127005875298467) (lf 105565330604086) (lf 127005875298467) (lf 127005875298467)) (node (lf 8412670172895966150788) (lf 137999044771866) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 1630363545429098570) (lf 3539301)))) (node (node (node (node (lf 548883) (lf 3375481) (lf 548883) (lf 548883)) (node (lf 1450121) (lf 8486529194683838267446) (lf 1450121) (lf 1450121)) (node (lf 14027399305) (lf 1130534359360454692) (lf 14027399305) (lf 14027399305)) (lf 16175177933)) (node (node (lf 139275) (lf 8043555118842196099096) (lf 139275) (lf 139275)) (node (lf 8781505959783715651750) (lf 8634058121173113978952) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 16040714443) (lf 1130525565414785092) (lf 16040714443) (lf 16040714443)) (lf 2056403)) (node (node (lf 10268893331) (lf 8634085118581622439964) (lf 10268893331) (lf 10268893331)) (node (lf 105015642841239) (lf 128657491050586) (lf 105015642841239) (lf 105015642841239)) (node (lf 66526426865689) (lf 936849887898239002) (lf 66526426865689) (lf 66526426865689)) (lf 3260681)) (node (node (lf 3422871587) (lf 102266661453876) (lf 3422871587) (lf 3422871587)) (node (lf 12953575609) (lf 1130488178260787212) (lf 12953575609) (lf 12953575609)) (node (lf 13134604253569890156580) (lf 1071964470836396100) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3350935))) (node (node (node (lf 4630814725) (lf 3383707) (lf 4630814725) (lf 4630814725)) (node (lf 129204361715875) (lf 112162668904506) (lf 129204361715875) (lf 129204361715875)) (node (lf 120410282221763) (lf 1103478677137915946) (lf 120410282221763) (lf 120410282221763)) (lf 131407411994831)) (node (node (lf 5436219409) (lf 9150449835259330035736) (lf 5436219409) (lf 5436219409)) (node (lf 16174686383) (lf 8634031101774372962380) (lf 16174686383) (lf 16174686383)) (node (lf 132505178595533) (lf 7231754255613330292744) (lf 132505178595533) (lf 132505178595533)) (lf 8121147447)) (node (node (lf 50031738724379) (lf 7822239236948668891180) (lf 50031738724379) (lf 50031738724379)) (node (lf 12416639129) (lf 9150621013826612281444) (lf 12416639129) (lf 12416639129)) (node (lf 122610245066955) (lf 936849888703545382) (lf 122610245066955) (lf 122610245066955)) (lf 3227927)) (node (node (lf 10773348927598900822020) (lf 8265096207105371308084) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1728707) (lf 1103496267310956556) (lf 1728707) (lf 1728707)) (lf 16040911015) (lf 3178833))) (node (node (node (lf 9740205138888510980100) (lf 12482723851) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1351106279510409228) (lf 136351925076026) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 44535388872717) (lf 1103489672657010736) (lf 44535388872717) (lf 44535388872717)) (lf 132507192107185)) (node (node (lf 1728659) (lf 8855392002071987912728) (lf 1728659) (lf 1728659)) (node (lf 3557187619) (lf 9150639015030982262860) (lf 3557187619) (lf 3557187619)) (node (lf 8855446076609906966672) (lf 936849886690279432) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 2056411)) (node (node (lf 19059154970) (lf 9150485875051465343020) (lf 19059154970) (lf 19059154970)) (node (lf 1414164371814629418) (lf 138002266234954) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 14967070927) (lf 101166881636400) (lf 14967070927) (lf 14967070927)) (lf 3162407)) (node (node (lf 1368103) (lf 9150620987438333214772) (lf 1368103) (lf 1368103)) (node (lf 117111747322053) (lf 1130534358420930582) (lf 117111747322053) (lf 117111747322053)) (lf 2040037) (lf 3490139))) (node (node (node (lf 80999653353768227677749252) (lf 1053967664244621323) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 3154468903) (lf 126456722931776) (lf 3154468903) (lf 3154468903)) (node (lf 1062963875027697804) (lf 134705074077790) (lf 1062963875027697804) (lf 1062963875027697804)) (lf 974947)) (node (node (lf 14295670937) (lf 131951596797976) (lf 14295670937) (lf 14295670937)) (node (lf 169332575739940) (lf 125358553464916) (lf 169332575739940) (lf 169332575739940)) (node (lf 48933972369477) (lf 7674638245168773726220) (lf 48933972369477) (lf 48933972369477)) (lf 3187075)) (node (node (lf 15100780697) (lf 9150620983040286703660) (lf 15100780697) (lf 15100780697)) (node (lf 11732412989545260630046) (lf 138001058430984) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 6778806339) (lf 999906881764573252) (lf 6778806339) (lf 6778806339)) (lf 3244337)) (node (node (lf 11208532105) (lf 8633977046484216512566) (lf 11208532105) (lf 11208532105)) (node (lf 1695945) (lf 1130494776941264932) (lf 1695945) (lf 1695945)) (lf 131407546245323) (lf 3391851)))) (node (node (node (node (lf 1335429) (lf 3473785) (lf 1335429) (lf 1335429)) (node (lf 58827831877675) (lf 128655075131446) (lf 58827831877675) (lf 58827831877675)) (node (lf 14027399305) (lf 134702523793446) (lf 14027399305) (lf 14027399305)) (lf 15906480301)) (node (node (lf 647215) (lf 7379508360984463310872) (lf 647215) (lf 647215)) (node (lf 62126769446957) (lf 123158724870216) (lf 62126769446957) (lf 62126769446957)) (node (lf 1712209) (lf 138002265997386) (lf 1712209) (lf 1712209)) (lf 1728691)) (node (node (lf 1253401) (lf 8634112140179386712092) (lf 1253401) (lf 1253401)) (node (lf 9076653869361651925158) (lf 9150612004428334268512) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 66526426767385) (lf 792723700276658212) (lf 66526426767385) (lf 66526426767385)) (lf 3195149)) (node (node (lf 15235063971) (lf 9150449850652492824628) (lf 15235063971) (lf 15235063971)) (node (lf 17248559295) (lf 1130494775330652172) (lf 17248559295) (lf 17248559295)) (lf 15906676933) (lf 3473729))) (node (node (node (lf 13221568645) (lf 864785690750451723) (lf 13221568645) (lf 13221568645)) (node (lf 1053937981860438178) (lf 116560715481146) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 129206509461699) (lf 855777395541000234) (lf 129206509461699) (lf 129206509461699)) (lf 8855513644349823500462)) (node (node (lf 14026940557) (lf 8265042148516679974936) (lf 14026940557) (lf 14026940557)) (node (lf 16174686381) (lf 9150566957436944203852) (lf 16174686381) (lf 16174686381)) (node (lf 123709085556937) (lf 828753600028393480) (lf 123709085556937) (lf 123709085556937)) (lf 2023655)) (node (node (lf 85232590957989897477251082) (lf 100067101294636) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 12416622745) (lf 9150666049822886068324) (lf 12416622745) (lf 12416622745)) (node (lf 1126021967331868874) (lf 7231979452087373643814) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 3195163)) (node (node (lf 125905692565667) (lf 9150539922645040398388) (lf 125905692565667) (lf 125905692565667)) (node (lf 1613893) (lf 1130534357749841932) (lf 1613893) (lf 1613893)) (lf 16711999717) (lf 3342673))) (node (node (node (lf 10268778629) (lf 13422362635) (lf 10268778629) (lf 10268778629)) (node (lf 130303739125901) (lf 9150503900445091135552) (lf 130303739125901) (lf 130303739125901)) (node (lf 1495239061920055308) (lf 1130517867491098672) (lf 1495239061920055308) (lf 1495239061920055308)) (lf 141303419363537)) (node (node (lf 14161240211) (lf 119856968712216) (lf 14161240211) (lf 14161240211)) (node (lf 12550840499) (lf 136353133035596) (lf 12550840499) (lf 12550840499)) (node (lf 6107603027) (lf 7231979435594699227144) (lf 6107603027) (lf 6107603027)) (lf 2056429)) (node (node (lf 1286299) (lf 112161729380396) (lf 1286299) (lf 1286299)) (node (lf 105015911276699) (lf 1103464381204840456) (lf 105015911276699) (lf 105015911276699)) (node (lf 1585320401457315920) (lf 8781505959779352690736) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3309863)) (node (node (lf 10847144912193109417990) (lf 9150666023434607001652) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 125908377247941) (lf 1130500273828397082) (lf 125908377247941) (lf 125908377247941)) (lf 1974473) (lf 3318163))) (node (node (node (lf 95118293082253) (lf 15435874315) (lf 95118293082253) (lf 95118293082253)) (node (lf 7449468967) (lf 131954281152576) (lf 7449468967) (lf 7449468967)) (node (lf 5436465227) (lf 1130511271360757822) (lf 5436465227) (lf 5436465227)) (lf 811059)) (node (node (lf 14295670917) (lf 94568469331996) (lf 14295670917) (lf 14295670917)) (node (lf 1098979476296319140) (lf 9150639019429028773972) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1531287650886656068) (lf 936849886958714892) (lf 1531287650886656068) (lf 1531287650886656068)) (lf 3260675)) (node (node (lf 12953264273) (lf 131952938975276) (lf 12953264273) (lf 12953264273)) (node (lf 105015911309487) (lf 1103492968507588616) (lf 105015911309487) (lf 105015911309487)) (node (lf 15772459235) (lf 999913478834339920) (lf 15772459235) (lf 15772459235)) (lf 3391797)) (node (node (lf 1450151) (lf 8486421108292781178934) (lf 1450151) (lf 1450151)) (node (lf 1892547) (lf 1130500274499485732) (lf 1892547) (lf 1892547)) (lf 131407411765419) (lf 3162479)))) (node (node (node (node (lf 1597603) (lf 3219847) (lf 1597603) (lf 1597603)) (node (lf 90068884532267569981440010) (lf 8633941019886220738618) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 58829979607107) (lf 1130514568285077542) (lf 58829979607107) (lf 58829979607107)) (lf 62129856897071)) (node (node (lf 1695919) (lf 9150395792063801491480) (lf 1695919) (lf 1695919)) (node (lf 11216124835161333678124) (lf 126457259802696) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 62128917192777) (lf 138002668650576) (lf 62128917192777) (lf 62128917192777)) (lf 958565)) (node (node (lf 12416393367) (lf 9150666010240467468316) (lf 12416393367) (lf 12416393367)) (node (lf 9076653868811560468630) (lf 126458870415456) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 52232909905995) (lf 855774095059959844) (lf 52232909905995) (lf 52232909905995)) (lf 3326221)) (node (node (lf 12013887651) (lf 8265042163909842763828) (lf 12013887651) (lf 12013887651)) (node (lf 1153027620231119024) (lf 101164465954828) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 1892455) (lf 3162443))) (node (node (node (lf 1351813) (lf 1008900880973791243) (lf 1351813) (lf 1351813)) (node (lf 1417261) (lf 123157785346106) (lf 1417261) (lf 1417261)) (node (lf 1053955576194228418) (lf 1130517867088445482) (lf 1053955576194228418) (lf 1053955576194228418)) (lf 1974385)) (node (node (lf 1450129) (lf 9150485864056349065240) (lf 1450129) (lf 1450129)) (node (lf 12953460881) (lf 9150593979034708475980) (lf 12953460881) (lf 12953460881)) (node (lf 123709085556881) (lf 7231889363602151653384) (lf 123709085556881) (lf 123709085556881)) (lf 1693419988264583256)) (node (node (lf 120409073885339) (lf 9150422824656682041388) (lf 120409073885339) (lf 120409073885339)) (node (lf 136902151184537) (lf 128658296356966) (lf 136902151184537) (lf 136902151184537)) (node (lf 1826911) (lf 882796792335859750) (lf 1826911) (lf 1826911)) (lf 3391773)) (node (node (lf 15369347237) (lf 9150566944242804670516) (lf 15369347237) (lf 15369347237)) (node (lf 55530505183301) (lf 1130496975025029142) (lf 55530505183301) (lf 55530505183301)) (lf 16175128777) (lf 3473749))) (node (node (node (lf 900803498022609028) (lf 14227767307) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 1062946280693907596) (lf 116561118134336) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 130305886871749) (lf 1130534360165761072) (lf 130305886871749) (lf 130305886871749)) (lf 16175177905)) (node (node (lf 12147990675) (lf 8855446045267516456984) (lf 12147990675) (lf 12147990675)) (node (lf 12282388643) (lf 8486511196778003169364) (lf 12282388643) (lf 12282388643)) (node (lf 14295916739) (lf 6272586616372495335436) (lf 14295916739) (lf 14295916739)) (lf 140754267570412)) (node (node (lf 2080595991) (lf 116559775957036) (lf 2080595991) (lf 2080595991)) (node (lf 1126004372998078618) (lf 1130493675550572552) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 141302345490641) (lf 1071953475720118320) (lf 141302345490641) (lf 141302345490641)) (lf 3260715)) (node (node (lf 15503515811) (lf 8633913996089433210934) (lf 15503515811) (lf 15503515811)) (node (lf 8412670172896167502018) (lf 1130511268944838682) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 61030076801099) (lf 3391845))) (node (node (node (lf 112710479093893) (lf 16107044871) (lf 112710479093893) (lf 112710479093893)) (node (lf 12819243183) (lf 9150503904843137646664) (lf 12819243183) (lf 12819243183)) (node (lf 7449731147) (lf 134702925807678) (lf 7449731147) (lf 7449731147)) (lf 2056437)) (node (node (lf 954862087250788484) (lf 8412553052910864777244) (lf 954862087250788484) (lf 954862087250788484)) (node (lf 30239992635415) (lf 136353669906516) (lf 30239992635415) (lf 30239992635415)) (node (lf 2023647) (lf 7674701295563557027852) (lf 2023647) (lf 2023647)) (lf 3416479)) (node (node (lf 123155772539024) (lf 7822239241346715402292) (lf 123155772539024) (lf 123155772539024)) (node (lf 105565935550638) (lf 134699301928968) (lf 105565935550638) (lf 105565935550638)) (node (lf 15504007363) (lf 7453367415764194721854) (lf 15504007363) (lf 15504007363)) (lf 3359035)) (node (node (lf 12416589989) (lf 8486457137089800208438) (lf 12416589989) (lf 12416589989)) (node (lf 48933703852101) (lf 1103489671851704356) (lf 48933703852101) (lf 48933703852101)) (lf 9224444023324234301610) (lf 3342703))))))
set_option maxRecDepth 524288 in
private def p31785 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x103c6ff4ed78d9e3b5c7398bd702c6370462e4edf982a3a9c7418c31031a09dc02482f903a21d4c37a8725173a0184054847b01323b5c7398bd702c6140462e4ed79cf23b1a3b8c2590da20a243b88ea71dbe3b841be838106520c44625838304e601943678ba304863b5c6e08e791d993b5e36b86d50cd625dc3208bc902be07c45f18c071d3e052c76b4ee184b23b7c3b88ea71d060a243688e9d06fa0e041888c4b17460e0c367800708ea11ec24080a1018205ec2a88ca0800f019412180a7000d3b7e3b88ea71d063ada76ec0c5018e39645ea4edb9c1e2f8276cc04b0002041a76bc0a700563b56037829d1da71c5c3b6c81f0ed93b4624180a09d9f20343974ec1901a1c923b8c1f11d811bee37d87709d9b3b345f4816717713b360af81631799001e13686cf0d9a0a74738876b000e011c3778bbf0eb2383c10d85e3178d3b2e031806517a93b2605780ab16f93b061448eb504b21b441be838107060c1c18880b301423ae47608c351786312c5ed827302be018c23a80471ce202bc2428c6a9d8f2f5c0af8bc09d8b2f540af8bbe9d83312c7608bfa9d8705747334ec1848230d275fc7a108451cb640e872c9d7b012c735c0991cd61c2275bc1fb18691cee3fd873a9d6b1b44366819904793abe20383e29ca70be41c18eb284b309647518c5e84b3096472986d7052209741428e9d18e93a4613480490da20264738872507061bd41bd875305f2074273fce7507060be41bd4e5d9cfe1d3a12cce91022e3abc75c8beb1d6e0be475a8b89008a394c12c8c5f04aa311c1338ebd0dde1cb43a78e75185a0c445e78e5d02be041a75ece911d6e3abc729825918be3ad45c480ab04aa311c133823f0da21a44343876b02360a741c1837d024e3aae144831a9d233abc7558e911d7705740be4eb982b23a7a75bc6d11d220dea75ac20518e93ace14e8e0903a13ac640e874e9d5f394c756cea31d4f1b5c36886cd04be098c1428ea69d57394c36b86d10d9a026c1be82b90166097c754c2631d4f064c11e4ea5903e1c8a751c6d11d4309fc1c9837c9d3f1b4436781469d3b1b441c7837c9d37026439286f50e5e042274cc0c902293a5e39887fb0ea93a2e083804b0e5a39fe40e87089ca71b44748837b1ca63a4473f8e831d16311a74ac40f00bd3a4e22384209d230e3c63a4e8b9d162f3a741c6d10d9a3a0a747c45d08813a2e7458e5d818a031c72e4e8d9b82328a745c0470da20dec1be82f904ca0a240868c2d0e6606340e88e898df61d5a743c56d0bce1c1e38387ec8fdf20943f74e858eae026437d87289ce71b443678e729d070a1411c4e819b8232b273fce7917d6057c5e78c751cfb1b441848e7b871e0dea73cc6d10d9e39de0ab81469ceb06340e84e7381a20522738c29d1cdf0264736c76b1cd720743904e698d9e1b34057829d0ed61bbc390809908ee398a733c0390109399636786cd08fa398e7078c9a9cc31b4472fc09b0701201632287038e06201272ece5917d5396e0e18e0c9cb31b4436781489caf1a3c3438e5587f612442814e53861231d2728c6d11c9f0a341be4e4d8d520f3c27d4e4b8d521b2a724c19b033a1a622abce390aad1b0e27987c10d861c1638288189c8f044418d4e4580f211ca721c6ad0d7d3906097814e9b73204437fc6ff104636e2712ce250efd38fe4088777904a1dda380c8130e021e541c24e3d85220e12719c0c10305156e369855b1c66208a383c707104320843694e3b8d6a1a94372832d0d9538e671587d89c6f37ac01047918e0e1e4271ac7070f220e1a3dec7bd0e02209e41386d29c6720943ec47798ef20e1c38087949c630bb46f6c6d31bda1de2717c3871c5b1e4c715c6ff10461b4a714c69d0d811d063a08e27902a1ef23dcc7b90f9720bc3e54e25905e203a711c6d106be0d8417182369c431d04162c8150ef10ac616282b10141387e32586de9c3b006c00e85869c370a1411a4e19850608da70bc609086611aa269c813102a1f6a264c4c9013a134a70ac19503260d8a709c35f06c6064c708c285046d37461d68dd09c1f122c1d684449c1b1aac19a82f69c17046c06480f89c131d3c703c81d0ed50d8e36883629c0b02742a84e03813a05fa700c6b707f537fe05c812500bd37f63fd87309bf7122c6fcc3fb1bef16a46fac5b10d3137ce16b82f69be31a7c2c88def8da61f846f6c815104d37ae0ca81970d3137a635b848b07f5379e3668b851bcb12342224de3892a02826f0c6890d26140a253c477094d377e08d8ddd819203ea6edc5611bb3121c2684dd78d9a1b445244dd5817e0b1a6e9c2810c753746245843c9b9f159436f455f8abe1b7a6e6cb790a462e126e5c17d02fe372637586de9b8f140c35b8dc49b7f0e9c6df4dc5890a101c6e1c3a507f537062b084870aa136fe22c8dbd890610f20e5c6d3070a208c41287928373072c0dc80209b3b209c380877910461bfc4088d9c9b771abc28a86c29b731a743694db78da61f2c6dac82f104136ce0cc82349b631a74360858d1b5f20443efc8250fbd36b63698765100e20a26d5c68f0d0636a630b86de9b4f106c29644c5896213140504da581ae05126d1c69d0d5e1b0a6d0c4df09c200826cfc69d1b3b1b0c33982ea9b370a5c3244d9985a60da41a74d9783320a0c0f44d95852e092235fc69d0d7d364e24d849f157d) (ReplayFast.packedGroup 6 0x1b5c43a8e6f840e097243ac2990ee221823b6c00704b20a6404787710eda21845df476d8dae1b3410a85e3040e2eec12e8874869b1d6c3b682a0800f0a645e1877105321fe404f86d10d0e1a4418d837b000e057c0b386cf17b639bc63840078ee20a643fc82850da21a1c348831b06f60e0c12c847f011e1b3c3478c35000e2e8c75c8bdb069a3704281434d84b21dc414c87f9050a30d42f18bef08fe019c047826d0dae1b543358c6b015e19041a64e7d84822e4a6ffc0331bfd2fbe3b88bef183139be7728e9e97df09643b8808f0532218460885e30dae1b34103825d17de21d6120897290c30a143fcc6d10d221a1c74e831b07010a663b88e7d05311e9e7078c1e8e2f207c38b46fd9cde0a82207c6cd0d9e383a14cc2590ee20a64207808f0d9e1b3470788750482300c1038c66869b063402486d10d9e1b345858a471e0604c437780990ed61c9415186f507061d4c1bd829f85f239d214cc40f1ce63b2c14c859f011e1dc412c86d70daa1b3423f85e3069a2f4c024829f047e09041218bd1171e082401d8b5b01561fe437e866b16891bf620680b7090a37141fd808917be0e84223802917ce108c20187a7009e1bf438947f9847e1b3431f8641052e2f8c539840d016e12143fc84d0853f39cc0c6804904da1b44366821b0eb21d6c37786f30ed61d4473a82f906f60e0c14f829d0c8202ac5f1897316b61034430434d84b2103c3b8834d1d8d3bee36780af1b82308a763c5e31d8e1404614434d84b2103c2f182990b46168477d8f010a4a3c146da834d1bad3c162808b509b6b19ec3698db510153c0e3908759013204c410f4f018d9e1b345874eff8a02328277ec50117693bee12c840f0bc63b1e36786cd1df53b066f7858c881f39cc765829904b2023c13687710da21b3c3668c1117aa01247078501081e30f4622847f02c6148c04c87210e461c9437786f30dea1dac39b87a10ea63b0476381d105f20dec1c182a31daf18745874ec7847e1b343678e0f187a11fc36b86d5001a00440c48135084e10845f9814b0c3a01b45898b990cd602dc01d80849d83012423f826d01321c8c37987a10e421bbc3b58e910542004430e8426853339cc12c808f04da1dc436786cd1c1e140414c8e7d182231145ea8c3d0902019c20780490a02311436881631d820264738872507061bd41bd875305f2075a760c501188a148c0b1806700923b0404c840f814602bc0558c3f16ce103c7744ec1847e019c02487230e4a1bcc37a87370f421d4c0eb81d305f200340088e61026a10840a5844700da022c5cc4e7d8da21b3414282391cfa1044430cea700623b5a14cc5011ce60964047826d0ee20a6443a85e31d7e2f4c4308c289d7f0194024818d020e323e10d8c0b8ea2207c3ad486184b21dc4047829910ea178c23f821500ca09b436b86cf0d9a058c291886112c6097410382091816026439286f518321d4c0834c0b81562dba43ac0650a021b343678e0f1ce62f8460f8c9902c606342408e91014602bc05580a719262de45d681210c4f00c474a429980ca140436686cf1c1e39cc136823f0482090c43a863f0c820a5c14c862717c2307c64c81630092041c2408e84960f3b043a946278d9e1b3423f85e3160e189c0248eff10c1189e23f85e3160e1b3c3668ec70c4e1bd43a9810718462f4c5f780b7090a148c01d840d09a229843fcc1750109189e3fc8626960f01945da8c0b1852328401d8049016e0224083844708ca1d4464786f307463afa43ac5011ce609b477e847f0bc618843fc86f50ea621d461488798092041a43ac6cf0d9a21e42e088751e022c1a43cc6cf0d9a21e45858f01820e3bfe2918bd29dfb090c11f80650a021b343678e0f1ce609b45d68be1183e326402481070902058c3a986f50e4a02640578c93016e3b0a77bc3bf1be13b1e0328b97171e2ed476381069deb1c8440e87149cfb1b443668285047239f47534ed781623b5a778c0a7048e0a82776c03101093ba60198ed78242017a37cc4830df13b1e3a981630dea3a3e39280989cfb1b44366828504720e0412a830904252a3e0c3823c820f06340e9408f8ee2096476b8ec70146041c04780311de9023e60a8ef7186206347398bd70146023c13b80490d9e1b345b580ad18ae39f46e0821318ba00ec74786f30ea2074c2cf8e0f081a37146298c510bc6148c5478edf8806316a747cee90eb61e8424286f918a6178c291821b084a08fc22380888df31b3c3668e8e820f3b1c05180911dae09643b88c1504ee01245e08ef71862063475c8edf17ae074406387550df21cc4083811718960e3c75d4ec79dae1dc460a82591de23bdc6188efd1d8e3bb277ec6cf0d9a39cc5eb8e0f18a6178c2808c5d1df7148c5874ef98bae0fea77bc6d10d9a1a443438285047209541be8381047a0ca400b80b30636084c77ac1211de7104402f4ef18da21b34031806517ae30c472c82851ddf006c11e4eed9dd209dc02480990e4a1bd43a98edf00921b4436681d11cea061c6188eeb850a08f276fc6d105f23b7a763ceb91d8d3b960ba85509daf3b5c3688edf86f60e3c6254ed78ee2096476f8c57182a3a9c7418c31031a09dc02482f903a21d4c37a87251dae3b92774c6cf0d9a11fc773ce0f18a53b965ce80610d9e370462e8481013202947708b6a9dc70dd40504ee18066)) (q (ReplayFast.packedGroup 6 0x1b0636088238da6204441288229e371fec3934f078cb618e2361c69d09ae143c36147058e0a1f02269c4d30ab138d620684cc8eff38d43bf4813902a204a75ac7290131381e7398bda8f7720943dd4c8f859a0bb20e7ce79039d2a3e2e0863c86d708445b94347840e098a0e7cf0717ba323c0e781ff87063c6c6eb41cf83fe3c1c5ee8c8f1e3a0d1c5eb826b0daa1b5c1b5839f039e2f547658a8f04ba2f4c102818d16b6086c05587598eb2381c14e41cf8daa0d1c7838bdd191e0dac1cf833b039e1b341418bd3142e0c0474c8bb886d71b34368836a991f073c1a38bd71e0e2f7413581ff0d221a1c17c81e117a60c5c1918c8f042a2d3475a8dd6948f19045234eb58d9a2754737c2cd06a61dfc417877505d9323e0248bd51d9606346478e74839f0d1c0ff8e6f039e2f4a737ceb5151f1b5c78e825d03da2f6a1b5cf1b143d073e1a38f070daa073c1b5839f06520cec3668a17068e3c1c5ee81ff0dae1b34368830112e62ee408a801b047a39ba1b5cdd71e0e3cbc5e9834717ae2f740ff86910d0e3c6c18b832f06d6028c05580af030a2d6c5f184c51dd10dae78d82f9009209ac3668f3106d62a3c3ab874f0fae2074394876b054218fc799887d01313cce3668475014218e40608beb08f62f8a547c0490d9a1b445474f3180921b34368829d0ede20343a98a8f9cea07445478bd49e5f2f4c5ee86910d0e1b343688bb9063e0c0478d89de9e0f0d1c7838f1317ad3c863a981d09e0f3c7c34886871ce63c8474e831b1e0e312a1a3c1ff068d3c961c68bda868f0d1c78f86cd0da225cc159837c97f707dc18d43479bae1a44343834717ba3c741598f1b041a2fea791c20d062d3c7636689729e371b3478d836914e53c6e3668a16868f08341a34791870a1e443bf43479ce61b341a382b312e50d1e3668a730d221a1c18c8dd70d9a318c1b48a1683ff375c11f86910d0e07fc74183471e4639cc7908f1b063607dc78e8c31048a07c45fb42eb8d460baa791cbdb068f07fc78f8e9c83ff07fc1a38f2517b907fe1a38f2305f23c8411f8f29187207fc1228eb9174d3cb663c847f190d3ca636686d11e5107fe631823f0d9a1b445fe81ff189a3ae45d3824318723cae0c9823a9e431b447904f2385f20d1c3688bdd1e433c7c1c04347847e1b5436686d106ce0d1c79082f906d229cc7918bd5047608e400d819904f62f4c1cf8301067604545dc4f238d9a08fc3688e731e463ca611d8f2780363962791cbbf06023adc6084f21868e0d9c11f86cd0da23c847398bd51e46061c11d4f259ce63c82791c23f0d9e1b5436b86cd0da22f5411d8239002e007c0c981990136027c132827b050e11145e88bd317ae2fac5f0824700920744033847f171e1d5c04487d7088e1e9421183a317be11945f1866b0c822d125fdc1f7062d0d1e1a38bfb040e2f6a5fdcbd104822f5c5d1c20d17b50d1e1a383670d9a3c941b48a731e462e8c10a83991d721e9c5ce824517ed2e8e75c8ba3048a2fea791c6d51e46069436786cd0da20cf419a833b168e2754475869d028e0bac0ba877d16461e6c40d8dba9e4b39cc1b38f209e47080c1cf4d9d9b3a1b4a790c6910d0e1b3450b831903f60c7a78fc28d04fe001a78eceb917393c6e73986910d0e1b441488007051a3a741c0831b1d7207c43d34ec381663b0a78cc6cd051a122478bc6530c713c565ea85e317c137366e68b5a9e270a440038f11851a3c3e36684931e013c363668f009e170304784c48901413c1e1488007051a1b34368838103ca3c16249863c9e0702c47764f018c7a170431c4ee58522001a76ec309022939f640e87588f4f1e9c73e8b989d8f1b3c3668e919c1e30f273fc2850da21b3411c823d047e061c7484e7b87060a8a5c9c80d0ea521d605580a716a91e9e123824317e51c36406870c8ddf1b3c366847f0f4d023e0238f02800f1dc436786cd000e1e9c36786cd1c1e023a14cc0af0131023e047800718cd023e103808e852b20bc3bf408f80920a54003829904b2023c13686cf0d9a08447078bc718062de40c480ab004e21d45c982a10c3a074c3a786ef0e12012c5f7c119192d2e4e02486d10ed61bbc3a781d105f239ea43ac23f04823a0c61e4861874e11ca379c0ab014e3b2437c8b5485ff027c2224295800e0a6436786cd052a383c5e342958ee21a1c36686cf04b2023c00386d1052a0dec17c869105320c6c17f80471c1e01941368c1f031a39d43a886f30eb6086c120820718050bfe20782fe8edb0a141be42ff90c230f214ac007071e103c6334007800e0e3c17f8bef10ea063412c85e30092019c047826d0da21b341bd82f91cea1d44379875b04360a5453942ff84b221d42f1876d000e2fbc23f8067011e09b417f815f1cfe0904121820717a23ae45c94e7f831a0124368821b0eb21d6c37786f30ed61d4473f829c8deb0cbc1bd42ff831a012413686d10d9a3a4404c82410e4a1bd43a981071cea168c17c82ff06f60cf419a89d5168e3b1635182eb1c7e1b0243ac259011e0a64033847f17de001c3b688751e023b947418edd009209b4368838f06f60be47628eb91732091c7634ec580ce3b14781c0990e4a1bd4397810c9e033a0c05180af0156029c61f8b6717320e3c095803100be022425b81849dcb3a0c7728e791d893b9674881891d8f081c5f94875800e) (ReplayFast.packedGroup 6 0xc0c641813104e6001c368827f1f420df2181c13104e632b41818f351f223112181c273185204c4656847f00c60584022827901321c9c3fd878b0a4a2d441a4836f1bae0c0c17d85df1b690d26031816104f20d242d08a4c8f13009c02745e1816a11ca2d1c4830a43030c050436d841a31d212cc259190d09ce36686cf1c1e09ca17ec02500e509ce29185a31806148c1398c3d0b46099404d813119362d3c2908e6502c6018c02286cd0da20d2c52485e10f1209f462980ab01321c9c3fd878b0fa60dbc1b6838318ce0bf47c78123030a154c2a247898a4609cc61e834b0b4609940b18c1f031a1e2417c83011f1e319c644c1231d311e26022836f1e421e22139c5a304ca026c09885231cca058c0318045050a3cd413d8c79183e314c05580990e461c9c40f87fb0e6e1e2c139836f06da0be418083831f1e319c091817d022a052c062813284e704c4732806302c6168c13280450a4609ec62980ab01321c8440e87091e6a307c1428c7904e62d3c2908349149a167c6e28c890052013c2018c96949b0264392880d0ea63a140eb8191060636d22d1c2731d3a1214139c1310a461484732816300c6011464980ad04e6099404c87270ff61e2c2d18c3d149a300e78f8c78949b148c6498c9b0daa1b5c368834b149a09f46014a4d8a463c3c64d45a39cca018c0b18c93015a011413280990e521f5c3fe8c9b169e1b5436b86d1050a3cd413d8c79183e19ac6298641149a18941a485a18b4616846da4c038cd6314c3208a4c860f011436686d11e6a08f460f801f030e064c13b8c030132009c3908e85103a167c7b142738a46324c0568131193639940b18063008a1b447828c3d04e602643928727101a1fec3a9878b1ed23e2c1c082f91ed6307c1838c669ed7011473a4f698a46326c64986d50dae0d2c7878f6903ee19aa7b4c6d1149a19040fb8c529e1f058c1398f6a9e0b04c42918c9b1cca058c03180450d9a1b4479a823d183e006c0c3819304ee300c04c80270e421c9440e880d0e121d4c02581d1022e0be408a83811f1e0c0463c41318d9e1b3470781308ebb1c343ae41319e0a04c40318c991e1e3da4132828105160a341438c5d1852320c62280ab031a05847ce841d1bad3e7624480450d9a3e747424f699e1a3c3e7828c990a4a2d440988063008a328405684771e1e0994145828d050e30a46418c45031a058404c87230e4a207c406875b0ea6087c73a85e51ed138261518e091ce93e861c68c709e0b3c3c1468f051f153e762cf8f898ca618ca782cf051e1e148c0b1813100c61b3c3668e0f1f113e6e05580a517393e26143828b0502099404f8045187a314c60f8653031a1b3436886330b3e074c3a9880d149a1d743c48219052e0db2782cf0f051a3e2c787828b04ca148429181630262018c36786cd1e0a383c0228b4f1926307c0568479031a026474287230e4a207c406875b0ea6087c0e885731ed13c1678782870a463b1a74ec0c10141196e36b86cd0da208e411e80a103263e72098c1311e0a3a74146865b19053a7632d8c831d3a31c278bc63f05453c3624486cd1e2d3c167c48f05051a3e2a782cf05091e3c32782cf890a4631e41468e9d18cd196e03186d70d9a1b441a58c451e6a0a1c11c8f9b047a30a464c8187032609d4782865b19413c1602286cd015a11dc742859f1e093e7e26080a09f3302cc0504f898a4604c403186d70d9a1b441a58f891e6a0a1c11c823d030e064c7cd8f990cb7121431c80a10cb63e7605b82629f371b443668287047a007c367848f08893e6602286cd1926307c24980ad08f209d431e8f978b3e3a127cacbc5178e3e4e18284269f230d2c36686d10bc629227c7cbcd0a462f1a7c6cbcf08fe2f1a745ce8b04e209cc7c08c869d173cd461c8f811d153e1e7458f869cc71b3c3668e629f171b3c3668c831c1e148c63c4f899d8e148c6224f87987209cc6434f85839e3c545f544278bc6109a745c2711d153e0e38687b29f031b342d7430584e20d2c00780110272107c10f42fd860a0bf46da4f7f8e4202627beced904d630e27bdce6d01313de636786cd08fa3b6a736ce6d05453dde36786cd08fa3dd67078c789ee73dcc13b827918353dce6168275190d3dc67078c989ec71c247b14f6f8a46151a7b6c5e3161d3dae36786cd0da20d2c51e836f1492148c29085e1183e2d3c7b4c30305f636d27b3c5e314713a1674281d29ecb186c0034f6387f60ff40274f61841a31c2790c80d1e413d5e36786d11eae0da451e4f5b8d9e298a735c0451eb51dbe386876e80a739ac0294f5f880632027aec04500a53d6e013804a9eb3311c7a08c0e9d231b3c366806500ce3a4276cc27104ce3132745c279188d16be2d7863c8e67011439987d70eae074400680031d151cce02287110e663b62732c4811cc92c1e58381d69eaf1b3c5024f55989a0c045e04f538da209fc1c04ecf9d9e1ce2752c01301323a943784f518e5208647a7c7d70ec13d367a68bea9e83064c7a04f4d8696311a7a5c19304bd3d2636686d104a608e27a3c2810caa18e27a2cef501313d0e618834b18993d0636686d104a208ea79fc70d0e313cf61a582189e771b4479cc27f06f93cde03282189e6b1b343688f1c8f0320943c04f338f6e1e3c38f4f318ec21f5c38e4f2f9d462f5a3cac8130f293c760cc82830479))) (q (q (ReplayFast.packedGroup 6 0x18c022821f07420d247b980990e4e1fec3e980530d9e1b445f7878b1942311406183f08f17058402985468743058410f805300c6011436786cd0da2027c2498f7301321c8440e87150e121d1c2428a3d069630fc3998f41047a08e40128c07002e006c0c3823f1cd606ac037811705d2052c07c421f8f160e8410f8063008a12441a48f73190128be40f87a087430e843c5c47508f611dc1a48e628743058410f805300c6011436786cd07420d247b980990e461c9440f880d0e6e1d6c3d0872f145e2934707850104e63e54621878a87e309ec05043a18922087a183cbbd0841087e0298063008a1b3c36683f1194e087c6418c1b02c6383c63c83491ee6096404c87210e46207440f87090f423a2c1d08011177a0ff41834ca78d9e1b3423c84771ee1087e1f880530d9e1b441a48f73043e28f41a58c11188709ec790421f8d9a1b3c707806302c2011404c80530da2087c6218bef0e4e1fec3e98723103e1e840b0805300c6329a621c3fd00c6058402283a100220c1e7cb83fa843f1b3c02986d1043e0c1c5f7c34b14790c1e36686cf1c1e1c9c3fd87d30e46207c3d0816100a6018c7828bef0a861554621827b060e3d8c210849d16253d9602280990e422074384804f00063a127b1c6cd0da208e47b0c2bd01413c0605f817e87e3014c03180450d9e1b3404f847507e2320c0b18e0f092631e47b9825901321c84391881d103e1c543d08e8b000a3c04796cf6d18713c0636686d1060608e45d3823f089601ca745c427084230e42258303174d329e24b86cf0dae2fbc2a1849908422ae4763830308dd2fbe64c8c4508420c0c2258bb487e30114029849308ea018c0b08f7301321c9c3fd87d307e210140b084750a8e329a50fc54718510fc636686cf00a6087c50f8b0f15220fc4584861d0bae2c4a50fc723103e1e8439b816108ea027402980631cc63c14210834b088e1124225813719222edc0a588a7807a021a10fc721103a1c245de4131974e0c0c61c40538262087c02980ab015a327c7518a1e80a71b344538bef00a63a2c14485af0ee12fbe7b08f011eca014e0298131043e2fba780cf610c36087c36786cd1e02383c7964f61914e087c12c8eff1d153a6e3678dc09d1704c410f8c9f00a7229c10f8053184e096423d8e8b0ee231341368e9a9d17014c13e8ea3043e229c0298c2704b211ec7458e9a80a7087c029825908f63c0475180069e033dcc74dc131043e018c0228c818a022f1464080c702be046474d4053914e1b3402982651e01014e10f88a70d9e1b3477f80531c1e11dc63c4eff8d9a375e1468f0080a704c410f8063008a14045e28c8102be04642028052993f1b3c6e08c7c97df1b3c6e08ea318f92d2e36786cd0889229e2488130843f04c4367821f014602ac05280ad143e229c1a584911696103c6e08bee992f0c042f189de97df12441b3853f0d221a1c36686d119263bfc7a48c23063e0c041a489df0bc6328a5a5c27d0141287e3678dc118ad229e3678dc10e672ec41818c3e843f1b3c3668e0f043d1786366847b1bae398a2d1c4010945149636786cd088a0e9c22086d704fa168c2f080a0843f14940b081310d9e087c23a88a70a022f1c64b81190e66309c64d847b16951cce5e382710e66307a453c1310a4a087c3678475069611fc23b841d114e309c74648a78d9e11d42a883670a7e1b3c34886870d9a1b44280831f03fe287c0bc8dc1114e3d2408c8c9e843f149413881610262018c02280990e4a2034397821f1f2214045e380c717de042210fc52504e2018c0b0804501321c94406872f026212445178c27149a087c1398501178d309e3668dd6945f011461380c702120464655421f8d9e04c424885510aa61494138806302c2011404c8725101a1cbc391881f0eb61c8440e87af069614fc36686d1149a063410f841b04e6309c78786330c7e129c7a484bd145d3d2677f8bc89e1f01147cb4c278a022f3a139c16100c609ca5dec045000a013a5ddc487092a328a292c6cf0d9a383c09886cf1e1e149423d847f1697370464945259e1e09e40b0813100c6011404c8725101a1cbc2928f350f1314045df80c70212046462145259e1e09e40318161008a0264392880d0e5e04c43c58f49149a14942808273178d1496098816104f2018c02280990e4a20343978a4d0a4a1e22526c0450a022ef406381090232309a3c4c279008a0264392880d0ea61cbc390881d0ed60d9c34886870d9a1b44280831f1eb21e2411d823f053a0a840ff861d1d0a075c0c78301169629323c4c725101a1d4c390881d0e12011400f81870326074c0e8859f0602395c5dd83fd0f113d660228f5518b62f0408c810a9e9304c413d8f4789223c8605f80a08f1709e40318161182214043c54f0f8262321c3678c9b1e1e11dc7464f0f988e3cd461683671ee60584031850104e62f3a782c725101a1d4c390881d0e12311c79a8c2d06ce3dcc02286cd0da23d6413d81891cd608f40e8811700360be41808115179d321e3668495190e375e14585ae990f12540b085a116a214042ef8c1118862efc601c1190e670c043994b5184d609d460a4b4f892a058403185010bbe30443c5c273177d177e36682871e01168624a83498d9a3d1a139c0c70602023a098c6cf0d9a383c139813101563d8462e430384f63d22098c2731932) (ReplayFast.packedGroup 6 0xc1478c86d107020be41be8383008a1b3461f8f351d0608f4611823f030e09a4759400f860e0c1410f805300c6011436786cd1476041c79a8f7d01321c8c40f87370eb61e842d785471e5a31f412c8e0f18f2178c2138425001e004422381350436052c11f8243174e02dc04545478b5e0c1451d8063008a0c1c10f81071e6a3df404c87270ff61f4c392880d0e5e30e402987890a8e3a322d7c3051476018c0228307043e041c79a8f7d01321c8c40f875b0e6e1b3414585e10c4a16bc63e462585160c140298063069604e409b800d0296086411f824304823c345d88c07184e00fc04e80848bc30a2c79a86cd187e16be24485ae820f0c1451d805300c6011436786cd0c4a3dcc04c87230e4a207c40687a10ea617846538c7d183609647078c79020e109c2cf83a31b8a31da2f0c3051476018c02286251ee60264390881d0e120c1c10f80530d9e1b342f08c7d0dde306c61c8e0f0cb631e404d8a1f1b8a31dc0148f5f009d287e04c8723103e1e8436686d10b3e3a142068187002208ec210823f088e1bf431f84cc8bc30c1451d8063008a18947b980990e4e1fec3e98725101a1cbc02985e1149a287a2f0c3051476018c02286251ee60c1c10f80530d9e1b343688e8b1dae1784749809f0b3e3204587861d16261bf42eb823f07f6007c11d4c81860e018c02280990e4220743848e63190237140278c91080632aa76bc625060a087c029828f1e0e3a72745c6cf0daa1b5c3668c3f0cd6328c7498ed71d153a4e04c8721103a1dac36686d10f163a1417c81871eae08ec11f829c8bc30c1c36686d10bc130ee11d823f0df9178611e85e1047118961828a3b043e018c36684930c4a3b6461d8ca7183606347878f88994f014c7964c3b860a28ec0318045043e189476c80990e4a20343a98721103a1dac249830700a61b346118c7d031a39d478782f90c663d5c78b4625892618942ef8c388c4b18941828a3b09260c1c13585df1d8e30447b283fd0ca6018c02280990e46207c3d0849300a61b3431c863301363c3c26680111d2528ee0b08c9f160d189618383050d9a1b446118c3f18fa09d4143823d047205842f0c187047e28ea183c21f060e001c1838305043e3c6462b4307843e014c0318045189a05847a18c5f04f2026439187250e4e207c40687fb0e6e1d6c3d0872f0fa60c1c2f08f351f2630c22f0cc4d02c2014c60a86250a8e3172182c0530d9e1a4434386cd0da20c1423a847b08ee329c73185e11dfe383c2808c79183e321c18f8bc717fb0d2c18089dc860f1b3c3668ee6860b087c5fe8007092e087c36a86d717fa19ac02983071ed22ff47a38f351f0e018c0228053092e087c36a86d70cd60c1c61d816101321c8c40f87a10eb61cdc390881d0e1204b436786d106093d1e5e28bfd060e125c10f86d50dae19ac0298f6b17fa0c1c24b821f0daa1b5c33580530d9e3d1c5fe8f7300c6011404c8721103a1c241838e63185a3204027840519553206031804501321c8c40f87a10e6e014c01180050002000c0128421026a28ec5db8447029608fc0464c3b8d9e1b3412c8c390c82383c7b34a3b80c6011404c8725101a1d4c0298e7103a20be47ab43059cc6311c7a68305190228ec24d8420860f125c10f86d50dae2ff4335805300c6011436786cd189a317c7a481611c1e09e479a8c5301323054392880d0e5e189462e8c3b060d18962808f58860f0584031804504f2026439487d70ffa1c9c3fd87d30e46207c3d08721103a1c2402985430c4a127c24e830698772c3c30e8b1297fb3c445fe8493184d2ff65fe8bc582c2057c583850117892ff67a1849300a6018c02286cf0d9a30ec60d8e0f0bbe09a463c8c39013206343918f0f103e18f431987370f42026c31f86fd047e090c1208ba717fa00ec0448085088e052c2128217026d30ee02986cf0da22fbc7a1826b0926177c7b285ad07fa10041fd83a518753d0e10f80530d9e1b4424985df1e853dae12c8f698c823a2a7b2c063008a0264392880d0ea61c8c40f87370e4220743b5870900a61b346088c391eca013c2cf8001000618cc09c81d10c7e0da41514f6798f2178c5854c8180a6018c0228c809e931b3c3688f439e8628f27a3c64116253a2e3678b128a4b3cb46264521813e1b34368823d0472061c11f8eb2843f087c79a827d1d1611d47a48f811e8e096423f85210a493d1e73280531e8e3a32292c52519253d2623a847b08ee309c7314f079e0e1bbc796c6cf0da22fba783c485187d3c1624a848919411e2602287889d1b1b3c36686d1188a32b4707834b1ece3262745ce8b043e09f47904e8b9d463a2c2488b069d17087c79a849300a61b3c3668e8b187209647078f6d18f13a2e10f8f3509263e1c031804501321c9c3fd87d300a61b3c368854717de12446224c81827200040274b0782c2058c641421f9d46087a3c5cb0701310e861378e74843f087c1d08c7d0186014c36786cd0f162ef412c8e0f18f2028413d8f2c977b1b341408f068f17087c1d086ef890a31f21d0c21f00a61b3c34886870d9a0e8423a878b0692383c280831f1f1a2ef43778c43860228125dec6cf1d191e2e36786cd0f163994656847f1ee11e2e23a8348874305840318045074212441a48f7301321c94406872f149a0e8410f849106923dcc367853f04e637047a443a182c2)) (q (ReplayFast.packedGroup 6 0x8c0358f91185901ae180820b1785008e1a586cf0d9a1b4442589dd13be107429285e3083e031c616818d04e60434398872f0ff6203437b875f0e72004c10c8133004601ac11f814b010a2eda188c00f0d9a1b445b18b59192e2e22100c1371f0a04c404a800f16ce30e46088bbf0092031c180810d0e621fec3aa820117e606240e8429f8d221a1c18f800f0d9e1b445b18b5916e637345fe4131826204dc14f8f84860f0ab405042af855e028214fc20f039f003c36786cd0da22dcc5bc8b890696178c51c85011b990526291800f0d9e1b445f78b7282731c9c3fd87d3027214046224139987a311c23f8f6f17a904c60078b67041630d204ac09504e209bc60d4095826230e2049c20f16e5024610c800d031a04e460f85231851003e0498ea30122003c0e780928123024c789800f01260d243b8809105123a7c368837d070205c4050849506220a7c5e0816718b90246049800f0da20a241c083111e6a0a7c76685450bc1003e04986cf0d9a1b44207800f1ce6052400e8445013e1fe2007c40f0b5e0a7c04880950126003c36786cd0da22f4c5eb842517aa0a141be8381047a0e0c17c801f060e1112212c5af001e2f5c5e9840f0126001c14f8091012a024c36686d1051a123c1be83810c720e0c17c863f0849103e20785af0126177c003440f8b5e0a7c04880950126003c02286cd0da22f4c5eb840f1d060a1411e823f06fa0e040c38e52881f003c14f8091012a024c36686d10bc22f54146837d07020e0c17c84250c7e124c31c41cf839e1dc214fc40f01260a7c1a487711e22024a1a4cea301250a7e04986910d0e0a7c2f28e7306923cec7a9838d063517960558093001e3cba14fc093053e09942f28e730ff11796368809304ca0df40078bd304d23c945eb45df812639cc14687f8853f024c14f8f1f1ce61fe4049429f8b5e003c5eb8be117a60a7c23e847717d23a6c5f1429f801e2f840338093008a1b4404c8e7f0e4a17845ea880d051a1d4c14f83808b5f024c00786910d0e1b4413f837d07020e34703831a8127003c0498e7917b9151624a8c2681271b3c3668e0f01250bee32084a4839f123c613409385f6024c79a8e790bc1024e17d80930d9e1b447b98e77001e2fac2f08bd717c22f4c033847f039e059402985011771073e055800f039e011436686d101321c843928727103a20343fd87090ea61f4c2a28bb906021e2c0e8861d030e30ea2a2c0ab0192003c02285451cd6012c5e880230052064c01083a517bd1516007850117d2011408b811505f207442a28be70006144c02745258a4a2f3a17dc493184e124c04986cf0da239dc5a8800f17ae2f845e980ab05f614045dc8be702ca300a17dc00f0bbe2f540c681cf0bca019c5eb80ab169a011436786cd0da2014c5f48f791d0a026478787250c66203431f87530dfa39d410b86b105f628f428f8db486933ae47cd4093801e073c36786cd069216bc12c80930bc63dd2049c5af012609ec61c45af8d9e1b3470783490b5e1b3c3688e770cb51be620483fa8ddf3ae45cc465b8d9a1b442f0827b0472189615a80a08bc3003c7c245af801e16bc36786d11cee12145f145af83ee003c248805306923dcc36786d11cee02b423a809f001e073c02286cf0d9a1b445f58e0f1e2a2f847a083030472019c5e88b8f047e0264013844b1dea01ca292c5e3177d0d2614084931e4104de2498348826309d46084093801e1b3c36686d117ba30e4777814880a705940b48bcd1ce62fa2007c00f014602ac05680530126315c0038107851a3c22049cea300a7003c0558053026214940988053001e02ac05280ad0126041c05186cf0d9a04dc5d382590df231e42f1848501420a9c15782ad12c62c2c530830587121e643cd88091b35087e404879b0f320e2a09bc0531e5a04c6029800f0156029405681070d9e04c409b8dc518a2103476f8a90826f1b3c00780ab026202b402980a5020e3e6c24280a3081a17042668a9108ca316c2018c508263003c052813103ee003c02980a30d221a1c09b80a1055a3c8c213413780a6003c05580a5015a1214083c6cf0da2315c63e8bef0e65024e00780ad0156028c02986cf0daa1b4410f8489177a041c626834b01420a2c60a8093084e27741cf8f5506763a62049c21f09122ef400780ad0156041c626834b00a6028c050828b182a02440498063008a1a4434382f9063e0c5c73a8329024604dc3ab421f801e02b40558c57041a31aa007c21f060a003c0034425808a3822007c00f060a1b3423a8dd6860b003c18284251eee16ba212cca7084904de3eb817d0e7a052c09b45af993e320a2a3c2431275109e7ab8f5a884b003c36784251cca109c2a3847f1b821b3c3668f708a8f1b3c7404521865e0c5a213c00f060a1b3c3668ca308fe383c6494425801e109461c8ec708fa321c622442588ea177a083cc5718620a1c32d400f843e003c0838006860f01142904107801e0c1c18286cd0da20a341c0810704ce109421384890c7a0794366800f051a0c143688381060e041c1338425084e122431c863f06fa0e0c03180451d3630a40b18f7a884f0be40318c2306222f24063815f011d1096183810704ce003c368828d07020be41be8383060a018c02286cd1cea1d5c3a787d7103a1ca43b580990546058c31f8f050c71041e007828d060e) (ReplayFast.packedGroup 6 0x4ae0118f351d6d026601181f5001e07cc5b7409196e607e4631402380462f6c007821116b5008e011805318c501ae143863c80a7003c1b5402380c6008c00786cf02c22d4403580531b8202445bc8c1f18a6326c649804908f602bc32080990e4220743b587af0256107405c81850066154c0e7412b9cf6314a048c06b00461b5436b86cf00a637043358b5102c2018c34886870122081409c812b062e0c4410c81ff183231ac20d8049015e190414c8721103a1ebc253855304e712442a8421994ee1904635412b804601ac02986cf1b820244102813908fe1b5436b866b16a20584031800f04322d8c77d8c23017204ac32081850066154c02f83fd09521edc3c7872b10fe0a6210cc02300d61b3c0298dc10daa1b5c3358205027208443678dc1001e1a443438b7d0c82140418f8b590602286209cc139189508161398c74839f017c1fe84a881231b543678dc116a205840318383073e024423f81390422003c5b18ec916fa012404c86411cd9024e00786cd0da22d9c5be834b0bc6291a048c3830d9e37040078b8918be30b465180b9040a11dc0578c0f039e14945db823f04823bb46238175084a1542029c00f0432014c0358023001e103c049809106062e141088c70860711fc5a881610d221a1c2918311084e0c7c091821100c60c0c0598eba86071b3c432841f10ea026c04c81850e4e154c3fd87d30a85024601185a101220c0c61440918046148c7968311012230422d0c00f16ce3734796440f96a205840078b89185a32b405c80491cca148c18884270256081417c8c0f031206140e885530eae1f5c3ea854080a71b54011839f04220ca4644805284e7003c1088b88839f303c05382470a4904e6007821116d50246011806b04e61684348868701220c7c1088052812311fc04880b300d6008c14780a10272073c181cee1081d04e60078b67090a103a048c049004609cc0358b5102c2018c04883031732029c09c80988b43003c36786d70da22e246238f4d195a0814291825d181e151e120893a84e7003c5b58c15186209cc2074525985a0124738442580921b34368809f177608e411f8e6883a701240e9441f8dae1b343688ea904710a7e2a180991e361f4a10ccb790422319a035c6d700461b3403582870da208e411e819304c602cc105c4930141052609085c500bd024e007809316d50246011809106060a7c139820a81231b5c12f86910d0e0c7c00786cf16ce30c46088c45177e148c1808311126208143d3406b8046003c36786d700d62de461e834b0292024424a85511b82168412e820518cd02460078b7900620d2c60f804918a62d440b080631932024440f87230432324c1a4841d8256319a1a4c0b91d29086605784790131052661e8c530dae1b4412f8bad04862502035c02300d6086477081488123018c39b875b083e02420a4c6cf1b82003c0a48b8486070d2c0118b5102c2018c36786d70d9a1b4412f83030692090c053893b106a24f4291841d185202640c68f508607003c36786d11b9a151c5aa427386961b3c6e0800f0dae1b445b58c5d0a460c44102825d17ee24ec1228ec31739086606086cf1b822d440b0800f16ce30c46088c45009211f429183110256189c0078b6702561b3c6e08c450182018c5cc80a701321c843918727103a207c3fd87150e6e1f4c10c817f0aa6150210cc0a700c6052c09a820500021e9c037409386063172035c0230d9e1b5c035821918220d2c04984950aa209cc2d0825d040a3062139cc151822308c36b86d104be11bc5cb844b048624e2049c09318510866011806b16a2058403186cf0dae012420784950aa209cc212834b031a168411f825d0a4a086410287610fae1ca4635829988ee0a622d0c03101721b5c776808902de11ac20ac41500bd149636b825d040a312a212cb51186230fc057842484e7125436785510aa614fc5a886d70d9a1b4412f846f0a4a0d2c1398c571762090c49e893b083624e2139c4770b422e7405782731dfa2e322d0c477069602e4024816100c61b44054844b013209cc49c87210486091440e8bc117ee1ebc090803509460ff402f452596a230c45cc8c3f014e109623b8b4e881f01245a881610416103c1a5818d0126328423b84248127082c01880b90dae148c188812b040a017c12e8093011110960318c5d015e0264391881f0eb6086420fc23f1d85103e62283038a460844188420b8d9e1b5c368825f08de082c1a583490606315c65082430a4624ea1a4c6d704be1b3c3688b9d176a148c49d87a7040a0c4634886870daa0c5c1cf842686071b3c368844b127228ac121852318b9082e3678b99188a30fc291844b1571024e205846a80d72d440b08063001e2d8c5be8b6716d6012405784770696063404c8723103e1d6c10c823f04863b0c5aa4053801e1b3c5b18b591b9a310a011cba3001e024c031806b0da2008c366827b047208fc1818f4102c20804107800f00a62de2100c0c3026f12140504053801e2e2423f8b630092014a098c0c3012b121c050406b8046124c366827b1ec618e2029c00f16c62df45af8b5504ea00ac22580a91e8a01ca011c02300a62f147c2405380d62f742d0805280d7168458340239d96003c09881371f0a080404986910d0e0c7c368834b0046307c5e3830113c5008e3488687063e02541a583110176)))) (q (q (q (ReplayFast.packedGroup 6 0x148c2104c5d84863172631c26d1a49317e01f80fe98bb01bc7988f3698b7026c0c24c5789f603fa629c5e3084531460af80c70265313679f806e98970a140504c4784fe0dfa622c0130e15310e04d837e987f010c0104c3d8316091479b4c3b8afe1ae434c4c398572185c03d825e986b099c0c582410435303e2458c0e86f30d641428378864f1ad4193842498630dc416e835c985b15ac2c64c2983760bda081c0cb028503f6081801501f9309e3518820984713747264c1f850a0dfa60dc4dd09f5305630286de982302dc2674c0f875a0fea603c72902a5300e2b68b5b0b162ff63a487f097ef1b3c36f4bf38dc21b7a5f7c6b308492fae3de84f687d31a8c2f043df87be00641f44be98bc21c0c3244be785962f8e39782ea97c31a542a14bdf8d4236da5eec6770b152f6e3dd87df0b1619d42784b8580c201945c245eb90421b4c2f54bd78d760c625eac6eb0acd2f4e37386de97a3178437e85ec979f0f5c2a14bcd8d76044418c4bc984560d8a5e3c69d0d812f162bb8426978710cc29b4bc1876e13ea5dfc6bb0222140a5dec72510321afa5ddce2709e52ee633c8352976f204435f4bb5902613cc33886be976319bc2c54ba78af615e40104ba38eaa114a5cec4dd0a6d2e5e09f8b8f89c614e25c6c2ab1ec11e563ca8386971305cc0504b85852e092a5c0c22b0a8d2df639485fa96f31a8c7374b738f962c2a5b7c6a90dbd2dae115835c96cf1a7c4104b63832608da5afc06700c22d425adc06700ca2d325acc8230d7d2d56159839e96a312742294b4f90261afa5a6c56d0bd92c2e26b852c90c311044308444903f030440f4a77815a02940558cee812b030404a4a618e5a1c52526c57d084d291e0188086947b153c51dc4e30a6d28e606881429457185c23845318a62369250fc4e30a9214da3fdc0cb02ae050a0a3c6070ff5035e0a1814701ae14da1a6c24103160d324efc39303092776013804e92c716140ff49418b0e1a6249ec27f058d24ee1d88939875e1a6243fc39d0dbd21d624283fa90cb136c27d482982ba20a2425c2d505ed20d60128401089e20be026882d9e7e01c2415c6090a8920a608d817c8cc319a433086de904b0294012804a903f15840c1481d86fa0dfc16e8362902b183c36f480d81f6040c06682f69017136c72648098c560282403c3a907c91ffe24a87c88ffb0a346f147fb8aee15123fbc6050a891fce7ae8f8309451fb6166834e8fd7165434c47e3889e01c23f0c7090e5a1eaa3eec48509951f5e331865d0dbd1f5600f83e28fa7006c0e647cf81be06cc01047c9851a18ea09ac1091d9e04d23e3cded05d51f066f581cc8f6f1c3402747af8926370a3c4c0ab080a1e223d6c6ab0d4a0d0a0f9c08703e6060a3d5c15f018e04221a6c267069a086a3d3c3a50f4310241f2479f8c121b7a3cec28d01411e6e1d283e28f330e941f2421980ca09040c582188f1f03040bf475d8eba013a1d4c3ab07521a623c5c1630e851e26320847b09491e1e146837e8efb09a43b0c0a70056091c3b047718182132a3aac7230bc904363aa8dfd021907b601c815d03d91da635d831e863b1aec18b4315862a1a2c18e4765818e043210cc26704311d860308ed48ebf37a4281475b875a37ea3acc0651e79168e05685a28eaf1b4470942fd80c20bf23a9c26f1d7d1d3e3678de6809f0114027404b808a012a028c04500a10136022804c8b1f1a7c2c7413380c604ca0e8c04903a101ce03080728437019410d413580c604d2037c06100dd108e033842283ab01240ea41d9809207620ebc04903ad0436023810c8213011c084410b808e042a210c067084101c603080708e9b127422842ed8d460bb2177c6a305dd13de35084f689eb1a8427a44f38d4213ca362c69d0d8913c635084f0843b019410e45918d3e16422c5c69f0b15163634f858c8e9720543f54749902a1f8239fc8250e7d1d16406874a8e8720747bf4739903a1fda39bc81d0f3d1cce3cd87988e631e6c3c3472f8f361df2395c79b0ed11ca63cd87448e4f1f743e747258fba1f02391c7dd0f591c863ee87428dfb201c3f946f7900e1eaa378c8070fc5177e41785de8da720bc3f646cb8f1e1ffa33dc78f0f91196e3c787b68c4f1e3c3ce46038fae1ff2300c7d70e9917fe3fd87c68027207c00945fd903e1d222fdc82d0da5179641586d28bc320a436945df901619ea009c6f100250e8602483a08b5f1a8c64745a18d66392a2cec0c11bb5151e36685fc86bf1b441af45398d9e14e22a2c6cd0c0114ee367853a8a7b1b3c29e45378d9e14da2a1c6a70b3913ee35484fa8a4b1b342ff44a78d9a180a213c6cd0bf50bde35582f6884b1a9436543658da20d921b0c6d106c10d76368835c883f1aac6f9441d801e2e02207c00f16d50dae0078b668623003c5b14303801e2d6a14cc00f16e508663ac821a840b046c74c41ff8b0600820fcc8070ec907ce2338dce83db02cc043808502fe04e40be41cf8c2e097209cc6eb1b5104ae2a884e30a790266305825e804739e4011409380c2029c123802b00dd02460078b6e8047003c011809116b607e45ed40918046003c048802303fa04ac1a5809900463cd400780930272073c0f68b6e839f003c5b586cf0dae1b445af825d0a8d04e600785451b99024e0078b6b16f21b3c36a86d7171216846e0866b0125) (ReplayFast.packedGroup 6 0x210603186cd0d9e019c76d483f8d3a36ea41cc2d706b917d63038bc4867f1b8c5f74283867e3732126c2831b65092e12686050496181c43888490c1621140d385f48eab00ec0e645f580c201947be884488a7170477c424d9092092c1268839088e1a8c22985f51092092c3aa824c907b04fc29d4767827e14ae29c869706c5114e12686a30a55093641c806700c2019443d84530c1a21bc0d3824d0ece1c8c22a83b70786219442e483b892a20c614380a08eab1a8c03380650b8221dc2b98bd08beb18642f0806700ca1bf42f685730b7621da295c6150c223ddc438445390f61844421424b9092114c2fa8ba30496018c29588390d4601845af883f02ea301c41845f590921a8c3aa884908a614ac125883916be20fc0ba88491072114c295824b16be20fc2fa883782f203f22fac06700c220e422a83b70c16018c03284fb1d8613747ad8ce10bea337a295c24b0a7e20e4351806300ce018441b860b10d2178441086f70f96115429583b70786218c60d885c906f20dc125853f10721a8c031806700c23de45c288410bc2208437b87cb08aa14ac1db83c3107a306c41d483784961a8c429860b0c0e36b441b445388a6212241bc06100ca20dc435885088a7092c7bf883f10721a8c36d806700c2178437b8453092e159a7bfc83916be2e8e37b83e890d7069c126484190d22104303884290d31854305886e907f0184032886b0c16181c41f8f7f10d12d6e16282ee8e0f04fc7b4424b9072092c2f58b5b108e185443945eb8d461c1a125c6a300ce01942f5806700c201946d6824b0c822e8a41cc8390c26216a42ccdad049520e643986a31f0220e4305861710b13e0603280611eff069c7bec24d1ef31cac35185fa90731a8c41c86091ef13dee16e83169ef33ddc421485990b23dde3838b5a9eeb24ec43a4c7598ea151a63ec64918fa1b127b9c2d706bd18de24782870bee18da7b8c03f02013dbe15381cc9edb0f0c6444e97953e18745514af3953e0efc5664acb95e60f0c565410b9d2e042a523c18904ea0742058c0b1148d3dae01980c9023a03ea7b4c4dd0a713d9e34c83a91ecb16040104f638dd219aa210c3a3089210827b0c5ad0e753d7e2a68b889c33066470c4f5b82ae3692414c0b310513c6e2468f1a9eb318242c18431084d3cf63738f3c8c6b00641d38efd05aa315a319c633013e18d27abc22b04b93d562fe87509d4b00f4042441580c6031c0af8ea4806f00dc20a4db5859636d23a2c7190e8a06b27a9c6b70bb53d460ac80869e9f135c2784f4d8ea2074271cce390ab93d2629981449e8f091c0c482690ec23d1c1c187190e8a2e4c64f81d105d20be41a14f47848e01ba7a2c297071501ce12380729e8706240e84f41842e3662382c7050d893b96772840e8b23069c1778e850b2121e613788789a4b1aec6924f3d8c221b7a6dbc6af1b6e3a0a79dc67305d9203e35f85df101d3cde6f68e829e5f17042684f2d8dd23bba75ec0251d793c9621984269e3714cc2a84f198c2e020c23944d389a61b1278bc6a11d353c561658eb89e2315ac2c54f0f8c2a1b7a786cbe318593c1e3b782a0821b04340ec4f058836114a0e3c615038e2f865f082f698bb0b741af47b7831209dc0e947a589461edc3d9473d806202c402f473b89260fea310c09d013618f2301c46102670e9c21e40038846188430187a480030d2c1218003026600040068c5c80071cf439d8f4f0e361d64001806e86df05a413c836e98bb099c62e476582be1d9277fc04702ce3ad277ec4e5076a1a6277dc3a70082008277ac42b14791e563ca86c4898b13142b347858106185c23745298f0a1c9c2944eef8da21b7a776c4db1dcf1aec34c4ee18d6a3b7e19884249db30f0476bc56d0b153b5635d85029cdb19c43398e6c9d8b0efc2c5477b8ef61bc42c6866f0cee3b1240bce3f05d51dee3bd881705d619cc7144ecd886611c222bc5e10dee115a5eec2c50e922f741764ecb8db610b4237474d8eaa1d32764c61d0ae6179a763c6170106097a401c74910053afe2b6858d17c72f8c3f34ebb8d3a14445ac4eb98d6215cc6da4eb78ad61a7c6da45599c721562759c3c30b153aa639284f09d47183436f4e9f8d3a3a6e7158e9590221b12677c6bf19de2042749c69d1d1b141c5ac4e8b8b1a3a16378877a9d070b2c1764c07980e17ea740c69d176b141c2f288270e4a2ed273fc41b0bcd39ee2848e7989ae13ca73bc56d042e39d620d85ec9ce7135c2848e6d89e61f0e176872f0f8539a61a08bee9ccb1bf43c14e638bc2394e378858a900b20142f04e4b8dfa17a2709c5750d3138263578bc69c0f1c1c2f44dfb8ada16326dbc72f1b6d206640c8da29be70b347184de989c614f26f3c025009a3cfc17e4de38d561b7a5ddcbbb104d1ef63de84f08c8f191c6edce2b1001375e34e8b589b9b1acc37284249b6f206c7144d258222136c27d850309221be2677c6a31c5532b610b8821052a0d3a655c6d90daa329e0cf81a10d31328e34c81a106c51be61d286f88e87019c23e8742994309d40b48e8e993f06240d54c9b9ada10046ba4c99832608d264bc03500bd324e5a48979190229e2648c3c11be1323e6d78e28991315b42c74c878d3a320e4118da299030a5c0e54c7d8e06205a63cc7951b4531d6253860908790d362f1834c98e30094225807098cf)) (q (ReplayFast.packedGroup 6 0x9141208153039604b41b383649fa317544b54fad8d4217ec3948fd1029d14861a98fc702a21a8479d42c386523dea0a8c9d502a20b0c29049b5850e0d722dfc36706b90b0e37386e10b7d0abe16182ae8b7f1a84413881313b6271c283886a82a30544290c9cd0a4217544ed45218a421a8441387490b7e3b644d245218a4226d44e345218d42209c40985071f590e260f2852082a31ba44cc86a10832273464f85fb042a1ccc394852b025a0b7410a835d06ce24ac0a8824307113a2e7458ff29fff069c1658ebe9ffb1ac47fdc69f0d813fe63788ed69fef1ab4714403b807602327fac9b91d1b1a8c4af8aef122f069c7e045bd8d42209c3a4858f0ad616f448b49198d42246448886ad1d193fce16582ea9edb0f0c35085e5104e327c391874908aa09147b64ff1834e21c27f7c12d029d055603681549fdb069c1774feb8d6e384a7f4c56d1cc53f9e3a4858a97cf2f9c2fd4fe585ba0dc41af4fe38d723dea7f0c03b010d3f7e148825c9fbb15b47594fdb8bca37b417687250cf213d27ecc72509ed3f5e1da85869fab0d9c1c24fd3834a0baa7e8c12d171d3f3e3738eee9f9b120c247866a9f9713ac0a0853886a70d4c7e34e6d9cda33ba7e4c49908a13f1e1d6848b087d3f160df825c91ff0e9c47f4fc3828a0d8a1a9c353085614ac0a0842f1f753f062b68ec0902f0b2c40b4fbf851a19aa7dec08104bd3eee5c6825d04be02040d880209f73120c26842218442383a7dbc445090611ca45cc5110a2a22e2650c0cb194200827dac1a51be132861d384fa84431374217842b0a723284041813d01e600840c982211e42098a650c4dd0a72032c26e85391942050a7d9c7f10e923b5a7d8c69d0d3e272a650c42b085e328277cc3d709f532860a082271942008403d83d91df211ca1a9c3531c1d0bfe00d801d05fe08f27d7c01d003203fa7d6ce4313a13eae28386c49f530f4478c44bb8976028274ec4831d393e9e35286e30dbd3e9627280209f471b9c2b34fa18d5e38a27cec3b71dad3e6e0b580fe9be71a8c6f94f978dce26d2382c70509e53e5618c8f9381a2051279bc0c109a1282679b8a089e7738ac4138811058a3cec7144f919dfa11127c7c67517a13e365be81549f1715ac73147ef8fde20043214cab856632aa6dac4d71b693e2635986989f0f00841728f8589ce1a625fec56d17fa3b623dcc4d716161ee42784f8187823df65ed88109937326c6684bf38d4a2fca1a9c353085e10ac0418f810a7213ac7be4f81885610bc09e80831efb3df41318f7f856a0fc27bec1931ead3d6e15c82629eaf06f40104bfd97fa17b21a9c353171d39be30e8af49b5b0acc131498d808611ca4c5c3d308e51fae1ed86658392150a1a9c215083204b4332898b0dc61fac1a986a31b5a08544c64353931e106410a835313a936b62fd8bd10e5e19dc176498b93161fac3678419042a04b46d686de9b770b141764dad8d4e1a8c4c68c9f0d4639bc521498d8d4626324dac4bd0acd262e096821508321fac4ea898b06a6263e34e86a1136d0d4e2fd8bd10e6219dc1a9898e931704b420c85cf131626d2480c2bb1ec51fae215842f0282089c6508021097e01ec6dd47698cee0d4a334c3db08e51996480842b1b5a19943f58f5b0ed219a420684d09db71a8443848ff837e150a3b4c7eb08563d6c6258419025a085476d8f1d147204b410a87691eae1a840968215193e23fc096887a9eaf1a84096898d9cde292243dcb7d029d1da635087690bf6178439886fd10f51da6350898d0bf61cc41a982c905a61da44c246698cd232aa438cded05dd1fae11381410cca10ac21788711eae1fac2684f798a0a141c54c4f778a0a141c5504f578cca10ac25d8ca090e310ac2608ca08fd73be401047a187823222332cf571eee11cc29a842f0d9e1e843f58f7910e219942cc82629ef31b6443f8cab837e098a3f5c6d9195608f413d802104c603543f548ff9cde23fa710ce2105dd1e867bb87a09eaf089c0a08473085e3d5c1ed80209eaf11cc215842f1eae089c0a08473085e0f4c0104f5787ca010c5c28ca09b5b3d5c29a86cf1b593dde00a81429eb7026c11e801b02853d5e480842b085e05041138ca1004236ec77cc0c31ddb06f41314dbb88e6010c5c2c2b504c52406215842f08c2020403d812d042a24045c28dbb13713b6e4da8dbb8d4639bc51b4a8f850e2a3a6d6ca391b5926d64d889b517471a7c64f4b8582822416113802092030954034812d042a24042a18b8517462412603c5cf0dd924163508c0712092e8e2a181a1028200825c2c569025a085420c86a117a22e12480c06912022e8a6d9c2c51c4e13cc33c82ec9b5b1b7c33e8502920b39bc48249018d4204b410a84191942301c7378901193e23fa650c2230141327e2b68bd0980f1a846034bc5850e18e25d1c6a100d204b42fd872902a223f25c2cc0711f1277e357898893171a8441082950da6275443dc5ed0cee15b41a9898a90e31acc376486f9c562044435cda3131121a6282850713451e9605687a4800711fc001400184d600023cac5150f291f3e0e087ce90c7138c5df485d80923282429c60b1ead214605f89de80e700ac03948458d523bb2421c027193d1f8e05487e2906b09fc7904759815220d20a4c0b902911d3e1388758884311dc21042fd814a0bf2007c00f0e9d) (ReplayFast.packedGroup 6 0x184c00c807f07b63eda2bdc13f11a21c1c2bd9043204e0edc1e885bb0586266c43489b913b621ac40887bb1e9e27024cdc6a3209e2bfc4cd8b1509ae148482485051eee0b2c75c8a9c93371a8c5058b1d13363c54590504fa0a2411c8275051a096413e8198ceea09b14242868a94a0972b9c2888a8ca0572b9c28a88d2a04f1a9c3098f2d0a8617440da902702b240dc8155049941614144f850478a0e41162858a96a087406c1cb88d0826f410c2388079026d410e722846b085202822bdc57b0af2409a820c2051b8d40fe34a857b1c2140f61af82e3204d2c0635689d093f71ab457a499b9602135c572486990d2268c4e28505136d21a64fd88690a22266a4fdc99f0a1626ba470c9fb0a1627b2468d01b0b961bb245fc8e1117e1414468503ba0420d7281cc1a3045a028281bc0c11c8940ae81a902b08e540d6238846b02b2134404f8e22a0671abc3568a14a0631344235470790ca1c1c1e683dd09b61acc818470781ea1c1a22bc06908ad227e28889a48e0f1c1c43283d5206603a44e39035134a1444289889ea06b40b44ed503390ca0f741e684db0d7640c648a9026a05f15cc30e85e8a05b1a74437502b88521342814d02106bd409e8108021204b04ec708502185c60b940104fb79f6e11c27e4c8210f96369a409c6a30ce62d62383c81309ba04fc29e8707091a13ec1eb83a7087d245635386d105c615ec34c4813922a204c4328fc920422c527e4c6a307aa0f5c1db85e10dee40948108ad71552106c7e45025a0422d1a409c8650d46209c40983d50d8a145428880e91181408e2898e389177145428880e91175407e35d8f7a922b1a8c3688b23160621941db83d707aa2b0454b85e1104e106c37b881308a2126c5939023165203a44718517122a368c80f8a0ca04718345f943898d720e22810c3dd079a1a9c36884db01c24084359802105c61a62810c57b0041407e2ba8fe2a03b12342a8501b8d4e184c7775019848219127eacd95042a3f541ae42c386e230c435d82c2a02f1abc6774c5d86ce317280ac49d17d13d9e14b86449c5b1a8c1c5ce2d07153286368802105c63d9a40ac3a708851cfe3578a1682a3383c0a886a90e7e1b9c26e85390da220546505013834e2f9a39fc5d50e7d2df63088eee8e7f1cfc7e3491d8d462df239fc22102a213743838e4d1646137429c812d168e247455185110d8a204439f814e9fc71b447f142218baa08823e3c1a70f8d38c63518e30a0231a7c7f44f9d834e3e72807c1a712f140360d38910a0171ae42c08698a01300e405a8084a00f38641ae500580fe0f642394e1186c638441af4acd8d3a2b32801c60f1e593fe67fc8360a0030f5c4324ff9842a2f425e0c8270e9215b426d8bc0844308847074fef8d2a0d727f1c2dd1089323e27d83b7191d3eee26e84fb074e3e8e02083e2959b33bc41386731b75245667786ad163d23d63568acc8443172c0a887070442137429c89151f761a8c47a815109ba1c1c29c89151f761a8c7d14fbb825a23ec7d8887a9f3b218c644491582a21c1c7dd869d104e1d247ce891497832f042c54fbb9f7605427cec4dd1f3a13ea7ddc69d1f47179439084dd1fde14e2650cfa3087e007c00c8ca084433f1c30881511f960884215842f0c223eea7edc6b91ecd3f6635286d105ba1ad434c49018c222402380c7011c513b5e1bf835c991f323c76b46c18d5a1b02754c3c11db21f9675487e49fa31a847154fad87860f0453d4a098e5e2822489c3c30a4123d647a891712253e8e2418fa29d77010c1f24e8d877a1414742c4d70a41203e165880e9c7b0f0c5ed4e1383ca3f8a6cecff90f7e13c264fc1a71b39282633982ea940f1a8458a8b291552135c2828bba9387141c503491b846e0d7248cc0b3010905460a88e0e92230b2c487c6a30f8d242610a8b4c82a305443078fc68f871f0c27b48f99fb21f9247bc6a11fb523ce35a832d062d177e2b586ad1b61171e16586b10bbd0d4e28389c282a33f1c7cb88f30b8e23cc3538f2d02a2297c479815106a6172420c88f911ed23f61b38e3c91f31a8c57c895f15ce2bfc54685110bf617844138ebb0e661cbc37e88130cde0e2c2f682411b3d23de0a889b891e70d4c0a8876691bb0b041cf48639d0a0bba3b3c9b91d1a2be20a8cfc71f2e05442e383531f8e05443b38fad124216d448c47679f9610ac09f87670a721a4c34b875706be150c1ed8f9b18951ef635c831a8e531aec70945bd8e923b62290c6a10f790546290815106a6218c3948b9711f223cc48d81a70b7a0f042e9890890c714840a883530832218c46e88fd11ee069c3508fc090c72e5c2ea89128a4305447e385211f2e2e5c4314817902e368a431ce81121d14860a88fc71f2e1064290886311bb1d9c10a8ba290c73c5c28389108a432e5c48a41538bae26920a8cfc706a605440a985210d421ca47f886d117e625c2394c6d117e62cca290c5211f2e3a043508a088587386416145219d0239b42878f9710c623721b2c2c11ec5054e1a98fc702a21a84290815306ca209c1628fed1d0624da1b2c1530d42209c1628e831425054e350841906ca327c4138215058a30c40a98fed0baa250a0a9c2dd02a617544bc43658d420d942fd87291fa23fbc7f24fd18baa29a21b2c2dd08323f440a9c6a10bf61ca441382c505de0bb433b8bd1042a))) (q (q (ReplayFast.packedGroup 6 0x257a37bc999049e251426a89af0d3e1784378895708363db44d085d312c21bdc54681a7077e32224abc9ad15a22b544ab81a70ba632244b08a8114b30f0455a499d8baa2d124ccc9af09aa29624b0c69f178113564a2824f133a03d40738a6312c223bc47588d30ba613524b0c0f505ae26644b08972933303d434f88271c4e26642e989bd15462a3420d8f6c94c7175456a499d81ce251412789af01ea2c4c55c88d715b6174c4ce84991521251612789af1c462514531869f1b36255c4b9841b0e9a0edc1e1886512bd366e34f82971b3640545684d9b8d3e245c34f89ad08361d347b683b710ca26e2531c9af1c4629666cd8964928b1a7c52c894514c629cc20d874d1eda0edc4328a5e9c47093c4d78e2301ea039c16b869f1c720e2c4ab8973112a25864b0895e9c47039c16b80f514b2298c53988b114be258628487b8849f04dc3688c7d049e2ce44b0824f026e29ac6d9c96d139a0a5c7164961849e04dc4d780f514d6258457780e715b31a8471188e492c3258456c8b3f8d420e2a127c6d118fa26bc12789a18d3e2c4c4bb8b450bca1c944cc891713b1266607380f511de39ec57e494d8a1236cc4134767834e21941db8df0849f1a7c09b89af13322534074824f12e6257c2f086f11db2191e2ec8950849f03a4073869f0d66366c2fd88210bc21cac39787cb0de21d9c72581a71b2a3fcc61682151d7204b4585824f167e285c16e83330b66391a127c419052e1a7c2fd872b049e01a46ca85e10de232242f183b71342191a75cc36305920baa725c9d51db217644d24d9b9b3627024a6c9990d3e26bc7258eb9112a209c713894d12a2202c73d895e9d732664746c69f0715392e34f8e39871625924ccc69f128a29cc71c80e7133138e64d78a6314e6251434f8e391333245c4cc4e39916203d452f869f1c47209c7138e7a935306944d44d9b8d3e245c5874ca38d3e38aa63ec60f17e52a762b685e893772a746fd49af827e26ec27189ae937704fc35286b309c614f42178c1f05ba40844dd80e518b5307e3688ca31c212ef620c8ba2963b0ccc2124a9d8e561f9a42cc29710b1281e07983c9204127ee3518ff093df209c162874905d619dc2c6421f843e1922182c2970609268624b846c929b127c81144bb8bc215b472544ab895612ea30cc5d50c3116f62de8826921327bc4a6901313411ee620d83c31e9e1ee43df812d0dfa24241b149c58d3e3f024d4c339083d09ce139850288a3126c22848c7807203fa26ac8c7134e230209bc13709aa0b5c09f87571ee60d8c142841f1c220e3c4d4837e937f144c54547978e061e5a4cec6a10a1238e226ac5d109a91c1e246844089ab173c26a82d71cb61c1a468c9fb1bad1c1e2e788d10e0e26fc57389bf0b9e26724dfc7070b9e13544e28a07161e26fc5684a078b9e281c55c8b1515220ef42888a0b9d72375a503c6a10b9e281c4d38a9d15ad281e3508a9d1551271655a8aff151a126434e90231307039c4694805852e2012323c2970c8d1bde4dc89830dee26824c1c50513051bde20d84d70dee26924dfce8d154526f624c902293470d8c60f835e8ab318747b344d384f60d7209bc5cf026e276c269870709aa04dc4c78b970a7e15644dc44d3938e04de09b84d50b962e5c29f84d316521a8c4df44d389aa2e5c29f81370b96134c351870713461566283855893471a8c55a89bd15f9134e26a813f09a63f946db8a0c89a71a8c26989a3026e13542e58b970a7e26fe5a48ad7137b12742ad49bb86fe388a4d4c4e30d7624524d1c4d316511726246843e89a7135409b8707172e14fc4d185c9135226ec1b384d30d46257c52f8c8115f926ee09f835f0d2e26be7e3853c935317243518a6512d22c9c1c5c2970715268e26a8b970a7e04dc4d189a909a7141c26949a99346172c5609045152e29944b48b27093626f24d1c6a30e0e268c2e585e10e062ad4546895f14be2bf424c8d9a93471c1c5734981893a366a4bfc2cb1c6125f61978e469033405c50245278a1e39b226ac5d109a913c61958bcc89ab04dc503870710d2135429388191356268c4db89bf13a6135c20d84f09033281c09b870709aa149c434898f12fe20644bdcc83130120664c7897d1032320c4bd481989ae0ef42788f4f08361c9440c89849307135c7bb84f092fb320c4be497f940e1c1c26a8869131e208c6d1897e8a4f21a44d4899f130627144d785271375269e26b841b0def1414278c3bd093213c422886f70f7d149e1de86af134d115620d845108aa15541228f8f0a4d26f614b8c7c934f2ef47a7499d94162ca226ac707140e21a409b8b1d131e0b7436885e51c561c944088e79137e269c4ce83bd1c86148426a89bc9eef106c4ea4b1d8e0e26e2503cb1d0e0e281c57f4f1586e2407a590c017003e0f8226ac4d50e512c7609b8b1d16413ae633885208e531a9c3944b218e0e1a8c5468ae71c56144474a4b1d8d462a767158a0b10223eaa505ca971606282c2858e8494172b041de8a9693ff413445f499b8a0e142c28788b68af71abc35689fe826f1744468857b02e21a9c3098f2d203604dc2718ef50a7a13442178669133504de468857b20361eec09b83cb13370e5c81e41378c261a9c79687bb02e240fc2a18757204204dc7079034826f0dcc0508429026d19a6309807f0cd115ee09f857b0f77) (ReplayFast.packedGroup 6 0x115244bc975034e275a22ac455110f05d409b472789ae2eea22acaff0e4e1152435c91713ad115622a8b14903304dc0ba8137067e0cc422a81370da221ac25b881890df1a7c29083c1121120662b085c3103121ae36881370dc61acc35285670a9a268c7c885c302b21be4236483f86620cfa40cc6b30dc61a947ba8566902f0f0449347b9962a1ee456b481383e20c6a392c13f06be0d8c14287248f6328bc3d84725826e05cc050842b0a9620f2361c3c114fd0c2e57b8913159d0b0e30e89a0849f12fc25680a0826f0c2c09b8b1905861a5c127830b026e1b0c074872511721f1e27d80f310d51c9609b82c305ba0b5c127830b0f8d1b0e09b82c305ba0b5c127830b10310b0e39282c3102604dc361824f061603a440b8515114625fc44e4817826e0c2c12787c7102703d4361c7250586093c185813710320c2c09b8a13049e1abc09b830b0e4a366c0738aef160a1b0c47247c78f8e2732392c24f061604dc39282d705ba206407488168e4b093c18581370e4a03a4409883f0a2a239241fca6b139a36cc6778b390d5a17045984817939a1f1c4bf85151145204e07a8725849e0c2c09b84550e4a206440b86bb139a2bbc582881319de39cc35688e5107e2cc240cc9cd102e1f1a392c69d0bca1c9407388190a0e1454465481995de39e458248178a0e2bba22ac6d1027e138c55c84551c220d8c35d86ab194d1f1e80b8a12849f0c2c127813716750c2e18589fb0f8e25a2185c7c706160b5c4e347c786160b941718697049e1f1c44c881709f603a40798819117621ae1e39020903323a40108513078e2a8240bc30b0f8e206440b88190f8e093c4fd897090331f1c18582d7049e20644e9481785ba25cc0d38817142d206616e881913091f1e18582dd05921a5c443886b11321f1c49b86af191d21ae443830b05ae0b94171869710d6225c443830b05ba0b5c34f886e912f03a4288851509f6225c07983c700412266443889914c6257a44cc86b0616223e16487c690d70c2c16b888705ba21ac28389b8910f0c2c1648e3106160b5c4c147c78d3e1f1a3b3c6b70d320e1e2bf8f6486170c2c1c3869f1fe225a222ac89b15710e1e1858767070e11541858ae7138e143c07388e2870f0e1c185876781ea271a1c3c38706162b9c393c4d70d3e2eea1c3c30b138e0e1c581445597820c2e4cc888f0a2a115418589fb0b1f03a444a44559332260444785150a0e163c22a89d48b1f2494074888688ab15b44cc888f0a2a14443b389810d3e0c2c07484db112e13ec2f2880b076e1c8c393882711321d2422a858e911f26f44cc48198d3e320a3b3c9990ece366c18580e909b6251440c851509f6223c46a83b71f3920663b382c3128a1d9c6cd8819133125164c087671b362702498c32911bb1ba446e47678616136c3b386bb0d52307c09f8981126227ec4b2493189b61aec3548c1f027e270244dc945027e2e5c1af8e110a9e0ddc00b8f9b01411d9e4cc830b113603a455c87671262223c357851519dd249e5f18c8891370c2c4cc898101d22ae4493889b0a2a25ea4ccc24f1302276c34f8827201e2d6a4c1c24f13b5260607a830a901f0d9c7174705836607040104387827e0d8c3ab8e111c32327c56c430b86160e1c4c1870513320b0c4078973142e40344ea480f8a0e1a742b6880f122e40b2407c96509ae1a74495880f126d1c164c18387061626644c080e70e0a2c3c39f86c311d51c164c0856d0e0a2814357897d1b6126666cd838693070e1c185813715f23fd457c80e71302234c50185150d5e26644bec1a51c190e1e185869d176a0e1a435c69d0bf61cbc715881110d6405c7f68936870f1a7452f895f1c5617ec408872f070e26e40d3900d1b3e3fdc501851515ea234c35b883f83ca25f21c3c69d1c5620443c9883f14061aec1c38367133920fe41f89828617093c09b830b1675366e09f83630eae384470c8c9f827e0d8c0d08b970a9e05c481c430b849e25e41278b47049e0c2c34f891713b5320635d897c9783093c594430b849e0c2c5944b458c1e11ca56cc13f0eae107c1918ad086170c2c16b8e0d1377055c3ab430b93762d14127869f06162b625a7c4e518750c2e16b86ab027e3dcc3ab841f0616138c60f4b45849e26ec568869f15b32c542f2872501ce39ec4784ad185ae2ae609f89a293030dc419086bb130126ee1278afe83532e8c2b6869f10421b4c2f4847f104e1d2476c8e2b10020a5c4dd88591fd219240d480a90fc60f0c79984a294fb1a7c0e549bb93763652531c507137b1a7c74d497b8d3e327c4bd49af8e6e1c524d4c749169e19bc2c6470589ae141c38249a18d3e38ac4108fc110021b4c3228241153926761918980901f1abc40749998d7e36bc6fd49778c1e3bba4abc3c3078229f2127c957049e04dc58c495792ae093c59149578d3e093c4ab8977178225624bbc69f0bc21bc476c897692af255c12789c5034e271a4c0c2dd200e3dea4bbc5d91295255e34f89a91f81251600d90248fa71a7c640424f849e1bde19e8dcc8ba70b9470844d5807e1f4a127c137135e093c26a8a6b160a1bdc5638b35139a1a8c4a28b390ba62a6c4d389bd15de03a44724945939a1a8c7158801130225b237bcb0501ce03d456c8aee89ab25144ce824f128a13544cc869f0bc21bc44ab86f712ee174c4b08951134e)) (q (ReplayFast.packedGroup 6 0x2bc15084a50cb61dca11cc403089a20ba0d0c239046a06842134dd3872e1b7a5e2c5f7178936d62bb85469b6734c41808d649b5f17bc21f4d9f8156013a6cec23f00dd366e2be8b809b2b17dc21f4d438d5a2f1a5f3c69d17cd345e34a868906353116622804e9a2b2a740d2821504b933c6043826299df08ac41c4ced970208ac7f74b818c162e02515c08314551fae30b87ea979f184c5e74073814e01ca672c6091d99327e3518fb0963b1ad43718b1c8c6b0ecc31a4c91814a3d1a0f9c0b703e5323e200802900992fae7e7813685731a845f542a985720aa405047418066017a279c4d709e61d047204c8985023c82641c0771eb51df66a78d1919f21df46984c23822639525f1c1130635265626589948003029c00048ff947a0282470c8e111fd2f067568022976b010407f4b9785ba24e24f4c9e914f12d6e010813b20512d6616e892492731aec49c4b0f8c4219aa586c26104c60aac11e4249842e0922580c549171d2b96789840e95b31adc7c24acf933a0612541c6cf15052a865508d4319e2091468b4aa1954209041238cec954333941218d149507132c50c4a7d881e3c4c0114a6381ce0612524c13d10d528662718ee6940f09ec1408546940309ec11a47e3805a1f8a4ffc0d10229269e1d380208f1b2bfc4d38b288d97188c365878c93e30aec13149a7968e2aa456b89a7162926fe5a580228b1f15dc2c748e191c214444df47798ef20baa4c7c6a3131d27b6146863c93d712441fd4999933225e24f4ca4f06d2286a4ebc2d50639274e275813d13a627562e4853c93a714e409e8020937f27a44f6850713e106e606f81b8937b1ae4265869893770da452449a98da617a24d0c3a51301034e18d80d30d31267604d837c93332d1c10b8a4e932b1aec7c249858a8a18b411a498381be00824a4c94b0a0e25224c0c2d905b600824bdc69d20662d62265c2df099525d64a789670a0a25722c7c58f0a8d132e1708020890f121c26548b592ea22d428a8a8292eb143c28388b6917f27fc45f89bf15c9251616c8020925f1aec27382e10d3124ae070802091df23bc493d0472095249635d8e46922f044418a49098d761a5c18b48ffa0922802477caa915fe141459448e986d222a244ac0cd1f0921be04e81848cab05ac050458f8aee182c2a2848f037e097432a858e8b7312642dc486b89d614e2392cb011c51163e12e85bb1ba514ae2bb860b0456151c295858f027e0d84146881c8b1f163c39245b9877a14146c6458f8c1608ac04181bf04c114ae2bb860b0456151c29587250d4e163c11585770c1615142a3848f067a020c763900304c2374c2dc859909a211ca392c22b0aee182c2a28547091e23fc21e452b867a04fc29587fd06c1163e30586cd1b9111561b980a0867b01dc15c825e864f235c2868a90835304dc0ba81a88617080c17b41f9867a0cfa0d4c13708aa0b7439281a90dce183c25e85670b1e05641b18e11045a3d7a0d4c45503521aa416e84db10dd06a60d48973061606a40fc832713aa205e0d3877a864f2be428780e711d507e622a81a90d7604dc0fc8817168507e622a86bb03520c9c43582dd0d3e0a5c44a89d3034e17840fc8d95042a0d741b381ca912b205c09b486b8d3e3fc44ca41a988aa0c2c43581a912be04dc287816f112906a609b8909035205bc47441a98a1e0b7409b85530296039c477850f035222c2484c9090ada26e40d38db10ce63afa484c2dd0646226a435c455026e21ac41f897890d7115419386bb0d3e04dc40b8a791d1a21aa40bc6e31dbd1c9616e8724864f04dc193881712f1226e4dd82f6902f04dc193869f0f8f29e41c58b488d871ccc7a243278dc60c9a2c7c46f10c210a46f24455861604dc3e3845511361b0c4a885170b1d1b0e18587c708aa03d409b889b13f6269428b80e9114111563e3888f08aa1b0c4b9869f0ada257c495893712ca1abc6da4455911e1f1c185813702de205c22a88e98a1e27ec45048d591aa142c287888891ab252428b888c91a7234c285850f1181234e54688bb8a2e234a40bcaf90a1e23aa3e3c88f102e2d1c3e389da88b7116c36f4817826e1b447d388d51176223c4b985d9102e1a7c2de8950902f249449782cb102d22ee09b86d11f4e22ec46ac6e310ca118c2e185670a9a1be244dcc23113522ee44785d9117623544ea8aa3034e324246ac5d913f61a7c2de89a49177115457c488f85ae2062185c88706151f1e4bc8fff14350c2e447830b0d2e03cc27d8a070f361a5c3e348b98d5e286244dc3cf096e393426f889b0db6057423948a3876e219244dc56702ba37942364899827e14f2447c30b0d52136c40c886f8d76055c60f481982ae268a3dcc1dd06351c9e4d48826861726f418545bf8e0a0bda0d4c1a9052e08542df8a7c8d87206409b461987861b0a185c30b0c3204dc40c82dd05ae1a7c3dc872716291ee64ae89b7201a280230cc13705ba0b5c40c86190bb21ee457c4619826e0b7440c82d70592176440b886f0c32135c4478d9d0782254230cc61912c921be4e084d71b3a0f044d2481793723afc0d3895e8f732c3c26b886e8c33069c40b81a7122227aa22ac9b91ffe280a185c13708aa186440c88990f722c3426b830a8f73115430c8899026e20643dc489988aa186457f48198a922e5a30cc1370da218647d344559032) (q (ReplayFast.packedGroup 6 0x45247fc8ff08720282864c545084e431e143863aa18b1bac6f14fdb89ba1b3c35485491602287c00880cb074e1d7c1028a3905ba3f6c6075041a082159a861c0bf0309430611981a290c7218c61650bf842642f614481e8a1770bdc345842497771a845dd50b989b6419627d8f0980821e6a5e6c6091ddd2ac61b882dd1799191e3038f088c4f189c323855320c9189e282895e878b00b41e2862700e127be35189ee951341f43498eb890e31a8c43842b987820ae24a6c6a31299255e1998bee8fef258c3fb465992ae2a241df8ab08c9f196432786dea11b12348464c5388fe314a85bc017003603ea85ac09b02f942ce07880df070d201e0208806a1630bd462f50af807a201a856c6eb1ddd42ae05c8c4aa1530da45294fc3881a1f72633c47d18cd3e960ee89249ccb033c7d249ed845641342958fc2869f17a4732834e80d701ac4f6835ca14f032c0a250a58166428e01c8086a1431b9c60a509f8d5626044df86989c8f1adc0f28e47122e04445ac86970d221a1434a8503133a12441fb80a1137a09fc02b803f0425180e2a28261091e180a792c6091e4904e633e86870271427600f823504760a1c7ac509b8b0a41f284cc60b0456098218cc60f17a503461b88fe501a20ca418c4c158d9a3052314c6291b3520263168808a12f00fc190432585aa0c945e650958ce22eea849c2d5064a2492848c1bb1f55423e30b8262a11b0e9c22248db803a006407c48cd91b62332845c48d0141422636d839ea03f12dc239476184da1d82479c2bb073d200e372901f11e51dae2b588028e2b1c54384876b05fa3e6c24d82a0a10f18743214f1f8da23c7c1be50858c2a150a841c6e91bc504d60638134a103182c1158544a0ff00842c2823320fb10cc4155037a06e0304716846ea0f7182430b8136a0f31b6c83bc46b08e241d605b8084a0e71a543448316849318742b98248a0e3118440a4c538746314a837c6330c76123c2a2506d805210044644e1f8ca2387a300c6010e213c262bb8542917f0e9445f4ecf8c16098a105c0c304153a3e18081d0944b14e422244238d6e16ac34c420b85023c220ecc30102162892086cca70479003623b83a30845002e146820a80130594023830100123a3c0478b93001a0762004c0090016043272ec6410541314672e81d6987f074472e8f5c93370ea461f48c9815a013a297c48d0a5d1d963b28ecf18a122fe2048f60916b22fc45a899b0a2e1444464506b810a11ca834c50f0a2a2b72537c611056e4112522ca6f148a0da450a5067942629ac1b48a4291d3229447488b0a0cb25e44b4850712bd418e4bf8a1a92cf22344b3506189962f5a6f3c0a51bcd417e01c8100a0bb01040804f339e66129256fc03d15bd02f605e8740a0b7280c51b836914bd3a1e00b801f07c939fe2b98e7e9c4b136c6fa4da38d72079416a8e468f230a5c3c84cab9b4638946cc49a98c2a32aa3b1c69f1d0d0926124821713521d8a0e5c6a303954166607887508dd2fce3088bf2a0af09841f88262a0ab00742749053828614f2828c021028240a2827c2e518bd41362bb801d04560b945c0814706c6123c0a0843c8ccb18541ee8664a09708ac429904984c2411e05a8086a08b06ec12e42ed85a20bb2821c28d0a8d40fe24787c89e7f3cfc17e4c978172325a81ec0ad0156315281cc76f0545063e0c4818f05d5117622e80b70906133281acdef185940b60b99024a04f08ac61850258db2408e26280a0a03f07dc1cf4c8b88061014645501b8312405e13481d2a02b081c5b6501388ca229a807c1e90425323e0568c8ea01b19f43418502a00f1aac35286a910d21a9c4ba81a71ef32bb47bc8b169527142c8034a8595263de454250078a222b7256fc6a70d521e62262c54d0989233656f85151199236e283850f11b5400e283850f11bd3ffe34f88269fef0da46cc8385042a3f7a7fac07704c534561488d148a5f0ecc29784449fd31a7c6f74bdb820614f25dbcbdb176d3f3e11383628fab005c3ea4e6b815639aa7e0c0b902fd3ec62008d5a932b26540104c89892a32225dfc43310790b3e16782ec8adf007c00b903a877326fc1d38022835b136c5df4011808213ea002c247002200143a887170bfa01cc0d6856f0772398a435c0cb10d53eae191884a9f3b18a45264f0b850e3c2a512c27503ad288e10b8a23083628927cdc0a5009d3e46143823c8f2336641b487909f1f03042b347458056091c3a28072809b009c0264639851a18e27c2c01b01f13dee012806e9eef329c11a40d786b2035a7bac48d02653db628e81449ecb090c133829c9ebf0eac1f14f5b804a01321a8c2d306a13d3e032806319bd3d1e00f801d05ce0ea2313c6270e3d3cb63058fa69e2702e40c24f07874e17226dac6071b693b9e36d825c9dbf1cf41094ecd8c22097275fc33b11b93ae6219853c9d3702ac783804e9d1b010c0e64e7381b60082393c69f0e4d0ed634985390a7a0ed42e44e4b8d9e2fca720c48d0879224634b868b0a05223672088910a0e22324b3c95d12ce14244494e418a2a143c4ac48038c86200c2c54e399b4213ea190c321109534562b686f10dfa34542c647ef8d9e378a2f3c7ef0bcd38b602189a69823117460844bb8d3e12ea711c6111e59364623e84790902364270cc231044604da17dc0af05f520be2d986f88ee7) (ReplayFast.packedGroup 6 0x4556368915491b3387449748cb91b2141c4655197878e24aa8cacca704b9464e15b822b1d8d24c61b88930a323371443241a1834214925edc4dd17b5463e0088020a31b089c12e444386ee02821e9c44307a602047db518181ee46028c5d18b09f60f24868518b89be43422bfc5810afe4342857c46b215e11ba8c4c4b50141461e86f83e310c9391e1978e46a30b05ec0504f9585ba0dc47ca8fe4a3073c7c4df518181c60082709c3710652384a8bfc2d517c61c14190517d85ae38340d981c122ea1aac3688e651bea1d9c859857d01c6036c8bc4df59cca37d28bdc4e50ecd45e616b8e0d03821d5c8bbc0cb01f5446688c8d74a2eb0b5c19a8c28a2e715f47124e5f9cbe05fa8b8c54922191d7e3af83f7181d45be1598edf1b5945b655490a99c1227ca50ecb010a9228e4886462f8c5e18c405049e5a2da27948b690a9143945b6513836913e545ae653823a9cc71a7c731428f83c20a3a89cd0d30d5244e28b4c33b16a9459e26d8766a2cb145474f5163854e189267bc09b030533d604e817c99e733dc67a844b089233ca67acd69089e33d267bccf71ae611346b54307857e0c1a8b0c2030cd5457e16b8337185145764b18b80a2b32a9453f8a8b22b22a528adc6ab18292ede1c2821505223b1a3f2c3c3176e19bc33887e50b15456624e8d8ca2af143c8a751558d560c628a9c50f177545463558da89a2b185c04182608c8b1c0c68a8644a29f38f474a45f18be21b7a8a6c3c3224d3d9e1ec8f669c2f10cc3028e1709823e7c40482310a492f0e75c8141178610cc30283590fee14943fe84c100eb01d42374fef84563fbc840514b866e107a54cca9906b23ae283fc49502552a66304843320fa14942be87fe81af2f0c5df8693086641f406b853a95172a2c30c8a989ecf0f8c75c814120fd3d1606d85be8f2f3d143cb8f66a29301dc18051478c1211ba8a2c60b0dbd450e0ab817ca2830f2427d4f31a14a0574726c0f901fa033c726474f805609140c5806f1e621d3a4c1c0f11305082e30583010456082c29250c58c12431289fc1a51fd230b289ec6e92277183c5b75139982a04da841c60f210544de3738ea2a26b3ac43848d9ea267147421e51318c2a2dba897c419143d44b635386151b9d423e041908ea2571f847ad4e538ad6394a6d9cdb31a1144a61158bc906c21a5416e87871701449e34f8f8aa24b13746d251239c36151a7bbc4270a8a0a1c7bb5121813e0e027cfc4af1f3d245635386d1122a3e1a88fc6a9112a13e471b4ecf803a1f3c7d54b7984b63b3c78e412f825e2de21a6c0af06993386030806719c1447634f86a115d924e649c8994a23713ac2748020a23335f43208d4ea03f185c80f44a988f6190425451178a5243227b8cf7120ba150a88ad081091e2e02228c3bf08a109be2bb90848437131c335418d831a09bc10d4d958c161614114854687230e444ce4301845602620b2c48f1b29042e0b2830102163a3a3c5c0630f15444e2c1858521a144464f58de09297142c283894aa21f21a448888e0a21b138c281510b95fe1424594510986f640844d1510781861342882c62712b13ace1e188f91d653a962378ea508d5440e04186171f6d42160df90849d8b15ac762510180b6084a843c49f210d13ce28484f2a1fb136c27d90fd035943fe24e86489de304441978bd69da701cc7698ef0a1fb0e944f550fb89b643441d284faa1f3102443250f78aea421287ac48f08793efe1be827f1f7d43ce07e90df01f143c611285248a5318c45264351825e135c2948350a1df044486f8865024e0e94755c4cb1d55418602185990f4d11f6031852308fa0a7a7abc1b11ead3aae35d8eab20c143b626d8dc709f543ae26b8bba9fa324740a741d982ca07623eccfd10fb21264282855c971f138c5c74e8195823a0455a4b8f971e14da6dac2131b2e096a138c27504e2348a5c7c4e3171e28e43af428b9b2e07a41458db4a1d31fec58050e78d161a1434886970219434606e80ed0041041e0608106979b2f3486840d185c20342747c2751d1d38963548e24a0ab10bc82a4f65814e3d9217dc47b05f5274e00d89d2835316240d4400182c20002872c44900191fbe30b87ee9e5b1b347964f5b814a3d6a871c2bb1d993e6e0128f9a982304847894483890630425e2c48f178927c630889f0a14b057485250e182ae429a7cec6051f393d3e0308f4ea1bf136c0085013816e404a31ac6bb0c69034e17080d2930b18144c24b0d8c222c3220ac0470829274e00a89d291370b5c44d4a198d9e2862805c2df201508862ee82209063109c2a2849310613d460598f509c6f00fc71b4eb5808e059475a4395872a1b7a86ec5331bc9436e14385f716c5436607980e1070d3abe1d28eae9e771a7479d4bb78786141c5db50d78d3a209c6eb87490cde3b127becf7d0d89187e149861f0c8943562e783dea1a718445b745218bc2148437886750b15434686681369f7b185c1ad8fbd20413a8e3538ea2820b041428141e783ce068a867c61716dd433630b8eee9e1f1a9c7874fc589b6410427d4ca399461e4a7c7c6a917a53c3630a82b31f8923ce37488f29aa33e3c26685669a8b069c7864cfb9a8a33ec1218d509d7b2d045a4861d168d0b460308045014a3af2002c1890092091c01580610ea200142fe801303560b4471850cb863a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x22f63db81d304d2357a459c8bd1166127445b48df800a1eda462c3a72301230e46288df0936230a8e5c46d19e627e2462c499093e23128e4c4312375046669881191a0934f63058dac99770f7c64d4cb9997232ec2018d3c997310141ff8cb8a38f364c5698afb0b722c92300c6011085471683785469f630a1c11a41ff9aba07fc8374d5d92c6151a3c7c04107c9197632e8dcf0f1d35067d88d5c9a7f0bdc16c90be84ef0b0431f838304ed32f665e8d3f080235023b7cd1319ce0914691404b81560a8c3b7804aa38711cc22051c1803a006407d51b3813605fa8d6c61307962f820d7c601035d441e2429106a29725748a5896a9d2f3a5c55350bfa17e0e7a8d4c6ab01f6203416d80cf1c3a080c34c919d95ca0e7a72fce5f073d138627084fb0792038c8c6d1a70b7d45fe270912f09f528c61eb84c892b706240029016842f28c410b895aa2970f0447c8ed8a273085c4ae503989322b4a13bcd7d19a2353c6988cf904ee02ac81c8824899f03042674ddd85ee00fc6ee512f8b3246a417b45218d421482759c56b1d6544763678f0ea1cf2e9c26588449fb7219458081571fb5431626e89d5074e14f21c3cc3b070e26f27d4d08f1a2a09ec0864b5ba11e3b1c78c87850326010c1d38e2d16b6292417f4bb1904e2f1c3a48bb0961b12dc7d449fda0662f1a15ec2bd010e2c324c4c989178e0dac81949899c123cec4c449c3938627f233ac58b0cea13d21dac13f076942564058fdb10c93fd65c68ff5014140de19b90370d2230a2825c1c322950b8e07482e321a10abe157866aa06f1aac308915f03760adc614831901d6098c15e808685c70b8c11390a706c53da600f82b71eae18448c649d589ba27547b44aad955a127456e4bcf979e3e1e07980e1174d3d5678c89a70f090af6308809b057a439c12e4f458b7606fc30a85d11b1d1c063568700950f2bc45578ec5150d26061f689809e730adc3088d8e9dbf08548224e859b2e084a6d1c6ab17a5363e12e82631b2e3b7a11cc0a50471356e16b8f4499c31b4489c47e58a0e1f9210dc6e7043512a605784a8992313e48ce4c458d9a43124e9c01d13a52ff60318ce090071a7488e46c18d461b02301c6030a8d0cb619688028e2b02a438a407980f240da5bec6d11f0d29460228c448c6b007431a4975804a3242336c66d212908e60168238801309d400449598c16412a2e3c6a30b8d163e305858e929325244ba41b9837246ca4a5c6e716f925264a4894b0a222562456c041101922ae456850f0a1622aa456c8ad0a2e29425c2c6111f1d078e0f182a704250dae1b58a7381d60fdc8dd4a6b8c2e01ec5c24a4381ee1b4416b91ac942f098c50b8260945334548478a17854e08f21b5c36b212217148548e9f178e145c35788a493c736346ad86411b1d26ee1d4897380820f9a4b6cf5503a50dae2dd85c106d524de70488e091d7438c27d48bb87820efc514473f8d56136c86f80e30ecd0dae39f83371b460daa39fc36b11760dac2e2873e86d70dac45c8bc6870b142c28b88ce86d70e1416a81e5064624941c285c506d522ee35c832303ca0fdc8bf436b85aa1ae419181e5062e0d9c39f83211c2606941b588bb11d5249e36784e30ecd23ae34e8dd70e4e19cc4b68a43195a2cd245dc51711ca2714475436b9c260c847958aa312a2289c3c0821704120daa39fc2d50d720c8c0f283171e3e1cfc3c0841e8e7f0b5435c832303ca0c5c78f8f39133a1cfc3c0c2d50d720c8c0f2831b0d56044c5a787048e7f0c8c338c74104250e162e290a90e7e19c4493817901de469453588bb070a0f0450b89e3126e3a143c049278a1622ee07791a5146e2be44af8a03042e1e440bc8a5e8ce3171485489270ce1206e45d8e9e8f03085c502912f17f90e1635786bf1022206c3c0873312e60e1453947818f021f7c76c91bc8ce319c445dc50b1175249e35b84db21be13ec07183f707f2249c4dd837b07721aac4d0876693771aac6504927866a26842df473f8b8a42a44dd80ef124e19c66eb86710d5e1cfc5018ea9142526ee2e290a91d3e25f6288851711c50e1614b89bb070916362b4869512fa16328a9cdd70ce21abc4529153140546ee19b89812375138619a869709c246fe26f85bea1c70f1c8c041df83be438a8decaf9146e297c7a0895ea37739cc00d85be9e8b0cdc7a250e3844e068a683cd07023233227f0c3c710c933c61348e9a907320e470c80a094b7005c0d88cf0941f18447f090e28af715ec6eb4913941e28c22bdc6710d5e1ab42bd891313ed283e4fe8ae912b63d0452d49139226283a8dccaef0a1e23928dbcaf50a1e239a8dacaef0a0e2c624d9caf50a0e2c7a1a9c3531365174e0a085d294d729ac50948cba0d2232a3e7c7cf236528ee29f8a3aa3670bdc0788980a3630dfc16b841f16c60d728d7cfe104b946b60719166a35702cc12f491591b6461a2bac5750d6e136c86f8865079a24528d4c3cd234f0b648c051678d52459a655c3f7230d29ae5358b3512da290c10b8caa95870ef456151a5866e1aac36882d7083e06cc0e080db070e37d28d1c17708a9468644a80faa33f139c611500383863eaa571c6151b9107168018ae30a2a233a0dac1c5036a00828cec0cf176926561e58994925f1a9c3668577125d308e35d8c229fc33f8412f519b90ea11b28ccc09d0305) (ReplayFast.packedGroup 6 0x3ec0658b01007623340d988ed038604ac19a82830dd60e7c0e080fb0376386c2ec85c502f644843ce8ec3003a069414583b707ce31144bd91531be246e2145c335007605ec3758283073e23340dd8ec315ca1aac6598dcb0ac214fc09581c1036623b407d82f30bb217141b380cf038613fc8d48699188a17cc14591cb19e6242c5598ab706a228b2145c1c3036623b44018b11051646e2588c1b311da2c42659c12b081a2f5401d497b997a25e2466c03b0dd604ac3558e0d0d2e1a44345869505b223ac0ba91a100b20a0c7d5812b066a171469f428380760ab40bd812b07de02820e2c289070100ee466812b038a06cc2e281c3050600ec1f68586807707144bd812b0366070401d85c5144a0bcc3558938850707144bd812b0366070401d828301be171451282f30d5628f64b18938944b1b343198203000d25ee01d86bb038a0bcc19a88e383e20c5a218c43110550a0e01d81c505e60cd435d82831ab100ee01d88cd8bae04aa435c50f11c5163630e8b30807707140d9803b130615a61f6812a807707140d981c3037607040958e65007645f414180fb22f2176406585690b1a1f2688588f08b1b163475c8b1521d62bfa2c6cb4116762bfc7598ad68ad306944bd88cb0bbe233221ec43914790d961e18afa8507071413bc1b311d900ee0e281c3037606cc1b283351cbe23b40e080fb02560bcc6ee83f3007621ac65986e510061b540d286ab09fe46842b4839704ee0a0c41387490b1a2cea141d0331b62232a13bc1c310060cd41458db322a6284201dce5f1c06399407d80cb003a1b9436d85511bc21024206803b20f20a0c51287c9224500ee00e8803034a00ec21e90c91e5618cc13b8967104e1d2465d8cbd9d7a33ea65dc8cb185a233213bd11904ed2c460e188030516454c59d491f968e271459d48ed825613ce7f0918086cb080c0e2428b9bde163213bd153123e2bec5888a4b11da13cc59241c582560cd417b81c500b226020e2c12b066a0bdc19082d9038a084c2e282771965071619a812b05ee071413bc0f1130107161568e031e4106e659381c515fa1424476410d84b6098c305810c825737fc0958335064206e413b812b066a0b5435d86ab12761f3a095c27702ea0cd4095869105ee06e636a8203233904ae13b833506ca06e400f820507ee32ec0e18e5b042646b44488157051612447e3812a997709dc1b2820502e20ab472d80a10922224256ec3f70c650d961b285d515b932be8ad813695bb0d948b6833504ee05b435580f5116a420c3eb8cba95871aac2ed917b0f9d0d9613b833506ca1f3a55dc2130b66176a555cac315d5254e56e83bd1575204e1df83c112a50d966e68d4086170efc1e08aaa84ef0cd413b86eb06ca46741b283350d220c2a32ec8650752461a1b2c36506421aec19a82d504ee204c0bc83210d760b5435581131bba136c4328deb13350d9619a8277198e05e4375817b197a0e7c3558cc5038606ec0e08caf0cba3bfc22a854d1f8a45e4302880906c93bfe13b83350dd60e7c1c09121051a19ac30286f904ee0cd40bc86eb10ca03ec8d4801d1c0135061fb85da997b09dc6638cbd066a0cfc0e18caf0bb5331e1018cbd84ee0cd465e8cc58dd632bc69f4cbd855a0cd417b827702f6081405083f907ea2f864f5889084ef0cd404882768f031b3c36b86cd00460ee48e14277866a373413b44e18862051a13bc4e105aa425c1908277066a1e04374913b1bbe331a3c0c78109c2400c2ed47818f021386270908304ed13862708be0995f1aac6628cb889c309dc2708d41181e0ab41599009195e070c0e08799040211b2657cc0f066a0bdc65e8caf233532f619a91ad0bb5138613b833509c10a0e8448ec308e509de19a8cbd06420b5435d82770dca0a0c2d08d599bba204a13bccbd04ee400c2ed87818f020c8265ec3351b9a32f415682bf1ab23bfc101833505ee1a5c34582d9217a03ac73983f5014142f640680191ecb27ac7a7ce990a053bfe6ac8277066a45fc2ed4d59997a350615682bf19bb0fe40504cbd84ee2f8665e8be10386176a5f0c33505ee084c16c85db217a32cc84480eb23760e945f04cbd8d5632f4662c03f05e606cc7328df6997b0cd465cc5b3042532ce8d981e884ef17541608276995f01044d04277866a331413b832105aa044466342778dd20cd466280ef073e33741c09121051a1dc4335860d07be0cd46628cdd0dd20e7c8908381051a0a14144810301de09da53bccb9197909de3b886e90cd645b40bb8a0f01163d3c30281170c7e0e0c1028cc31f8e04ac13b8caf14ee32ca657ccaf12913376374839f234603ac1fa91ba98c73e6c38886fb05463d946314cc5866a1aac6628321212e0b5435d8cc71bbe044c26d8845076238da663c6bb102533163748335073e46cc1c08335083e1ba401f8e030d5645f48ba81b31cca30548bc86f909f532ce65c826905461bec6598403080a35aa659cccf07fe32cc66e84791dfd330e6638cc3080610146ac4cc3998a0ffc6614cc79a82331a8e7c0f5116a107265fcd870802360a658c3a51c0132be65883ff197e330c1218cae99831b342be8df4826704cc8644cb1998a32c41218cc0a2e71b348b948d591aa224e4ae850d1125456600e83e4a297452c4b84a958992456253fcaa514fe127454a51cda2760f8a6afd0a71c21)) (q (ReplayFast.packedGroup 6 0x280a13bc3df22da0dec33689e914fe360a12cc62514fe37c202cc2770baa09dc2ec85cf04b22a6c02c82770b9e196412c8b390076419c02a80eb0bb20c2c2e1863306f60a2c7958217163217ec39889130a0a362c228c58d16690a2e833837b0d560bdc06d86970d221a2c16c828b22d6085c58c88270bf6389c3988913160a141473c42598cb209dc01d85d90b8618cc1bd869f0bc21c0c22889e51d2e09640d287d884b3096435582f712a2348434b868b22d62a9c80c8d4c88a3016401d86590d3e17ec39888271c4e1d2422885b9878219d210bc6a1186e085c5744451a37a280a185c2770b9e196402c803b06f60f7c18581a50baa170c2648633128a189c59c8451163217ec3988913158e16e424e8e971b11189e31387d9938a2a8a313c69f104e1d244858c2d0ada2c6c54387d9159111463508aad18f50c2e13b85cf00b20f7c32c803b06f6015435582f701d61a5c34882c90d1602348b585d50992170c4a28a9506162ce458c849f1a3a361c67f8d49048a189a185c4c90d3e254c1858451104e178488287490e062a1c57e8cad210e28ca54ac6331d2e25446908d4d048a340a228c9530a0a0c2e34f85e50e46209c3a48b270616114467e8f111b0240442258ac892a7347c6808d4b156e360a4a2c9e520ce29147f489f48d7f1b3417b80eb0d2e1a2c34a86be8cb309dc32c805491d71a7c41387491be230b4579445188a20c2c7888abc8cb339a435986db0cb223ac0d981c11ce523ae17b80db01d6251232cc6cd0d56160c27283ad1eed09de02c803b04ee06940e188030cb226244f48727104e1d246fd8b468cb3196402a8abb04ed1c9e5208a1116660b4c475465984ee016432c81c3034a1c9c2e287a190062cec41387491be230b456547278cb217144fe465984ee070c0d2805922da196439387a0923f415473947a190062d1c4138b3b0e921e8457f47278e4e09dc0e081b300aa2a5448f46598e4e170402c8658923f17040d98c0f0be51c9e13b81c3034a1c9c48f803b0e4e27a413b81c322da01641bd805515760f7c49bc4c9238e361c6c08a7f1ef11c9e01d8277038645b40d2805906f601544c48727157613241ef89371b06361c3128aab093e254a55dc1c1036647244158a958b0639ca415c60910563ec42134727a0ce23bc3934a559d7a18cc324c9991a9909de324805501d609da324c2f705b21a5434582c90d221a5c02a803b00b219242e5880322da29544f48a95115a2d1c47588ef05712ad61de83c115892a5607580db0be61afc50e8dd094ff0efc1e08ab294ab170432cd033126e375a324c2f705b21a5434582c90d221a5c02a80eb01b6016401d837b0d5629544f486490f362d2411d8aa90cb246b47394649807627a4401916d0c9222b44138749168e3b6459d4659899202346c98d1d1b0e33fc6a482451291192601d916d100627a41bd86bf07be13240468b3b238e38ac68e8d8719fe36044008949048e192432c4a558d56262435f879b22da24dc3364a1da0a610ec8dd48eb948232b44b548ad94aa2572406cd9314fd1e6e3238607134e3dda35fc6ab239218247bb466d8d3a38ac40886250d7e19b45774625a1ae0ae455a405981de015601d862500aa107c0e0879a80ab015454a85d90c4a23ac61481bb0bae22b4406803900b223c480f8a1c80b3015431285d911d606ec406805900760dec55d8c4593d22f861028c449577015454a86250bb223ac0dd88ad101a00e480f8c290bae28764c4860b0d2a1a2c1f983ef219228746e848eb80aa175c02a88eb07e627f447848eb8c4a2aec0e181c1034a00ec1bd805511d60fcc5f08209188b341c6b24be1a0ce27a42ef8a4495770154312880d00b242dc01d83f3216a375480748eb93023772312c0550c4a06cc279462585ee0b6434b88eb00ab18943a08055157618943a0805504120bdc34b89a109f52aee104880c91233a5c6b3479b85ae2242312ca95067e189416b841f038200ec3cd889181f6032c4d1479b8c4a0b5c6148a9500761aac3cd86e7182a42d48d8479b8c4a107c0d981c11b4246048a081c31956176a3c0ca1f0ad118963cd8781185206ec8e08205112212444f581e30c4a32e243ac6e308491e063cd91c10f02070c17b85bb1d322f823c0ca95067e00ec3cd91c106f61e0467a8205103e26fc35588911bc216fc56c887494ab2bdc6568a348f0300ec3cd91c119ea114c01d8cf506f63b0c3c090b50d56176c6ea85a90b622aec0e091a08f3f1b343cf49f58ad6162c76283c1117627d41b48a54968727a475e8d6696231b8c85d479b81c603dc5a184fb162244bc3cd4b438d2e46fa588c3c923192ade1228812952b00ec0c04a25997e33624c2c6ab0e821cf405d809b021925ee1d683f507ee4322485c69f1d811cee1fd873b181e027c0d048eda1522a52466caa915362a7c7fe89f28be718144c284268ad305144d143359bf630b459e42f39686271459b428ba0aa0082141cfab03e2424a13bc3ed237500ee01d80eb0ad246ea0f5c235238900ee09585d7007605d40958283119a0bcc19a803b02f61bac13b8ddd03d60dd414580a086a32894011427784ee23320f5c39f03d60c52141c03b02ea2334104803b119a06cc47681bb050645e40e080fb019605ec179835f08aa04ac1b1823105171bac2624283919a070401d81b311da) (ReplayFast.packedGroup 6 0xec1bd802b011217cc2e780f5128a062c26485b9034a08242fd82db0e622a6c58c89130a0a28922dcc37b01ea062c26482f701ce0b242dc866d16722c642fd849f0e62361c28289128b730dec2dc8a9502b614f2336c66d1b0a36046c18d7f1a8e230c28985e30a1a2b82336c3c111760efc4098cad155d18f61d885f5084e176c36d8bee8b730dec2648e970b7236246c28d4d151a2a6c7d684491446251a2f9c03b13120dec4f48ebd01ea039c45a8d8a8b7327941bd8e97151a2a6c3b18d85078629ea1fad06720b6279452283c111f227d2044c03b06f600ac21b802301121f3c1d283f515ba183c6f1865708d5022601587cf005610dc00f83b101ea16e42f985d5003e3e44537803b07da26244f4801f1f220e9400c849306f6172c8b684ef1afe351c1fb86210c7a1f7404482811b0233f46a9844b048625522f9cf9d0be619660dd80e70bae3ce22dcc02b0b7219642d686328cb30ec421b849300760fdc10b90c90db639a40c245b995ba0e942dc85fd8386191a2dcc5ad035510de1d687ce87eb28ac3e783698b06427421842d9947e29941b48a0c842f026c04e863a838f160c2f9418b8d3e085a02aca8515263de2015c1c7005601546ad801d05ae00ec3c0818a83eb2bf47378af8831700ec02a80eb0056457c6ad818b003e39940e3801d05ae15a429b8cf71232207c8a391b0838f062c01580551ab6007416b803b085e15a20c5c18b00560b5c02a8d5b075a007401d87808317062c2ea818b0bae00ac02a91a5209603bc1ef803b083e08244668e3311de326a0c5c0550056062c6ad82d70da21aac359893a831701540158d5b2096062a02cc3df11d900ae02a80eb00b200ac0e383a5237500ae02a8059037603ac01585d50bb22c440fa8a6b23760b6461486171342303c1fa903085b3170c01541f580aa01640dd802b18520b6407581f521761b6c27a823d0136027c851905687d7336c6c284011b1107d602a80eb00b206ec30584f518521a5401591bb0b86365c11285d5011a109c21b81f50162083c13141f59efe084a046c4930c7500ae02c8c290d22015407586ab011a00ac18c91bb0317062c0d5c3ed0bb5062e53980548057023402c8c2905b206ec02a802b056e40dc3088a6f04c608942e080b1201d00ae02c81bb047e00ec1bd8055022e0ba401583fd00ba062c4c489e90b8a19620c5c05500560164614869501d6182c8dd818b0355078e3a48f1083570eb41f590c883171714015c05900aa03bc01d837b07be45b415e85b9131213bc2ed8c2905b21a2c3488697037603ac08b86ab05d2167c0c5802b1a35062e0c5866d0219062e09281e2805708fc1539047047a33f46a3802b031606ac3a385fd1d621c2c43c88251a6e07d466b45b980aa01640dd80eb2376176c30585b904c619b60588cb88b73182c2dc83ad149916e615a862e89eb412412e408d80b201540dd8c2905b21a2c34b80eb011a247c27a82b714de16e478e8213023a09ca2dcca6f03760adc0758c2905b247241128f9d03d2049410944f580b20234614869100761bb48a842bda0ce27a482d830b07823df2046c05500b206ec0778c2905b208fc01d837b01d6045c174808d13120af44f484f507fa01742dc86599d7a18cc6908cdb004e014438585fd0356210c0c58d3b1b2e35322dcc05500760dec02c81bb01de02344c48c2905b203ac15e89e90b8a13d61ef893722d913be53f8ab515d9023602c81bb0c16023415b8a6f04c6170412cc0b11d09023602c860b18521a4401d86ed1bc5016612c85d50b96096402c803b06f6015407586ab011a0c6425e84f50c1e46ec3678023131210a443089e91e060a62046c03b00aa03ac07782590b72175c8b683df011a200c1bd865913120a2c4f48a7f19fa13bc53f8c770d560bdc68d869705921a2c8b588ad1a8e09142de89708cb3016412c86278d5642822dcc5c104b10a2e4c489e90e4d096602a80eb04b20a2c0e191ad23750a2e02a805904b213d4077828b067e16e2312c9c51be2242c55183c10ad62bc22dcc03b1312200c75e89791692201453c44f581d6472435f91bb0366160c415428b8b8600ec02a825905162624077880313d2171439380ef1006209c7138749131227a48b684f5034a27145a3457b8a922e3a27ac80305ee0b242dc88ac851703ac8e4857d0d7e06cc415425980aa00ec1bd80eb0d5609642e781c305ee036c34b86910d161a5416c879b131208ec4f485bb14a9096602c833f04b22cec13bce091425096602a805901de096413b828b16221764277c1a505b71a7c41389c51be21d247d68a868517262434f88270e922d1c57f8fdd15ad09de12c805501de09dc2ec82db034a1a7c41387491be2242c616866f0cee2b2c6eb84ef05150b6e13b85d900aa096434f80eb01de0bdc16482db104e1d2471384f50af619d4277c4ef0786189475b8acb1c1227da312c8f515961ac44fc457b8bb2189227ac57b15fe39e458a427780b20cfc2ed825980aa03bc01d82590b86171434f8989104e389c3a489e922da29fc7da869f05ee0b2433a88ac84b3171402a80ef0b8645b412c827685b71a5c16d8a1c84b3069412c86250a1618646f842778076170c8b6805501de1a7c07582f701b61a5c50e88271c4e09dc312850b0c3213d426b8b148c4b280c7048afe861727a4285828b9c12))) (q (q (ReplayFast.packedGroup 6 0x214c1538ed6863327fc4d1430b85ae077c002802b067200ec10381fb0616038c07b8963218213ca185c80313fa1f1c4bc4305931225e45278b4914f2286c4cc8790858f262459d4299973a15a211ac7d314f1077e2e2800580560ce400285da80b3303c3d78426800b00ac108800500b200ac10686ab05e203d407880df0f1e0e9c53e917a800b016401d802b000a08d44c481bb047e03d42cf833905d208340fd908f03be0dec8b689e909de335c68d8d371aa6210c0c4826912d9077e0158059000a06ec07882f10d561b4485981df1be908d630580f105e21aac106904504523302117c0c3127a134c163400580b200ac178803b000a262419c80f5066e08340fd822f092e2aa4478881906f627a411a82f50296347c6aa8d3919b225d40ae8d00845f037c07882f113121aac40c837b22da27a414c85ad0b6224ec1fc892702ba1114236837b045e27a42778a251b02101466b422f99860dec117830b08523a52117ca2507d60e1445588d50c820c12002c05901be03c401582f1000a1aac49386cd0afa1adc34c84e50b5a0fe463a8df5045e2e2215ec09f0476246a11ac8930a1a2bec1828a5c80b300ac0fd8207041a001419b833900760bc402c823506f645cc4c489e905321cfa11ac03b00560ce419b8005041a081c0fd82f100b203dc071831880b30bc42cf86ab100642dc145823506f645b415e82990b5216b42d891a100720de402c84ef1a36361469b8d5311be33f202cd16d1006016459d8b470b7a2bfa02cc37b22da0af414c828b0b5218246e7805886f3206c8b6423585e23a6411a434d8a1a2bfa11ac9a3214e16c48b8405988e600e46fa400580560ce42ed802b042200ac19c803b0dda0cdc355820d040e07ec02c834d086e433437686ab0b3e0d3421b8bcd216e0b5c3cf86ed179a0a2c8e088b5083a200c4c48e1122ee032c01c8451000a0de4550914b129d00161ae8d011a72355468f8237000a062411a88bc88a338443768bcd06ce0d7411b809b013e15a4268846d0a6a37e221bc8b5083a1bb4355837b22da06040a58de30f3e26244f48d391aaa347c66c89751a02119c2348a24869b290c37684db06f61aac17880e301ee1e7c4c489e905321d9a02cc02b06720cdc26490b9116a0f7c02c8e9f069910a61bd8a2520b6419c71e83c113c62b521a6d1c709de363218cc6d122cd071e607873b003e071a145d1c10f1d06ae4c4897913122d1c5278a791e82286a0c5cbc520de076c0d140899f7211c2015c02b0112062c0d586ab2142252c44d41ab8316175c01d802b01121aac0c590a113120cfc4f4837b02de1b9c0d5860f063212f45fb802305321f3c214873d10c106ae01d8089067e06ac0e1916d00561aac0c590a1131227a407a837b07be13bc6b041ab805602240c586e705ee1a4475180f50baa200c01d86ab214226244f4831917a63cf4164837b0356383c14588ad0bae0bdc34b86ab0d221a2c8b585d501ea262431f83df22da186468d8d471afe1f5c325865f1b0211441a68d528317062c01583af8076223a0c5c089067e062c1d78633007626241bd8b42875f022419f802b0f9e0fb401583af05ee070406f86cd03862b0a1d7c02b01120cfc0c586950f9e00644c085db0c0e25ea11ac09f0c7226d20d5c437143d062e01583f70f9d022604482d700561f3c61481370b06062c0d58605075a109a0d5c08900560b5c61481370f9e160c36886ab046a06aa11dc09f06fd08d62728f888357022420f81c30da20b5c01581b303821f3c61481370b0606ac3558df48317062c2ec818b011200ac16b8c29026e0b5c368803b0d56175c37687870be20d720c5c03b0f0e00ac044818b0baa170c10b84931071062e015808905ae30a420f81c303161944657418b8b5a176a044c02b0f9e062c044803b005617542e085cb075e08d44c4823b076e03d440183f596763e2c5a0423b83160fd4307802b075e00ec04485d7046a262411d85cb0baa45b41bd86ab01ea2cec57f83c118ee1f5c1d6846a88a336146a683c108a10fd6015818b075e00ec04485d7046a172c2ea916d0b82262407a8803167629fc7c59011167908d600c801d003e181411a8d5c875f170432c4235846a026c531423b8076172c2eb85d522da17044f48a4520ce03d4185905b1f02390a0c5c3a5075e08ec015801f01123d641fa83f7007626241bd818b0bb23d6475e909d0c91114657b91391469062e01580f5075e08ec00f80891eb20fd484e83f700760dec2f985cf031616e459c8b190bc22a6c381849f08a2190a2dcc3af00760dec6b083af011208ec7ac802b003e0fd41fb80f5213a16e431e81a50c4918f601d837b00560fd40ae8a948b733d6407a803b06f60f040fa8d66875f00ec015808904763d644c489e90bb227942e7906707ee03d482d83c1075d0fd60dd8a28875f419c34f8f8b148908ee1f6802b011210dc1d280f507ee00ec1bd83af0c7a17cc2e7823b01ce0fd42dc84370046039c0dd8c290d1626142e784c901ea2a6c5128aef0a1a23922dcc03b00560ebc07a8089086e0fdc31e85f30b9e08ec07383f506f6008c0dd8c290d16261411f801f21761b6c6c78a1703ee094c44884c9074a0dec1f58a770d3e178437881f5078216f46a38f110ea50fd682d89e511d214341fa423b8056022421b83a507ee18f41d7801f0476) (ReplayFast.packedGroup 6 0x1ac002832305aa039c7d586bb01e206cc07b818b1306175c0f791cf1275062e015860f1f560b54191803b1b4612f4373823481ef00ec042818b05e200147d581a52122400c40180f7104e0bcc3a4833514822cbc4b58b33052e09220c5c0f500d7001403582830316001419186bb057901ae0028fab03660b1c01540539dfa11c2015c06b00a61aac01582d51f5603c40d981c31dc21b5449c83b10f9d07be0f7829b00bd070e029802b00d63eac0d2900301ea02143d0406b80a61aac03586d105ae107c0d981c3038200ac35d893905a624ec2c342d380d6014c01582d3083d0af60f8833680d7014c15e802b05aa00ec492806b06490af6029802b0d760c1415e833780560b546ee831a860b014c18288650056438c0d98faa860b136c029802b05aa0c142e785a10daa00444228f5f10c90c1619b8053005603bc01d82d50d56400c2ed830503010cde029802b0d760b5435586cd2006197218cc4ef15150bde0ee81e103d50b6e1b28ad2858708a427a428b95da142458b40f794ea29a41618a6c810b0214848800481d7008473280c90a05034e46188b2810b02148018004810b034c2e082f1000a021402986bb0da2107c16a8757019607040d980210d5624ea042c00501a6014c16d80eb01de03d440586bb0c1e0b5435580f701c6021405e907505160f242388fab1dfa199c0f88ae5062d0a2e010870503ba0c62042c0e301ee03d435d82d500760a2c1e48b451f5602140f8829b933a0c5a145c2d50b7d03ae02980d3000a0b6c07586bb0c1e0b5401d86e7097a0bdc6d18235a2c2394447140eb800a1aec06982db0c1e0b5402986bd0d5603ac07380df05ee16fc2eb82351bc6198c19b42358412473a075c0d305b6183c178800500a608d42eb82d500761aac8e090b7051603ac14d8fb7007203ea19bcefd215d0c66333821285b7001416a805305b6038c2df830b874a2192182c6bb21d221942eb88150cba3c7c01142db800a0bc414181a501a6062c2eb8e9f05b646e2178c283000a014c169c2bd038206cc36682d50d561aec49c831b0b06044c38242bd83e20a0a14cc8090a8d086e010843b0fed036e88080a081a7001416a80d3043600140698fab0366038c35d82d50d56219446283511335034e00282d500a61aac06d86b903ca0dac366857d01a62d3c2df40db9d3e036c15e40eba0aa161c50c40db800a0b5435580db0da2356c35d893a81b7001407582990c660b5401d86ab0d760c9484980db133a24f40ee8021000e24ea14cce9f05320af66a191b6853700540898bd71d560df214cc6cd000a0b5435580eb050606cc06d8a3c85073eac00242358506001210dc36b0d9a15f442241bb8756161a0d5c80b0bb5062e01d8325212601ae0f0837c80a70c8c002c0050b9600ec015806b00a60ce44f49067000a17040dd4053831600ec035837b000a00ac0d5861100a506ae10d800503161b9c01d806b06f600ac19c8a4f167625e4029915b0c1e26640d58b4715ae1e0c37e8b4d1cee106450f8b1480a7014c6d1421b800a062c3138988831700ec015833900d6062c4c489e9000a086c14c821514de266210dc03b00560ce40c5898914f1062e0158339007601ac19b818b13d223a48b282d88317086c002818b14de085401d806b14ca28fc11a8a0c843700ac19c806b043600140c58a6f042a00ec53c8299949e286c11ac77f1b31086e015833900760cdc10d8511053645b210dc21b18f21e54452421b990e279a0efc5d71169073e7dd8bda831700142eb818a837740cc7fd418b800a1814035818b038d01ae00285d700560ce40358379007626240e78ad10376001415b908f0d561b4479e80f50f19073e03581bb000a184415b826300720de40c581df22aa021c310821a80d70ebc0c5802b066e00ec0e7823505ae01ac15e848f092a006c14c90b6858f136c8a091808537175c0024235839e001435586511829073e0c5803b00560cdc16b80050bae172c0e781df22aa08d485a89a3224a3b5c27d87d5046d08d68aa82d7238242dc15e8d5f087e287a0efc02b00760cdc0c041cf8c0a0b5c0e780e301ee35744b18233084e0eb48c041cf863247048888c0f084d062e2e0800580560ce40c58989169200ec0158339031626240e789e9000a077c75e8a4f168e0c1450d8b4105a615cc30a834f041a3b7a0e7c23500560ce40c58989168e286c0ef8ebd168215cc358879712f2073c10a82f10bd108d601d818b131200ac19c8a7883bf16ec002418b800a17442dd85fd0aee181c02c400580560ce40c58989169200ec01583390316262416389e906f6077c75e8633000a0ff41748235047e06ec6908a79041a07ec1088d571a76336c14d80270c02013a11ac98904690b1e01d802b0672077c0c582c7039e08544c48ebd168e2d0459d8a1b0ae62a7435882f18fe21d2c2d241cf83760b5c01d8ed706c6026c15381cf04b6056c85142c793122d24163869f13122d1c5a0897914f2376c2ac42c394e20b0c4a1418b83be001401d802b06720c2c1f58385046a182c0dd80e3031508d65a489e9167608d44bc418b85e203dc27989631b2a08a40c5854487d70c2c01d802b0672200c1f581bb0c160e145278a79143638ac2fd87930e623fda1f5c02b0672200c185803b070a27a4649438583be27f2185c30b06f30b5c01d81bb0456)) (q (ReplayFast.packedGroup 6 0x79a2c1cf9904c50da634986651b410bc68d591ae84df160c69240d185e206fc2e88615056626a404080d122de10b41098581174e0da2068c9a901023c3435386bb03ba078413780d1047a2e9c16e8a191f2909be35386cd0aee09bc3f58994885b1aec31242f18c2a1bac1598f0d13522d540bd8a5b114e09bc17840d19e1a034411e43db8aee18e432343698c26015c01083cb0412150a17bc6b510e906d63538613215a05d42bb892f085a0bdc1b483db036a0b7c0d18307042642ac18e46598ae6381a32bcf9f08dd193e354864b8b0643f21edc369004206d41ed86468c93122c418463d874a06d231ccb2103d518c67cf8b4483ff281c0ff458389b6402c87d40898112132214cc2dd056e18441808bc9045601dc2c1829886cb0b745b58bc906ee160c1b282b52291160e2c1813b12c63d5c03e90988c4f17042eb8931038f18140e3462585c22f8a196c2dd06e20cb20d0c605014220247e681a089eb03cc27a43c7800a0f1c86f85b901f110b6304809d085a12b475243c782ea0f1c179462183fa0c6a2dcc2e1019216e230cceeb122d180e16e8b6a8c03160c88845fd95ae0f0c57f45f3869e29622f8c80d164a40e455245bf9ed200822dec69f0b7a3e2c4b745bd8d3e16447c589ce8b7307943de45a5807e07322c0c2df1f4915be16e83868ad3198423741cf8d9a073a2acc2270add14d640590fc8a2b1b348a2450f8d2e0042283c697127113d68cb8e3889e73e0c7ae44ef80fe2632272c07f1315126e09d836288fb126c349847c836706cc81544df8c1210b4244846a86d70dac18044d39f5e2ed47db449b8866226223ec6cd08663c945df813f20fd0cf619e8454886308ac21886cd19da2dac1b0864f1f79119e21986091dea119c237807b0142202487844678c12195c8788f9e88af3d9c70b44518dd636ac27d43bf886642047f7869301ad0cee1158b6b222a30e422a43218456366c3188ed6857b2404479862b02f61e72141c7d51d1909ce5b588fd10a5073e2be89bc82a73cec0a941ab8d3a2ec20a9c00513be3fea076c605050a0a62043c56b08f901760d5833700ba0c8458c80870a2a14444728a9b066e09dc20482bc810f0cdc0028acd1399017674f81ab00ba021c56085110b8a2a02043c05d0b8a021c02e815303563a7c1908005066e1a7407681cf164e2a5c14183bf20222c8c22b8d3c81db25f413985151181021e02e85c503563a7c02e80870642001419b80ed0676073e28881ce867725a454b81a71ded03b644f89c6810f00144be82730a2a1714460405d88a2054c19083370d7a126c2ed805d067603b423382b3067636d40bb808688cf4294233449b89a63a7c24d8511064243e447581a712a1134e19080050d3a27444518f8a893706ac6a18b1e88fb069c485445183563a7c00282730a2a350c47342739e76271a0e7d0a91c26073c13942bd983609ca0a9c45103563a7c0a9847d0a2a14442eb82bd034e1704475447d902e25a20a9c005138e14440a94451a14a27c215ec32103560af444485c121f90c8619081ab066e46d422844678566084c6d6825b16f242241ac8fe488a3114419083371cda2bba228c321000a0cdc4e643218356114419086bd11de171436089b288a306ac74084510b8a453c4684451869e282c86b8a8c864300140d5832086a717141a94321938e26e43f289ac835705e422881ab06520c8423383c78d76219486f83c701f2006c06480eb1d5611b62a6918488cf11440d58321066e2452228c1ab064203f20d5c33713fa06ac0bc8005066e114479d89b1113a143c78b44519e76001445089b922ae26b221fc01d233d079e2c081e68863160c218443d89be45021c6c6cf0d9a383c01186d104fe0df41c686910a021a1c5fd8380886f1b347bb43d380320f4a214c0050f81058e0b1847c87d7009438a43af8576283a1d0c3f323210e1601c8f3081af2f0c54c80d686f3182c4299099190601f41b58455222a1a544b1813b17910dae7f78ced091e0aa21b2c60b04562e0431791c4858f182c16343518dd233821a7c3c3077e2a3219cc6e918290ac61588455073d0cde2dd80050d3a3cec71588110e4904ce67a8132866b07d42858e96864b0b74778432389b60f3461183dd079a439a182c8951ee1079e16f81e684e7136c35d811104e50bce86f84db11b6308c07c42f186e23baa16ac16d11690b4e159816d1e89001e1598006858f320c21e88ff0552089412e40bb8176098a15ec2bd0a22382449642bd9c1224ca14dc17b10110a0e54b849b158109261158602846b3cfc41241c192b200f484c41b38a0e21aa0d5c3f3195506a61148602831b0ea404240f79f32070a071c3a118160632042cdeb128101ae3088ff480771a4c213402b896e36f2002c00500560b54355803b0d6e0c8c0f283170f7a3c7c5a781130b7d00ae042833900561f3c35986ab000a0b5477086d5127500ae04286b30d5601ac36882d7005624ec6ad402b8506001416a802b010a1acc19c82bc8057021419c802b09b6038c8a085be810b00ac04286ab01ee1b4416b80052122400c7d581b3038224e40d58ecf12c606a459d41ab81ee00147d581c103661aac16b86d112720c8c35d9003212200ac17888d90b0e3f5c4cd90790dbe183c0d581f116b106ae0d591c08387093c237418b8c3a381a07bc03b0d56) (q (ReplayFast.packedGroup 6 0x339c0548117182e306465b8213004a232402185990e161c5c08c82051c16324435d814b1b3a10a211bc117014600dc0c9ccb7080a34c2006cce70152045c051844f001a0ff42008cb70412017c1078d130032349c12380731ec21c7469a86fb04da3972006cce707d6003465b844f005a045c112906d0f4a1c2c2a987170fc6052c780400d87d632dc6938ce709a2113c38c87a30f660bf403982fb047e090c6898d351a46064c86d8287046e34b42ee800c87d7339c1f58019006a344c2278411041e349c039871f0cb60bec7b08d3487d7045c0518ef2844b11ec23c8d35191234ca10ec00501f9073600280fe82cb059408c41b5a1c2147429984211a590406002810082cb045c4ff82dd0ff5028e26280b9196e028c0da81cd1a56059404e809b1e42349c05c8cb71a6208940608d2f1eb6379c3848713047e091c12187370cb6344c691878916c634d42ee85f721ca34b20e6c165013a026c7908d27017232dc112821d039a379a1a5c4771a59087605180b9196e06d6280811882cb0274051809b1e42349c05c8cb7044a030469784470896113c6968d2b074e3c1c7ba85dd02ca34d423d826d0c8206d47ad87090e72188a0dac0b9196e305c08b81190082134c064896282cb111c05180c11a5e112c696844f1a560e9c0da8d0b1e0e177404e809b1e42349c05c8cb702ca17bc691826704860d2c10e8e7d07d5134e02080c90d810d2e60b8c19068a0d2c6948dd31c9d028e0608d2f1a66028c2aa8d30839b08fc12382431a26348c02181cc82cb111c2278165074e34aa0e6c599039913463868f9a8147028c262c0b319cd028e0608d2f1a6611e411280a3013a026c05c8f21196e349c012804f0f4a1c4c227865b1a5612a445f8d34827b111c225813c844b03046978d31080a02e465b413d9ba234b2098cde700e608fc1218d1321b6348a086c08319ca04f421986cf0c2e3c946ca85250d261a543408689044a04c44cd810c894f422c04a878488fb04fc894413d827a13ac75c443788fa04da1e8c2011e321e1431c83a708563d5c68a908f14d60fc20c5c57303150f2e20287a4863b132c18e424d8c2a1a3c36686870d1a1a4436785bb0b9606fc319824d0772008c8388263041e083404843b9800e3c7a098c785026214da100c2010772172c353879f0c4a301a1dcc2010d4e1e7c36680830c2a373c2c78ecb044a2e22100c3b902d6020c30a820108de3c641e580d90de23454847848b07e108061dc83d1086e3454847827b040110de06c86f087a30f2c2bc9084877300141dc801d00320f2c51583b318ad0ee600283b90106185435383d1095a373c75689be87a306fc1e8801b010618541dc8669161a189450b85bb204204ec21f89a287a3020c30a846f07720f442158f1907ae134a1e8c1730c2a1a9c4308bf70ac6292437890568773172c312886f07a21a9c2e780050dda2f346d4911d1b562b3c5a587bb0772007462b43d18f0a03043c28a2b07a213420e7c52b039d0f6e21e835f0a1e40a21e3c4190e990dbe2d787750eee0a543c98bb70fd90af6111825e8437185c25584e51ea905060a0821a84f31a8c70386771c61093635385430dae1a6210bc9e903b7054c83341b58a6639020d0c3a3089a319c4d780708337076c0cd8ed6829f005c7c240db860e036a0a3c02109961ee2068c05d028e3a840bc814706ea0ca402e8175078e053c0d085770c0e17442dd80d1238a06d464c83da8343051c1ba817b01420fe419486eb028e0dd40a7817b01420cfc26285da829f051c1ba8329029e0af40bd9188829f01740a383750dd605ec0d0414786521bac0a3839f09160c1a0a3c6bb06520cfc3758b5502f6017431381470d2e1a1434a82df086e181c84482ad1402129c811862f0bb5051e19486eb16aa189c35d833f02f6017418b81e503c209340a390230bb50176194827900ba05d435d8a1f1f29017602e8c31065a24c47098279046205c405084930bea0fbc2ed405d85ba24c413c83291c260dc42fc908906de053c02e8217084e07c4839414f86e20b744988e13029e085e10b84f102fd053e196800504f23f9409685f5193e1794390814e86df09e41948e13126230c411890270d3a109c1b7809508de02cc323469d8912085c323c6091d4917e616e837109e23c020a7c14f12410dbe34986890a6e3e5213cc69d1fca0b7432386eb1e3630c44988bc50bf20ca41188371065a0d1436685dd06de05b474e884503660be46be91191af609e46b2436f86520dba34ec2dd06520dc45eb86470db230c42fc82dd1fca28647c9464786520dc41cf836f83ee3c5213cc27909021b2c1b744e182e2028212cc5bb1e1a26a415981bf05a6096219dc69d0bf628245e341cf8aee1fac35383bf04562e0484084e12076408481f8bc906760c846d281ce8493170c4f541c18c2a15dc295822b0c8e092483e81c08e0b136c3598865079a3d92381ce290d5a2a7a378c1c9036e00820d9c1b30f911b0654181148d7f09a47a1456f8da215ba35ccccd19a6148c65a41cd832600140e646b187920f6449546758ada369c7f387cc8cdb1a141b146458c3a191227fc1a709fd19961bd802289ff00144c344fd89fe13f46f5465f8cbe1ec4210465f88ee11242d1465d8b7627aa31dc217030918e600a91588913122431d4625856606fc84741e7844e) (ReplayFast.packedGroup 6 0x34d46968131044a349a077cd31006e00048098d2f016232dc056840509e603ba058c40b1bfd00ae01b800d0aa6000405180c50192032c6828d0b02be047467390a3202634bc01581090e6a196c05880ef806e404c69780a3214634c40068553015a1014077402b80020ff42058cb7015a00aa08ec0c91a0a032c68583a5000204741fe840b225632da08ec0c91a0a032c685815f019e03340628d310002305c60c81091bfa1c3c6ff8cb71eb6101408ccd2f090a37e2026c037001a154c0008119191e3e0c2d14037806e0132077c44708c20d2c2514037806e32dc01280ef1a56052c006800102ae342c580811d1a5e04d409e814c826b064c697411d814a01142a985611b7e34cc696816304ca12145c4403781de34ac00680a302de00da077c00d01de02a40528d2f196e00cc0b7834881df34c41db814b01de34140ab8135023a32da09ac02d001a0004201814d0472111c6968b011ba10476432811c81df00b40a5800101de1c6c0388447089a34b46e8851d02ae342c0af813481df00046fe87ab01dd05367ad80a5105900c62808d32801b00342068030828732dc0008050809b0574673400d801a34ac20480308057111c2308d2d08ee1fca006cd2f001a34cc23c8d310aaa0004051802b1a0a01340b38d0b02ae438428e817f0a8204943e88cb70e1a323a026cd2f0056341401880010f5637f43878c8f082232da015c02b0146046c08e817f009a32da006cd2f00021404682800d024a3f040a5815d02ae339c68587e314c21eaa006c5011a0a34bc0008cb7191e1c243968737036a003208ec0c9006604740e641198146111c22790a319cd0136000814b02ba1d646734031805600c4698800510d222d4718897f05922494470403180620134695800101462fbc37086e51bb234bc6ff8cb7191e1c2439685011a0a1eac0c180ef82ae342a018c6bd17de1acc36d86e10dca02c46998d31009a028c60b8c19006215546978089007205740f94031800234c40268d2b080622dc28d811b0f8a34148868030817b001482e404d809a00ac02087990b2601043cc83a507c2184c60b8c19112a16c445f80591a6a1acc69885cb066a3af2026c02b00821e641d283e1004237fc31e88bf1a6a344c6988187074a111c2c48cb7004e01342e585bb0cba441c6078d331a5e36442aa83ca809b32dc68984470002349c73587450e26339c32d84650f1234ba015c00109da00ac6978d3121f202f46828119028632dc0568165116e03bc074899f120e14643e285ff0e5a1c3c3d58f5b009a38840a6416582ca0e9427c802b1a5e050c65b80ad1a6243e405e8d05023200040518c1718321554699849113d638040be8d0b0f5637f43878f5b009a339c689815d09fa43440bf417d8082055c0658ca1020505960a18cb7005634bc05e8d05000234ac60d8c8f0e1200c63968030828743e46ff4119880a02c205ed0f91a6200ac69780a3017a10147748cb6817b34c40158d2f21f200042808d330aaa046c45b40b19bfe32da018c7ab21c2342a015c865082600ac60b8c19016100ae051848510ca0f3c7978dc4801b1eac68540018146306408b800d1a5e02f465b8d3102320814000802b030a38ec45a84850ee244f479b402b800a30640068d2f017a32dc08c82050002028c08b80c90286305c6e78165029600ac58085611a661594685803119ce00940528faf176a34ac0d08d2d08b636f20b2c5650ac2219426d8463090a354489b9064828705f409590f28057450c0ab8f150285000605e8cb702320814064800d1a5e028c00084b102ca00ac0ab8443028500ae1388d27017a32dc08c800d1a5e000425880a302ca312c69182670ac234cc2a982050062339c0528045022e305c60c8d0b1602058c6968635005505960068d2f0002158469984b70aa609c469380bd196e046410280c90062339c0528045022e34a4865890904d60592000cc19182e028c08b800d1a5e00c467380bd196e04641388d2707d60814064817f030a052c0ab83831a160c3c69489d70002121469184cf1e16202c69a8c5f0ec2344a187c0bd196e028c08b811902fe055c685814b030a081435d80c90062339c01280a5001a34bc60b8c1906ea0c3c6e98ed11bd234b46e08d33074206846958463176a26ec2cd884a87d70ff4052863f098612cc0c283830dd21b7c1cf864d1896318a138c00d1a5e305c60c8661001a34bc05183eb096e12c41f88835001a34bc2b08d330aa602f465b8119040a03240188ce7014a011408b8d2921962424138816582ca14e46e88d0b02c634b21f5c0bd196e046410280c90062339c052800d1a5e045c051817f10a2052c0ab8d2913ae342c24283f1099e348c405874f18be344a05ec00d1a5e045c20b80bc846f0a1c69140b18fae1322018c15d001a34bc08b80a3006232dc0bf8119214a12dc1c94031822e1cf401880b1000a3932006c00d022e08dc208873c872700e40ae88290256382a11bc00d1d8600e40ae90a50726045c05182371052377c228817e872700340518c171832045c852815d08d2372a11bc119196d003611b800d1a56045c0518119006e32da11bc1171d3208dc0068d2b022e028c60b8c19074a010421686bb00420c7413f8393000a450c6488ca7103908de0068d2b022e028c01b823685f702a47998070846f00346958237000a))))) (q (q (q (ReplayFast.packedGroup 6 0x151c87a854481771cf405d805e843b119c37640eb8d9a211400e90df12c5007626d80e109f60056204821d09ce0b8400e801500361aec00280fd0d5203ac17984910b720ca48c18df6843b0cbc216801d002a006c35d80eb092220ba0f9c559026d07be46d80fd13d6136c7a741cd8afa16b46e884268393006c00a8e1d16f906d6002834280d7069403541a98b9a21940b48704815302a463841a1890a38d20cfc57d0c0100de060803683270cbc2c0417f86562ac20bec3ad09162d2c3ad4035806a07ba0b4c3d50645059e0c488bc82cb182c0d44163a0d20a2a0afc8651169056e1fe88d4829b1b54325414182822a6a0a1c027226a1afa0a0c5cf0d462aa42dd88230e0504f626d90df02ea382c281413585560af2098c2b31fca0dc41949089073e36b4375815901662ac40bf40ed81da070208cc4dd0a7a117c86240d7826224d2040c897166d01d67a38fa2809b15e42a1403d800a020401e804d0072198c5a2404d81021b9c01e8e17009a10dc307811920ed00f6026803d079213741eb83cf08ae04d41ec90210d9e459c04086e7007a0f2426e83d7079e115c002804d086e0edc37080750a6a0bca03ac989029900f6040814100ea08cc09e803d2236035c82886511eb10506040860f0282050c040804d0b961b8400283b70db21b3c2e085d707ca0eac0a68b97131105362de8b3a828700f4331846e8283001402680810b961b844c783b7085e04640a8801721ba384416e89890b820fd209ec60f086601d423782311f3d04d600d85d28233020437486d9009a05442718433085e43748108c1f0d76268a05ac6a71fd502062e5808100ea02d2081c6df0d0a0d7203ac60f08662a2484d8525028218b44048f9f00e902d60408103016a262408c40b58b82183c0268135016a12bc26086670ca6110c1478f9e816b183c23780b51d4904d609f866d17d504662e08103009a183c08c846f016a3a947778683113102d605a8b0e826313fc50841198206046208ec43d231d046625e84970baa1b3c3078de3193e175c08c8a3b165223bc2ab41198d9e44ea081c60f01021b3c6f181510a6619b44bb40818d9e183c0408433009a040c36f842b0d0a38441168f9f0c1e2a3c15741038d9e14cc36f86ab02a1020630786cf0dbe183c040846f08e217046e240818d0614f41ac8899010212f426081831d7e05fa040c6831132013430780b31d490136307810302320adc026826304ba01ec111883b1f3e19aa026c04d0c1e1b3c08c86df1d461fbc1df913b020631f40d280810446095432b4081856e1a14307825f06ba01ec3fe866b097a12e425784430101046636c804d0dce046403d80830dd2060a084d18b11b50206887898916762bfc15c8aa8809b040c30786cf0a6610ac026810901021b7a084c685056e0d7c1b18c4b00f613040844081856e0134217860f1eae098c77380811209013608e8433020614bc217842b0a66183c00d801505ca41441b18c4b171a088c03d82630c6201343738130809b00543678ea30bae0132098c2e5002a006c82886cf0db21ba4884818101ba2a0c35d8595010a0fcc403411d820610bc2158533171a423c7638e15007e088c0108f9f01c2175c1e8410382063f2c29b868309d2046404085be8233183c367846f0ad20af47cf41098c1e097c1318b45044e38b2081c3bf000a0542080c223043503ee3178d9a81df1a9c57140ed8aee42040db81c9209a10ec01040cf84460dcc1b040cb825a317205ec0390196056c07c40b1815630d4013875c814b258c07640a380fa097a026d1cd1d75011e1ac8eea806f158424340318a3a1112015c16905a100362e08c0e800300dc0158d2b008e34140008d2f10ca3dac65b804d08f200c2000c02b000221940238d05019200ac6958d31006e3dac65b8403014500060238d05005634ac6988037001a154c000870f0bfe10344328f6b196e100c28d802b1a5634c401b80471a0a21947b58cb70806001407e81112151011e0158d2b0002011c0658d0b014a02c465b80290fc2050a058c0470056033c27d80bc814b033c066801d005634ac6988c1718320ff41ff8118808f00ac6958d31006e011c2018101196d011e0238d0b1a6200dc006855300021eac39a8dfd0cf61c3c28c84ed0162028e0158d2b006e003400080a31832323c7ad8d2f19ce159473390a322a2417a023c047005634ac01b80fb1a66059c87087fb183603bc0928cb7014a34bc23c804c814b00dc3fd802b21c2306c0778125196e00340bc83450a3a154c00080a3182e306424285650142099408181f31b9e339c0308f5b014a1c243a1829f1a5a12041d6845b1b5e34d2081c265001a154c0008039007e339c68980611eb60294384829f1cfa120461e82371a6904060198865020103ee01580371e9214c408190a71a5a13ec28e80ef005634ac00685530ac20494697865f196d03be07e80fb007e107a058c0b1196d02f601b80b1824a0872015c02b016232da015c0ef19ce00ac1d28041006e000460b8c19021234bc6e286b7017a13e408e84471df208d411f84290ede37dc0cf8020823b101c6e284850082028c75785b5099904260778ce700560e940208037001a0424223844b1a5a122c4d38dd108121be405e87d50aea15ea084c0011a6210147ad87130cb61c2c38b80a5001a154c251847b08ee) (ReplayFast.packedGroup 6 0x19aa05cc01b0bae17040e340338036175c2ea86e90065017e2ea805e80f7175c10481fd116a1cf43be405f8bae1ba400d81750067045c05a8c148037045c2ea8033012217042eb85cb0036237402f817500f602d635488b518d901ee2e585d722da237404882c11ba61f5c307861100f60714109407b8506057c64d405f85821ba40a780fd217e3bac89d80350b49006e2eb805f0036237202fc6a901fa05d416a8c6c803702442e5805f1ba618442d2801b032e06544228c5e80bf02440f682c104260c3418980910b82175c2e583831c3e017c07e814b02ea0b5467c8d191a9e1d846be405f83ba024426d8699037613ea019c1170bae00cc05c805e80eb1aa487c805910ca437c03d861520020f342e580750d9a15dc05a904d019a037456c857b026502d630a86f10586008203ac07b0b9621941e6805921f2003c26d89891fb602d40758dff040a140c03a86b719ea08ec24982e31d7a27a45548cdb1b1210146c540eb801e01ec800886521f23f6c40a80f5225902d603d800f2002219487c8fdb102a03d42b18f0e80f7219402c86a901de425403d8f9721424234075407b80b203bc84a807b1c1e03bc21e8059212a437c432800f09b61aa436680f30d6e15f48b980b5112a2df48d382e681e743e42ed407b81de185c02c90f9001e03cc03d81130a9a028408c91170a521a24889800503dd046600790f900b203bc84a80f30226429c86f843d22120f6c8b6854d00f6219423280f50c2e26244f485db023215fc0da87411aca33242028d6282331adc86f84db0d52225484f916302c9044e87c84db07263d4c28140f3801e03d407786170d5211bc2af80f281eb1b4433240f381de185c2378865001e136c876904101921b54077861721f2136c354811d0bb61adc6f5816881df43e485c40eb801e1aa45c2894b0cc901d6658850280b3044426d815701e603a487c800f0d52038407a8dff09f603ac0be80750a2a258c02c80ef07360462077c00f02fa1aa487c80e902ae044407a811309b603cc6ff84fb01d601d428a80e112c6016435b80ef1e8e447c1634119a1f2044407585db001e05f435490f901d2055c08880f509b603cc6ff84fb01d601d428a80e112c60164800825881df003c26d86a90d6e45cc05a82e680b31bb4580805901de0cdc10b40ef86f606d45f088a11b6e229202cc1b50c1627a407788a1115e22a41b781cd00b101d60be90f901d237fc088800f00ea06d44c488f101df0dec622407582fa03ac26d84fb21f2044c07a8111001e1aa403a8f47079a3d4a03ac00f02fa136c27d811301ea038407990f90d5200840778e37194e3ea4786807481df044c87c811901de04e48c34119801e081426d815701e6038401084fb031a275477a811901060aa400b418d89b603cc070800f004213ec87c8113033a371c3af818c833b03ac26d80f301c2003c010817109f643e40898de51bb206363c287d522620e6c169417d81c2055c079830b002103ae26d84fb21f203a40ab80f31bfe044c0708111001e1aa42e580eb21a62e140da817d13122aa40c683a5002106361bd89e91aca332420287d71ac505f61d28fa3004208744378e010169059600784db0d521adc71282e7032a4652094c08301123c62089c0e921f2003c26d86cf0d0e1b3470780231cc23a643a08503071a1ff47724111a1f2003c26d86a90dee0444368869106f605f4011411190ca03a400784db0d660e9407080f502ae03cc87c86a90042004471b8ca71a2a01d42db81a881ef030c2648617011102d66f5858502c9021686790f91e1e42e201ac61105760bc200bcf4b04c5005600f860b0b0a08a41124011804240847e7400f801e00540088865008600140d884f50461004600a800f016a004400b8035010a176c075c6e921a502161948c97012100d600782070d52136c35d80eb045a02d40078017002a00d40c68deb007e38e201ac6d1006a024200bc00f037a003c00b81e50109005e00b822d22cd0216103842c802f003c10482070121005605a822d035a124400a90fd07ee005c36b86cf0aa22d2c8c390ef01ed005e26d86a90846320200ac1ad0922003c05a822d01d61aec26d86a910160fcc1f68085071a26fc8528ea6801f219487c800f002a02d43ea90fa801f0054088822d0d76202c30b886507b2003c0948620802b43e400b80b5002a185c26d822d0dae1aa461d9186802f02d400a80110c22176a00ac015002e006407580b50072285c7f1858704c6044c2d5820d1a2d005608980bb10ca003e05a822d09b63b541d2853f092227ac1f180150d9e0e344df800f04ba0a1407b8550802b136c3548845070e436400a4113816a08b407586bb09b61aa40898865008202ec0ce83a907c600846538d15000a08c20cec6cf1c1e024476e802282d3329c13040b58ba2437c11684db049a02d44228579087e439a008c0eb10ca00441eb83cd07aa05a436a86cf0b4216dc40a80230612395a0b4c01110ca02f611684db016a05a2008c22d0d76136c35480110222255c199831b0daa392487d401189b6004443280eb000a08c405e86cf033a020c7078bc0833b102485c40bd866208b435d86a910ca0ea442284db0022001411880e10dee168401086db032e329c0ce831d04ba098413f80bd103908c600a80f881d703ac116c2df05c2437c1858020844b)) (q (ReplayFast.packedGroup 6 0x1aac15682b3015a036c63680fd205a1a9c35488cb0066223206dc6a50d4e059415681f7041a080c06d85da815b1a9c0b286a50bb60a44101820d03ee083c15682b3015a036e1f780da815b1a9c3528b410bb61aa435588f117f200045b6818901fa40b405689cb15da058c08940ad8d561a9444b86a901fa40b401380ad034e25744b38112815b1aa435586a5136e23c41fe869b01fa40b44e38be9224e142405683bb17761364072417d856a0a9c8124179966a187459c4169965616345964165841e08345b686670bae31a4099815f880a31b20a7ca07062e26220a0c21718c104ce0b28a9f000a26940a08005134a1a8c0a78aa302f205a409985e10baa1914553414f82f2057c54d814f14a605f40c682dd032a328c139419582be44fc54d418d800a26946f98a2682fb27cc002897f134905e60af8a9b02f2021c4a84179800a26920b4c005134a05a40bc89fb12a105e62c48617150242e4546834f11ed05a60af8a9a82cb170c099415f8b9e04ca0a7c6f7026504e603b807d0c060b742218bc9222a04ec4b14133955242a40868aa880f701ec2be91148263085432c40a7814e091c14e40f78a1603da079c82301e5014e1d48052807b00f480e815082331a5c4d141139c6219e45dd404d879a0132088c369036e079a086cdb901e70cdc0798865076e38a4339866f000a38c473189cc81ef144457340f39c5219cc07980f70d8a171472388d281ef03dc3628e290d5a1af447785c5136503de71486ad0d8a05e48db83f311a503d6714867301e70014718872481db1a9c18240eb80263d32023c0471d6903960238a5081bb011c42e4013808e004a047c047011d03360238e70817313241ef85f1063235aa04dc1a71d1502560128cf0810b025458a80850bb22a42042c085162a02e474f4085800a270405c85cf160a0334371833f1dc2170c1088a0516121074165809b1a8a2b6c0428964819b173c5828005138202e458180cd0baa2c4c24f8865076e2f743ed855c819b173c58280b915b60f0427b85c30f7e394c58440b981722c1406685cf1629033605c8337160902e61fe85890172235c19385170a262b6c58a8b030dc6170c26d886521723b8482083c913d502e606680b91409033619780cd162a1a9458e86b51606109428286d504de2b6a066c50b15b6064c87d40b985f202e400289c10b86026c5848adb019a228c78840cd8fce1cbc74140b982a62c5204ac6bd000a025204dc005012a176404d80051381026e54883c111ed02564e08f3b162901b60368245048e30ba036cbf104862fd2030d0b105ea135202fc9ab11f601b44944047808e01844088e290d5a21dc2dd8095008e21cc40b805e812b211c02380611022025471486ad10ee1b14007885f0a16171442b409580c220440238fa11099019e0e081a505dd019607689ec80c706fc09840618dfe011e02f804700c63f42023c0471065017e0028848808f221402f8047000a215403385d500c20194423884911021a8c42c406780ce033403080b9012a026c5d580eb1041033604d809510ce374406e820116ce21ca04dc0b9012a0334079806300c2019404d8cdf0456383a04dc0cd0172026c1ac8ec7188e0394861409b8ab204ec05c8095019a1b4463e80f3040241ec07a809b013e386441c8d151d8e38b47b78281025233b41e940f5827602e404a80cd01e641ec07a8f5509de426470740f58276086c3688c7d01e61a945e6845901ee3b1c180835b22061b1c77e40f3840241ec515846f076e082c43e8c0310e503960308065066633a2066c6d1012a2fcc07a40958172018c0308065019a04fc23e8bfd19be089c111809513a603944378111027e2ff4031806500c2337c1138223012a001409f8bfd00c601940308cdf044e088c4e980e504963ebc2e480f281cb1954072843500410256352907b040210ac217865513060444079809501421acc7228efb0f1e0fcc0e440f3827e292429c8c5f0d2e098c41a835e819b033410080b901e6185c3678bf300ce01840328433021a11bc67582870b861222079c06700ca21cc5d1887c819b1b3c5f980b910da1fec440885b17fa018c03080cd093a10e42678ce28173056442080f30dc218448698e4b00c6019c43380b910bd03ce04180f301eb2204031806710da219c42d8b5f02221ea45b9885e81e7056443680f31102020c07a849d10b503d6352806300ca343412b8bf70d92343a079c4831bd103ae43380dd852a1f2c031806700ca14b45dc884e802b01dc03e808308fa04ec115885301f600544b181fe819b21f4033806116a21ea4369829500c601942f68769109d011e0758f2d019a019c03080650da21b3c4208047173203745d6404790823c9c36786d101063a44023823d0046027c22040eb80c2019406688411e521bba066c0050199037617f8e58819b092c7d340b997be2c2a03dc60b04560cf202fc6f7110900ce40b81ab076e219400286bd178e3a7c356835310d1006e08b801b0066017c70188db08a5017e2eb85d5016a017c2e5893105821ba41c1814b06a22f3403d83df116a35b464d831902a62a6a02fc6e9018212141584033822e006c368893102f605d42e582c10dd2175c2e080330c22053c3a085a5217d00ce7c780fc80370b0400d805f0066033425a84bd098e02e44798c4b075d033630286e90536) (ReplayFast.packedGroup 6 0x113c06d402d80e6004c5bd8081015a2dd404b86a90d5603f40168b8316da04cc33e86850d4a2dfc0dc85c50a0205d43ff831f0f59036e0ae8b52815f2db404b807101022d84134801316f602bc03986a70d521dcc252823f0f661ed40308b930df62d7415186bf07060be43d6402d829611e40ae8b53089e00b417d4097812e03160938b6c812f025c5b6820716ba004c5bd80ad16ea2ddc22483a30dba11ac03880af00e600cc35286a90d5603f4852814b04c62d4c1e2824712aa222c2938922812f405401980810426049c0628073026601c40098b7b0b8a19045c3863716ca40545ae8241006602041098b610f5a0be404b80e2818b40545ae8073026601c40098b7b0b8a19045c3863716ca02bc1c18097043102c601986d9207e0e7a056c073081204ca039c07101021a9c352869b07fa01cc5b080ad16ea02c45ae85db0b3e256c56f8b52816301cc80a40ad802601cc5bd83ff16fd01ce0098073015a322c64e40ad80e60ff435386a907be004c0408c2100e21a6c36e83a515be3aec82c8baf180a167c4ad407387fa01c404086a70d5210040398c1d07be2b7c83088bf088e2e545f68c2b04da19047694073880201cc10380da80e701c420283fd0d4e1a942ed8c090b3e101420083fd20361d4438b8c8d0d4e1aa41ef844700e62b7c5d94071802600cc62a8b69207a02c43848eb10102304c3528071018a312409388f101e62fd40c48c59015a05d43d682f903aa291c38088b081e700cc1038c48818b1aa435580fd0066049c624407181621c2c38b811700661a9c35486ab1f5e03f40a580c5173600943f18071189e111c4b940c5822e1aa435580bf82ba03f2058c0330d4e1aa4355906d189e02c44ee8f9b1eba2fd45cd8117189201847d780fd010625ca058c033080a3162040c013010207ec634408183f607c40198013020640f42d986a70d4a176c1fe80811b2e31245fc8c33017e02c463980978bba18ca040c69b01e61a9c35285db07fa2fe44ee87130cb6009c0198c4903ba078434086dd168203148e28081012e19046398493218d025e35386a50d522bec04b8b3681031a9c34086a50dba1aac11f81eb00ba03dc14b808081ef1a9c35286ab028229a204bce9b012e453425240dd8d4a1a9c59b86a90dba1aac746875518ca11cc16d40c58d4a053a05fc0270d4a1aac32089d904da1a9c3548e9b1b3e069c3898b3715d6196c45c8e93095102de0608c4a8027103400980bf00661a9c352869b0bb6167c0628b6916ba03745ba84850b5a16cc5c38b612036256c3a88b53145e02dc22e84cd16ee111c6298c4b16c903765ae8b7f00662da435386a90dba0f7c232844704c62d4c07b8073095a12fc38c8b930142406c1448b60818b02fc09980c51812100c06e8bfe818b031406ec04101c9031609980130d4e1a942ed859f0b5a16cc0af8403018a307480d8eb10e1203720afc48500661a6c62c8ca9184a059c4ad8751176628bc05b845d15be133464a8c8d088e314c6258c40820707ec5b64047824e0e12009c0bf0d4e1aa4206813300262d74604840300a22ffa009c103081a16cc2d68013008d03160198b690806313a009c13300661a9c354801316d2100c6278051874a1e3a009c1030266167c35386a90d36004c1fb878f00a2100c5b0895b16a5014634d8c1d12b62ea2009c033017e32e4099845d15be01440098c1d08062d82009c6dd0d02109c2cf86850d521aac0248189202e1d44758870901ba2dd45b88b770746004c062815f13120e24463415f8d4a1aa457f850d11e2076408f8b5681bb1a943548e6b0a2e0d32023c033020610342d685b30b3e1a6c5bf8c5918fe32a461280ab04d61edc4ad8b931d122ecc22e8c9508fe03740238ca50a022f2a07bc1330d5203dc8034141834e265a081c6a50d4e10342ed405180a22dd40178b5c817f081c05f40e58d4e1aa42038798817f02fc06dcc650d524182061c26918a2367a05fcb6d081a04cc2018c6c80a300a40138bfe806700cc1fc830700a102e635486ab01f9014601985c100a21a9c34286a50172083405f80c3045e24f40a040bf80661714099820f041a31a40af8b6c817302e402882a706fd02e6106803300a2318411f867f0db21a9436e80bf13d2040c12882531742058c0b280db041e07dc5b68bf90b3e1a9c35286a9000209d40c481d30b8a1d4405c8717088e0bf206dc03300a21a1419080e501b5059635386a51675058e35286a915fd03962e2803281b71a9c35486ab02660f0463283df0c72417434282a700a21b7455c8e0f038502fe63086a70d0a26245b581da80a319f4342805104fe09f47914051806602fc66e40338d0a059410681f70066014407280db02c62494861416382ca08340fb803300a203941bf86a500a200cc106816313d231820b1c16302ca08340fb803300a203943428b6b1ba9058e02886a502ca08340a7c6331d7a31ca072c6810cfa1a1435286dd04fe09ec5038281062e0d744f48ebd1909036e35286a702ca00cc07285da80a31a943538165040600cc10781f7041a176c06d805101cb05f46ea40518d4a1a9c2ed868500a224940568c6c80a31aa41fe86a702a62fe40008b6d01ea009c0c488110eee31b483489c300a23a0c0d740db8d0219f434286dd04fe053a056c6a90d4a06ca019c6a50d4e059410685db0d52))) (q (q (ReplayFast.packedGroup 6 0x3af20b4c0371105059e01b8a2082cb00dc5594163806e26aa0afc03714ad057601b8abe82b700dc53c4153806e2d220a7c03715ad053601b8a4e829300dc5944145806e2bfa0a1c0371459050601b893e824f00dc5254123806e278208fc0371205044601b8920821b00dc4944105806e23ea081c037168d040601b8a1a81ff00dc4bc40f7806e276a07ac3590ed903ce524808481cb05e40b440e389ba0212025c6d105ba012a01bc10d006d037614c836481b714ec042407f876a01fa066cf1d065e064c30c40c990123d8a062c13b0106185c7638017020102ee29b8084809320d42c14023877a04ca003c16d019a1b5c159825d1e6a098c03e86d50d9a008c05d80c9073e175c14287f9000e05243194023819a1b5c159825d1e6a098c03e908f047e103c0488311009209a436786cd07060e3c7a880230606110438386f3160e0312066c2090122032636786cd071e383c01140c588ea0332061c2dd0da2044439440bf817e05fc83140bf800a276a029c9db09da442c08940038006014a05cc003029902d6001856e8163000c21840af80060ce2056c0031bed02ae001894a8153000c79e40a780062f3204bc0030729025600190ac8127000c4cd40818006388a03fc003143101ce0018dc880e3000c777406f800624ea036c00310fd019600187d680c3000c1d440558006373a027c0030dbd012e0018698808f000c3498506808b0b740324037866e00da01cc5f3026500de0a982768067000c01f8428805b04e418040298a2604ca013c07f08dd00961e0802480270f04099400da19a000e00184111bfe000a004c3ff0265000e00185d70025000e00181330012003400980290ac2009a014c0330db21b74014400d800604cc004801300661b6436e800d005300b4335400d800604cc00484030d521a9435380550d5621a445a859112920034072812718c9002600480270ac2000c5b686a50d52049c45a400d80661b7401c8eec8013000c099801300661b6436e866b16f60ffc45f8b7480072dfc35386a900060144646400380663164009800d004e04cc2008c9d002600dc2808bcb0ca632a413684c1088e02ac014863f0d521aac64a83a3008a0e0c00189eb0096045c7d7400388fe009c24880130c7e167c2d98003184a178c0048c41189631fa022c0270266100464e8013006e194c6548c9508fe0e8c1db86dd08e202ac2808bcb04da00a4636820703f630246128189082a207c0ac8be4806f00dc013c013004e011c0228485009e19f435486ab0d06140c0918fae809f17041fd4047881a009a022c013004e011480680470972130c0608fc2808f1a9c35286a90266046c05a84bd07be31b42018c64808b19f43418503004e01145bf803316d2004c35286a90dba1aac06488c718be2d4c1318b5d048e259c0ad84c30265011608f8b6c804f01140138b7e808b009c64e8013004a00cc00986d90dba19ac0138401117e3232013c67d0d060414013801316f61b6401986dd0cd6175c099802d917e322a013c6d90ace009c5ab8b6d0246004c35286a903bd009e0098405004b175c0994013808a049c022802d00e601c404080130d4a1aa43558025184203f4013814b02ba30144ba8bae804f00cc81e86a70d521aac07e80610296057411f80ad175d009603981330b8a01c40138641008a00cc009802d207a01cc09980810d4a081c012804f0e121c4475886fb008e30ac60682690312050c17c81b507060e3c0538094808f00cc81e804f0e161c5c35486ab00da2fb40238093029603f2036c033207a013c38587170e123ac401986a50d521aac07e814b012e25d4037806d015218dc60040978d521aac07e815d0d4a2e440c4814305f206d41c78094808b009c0198013005a40f4039813300e2020435386a90d56084c2e28045012e1c2c38b80b90296317c0ae84d5174208fc7bd4097802602040388073005a009c01982130266171402286ab1f360e145d04045806640f402286a70db21aac34181171eba1c2438886fb012e0e0c1cf816d18d20004320826918e60a743ff80b1047e31bc29b84d508f205143c58bd8812f1c4437d81a5006640f404b86a70d4a1aac0008269053a02bc05f89970bbe264205fc6a70d4a0cec4fd8a68815f1a9c35286ab1682264c3bd8a66812f1c2475881a50d4e1a9435582930002025c5a081d7202e2f9c35781911b62272204bcd430d4e19f434286a50d361aac7178827206a0d9c16289cb062e3fcc50840958d521aac07e820502ba2e2c7478ba4808f1aa435580bf1729009e04a8033002600b481e8073026601c4040869b015e171404b8025009e3a6c388826b0df638bc15240258d56009401380471721025e35386a50d5608fc06180c5166e225c04b40c58d56276435388171671030e35286ab13b21a9c5f681a7166e350c59640af840e0252056c025189a3e6a04bc6a50d5627643538b37012e02b46cf80c30e12026c7588571202d02b60148590812f1a9c3528b370d56218c4ec40958d4a1aac4ec8033002600b481e8073026601c404086a7042606942e2800104d2025408b8f5d0e121c4475886fb054208fc04b8b37168203742b58187013630fa04bcbe703a203d471f818e812b1a9c35486ab007e03fc07e84d502ba08fc04a8ba0805b03140568b7500262dec35486ab01fa00b45c3847b015e) (ReplayFast.packedGroup 6 0x1a401b869f02a601b402480c900b204d40c383c68093005c0a981490092040c0a7841b00d200dc0a7869f0e9a01640c3404980da01ac305822b17920d8416482d706ce01ec02480f702b606947ef81ca80db01ac036822b0afa03ec88a807722c60262036c0cd025a005c03480370206016401ec14f028a061c0b14017812e00f405386ed002e04ec30b806b0da20e5c0b8806d03e63b1c84780c506b604a435b8092802f020c01e8005014e185c0678171073a05b41cb84a716b6005c1af84ab01120b943588bb480d71b4403580cd0142053c30b80a7007a1bb4002816d072e01b402c835f209e423a050c06b019a06340348037088e02040a980b7017e040c0bc80a10ed6106407181868103002c1b0835f042a08ac34b8103177a04d2035c0af020602fc040800b16d633b4164862b0c5a01ac02440bf80d200dc04b814f0c1606342b581490da2054c05b80bf10021f7c2c58c2d030e06945b783790dd902fe11580430c16190c87f861b0522028e051915c812f08ac30586d10106029c01e8ec70dda025c1b540af831a05240348037015e053c30b80a7007a1bb40a986450f7e01640a280bf1cf6063a057c069006e111c20d80a1001603bc0a4818d0ad6051426b800501ee2534613818f0b8e0c9408040a18bba00dc0c6856b02a602dc0bc85e680d316ec03485cb000a03dc2958103040202560c68179015e053a034c5cb00d21b4404a8f0f0ac61bb2034c069019a0254067817101ce028206bc5bb02f1034626b814480d3064429585cb0b3e05e4081857302ea080478689a90ba20854034817f0bd21fd40a787231e0902de0a9849d029102c60be8d72812b033404580f3010a1a4c1d98094815f17ac73f40958c2a004437880410a85022e06680da807b003404186e1001602dc05881f3007a037c0788f9f1ea900f600686e1001602c401e8083016e185c32b4087801a1b4430b80cd02de158c02a808519223c62032c09d0c9100660fc800501ee07e40188175000a006405780fc80bf3a0c080403192fe040200cc1f900320ca4080800503f225fc07b4019810e07e4375817500be022c5aa908902f6158404a8ea5091a024400c80d900ca034401840199d4a00641d3906a811700140fc80f703f2022c1b9846c80bf05ec0fc809103f2021c02f808b0a9a1152045cdf30299017e0ba80050dd62d54844808b012a017c48e8df30282050c0aa811e810f00140fc82b3057e060c106808702ea022c02fc10500be2e7c7c6408783f20acc043897f1be61a8c4138871058a16ec01b80d71fda384c0a04183855a060c1278bd480cb01947184087810e07e41608197033206540bc41998332066c1cc8d790ba2083c2cb8cd502be35c20cdc2bf0582184c0d0419986da01ca0cbc633032b1b34303806c810f07e41598005031a03dc01b808701fd060e2a6830682fb35dc2918d0e81c7038c09a417787aa28c2025c6bb009505ae06480ba82cb0324042416389ae19d2099c4a10265057e200813282bb100c09941518a1a04ca09fc49f026504f620281328273141409940858a72021209ac53d010904ae21c8084824710ec04241078a960212073c54f010903662a48084819b04fc04240cb89d20212064c4e30109030602082308167066405940478d1e011a00dc005003502de3088134816707740cd40af8d7604f2055c87b019638ba052c9fb006d024600280f68103002c677407f897600da032c2cd0596048a030c4990265012648780f680870b9424d40359c5e297a016ce2f02bd002e15b8035005a002c00386f4806b00b40058007006a020406081851e3e02a201ac6e707220612016c00b0c220d1c01a8377005a172c7cc81390106040c02c83ef006e05f48084035800e002c1bf8285040e3b32016c0ab000e184401a400b8b961844003802d0016010c1be876d014633da021c00b006e001c0168acf06fa1db44ce8cf71d9a06944e2810301b20292016c00b000e1844016803599ee060c8cc80b300920c040d281030b96271401b402d80160d9c0038611005a0a1462d81351d9a039c0ac81a506c60b2407b877902b500b601a800b000e1844016818f030a21bc05980490602184412f8355000e310c00285cb00b20244032804300fe3812021c6d102a21aec679804300c20f9a032c16502c625340ae402d800e195411d802d001600d4073816b0b9619540488065020601640578491107a02141f78037026605f41ef8d6b1ad2332c6b784050a3e106c7548164815f422c1104091a32600f43c240658016001c789865504760b740fe8924806b00d43688064806b00d40488064806b001c3b680348017001c00580ab0dce02063088fbe8017002c25a80b7006b0824766400b8c22024402a8611000e02ac3738fbe800f001c0ba80af0bae04ac41b40078dd218440058007009d002e2eb812b001602bc07e400b85761ba43089169001600d4335828d01020e0201ac6e922d21844083819480171844374916902ee3b8c15d8035095e002c33540358c2205dc498816d057600d40668fc30191064e1ef8d6c815f02bc0c941958772013a0c9c5cb0206258401b4109803e04220c8c5bb031900de01b8b3a817f00dc05f4053806e014a02fc03700bd063e01b88f081af00dc06b418d806e2d020c3c0370bf905fe01b85f082fb00dc18c4179806e)) (q (ReplayFast.packedGroup 6 0x2c6ba815d1ad6370c04e833f030900b619f8002805305440148ae6804b003c00185cf15ce2c6400980030b86449c58f400d801a0064577400d800a000c0068ae7067e0cc44dc897f140500761988002801b0054001801d14be154c34f80051372008473485d90b8604fc57a821f13de0a4414b81a512be3b9c10a818b15f208ac51b855b025e14fc0064021802a060200ec0030baa2bf200dc0130f8500662e78002802f176400140158dee000a008c06f015a3952005c5c30005001e2ea8003801e02446f9814d0d4617ec39780030016001c02f40038022056c0a28003167e03fa001c003029a00146f980f68023054c0a2800501ee23dc0a285cb004a00da006c0c9010a02ec51c875e800f384c1968007186201740bc8103042a018c03f4003800a005c0ad80030222003401b869f01550036048801109da172c00640118b9600440818031028a1a8c71588210da6054c41382c510021fa417c8e311db623dc17682cf0cee19cc0d2802f076e43dc0ad8169031a05e476485a70c3e0e8c075401185d2172c0e78045002d00360a2800501ee00340a9810302b60ba435183e9002e1bf416e80c3031a40bc10a880f06b900363518ded00cd002e008800b001a221a005c00f00220054016800b0c1a054c0a28b3f02b5004607f80110122054c2e580a480230044048887101fe006435d809105d21b4400781a7006e181c2bb80ec802303fc31f80910d46040c41382c51fda00dc06b86a310e238ac400901904f1003e008800f0033001400bc03101ed00462e785d910ca3c2426d800f0d6600447a7843d0bb20922008c5c309b603a42ec80050d660044084811b1ca900462ec85cf2171003e00885cf0022003c0d6849110ca0f542dd8dc2801f004443283d707aa063c00780190652006c0bb817f18d602f2007d0df003a005c008800501f2136c0078f870095003e00885cb001e001407b86a31be617ec0a081670d86049a00bc4db035a124400b84fb074a460a00bc64f0ba200460028011002e1b5477040178022219401080c109b6003c02080e1002e00d437b86bb006617641988f0907920474265814703ba432c4ce837d04fe19c201acfd912c604da010c957081202e200bc83f0023003c00b80110041006e194801a804304346f98140802f00b487c886509b6012c06085a921f9004605280f6801b00b4303800b8da2002c006807300210036006800b028a1a8400a815b0716054a006c5cb0059002e0168f871fc600b400681a5009a000c7c3854307ba40845e7800b0da200841af80e1002e04dc03991088043001407b86d1000600b400681a5009a3e1c2a183dd179e002c09d8017026e01cc08180212042172c35185bb031a05e405981310345003600286d1006a01cc0ab800c806b00b42e5801501ee056c0a986a3122217ec08082dd052e1ccc3958fd4805b001407b803713f6005200bc021046635742a2848f2265005600180fe80230244002898f0022000c03886ed0b9600dc7f880fe802300140a2805302da063a005c0cd0015003600680030da2013c09b839706be1a54032400d800604dc00684e080171b44027800b0022005434b835f06c60a145c440158ac60212008c10702c9002e368804f000604dc006800b0256022c09a84950075003670c836306c21a54821400b89c21bb4001813708a6032c09181348007002c0ba800d0276004407a8003020603743058c470f0e028a001c00d001605d400880f5019a04b403480370006311c76380750079000e006801106ae002c0ba80f502761b4435d80150c2e020c68a80031ead0056005817500ea01a401b800d019a04b401e4011801605d403a801116d60d7410a822300d200dc005800d019a0344081812d0d3e3f242b6869f17a210640a7824f0f09004600680cd01a201a401b8fff00d20b5c07b800d06b60b24066812d006e1a7c162801102060bac7e481a51a2a053a008c2c500160b5c07b82c9001a05d436880a91fa6182c00a9098801b002c3688069006e005c00683611ee60d7c10a822b044e03dc16482e5020615b400880591b761fc2008c617010601540b784731eaa40145da400d801600b4008856300190046005802d006a05d4008869706c6268c11380468023002c016803500d200dc0ba9129020615b400b801101be010c07b82150bd6016201ac17500fa00fc01a81731346124422140118da2002c054806902ea44a400b80370022012403589a305ae03dc1fb8095020501ae081856d05ba02d41b1818d042a01643f8818703c50126005817500e900b6005817500ea00b201ac2dd06aa311c12d402d80161b440348037005a185c041800500aa05bc7d7847308de0edc0208bb5083240840218bc9042a040c7d98b4c805b0d9c005817500d200dc34f8049006a002c0348175006e1a7c1e1802c809301a400b803700920b741b18bc9042a040c2b68fb300b10126005817502de01244d1868b05ca045428140599cea053a024c69700161b440348363015205cc62583ef07f2176a00bc165001605d40248173020e005c2218119026901261b0835f04461a5c5c481070109005e0058175002e44a47e3401780160014043400b80d200dc34f806b002e053c024800b0c52040c2b6806d08363fe4096810300b203447e4406d809201a401b80cd0101012600b814f0292) (q (ReplayFast.packedGroup 5 0x6a000c0150022000400b80130006003c009801902262bba001c0090006003c2b5801d000d005600b8013002a05440018019001a239200ac00f00320024577856b002a007604d8a02802b003c00c8aef0022000400b8007801e001c4af908f0072449a009c00f002e003400c88a1139a26e40a88013001e14844dc4001841a0002008c2070001003601b8000801300740004007801a2432001c013224d000600c8017002a027c00780010006001c02880210022002409e8cca802335b40af8cd0800f00f40fe80450099000600a809f0016001c00083b7003e18cc24484df0046004200fc015090a000400a802d009e015400780170032002c00380110012008c607801e8047005c007802d0002008c00c8039158d008e011806115cd007e1db846b20f6182402380311b1500060168015002e000400f8021092235bc2aa8024803f00540168001003e00862428010803f005400c8017001e18e40208497027a007c02b87a6803f122c248816b006a1ae2000c015005a010408b804f00aa003c04f80170032002c6b68d651d0e0f7c0f4800104ea012c36d801f02423344010848b004e1e62010c017001e00641ef801508ea001c2ce84651af600ac67c401f801e3424085818920c2346200ac017000e00540168f36802b004400b800b0042049400b800b000e003c01d802d007e3cdc36d8011003e10fc00a81fd00430084668815f1b8635b2010c009027a370c6654015802a005c026802f009201140198213005e008400b8007008600a403c80d2809b0c6c18a82dd0099010e0108017003200cc022802f0426334403c815f0325007e00b8007005a3cdc0088015001601640078053003e07a41028042803f007c1fd40538052009409f8139119d010e02180210296055c0008d651a2235f46848db304ea0584063847b0eca023c1a2813300a5010e021802e8093027400f800b07f5011e02380130091005600a8c5a80b3005431d400385ee000a02ac0150475014e00a82d8809f00548cc404d802a0df2025ce690005012600a9066808f005482d4045802a3042021c0151885010600a886e807f2fbc001403d8d6a000a01dc6b3000500de1a0800280670054861402f802a0612008c0030bb2000c2e180031aea00bc635800f181e00cc667815d1ad6370c24886b302d602c401a84e7021e0354008403580062fbc36d8f6d02b211bc86a40338006303c007802f17de175436d805b00ae173c01987a7011a35ac6bc8031084e258c087819e8067000c607802f013e0fec6e185cf1cd20ec46b586db106218cc6bc803181ca004c0fa402f800600540178ccf067e3c4a017c003002a) (ReplayFast.packedGroup 1 0x17000a006400580030002001a001c009001a004c0008b31142a000c4734007801e2bd2001c1510596)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31785 : (runProg 6 (evenMask 217) (s31785,get4 s31785 0) p31785).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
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
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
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
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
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
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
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
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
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
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4693 := (m.poolC true [50, 52] [2] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4725 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 27] [57] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6077 := (m.poolC false [5, 36] [57] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6457 := (m.poolC false [20, 30] [57] 0 0 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6581 := (m.poolC false [30, 39] [57] 0 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h61 h63 h64 h69 h74 h79 h80 h84 h94 h99 h107 h108 h110 h116 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u16 := (R u80 Z758 80)
  have u20 := (R u84 Z970 84)
  have u35 := (R u99 Z1765 99)
  have u43 := (R u107 Z2189 107)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have good : Claims4 f s31785 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3827,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u84 Z1008 84),Z5471,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1831,Z6378,Z1831,Z1831⟩,Z2770⟩,⟨⟨Z292,(R (R Z4727 u63 63) u127 127),Z292,Z292⟩,⟨(R u71 Z1165 71),(R (R Z5662 u63 63) u127 127),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u7 Z1997 7),(R Z6588 u108 108),(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u121 Z2951 121)⟩,⟨⟨(R u74 Z491 74),Z4975,(R u74 Z491 74),(R u74 Z491 74)⟩,⟨Z1358,Z5821,Z1358,Z1358⟩,⟨(R u107 (R u99 Z2233 99) 107),(R Z7005 u108 108),(R u107 (R u99 Z2233 99) 107),(R u107 (R u99 Z2233 99) 107)⟩,Z3333⟩,⟨⟨(R u80 (R Z807 u79 79) 80),Z5319,(R u80 (R Z807 u79 79) 80),(R u80 (R Z807 u79 79) 80)⟩,⟨(R (R Z1605 u79 79) u127 127),(R Z6016 u108 108),(R (R Z1605 u79 79) u127 127),(R (R Z1605 u79 79) u127 127)⟩,⟨(R u121 Z2548 121),Z7771,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3591⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z3873,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z1050,Z5519,Z1050,Z1050⟩,⟨Z1893,Z6430,Z1893,Z1893⟩,Z2848⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79),(R (R Z4798 u63 63) u127 127),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79)⟩,⟨(R Z1205 u20 20),Z5703,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2048,Z6680,Z2048,Z2048⟩,(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨(R u80 Z577 80),(R (R Z5056 u63 63) u127 127),(R u80 Z577 80),(R u80 Z577 80)⟩,⟨Z1421,Z5848,Z1421,Z1421⟩,⟨Z2308,Z7538,Z2308,Z2308⟩,Z3382⟩,⟨⟨(R u65 Z856 65),Z5359,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1659,(R Z6062 u28 28),Z1659,Z1659⟩,Z2626,Z3663⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z4231,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨Z1077,Z5575,Z1077,Z1077⟩,⟨(R Z1921 u69 69),(R Z6478 u108 108),(R Z1921 u69 69),(R Z1921 u69 69)⟩,Z2888⟩,⟨⟨(R u80 (R u71 Z369 71) 80),(R (R Z4848 u63 63) u127 127),(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨(R u84 Z1226 84),(R (R Z5737 u63 63) u127 127),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2072,Z6824,Z2072,Z2072⟩,(R (R (R Z3093 u28 28) u52 52) u64 64)⟩,⟨⟨Z644,(R (R Z5234 u63 63) u127 127),Z644,Z644⟩,⟨(R u84 Z1440 84),(R (R Z5868 u63 63) u127 127),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R Z2423 u43 43),(R Z7623 u108 108),(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3454⟩,⟨⟨(R u84 Z904 84),(R (R Z5396 u63 63) u127 127),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1726,Z6192,Z1726,Z1726⟩,(R u116 (R u84 Z2699 84) 116),Z3713⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4633,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1127 u94 94),Z5628,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z1957,(R Z6534 u28 28),Z1957,Z1957⟩,Z2920⟩,⟨⟨(R u74 Z473 74),Z4887,(R u74 Z473 74),(R u74 Z473 74)⟩,⟨(R u121 Z1277 121),Z5770,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u121 Z2119 121),Z6926,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u126 Z3301 126)⟩,⟨⟨(R u7 Z719 7),Z5286,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1497 u94 94),Z5978,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u80 Z2489 80),(R Z7733 u28 28),(R u80 Z2489 80),(R u80 Z2489 80)⟩,Z3524⟩,⟨⟨(R u84 Z948 84),Z5429,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1760,Z6272,Z1760,Z1760⟩,Z2732,Z3778⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3832,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u116 (R u84 Z1012 84) 116),Z5490,(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨(R u116 (R u99 Z1847 99) 116),(R Z6386 u108 108),(R u116 (R u99 Z1847 99) 116),(R u116 (R u99 Z1847 99) 116)⟩,(R u126 Z2806 126)⟩,⟨⟨(R Z296 u69 69),Z4772,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u71 Z1172 71),Z5669,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u71 Z2013 71),Z6608,(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u121 Z2955 121)⟩,⟨⟨(R Z515 u43 43),Z4998,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1373,(R (R Z5831 u63 63) u127 127),Z1373,Z1373⟩,⟨Z2255,(R (R Z7253 u28 28) u108 108),Z2255,Z2255⟩,Z3351⟩,⟨⟨(R u1 Z814 1),(R (R Z5326 u63 63) u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R (R Z1630 u16 16) u30 30) u64 64),Z6028,(R (R (R Z1630 u16 16) u30 30) u64 64),(R (R (R Z1630 u16 16) u30 30) u64 64)⟩,⟨Z2560,Z7790,Z2560,Z2560⟩,Z3609⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3877,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1056,Z5532,Z1056,Z1056⟩,⟨Z1898,Z6440,Z1898,Z1898⟩,Z2852⟩,⟨⟨(R u7 Z338 7),(R (R Z4825 u63 63) u127 127),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1210,(R (R Z5707 u63 63) u127 127),Z1210,Z1210⟩,⟨Z2055,(R Z6698 u108 108),Z2055,Z2055⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨(R u74 Z586 74),Z5206,(R u74 Z586 74),(R u74 Z586 74)⟩,⟨(R u84 Z1425 84),(R (R Z5852 u63 63) u127 127),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z7588 u28 28),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3388⟩,⟨⟨Z883,Z5366,Z883,Z883⟩,⟨(R u65 Z1694 65),Z6070,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u116 (R u99 Z2642 99) 116),Z3671⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4311 u63 63) u127 127),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R Z5583 u63 63) u127 127),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1925,(R Z6494 u28 28),Z1925,Z1925⟩,(R (R (R Z2904 u52 52) u54 54) u64 64)⟩,⟨⟨(R u74 (R u65 Z415 65) 74),Z4861,(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,⟨Z1235,Z5743,Z1235,Z1235⟩,⟨Z2077,(R Z6839 u28 28),Z2077,Z2077⟩,(R u116 Z3115 116)⟩,⟨⟨(R (R Z651 u69 69) u79 79),Z5248,(R (R Z651 u69 69) u79 79),(R (R Z651 u69 69) u79 79)⟩,⟨Z1459,(R (R Z5872 u63 63) u127 127),Z1459,Z1459⟩,⟨(R u107 Z2428 107),Z7655,(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z3489⟩,⟨⟨Z909,Z5403,Z909,Z909⟩,⟨Z1743,Z6216,Z1743,Z1743⟩,(R u116 Z2704 116),Z3732⟩⟩,⟨⟨⟨Z247,Z4651,Z247,Z247⟩,⟨(R u7 Z1135 7),Z5641,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1969,(R Z6550 u28 28),Z1969,Z1969⟩,Z2924⟩,⟨⟨(R u74 Z479 74),Z4899,(R u74 Z479 74),(R u74 Z479 74)⟩,⟨Z1288,Z5775,Z1288,Z1288⟩,⟨(R u121 Z2126 121),(R Z6972 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u126 Z3305 126)⟩,⟨⟨(R u7 Z725 7),(R (R Z5297 u63 63) u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1554,Z5986,Z1554,Z1554⟩,⟨Z2507,(R Z7742 u28 28),Z2507,Z2507⟩,Z3534⟩,⟨⟨(R Z969 u67 67),Z5444,(R Z969 u67 67),(R Z969 u67 67)⟩,⟨Z1764,Z6284,Z1764,Z1764⟩,(R (R Z2741 u54 54) u61 61),Z3786⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3859,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u116 (R u84 Z1016 84) 116),Z5497,(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨(R u116 (R u99 Z1854 99) 116),Z6404,(R u116 (R u99 Z1854 99) 116),(R u116 (R u99 Z1854 99) 116)⟩,(R u126 Z2813 126)⟩,⟨⟨(R u7 Z304 7),Z4777,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1182,(R (R Z5686 u63 63) u127 127),Z1182,Z1182⟩,⟨(R u99 (R u71 Z2021 71) 99),Z6628,(R u99 (R u71 Z2021 71) 99),(R u99 (R u71 Z2021 71) 99)⟩,(R u121 Z2960 121)⟩,⟨⟨(R u107 Z529 107),(R (R Z5041 u63 63) u127 127),(R u107 Z529 107),(R u107 Z529 107)⟩,⟨Z1384,Z5835,Z1384,Z1384⟩,⟨Z2259,(R (R Z7358 u28 28) u108 108),Z2259,Z2259⟩,Z3357⟩,⟨⟨(R u1 Z827 1),Z5346,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1639,Z6046,Z1639,Z1639⟩,⟨(R (R Z2586 u52 52) u54 54),Z7836,(R (R Z2586 u52 52) u54 54),(R (R Z2586 u52 52) u54 54)⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4107,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1064,Z5545,Z1064,Z1064⟩,⟨Z1903,Z6452,Z1903,Z1903⟩,Z2864⟩,⟨⟨(R u71 Z361 71),(R (R Z4837 u63 63) u127 127),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1217,Z5714,Z1217,Z1217⟩,⟨Z2061,Z6726,Z2061,Z2061⟩,(R u57 Z3033 57)⟩,⟨⟨Z615,Z5214,Z615,Z615⟩,⟨(R u84 Z1429 84),(R (R Z5856 u63 63) u127 127),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2334,(R (R Z7593 u28 28) u108 108),Z2334,Z2334⟩,Z3427⟩,⟨⟨(R u84 Z891 84),Z5376,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u99 (R u65 Z1701 65) 99),Z6084,(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,(R u116 (R u99 Z2647 99) 116),Z3690⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4447,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1103,Z5588,Z1103,Z1103⟩,⟨(R (R Z1945 u46 46) u54 54),Z6504,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,(R u116 Z2909 116)⟩,⟨⟨(R u65 Z424 65),Z4866,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u57 Z1245 57),(R (R Z5749 u63 63) u127 127),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2081,(R (R Z6844 u28 28) u108 108),Z2081,Z2081⟩,(R u126 (R u121 Z3157 121) 126)⟩,⟨⟨(R (R (R Z676 u16 16) u30 30) u46 46),(R (R Z5257 u63 63) u127 127),(R (R (R Z676 u16 16) u30 30) u46 46),(R (R (R Z676 u16 16) u30 30) u46 46)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5942,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R (R Z2451 u79 79) u127 127),(R Z7696 u28 28),(R (R Z2451 u79 79) u127 127),(R (R Z2451 u79 79) u127 127)⟩,Z3500⟩,⟨⟨(R Z938 u20 20),(R (R Z5411 u63 63) u127 127),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1750,Z6240,Z1750,Z1750⟩,(R u116 (R u84 Z2708 84) 116),Z3753⟩⟩,⟨⟨⟨Z269,Z4683,Z269,Z269⟩,⟨(R u7 Z1143 7),Z5648,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z1975 u110 110),(R Z6560 u28 28),(R Z1975 u110 110),(R Z1975 u110 110)⟩,(R u57 Z2940 57)⟩,⟨⟨(R u74 Z483 74),(R (R Z4903 u63 63) u127 127),(R u74 Z483 74),(R u74 Z483 74)⟩,⟨(R u74 Z1317 74),Z5779,(R u74 Z1317 74),(R u74 Z1317 74)⟩,⟨(R Z2157 u46 46),(R Z6988 u108 108),(R Z2157 u46 46),(R Z2157 u46 46)⟩,Z3319⟩,⟨⟨(R u80 Z798 80),Z5308,(R u80 Z798 80),(R u80 Z798 80)⟩,⟨Z1580,Z5994,Z1580,Z1580⟩,⟨(R u57 Z2516 57),(R Z7747 u28 28),(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3550⟩,⟨⟨(R u116 (R u84 Z1000 84) 116),Z5452,(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨(R u99 Z1797 99),Z6354,(R u99 Z1797 99),(R u99 Z1797 99)⟩,Z2749,Z3805⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3863,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1044,(R (R Z5507 u63 63) u127 127),Z1044,Z1044⟩,⟨Z1871,(R Z6412 u28 28),Z1871,Z1871⟩,Z2821⟩,⟨⟨(R u7 Z317 7),Z4788,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1198,Z5696,Z1198,Z1198⟩,⟨Z2041,Z6664,Z2041,Z2041⟩,(R u121 Z2964 121)⟩,⟨⟨Z555,(R (R Z5050 u63 63) u127 127),Z555,Z555⟩,⟨Z1390,(R (R Z5842 u63 63) u127 127),Z1390,Z1390⟩,⟨(R Z2264 u43 43),(R (R Z7527 u28 28) u108 108),(R Z2264 u43 43),(R Z2264 u43 43)⟩,Z3375⟩,⟨⟨(R u65 Z849 65),(R (R Z5351 u63 63) u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u80 Z1649 80),Z6056,(R u80 Z1649 80),(R u80 Z1649 80)⟩,(R u116 Z2602 116),Z3619⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z4211,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨(R Z1073 u69 69),Z5562,(R Z1073 u69 69),(R Z1073 u69 69)⟩,⟨Z1911,Z6460,Z1911,Z1911⟩,(R Z2875 u127 127)⟩,⟨⟨(R u80 (R u71 Z365 71) 80),Z4843,(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨Z1222,(R (R Z5731 u63 63) u127 127),Z1222,Z1222⟩,⟨Z2068,Z6810,Z2068,Z2068⟩,(R u121 Z3059 121)⟩,⟨⟨Z625,Z5224,Z625,Z625⟩,⟨(R u84 Z1435 84),(R (R Z5861 u63 63) u127 127),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R Z2344 u110 110),(R Z7601 u108 108),(R Z2344 u110 110),(R Z2344 u110 110)⟩,Z3445⟩,⟨⟨Z899,(R (R Z5381 u63 63) u127 127),Z899,Z899⟩,⟨Z1718,Z6172,Z1718,Z1718⟩,(R u116 Z2695 116),Z3707⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4539,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1114,(R (R Z5607 u63 63) u127 127),Z1114,Z1114⟩,⟨Z1951,(R Z6518 u108 108),Z1951,Z1951⟩,Z2913⟩,⟨⟨(R u74 Z467 74),Z4883,(R u74 Z467 74),(R u74 Z467 74)⟩,⟨(R u121 Z1270 121),Z5762,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u57 Z2093 57),(R Z6852 u108 108),(R u57 Z2093 57),(R u57 Z2093 57)⟩,(R u126 Z3200 126)⟩,⟨⟨(R u80 Z680 80),Z5270,(R u80 Z680 80),(R u80 Z680 80)⟩,⟨Z1487,Z5964,Z1487,Z1487⟩,⟨(R (R (R Z2477 u16 16) u46 46) u64 64),Z7707,(R (R (R Z2477 u16 16) u46 46) u64 64),(R (R (R Z2477 u16 16) u46 46) u64 64)⟩,Z3517⟩,⟨⟨Z943,(R (R Z5416 u63 63) u127 127),Z943,Z943⟩,⟨Z1756,(R Z6254 u28 28),Z1756,Z1756⟩,(R u116 (R u84 Z2712 84) 116),Z3759⟩⟩,⟨⟨⟨Z288,Z4709,Z288,Z288⟩,⟨(R u7 Z1149 7),(R (R Z5652 u63 63) u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u7 Z1986 7),Z6580,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u57 Z2947 57)⟩,⟨⟨(R u74 Z487 74),Z4948,(R u74 Z487 74),(R u74 Z487 74)⟩,⟨Z1341,(R (R Z5785 u63 63) u127 127),Z1341,Z1341⟩,⟨(R u74 Z2171 74),(R (R Z6997 u28 28) u108 108),(R u74 Z2171 74),(R u74 Z2171 74)⟩,Z3324⟩,⟨⟨(R u80 Z803 80),(R (R Z5312 u63 63) u127 127),(R u80 Z803 80),(R u80 Z803 80)⟩,⟨(R Z1600 u79 79),Z6008,(R Z1600 u79 79),(R Z1600 u79 79)⟩,⟨(R u121 Z2541 121),(R Z7762 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3566⟩,⟨⟨(R u84 Z1004 84),Z5462,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u107 (R u99 Z1808 99) 107),(R Z6362 u28 28),(R u107 (R u99 Z1808 99) 107),(R u107 (R u99 Z1808 99) 107)⟩,Z2764,Z3821⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3828,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u116 (R u84 Z1009 84) 116),(R (R Z5472 u63 63) u127 127),(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨Z1833,Z6380,Z1833,Z1833⟩,Z2771⟩,⟨⟨Z293,(R (R Z4729 u63 63) u127 127),Z293,Z293⟩,⟨(R u71 Z1167 71),Z5665,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u71 Z2007 71),Z6592,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u121 Z2952 121)⟩,⟨⟨(R u74 Z492 74),Z4977,(R u74 Z492 74),(R u74 Z492 74)⟩,⟨Z1359,(R (R Z5822 u63 63) u127 127),Z1359,Z1359⟩,⟨(R (R u107 Z2238 107) u108 108),Z7008,(R (R u107 Z2238 107) u108 108),(R (R u107 Z2238 107) u108 108)⟩,Z3335⟩,⟨⟨(R u80 (R Z808 u79 79) 80),Z5320,(R u80 (R Z808 u79 79) 80),(R u80 (R Z808 u79 79) 80)⟩,⟨Z1606,Z6018,Z1606,Z1606⟩,⟨(R u121 Z2550 121),(R Z7772 u108 108),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3594⟩⟩,⟨⟨⟨Z35,Z3874,Z35,Z35⟩,⟨Z1051,Z5521,Z1051,Z1051⟩,⟨Z1894,Z6432,Z1894,Z1894⟩,(R Z2849 u63 63)⟩,⟨⟨Z334,Z4807,Z334,Z334⟩,⟨(R Z1207 u20 20),(R (R Z5704 u63 63) u127 127),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2052,Z6688,Z2052,Z2052⟩,(R u62 (R u57 Z2972 57) 62)⟩,⟨⟨(R u80 Z578 80),Z5197,(R u80 Z578 80),(R u80 Z578 80)⟩,⟨(R u84 Z1422 84),(R (R Z5849 u63 63) u127 127),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2310,(R Z7568 u28 28),Z2310,Z2310⟩,Z3384⟩,⟨⟨Z859,Z5361,Z859,Z859⟩,⟨(R u1 Z1666 1),(R Z6064 u28 28),(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2631,Z3665⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4239,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1079,(R (R Z5576 u63 63) u127 127),Z1079,Z1079⟩,⟨(R Z1922 u69 69),(R Z6480 u108 108),(R Z1922 u69 69),(R Z1922 u69 69)⟩,(R (R (R Z2899 u52 52) u54 54) u64 64)⟩,⟨⟨(R u71 Z370 71),Z4852,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u84 Z1227 84),Z5740,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2073,Z6831,Z2073,Z2073⟩,(R (R Z3094 u28 28) u64 64)⟩,⟨⟨(R (R Z646 u69 69) u79 79),Z5245,(R (R Z646 u69 69) u79 79),(R (R Z646 u69 69) u79 79)⟩,⟨Z1443,Z5869,Z1443,Z1443⟩,⟨(R Z2425 u63 63),(R Z7639 u108 108),(R Z2425 u63 63),(R Z2425 u63 63)⟩,Z3456⟩,⟨⟨(R u84 Z905 84),Z5398,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1729,(R Z6196 u28 28),Z1729,Z1729⟩,(R u116 (R u84 Z2701 84) 116),Z3715⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4635,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1128 u94 94),(R (R Z5631 u63 63) u127 127),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z1962,(R Z6536 u28 28),Z1962,Z1962⟩,(R u116 Z2921 116)⟩,⟨⟨(R u74 Z476 74),(R (R Z4888 u63 63) u127 127),(R u74 Z476 74),(R u74 Z476 74)⟩,⟨(R u121 Z1279 121),Z5771,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6927,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,(R u126 Z3302 126)⟩,⟨⟨(R u7 Z720 7),Z5288,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1498 u94 94),Z5980,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R u80 Z2490 80),(R Z7736 u28 28),(R u80 Z2490 80),(R u80 Z2490 80)⟩,Z3527⟩,⟨⟨(R u84 Z950 84),(R (R Z5430 u63 63) u127 127),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1761,Z6276,Z1761,Z1761⟩,Z2735,Z3780⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3833,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u84 Z1013 84),Z5492,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u99 Z1848 99),Z6392,(R u99 Z1848 99),(R u99 Z1848 99)⟩,(R u126 Z2807 126)⟩,⟨⟨(R Z297 u69 69),Z4773,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u71 Z1174 71),Z5670,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u99 (R u71 Z2016 71) 99),Z6610,(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,(R u121 Z2957 121)⟩,⟨⟨(R Z518 u43 43),Z5010,(R Z518 u43 43),(R Z518 u43 43)⟩,⟨Z1374,Z5832,Z1374,Z1374⟩,⟨Z2256,(R Z7322 u28 28),Z2256,Z2256⟩,Z3352⟩,⟨⟨(R u1 Z817 1),Z5334,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),Z6034,(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R (R Z2581 u52 52) u54 54),(R Z7793 u108 108),(R (R Z2581 u52 52) u54 54),(R (R Z2581 u52 52) u54 54)⟩,Z3610⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3878,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1058,Z5534,Z1058,Z1058⟩,⟨Z1899,Z6446,Z1899,Z1899⟩,Z2854⟩,⟨⟨(R u7 Z340 7),Z4826,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1212,Z5710,Z1212,Z1212⟩,⟨Z2057,(R Z6700 u108 108),Z2057,Z2057⟩,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨(R u80 Z589 80),(R (R Z5207 u63 63) u127 127),(R u80 Z589 80),(R u80 Z589 80)⟩,⟨Z1426,Z5853,Z1426,Z1426⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z7589 u28 28),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3390⟩,⟨⟨(R Z885 u20 20),Z5371,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u65 Z1695 65),Z6077,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u116 Z2643 116),Z3675⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4313,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R (R Z1100 u30 30) u54 54),Z5584,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1928,(R Z6496 u28 28),Z1928,Z1928⟩,(R u116 Z2905 116)⟩,⟨⟨(R u74 (R u65 Z418 65) 74),Z4862,(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,⟨(R u57 Z1239 57),Z5745,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2078,(R Z6840 u28 28),Z2078,Z2078⟩,(R Z3120 u108 108)⟩,⟨⟨Z652,Z5251,Z652,Z652⟩,⟨Z1461,Z5886,Z1461,Z1461⟩,⟨Z2429,(R Z7656 u108 108),Z2429,Z2429⟩,Z3491⟩,⟨⟨Z910,Z5406,Z910,Z910⟩,⟨Z1744,(R Z6218 u108 108),Z1744,Z1744⟩,(R u116 (R u84 Z2705 84) 116),Z3733⟩⟩,⟨⟨⟨Z259,Z4659,Z259,Z259⟩,⟨(R u7 Z1137 7),(R (R Z5642 u63 63) u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z1971 u110 110),(R Z6552 u28 28),(R Z1971 u110 110),(R Z1971 u110 110)⟩,Z2928⟩,⟨⟨(R u74 Z480 74),(R (R Z4900 u63 63) u127 127),(R u74 Z480 74),(R u74 Z480 74)⟩,⟨(R (R Z1310 u28 28) u30 30),Z5776,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u121 Z2128 121),Z6976,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u126 Z3306 126)⟩,⟨⟨(R u80 Z795 80),Z5301,(R u80 Z795 80),(R u80 Z795 80)⟩,⟨Z1556,Z5988,Z1556,Z1556⟩,⟨(R u57 Z2509 57),(R Z7743 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3545⟩,⟨⟨(R u84 Z997 84),Z5446,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u99 Z1792 99),Z6292,(R u99 Z1792 99),(R u99 Z1792 99)⟩,(R (R Z2743 u54 54) u61 61),Z3787⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3860,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z1017 84),(R (R Z5498 u63 63) u127 127),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u116 Z1856 116),Z6406,(R u116 Z1856 116),(R u116 Z1856 116)⟩,(R u126 Z2815 126)⟩,⟨⟨(R u7 Z305 7),Z4782,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1191,Z5687,Z1191,Z1191⟩,⟨(R u99 (R u71 Z2022 71) 99),Z6656,(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,(R u121 Z2961 121)⟩,⟨⟨(R u107 Z535 107),Z5045,(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1385,(R (R Z5836 u63 63) u127 127),Z1385,Z1385⟩,⟨Z2260,(R Z7491 u28 28),Z2260,Z2260⟩,Z3359⟩,⟨⟨(R u65 Z843 65),Z5347,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u80 Z1640 80),Z6048,(R u80 Z1640 80),(R u80 Z1640 80)⟩,(R u116 Z2589 116),Z3615⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),(R (R Z4119 u63 63) u127 127),(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨Z1067,Z5546,Z1067,Z1067⟩,⟨Z1905,(R Z6454 u28 28),Z1905,Z1905⟩,(R Z2872 u127 127)⟩,⟨⟨(R u80 (R u71 Z362 71) 80),Z4838,(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨(R u84 Z1219 84),Z5715,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2062,Z6756,Z2062,Z2062⟩,(R u121 (R u107 Z3047 107) 121)⟩,⟨⟨Z620,Z5215,Z620,Z620⟩,⟨Z1430,Z5858,Z1430,Z1430⟩,⟨Z2336,(R Z7594 u28 28),Z2336,Z2336⟩,Z3428⟩,⟨⟨(R u84 Z892 84),Z5377,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u65 Z1703 65),(R Z6086 u108 108),(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u116 (R u99 Z2649 99) 116),Z3691⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4455,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1105,(R (R Z5597 u63 63) u127 127),Z1105,Z1105⟩,⟨(R (R Z1948 u46 46) u54 54),Z6512,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,(R u116 Z2910 116)⟩,⟨⟨(R u65 Z428 65),(R (R Z4867 u63 63) u127 127),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u57 Z1248 57),Z5750,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2082,(R Z6845 u28 28),Z2082,Z2082⟩,(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64)⟩,⟨⟨(R (R (R Z677 u10 10) u30 30) u46 46),Z5258,(R (R (R Z677 u10 10) u30 30) u46 46),(R (R (R Z677 u10 10) u30 30) u46 46)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5954,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2454,Z7697,Z2454,Z2454⟩,Z3501⟩,⟨⟨(R Z940 u20 20),Z5413,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1751,Z6244,Z1751,Z1751⟩,(R u116 Z2709 116),Z3754⟩⟩,⟨⟨⟨Z270,(R (R Z4691 u63 63) u127 127),Z270,Z270⟩,⟨(R u7 Z1145 7),(R (R Z5649 u63 63) u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z1976 u110 110),(R Z6566 u28 28),(R Z1976 u110 110),(R Z1976 u110 110)⟩,(R u57 Z2941 57)⟩,⟨⟨(R u74 Z484 74),Z4933,(R u74 Z484 74),(R u74 Z484 74)⟩,⟨(R u74 Z1322 74),Z5781,(R u74 Z1322 74),(R u74 Z1322 74)⟩,⟨(R (R Z2159 u10 10) u46 46),(R Z6993 u28 28),(R (R Z2159 u10 10) u46 46),(R (R Z2159 u10 10) u46 46)⟩,Z3320⟩,⟨⟨(R u80 Z799 80),(R (R Z5309 u63 63) u127 127),(R u80 Z799 80),(R u80 Z799 80)⟩,⟨Z1581,Z5996,Z1581,Z1581⟩,⟨(R u57 Z2518 57),(R Z7754 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3551⟩,⟨⟨(R u84 Z1001 84),(R (R Z5453 u63 63) u127 127),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u107 (R u99 Z1799 99) 107),Z6356,(R u107 (R u99 Z1799 99) 107),(R u107 (R u99 Z1799 99) 107)⟩,Z2751,Z3806⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3864,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1046,(R (R Z5508 u63 63) u127 127),Z1046,Z1046⟩,⟨Z1879,Z6416,Z1879,Z1879⟩,Z2825⟩,⟨⟨(R u71 Z321 71),Z4791,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1202,(R (R Z5697 u63 63) u127 127),Z1202,Z1202⟩,⟨Z2042,Z6672,Z2042,Z2042⟩,Z2965⟩,⟨⟨(R u80 (R u74 Z573 74) 80),Z5052,(R u80 (R u74 Z573 74) 80),(R u80 (R u74 Z573 74) 80)⟩,⟨Z1391,Z5843,Z1391,Z1391⟩,⟨(R Z2267 u43 43),Z7531,(R Z2267 u43 43),(R Z2267 u43 43)⟩,Z3376⟩,⟨⟨(R u65 Z851 65),Z5353,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u80 Z1651 80),Z6058,(R u80 Z1651 80),(R u80 Z1651 80)⟩,Z2605,Z3620⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4215,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1074 u69 69),Z5563,(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨Z1914,Z6464,Z1914,Z1914⟩,(R Z2876 u127 127)⟩,⟨⟨(R u71 Z366 71),Z4845,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1223,Z5732,Z1223,Z1223⟩,⟨Z2069,Z6813,Z2069,Z2069⟩,(R u121 (R u107 Z3060 107) 121)⟩,⟨⟨Z631,Z5227,Z631,Z631⟩,⟨(R u84 Z1437 84),(R (R Z5862 u63 63) u127 127),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R Z2345 u110 110),Z7604,(R Z2345 u110 110),(R Z2345 u110 110)⟩,Z3446⟩,⟨⟨(R u84 Z901 84),Z5390,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1720,Z6180,Z1720,Z1720⟩,(R u116 (R u84 Z2696 84) 116),Z3708⟩⟩,⟨⟨⟨(R u84 Z184 84),(R (R Z4551 u63 63) u127 127),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R Z1123 u94 94),Z5611,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z1953,(R Z6520 u108 108),Z1953,Z1953⟩,Z2914⟩,⟨⟨(R u74 Z469 74),Z4884,(R u74 Z469 74),(R u74 Z469 74)⟩,⟨(R u121 Z1271 121),(R (R Z5767 u63 63) u127 127),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6855,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,(R u126 Z3201 126)⟩,⟨⟨(R u74 Z683 74),Z5271,(R u74 Z683 74),(R u74 Z683 74)⟩,⟨Z1490,Z5968,Z1490,Z1490⟩,⟨(R (R (R Z2478 u16 16) u46 46) u64 64),(R Z7708 u108 108),(R (R (R Z2478 u16 16) u46 46) u64 64),(R (R (R Z2478 u16 16) u46 46) u64 64)⟩,Z3519⟩,⟨⟨(R u84 Z944 84),(R (R Z5417 u63 63) u127 127),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1757,(R Z6256 u28 28),Z1757,Z1757⟩,(R u116 Z2713 116),Z3760⟩⟩,⟨⟨⟨Z289,Z4711,Z289,Z289⟩,⟨(R u71 Z1158 71),Z5659,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u7 Z1987 7),Z6581,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R (R u57 Z2948 57) u61 61)⟩,⟨⟨(R u74 Z488 74),Z4950,(R u74 Z488 74),(R u74 Z488 74)⟩,⟨Z1352,Z5786,Z1352,Z1352⟩,⟨(R (R Z2183 u108 108) u110 110),(R Z7000 u28 28),(R (R Z2183 u108 108) u110 110),(R (R Z2183 u108 108) u110 110)⟩,Z3326⟩,⟨⟨(R u80 Z804 80),Z5315,(R u80 Z804 80),(R u80 Z804 80)⟩,⟨(R (R Z1602 u79 79) u127 127),Z6010,(R (R Z1602 u79 79) u127 127),(R (R Z1602 u79 79) u127 127)⟩,⟨(R u121 Z2542 121),(R (R Z7763 u28 28) u108 108),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3568⟩,⟨⟨(R u116 (R u84 Z1005 84) 116),Z5466,(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨(R u99 (R Z1814 u67 67) 99),(R Z6364 u28 28),(R u99 (R Z1814 u67 67) 99),(R u99 (R Z1814 u67 67) 99)⟩,Z2766,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3829,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u84 Z1010 84),(R (R Z5487 u63 63) u127 127),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1836,Z6382,Z1836,Z1836⟩,(R u126 Z2800 126)⟩,⟨⟨(R Z294 u69 69),(R (R Z4731 u63 63) u127 127),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u71 Z1169 71),Z5666,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u99 (R u71 Z2010 71) 99),Z6598,(R u99 (R u71 Z2010 71) 99),(R u99 (R u71 Z2010 71) 99)⟩,(R u121 Z2953 121)⟩,⟨⟨Z493,(R (R Z4978 u63 63) u127 127),Z493,Z493⟩,⟨Z1360,(R (R Z5827 u63 63) u127 127),Z1360,Z1360⟩,⟨Z2253,(R Z7217 u28 28),Z2253,Z2253⟩,Z3337⟩,⟨⟨(R u80 (R Z809 u79 79) 80),Z5323,(R u80 (R Z809 u79 79) 80),(R u80 (R Z809 u79 79) 80)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6020,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2551 121),Z7775,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3595⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3875,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1053,Z5524,Z1053,Z1053⟩,⟨Z1895,(R Z6434 u108 108),Z1895,Z1895⟩,(R Z2850 u63 63)⟩,⟨⟨(R u7 Z335 7),(R (R Z4812 u63 63) u127 127),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1208 u20 20),Z5705,(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨Z2053,(R Z6690 u108 108),Z2053,Z2053⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨(R u80 (R u74 Z583 74) 80),Z5198,(R u80 (R u74 Z583 74) 80),(R u80 (R u74 Z583 74) 80)⟩,⟨Z1423,Z5850,Z1423,Z1423⟩,⟨Z2313,Z7577,Z2313,Z2313⟩,Z3385⟩,⟨⟨Z864,(R (R Z5362 u63 63) u127 127),Z864,Z864⟩,⟨(R u99 (R u65 Z1689 65) 99),Z6066,(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,(R (R Z2634 u35 35) u52 52),Z3668⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4243,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1082,(R (R Z5580 u63 63) u127 127),Z1082,Z1082⟩,⟨(R Z1923 u69 69),Z6484,(R Z1923 u69 69),(R Z1923 u69 69)⟩,(R (R (R Z2900 u52 52) u54 54) u64 64)⟩,⟨⟨Z387,Z4856,Z387,Z387⟩,⟨Z1228,Z5741,Z1228,Z1228⟩,⟨Z2074,Z6834,Z2074,Z2074⟩,(R (R (R Z3097 u28 28) u52 52) u64 64)⟩,⟨⟨(R (R Z647 u69 69) u79 79),(R (R Z5246 u63 63) u127 127),(R (R Z647 u69 69) u79 79),(R (R Z647 u69 69) u79 79)⟩,⟨Z1447,(R (R Z5870 u63 63) u127 127),Z1447,Z1447⟩,⟨(R (R Z2426 u43 43) u63 63),(R Z7651 u28 28),(R (R Z2426 u43 43) u63 63),(R (R Z2426 u43 43) u63 63)⟩,Z3458⟩,⟨⟨(R u84 Z906 84),Z5401,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1734,Z6200,Z1734,Z1734⟩,(R u116 (R u84 Z2702 84) 116),Z3725⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4645 u63 63) u127 127),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1129,(R (R Z5637 u63 63) u127 127),Z1129,Z1129⟩,⟨Z1963,(R Z6538 u28 28),Z1963,Z1963⟩,(R u116 Z2922 116)⟩,⟨⟨(R u74 Z477 74),(R (R Z4893 u63 63) u127 127),(R u74 Z477 74),(R u74 Z477 74)⟩,⟨(R u121 Z1280 121),Z5772,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z6955 u108 108),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,(R u126 Z3303 126)⟩,⟨⟨(R u7 Z722 7),(R (R Z5291 u63 63) u127 127),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1499,Z5982,Z1499,Z1499⟩,⟨(R u80 Z2500 80),(R (R Z7737 u28 28) u108 108),(R u80 Z2500 80),(R u80 Z2500 80)⟩,Z3531⟩,⟨⟨(R u84 Z952 84),Z5431,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1762,(R Z6278 u108 108),Z1762,Z1762⟩,Z2738,Z3782⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3854,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u116 (R u84 Z1014 84) 116),(R (R Z5493 u63 63) u127 127),(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨(R u116 (R u99 Z1850 99) 116),Z6398,(R u116 (R u99 Z1850 99) 116),(R u116 (R u99 Z1850 99) 116)⟩,(R u126 Z2809 126)⟩,⟨⟨(R Z298 u69 69),Z4774,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u71 Z1175 71),(R (R Z5671 u63 63) u127 127),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u71 Z2018 71),(R Z6614 u108 108),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u121 Z2958 121)⟩,⟨⟨(R Z519 u43 43),(R (R Z5020 u63 63) u127 127),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1378,Z5833,Z1378,Z1378⟩,⟨Z2257,Z7338,Z2257,Z2257⟩,Z3353⟩,⟨⟨(R u1 Z823 1),Z5336,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1637,Z6036,Z1637,Z1637⟩,⟨(R (R Z2582 u52 52) u54 54),(R Z7808 u108 108),(R (R Z2582 u52 52) u54 54),(R (R Z2582 u52 52) u54 54)⟩,Z3612⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3879,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1060,Z5540,Z1060,Z1060⟩,⟨Z1900,Z6448,Z1900,Z1900⟩,Z2855⟩,⟨⟨(R u7 Z341 7),Z4828,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u84 Z1213 84),Z5711,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2058,Z6708,Z2058,Z2058⟩,(R u57 Z3020 57)⟩,⟨⟨Z599,Z5210,Z599,Z599⟩,⟨Z1427,Z5854,Z1427,Z1427⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z7591 u28 28),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3422⟩,⟨⟨(R Z887 u20 20),(R (R Z5372 u63 63) u127 127),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u99 (R u65 Z1698 65) 99),Z6080,(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,(R u116 (R u99 Z2645 99) 116),Z3677⟩⟩,⟨⟨⟨Z163,(R (R Z4367 u63 63) u127 127),Z163,Z163⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R Z5585 u63 63) u127 127),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1931,Z6500,Z1931,Z1931⟩,Z2907⟩,⟨⟨(R u74 (R u65 Z421 65) 74),Z4863,(R u74 (R u65 Z421 65) 74),(R u74 (R u65 Z421 65) 74)⟩,⟨(R u57 Z1242 57),(R (R Z5746 u63 63) u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2079,(R Z6842 u28 28),Z2079,Z2079⟩,(R u126 (R u121 Z3155 121) 126)⟩,⟨⟨(R (R (R Z673 u10 10) u16 16) u30 30),Z5254,(R (R (R Z673 u10 10) u16 16) u30 30),(R (R (R Z673 u10 10) u16 16) u30 30)⟩,⟨Z1464,Z5890,Z1464,Z1464⟩,⟨(R u107 Z2432 107),Z7659,(R u107 Z2432 107),(R u107 Z2432 107)⟩,Z3495⟩,⟨⟨Z915,(R (R Z5407 u63 63) u127 127),Z915,Z915⟩,⟨Z1746,Z6224,Z1746,Z1746⟩,(R u116 Z2706 116),Z3737⟩⟩,⟨⟨⟨Z267,(R (R Z4671 u63 63) u127 127),Z267,Z267⟩,⟨(R u7 Z1139 7),Z5645,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z1972 u110 110),(R (R Z6554 u28 28) u108 108),(R Z1972 u110 110),(R Z1972 u110 110)⟩,(R u57 Z2933 57)⟩,⟨⟨(R u74 Z481 74),Z4901,(R u74 Z481 74),(R u74 Z481 74)⟩,⟨(R (R (R Z1311 u10 10) u28 28) u30 30),Z5777,(R (R (R Z1311 u10 10) u28 28) u30 30),(R (R (R Z1311 u10 10) u28 28) u30 30)⟩,⟨Z2136,(R Z6978 u108 108),Z2136,Z2136⟩,(R Z3315 u127 127)⟩,⟨⟨(R u80 Z796 80),(R (R Z5302 u63 63) u127 127),(R u80 Z796 80),(R u80 Z796 80)⟩,⟨(R Z1577 u63 63),(R Z5990 u28 28),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R u57 Z2512 57),(R (R Z7744 u28 28) u108 108),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3546⟩,⟨⟨(R u84 Z998 84),Z5447,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u107 (R u99 Z1793 99) 107),Z6350,(R u107 (R u99 Z1793 99) 107),(R u107 (R u99 Z1793 99) 107)⟩,(R (R Z2744 u54 54) u61 61),Z3801⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3861,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1023,(R (R Z5502 u63 63) u127 127),Z1023,Z1023⟩,⟨(R u116 Z1860 116),Z6408,(R u116 Z1860 116),(R u116 Z1860 116)⟩,(R u126 Z2816 126)⟩,⟨⟨(R u7 Z314 7),(R (R Z4783 u63 63) u127 127),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1196,Z5691,Z1196,Z1196⟩,⟨(R u71 Z2023 71),(R Z6658 u108 108),(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u121 Z2962 121)⟩,⟨⟨(R (R Z540 u67 67) u79 79),(R (R Z5046 u63 63) u127 127),(R (R Z540 u67 67) u79 79),(R (R Z540 u67 67) u79 79)⟩,⟨Z1388,(R (R Z5837 u63 63) u127 127),Z1388,Z1388⟩,⟨Z2261,(R Z7508 u108 108),Z2261,Z2261⟩,Z3372⟩,⟨⟨(R u65 Z845 65),Z5348,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1641,Z6050,Z1641,Z1641⟩,Z2596,Z3616⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4197,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1070 u69 69),Z5549,(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨Z1908,(R Z6456 u28 28),Z1908,Z1908⟩,(R Z2873 u127 127)⟩,⟨⟨(R u71 Z363 71),Z4839,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u84 Z1220 84),(R (R Z5716 u63 63) u127 127),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2064,(R Z6769 u28 28),Z2064,Z2064⟩,(R u121 Z3048 121)⟩,⟨⟨Z621,Z5220,Z621,Z621⟩,⟨(R u84 Z1431 84),(R (R Z5859 u63 63) u127 127),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2339,(R Z7596 u28 28),Z2339,Z2339⟩,Z3430⟩,⟨⟨(R u84 Z894 84),Z5378,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u65 Z1704 65),Z6092,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u116 Z2693 116),Z3694⟩⟩,⟨⟨⟨(R u84 Z179 84),(R (R Z4467 u63 63) u127 127),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z1108,Z5598,Z1108,Z1108⟩,⟨(R (R Z1949 u46 46) u54 54),Z6514,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,(R u116 Z2911 116)⟩,⟨⟨(R u65 Z430 65),Z4879,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 Z1265 121),(R (R Z5751 u63 63) u127 127),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2083,(R Z6847 u28 28),Z2083,Z2083⟩,(R u126 Z3195 126)⟩,⟨⟨(R (R (R (R Z678 u10 10) u16 16) u30 30) u46 46),Z5266,(R (R (R (R Z678 u10 10) u16 16) u30 30) u46 46),(R (R (R (R Z678 u10 10) u16 16) u30 30) u46 46)⟩,⟨Z1484,Z5956,Z1484,Z1484⟩,⟨Z2459,(R Z7701 u108 108),Z2459,Z2459⟩,Z3503⟩,⟨⟨(R Z941 u20 20),(R (R Z5414 u63 63) u127 127),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1752,Z6248,Z1752,Z1752⟩,(R u116 (R u84 Z2710 84) 116),Z3755⟩⟩,⟨⟨⟨Z286,Z4693,Z286,Z286⟩,⟨(R u7 Z1146 7),Z5650,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1977,(R Z6568 u28 28),Z1977,Z1977⟩,(R u57 Z2945 57)⟩,⟨⟨(R u74 Z485 74),Z4935,(R u74 Z485 74),(R u74 Z485 74)⟩,⟨(R u74 Z1328 74),(R (R Z5782 u63 63) u127 127),(R u74 Z1328 74),(R u74 Z1328 74)⟩,⟨(R (R Z2161 u10 10) u46 46),(R Z6995 u28 28),(R (R Z2161 u10 10) u46 46),(R (R Z2161 u10 10) u46 46)⟩,Z3322⟩,⟨⟨(R u80 Z800 80),Z5310,(R u80 Z800 80),(R u80 Z800 80)⟩,⟨Z1584,Z5998,Z1584,Z1584⟩,⟨(R u121 Z2535 121),(R (R Z7759 u28 28) u108 108),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3563⟩,⟨⟨(R u84 Z1002 84),Z5454,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u107 (R u99 Z1802 99) 107),Z6358,(R u107 (R u99 Z1802 99) 107),(R u107 (R u99 Z1802 99) 107)⟩,Z2755,Z3808⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3866,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1047,Z5509,Z1047,Z1047⟩,⟨Z1885,Z6418,Z1885,Z1885⟩,Z2826⟩,⟨⟨(R u71 Z322 71),Z4793,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1203 u20 20),Z5700,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2044,(R Z6674 u108 108),Z2044,Z2044⟩,(R u62 (R u57 Z2966 57) 62)⟩,⟨⟨(R u74 Z574 74),(R (R Z5053 u63 63) u127 127),(R u74 Z574 74),(R u74 Z574 74)⟩,⟨Z1392,Z5845,Z1392,Z1392⟩,⟨Z2295,Z7534,Z2295,Z2295⟩,Z3378⟩,⟨⟨(R u65 Z853 65),Z5355,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u80 Z1652 80),Z6060,(R u80 Z1652 80),(R u80 Z1652 80)⟩,Z2611,Z3641⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4223,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1075 u69 69),(R (R Z5565 u63 63) u127 127),(R Z1075 u69 69),(R Z1075 u69 69)⟩,⟨(R Z1919 u69 69),Z6472,(R Z1919 u69 69),(R Z1919 u69 69)⟩,(R Z2877 u127 127)⟩,⟨⟨(R u71 Z367 71),Z4846,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1224,Z5733,Z1224,Z1224⟩,⟨Z2070,(R Z6814 u108 108),Z2070,Z2070⟩,Z3071⟩,⟨⟨Z632,Z5231,Z632,Z632⟩,⟨(R u84 Z1438 84),Z5864,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R Z2346 u110 110),Z7607,(R Z2346 u110 110),(R Z2346 u110 110)⟩,Z3447⟩,⟨⟨(R u84 Z902 84),Z5392,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1723,Z6184,Z1723,Z1723⟩,(R u116 Z2697 116),Z3710⟩⟩,⟨⟨⟨(R u84 Z187 84),Z4575,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R Z1124 u94 94),Z5615,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z1954,Z6524,Z1954,Z1954⟩,(R u116 Z2916 116)⟩,⟨⟨(R u74 Z470 74),Z4885,(R u74 Z470 74),(R u74 Z470 74)⟩,⟨(R u121 Z1274 121),Z5768,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u121 Z2115 121),Z6860,(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u126 Z3204 126)⟩,⟨⟨(R u80 (R u74 Z689 74) 80),Z5275,(R u80 (R u74 Z689 74) 80),(R u80 (R u74 Z689 74) 80)⟩,⟨(R Z1495 u94 94),Z5974,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R (R (R Z2480 u16 16) u46 46) u64 64),(R Z7723 u108 108),(R (R (R Z2480 u16 16) u46 46) u64 64),(R (R (R Z2480 u16 16) u46 46) u64 64)⟩,Z3521⟩,⟨⟨(R u84 Z945 84),Z5423,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1758,Z6260,Z1758,Z1758⟩,Z2719,Z3763⟩⟩,⟨⟨⟨Z290,(R (R Z4719 u63 63) u127 127),Z290,Z290⟩,⟨(R u71 Z1161 71),Z5660,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u7 Z1992 7),Z6584,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u121 Z2949 121)⟩,⟨⟨(R u74 Z489 74),(R (R Z4951 u63 63) u127 127),(R u74 Z489 74),(R u74 Z489 74)⟩,⟨Z1353,(R (R Z5787 u63 63) u127 127),Z1353,Z1353⟩,⟨(R u107 (R u99 Z2226 99) 107),Z7001,(R u107 (R u99 Z2226 99) 107),(R u107 (R u99 Z2226 99) 107)⟩,Z3328⟩,⟨⟨(R u80 (R Z805 u79 79) 80),Z5316,(R u80 (R Z805 u79 79) 80),(R u80 (R Z805 u79 79) 80)⟩,⟨(R (R Z1603 u79 79) u127 127),Z6012,(R (R Z1603 u79 79) u127 127),(R (R Z1603 u79 79) u127 127)⟩,⟨(R u121 Z2544 121),(R (R Z7765 u28 28) u108 108),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3570⟩,⟨⟨(R u116 (R u84 Z1006 84) 116),Z5467,(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨Z1818,Z6368,Z1818,Z1818⟩,Z2767,Z3824⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3830,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u116 (R u84 Z1011 84) 116),Z5488,(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨(R u99 Z1845 99),Z6384,(R u99 Z1845 99),(R u99 Z1845 99)⟩,(R u126 Z2803 126)⟩,⟨⟨(R Z295 u69 69),Z4768,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u71 Z1171 71),Z5668,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u71 Z2012 71),Z6600,(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u121 Z2954 121)⟩,⟨⟨Z514,Z4995,Z514,Z514⟩,⟨Z1372,Z5828,Z1372,Z1372⟩,⟨Z2254,(R Z7248 u28 28),Z2254,Z2254⟩,Z3341⟩,⟨⟨Z811,Z5325,Z811,Z811⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),Z6026,(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2556,(R Z7787 u108 108),Z2556,Z2556⟩,Z3596⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3876,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1054,(R (R Z5531 u63 63) u127 127),Z1054,Z1054⟩,⟨Z1897,(R Z6436 u108 108),Z1897,Z1897⟩,(R Z2851 u63 63)⟩,⟨⟨(R u7 Z337 7),Z4822,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u84 Z1209 84),(R (R Z5706 u63 63) u127 127),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2054,(R Z6692 u108 108),Z2054,Z2054⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨(R u80 (R u74 Z584 74) 80),Z5200,(R u80 (R u74 Z584 74) 80),(R u80 (R u74 Z584 74) 80)⟩,⟨Z1424,(R (R Z5851 u63 63) u127 127),Z1424,Z1424⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z7578 u28 28),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3386⟩,⟨⟨Z882,Z5365,Z882,Z882⟩,⟨(R u65 Z1692 65),Z6068,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R Z2635 u52 52),Z3670⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4251 u63 63) u127 127),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1088,Z5581,Z1088,Z1088⟩,⟨Z1924,Z6492,Z1924,Z1924⟩,(R (R Z2902 u54 54) u64 64)⟩,⟨⟨(R u1 Z398 1),(R (R Z4858 u63 63) u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1232,(R (R Z5742 u63 63) u127 127),Z1232,Z1232⟩,⟨Z2076,(R Z6835 u108 108),Z2076,Z2076⟩,(R u116 Z3102 116)⟩,⟨⟨(R (R Z649 u69 69) u79 79),Z5247,(R (R Z649 u69 69) u79 79),(R (R Z649 u69 69) u79 79)⟩,⟨Z1458,(R (R Z5871 u63 63) u127 127),Z1458,Z1458⟩,⟨(R (R Z2427 u43 43) u63 63),Z7652,(R (R Z2427 u43 43) u63 63),(R (R Z2427 u43 43) u63 63)⟩,Z3488⟩,⟨⟨Z908,(R (R Z5402 u63 63) u127 127),Z908,Z908⟩,⟨Z1740,Z6212,Z1740,Z1740⟩,(R u116 Z2703 116),Z3729⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4647 u63 63) u127 127),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1132 7),Z5638,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1966,(R Z6548 u28 28),Z1966,Z1966⟩,(R u116 Z2923 116)⟩,⟨⟨(R u74 Z478 74),(R (R Z4897 u63 63) u127 127),(R u74 Z478 74),(R u74 Z478 74)⟩,⟨Z1282,(R (R Z5773 u63 63) u127 127),Z1282,Z1282⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z6961 u28 28),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,(R u126 Z3304 126)⟩,⟨⟨(R u7 Z723 7),Z5296,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1553,Z5984,Z1553,Z1553⟩,⟨(R (R Z2501 u108 108) u110 110),(R Z7740 u28 28),(R (R Z2501 u108 108) u110 110),(R (R Z2501 u108 108) u110 110)⟩,Z3533⟩,⟨⟨Z958,(R (R Z5442 u63 63) u127 127),Z958,Z958⟩,⟨Z1763,(R Z6280 u108 108),Z1763,Z1763⟩,(R (R Z2740 u54 54) u61 61),Z3783⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3858,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u116 (R u84 Z1015 84) 116),Z5494,(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨(R u99 Z1851 99),Z6400,(R u99 Z1851 99),(R u99 Z1851 99)⟩,(R u126 Z2812 126)⟩,⟨⟨(R u7 Z302 7),Z4776,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1177,Z5683,Z1177,Z1177⟩,⟨(R u71 Z2019 71),Z6620,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u121 Z2959 121)⟩,⟨⟨(R u107 Z523 107),Z5038,(R u107 Z523 107),(R u107 Z523 107)⟩,⟨Z1379,(R (R Z5834 u63 63) u127 127),Z1379,Z1379⟩,⟨Z2258,(R Z7357 u28 28),Z2258,Z2258⟩,Z3355⟩,⟨⟨(R u1 Z825 1),(R (R Z5339 u63 63) u127 127),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u80 Z1638 80),Z6040,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R Z2585 u54 54),(R Z7814 u108 108),(R Z2585 u54 54),(R Z2585 u54 54)⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3881,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1062,(R (R Z5541 u63 63) u127 127),Z1062,Z1062⟩,⟨Z1902,Z6450,Z1902,Z1902⟩,Z2863⟩,⟨⟨(R u7 Z344 7),Z4836,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u84 Z1215 84),Z5713,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2059,Z6723,Z2059,Z2059⟩,(R u57 Z3022 57)⟩,⟨⟨Z609,Z5212,Z609,Z609⟩,⟨(R u84 Z1428 84),Z5855,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2332,(R Z7592 u28 28),Z2332,Z2332⟩,Z3425⟩,⟨⟨(R Z888 u20 20),Z5375,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u99 (R u65 Z1700 65) 99),Z6082,(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,(R u116 Z2646 116),Z3689⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z4419 u63 63) u127 127),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R (R Z1102 u30 30) u54 54),(R (R Z5586 u63 63) u127 127),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1937,Z6502,Z1937,Z1937⟩,Z2908⟩,⟨⟨(R u74 (R u65 Z422 65) 74),Z4865,(R u74 (R u65 Z422 65) 74),(R u74 (R u65 Z422 65) 74)⟩,⟨(R u57 Z1244 57),Z5748,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2080,(R Z6843 u28 28),Z2080,Z2080⟩,(R u126 (R u121 Z3156 121) 126)⟩,⟨⟨(R (R (R (R Z675 u10 10) u16 16) u30 30) u46 46),Z5256,(R (R (R (R Z675 u10 10) u16 16) u30 30) u46 46),(R (R (R (R Z675 u10 10) u16 16) u30 30) u46 46)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5930,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u107 Z2438 107),(R (R Z7693 u28 28) u108 108),(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z3498⟩,⟨⟨Z917,Z5410,Z917,Z917⟩,⟨Z1749,Z6232,Z1749,Z1749⟩,(R u116 (R u84 Z2707 84) 116),Z3739⟩⟩,⟨⟨⟨Z268,Z4679,Z268,Z268⟩,⟨(R u7 Z1141 7),(R (R Z5646 u63 63) u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z1974 u110 110),(R Z6558 u28 28),(R Z1974 u110 110),(R Z1974 u110 110)⟩,(R u57 Z2939 57)⟩,⟨⟨(R u74 Z482 74),(R (R Z4902 u63 63) u127 127),(R u74 Z482 74),(R u74 Z482 74)⟩,⟨(R (R (R Z1314 u10 10) u28 28) u30 30),(R (R Z5778 u63 63) u127 127),(R (R (R Z1314 u10 10) u28 28) u30 30),(R (R (R Z1314 u10 10) u28 28) u30 30)⟩,⟨Z2138,Z6987,Z2138,Z2138⟩,Z3318⟩,⟨⟨(R u80 Z797 80),Z5305,(R u80 Z797 80),(R u80 Z797 80)⟩,⟨(R Z1579 u63 63),(R Z5992 u28 28),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R u57 Z2515 57),(R Z7745 u28 28),(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3547⟩,⟨⟨(R u84 Z999 84),Z5450,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u107 (R u99 Z1796 99) 107),Z6352,(R u107 (R u99 Z1796 99) 107),(R u107 (R u99 Z1796 99) 107)⟩,Z2748,Z3803⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3862,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1032,(R (R Z5505 u63 63) u127 127),Z1032,Z1032⟩,⟨(R u116 Z1863 116),(R Z6410 u28 28),(R u116 Z1863 116),(R u116 Z1863 116)⟩,(R u126 Z2818 126)⟩,⟨⟨(R u7 Z316 7),Z4787,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1197,(R (R Z5692 u63 63) u127 127),Z1197,Z1197⟩,⟨Z2030,(R Z6660 u108 108),Z2030,Z2030⟩,(R u121 Z2963 121)⟩,⟨⟨Z546,Z5047,Z546,Z546⟩,⟨Z1389,Z5841,Z1389,Z1389⟩,⟨Z2262,(R Z7518 u108 108),Z2262,Z2262⟩,Z3373⟩,⟨⟨(R u65 Z847 65),Z5350,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u80 Z1642 80),Z6052,(R u80 Z1642 80),(R u80 Z1642 80)⟩,(R u116 Z2598 116),Z3617⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4203,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1072 u69 69),(R (R Z5550 u63 63) u127 127),(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨Z1909,Z6457,Z1909,Z1909⟩,Z2874⟩,⟨⟨(R u71 Z364 71),Z4842,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u84 Z1221 84),Z5730,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2067,(R Z6808 u28 28),Z2067,Z2067⟩,(R u121 (R u107 Z3058 107) 121)⟩,⟨⟨Z623,(R (R Z5221 u63 63) u127 127),Z623,Z623⟩,⟨(R u84 Z1434 84),Z5860,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R Z2342 u110 110),Z7597,(R Z2342 u110 110),(R Z2342 u110 110)⟩,Z3443⟩,⟨⟨Z897,Z5380,Z897,Z897⟩,⟨Z1712,Z6100,Z1712,Z1712⟩,(R u116 Z2694 116),Z3696⟩⟩,⟨⟨⟨(R u84 Z181 84),(R (R Z4511 u63 63) u127 127),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1112,Z5606,Z1112,Z1112⟩,⟨(R (R Z1950 u46 46) u54 54),Z6516,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,Z2912⟩,⟨⟨(R u65 Z431 65),(R (R Z4882 u63 63) u127 127),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 Z1268 121),(R (R Z5752 u63 63) u127 127),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u57 Z2089 57),Z6848,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u126 Z3197 126)⟩,⟨⟨(R u80 (R u74 Z679 74) 80),(R (R Z5267 u63 63) u127 127),(R u80 (R u74 Z679 74) 80),(R u80 (R u74 Z679 74) 80)⟩,⟨Z1485,Z5962,Z1485,Z1485⟩,⟨(R (R Z2475 u46 46) u64 64),Z7704,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3505⟩,⟨⟨(R Z942 u20 20),Z5415,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1755,Z6252,Z1755,Z1755⟩,(R u116 (R u84 Z2711 84) 116),Z3756⟩⟩,⟨⟨⟨Z287,(R (R Z4707 u63 63) u127 127),Z287,Z287⟩,⟨(R u7 Z1148 7),(R (R Z5651 u63 63) u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u7 Z1981 7),Z6572,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u57 Z2946 57)⟩,⟨⟨(R u74 Z486 74),(R (R Z4936 u63 63) u127 127),(R u74 Z486 74),(R u74 Z486 74)⟩,⟨(R Z1336 u94 94),Z5784,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R (R Z2162 u10 10) u46 46),(R Z6996 u28 28),(R (R Z2162 u10 10) u46 46),(R (R Z2162 u10 10) u46 46)⟩,Z3323⟩,⟨⟨(R u80 Z801 80),(R (R Z5311 u63 63) u127 127),(R u80 Z801 80),(R u80 Z801 80)⟩,⟨Z1590,Z6006,Z1590,Z1590⟩,⟨(R u121 Z2538 121),(R Z7760 u28 28),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3564⟩,⟨⟨(R u116 (R u84 Z1003 84) 116),Z5459,(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨(R u107 (R u99 Z1805 99) 107),Z6360,(R u107 (R u99 Z1805 99) 107),(R u107 (R u99 Z1805 99) 107)⟩,Z2761,Z3818⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3868,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1049,Z5517,Z1049,Z1049⟩,⟨Z1888,Z6428,Z1888,Z1888⟩,Z2832⟩,⟨⟨(R u71 Z332 71),Z4797,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1204 u20 20),(R (R Z5701 u63 63) u127 127),(R Z1204 u20 20),(R Z1204 u20 20)⟩,⟨Z2047,(R Z6676 u108 108),Z2047,Z2047⟩,(R u62 (R u57 Z2970 57) 62)⟩,⟨⟨(R u74 Z575 74),Z5054,(R u74 Z575 74),(R u74 Z575 74)⟩,⟨Z1393,(R (R Z5846 u63 63) u127 127),Z1393,Z1393⟩,⟨Z2306,(R Z7535 u108 108),Z2306,Z2306⟩,Z3380⟩,⟨⟨(R u65 Z854 65),Z5356,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1654 u94 94),(R Z6061 u28 28),(R Z1654 u94 94),(R Z1654 u94 94)⟩,Z2613,Z3661⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z4227,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨Z1076,(R (R Z5571 u63 63) u127 127),Z1076,Z1076⟩,⟨(R Z1920 u69 69),Z6476,(R Z1920 u69 69),(R Z1920 u69 69)⟩,Z2878⟩,⟨⟨(R u80 (R u71 Z368 71) 80),Z4847,(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨(R u84 Z1225 84),Z5736,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2071,Z6821,Z2071,Z2071⟩,(R (R Z3092 u52 52) u64 64)⟩,⟨⟨Z635,Z5233,Z635,Z635⟩,⟨Z1439,(R (R Z5865 u63 63) u127 127),Z1439,Z1439⟩,⟨Z2401,(R Z7608 u108 108),Z2401,Z2401⟩,Z3452⟩,⟨⟨(R u84 Z903 84),Z5395,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1724,Z6188,Z1724,Z1724⟩,(R u116 Z2698 116),Z3712⟩⟩,⟨⟨⟨(R Z189 u67 67),(R (R Z4587 u63 63) u127 127),(R Z189 u67 67),(R Z189 u67 67)⟩,⟨(R Z1126 u94 94),(R (R Z5616 u63 63) u127 127),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z1956,Z6532,Z1956,Z1956⟩,(R u116 Z2917 116)⟩,⟨⟨(R u74 Z472 74),Z4886,(R u74 Z472 74),(R u74 Z472 74)⟩,⟨(R u121 Z1276 121),Z5769,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u121 Z2117 121),Z6920,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u126 (R (R Z3210 u94 94) u110 110) 126)⟩,⟨⟨(R u7 Z716 7),(R (R Z5276 u63 63) u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1496 u94 94),Z5976,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2488,(R Z7729 u108 108),Z2488,Z2488⟩,Z3522⟩,⟨⟨(R u84 Z947 84),Z5427,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1759,Z6264,Z1759,Z1759⟩,Z2731,Z3776⟩⟩,⟨⟨⟨Z291,(R (R Z4725 u63 63) u127 127),Z291,Z291⟩,⟨(R u71 Z1163 71),Z5661,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u7 Z1993 7),(R Z6586 u108 108),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u121 Z2950 121)⟩,⟨⟨(R u74 Z490 74),Z4973,(R u74 Z490 74),(R u74 Z490 74)⟩,⟨Z1355,(R (R Z5788 u63 63) u127 127),Z1355,Z1355⟩,⟨(R u107 (R u99 Z2232 99) 107),Z7004,(R u107 (R u99 Z2232 99) 107),(R u107 (R u99 Z2232 99) 107)⟩,Z3331⟩,⟨⟨(R u80 (R Z806 u79 79) 80),Z5317,(R u80 (R Z806 u79 79) 80),(R u80 (R Z806 u79 79) 80)⟩,⟨(R (R Z1604 u79 79) u127 127),(R Z6014 u108 108),(R (R Z1604 u79 79) u127 127),(R (R Z1604 u79 79) u127 127)⟩,⟨(R u121 Z2547 121),Z7770,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3589⟩,⟨⟨(R u84 Z1007 84),Z5468,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1829,Z6370,Z1829,Z1829⟩,Z2769,Z3825⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31785 ok31785)
