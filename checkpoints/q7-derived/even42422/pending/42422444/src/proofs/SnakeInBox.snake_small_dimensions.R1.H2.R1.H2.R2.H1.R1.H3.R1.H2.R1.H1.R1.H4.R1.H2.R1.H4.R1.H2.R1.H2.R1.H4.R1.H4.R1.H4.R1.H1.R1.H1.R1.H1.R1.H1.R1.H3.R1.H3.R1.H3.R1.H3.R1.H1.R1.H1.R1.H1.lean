import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1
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
private def s20405 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 116554004594740) (lf 57349) (lf 57349)) (node (lf 11068262641749675245580) (lf 137999447277600) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 123710025195679) (lf 6125057710773940551712) (lf 123710025195679) (lf 123710025195679)) (lf 3457383)) (node (node (lf 1187975) (lf 119860995244116) (lf 1187975) (lf 1187975)) (node (lf 1564735) (lf 138003608961118) (lf 1564735) (lf 1564735)) (node (lf 15772442827) (lf 118759604551728) (lf 15772442827) (lf 15772442827)) (lf 13422878792)) (node (node (lf 18143619768329) (lf 9150611991234194735176) (lf 18143619768329) (lf 18143619768329)) (node (lf 48933703852101) (lf 87966299193352) (lf 48933703852101) (lf 48933703852101)) (lf 1121531563521802424) (lf 12214255640)) (node (node (lf 15101075617) (lf 138001460477960) (lf 15101075617) (lf 15101075617)) (node (lf 1098997070629994644) (lf 7969669061156398088212) (lf 1098997070629994644) (lf 1098997070629994644)) (lf 3195179) (lf 8412535047308448284716))) (node (node (node (lf 1335435) (lf 1117015860944044084) (lf 1335435) (lf 1335435)) (node (lf 4228243495) (lf 1130514568150859812) (lf 4228243495) (lf 4228243495)) (node (lf 15101313240) (lf 999900283084193824) (lf 15101313240) (lf 15101313240)) (lf 3539321)) (node (node (lf 2214731789) (lf 136354072559706) (lf 2214731789) (lf 2214731789)) (node (lf 106115691421881) (lf 1130525565817438282) (lf 106115691421881) (lf 106115691421881)) (node (lf 811091) (lf 111063023091786) (lf 811091) (lf 811091)) (lf 1106046)) (node (node (lf 981871590588432522) (lf 1008926169741606998) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 8634058124478159274122) (lf 91264834125832) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 3187075) (lf 16643981336)) (node (node (lf 8338730055520019054755) (lf 137998104920076) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 53332287348761) (lf 101165002522644) (lf 53332287348761) (lf 53332287348761)) (lf 3350935) (lf 9150449846254446313516))) (node (node (node (lf 11074183301) (lf 7822320307239519846454) (lf 11074183301) (lf 11074183301)) (node (lf 12282388627) (lf 1130514568285077542) (lf 12282388627) (lf 12282388627)) (node (lf 1876069) (lf 855785095276511268) (lf 1876069) (lf 1876069)) (lf 9060401163)) (node (node (lf 5570224147) (lf 900825487046672448) (lf 5570224147) (lf 5570224147)) (node (lf 1613893) (lf 738671705165299720) (lf 1613893) (lf 1613893)) (lf 1859795) (lf 1008922873824018516)) (node (node (lf 1302559) (lf 9150593986731289870426) (lf 1302559) (lf 1302559)) (node (lf 1827023) (lf 111063023042568) (lf 1827023) (lf 1827023)) (lf 3162383) (lf 1008922871206674456)) (node (node (lf 3691307043) (lf 1130496975025029142) (lf 3691307043) (lf 3691307043)) (node (lf 136904298930389) (lf 6125057705276382412822) (lf 136904298930389) (lf 136904298930389)) (lf 3195211) (lf 8265123224305089069100))) (node (node (node (lf 614411) (lf 12885606464) (lf 614411) (lf 614411)) (node (lf 7010591510958326464662) (lf 134702925594672) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1892519) (lf 101166210400294) (lf 1892519) (lf 1892519)) (lf 100064618266676)) (node (node (lf 116558232961156) (lf 9150639008433912496192) (lf 116558232961156) (lf 116558232961156)) (node (lf 8412670170696942895236) (lf 82468740972552) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 8523800679) (lf 900814488306286616)) (node (node (lf 12819095707) (lf 137998775795720) (lf 12819095707) (lf 12819095707)) (node (lf 51133264076869) (lf 666609715362562060) (lf 51133264076869) (lf 51133264076869)) (lf 3162395) (lf 1117015860944044056)) (node (node (lf 162730942431240) (lf 1130491477735243802) (lf 162730942431240) (lf 162730942431240)) (node (lf 122610245001371) (lf 882806692101259286) (lf 122610245001371) (lf 122610245001371)) (lf 3277145) (lf 15033172020)))) (node (node (node (node (lf 548883) (lf 1117009263874179124) (lf 548883) (lf 548883)) (node (lf 103915460059277) (lf 1103473179177041956) (lf 103915460059277) (lf 103915460059277)) (node (lf 1008928926708908190) (lf 7969732118148251156512) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3457387)) (node (node (lf 1302667) (lf 128657088397396) (lf 1302667) (lf 1302667)) (node (lf 106115691372719) (lf 1130525565012131902) (lf 106115691372719) (lf 106115691372719)) (node (lf 7315742765) (lf 118753161953328) (lf 7315742765) (lf 7315742765)) (lf 1106006)) (node (node (lf 48930482233365) (lf 1008922871206690900) (lf 48930482233365) (lf 48930482233365)) (node (lf 12101460473106039078920) (lf 765702099425329160) (lf 12101460473106039078920) (lf 12101460473106039078920)) (lf 1007707) (lf 1008906378532012056)) (node (node (lf 2886000675) (lf 134703730999304) (lf 2886000675) (lf 2886000675)) (node (lf 47834326425623) (lf 7969714097152671875092) (lf 47834326425623) (lf 47834326425623)) (lf 3522861) (lf 11543429164))) (node (node (node (lf 7158066364012550996100) (lf 136347898544180) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12819226791) (lf 1103503965503078436) (lf 12819226791) (lf 12819226791)) (node (lf 1859683) (lf 972865486348402720) (lf 1859683) (lf 1859683)) (lf 3416479)) (node (node (lf 3288473609) (lf 128657893703776) (lf 3288473609) (lf 3288473609)) (node (lf 106115624304800) (lf 666609712007053320) (lf 106115624304800) (lf 106115624304800)) (node (lf 2023669) (lf 999917876880851032) (lf 2023669) (lf 2023669)) (lf 1026926277217255488)) (node (node (lf 10403094669) (lf 1026943867054456918) (lf 10403094669) (lf 10403094669)) (node (lf 1654924) (lf 101166478606344) (lf 1654924) (lf 1654924)) (lf 3260675) (lf 981890277923356696)) (node (node (lf 6778363941) (lf 1130494775867523092) (lf 6778363941) (lf 6778363941)) (node (lf 53332287332425) (lf 882786896194338836) (lf 53332287332425) (lf 53332287332425)) (lf 3547567) (lf 9150485875051465343020))) (node (node (node (lf 73735) (lf 8412616117599299239990) (lf 73735) (lf 73735)) (node (lf 1387172460461588500) (lf 1103503965637296166) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 107598678076771388835266596) (lf 999900283352629284) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 196619)) (node (node (lf 14161191059) (lf 1008911876090413120) (lf 14161191059) (lf 14161191059)) (node (lf 97926681115941660810297348) (lf 882786895388639240) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 991349) (lf 123154362794070)) (node (node (lf 6375612447) (lf 1117015861346893920) (lf 6375612447) (lf 6375612447)) (node (lf 12396644407632502259728) (lf 104458302767112) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 3293455) (lf 116556688949272)) (node (node (lf 88859811120685952352403462) (lf 138001058545686) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 123159866671304) (lf 7969732112650693017622) (lf 123159866671304) (lf 123159866671304)) (lf 3244369) (lf 9150611975841031946284))) (node (node (node (lf 1663115) (lf 136352327729216) (lf 1663115) (lf 1663115)) (node (lf 9076653869361651826838) (lf 138002265882672) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1892553) (lf 999900283486847014) (lf 1892553) (lf 1892553)) (lf 9328836660)) (node (node (lf 84022336846697872777953286) (lf 9150539933640156676168) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 56630687883331) (lf 747682203089190920) (lf 56630687883331) (lf 56630687883331)) (lf 7986667575) (lf 1008900880973791256)) (node (node (lf 14966841503) (lf 137999446966280) (lf 14966841503) (lf 14966841503)) (node (lf 102762974726248130400632900) (lf 7969732107153134878732) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 3293467) (lf 819749693805723692)) (node (node (lf 90068884478223274941366282) (lf 138001058578458) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1126020317460381850) (lf 855766397270605846) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3178845) (lf 16643981364)))) (node (node (node (node (lf 1138821) (lf 125351037157428) (lf 1138821) (lf 1138821)) (node (lf 846771849111306380) (lf 134701180649508) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 53332690018385) (lf 747685504442744864) (lf 53332690018385) (lf 53332690018385)) (lf 3391859)) (node (node (lf 1433735) (lf 15033172054) (lf 1433735) (lf 1433735)) (node (lf 105565935485086) (lf 1103500669115629636) (lf 105565935485086) (lf 105565935485086)) (node (lf 1925295) (lf 972881985465417790) (lf 1925295) (lf 1925295)) (lf 15301640199)) (node (node (lf 1269787) (lf 116556688965716) (lf 1269787) (lf 1269787)) (node (lf 58829979607107) (lf 909817289648668680) (lf 58829979607107) (lf 58829979607107)) (lf 1711434936395595868) (lf 13422362648)) (node (node (lf 11476967587) (lf 134704670638088) (lf 11476967587) (lf 11476967587)) (node (lf 103367511432038939215151126) (lf 7969732111551181389844) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3424565) (lf 126455380754476))) (node (node (node (lf 1409392645) (lf 119858981978166) (lf 1409392645) (lf 1409392645)) (node (lf 4362477615) (lf 137999849750566) (lf 4362477615) (lf 4362477615)) (node (lf 15772459235) (lf 747687703466000420) (lf 15772459235) (lf 15772459235)) (lf 3539325)) (node (node (lf 5436219409) (lf 128658162139236) (lf 5436219409) (lf 5436219409)) (node (lf 5033730115) (lf 747674506507681800) (lf 5033730115) (lf 5033730115)) (node (lf 2007219) (lf 972885277557784644) (lf 2007219) (lf 2007219)) (lf 954873081225707592)) (node (node (lf 12684894357) (lf 1117018059967332438) (lf 12684894357) (lf 12684894357)) (node (lf 5436465227) (lf 4698013704) (lf 5436465227) (lf 5436465227)) (lf 3178761) (lf 109956934729752)) (node (node (lf 125905692565637) (lf 1130507970007253012) (lf 125905692565637) (lf 125905692565637)) (node (lf 48933972287513) (lf 999880487445512212) (lf 48933972287513) (lf 48933972287513)) (lf 3342661) (lf 8265096202707324796972))) (node (node (node (lf 1237127) (lf 954863182332723254) (lf 1237127) (lf 1237127)) (node (lf 11437512780695877238806) (lf 138001058709546) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 15369543845) (lf 999889283538616356) (lf 15369543845) (lf 15369543845)) (lf 119855827861528)) (node (node (lf 7748434236364146507923) (lf 8412697187890150195264) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 14295834821) (lf 972858889278226440) (lf 14295834821) (lf 14295834821)) (lf 2040053) (lf 119855828156506)) (node (node (lf 4228112407) (lf 16845283336) (lf 4228112407) (lf 4228112407)) (node (lf 6107603027) (lf 107757508788232) (lf 6107603027) (lf 6107603027)) (lf 3227925) (lf 126450683002904)) (node (node (lf 1035923583015338118) (lf 137998776188950) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1117015867454554312) (lf 747680006884605974) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 3424597) (lf 12214255668))) (node (node (node (lf 11611021453) (lf 119860189937736) (lf 11611021453) (lf 11611021453)) (node (lf 136352328261814) (lf 134705073340464) (lf 136352328261814) (lf 136352328261814)) (node (lf 16711983305) (lf 972868784883286054) (lf 16711983305) (lf 16711983305)) (lf 864791193073483830)) (node (node (lf 819742003734659206) (lf 1117002666804428872) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 98531217821735768159698950) (lf 999883785980035080) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 1693419988264583256) (lf 94566456066072)) (node (node (lf 10625612834976808763408) (lf 134701314785288) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 102762974726248130400518164) (lf 855785093665898508) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 3277089) (lf 954857684640104492)) (node (node (lf 1053937981860438154) (lf 137999044706330) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 1567305453124927572) (lf 972859988790263830) (lf 1567305453124927572) (lf 1567305453124927572)) (lf 3514795) (lf 1026926274868150324)))) (node (node (node (node (lf 1204359) (lf 1117012562409111604) (lf 1204359) (lf 1204359)) (node (lf 3288719399) (lf 1103486373316771876) (lf 3288719399) (lf 3288719399)) (node (lf 12986944728738600517712) (lf 972865486348222496) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3424633)) (node (node (lf 1695919) (lf 1032278) (lf 1695919) (lf 1695919)) (node (lf 35738356162593) (lf 16844980294) (lf 35738356162593) (lf 35738356162593)) (node (lf 974947) (lf 111063023042630) (lf 974947) (lf 974947)) (lf 15704342539)) (node (node (lf 10671579283) (lf 9150593983432754987092) (lf 10671579283) (lf 10671579283)) (node (lf 15772278987) (lf 765703198936973320) (lf 15772278987) (lf 15772278987)) (lf 1720444884832141406) (lf 15033171992)) (node (node (lf 12013854883) (lf 1130484879725854732) (lf 12013854883) (lf 12013854883)) (node (lf 66526426882133) (lf 101165002260500) (lf 66526426882133) (lf 66526426882133)) (lf 3359031) (lf 864785692227010604))) (node (node (node (lf 4630683653) (lf 128655075131446) (lf 4630683653) (lf 4630683653)) (node (lf 3691421747) (lf 1130507971215212582) (lf 3691421747) (lf 3691421747)) (node (lf 15504007363) (lf 90164651491364) (lf 15504007363) (lf 15504007363)) (lf 3441023)) (node (node (lf 1812111379) (lf 15436071014) (lf 1812111379) (lf 1812111379)) (node (lf 14161584323) (lf 76970511663112) (lf 14161584323) (lf 14161584323)) (node (lf 2023603) (lf 999917870841004102) (lf 2023603) (lf 2023603)) (lf 1035937874518523976)) (node (node (lf 103364831690900) (lf 1117021358502264918) (lf 103364831690900) (lf 103364831690900)) (node (lf 6375989323) (lf 122052099309576) (lf 6375989323) (lf 6375989323)) (lf 3178765) (lf 1117002666804314136)) (node (node (lf 125355399856260) (lf 1103472078725873686) (lf 125355399856260) (lf 125355399856260)) (node (lf 66526963769369) (lf 720658406972850198) (lf 66526963769369) (lf 66526963769369)) (lf 3260743) (lf 981879282807259180))) (node (node (node (lf 79791760533807327459983364) (lf 1116992771199778870) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 101717107859607) (lf 138000118448170) (lf 101717107859607) (lf 101717107859607)) (node (lf 65427854647335) (lf 91264834207782) (lf 65427854647335) (lf 65427854647335)) (lf 136348502523928)) (node (node (lf 46732801122309) (lf 9150593972437638709312) (lf 46732801122309) (lf 46732801122309)) (node (lf 15369674949) (lf 82466593488904) (lf 15369674949) (lf 15369674949)) (lf 8523817079) (lf 126452897923174)) (node (node (lf 10805829783) (lf 134700106678280) (lf 10805829783) (lf 10805829783)) (node (lf 14295916691) (lf 122052099489800) (lf 14295916691) (lf 14295916691)) (lf 3227927) (lf 1117012562409111576)) (node (node (lf 3288653833) (lf 1103500666028621846) (lf 3288653833) (lf 3288653833)) (node (lf 104576584825608357357961290) (lf 82468070096918) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3359063) (lf 13422362676))) (node (node (node (lf 1417357) (lf 128656283091016) (lf 1417357) (lf 1417357)) (node (lf 16644571321) (lf 16845832262) (lf 16644571321) (lf 16644571321)) (node (lf 13355992207901063921738) (lf 972870983906361386) (lf 13355992207901063921738) (lf 13355992207901063921738)) (lf 1035927978913873974)) (node (node (lf 819742003734659206) (lf 981894678385999944) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 40136939708425) (lf 101165807435784) (lf 40136939708425) (lf 40136939708425)) (lf 16712130777) (lf 5771788312)) (node (node (lf 12953329823) (lf 16844718088) (lf 12953329823) (lf 12953329823)) (node (lf 119311307415701) (lf 6124994653782087483412) (lf 119311307415701) (lf 119311307415701)) (lf 3309863) (lf 1116987273641361452)) (node (node (lf 26941055131685) (lf 1130496975696117792) (lf 26941055131685) (lf 26941055131685)) (node (lf 69825498701911) (lf 101165405093914) (lf 69825498701911) (lf 69825498701911)) (lf 3457381) (lf 981894675969933364))))) (node (node (node (node (node (lf 90117) (lf 1008922871206674484) (lf 90117) (lf 90117)) (node (lf 11068532857727317475340) (lf 137999447359520) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 123160269373646) (lf 738678303040503840) (lf 123160269373646) (lf 123160269373646)) (lf 3359083)) (node (node (lf 1302673) (lf 123159530176596) (lf 1302673) (lf 1302673)) (node (lf 69823350956087) (lf 138001460543550) (lf 69823350956087) (lf 69823350956087)) (node (lf 15772246187) (lf 107756837699632) (lf 15772246187) (lf 15772246187)) (lf 13422362635)) (node (node (lf 48930482233367) (lf 1026930674659786824) (lf 48930482233367) (lf 48930482233367)) (node (lf 44535120437257) (lf 972865486348091400) (lf 44535120437257) (lf 44535120437257)) (lf 2056315) (lf 900819985864507416)) (node (node (lf 1008911880453079184) (lf 138001863180296) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 52232775721031) (lf 8191029990041315360788) (lf 52232775721031) (lf 52232775721031)) (lf 3391789) (lf 105564659515436))) (node (node (node (lf 1335443) (lf 123153758814260) (lf 1335443) (lf 1335443)) (node (lf 11745452199) (lf 134701180911652) (lf 11745452199) (lf 11745452199)) (node (lf 123709958062240) (lf 882793492593016864) (lf 123709958062240) (lf 123709958062240)) (lf 3187075)) (node (node (lf 3288473613) (lf 14630764634) (lf 3288473613) (lf 3288473613)) (node (lf 106115691389089) (lf 134704670638160) (lf 106115691389089) (lf 106115691389089)) (node (lf 811059) (lf 972888582535184458) (lf 811059) (lf 811059)) (lf 1032203)) (node (node (lf 10805797013) (lf 1026940568519524438) (lf 10805797013) (lf 10805797013)) (node (lf 13624713357) (lf 972868784883023880) (lf 13624713357) (lf 13624713357)) (lf 3195139) (lf 1032216)) (node (node (lf 1351717) (lf 1130485979774369812) (lf 1351717) (lf 1351717)) (node (lf 66526426882121) (lf 972878684514615316) (lf 66526426882121) (lf 66526426882121)) (lf 3408193) (lf 864785694911365164))) (node (node (node (lf 13221666949) (lf 900819986804178998) (lf 13221666949) (lf 13221666949)) (node (lf 1387172460461703204) (lf 134701315129382) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 13134604257418382426180) (lf 101166076182564) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 94567060045848)) (node (node (lf 10134659219) (lf 954868679890862144) (lf 10134659219) (lf 10134659219)) (node (lf 55531042054213) (lf 747678904554258440) (lf 55531042054213) (lf 55531042054213)) (lf 1859763) (lf 1117009264881107028)) (node (node (lf 2214846491) (lf 1026940570264436826) (lf 2214846491) (lf 2214846491)) (node (lf 12396644407632502259728) (lf 12348686344) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 3211535) (lf 1026937269984591896)) (node (node (lf 3691372583) (lf 134700241125398) (lf 3691372583) (lf 3691372583)) (node (lf 136903762026697) (lf 6272631657866327261206) (lf 136903762026697) (lf 136903762026697)) (lf 3244363) (lf 8412697176895033917484))) (node (node (node (lf 1155211) (lf 119859653066816) (lf 1155211) (lf 1155211)) (node (lf 9076653869361651925158) (lf 138001460478000) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16577781927) (lf 909828290939273254) (lf 16577781927) (lf 16577781927)) (lf 1105972)) (node (node (lf 1237015) (lf 1116998269160849472) (lf 1237015) (lf 1237015)) (node (lf 47833655337027) (lf 972859988789870600) (lf 47833655337027) (lf 47833655337027)) (lf 8523800663) (lf 954857684640038936)) (node (node (lf 14966579355) (lf 134700509380616) (lf 14966579355) (lf 14966579355)) (node (lf 51133264076821) (lf 6051207673089068548108) (lf 51133264076821) (lf 51133264076821)) (lf 3195163) (lf 123153758814232)) (node (node (lf 1400875) (lf 1130494776270176282) (lf 1400875) (lf 1400875)) (node (lf 1126021967331868874) (lf 101165136740374) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 3359067) (lf 15301640244)))) (node (node (node (node (lf 548899) (lf 116556688949300) (lf 548899) (lf 548899)) (node (lf 103915460010125) (lf 1130494776941264932) (lf 103915460010125) (lf 103915460010125)) (node (lf 123160269275294) (lf 747685502295261216) (lf 123160269275294) (lf 123160269275294)) (lf 3285391)) (node (node (lf 1433739) (lf 136353669906516) (lf 1433739) (lf 1433739)) (node (lf 864796144030826654) (lf 134703328313412) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 7315693613) (lf 118753162035248) (lf 7315693613) (lf 7315693613)) (lf 704523)) (node (node (lf 48929945329673) (lf 1026937269984608340) (lf 48929945329673) (lf 48929945329673)) (node (lf 14564270277) (lf 90163174998024) (lf 14564270277) (lf 14564270277)) (lf 2056427) (lf 1053942375476805656)) (node (node (lf 3422871587) (lf 138002265882632) (lf 3422871587) (lf 3422871587)) (node (lf 52232641372183) (lf 828752501322055700) (lf 52232641372183) (lf 52232641372183)) (lf 3309873) (lf 119858310889516))) (node (node (node (lf 872488965) (lf 105565330604086) (lf 872488965) (lf 872488965)) (node (lf 1433767) (lf 1130525563267301412) (lf 1433767) (lf 1433767)) (node (lf 6913040483) (lf 8191327234213792120864) (lf 6913040483) (lf 6913040483)) (lf 3441021)) (node (node (lf 5435957257) (lf 136354475212896) (lf 5435957257) (lf 5435957257)) (node (lf 106115490054304) (lf 693631310173929480) (lf 106115490054304) (lf 106115490054304)) (node (lf 2056437) (lf 107757508804676) (lf 2056437) (lf 2056437)) (lf 1035933476472012864)) (node (node (lf 12684845205) (lf 1053965465221333078) (lf 12684845205) (lf 12684845205)) (node (lf 13557596300) (lf 93463186325512) (lf 13557596300) (lf 13557596300)) (lf 3318163) (lf 1026926274868150296)) (node (node (lf 6778429477) (lf 137998641790996) (lf 6778429477) (lf 6778429477)) (node (lf 66526963769429) (lf 909808493555925012) (lf 66526963769429) (lf 66526963769429)) (lf 3178821) (lf 900814491930394668))) (node (node (node (lf 188423) (lf 8633977046484216512566) (lf 188423) (lf 188423)) (node (lf 1499191) (lf 1130525563401519142) (lf 1499191) (lf 1499191)) (node (lf 13134604257418382180388) (lf 90165322760228) (lf 13134604257418382180388) (lf 13134604257418382180388)) (lf 109960223064088)) (node (node (lf 10403111059) (lf 1026926274868330560) (lf 10403111059) (lf 10403111059)) (node (lf 13490495683) (lf 81368558239752) (lf 13490495683) (lf 13490495683)) (lf 958565) (lf 126452897726550)) (node (node (lf 2080595991) (lf 1053967665586847844) (lf 2080595991) (lf 2080595991)) (node (lf 1513262256791027728) (lf 972881979022753800) (lf 1513262256791027728) (lf 1513262256791027728)) (lf 3326223) (lf 119852807929880)) (node (node (lf 100617059360931) (lf 1103486372377247766) (lf 100617059360931) (lf 100617059360931)) (node (lf 136354476007636) (lf 747680004737122326) (lf 136354476007636) (lf 136354476007636)) (lf 3342673) (lf 1026915281496997932))) (node (node (node (lf 1155085) (lf 12885934144) (lf 1155085) (lf 1155085)) (node (lf 9076653868811560468630) (lf 16442327088) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16711999689) (lf 882796791127900198) (lf 16711999689) (lf 16711999689)) (lf 136348502523956)) (node (node (lf 84023517438318590189256710) (lf 954873080621727816) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 56630687948871) (lf 84665616777224) (lf 56630687948871) (lf 56630687948871)) (lf 16712130743) (lf 1026915279751708696)) (node (node (lf 8191210140627843104918) (lf 134701180551176) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 102762974726248130400632852) (lf 828753600296828940) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 3178785) (lf 11543150636)) (node (node (lf 10994736874783047434250) (lf 1130507970409906202) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 6510321755) (lf 882787995034877974) (lf 6510321755) (lf 6510321755)) (lf 3318163) (lf 1032244)))) (node (node (node (node (lf 1204357) (lf 136347495612468) (lf 1204357) (lf 1204357)) (node (lf 103365704188044) (lf 137999715532836) (lf 103365704188044) (lf 103365704188044)) (node (lf 53332690018337) (lf 8191102054232423186464) (lf 53332690018337) (lf 53332690018337)) (lf 3252619)) (node (node (lf 1695879) (lf 15301640278) (lf 1695879) (lf 1695879)) (node (lf 864796144030826654) (lf 1130525565414785092) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1892559) (lf 999903583229689918) (lf 1892559) (lf 1892559)) (lf 15301640203)) (node (node (lf 1270031589404983306) (lf 8265123246295321624660) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 12175256455500754599946) (lf 90165322481672) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 2056381) (lf 14227767320)) (node (node (lf 12013838499) (lf 138003205521416) (lf 12013838499) (lf 12013838499)) (node (lf 1777753) (lf 828753600833699860) (lf 1777753) (lf 1777753)) (lf 3473717) (lf 128654404042796))) (node (node (node (lf 2483134469) (lf 123157516910646) (lf 2483134469) (lf 2483134469)) (node (lf 4362477613) (lf 134702523793446) (lf 4362477613) (lf 4362477613)) (node (lf 15369789635) (lf 7969741127546529169444) (lf 15369789635) (lf 15369789635)) (lf 3359103)) (node (node (lf 10805715085) (lf 136354743648356) (lf 10805715085) (lf 10805715085)) (node (lf 5570601027) (lf 765688905285599240) (lf 5570601027) (lf 5570601027)) (node (lf 2056439) (lf 999906875724660804) (lf 2056439) (lf 2056439)) (lf 109960223178824)) (node (node (lf 12684894349) (lf 125352782102614) (lf 12684894349) (lf 12684894349)) (node (lf 5436465223) (lf 111055640854536) (lf 5436465223) (lf 5436465223)) (lf 3211529) (lf 1008916274136809496)) (node (node (lf 94569074278532) (lf 137998641971220) (lf 94569074278532) (lf 94569074278532)) (node (lf 66526426865689) (lf 972858889278717972) (lf 66526426865689) (lf 66526426865689)) (lf 3162439) (lf 8412670155297269645356))) (node (node (node (lf 1368199) (lf 9150539923744552026166) (lf 1368199) (lf 1368199)) (node (lf 101717107957927) (lf 1130507971483648042) (lf 101717107957927) (lf 101717107957927)) (node (lf 1099004218327990436) (lf 828755801064947750) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 123154362794008)) (node (node (lf 1220629) (lf 8486484164185122619456) (lf 1220629) (lf 1220629)) (node (lf 15369576645) (lf 999880487445102600) (lf 15369576645) (lf 15369576645)) (lf 2007269) (lf 1117015861950873696)) (node (node (lf 6375596055) (lf 137999850315814) (lf 6375596055) (lf 6375596055)) (node (lf 6107619411) (lf 972885277557686280) (lf 6107619411) (lf 6107619411)) (lf 3277077) (lf 128649974693912)) (node (node (lf 1035927981531652230) (lf 1130514567211335702) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1794139) (lf 7969741119849947774998) (lf 1794139) (lf 1794139)) (lf 3473749) (lf 1026920777309929524))) (node (node (node (lf 1187981) (lf 123158724870216) (lf 1187981) (lf 1187981)) (node (lf 136352328261814) (lf 138003608223792) (lf 136352328261814) (lf 136352328261814)) (node (lf 2040009) (lf 972868784883367974) (lf 2040009) (lf 2040009)) (lf 900819990092513334)) (node (node (lf 86871553228934) (lf 109959619199048) (lf 86871553228934) (lf 86871553228934)) (node (lf 1646665) (lf 738678302235164680) (lf 1646665) (lf 1646665)) (lf 206716307161204) (lf 426008)) (node (node (lf 10625756950164884619280) (lf 137999849668616) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 119311307530437) (lf 101164465651724) (lf 119311307530437) (lf 119311307530437)) (lf 3326241) (lf 94563771777068)) (node (node (lf 1053936882281627786) (lf 1130522264061280282) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 1826911) (lf 999881586957221910) (lf 1826911) (lf 1826911)) (lf 3375461) (lf 1116998268757737524)))) (node (node (node (node (lf 1335431) (lf 119855223881780) (lf 1335431) (lf 1335431)) (node (lf 4228259887) (lf 1103489671851704356) (lf 4228259887) (lf 4228259887)) (node (lf 12986944728738600517664) (lf 101165807747104) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3449251)) (node (node (lf 7600842271574581133446) (lf 123159932829786) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 175926223028272) (lf 134704670638150) (lf 175926223028272) (lf 175926223028272)) (node (lf 974931) (lf 12348686406) (lf 974931) (lf 974931)) (lf 16644104312)) (node (node (lf 14698143899) (lf 1008922873220038740) (lf 14698143899) (lf 14698143899)) (node (lf 14698504387) (lf 91262686642184) (lf 14698504387) (lf 14698504387)) (lf 1720444884832141374) (lf 15301640216)) (node (node (lf 15235080355) (lf 1130493675819008012) (lf 15235080355) (lf 15235080355)) (node (lf 48934106603545) (lf 81368558469140) (lf 48934106603545) (lf 48934106603545)) (lf 3211583) (lf 8043645201829859950636))) (node (node (node (lf 10000375941) (lf 136351656640566) (lf 10000375941) (lf 10000375941)) (node (lf 3557187619) (lf 1130511269750145062) (lf 3557187619) (lf 3557187619)) (node (lf 15504007331) (lf 909817289648767012) (lf 15504007331) (lf 15504007331)) (lf 3506559)) (node (node (lf 5570207763) (lf 136355146301546) (lf 5570207763) (lf 5570207763)) (node (lf 14161633475) (lf 972854491231649800) (lf 14161633475) (lf 14161633475)) (node (lf 2056419) (lf 999917870841004112) (lf 2056419) (lf 2056419)) (lf 1117002667811340360)) (node (node (lf 103364831690892) (lf 128651317035094) (lf 103364831690892) (lf 103364831690892)) (node (lf 6375989319) (lf 104465953177608) (lf 6375989319) (lf 6375989319)) (lf 3195149) (lf 109959619084312)) (node (node (lf 1026915284114751620) (lf 1130493676490096662) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 66526426767385) (lf 828750302432985110) (lf 66526426767385) (lf 66526426767385)) (lf 3342663) (lf 1026915279752052780))) (node (node (node (lf 106507) (lf 981884782781349942) (lf 106507) (lf 106507)) (node (lf 135802102669479) (lf 1130525563669954602) (lf 135802102669479) (lf 135802102669479)) (node (lf 1612353544697692230) (lf 972868784883105830) (lf 1612353544697692230) (lf 1612353544697692230)) (lf 9060728856)) (node (node (lf 10182981044251920580612) (lf 1026926276613275712) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 14295801989) (lf 101165136265224) (lf 14295801989) (lf 14295801989)) (lf 8121147495) (lf 136348502573176)) (node (node (lf 12819112095) (lf 81372115009544) (lf 12819112095) (lf 12819112095)) (node (lf 14698569875) (lf 118753162035208) (lf 14698569875) (lf 14698569875)) (lf 3277079) (lf 1026943867054456856)) (node (node (lf 3288637449) (lf 1130522263792844822) (lf 3288637449) (lf 3288637449)) (node (lf 104576584825608357357961242) (lf 82468741185558) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3408215) (lf 14227767348))) (node (node (node (lf 385035) (lf 136352864600136) (lf 385035) (lf 385035)) (node (lf 12953559213) (lf 138002266783818) (lf 12953559213) (lf 12953559213)) (node (lf 13355992207901063921706) (lf 972878685991010346) (lf 13355992207901063921706) (lf 13355992207901063921706)) (lf 1116992772206690358)) (node (node (lf 18143619768341) (lf 8634085142770878251080) (lf 18143619768341) (lf 18143619768341)) (node (lf 48933703852103) (lf 882793492458504200) (lf 48933703852103) (lf 48933703852103)) (lf 16712130745) (lf 123151745187864)) (node (node (lf 15100813471) (lf 16443179016) (lf 15100813471) (lf 15100813471)) (node (lf 1098997070630109380) (lf 675621311187435540) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 3408169) (lf 94566456131628)) (node (node (lf 26941055131661) (lf 137999447097376) (lf 26941055131661) (lf 26941055131661)) (node (lf 52232909938767) (lf 101165405175834) (lf 52232909938767) (lf 52232909938767)) (lf 3539301) (lf 1026930672914726964))))) (node (node (node (node (node (lf 155653) (lf 1026937269984591924) (lf 155653) (lf 155653)) (node (lf 11068532859376786243596) (lf 1130522264463933472) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 1008928926708908190) (lf 828752502127362080) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3391851)) (node (node (lf 1433745) (lf 125358553464916) (lf 1433745) (lf 1433745)) (node (lf 11732417495893667069982) (lf 1130514569895690302) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 1126029114627145898) (lf 107757508788272) (lf 1126029114627145898) (lf 1126029114627145898)) (lf 14228185172)) (node (node (lf 48929945346057) (lf 1117002667207360584) (lf 48929945346057) (lf 48929945346057)) (node (lf 48933166948361) (lf 999887084514967560) (lf 48933166948361) (lf 48933166948361)) (lf 1040507) (lf 954863182198259736)) (node (node (lf 2617548835) (lf 16442245128) (lf 2617548835) (lf 2617548835)) (node (lf 52232775720983) (lf 828750302298767380) (lf 52232775720983) (lf 52232775720983)) (lf 3440941) (lf 109962706092076))) (node (node (node (lf 1597587) (lf 1117018059967332404) (lf 1597587) (lf 1597587)) (node (lf 12819226795) (lf 137999715794980) (lf 12819226795) (lf 12819226795)) (node (lf 15101313184) (lf 882793493264105504) (lf 15101313184) (lf 15101313184)) (lf 3219847)) (node (node (lf 5435957261) (lf 125359358771296) (lf 5435957261) (lf 5435957261)) (node (lf 106115557171361) (lf 138003608223824) (lf 106115557171361) (lf 106115557171361)) (node (lf 679987) (lf 118759604551760) (lf 679987) (lf 679987)) (lf 900825487650652224)) (node (node (lf 10805797005) (lf 1117012562409111638) (lf 10805797005) (lf 10805797005)) (node (lf 1654980) (lf 999890383049900040) (lf 1654980) (lf 1654980)) (lf 3227907) (lf 954868679756480536)) (node (node (lf 55528894275619) (lf 1130491477332590612) (lf 55528894275619) (lf 55528894275619)) (node (lf 48934106505241) (lf 999900282278887444) (lf 48934106505241) (lf 48934106505241)) (lf 3440961) (lf 900814489246040108))) (node (node (node (lf 13221798021) (lf 8043681236124437119030) (lf 13221798021) (lf 13221798021)) (node (lf 1387172460461703188) (lf 137999850012710) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 13134604257418382426148) (lf 101166076264484) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 9060122648)) (node (node (lf 10403094675) (lf 9150539929242110165056) (lf 10403094675) (lf 10403094675)) (node (lf 11953868501719538221060) (lf 81367081844744) (lf 11953868501719538221060) (lf 11953868501719538221060)) (lf 1728691) (lf 116557293273172)) (node (node (lf 2214846487) (lf 1117012562812010586) (lf 2214846487) (lf 2214846487)) (node (lf 1513254010252492816) (lf 118759604551688) (lf 1513254010252492816) (lf 1513254010252492816)) (lf 3244303) (lf 1053958868151468056)) (node (node (lf 6912598055) (lf 137998776008726) (lf 6912598055) (lf 6912598055)) (node (lf 136904298930377) (lf 738672805482364950) (lf 136904298930377) (lf 136904298930377)) (lf 3178833) (lf 8412724198492798189612))) (node (node (node (lf 1269899) (lf 123158187999296) (lf 1269899) (lf 1269899)) (node (lf 9076653869361651925142) (lf 16442245168) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1892581) (lf 101166210482214) (lf 1892581) (lf 1892581)) (lf 425995)) (node (node (lf 47830836387863) (lf 954873077937373256) (lf 47830836387863) (lf 47830836387863)) (node (lf 47834058006599) (lf 999881586956746760) (lf 47834058006599) (lf 47834058006599)) (lf 8523800631) (lf 94563771711512)) (node (node (lf 12819095703) (lf 137999044263944) (lf 12819095703) (lf 12819095703)) (node (lf 48933972254741) (lf 6272568601973985820684) (lf 48933972254741) (lf 48933972254741)) (lf 3244315) (lf 125352782102552)) (node (node (lf 58827026571307) (lf 1130496975293464602) (lf 58827026571307) (lf 58827026571307)) (node (lf 1126021967331868826) (lf 972878684648833046) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 3391835) (lf 15435874356)))) (node (node (node (node (lf 77978150488493595035746308) (lf 119852807929908) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 103365704237220) (lf 1103475378200330276) (lf 103365704237220) (lf 103365704237220)) (node (lf 122610177917086) (lf 828753601639006240) (lf 122610177917086) (lf 122610177917086)) (lf 3482023)) (node (node (lf 1695883) (lf 14228111444) (lf 1695883) (lf 1695883)) (node (lf 105565935550638) (lf 138001863196740) (lf 105565935550638) (lf 105565935550638)) (node (lf 1925351) (lf 999917870841004080) (lf 1925351) (lf 1925351)) (lf 14630469643)) (node (node (lf 48930482233353) (lf 1053958868151484500) (lf 48930482233353) (lf 48930482233353)) (node (lf 14497161412) (lf 101166075904008) (lf 14497161412) (lf 14497161412)) (lf 2056411) (lf 1116992771199516696)) (node (node (lf 6644097059) (lf 16442327048) (lf 6644097059) (lf 6644097059)) (node (lf 65426780905495) (lf 738671707447132180) (lf 65426780905495) (lf 65426780905495)) (lf 3375413) (lf 123156845821996))) (node (node (node (lf 1409359877) (lf 109963377180726) (lf 1409359877) (lf 1409359877)) (node (lf 1564847) (lf 1130496976098770982) (lf 1564847) (lf 1564847)) (node (lf 7181475939) (lf 828753601907441700) (lf 7181475939) (lf 7181475939)) (lf 3473789)) (node (node (lf 3288604689) (lf 15033417824) (lf 3288604689) (lf 3288604689)) (node (lf 1597507) (lf 720652908340805640) (lf 1597507) (lf 1597507)) (node (lf 2007267) (lf 972885277557702724) (lf 2007267) (lf 2007267)) (lf 1116998269764829248)) (node (node (lf 12684845197) (lf 1117015860944044118) (lf 12684845197) (lf 12684845197)) (node (lf 1605772) (lf 972870983906312200) (lf 1605772) (lf 1605772)) (lf 3350935) (lf 1116998268757737496)) (node (node (lf 55528894341157) (lf 134702523645972) (lf 55528894341157) (lf 55528894341157)) (node (lf 53332287332377) (lf 81369229738004) (lf 53332287332377) (lf 53332287332377)) (lf 3195205) (lf 954857684774584364))) (node (node (node (lf 319495) (lf 9150485880549023481910) (lf 319495) (lf 319495)) (node (lf 34638307581975) (lf 134701583302698) (lf 34638307581975) (lf 34638307581975)) (node (lf 15369789637) (lf 972867685371658276) (lf 15369789637) (lf 15369789637)) (lf 116557292929048)) (node (node (lf 12013723795) (lf 1116998268757917760) (lf 12013723795) (lf 12013723795)) (node (lf 14295802051) (lf 909808493555515400) (lf 14295802051) (lf 14295802051)) (lf 958549) (lf 136348502523990)) (node (node (lf 4228112411) (lf 1117019159881777254) (lf 4228112411) (lf 4228112411)) (node (lf 1728595) (lf 999903577189629960) (lf 1728595) (lf 1728595)) (lf 3178773) (lf 123151745466392)) (node (node (lf 127005875298467) (lf 1130507970141470742) (lf 127005875298467) (lf 127005875298467)) (node (lf 136354006204616) (lf 828753600967917590) (lf 136354006204616) (lf 136354006204616)) (lf 3375445) (lf 1035922480751755308))) (node (node (node (lf 9887652990688889487364) (lf 116561655005256) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 136902151184567) (lf 16844980272) (lf 136902151184567) (lf 136902151184567)) (node (lf 2040037) (lf 882796791798988838) (lf 2040037) (lf 2040037)) (lf 9060728884)) (node (node (lf 84023517546408279848181766) (lf 1008916274136924232) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 98530627489893313900199942) (lf 101165404733448) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 16577781943) (lf 1035922479140667416)) (node (node (lf 1318945) (lf 90168208162824) (lf 1318945) (lf 1318945)) (node (lf 102762974708232082422267924) (lf 7969759128750899150860) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 3211553) (lf 864785690750517292)) (node (node (lf 783720904639398026) (lf 137999044624410) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 6241869909) (lf 882787995705966614) (lf 6241869909) (lf 6241869909)) (lf 3440993) (lf 954868679756480564)))) (node (node (node (node (lf 1335429) (lf 8456421428) (lf 1335429) (lf 1335429)) (node (lf 1433647) (lf 134702523777060) (lf 1433647) (lf 1433647)) (node (lf 53332689952801) (lf 101165807566880) (lf 53332689952801) (lf 53332689952801)) (lf 3375481)) (node (node (lf 1433759) (lf 15704342614) (lf 1433759) (lf 1433759)) (node (lf 105015575691422) (lf 138002265882694) (lf 105015575691422) (lf 105015575691422)) (node (lf 128658297176238) (lf 107764488126532) (lf 128658297176238) (lf 128658297176238)) (lf 15435874315)) (node (node (lf 1270064574955216906) (lf 8486484175180238897236) (lf 1270064574955216906) (lf 1270064574955216906)) (node (lf 12175328513094792527882) (lf 972867685371379720) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 2007229) (lf 704536)) (node (node (lf 15235063971) (lf 134705073340424) (lf 15235063971) (lf 15235063971)) (node (lf 53332287348821) (lf 747678906701889556) (lf 53332287348821) (lf 53332287348821)) (lf 3506485) (lf 136350985551916))) (node (node (node (lf 4630618117) (lf 125356540198966) (lf 4630618117) (lf 4630618117)) (node (lf 4362477585) (lf 138001058676774) (lf 4362477585) (lf 4362477585)) (node (lf 15369789603) (lf 7969759141945038684196) (lf 15369789603) (lf 15369789603)) (lf 3383707)) (node (node (lf 1204243) (lf 15301853284) (lf 1204243) (lf 1204243)) (node (lf 5033746499) (lf 76969035268104) (lf 5033746499) (lf 5033746499)) (node (lf 2023651) (lf 118753162035270) (lf 2023651) (lf 2023651)) (lf 981894678989979720)) (node (node (lf 12684796045) (lf 1117019159478976598) (lf 12684796045) (lf 12684796045)) (node (lf 6376005711) (lf 5369102344) (lf 6376005711) (lf 6376005711)) (lf 3227913) (lf 1026930672914726936)) (node (node (lf 125355869642914) (lf 1130488178931875862) (lf 125355869642914) (lf 125355869642914)) (node (lf 66526963769417) (lf 8191327227616722354196) (lf 66526963769417) (lf 66526963769417)) (lf 3211591) (lf 9150539918246993887276))) (node (node (node (lf 1677860873) (lf 1008906378532274230) (lf 1677860873) (lf 1677860873)) (node (lf 105015777091751) (lf 138000118366250) (lf 105015777091751) (lf 105015777091751)) (node (lf 1892455) (lf 101166210220070) (lf 1892455) (lf 1892455)) (lf 125353386082328)) (node (node (lf 29138736029701) (lf 9150566950839874437184) (lf 29138736029701) (lf 29138736029701)) (node (lf 13490495621) (lf 738672804676943880) (lf 13490495621) (lf 13490495621)) (lf 2007253) (lf 123154363039840)) (node (node (lf 6375858207) (lf 137998104625160) (lf 6375858207) (lf 6375858207)) (node (lf 14698586323) (lf 5369282568) (lf 14698586323) (lf 14698586323)) (lf 3162391) (lf 136347495612440)) (node (node (lf 3288653861) (lf 134700241387542) (lf 3288653861) (lf 3288653861)) (node (lf 52233044189259) (lf 8191102048734865047574) (lf 52233044189259) (lf 52233044189259)) (lf 3490133) (lf 1116992771199516724))) (node (node (node (lf 11611021453) (lf 125357748158536) (lf 11611021453) (lf 11611021453)) (node (lf 16644513974) (lf 134702926594110) (lf 16644513974) (lf 16644513974)) (node (lf 136354878750920) (lf 999890383050244134) (lf 136354878750920) (lf 136354878750920)) (lf 954863185621057590)) (node (node (lf 100065692762246) (lf 8412697192288196706376) (lf 100065692762246) (lf 100065692762246)) (node (lf 44535120453701) (lf 747685501624123400) (lf 44535120453701) (lf 44535120453701)) (lf 1693419988264583256) (lf 109955995041816)) (node (node (lf 10625756967207516225552) (lf 138000118136840) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 119311307530389) (lf 972854491232124940) (lf 119311307530389) (lf 119311307530389)) (lf 3227943) (lf 981879282806980652)) (node (node (lf 1053937981793255562) (lf 1130525562596212762) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 53332690034775) (lf 8191327228716233981974) (lf 53332690034775) (lf 53332690034775)) (lf 3391845) (lf 954873077803057204)))) (node (node (node (node (lf 1597575) (lf 1026943867054456884) (lf 1597575) (lf 1597575)) (node (lf 3154468903) (lf 134701180829732) (lf 3154468903) (lf 3154468903)) (node (lf 12986944728738332016672) (lf 101165807829024) (lf 12986944728738332016672) (lf 12986944728738332016672)) (lf 3473785)) (node (node (lf 1187857) (lf 125358956118106) (lf 1187857) (lf 1187857)) (node (lf 175926223028256) (lf 138003608223814) (lf 175926223028256) (lf 175926223028256)) (node (lf 974899) (lf 118759604551750) (lf 974899) (lf 974899)) (lf 16643981323)) (node (node (lf 14698111123) (lf 1026937271729553492) (lf 14698111123) (lf 14698111123)) (node (lf 15772246211) (lf 101166210138120) (lf 15772246211) (lf 15772246211)) (lf 14093884496544902398014) (lf 15435874328)) (node (node (lf 12013887651) (lf 1130494775330652172) (lf 12013887651) (lf 12013887651)) (node (lf 53332287348809) (lf 81369229557780) (lf 53332287348809) (lf 53332287348809)) (lf 3277119) (lf 8265006130714777223212))) (node (node (node (lf 11074117765) (lf 12214845494) (lf 11074117765) (lf 11074117765)) (node (lf 3557187603) (lf 134701315047462) (lf 3557187603) (lf 3557187603)) (node (lf 15772442819) (lf 90165322580004) (lf 15772442819) (lf 15772442819)) (lf 9059893259)) (node (node (lf 1812127763) (lf 15704506474) (lf 1812127763) (lf 1812127763)) (node (lf 15235375299) (lf 675621309442588680) (lf 15235375299) (lf 15235375299)) (lf 2056403) (lf 109960223506504)) (node (node (lf 103364428988556) (lf 136347898544214) (lf 103364428988556) (lf 103364428988556)) (node (lf 14966972619) (lf 107764488110088) (lf 14966972619) (lf 14966972619)) (lf 3244301) (lf 116554004594712)) (node (node (lf 125355869642884) (lf 1103473178237517846) (lf 125355869642884) (lf 125355869642884)) (node (lf 103971162662587912732344344) (lf 7969714098252183502870) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 3457353) (lf 1116987273641639980))) (node (node (node (lf 221195) (lf 109964048269376) (lf 221195) (lf 221195)) (node (lf 105015642742935) (lf 16443179056) (lf 105015642742935) (lf 105015642742935)) (node (lf 1612353544697692198) (lf 855785095410728998) (lf 1612353544697692198) (lf 1612353544697692198)) (lf 11543085067)) (node (node (lf 14295408787) (lf 9150620994035402981440) (lf 14295408787) (lf 14295408787)) (node (lf 15369543813) (lf 882787994900283400) (lf 15369543813) (lf 15369543813)) (lf 8121147479) (lf 94561490010136)) (node (node (lf 14966595743) (lf 137998641561608) (lf 14966595743) (lf 14966595743)) (node (lf 981901281160872082) (lf 122052099571720) (lf 981901281160872082) (lf 981901281160872082)) (lf 3326231) (lf 1035951066443415576)) (node (node (lf 162730942447652) (lf 1103503964563554326) (lf 162730942447652) (lf 162730942447652)) (node (lf 104576584816600607743361050) (lf 972859988790083606) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3424599) (lf 704564))) (node (node (node (lf 81605370723245044590002182) (lf 13422805064) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1581245) (lf 16845832272) (lf 1581245) (lf 1581245)) (node (lf 109412288167125515646877738) (lf 104465953177648) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 100064618856502)) (node (node (lf 13745439023113) (lf 9150593976835685220424) (lf 13745439023113) (lf 13745439023113)) (node (lf 44535120453641) (lf 87965628104712) (lf 44535120453641) (lf 44535120453641)) (lf 136905775325369) (lf 125351036878872)) (node (node (lf 12953329809) (lf 16845832200) (lf 12953329809) (lf 12953329809)) (node (lf 1098997070630109332) (lf 828744804740546580) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 3457321) (lf 100067101294636)) (node (node (lf 24741897609229) (lf 134702523744288) (lf 24741897609229) (lf 24741897609229)) (node (lf 69825364451415) (lf 972862187813519386) (lf 69825364451415) (lf 69825364451415)) (lf 3359079) (lf 1035937872303685684))))) (node (node (node (node (node (lf 548869) (lf 1035944469373550644) (lf 548869) (lf 548869)) (node (lf 95119232770189) (lf 1130525562998865952) (lf 95119232770189) (lf 95119232770189)) (node (lf 123160269373598) (lf 738678305187987488) (lf 123160269373598) (lf 123160269373598)) (lf 3441003)) (node (node (lf 1695889) (lf 126458065109076) (lf 1695889) (lf 1695889)) (node (lf 11732696719070564040734) (lf 138001460625470) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 7315742821) (lf 5369282608) (lf 7315742821) (lf 7315742821)) (lf 14227767307)) (node (node (lf 18143619751945) (lf 981901273039814740) (lf 18143619751945) (lf 18143619751945)) (node (lf 48933703852041) (lf 747687700647411720) (lf 48933703852041) (lf 48933703852041)) (lf 1007723) (lf 100061329932312)) (node (node (lf 2885984291) (lf 16844898312) (lf 2885984291) (lf 2885984291)) (node (lf 48934106488855) (lf 720657308937617428) (lf 48934106488855) (lf 48934106488855)) (lf 3457325) (lf 116559775957036))) (node (node (node (lf 1597603) (lf 125352782102580) (lf 1597603) (lf 1597603)) (node (lf 1433771) (lf 1103500666968145956) (lf 1433771) (lf 1433771)) (node (lf 15101264032) (lf 87966299504672) (lf 15101264032) (lf 15101264032)) (lf 3391869)) (node (node (lf 2214731785) (lf 126458870415456) (lf 2214731785) (lf 2214731785)) (node (lf 106115624304824) (lf 1130525566756962392) (lf 106115624304824) (lf 106115624304824)) (node (lf 111830139851395718072385586) (lf 122058139484240) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 105562176667712)) (node (node (lf 12684894363) (lf 119855223881814) (lf 12684894363) (lf 12684894363)) (node (lf 13557596300) (lf 93461709930504) (lf 13557596300) (lf 13557596300)) (lf 3252619) (lf 105558888153112)) (node (node (lf 3557138469) (lf 1130493676355878932) (lf 3557138469) (lf 3557138469)) (node (lf 66526426882073) (lf 882786895523250196) (lf 66526426882073) (lf 66526426882073)) (lf 3522881) (lf 8043681230626878980140))) (node (node (node (lf 1105927) (lf 8265042165009354391606) (lf 1105927) (lf 1105927)) (node (lf 11363716796102272647188) (lf 1103500667102363686) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 13134604253569890156580) (lf 972878685588357156) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 1105944)) (node (node (lf 12013707411) (lf 954868682575216704) (lf 12013707411) (lf 12013707411)) (node (lf 11953940559313576148996) (lf 101165002031112) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 9224480056518695862450) (lf 119855827861590)) (node (node (lf 4228128799) (lf 1026943868799320160) (lf 4228128799) (lf 4228128799)) (node (lf 1513262256791076880) (lf 122058139484168) (lf 1513262256791076880) (lf 1513262256791076880)) (lf 3260687) (lf 1117009263874179096)) (node (node (lf 6912663591) (lf 134702523662358) (lf 6912663591) (lf 6912663591)) (node (lf 1117015867454554312) (lf 828752501456273430) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 3211601) (lf 9150593961442522431532))) (node (node (node (lf 1400971) (lf 125357211287616) (lf 1400971) (lf 1400971)) (node (lf 9076626847213796245654) (lf 16844898352) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 2040039) (lf 972878685722574886) (lf 2040039) (lf 2040039)) (lf 9060401204)) (node (node (lf 47832447000599) (lf 8265096218100487585864) (lf 47832447000599) (lf 47832447000599)) (node (lf 56630687899719) (lf 738675003700232200) (lf 56630687899719) (lf 56630687899719)) (lf 7986798679) (lf 981879282806915096)) (node (node (lf 14966579351) (lf 134700912082952) (lf 14966579351) (lf 14966579351)) (node (lf 51132995510293) (lf 675616913140924428) (lf 51132995510293) (lf 51132995510293)) (lf 3277083) (lf 126452293746712)) (node (node (lf 10994466657705893576714) (lf 137999044444186) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 1126021967331803290) (lf 999900282413105174) (lf 1126021967331803290) (lf 1126021967331803290)) (lf 3440987) (lf 15704342580)))) (node (node (node (node (lf 1106053) (lf 123151745466420) (lf 1106053) (lf 1106053)) (node (lf 103365704237196) (lf 1130496975964553252) (lf 103365704237196) (lf 103365704237196)) (node (lf 1843297) (lf 747685503771656224) (lf 1843297) (lf 1843297)) (lf 3359091)) (node (node (lf 1302663) (lf 14630469718) (lf 1302663) (lf 1302663)) (node (lf 105565935550622) (lf 138001863278660) (lf 105565935550622) (lf 105565935550622)) (node (lf 1925327) (lf 104465953243198) (lf 1925327) (lf 1925327)) (lf 15033491552)) (node (node (lf 10330573015638421438472) (lf 1117009263874195540) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 1663051) (lf 90164651393032) (lf 1663051) (lf 1663051)) (lf 893021) (lf 12885426200)) (node (node (lf 11208532131) (lf 16844980232) (lf 11208532131) (lf 11208532131)) (node (lf 103367511432038939215151174) (lf 738671708118220820) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3391797) (lf 125355869110316))) (node (node (node (lf 4630585349) (lf 12214517814) (lf 4630585349) (lf 4630585349)) (node (lf 3288719405) (lf 134701314867238) (lf 3288719405) (lf 3288719405)) (node (lf 7181492323) (lf 747687702794911780) (lf 7181492323) (lf 7181492323)) (lf 3506557)) (node (node (lf 5436088337) (lf 126459138850916) (lf 5436088337) (lf 5436088337)) (node (lf 4765294659) (lf 738667307118723080) (lf 4765294659) (lf 4765294659)) (node (lf 2007251) (lf 999906875724578884) (lf 2007251) (lf 2007251)) (lf 105562176995392)) (node (node (lf 10805747853) (lf 123153758814294) (lf 10805747853) (lf 10805747853)) (node (lf 1695823) (lf 12348424200) (lf 1695823) (lf 1695823)) (lf 3514795) (lf 954873077803057176)) (node (node (lf 125905692565667) (lf 138001058529300) (lf 125905692565667) (lf 125905692565667)) (node (lf 66526426865737) (lf 972858889278636052) (lf 66526426865737) (lf 66526426865737)) (lf 3227973) (lf 8043735273822407524396))) (node (node (node (lf 581639) (lf 900819989488533558) (lf 581639) (lf 581639)) (node (lf 11437512784544503578646) (lf 138000118186026) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 125909316706469) (lf 972867685371740196) (lf 125909316706469) (lf 125909316706469)) (lf 9060401176)) (node (node (lf 14161207443) (lf 105561572687936) (lf 14161207443) (lf 14161207443)) (node (lf 15369543875) (lf 81369229328392) (lf 15369543875) (lf 15369543875)) (lf 958517) (lf 9060728918)) (node (node (lf 6375596059) (lf 1117021358905032810) (lf 6375596059) (lf 6375596059)) (node (lf 5839167571) (lf 107756837699592) (lf 5839167571) (lf 5839167571)) (lf 3195157) (lf 125351037157400)) (node (node (lf 819750800901554310) (lf 1103489670912180246) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 136354476007624) (lf 747680006213517334) (lf 136354476007624) (lf 136354476007624)) (lf 3391829) (lf 1116987274044571692))) (node (node (node (lf 1206973497100812292) (lf 13422477384) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 12886417590) (lf 134704670638128) (lf 12886417590) (lf 12886417590)) (node (lf 1876169) (lf 91264834388006) (lf 1876169) (lf 1876169)) (lf 12214919222)) (node (node (lf 84023517546408279781031942) (lf 1026930672914841672) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 98531217785703672605851654) (lf 972862187813158920) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 2039929) (lf 1116987273641295896)) (node (node (lf 53330676293657) (lf 137999715434504) (lf 53330676293657) (lf 53330676293657)) (node (lf 102762974726246480931749908) (lf 972854491231944716) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 3244321) (lf 900814488306352172)) (node (node (lf 8633859947400709554314) (lf 1130514567479771162) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 6510321749) (lf 82468741365782) (lf 6510321749) (lf 6510321749)) (lf 3490145) (lf 981890277923356724)))) (node (node (node (node (lf 1597573) (lf 1008926169741606964) (lf 1597573) (lf 1597573)) (node (lf 3288719403) (lf 138001058660388) (lf 3288719403) (lf 3288719403)) (node (lf 53332287299617) (lf 87965628235808) (lf 53332287299617) (lf 53332287299617)) (lf 3408249)) (node (node (lf 1695903) (lf 16643981398) (lf 1695903) (lf 1695903)) (node (lf 1581121) (lf 16442327110) (lf 1581121) (lf 1581121)) (node (lf 1007735) (lf 107764488208452) (lf 1007735) (lf 1007735)) (lf 15704580202)) (node (node (lf 10404368998033136959498) (lf 8412724220483030745172) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 14698537163) (lf 999889283538255880) (lf 14698537163) (lf 14698537163)) (lf 16779215036) (lf 14630469656)) (node (node (lf 11476983971) (lf 138003608223752) (lf 11476983971) (lf 11476983971)) (node (lf 48934106603593) (lf 747678907372978196) (lf 48934106603593) (lf 48934106603593)) (lf 3522869) (lf 11543756844))) (node (node (node (lf 2483200005) (lf 126456051843126) (lf 2483200005) (lf 2483200005)) (node (lf 11215908654132681342992) (lf 1103486373450989606) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 15772475619) (lf 101166076002340) (lf 15772475619) (lf 15772475619)) (lf 3408255)) (node (node (lf 1543675923) (lf 136354877866086) (lf 1543675923) (lf 1543675923)) (node (lf 13624713411) (lf 101164465094664) (lf 13624713411) (lf 13624713411)) (node (lf 2023635) (lf 122052099571782) (lf 2023635) (lf 2023635)) (lf 1008916276754251848)) (node (node (lf 87971266199692) (lf 126452293746774) (lf 87971266199692) (lf 87971266199692)) (node (lf 5302214727) (lf 118753161773064) (lf 5302214727) (lf 5302214727)) (lf 3326217) (lf 1053952271081603096)) (node (node (lf 1026915284114751620) (lf 1130491477466808342) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 53332287234073) (lf 6051252714582900473878) (lf 53332287234073) (lf 53332287234073)) (lf 3227975) (lf 954857687458938924))) (node (node (node (lf 4899151881) (lf 1053942375477067830) (lf 4899151881) (lf 4899151881)) (node (lf 105015777091735) (lf 1130514568553513002) (lf 105015777091735) (lf 105015777091735)) (node (lf 56631493189671) (lf 91264163119142) (lf 56631493189671) (lf 56631493189671)) (lf 126452897726488)) (node (node (lf 46732801155093) (lf 981890280339488832) (lf 46732801155093) (lf 46732801155093)) (node (lf 125908377215173) (lf 747680004065902600) (lf 125908377215173) (lf 125908377215173)) (lf 2023543) (lf 1117018060974129252)) (node (node (lf 10805829787) (lf 81371712356360) (lf 10805829787) (lf 10805829787)) (node (lf 14295916739) (lf 118753161953288) (lf 14295916739) (lf 14295916739)) (lf 3211543) (lf 8456421400)) (node (node (lf 2617548809) (lf 137998776270870) (lf 2617548809) (lf 2617548809)) (node (lf 52232909840411) (lf 765694403246637078) (lf 52232909840411) (lf 52232909840411)) (lf 3539285) (lf 12885426228))) (node (node (node (lf 1155205) (lf 126457259802696) (lf 1155205) (lf 1155205)) (node (lf 136352328261814) (lf 138001461477438) (lf 136352328261814) (lf 136352328261814)) (node (lf 1925227) (lf 8191327237512327004198) (lf 1925227) (lf 1925227)) (lf 100064618528822)) (node (node (lf 100066162565254) (lf 9150566955237920948296) (lf 100066162565254) (lf 100066162565254)) (node (lf 48933166964805) (lf 87964151709704) (lf 48933166964805) (lf 48933166964805)) (lf 206716307144792) (lf 116553870114840)) (node (node (lf 87046201075363972919787536) (lf 16442064904) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 117112149942421) (lf 6051207677487115059220) (lf 117112149942421) (lf 117112149942421)) (lf 3260711) (lf 1008900880973856812)) (node (node (lf 1417261) (lf 1130494776672829472) (lf 1417261) (lf 1417261)) (node (lf 69825498701915) (lf 828753601236353050) (lf 69825498701915) (lf 69825498701915)) (lf 3424613) (lf 109956934729780)))) (node (node (node (node (lf 1204363) (lf 1035951066443415604) (lf 1204363) (lf 1204363)) (node (lf 4228243499) (lf 137999715713060) (lf 4228243499) (lf 4228243499)) (node (lf 123710025179297) (lf 972878685319921696) (lf 123710025179297) (lf 123710025179297)) (lf 3506553)) (node (node (lf 1140957193) (lf 128657491050586) (lf 1140957193) (lf 1140957193)) (node (lf 175926222913568) (lf 138002265931850) (lf 175926222913568) (lf 175926222913568)) (node (lf 1007667) (lf 122058139484230) (lf 1007667) (lf 1007667)) (lf 16644137080)) (node (node (lf 120407194820755) (lf 1117009264277127252) (lf 120407194820755) (lf 120407194820755)) (node (lf 15772377291) (lf 91264163037192) (lf 15772377291) (lf 15772377291)) (lf 3162371) (lf 15704342552)) (node (node (lf 15235113123) (lf 1130496974353940492) (lf 15235113123) (lf 15235113123)) (node (lf 66526963769431) (lf 101165002440724) (lf 66526963769431) (lf 66526963769431)) (lf 3309887) (lf 8412580083304722071596))) (node (node (node (lf 13221601413) (lf 8043645207327418089526) (lf 13221601413) (lf 13221601413)) (node (lf 12282388643) (lf 137999849930790) (lf 12282388643) (lf 12282388643)) (node (lf 15772442787) (lf 972867685371478052) (lf 15772442787) (lf 15772442787)) (lf 94567060045835)) (node (node (lf 3422740499) (lf 16644030584) (lf 3422740499) (lf 3422740499)) (node (lf 1017928978064244931) (lf 720657306387382280) (lf 1017928978064244931) (lf 1017928978064244931)) (lf 2056371) (lf 116557292945492)) (node (node (lf 103364831641740) (lf 8412724223781565628506) (lf 103364831641740) (lf 103364831641740)) (node (lf 1695947) (lf 12348604424) (lf 1695947) (lf 1695947)) (lf 3326221) (lf 981901273039798296)) (node (node (lf 1368103) (lf 1130494776001740822) (lf 1368103) (lf 1368103)) (node (lf 123709622493385) (lf 8191075027137100775446) (lf 123709622493385) (lf 123709622493385)) (lf 3490121) (lf 94566456410156))) (node (node (node (lf 352267) (lf 116561118134336) (lf 352267) (lf 352267)) (node (lf 135801968320663) (lf 16845832240) (lf 135801968320663) (lf 135801968320663)) (node (lf 15504007335) (lf 882806693175001126) (lf 15504007335) (lf 15504007335)) (lf 900814492534374444)) (node (node (lf 14295408773) (lf 1035933475868033088) (lf 14295408773) (lf 14295408773)) (node (lf 125908377182341) (lf 82468069883912) (lf 125908377182341) (lf 125908377182341)) (lf 8121147447) (lf 11543085080)) (node (node (lf 10671579287) (lf 134700240912392) (lf 10671579287) (lf 10671579287)) (node (lf 1744981) (lf 999917870841004040) (lf 1744981) (lf 1744981)) (lf 3522841) (lf 1053965465221333016)) (node (node (lf 162730271342600) (lf 1130525562327777302) (lf 162730271342600) (lf 162730271342600)) (node (lf 122610245066955) (lf 855785094336987158) (lf 122610245066955) (lf 122610245066955)) (lf 3490135) (lf 14630469684))) (node (node (node (lf 1187979) (lf 14227783764) (lf 1187979) (lf 1187979)) (node (lf 1548461) (lf 134704671424600) (lf 1548461) (lf 1548461)) (node (lf 13355992207350703931434) (lf 12348686384) (lf 13355992207350703931434) (lf 13355992207350703931434)) (lf 12885426187)) (node (node (lf 48929945346069) (lf 1008916276150272072) (lf 48929945346069) (lf 48929945346069)) (node (lf 48933166964745) (lf 909815090625380360) (lf 48933166964745) (lf 48933166964745)) (lf 16711884985) (lf 136347495333912)) (node (node (lf 15100813457) (lf 134702925594632) (lf 15100813457) (lf 15100813457)) (node (lf 1098995421161226388) (lf 675621312663830548) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3522857) (lf 7379517379178834346028)) (node (node (lf 26941055082509) (lf 1130507970812559392) (lf 26941055082509) (lf 26941055082509)) (node (lf 69825364418639) (lf 8191327230915257237530) (lf 69825364418639) (lf 69825364418639)) (lf 3408231) (lf 109959619084340))))))
set_option maxRecDepth 524288 in
private def p20405 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x8a414849b5912a35943cc89cd1b0e1a5a44ac0f713ce22544f0896503b227a44f18259136a04046b2489592ca142c44a89e713d227cc07b81d913c609644da850d1b16100c6c289f49b1727a427f818104f127ce4f381d913c627a407b8259136a27cc0828d649b0f13fc13c4d85871627b26c0c6190b4914b629685ca9aeb142c3f34d658a161c7a6a8c197044607d26a5c9e31a5307644f34cdb881e100a528c4f3140b144430b86290c4d276e2c9857d8c1a15f24e6c9cd136e04344b049cd820a040c4b4469793b6281408089928957014406180f481ef294425589b5139a27d40b3850b0d2e03da4e6c50d0a16227c4e68cda89571e64528850d0a16227c66d84ab018a048c68f816313be0fdc21288a8895729443cc84ab097a34a41be8d4b04ea18ea6a5c50d0a16227c66d83c1112a100c6c34d298a1622243cc8a5113461f9c28580d70e3d14be29785d49a0717b420d4a518a1620e438f80e7112927361fe88949393136427949a59a66049401180131a7e06ca2f2c6290bc9186630d86188a93152403e499993d61e644e6463b93921e644f445df8bbe17c431d45cf8c52173a28ec4e307f214723d1c0650a1607cc0f88023012a347a3ccc15f1a5118ce08080fd134a04944cc42378c6a18cc68141bd837a08dc51a81d912f9101e2038964846f08b43cc8295037a349c698850b04ba118424a81d1065e0d040118d331a8e352c14a825d05220a5c4e4804b14a229f410b80b1046d1e660de8d310a2605040b0816502d2056c6a382ab051a092c3cc8a7915020cec1188235139227a41c580bd1ae11e6628687a30f361e641fe8a809a8b085c10c8a2c92a7012c52d8a551aa2054c6a241bd837a08b412b8d35050236146b28d7504aa254c4df89f712e6076c0808a0b008206cc0118d809aeb06f46c2822d1a6a095c5078d311a8e142c1468295052e025c0b4849508c226fc5168d751496012c10b82371b130cec51f4d65845a35926c3c3fd13bd095e0b282570529361611681611a660a54011801304aa25cc0d98d7f83b6282a6b2cd350a2604e24a8c0c51a6506f61168d350a2606f40098d331af600f409d41bd9aca06f4078c05102ca03c20decd311aca34cc6a3822d1a6a359c6bf8219009a0a040ec8d7b12a225a44b08d810206264c27f81bd04f20a5c2328d838a1635366a684949b03144c2558503097a1bc414786ef09fe04e407081bd08a20dea6b2c0231ac935fe1168d3502820a5412b8a0f1a3e008c0098d65836635ea507cd65136a050c4db499b941e266c4cf45758c2615d26bec0a9014625526bdc1d503b225ba507c1ff03f6283a6bcc16504ae35da29ac6130a6935de02880f69aeb02a44b94d73820205c26b8c04b00fa162c0774d6f8a1a0e2c2068a4a9adb02c403e4d6b856e0cb26b4c0970529359e05680a912d135960a2814b13c1266e0fc899a9ac712fc259815b1a6a099c14a4d618c4a14ea6afc6250b01152e2dd852d80fa14b42a54d5d8a8a01f26adc6130b6d356615a838b05e1355e286840c9aab008c0fa4d53824a27ea694c0651a51354605a80bd1a6627926a7c0bd0a55353619782368a5714ac03e4ce98c2615622c5c5590c261512295c54719d203a211bc07d0a9208dc295858a9a9735244fa8153136935260a5814f13bd351e02e805f13c9155631185549a8b0e2c0774d438452014c12a81ce8acf182c2b34d418c4a158a69fc5130a1634f6107821300ce089469dc19103e916ce19e840c8a4f188c2d945218666013c0a7807d0a82151429085270b8a16dc1a183f505d934e62b186250a8534de2b581729a4f12fc259805100a6099c6934d3582b60a8c1484d3382c2347a2a7c6250a9d34c62858d2d80ce34b2670c06919c115e629585789a5f18dc302c6290c0903c612b80f09a5314346944d2d844a07c20dac1b5002a06f2695c25705460a32694c0cb0241349e0478091052934961bc80e09a470fcc2124d2189b2146c662ccc509e1347e2868cc780ca0482147c4d9198d0a36147809505193476285822d092a025c148419b89aa0b441bd41998332066c2634bd3838e2f4a297c52f0c3d346e13e8d1989aa145a68bc0730659345626d84f09a071364681458f8c52163a689c5210b8a0d12688c4e71a1f0b9c1c74d0d82d20a44685c0990815342627584d104da1402683c4e50a3934160b7829c8b3318d42cc4d038a0a1472680c6330c6a163267fc4d10a2d33f6073824e8ba3186c2e84cfb80ae0e945714cf985ce015c59f45cd8b9a178e31a85e299ef178c31a861499eb060421345d98c6a17622c8c61b0b2133ce11281ec99e30b641924cef863e0c922f6c6190c3617b2676c4cd072e0d3c1b4400784f6145a000c007000a000419982fb070e0bb40758ceb8b7233a6305855a99cf132c2258ce58a2217dc30d862a8327064c0ca84c699c701a4285899719c30cf41904cdf89fe0f4266ec34101352ed6064835c97072ed45c183871761336e28588bc99b316cc31185c4880f262c1eb89968807101c04b840299af12f42578cd584fe145a669c4bd095e334613e8516999f089c0f84ccd832e07b2665c4c909e61114664c6170beb18a42fa4cc789e6146c662c615198718d431944f5899213741d384f49983132426f84f4997f0d5c1ac8028997b0fac28483f506a60f62278c4c909e1) (ReplayFast.packedGroup 6 0x295a4f0c0030a1a142c4f0821f142601a419f8321092a009c00e8017055a0adc50f809a9427278410f8a1307ae053c02e80490ab62a7c05e80ab066a34e2515c069067e00741904a1380a2000c286850b13c2087c5098069067e0c8404d8495004e005c15682b7143f0cb403a846108ca06dc50f8a25947e28860ec8a66943f148451281d71489284e02e83d7153e02ac0a78049066a01f42a186250ac601440018113016a03ca4f0c3d7142627ec4f08a549427142c52b8067105f35444174a0b9506287c5338a0383f206f212bc257150118460fa861114952806542822d04ae29ea4fdc0670a16089c0fa80270a1a27de19f832093c30f5c286850b13a601a419f8321004e0ab44f0852114b2089c0fa452180ba02ac17e852093c3142c10a821b03ea293a4e9c50b14ae019c6a88227105f07d4520819103ae28822e4cd7514b1156e4ef83d713a514d61bc83d0862303f407541cf8496073a0f5c5350b91002e10f80090016045c18881ea8a5b0e2c6b841bf8a8201f2001cd2b000503b64ce821b14a5000e289855b000605940ac80ed13ee28e452582a914620a642128a45082a2192076c0ed0ab62782076c00302b207644fd80a701da0cd453640ed81da279c02e800302b227ec4178141009214b453381bf14d920be0018165105e088410c8a62905f000c0b28d9d147118460c881d7145516760eb8a12837f105417e83428007000c0df455b8006059c0dfc1bf137d05ae2ce807c8007156c0b5800301c602540ec8a631ac627ea2b2c6290c22129a2adc16b0006038c07684bf09660a04135855b0aca20bc4f0c1d914e520be110815d00ba280450181410092143405582fd066601f42a086230806171420783488acb27d40ae89e08ab709342ad883d07fa20ba0b5c00301c6025425f84b313ee358c0ae826b1472292c0b58a3f071620bc14188988a4b14342ad828311450706286886282d7000c4fb815d149614340b5886b10c60ff4430416b800605e44fb400382d605a42b28003012e02542858495149605b42348a45084a28fc20a838b05fa23b2001c169014e03b40a0809701120124286850b1416336c2b785710c26182c29285590a8e000c0ec81c30382279c539805d017a01f40068339055a3682001c101014e05040248003000a03ac0ec81c314e601f41c583351531336e0a080a71ae5282e07681d919b505ae505816b03b215940768cdb9aca279a505ca0b02d705b407180ed02d634a407689e30202029c0a080bd00ba336c0894d2982da144c1548d588acb0a5c2b28d291ab3092c1468d9099b714342b186250ada336c0b94d29852e1594125828d020228e41418722947700ac0364565941628ec02e8049020205042b28a3b81da34a2505c0ed0202050402489e300ba159605e8564933b087c10b8a6281db26740b180ed1a56292a4cec0ed012a02242858d2b133a28b40fa81911b0a282a4cec0ed1b1236640b08a39133a050404b80950092142c02f821f00fa151430985b71476290424a84551ab228fa51dc0ed1b12366404b8089009214342858321147e0ab415b838b05da0be451d4d998f3203b44df8d2b812e0254285857788c21252076c79901da06fe0ec89c481db055c6cc8d2b0f32058425f84b3037e09ac0ab8163012e025402481d903ae29cc4fd8a130aee182c076855b8a1a20c2076c5710ab60504024810101da0fd40b9459d8a8e182c2ce4d99814e02ac5014d91849a34ee0ec8a629a5705843cc81d914c609344e24577843a06242858577039226d622a84948acb044c4da8ce90ac9297e69581d914be34ac0eb81d91b22085410e8a138a16284c52780671a75364669581d909de144c6c889fb020e04044d589c501e236626d1c0c31b3503d602880f49b3701440b380f29b2307646c88a63054609e26c8cd9b135603f44e287991b22279a6d0c32114d1364605c827904ea0a5c1258d909b3f02e46c8c14d00ba36426cdc281097e12cc13a826b1b2b01440618d948b5f184c2d74d93836a06e40c8820e9a5734ac51a8d9b1b25367610d8a309b3703c44df810113ee08b469a40f1818603c26c9cd2b146a13bc2898d930186365c6ccc2a904f1365e0288d9582b203ca2ddc5a10b75364e25f84b304d609d26c2c1db146134ae51a84ef1352361407e8107137e27dc3cc8d2b13c628e402e814d04f209d414b824b1462086c6c8c2850226167c2f585689b1f00f41038191036536362a1807c9a7301f469c8112933b029c04f89f7024a26726c2c0b9016e278c3cc89be9aeb019c6a84d439b020a7a4e6c18f1a851a5e4e686969acb02f44f9c10113e52726024809f139126be07e89ae939301b402c85350a7926d605e80e887b70fac1a983f507b5269e1fa8946912b01e410840f781ee22544d389b50f32019428984bf0966049469f826b1aa2083a4ddc4c91391269e44a87991aea36144dd89b50246269c07e8d649b0b225407b8d8503661e6425f84b30046063c699826a9b1708cc14f4d8580ca144c2868013008200f40908157027d35d60d188950a1626d40928d75034e1e4c28982129aa3142c6a849b5912a26d46c2851302c20aa26c2c8950a1618cc38f49f38092029c0a2817101d2268e674856e8c67144c68f80c5027e01ac3cc86331346041c4db49b5912a1e6407b84bf096626d4132826702c2)) (q (ReplayFast.packedGroup 6 0x48405a80230f320154024850b05220a546b181f5052e092c319852500be01f42a085450c46184c2b5855902e203a44db4055800a000c286850b00aa27ac0328121004a03144fb8a84818b001402a899913d614340328003024203144d880fd016a0064011831100c20ab451c8d7501da08ac29681cf02a62a242aec3410ab5073e02481cf00f914b619b8a82839f01242a286130ab2073c07442ad9a76015602a82ad08ab0cfc2ad42ad80aa095e0028003067e33640128d1f1a95015612b855b00aa28fc02a8a20813b00146a5405584ae156c12b852d055a0c4402a8227013a284a156c0050006143420682ac8623029c0548d531415027615a833700c22a7c28680650006048406280b50f32012403e85430a8a189430985230ab2278404e89bf135235bc188409d8a1a01940018121018a02d40248189001a00b40ec89aa80ab143403280030242006428584950136115404e840d153e00141568a13066e0154417452d84ae00144f7800513ce000c286840d000a0cdc030821b01520124156807d0a82188c2e28a2d13e1095e002800300921434285808d0126026419783410a420ab429687990242008c05a80c503ea03b412b8a67152a27444d9806101fa01f42a286130ab2076407481cf147d095e04c808d0a1a000c29681210046024c12b854b88c20742076c99d01da293a12bc82f14260cbc54f800506820ab429082568a5b00141a082ad0a420cbc4f389ef13e227b410d82568a4b27044f989f88a070014001850d0a1627bc52b8d5502410ab60a8815513be1e644fa425780c22a3202ac04900c2152c52c4005800a095c28680550e2d070614c8862800b0014197855b0a05045629281c0800b04541568005000608b414a855d042e15dc125805d148a09742ad89d715322a9405e814b0a59157600285c90a050456002855d00ba012415685031aea03b408a457783b20ab22aec14d150d140e156800503b22912156ca6d000b00141998a931539002e1268830800b0014001800b045a0a54512825514f1002e002825700ba012453382ad1aea156c0768341067e344c54a8a8300162952156ca25000b0ab417e82570a1a140c2858005050208b424a846908ca119c47c88f511ee132c1474005855a156c001850d1ae600122adc50b0aed001617e805d0092156c4ce807d0a82150c31186250a62158c12b805d009214344388117000a01642398a5f1141156e2ae855b153e086451c455b8aba0ab402e80490a1601f42ad89fb044e26d453d455d94c6293c4fd89d2855b0ab404c8003068215746898cdb1a91157619f8341055a35d404c82fd04ae000c024850d14620a54125825504ba15742ce82170b76223a2cec59d150116ee539838b1389157652d8a5713820ad44a9838b0aba16ec1764a3185fa01740248d85067e0ab46ba825700ba01245298a4f14ae086c69442ad86820ab40a78a4a855b0d0452582ad03c616742dbcd45043a28c22cec05d009201f42a086230b8a0bf412b8349081e3562156c099055a023402e850b13c207d40c885b70b3a08646bf45b78a160264046800305220a5c4f081f103ee0cfc024807d0a8a184c2db859d1b0611540ec8a591481167604c859d14610ab619f8d89055a274e12b805d00922a7c4e98d2980fa0ad46944d8985fa01740248d85933a287a552c341154934a669485429ae710346894d6580c601a41944d598a1a228c44d83f9111d045603e85430c4a158c12b8114801701f42a186250ac616042e0800a9a2705340a78a8894f7151430985b70a8618942b18a5914f6344c542400b80160c4a6a8c6250b812a7619a8a9c9a57017408a4d298c4a17041894d13829a095c02e8009022d162e03e858b01d5336e12e829499b31434285832180d20c82550c06b065115de115857684af2a4c12b4a9f843608845184a938a1a000c547c34108192a360248a6980fa150431185c5145b0bf41a24521815202ac53642ad9a7628e212bc50d0a16148412b8069067e0c8454e82ad056e2a4c17c8aa5145a0ccc055850b092a11541a28cd914f5095e2908257145b08ac52542578a422a940018257145a296c534814d1a922a2414a825d149729cc0ec8a4a94d3142c24a84550a422a845348a9d14b30cc402482b514b129ee0248a5985fa0bba516c50b0006144c03381f103ea006c0c8809b0c2301c410942578a422a84552808d153a28b4544861114b6296412b8d4894b30bf42908aa1015601740248a590662287a534caa1066202ac02e80490b6e184c2a2807d14b3085c5394a2d8a422a7417e808d066202ac02e8049029a184452d821f143f01f468985408c23142c6a88610941702a404f89a093c3293c2adc1d9145914862ad822b042a026404583d70a1a142c5098321055a0adc290882f948a07645364521829e017402480ab066a148403e8a8d0a820c0c689455b93c2000c286850b105e156c24a8a1f00d20c84013801d002e0adc04d832d016601d4212846508d206dc5058a5905fa0be45474a5990fa0fdc4394a1f8a16156c24a83d7140329a423081d91481156e4f0882f07ae053c02e8003065e0cfc54a8a8514022a7c14a855b0156092c05e838b1ae2085c534482f87ae1434285882f092a274c03489fb0642296452a82ad0a42293c2308d44942729040ec8a68905f142c046833f105e) (q (ReplayFast.packedGroup 6 0x13fc1e6441388260e140b989a301d50d960df8d36818b0d9406d400d818a0032300c01b036517f6125828a8bf3000c28b45f799ca11222f8c45105c117be2cc858c8bd704c428b45e9818603ca2f0c5331ac201ba2eec1350a2d12e617983ce84d304cc28b426184c212e4134428f8a0a0a3a156c1450559175602d8a3a880f000c20345cb808206ca2e4c5051a4117062828d068b7f143467140598092016223fc50708fd11f6283847c88f7141c23d44798a0e11e21ecc50907b1111e26584468893132c224411380ba044a0f4c05f03d1045e02e811685df013c177431580c20c52176c04f05d90bc602782f0839301340e440ef809603ba075c04b01d503a602580e880df016c0374247899e091a122c4cf04890926267824886db13341b64371899a0dc21b7c4cd06dd0dae266836a8487133c12144f3899213ca28cc5050a310f7628483dc89ef132427b4369899a0da228dc5050a35112e265844a8887132c2214445899611122dec61b0bb916a630d85f68ab318a42ac45838c52160a2a8c6130aa106fe31181be8a3f188c28f45a78b52169a2cbc5a90b2d16262d485888aff16a42bf455f8b52157a2ddc5f10bdd16de2f885d48b6317c42df45ad8c1a18222d0c60d0c01167e30685bc8b3b18342fc44a78c6a129a2c3c6350c05160631a85fc8aef16842e545718b4216c22b1c60b0bc1158630585708a471894291455d8c4a16b2288c6310a21156e31785108ab3189c28845538c5a1442294c62b0a21129e30784a687e317a41f8400d8a520032291c5230019147e28f800c87b714241ed451d8a0a14722a5c06719e5074602981d083a7014c0e941f580ce07d20f6c06703d907be03381ee83e3019c0f8454780ce33320f9c06703e50df626a837c87cb14341f244858a1612121f3c50d07cd0fa628683e887c714341f140f980a203e2079c05101e5114e2698452870313541c0437b89aa0dea1bfc4d506fd140626885008a8b000c4cb45438006264a2a0c003131d14ee00189868a5b000c4c14525800625ca290c00312dd140e0018968897f000c4b04455800625721fdc00312a90d0e21e8028862718342c341cf82b235da0b8c5c5068d05ae1fe83fb02d60a1a08ac15d081903b627f83ce81470574205407d8bd6167a036c6230ac1002e005822e8067016c05181ff006601b2005c00b000601f44c5898100c2048c0928799000625e44b08d7d12aa257410d804b02a200c4076806d0a7618942a181cf131d03b600181f703f61e8c4ba407d80062604001898b062635d407685130552002c0308799000625e46b3896112d2012c0a882990686257405b80fb02e2058c4cb833900fa15042a286230c2615ac2ac817701d203ac12583f5022905c6001879912c2012c030850d02e215c4305854700fa0cbc19c840d132d0d0e001897512f2144c0948955041e07ec3c1431380161e6425f84b304d6144c154826e855b02dc07d80e8845f000c4be41c1882e0d0a0bcc1ab1995002e090822f0382002c6ba80030a2614344bc8179055a218c119878b041a0c460c7825c855b000c2ae840682f3002c6ba83290166018c001897900a6144c286822b04ba063c4b7820d03f21e2c0bc8cdd080d097611580530a95095e0ac809a845f002c6ba800483830704542800b1aea351c29689ff0286298c0568d7501da2a0c027807d0a8618942e082b50ab60d0454483d70625020e0418087081907060058513055215740e0422980ce333a005c1210016027207bc2270929002e00581e5044e142c03381f5032203da0f2c00312f103de0018d7b12e5002e07b81e502b2057400541e581ee144c25f84b3055207940b3826b000625cc4bc896912c20a64126882a81ef000c07b898a83cf151c03e41e58a260aa40e0c0030a1a25e44b484070381073e1988d6c81ef2a7c0a6805d000625cc4c7897512f201340588331031201f42a186250ac616040f381fb12aa03dc097895d0172044a07bc50d151e03da090c00312c903de2128003080e35644cb409d80062602005c4bf096609ac001850d12e625844c08407001501ee001898a80ab000c4b480af131d00164ba800380aa01ec0018229052a09541488d750a26027415581251a7e00140de89a51335001603d805500060274032822900a60a44289829504aa0aac0be809b0682097400289c502a629ca04ec055039e01ee03d809c818b182c2a9407b80aa000c3cc850d045a0a4414a8d63052e092c547850d00ca000c09080b50f32001403d89f302a6281a03dc9b70292277a002c00508aa095c002c52100aa03140018229052a097412a82911aea144c156831112a20aac0928d3f0a06001411781bc800b01ec00280f71356293c4d08a6714da00b407e81e505fa2722281c9c5042e2702188c00513ca085c4f342ad80aa03140018229052a095414880530092144c28682ad00ca04844a880b5055605f404d832f062201f402f80610a050c4602a800304520a5412a824b009215143098559062226bc074431180aa000c114829504aa001431d42ad80aa03140e7c00304520a5412a800513d1031629080550006143428580c5042a0a4414a82970496073c03287990242358c01180b503ea16dc29241cf800a278c10c89e6818b031419780550a1608b424a8a25066e2802062c055013a08b428680650006) (ReplayFast.packedGroup 6 0x914252838e9aab04046114d5389b214626a4c01f1a92352e1da839d0d9934de1f08d369a93338c5a68b569a8f01e41964d3b86aa101269cc2f3003e0f1a69bc08f0032331a671c2fb169a338a694c093011e143420485449a0f185c666c58f04852e160d6848b08952d36179801f079d2a0e047808103062a72307c06f0c1e036a536c05b00c22adc1918b40803f023c0408a83170a007c27f8b4d05e633340c18a6d05fa0bd459e8379153a119c32b4a6d89fe014c630846d14c629b2666c2f3003a003c6668d07167d3336179801d001e0bf417a8ccc9a4f315c59f4d218bea176a5a6c4730c962e1427f801f011e020400c800f03062a7407083c30d01007e5c284ff003e2e14007801b169a0f0c233846d0cae195432281b90356310a518c48b1461344e1a78d10969b2d3400f8a8308e60074007864b1a0f0bf4181846d05c23252666cccd167930f661e82fd06062e9a61ecacb05ea2b2254ec0511539007e0288b8509fe014c00f82611a4e19e200fc01f000619e62688cd0803f2e1427f8053163a2e1400f83c30cf219cc68386b28cf32e1427f8c3d1a0e119c33c82e7167d341e0738b8509fe014456d401f803e2e1262bc2fd060632525c2c46d170a315c029800f003606e46838c3303b6316a683c1d719fb076461f4cf381ae0dc25c2cc57170a2d7a671cb8519bb2d7c17e8cb899b7014417e8bf1020230a2667c3ef06d1333623682e098af11cc35b4c2f80a62c7c61781db18ad316602982fb060e2c7a618c053164230c40ed8c5897e707540eb8b3697ab282c1214a83970a2a0a5e0cac101fe2b525dfcad901fe2b125bcc05300a22efc56b810b16f12efe029810501fe2b0a5c8c05300a22c1c0828bc08d6f2e4435b86c9076e1aca35bc3a1074a1ada5c8c6530c960e743274a8784fa268a541ca83197601445f98a87070e32da572c05116be2b941c38b58950f2a0c5c886c917aa2efc5af8a870d4e193c047808102de060c5824a8780a22b94136864f0cee040c54382a316092efe5418b9117aa2efc1368c3d8cee071c23386ca977f1b243538c3d0c9e023c040805102de060c5df4c3d95061a9c364808f0102060c327816f020a30aa5eac05100a631dc5928bd5020a193a5c8cb85168e2a0c5c280511952327c5f382ff070e2e3623986b2970b024c047840a969b024c047840b168d2a965a2810315b52a7654c8a9d158e014454fc0fb15b52a760288af915332a64080810716f92a665c280fd17752a5600c800f01c12a4e07e8be2951b2d1c5f3810118412a26047808104fa060a541c093011e102c5414a8780a22b941268b4c950b023c0408cd103052a0e27f8ca694f709fc03c82128cc71a1433180d70c8d195e32b864b05ce193a539c1d903ae30da536cb3f14cf075c6214a63801e006c0dc49b781ae26da0afc15f01e5021e04b80870305297e0a580bd01dd296e15e84c6933b2e345c8838716ed110e30b85f50885174e1e1819a86db0b0c2e9836d094212942248a0b0489174e2e985d70b3a165c4ce4a598946091a52ac2c313e310b4221449b893612744f84a53863e0caa527c3eb07ee0f62525c27f148b01e41074a41891606a451fc233040928ee58e8c5f05f2318251cc5d9072128c60d4844a945b01a403283e6944b08740df408b81a604da00fc473079100460458d1b04fa018c00f801100ca038409e4a21877e0dea509c445141716742c94a0784720912500c2a50a2d27fe2698516852b10b4222408b811602240348295001527e61a8836a93d301a403289e893ef13a467e49f5869e0e6c1b549f186d609144f6c5970bad27ae0318065027527a61aa83e88043004401081b893cf165c4f3455b8ab60da24f3c62109e5065e111819703a1067e24c84a1071d06760ce819f098d278e02681850a3d0ce60308339037d278605480ab1879146e270851a93bf056c04d42e9817a052c0258d8d1aba35c4291857505d2072211bc2370c29275e66484f293a710b4224411380820382062c14b017a044a01cc0390189162e025858a93a310e427684c6939301d410740f982be032c07c49c58b2216924e0c1c718b926fe2158444936f0d3c1ca836a936716042f949b185a20e024d7c355033526ae1aa837a93530f044cb49a586f612f428b49a38a1a145a4d0c5a90c0d2676123899b894611224ccc4d119a9156e2db855a88370fac20d499786aa0df247cc48711f1264e1aa837e931f142c28b498b85b20dfa4c3c2d70701260e11c8283049d260618f83e892fb0b642294979863e0f8a4bac4d909e10896112829092e7037c1bf496f86aa0f8a47bc3ed11ed25a64b28424853b360414e496582fe05ec04d496182da10924aec2810539125e288849709e125560c881ee91f3018402f88f892a7281427843db87b6179c4a8c61909e123e6216847c91ef0d441ee48f5802606ca418cd6b064120be02081b88f33134c0dc40e982a20934074463b82ca03ca1a1c43f068518ae015862a8c6b017c10f8d388c670d441ec463180560c0c316462f87d614a212bc05104ad18b62f080588c5714e4037461b82d2186a314c2af05d9189e247809a842309fc108462582e6188e0378d610ad9186e1168cdc8c2710c4242460f8aa214f2306c54f01b5182e0b681368c13009c0dc434b882e05ca105c20b0a2d07ae0f5834a8c07)))) (q (q (ReplayFast.packedGroup 6 0x2a2e59f8b3d05ea2d0a4e7c05115ba0bd457045f98bf202fa4b0cc3d159d195e1f98093011e014400e80190a1a12fc66c8d1f0716101c36345cb8032003c26a80e112b1115e02984570cae0c0c2e58c6e905f334c1bf45cb8cae0c0c22b8003021e067c64d8bad031a2b4c27f801b04f2001c2e5465788ae000c087819f017e32545d38a8b097217e42f58c228bf30fcc4b044b989fe12e22afc61d09ed115e02b80bf033e043c17c84570a930e2c3274457800601445f084ff00a2273c6a5433985e6119402b8656821f067c00c800f1a4a043a178c4f70d99043e0878053159e2e5c0ec8b9c821f02fc2a4833b0bf2067c17982fd021e0b64178840f19bd0bc622b82f100a22af40a9804702e202c4562410f8a920bf42fc819f017e014455e838b067620bc17884ff00a22af40a98047021e2afc05783470b8a0ce40df8acd00b60c8c554410f872605b432786cd021e157c31084f6905f007400782f305c2152417e8455017e023c040840f082a2afc68d81828a930bcc36b80bf0a7615245d6882f081e10545428b86905f2b2c5a6805116fe054c19a80ab008e20bc0b84b4d80a62e5410c8b9a905f016c0308b6106462eaa2a4c549033d17e60cf85f90a922e822fcc5f9033e0bf42a48ac68bf3067c2a48b9e88231374278419f817e014c00d85f9033e10445a68b3716b62c8c17a8b53105e075458a4b4d87e60bcc21086b688230fcc0288b5516ae2b7c208838508421b220cfc2a1033e2d341838b8f83b2321a5a6cc89033d0a8602982ff05fa31cc0ec8c8a85170a841454ac38a86264428b4ac18a76145a322c0930122007466c8d35001517e62fc8645175e0c1c5d6464585fe0bf45d945f999ba2b2a22ccac108b20bfc17e8ca488b332741838c9a831b2a5c1818a8a817f191456180bf031a11642fc8131084d2a4624581ad0492282c22545f985e60be417f85f90dae2a42561c0bf031a1164322801b033e2b0c1828307195620bc569c1d718952b0e0018a9b15852a560ec8c2e8c8b11640c680bf0c8a2a54569898515852b4e3228a9515a626445614ad38c8a2a5417d8ad2964308dc4dd4ad3931a2b0e2f5842695832cfc5a282fb16852a56049808f1aad280e0298219042e2c624abc091003607dc0f68957155e07e4559495783f607fc58446d7803a003c26a84d305c119162a289950bd6108a22cc0bf08b219144ab82f50dad05c60df81708daf1b5c2a48b3c8daf00640078d250dad27e650180048daf256c29686d692b7006400784d501c1255e22c8541131a2d0c36bc4ff1a951b4e1f689f88c8b116459f84ff167e261429d8d4a88b30e4c0c680bf00a6014422c830305f22a541e08cb718de2fbc20f8c270202196432784dd09e2185c30a858f0bb235640eb82470c89116605f818d08b2191a320cc2305fa30922a4c3791529116600c800f1a4a014422c82fd195e2fac20f8d5488b332cc5f6841f020230920c6cb4d031a02fc22c82fd05fe152432044598126023c22c840b16bd190617c856185fa32c20c6cb21003e1b4c0c685610d820ebc69c857996ae32b41818cb48ac32d340c68093011e116465c8d3b06f5063659080bf003615841bc819f08b206322b0c01f0da6006c36083af0ac206340cf456185e614d22a4c0530036358a22ccb21003e1b4c1d186c8831b2d5c41781d70319067e0298c7118b231ba0c6cc4d060e312a05fc18d017e2b2c5908458831b02fc5658bad060e0c0c61e82f3159601445bf8bb1175e107c5c38101173e13fc0298b950cb20f3416c864f0caa137427886170c2a17d42ec819f03ae111a05fc0bf05f20bf40c68ba888b3015c329418d9a9214bc5c740bf95a62c8417980bf003e1adc1e78ad0817f014c5618051157a2b1c0238d29157e05146b78ad1159e30f419982f5015e13fc05f82e707120e340c682f10316115e02d806115520c8c56642f180a62b0c10c8ac4831705140f385490ac215e40c5418d95a22b1c27f895b00a62b0c4ab8185031a030456085f30c2a114422384f10dad062e0a281c90496039c13b829702ed03060c6818b094d02fe4ad80531586014455e8957008e19043668cdb044209346ae8d711ab6002405f80c105e2116422b8d7299b7255c66d4d7389e2129c30a4d6f820635b61c3864e9a53107c66ecad105f62b3a66dc28f0d9d2c862078cdd003e336c59084b915a12c862078b2099b7103c66d4b21964234a400f8a9509aa352a590ccdd164234a4007801b12f62c3428b827f036535ae216848708892cd627b86589643337459045b189ee0c242d8861e9643101459a805303aa2c826a5c51704fa09e266ecb4d1a960bfc17c8cdd080a014c00d8cb11ac7358c417c451105d358e62781d718e5352e00f8d4a991307646444d4b9a96024c047840b197135862c7824899bb10145d6840505f22ea466e82d91a92298c5c74d4980a6075c5cb4cdd85e60be45d48053172e17c40eb8b8e99b7007c6a54c9783b232025f8cc9b0c9b0be464b45f1803a003c2f8452f88a2298a202ccdb1a920c0c1838ce305e6007c049808f00a20f3c66e8bf1175e101407e89970cb2193c32684f707de14bc6764cdb9a920c1c67182f31a52007c66d8a89079e2a6c28b4d59894a12741c74cdb81a635241838ce305e6007c1e78cdb0cb2193c26e84f70c2e18542c785d90c8a) (q (ReplayFast.packedGroup 6 0x43c2978ad4821f014400e80ed15b2014c0ea8ad681db0074072805105fa2f6c00e805101ca0bf402981d917a102fe02889cf05f20bf45f6401d81ca02fc17c82fd003a014c63681d9190902fe00e81c3017e063407680fb09fe05dc17983cd09aa10140cf40ed8386063407684ff0cb103b60e1839301ca193c1c5838d09e2185466180ec803b070c1c9818d017e0b0400e84ff021e03ec32c85b1021e02fc0e1818d09fe03ec32c839301ca193c1c684f10c2e17d4179800309fe1b5c16083390caa28c4321800704f1043e0e1818d09fe02fc00e810f030e0b041c982a10612167c30e8b34854303942a4810f831a070c27f801d05e60e4c07280bf0a5e0a8401680fd054a043c2f68b34854b03f4029841f0c9e0e2c63a81d718a10a86179818d02ee070c27f801d05820e4c07283090b3e1874150841f16ba0e2c17842a18dae2a120c5c3ed06a20da2087c393016e194c1e8841d06be0ab4087418781fa2c020c2c3e5064105de322850282e3185c1f68351054103b628c865a8117331428c401d817e007407d8171015e051404580c180621892045c0bf003a03ec0e1818d09fe196426481710c7a02bc0a280e506660bf41c980b7008e193c17382e3071a0e24278861d0c2a18842be85a70116030401b80ed030a278c295856b04420a6c0bb418580a62c6a076c2f301f61b5c0488053003607542928ab105ca145c501820903d903060298047160e25b40608b0b0432062a045c63d008e068c0f08aa903bd007617981c3031a03b400e80e505fa0bcc0e1818d017e022c36b852f09fe191419980530a2e0a94134827f024e2ac45578ab504e6255c5558037030a02c410c824b0c7e0ba2045c2fd011600dc291408b85fa2ab41918aff056a0bcc36b84ff066602dc0458cf10799022e030850315ee02c420783470a2e171c5318186803b2a840e180e5031a162c17e82f30dae024c029801d19b2022c16c851715122bd45318af703aa2bca045c1c3017e03940c6858b0782029401882fd05e61b5c05b8053011614bc20f855107162ce459281d5162d022e05f806b084a34dc045458b85e6180a2a8c01d0126336420f8517054a049c03782730a7a092c6748a5f01de054c57842e5828a02dc02382e502e514ae057814506660b942958177049a0a6a291c52f15e5061e02980471aa2148c18a84770aa2162c0c48187160d162e0298b19030a2c222a8c091003608240f740ad828a02b42c5454f8366114a172c56f0ad633a40df82e501d5152617c82fd00a61904608852f03ae301a150c5cf06d1070e07282a10385116600f8658855b18342ab41c3817e070c07280ff1ad9070e15681c316062d6c0b884270ca5070e0c680e516b602fc05b82ad0666070c0298b23008e0a8c59b8b4b043202c412681510c7a14aa156c0bf031a03ec58189910a86280407280bf01f62c0c5ad81c395860ccc0298b23016e02440478047003604cc093827f15762bbc0f6805b006202940a58b2d043a062431a82e90bfa2d2a0c6c0bf031a070c15680fd01fe2d12156c1c301ca014456d82ff17c9070e05f818d01ca01440e18adb05fa2a4a0e1c0bf031a03f454581c3031a02fc07e897b01a62a7411780e516860ccc1568a83083e2d1c0a98a6d0a2e014c58e8091008e006c099827f156e07b4052806f0bd62ca2156c2ad031a02fc069818115390ab60c680bf01a62a7454480fd12f60a2e11785168387063405f80fd12f6034c54e822f006209a455b418d831a014456d80e50a92070c0c680e5168611645a3841f19c5070e0c68b4301ca0ccc05f805115b6011c57c863d028a02bc0b8828b19d20ab41b2805303862c72145c05115b605142b78172831b039417e805317e231940eb852f1889043e0a9838b01d503960c680e50a5e043a0c6c0e50516063429d840584d20cb2145c28b182e0a2c072805303b2303a145c0e500a601441458145179e07645ec428b81ca014c1458b8f18dd0a2e07280bf020e029c01682f300a60144181817102e615bc2a8810f080a07645e7828b18d510160288c8317b20a2e2f880b706be036a0b8c40f02e1043e54a8c2f03ae30e2074c00f0c01039605f8b3f01ca03a457e810f16aa103c0288adf01f60a2a0b8c415080903a64c2853b150a03a45ab805115be107c5ac81530bf103a60288adf01fe193a072c0bf00a22b7c05b8053163e2cfc08780e516ae03fc1cb84270b9605c45a480e90aae153c0288adf016e04cc06d8031157105c61528091011e0a42072c10f017e014456f817101f6039457e85f996aa107c5ac833500a62c7c4c2853b0122011c00d8517026609fc55c81ed00b600c4052806f165617ae512853882e32d54087840f00a62c7c0288adf0122011c00d863d0bd6107c5ac8153066a172c099827f157207b40528b2b043a05c22f5cb55021e103c59f80bf15fa0a2e057828b0b972614560428b80a22b7c0a280b700a62c7c048808f008e05cc2b78ce9055a03a4125828b169112e601880a10c1d043e08780be88af13041bf410f80a22b7c4c2853b05e61adc5ab83cf003e2d540878a8515f9043e07d84150ca502fe22b810f017e2a2a0cfcafb16020bd457e40bf833e12e422b810f017e17e42e589610a762bf42f58aca955308640b849618b96195c4b08ac90bd62bea4b0c2f50cae172c4b085eb1601) (ReplayFast.packedGroup 6 0xe6c478472d919a0e6c396473d90620ca2372c3af07761cf2370c6e10f4a0eec37246e187460e9c370482990520e641d986e490531eb41d386e28e8b24341d3874490330b0c5554327935e0c9a409c90f0e8e0e9447447f38e720e5c3aa47bd8f6a1ef41cd86ee864f0b440cd838106ae109c210812f19c20c9a3eac1ad15dd197e00e865e88fb078c23e46ff89c224d2291c7f310261f5437f881910520ff41a9852288fb0c3c23e4bcf885a11e25d8cb0d185a076461b4b4d969a0812418c33d10612ebe1e2842695bf24a41d3875a8b170e7c1dc874e893713242c5415f835a126c0af443995be11120bbc43902ed2eae168832497530e9c3b145df859a0dfa291c4e301ce148c2ef839096ff034c5d344978996125a14ac48703520a52549c42d090e2a4a11bc4d9046d25462af84448a3b14744a88638947328e430a45a997aa057a2c8c5a90b22092412180d309462dfc1bf4ba785820e025cec48705290f6e1cf83da97370e7c1dc874a972f160c2d14497835a125a2afc59d0abd0a562788cc905292e561d983990e992e3e2ec86148d9308e43644b8783561dea5bfc2c108912d861f78aba96af148c6808a4e88f710b423d4245847209122c2c1ad0b0a080a4e2c1ab13892aae2838aaa969b16242fd49c5949e282c14a42459a0a271412242bb867e0aec1904b4b8dd6039c3dd49ed899627b209dc13902762cd601d80e08bcf179c47283a10e5d1cce59a88ed07361cca1edc4dd07b52d2606780f48b6313242d84b39861e0b041924b35872e0ec43a645e7873a0edc39e45d18bce17440c54b25964a0fa2599c5590c6e14624a7c5050a0e253a596c61d0b4211721b5c3b306d5254e0b7829e892f125c2cb8243093e12744a9479b87ee1e6a2f6c0770bd9246e48d83b511d5296e48d83b90e91233e119829a9183233c4608d1111bd246618b83248c970074325436987da0da22e3c9190b8e27ac3a3810f121d246648c8a5b1659246648489190746239a596c8fd072e24b2595cc67192e2d122a7c0f304c110ce01380170866153a594c3cf06f52c9619e840a901b203440d83f5102920361fc83f710191bee59286fb074e203a592c3b9073e1be22cfc4c90b3d1d663ac83a1124927ae1dc839f076a1cc203fc07f0112060c4f54b1996320e9c1dd88ec96331ccc1d1874c816704e409e80b30305125e3108496962f012c6a74b11834e090a174c3fd05d12c1e1fe8d5287ab0f545504aff87f20e7c045465382220f722c2c6530b092bee0d38a4e95e306b46734aef93762b8666586170946333256fc49d17a92b7632084f6925724ac1d3875e92470fdc4914a598b222962569c4ed0876131a566c3fd07ee24b2565c07705b60cb2493c4d909ba249a564cd0309e12b0e66484f09583034c5034a5f94be057a55fca1304912af6022804106fd2aee3d783eb0f612ae62448ab693af121c4eb89f0956f28146978aa0955b122c2ac4aab99ca27c2554c637154116962d485a49543138428c4a9587fa24a2549c1a919952a2e1cc892e86d7035c1b54a8587f21462536c3cd0841298e21584db199518d6217863494bf282c1244a5b87320ebc476455b899a156a52ac1ad13c7278c6604a4f8472090a15dc2bb14b528960d682489407009c00b8a02940b10bc23c4a03857a0adc2a74673803a19ca24dca0b048d0dae24d836a94030e6440749ef835626fa42dc85b198225124f6c507085a121c4f2cce50889278e11c8d0693a70e8c39a49cf80d232fc1bd837d056e0374014492387f2248a4b9c2db12e5254626c8950936f09ec67f496d8992132c4124961803a1af235dc01d0d751a9600e86a48c030a0c300458b89ba162a4abc023004a07d404c83208d63025404b86b082c3058414846d785a6351a364c0d704891b066a184f08d7f009400b80e08d6f0cfc11386b183ea009c19045f98bf218e21b5c4f10c2e163c2e7836a8caf341c27b45eb8a0a17aa32ac4ff15f1194e2c882488c8b039c67d464387ee0fe448345c1875a1702320cd610c2d18fe1a88a4e8b9b0d4452784d90c7d0da61a888f70b9a0da231fccf709e518f604a8182846f08dc278463585ce116a23fc42f08fd18c616984528c1f0114196460d85aa0cb2301c5970489180614e8cc08bfb06c422945f98c3226ea2f8c4c9099a20222f6c2dd065917ae2ac861713750dc61b885d593da09222e5c01d0d61171e1d483ab072a23c22e0c3a9072a1cc22dfc39f0e790dae1b584a5048916c628284d912a5167e50284f68b170e7c4a9455187560eb437f454988123342209c1490825151e0a68634818302840604287843e0a1a297c3ef136d14ae2438a54814b0294318428f89920a3a0afc48713a5032e065815e8a470a0c2e04443813e1752001c0030b7d107602e806113de017c4fd89e48813023c29d850d0126195c20685448447088c2a34405880a2c440ec8c3a880b07540eb8b32871b06b4101434781a6092219cc18108490c2606b89f485e30f0428042e989c61462172c1a9091626fa156c5f50af50a96011801303710a8611581d283871314133419f868205a4204418d89ce1374271894c830f0d541f24177887600a2045c4d90115043e1cd83a1074e2462076c4db0856110c27940e581ca1b041cf86be81cb0eac1cc86c8817f075456a401d803a03b402880e5017e))) (q (ReplayFast.packedGroup 6 0xf44189c5c70a85082e6c7803d04fa134c28b822f000a082c03c81b28417115413e8297031e149410e8171027204841518275013a092c6cf4171804e008c2868cc71a66025c66c800a8283099c31d8262823304640a084d3031a0dfc0b884c108a5063609a8bea82e3363c01e81a309a61bfc1ae811902821194035837f07020d3425b84bd098213141aa835706b20e4c10582790366063c21283f31b36099c2898485061e063437881710b2616342cb83130bc6176431088c110b60f642878a3e831b022c0c685231186090c11c883a8dff134c0a081190dfe0f3c4d246ff8232050409a8613879e0e022f8cacd124a0fe44a0417190d620f43bd41198232134c0b88393084e0d760998bea82e304640a084d306ba114c25d8517026605c2289c32519c210921aec079007a06cc013835c87bf133c2f8418d831a1bfa1aec11900f2050423284d307be2fac01e81b300460d7401e81b30a2604cc0c9842509ae0fcc30943df807a06cc2868517026610941f987b70a1a0f7c0c947b789ae184e30987b709e222fa3dbc6150bb21e7645c888d10fa344c44c46138116222c28c86390b7a225c45b8d1310f50f7e1ef83248233171c03c8119007a1efc0d94433845a125208cc14108ca1a043ce843300c6134c22984c1086a01dc08c83170052130408e83e5078e102c04a81d10c2504662868a7307d1034608c813902b203423cec7b7086605043ce47bf831e0f1c309c279165517362e686128f4f13944c1479d864a0cfc190477b8ef61e9a3cdc1a70f361e723dbc079028210c4229803d0f6e06ca3bdc2330ef51ede0c783c704f2171c59547a1886212140c887be886701e40a0843288f310bc24484788e4f0c6c19246138f4223644708ab911b917be52785ef1305046e08d83e48bb7210442383ab109905062328140859f13b44f984c684bf2f44434419d91560fe444b4171879a109a0a0c32302821144226803f00c6134c3e7812d0266109421383f306820e4c0b8808b033a184c24a8091059d067612f81f7084e0e4c212834107e62fb4160806300d6134c0f18bf1044e006c011802705b201cc04d840106ba067426b85190c6e173c58c88c482e3050401f84d30f9e04cc2128341025a1144226806312c205c43098495059f025411582cf0e4d05c64b0825f03ee134c3e78133084e0e4c212834107e62fb4226806303c62fc41138023004e0b64039809b08020d740ce84d702e2176c30b84f1123e24f4482894d069e343a0b8c5830b9e2584160806300d601cc04d840102e22f84405818b1035050619182d9028209c422885c7078e1eda5f8c7bf03e5050616c8140963318dc2c18be10fd127ae4f58b1897c3069c5ecc2330401050612f81f70282088c22883c70b8e2f620eec1a703b92ec61da886c8ab7156c46ac4891175089627b86170b9e022c11288830316226a112c3f7199e22020f8c267019f033c263414183e2097c22883c70b8e2f640a08224918b23140c588d483e3097c1e385c700e6114422681f7176207c45ecc2790f991a0600e868083e307dc0f981f1004602542a74bb180c6123c24887bf0036050404d47cd9902311c0fc8c7a8f7f121424881ec84bf0c8c12f46f18f561f343788cf90f7d29ce096851694d308ac0d049f3847e2fc2418c053012220c23e7cbed0a2d1ede5a28c8103b6311a12fc0790cbe1f3c3db8451089a00fc03184d312fa0b3c12f8bed0a2e04b409984250682125404a822b0e4f1c9c01481a1047e09c414c472797b2103214cc7271761097e5398099012e0d04148800b0a2e04b409a813307ce2f8401183c70b8e0d7453481d30332092c12f825b17ca2e8c14c8b45183e02dc4f94be197de29a2539c495045629a62e383c717c11f3e3db807904511ede228844d00f2018c269850b090a123c24881ed003625f40398517013604cc0138023032e0504212842707e610041c9835d033a135c53987cf0f6e1eac3df87cd09e20d3c5c78d10828305041e385c704f22d146518c81193a319c65280490152018419b821914d129ce2fc87948e4f1c9c5394bf1848200a25f7c22b03a12fb668e800a97d7145c489c279045d190e321891297c309e46338c4703ae2d125edc16505211c9e0ed81d516391b5636a86d107ea1b3a342c6850d1e0e5434447258e4a1c9a48dc35307fa3442471ccbf005203741be48c787e617e21d4c3a9118e246a46fc0790651235e26282628753241448f83a91291231e1d783ab11fd05c647188df118e235c0b88d14853332446408299183d244e48483fd1225179e2e085e6965f0fd43ab4a7398aa29cc5974bd986b60fa25eac04301c12f46141883a91b323541fb88d895df21f444c8ced11192afe0c588a093b713ac49a40c7818e032426349358482098a483c15b052123a611c8832907b293c41e48cd8d1e0fe434448c39a0214622e6c86510c6217c2e6886a90630144047829104c11ee61ad83e48a9f09e42a747a798aa1f940e387d08e97276c121472d84fe263a2fcc5f91aa51b9e3dc87a7074a1b9a1cbc72d10620ec41cb87568e5b24443a483a511d51c9e39688c48e4b1c941cc872507661c9a39fc73f07320ecc3a5483191e60e6c39d481389b2132c4eb83610bd51fce0d68abe8e8b1d141cc83b30ea51c9646183a70e491cfe39f83a7120d1e9640987f30762) (q (ReplayFast.packedGroup 6 0x30ac0c18123052e2ffc0a580bd07b6045c2b4823700fa088414243db873e138c1f58ac8848b024c047840b048a1a241aa868f07b6007c0cd86ba87b72b941cf835507ca01445fa81231856040432342458d1e0d5400e819b07f5039634783e707b60e4c07284ef003e13ac20c845507b2126c4cb840701a60e843678667093e091224dc68507b5039634783db01ca126a23dc47b0d1d126e1ed86cd0d1e0e8432c43db87ce0f6c24d8093011e102c00f84190d1e020432c818302de09e4610449b87ce0f6c20c868f0122023c24d86cd09d60a4c1ec86cf050600741fd84d709f6324226bc3e70d1e023c0408019001e0f0c27e80e103062a74203449b89360f6c1ef868e89370f9c1ed849b08310e161fc86d900a601441c28bd2893713ac34783f90cfa023c04080510306101c0b780e7177613f45de44198d1e1ab400f86af07f21a9a1edc49b0d1e1a241fc86a0872313c430f85bb0c2a176430b85e507d60d4c1ed8cbd08320e4402e8331162d127e35382830ced126e1f386470102023c0c184ef01260144205849b04e62a3224dc49b011e0f9c2778053003208dc140854e89370f9c040808f03061a3c26b809300a61abc205865b02de304c58281d90d8103961cf801d0d6612dc072447b873e0ee432740e58726066c072434f869e0e3a23cc237049a28e42084457953a2a2467f44558d1e1b541fc83f70d8d104e00e83fa880f196c1fc864e870b014c1fc838b070a1b640e38c7087f71acc1fc86bc87cf12a42a443df8db60fe436643d98cee0fe433e43c787de0eac5644397865e068c0f1820c86d3115c2294287829a0a1a195c07906550d762438bce865f121c23d431789061ada189c48713e10b76267896c85170c0c01780588513132c556422b853a13ca112cba3168a03f45f2420b80c601a41954121820e03ec56c405580aa09fc090827909a60a2a042c0850c7906f60ab8cc682e3174431f40f78e7a108202ac055037a05c43d280f682e303dc02a8171065a0b641cb417182e203dc1c988c7084105c602a81bd0b8e03de23280f682232a6457c8a9f158d03de07b805502220cb419482d9061e29b41f98171117e22e43ce8b8f1a2905c6045879511aa22ec55b88b6822301540de811100aa0cb419482c1063e22fc27b86170b9e0f9a088c055037a015419680f7024201541608329061e0c7c10587950fd221a444581711142175c1f683690466069c2d3811106e1082e1948319063e359426c84f10c2e173c19784910116259469141f38a12228a07bc0f700aa06f616c832c81ef015419680f7037a253c160879503e6069c3f441f387be222c45583ef0ab612940f982430fd107ce2cb88d50a21044614f811101a6182a0dec055065206f4228832c837b03dc090848307a209e43e68c9d194a2d1417e87a881e301a407840f786ba13dc30b858f01ee1fac02a85cf0f2e06f40f981a3048622f444688ad1132127c14441f388a60f1c21a81f302eb05d463c8b6f03fa30fa0dec2c1111a22b41f78aee81ef03dc1f9808a81ef0154194805501ee0cb20bac17503f207fc5b6417596d207ec61a40f782ea0c5c2328a03061e082c516822502420d74340805505ba11342288029045606f44f980f714d212520dec4f70c2e18141468271037a0a0c41c8479106d08ae07b84950b9208ac18989f303410c4e141877c82eb0154194835d02e9089602a832900aa04841ae822508ca1a040348a03062e022c1f9820b01ee125419685ed045611342288029034208fc1898783034e1f5a112c4f70c2e173c2c784650b9a0c3c19582c107b20fec12184a504490fee3cd808a87b31fb40c587ee83cb079400583d90a410d7602a832909ee185c2e78055063e0d7419682c107cf228c0c5888c86bb0c7c27b86170b9e0154045832d05820894321818b069e223a197c5cb003a062c35a43138fae278c415428987de122424d420b823a1ee20e4c40b07cd06f663e8b7103fe31020cfc23303c1048613e805509a6145c0908d3f041e27ec005412189a609f428b850d0a160fec0f28121001605d619f8a030641048669881bd03f6001208cc02311e903c615b8028813b027443983af110502761d58bb080e301c45c48ad102022e02038c07115c6041c5de407181f603f45814055823209f426980710a2e12ec4be811904fa01c404e818100aa0aac08c84d304fa145c0c08503081e363c002805f0a1612f414b89cd03ca14946a28d67009a0624090812901e209d4507824b051205d42b7856b0aea06fc0e4832f13690486228837e813b0464269827d00e2145c286822f00aa0a8c0f285031ace02740908139079e03c42a184bf0d2e067c05e84130a89027625e812913150156269827d0a2e363c002805f013a002c10f853b0a8201e416c804f0666280c105852d000604bc17a815500aa287a038c11906ba01c20b8cabf111501c613e829700c6134c28b84bb081208bc29084530646002c15181e50a06359c0b88139024203c40a184bf017a0c4c20781750ada350408b840707b201c430d43d98a1634b44fc43138a6a0c4a0b8c3230016142c0b8807903e627e21aec11904fa0a5c269803d1b1e0d740c085170a06142c117800508ca082c02f81290242050c13a81130046030c0d984bf03ee012c0f282a9042e359c1448d4c86bb046413e84d30a2e) (ReplayFast.packedGroup 6 0xfec45a435386a60ff41c746e38be225120b9c14302e5070605781c08db3138c5424327877e0c9a18ac3330629106e2858998832b065420d444f813e113a2b8c50b0ae11b562438812871b122c1c645858916161234dcb9b0eb1084e13d82128af31a6c3d24305881e2d82180c23f15a505ce050817285f3089c2418954838712dc0e142f786020be417f82fb05ee2d42180c5790daa0c141808b548dab32ac1838b4e8da3349c64d46c787821082360c0df01ba05da0fac19103e91afe6c982128d7b09f424f45a585ca16946c541cd839a06822f5c4c90bd51ade215845a8d6b17d42e784450a1e27d2359c2e1007e0ca2353c46f00a91a8648883b30ead1a6e34d83a30dc91a6e34d83a70766239234dc72f07321cc22f3c5e70e66239c3a083a5121107e61bc81fe80d701ac0fc8b648d1f04d41964689981a2f340808b1c8cfb132452845538af6077a1a5c1ab099d01be01a82c5069601ba267c4cf0aa614442ce85970cf91a1624581ad0bea163c33ec545088919de31e84c1130119b61a184848ca3121c40c41ff80861afc170406b80d607e45e181ff17ad193e2f889488c87009c11381ec872b06ac1ca8248887f10fc31e46278c4e190c57b81d71815190e0ed81d515e9189e6018af303b230022dfcb4d08890eb62488626872b282c223410f821e0e541d983b912110e56087892d021e0eb4487426584ca1d843a383950ea9089611285bf16fa042c56d45bf820a03fc563426584ca2e543a04265875616fa12fc4b7098a099212dc25b04bd19061608d468c7f05a4205463d863e121231dc029197e177a0aac33502aa06fa30fc22d13bd182e380872305061c3a304c27d055106660cc81d0890310c4229418589020612198c3d308190ad60778ceb05690c5617a862885630cc41588314819f0334067456180be087c6ae42f985f215845a942f985ea0be45ad460387660ee448b43fb90ce0a0c41a425f983e2be40828bba83fb097c45f41f987f607f40fc8b6687f72d8c0fd8bc487cf0f9c1fd41c1866607022b7c56f154517f62688279135917be141882c8bdb141443e41bb85c2009c0dd4015802a009c17045e38086030c0704211877e109a0e4c2d9041502361df898680cf018c033821081130234044806900ca07222e8c5d10bc62abc0fc8ab48bc707ec0fe8b0a8baf0a0c59d45d195662c240ff8b268b9b0f0c4d845c7835619044dd436985b20da22ddc487138916b618989d70bf6127430145ab95860c4a2bac50f09f515c6286889e85bf0b7c2fe4435886a06bc4be456f85fa2a6a054c0ab015229aa2b6c333068915ae26f89e7149d15a640e81a90eed156e022860905c1153e0d581a70f89151625182428a7f06e40c88a4a8a6b134413c897a8833122c20c452f8302108a292c5270b550a2e055828a8a47121c555422b89be08aa28ec3b30e9d144e26a8cd48a0706a46b541f184c6099c0b281f101e510660d6841889fb2c4c17f8c4a89f706ac20c44e585b20dea26bc4d909161f5224fc4d51345126e1fb8d5289331e3c0d5876a88f713644eb447980860dea22cc4b711ad07d611381f488af069c0d4882488ab11543e981a70f0111560d581a90ed1096e552810d02022f92081c103021a04045ee410382062b62122c25b021a0912081c103166d096e58a810315a9074e0e981d104b60662227c02b00b110e618783e2852f059c6bb4121852e0484562441b889e06ea126cc61049a323a1a5c5710a7d04e6057834a816702cc0ac813883830bec0e0404d8096013412844198832126421c441995c213ca0ddc0450375104e1cf851c8823136c28c44078a1a33fa1f3c3e70dd20eac37143fb8f6a1f1c1d686ee87cf0ee41d987b087bf20a43de43db8a1633fa1ecccbf06f5079e1ff81e6872f10b42ce85ad072e11121c8c27b05510e2627285ee856b0cdc15a82ec870b02e40a18116852f041c0808b7a850b10244ad8cd0848b04045e440e598ce0934648407d89aa152200fc07d003e1a241c9868f052e1a8200fc0e50d9e007c3664145881219e200fc8cd003d039634780e50cd619b41fc801e81cb0914072807d0d1e014414280e7003a051400f83f907f60f0c36280d709fe2df20a2c0e5050a039c049808f08161a3c02883df028a2f9a142c24501ca01f434d868f003e0f6414284ff15050a16204826d08ad091603e868f0032003c070824507be0f0c2094245803e1a6a0a2c24b04e903961c4868e80fb024c047840b01ca1a3c028807d028a0914142838507131964203801e870b0e8411242858a021b32122c051048a193c1dc8224848b01441cf8225080e32a20a2c68f028a09141428689052f0fe4045428588f609163478145048a0a141fc83a108b109160a2807d0126023c2058245050b1b3400e8b8c848b1a3c02883f9003e2b945fa8b8301fa19620a2c07d0cda1b3c347808f0102014432d83a100e205b40c181450db6104430b861f0b9e16ec29786c5132e115420d86d0828b007435e86cf0d1e007c13683d908d60e1203ec6a10032003c0708689048a1154049808f081601f4049808f08162b9400f868f00a619641d08c7703b2323203ec4e30d1e0e7c0298c7700a22fd465c838908f22b9403e8101014e0514328839f09c608dc110839080fb138c347839f00a631dc0288bf519720e2423c808f0102))))) (q (q (q (ReplayFast.packedGroup 6 0x11c04e824d008e06f411b84df10ea21cc12281750502096a0bac39102e90916439886d02da0f1c1fc886e846f240c1d487ff0356278a11ac487072d06f6023824d0bda213c42488410bb6211c4ba83ef0c2e06f414082890efe0e440b684d9108e21041e383f9108506f611a884e808f093413e804709aa263c0de887d048a08dc1c98cf4848b137c0c08281072221d41228878846f25d430a85990e2221bc4fb82390fb106f6126827d008e13544c7884f10921c0c42584d904ca0a040de823684cb06041c88a930efd08de13e823710860ff424f8844808f093443e818110ea011c14083910f0a135c3ec4047808e06046918236849b20b4126887c84b7104c437424d90ba1c441088711198218542cc886f01ce1e9c3ec424595261e1211ac8470826210a023c393013a21f40238b20846317bc42e417982f21f62108c3a710dd06f642683a7108506ce2f98587065d04f626a84c705760dcc1924105848a04f46048105176d066e0d381a90ff504f61228af2803f007c09e418992021cd41d388ee8307293c0bbc1a314f505d6416878514aa1f620a2c27f112902ce06580b28277298c3fe4007800e0992090c0070d81045e003866c8217001c4b44103800e05da07dc007075903ce003861e81e3001c31d40ef800e0b3a074c00707b1039600380f081c3001c47140cf800e27ca05fc007139d02f6003861a8137001c04d4029800e00a2049c007197d02462ea8308811f09fc03c832b027a0c3c329408184fa0f6a03ec6b319dd01c61cc88f280d7001c1a140538de21bba028c27f0f09007e0de813e803b0b341bd4019819e03ca003c007028a0072007c2af0589001e00386bb00a6001c007807d0039003e2e583b3003a0f340078181003d003e0288019001e03840384053800e192a023c3f30a5d006e0ea8970800f007c00e840900a6014400d806b050a001c14884b1095209d4135818106720a0431383f3017a020200dc00f0036011c13a81b30521011e00e80930122023c02980510032006c13e8181042204ec02384b1095212b4135854b198e18f42348494817b014c0288121017a26f40ec895e817b040407d895881031964590865a80d7007413d8409001e006c3cc8516808f152400ec0811b0e05d400e8047162a039459b4047808e07640744047803a014c61980e518b500760c18175003a03a40ec81db172100760ba805300a2007456c80bf15ad00760818175021604bc0918183051e014c023801d16362c7c5748ab1172208d4118805d029600cc29c81bf066630c200ec10302ea042c097812300d602040cd81d516622bac1c3801d0496071c13b846b0d95007605e814b1662007407782b50aae10146af8d41022e0f4c515831708ee17440c48b268337040c0ba810b0102048c035828f161e2c2c5738387046a08c402e814b017a11cc13b824b1ae20ccc589410b830601445bc810b033607545e0410b821604140eb8b76833701445df4175803601ac00781b9010211c413c4103884e007a035c06b0102066c13c406b83060a3c028865f0466040c0358af71772041460c40e98306014c0748105187e075c62d40e980a601445e281d7179501ae32f80910306014400d80e9049a04cc0f685d102ea0414035424d8102102467f827883872ebc13c419b881226620c1c64b08e609e404040e580a6076c0ea8b228103191c338828f00a20064007808106be038411281111506107c072866b0d9a035c5be8b9f07162e92072c00f00320d7c07080530306039406b873917250396028800f00320d7c070811102da014c072418380a2003c00c835f01c208941c98cc10c2e163c364866701ce198c5be40e58cc2199c13084f505020a72040c6810ce2020436186db01ca066c33d81830d99066e02980510335060e1478091011e092c141829304990206340828f00a21804040825b01cb0efc00f40818d020244047808100a601440c183bf0386092c14985d701ca2f922ebc091011e070c1258293051e0e9c02886cf0bae0a0c0828bde838719bc047808100a21a040c183bf00a6066e0e1819a8c03014c0288019001e03843628225022213641c9816d09e2180431086750b4e2574130467386f22f52126c051049a2f7c1c38c908ce320c41478091011e11cc149867108ce19cc14189608ce7007402989c10d7109360298051049919c62398672849b09345f4429180a60a62147c6a5051e11a4355428f8d5a01443988053051e0a04130867109b61a9423786a9038e0a442158b2c851f1ab414786ae8d5b1a9423986ac8e83076c591473184f211cc352459b986e13fc61f43718a1e0dc22b4c9a106b9153e2a78568850f2034398881684cb32fc1bf410f821e09920a6c14d050e166c6a08d2a82bb109c0ae84208e7b0ddc5da41e98a0a22fa0c4c189043a07a239ccac703b22e62399c42b0356111a398c82307fa203a397ca95128d1c360d48b868e0b20541cc880a87371c141cd870d07321c1a1cdc39b07662162382c70510a20e9c42942cb85961c9a37fc05f042e3572378c9eb11fa0e8439c45bf891608cc0d485be8ddf27ac3aa88f1076e24b2374c163067a347c0128cd88dcb1394260897c8a47132c291451b8a36185a2f7c5ef10f90a4626d84f2845b08b4148451b8b9e1b4a1fdccc30a35088605b84b8843f088410f8c52871f) (ReplayFast.packedGroup 6 0x26bc1df82c4807f359418f813f19de0ca401f8075041219dc08b811f01f504fe18f89a3095e0f8c1f48163027e03ea162c31f06aa0b444b7898102c60b12250c3550877231c4bc43fb877e0c321abc9bf07f617ca147c51b12e9024606b8090839b10ec0e64185867e061200ec357003904f6147813c893f264453781db144d0ee6495839f07721d4a1d3c27d04ea0a9a122c245074e0e8c39d4245848a1d5a0e6c23f039911f61a0840a88bb24d46cd82608673143419c445b9102035c38b445386161082222c63100a9068626381a1012508065cb8200836706cc6b5443d83520e5a1d9c2e7076510be26585f686d301ac1b48028831313bc0ea8188880b10ac22e43e1861633ba1efc3ef11490f6e43283ef10bd0ece215845b13661112142c4c505090ea621e83698c860da21cdc50516650e5e26589e486ef0e74384436f934e250a1b4c31d09090d7659283e4869b17c432786e307ea24f2012c02505c10ace1a68b1c80a7014c4f582b2869b318417e8c64865f0cbc5f98cfd16290cbe62d874118650b5e58a8c4f05fa31320ddc45103750b3e2b48d6a857f150429682f50a7509ce36882730c9a2d0a159c2b3076e0e743aa42b38ec20e94496428589860afa139cc5705ea2cf204cc0991ad109462658650849f15ec0f042318caa2c0a115c421064a05742d94225885e2a841c1845a83ab0eec1d1874e836317d430281af86262ce41ae41a593a2040c07741838a1e28141678aa0821312841b740ff86d20b6421a81b1000d023e369818b01a6023a074c42d13ae0ddc6b5406780ce184404d40bb81760ebc1d1880081771fdc1cc87f4811b02ac02c404d8ee20fbc3bb4047872e20041cf880280731f6c1f787e0806f0f840b185b2801b093c00680370e160e9c42b4037801a00dc12787530e8a0f641cf8737064e1d7a01bc24f07660e9c00684df072613bc48683a909e6185c2c7839304e61f9c50380d30449003612784ef001a0e6c01b800d049e1c1c1cf870907460c9c3814037849e0034277839b049e00341d383bb077221541938842801b0034127803709de0f7c11b84df09e60cbc30b400d849e011c006846f072600e42b581a30dc90036023824f01d20c9c00689d30e9d003600686f2808f093c142846f008d003626f84f30c2e163c503856b0c2a166411c804d001900e637a83a30df100de127808d01fe042411b400d806e13cc30b86050a0e132421688f913ae06942b280bb0566003401c410989be060c27940ff89be13cc30b858f072613bc07f81090d4e1bf2084c4f30c2e1814243842d13ae0ddc66540ff89aa281c069837d097a3352074c6fb09be13cc30b858f0bea0e4c50380d3070227ac1ed82d707590236127834d011a08dc26f84f30c42169c30a85990c2e163c11c8a4f140e03fc084825103aa0a7a046c24f07760e9c26f834d09e6185c2c78393008e101404682310456042450387d8811b023407480d3140e19a2074c2d7011a288406f84c101d206bc229440587720eec1d388ed0726261c56086fa808f093c1dd84ef080a0c9c023440587720e9c26f84f30c2e163c2fa83930df624a450380d307b50d36277824f069a1c94277827309aa3354146860b14ed0d3612784ef0e4a093c1dc83a709de0d34464832700a90d3623e824f07760e9c26f84ef008e0d34202447d84721f5a202c24f07720e9c464434d919613cc30b8507099210b44eb856505820d32127c24f1072101426f84f10c2e163c12787e715f61e4a202c24f080a1f9a21cc1ab149d093e12787010872093c41587d109ee18842d3861d0afa127c56e877d046611f46c5449f834e1df223ec10703c110e621c84ef08f31b5c02a4439849e20d427b86170c0a17d4243842d12a20ddc189434d869a288214ac4ef0d4d093e27786a7052a1f8c14a824f09be13c430a85990c2e163c11c840516222d2c3d387ca880b137c27881838c2e163c0c1429589be10e420282948873137c27886170bea06ac6b54295852a1daa127c4df09e2185c2fa858f049e10e43cf8afb0fe110e66b58413835606a43b6424f89be13c430a8599080a232c3f8872b01ce08e41c7824e881308bc68c440589e2185c3028487173a10b42d5837783460b040a240d1869a0dea066c0f51aee0334068435389c60d4a0c2c4c1030903261bb80c886570ae439e42bd86ae177a0c2c2bd030905160a2847d06550f6e5d3831287b30eec1d1875280e301c41d183af12210f1e48e83ef128d096e12d888107d6220a047c2c1011d0eb62c58ade8757207c1f78806875303d4255835906f90e5e1d58a0087230b44196429392460a4a1a1ca5b07562a2a15ac60305690ce62698cd0865f163c57d4305860a2aec1f687c0827f01d41944041807a010409f4309940a0b3e1f98438819303245ea42c59232102a0bac1750a3a242a15ac75b07561d0a00bc027002e06da14ec25f03310a4e397893e852309ec35f428f89aa14341aa84c6850b0e9c1dd886e8507100c205816307d10996260812106f9096e1f683ef1135093623c837c848b0eec4794237846e1bdc1d38800846f0e641d986f8837b1a841cc83a70e9105e60bc892f07721d5a0bcc39f175105d61d383990e85027628285071295011e023887a80e301c44754047849a011c13e887d09aa263c43a8879085a121c26c8178808f)) (q (ReplayFast.packedGroup 6 0x11c27a4009889e027c2f0400180de317c632800f0bc62f34000833318c100060528c6700020e1c630400180ee3184000814b005d00060528c6718ca00d4179803300020024298808d16390026293855505da00240754077963a3194606803505e601dc0618b6a80ef02bc0198076818702946338c65006604a45fb8143027215cc2bb811680df030c606806f18c9030e58e8c65014a319c20b80af006a0bcc01981eb051502966328b1d0066030c62f800f146a02945b5813519fe0f2a061c30b006901de015862c80df2c74019812f014a2daa01ac035001e179c63340358792003e0078c60805f048c5fb400f801e319c63282fb006a00bc4374035801e319c632835f05e60b4462f8c61005e00d45b58c6105a2317c179800f18ce31941af8033062a16e42b183bd082e04bc6064035862a00d4162402f87060e1c6348da31799003e632837918be01dc1af8033163a00bc14585330aba003c6304025869a05f4012403982623462019cc65006600e46068133009b28cc51a851680670a640198c5f008a114429f81b4806701dc58e8b6b18aa00cc2d78b1d18aa2dac02680338a7a170c221803303ee07ec6168c5303220be411381ef18c611dc158404d98aa2c7401a8d5b0532076c0268c61055e0ccc177800f062a0b1c273842b0d6a17fc202404d8072303407e8bcd18c20abc1638441054a365a01ccb1d02da0434633804d020e2e4c34481c100720594061867318be28ec07a824b08b2046c0378b35065901be63082af17ee155c63480a706be04740378b6a823b059462e80950292029c024816b029a04740c8829882d70d7c63082af005e31740a480a7009221bc314816b077e16d408e82870aba064416481ab185900e60b68038838305b40658688829b314c10f814c82d7318462985470ac200246ad82b305d9053602e816b00ba34ac0a6856703cd04760f682070531045e0e08c60809b30340268b1c811336545e6407786062c72026c689020e368c5c940398d12041c2f48b92802f096c00b86a700ee0d6c01c804d07de223203bc0170d4e022418281f7063e0474246847507c201dc08b83170446043c197404d915a00e6182835709b22a4c190401788ce11b400b8305009a0f6c01c836d064210ac17282e10b7d030611981a70a1e185c31085830b1e0304102404d86de13bc12d827d060a07dc1848339134606d400b846904520f445134017860a07dc026854f07de005a184c33906de0c241e3857508790c26669825b06720dbc21d89bb0c2e18543028cc306e21f9c18483aa86e3143c27d832086730ce412d436f84fa096c2868cff06ad0db644383ef114d0d6e44483ef11510a9e69e82a686430f7c442431786d2064421f4305860a0d5c18b83210a1e13ec01c432185ae22941f7832086af222c1f788aa823b04741ad898086430b5c44241f594f607d4525430589a20c8418289990a1a096a182c9a306090c8613f83178f0e0fbc3c643098a1e0c2420842e18bf6165c060cb11049208f411985a70afe233c6c581e1020e051c25c83ef01810b5e2368478857f1ac468f429184f207c2084c5b70211084e26a854a8083060413e821300820a4215ec0d706e20db215ac1fd02fa0e3a132c37305c1091e1e984028453011c15a841907cd057e0af845703561de20afc4570f91034621681ad0996091c0af858d0582034425341e5890e0d5a0e6c2d709fa0c1c17d8b0e836f09bc27582788243153c0b784130fe2069c3cf40178f66069c4024011891a00442768016812704841bf40118022003200bc48d09aa005c28683550d7a27a44b9800d012603bc16687268127005c4f4850d09aa123435e800d0a5e0d542148092802f005c26084291aca0994049c12106fe0b0424683930abe0c4c2958446802f024c4b9848d088205f40e68229002e237c0db81e484533594049897302fa135407782cd057a17741964017888211a418b84930642292c16680170a420afc2a441cd89aa009c18081cd09260c820e6c00b11be34c40e64093891a135422084bd098a05f415d8acb1aca024c46f8229039b06d40e6429396822d1c1eb8aec804b0094149893284bf136433e4257877e26c20adc2f50ad90096149836e8027004c012409b8136095c0ad825e86eb1cec3b382e70ead07c625b81f086570dd4195830c8aaf318419d8c68892b120c24a42df89820b7c04945518a1a26da178c4eb05e1152e2858cd082e3351c46f82c1061e05c22a4c1ab03521dba29cc27f080d14be1aa830101c114b60d589ec8a5706ac3f3404d835206ac0264529835606a43ba429d89d6134414e82608a4b06a40d586dc80ef0b5403b8a52876706b41d941f1898213140f8451d876233ca28dc4e70a5626cc31a40e1803a038416d80df07010e5e24581ad072d13d6410855110110d761aa835c813306b426f8b7f013113c60d680998996026226fc48b15e110f641183ef10150e9e1d4807c858b14940074097812a025c24a417d858a110403c827f14f605f46c9417f884e05740bf80fa858b0044006844109de12340da827105570a8414c417d80ee183a0b1c0770c190286050862480fb0c7c03e40f385a220ba04cc52914b20e5a008c2ab02fa00440b1809901e50aae277827d041309d41554073863e01cc194416389de0e9a09fc4190f0d047e245843c80eb) (q (ReplayFast.packedGroup 6 0x5d62a1867882e709f42a189fe82d727fc25e84e482cb0ec415e415b88e6056a076c181175d00be076802f102103b60d580ec82b719e42a1886f0a760bec2a0414d9892075c5a3411d8a0212cc33c40ed834e1eea055c0ab01da0eb423789ea81db02ac0768164815702ac1ec8177077203b619380ec8157121c28380ab023a097c0bc411d890e03b405585eb0a460b041fd824481db03b4055873f0e8a14240378175090e0d2c11b40ed8726056c0c4839309de15e40de80ed02e605d2076c507023a02ae076816b031206f42778579029a02ac43f418987260d544d589af09ca0b040bb824508f607520b5c0ed0726056e3a283d9135e05da0a6c393075e0e644378173029a0d7c0ba414d86be1d141b1836106be1b542d6870481db05340b5815b064e05dc1dd80ed0582351c37984190dc103b60ad816b029a0c9c0bb83bb0746143c07680110ea105de1088710829b05ac1c9815b064e05340c4416b82d60e4c27781750af205ce169830c82d71d140b5836107da249c4eb416b82b60e4c0b5807901ed05ae0b587ad12221364549416b82b60e4c26e89d7058208aa0b2c06f031102ae4dd8615198618742d08399015611a4443415b802e02441c984ef07d60ed41cf886f135e1a6a0a5c2c305790526288842f0b2e15120a1cd6b0fcd026604c871f0292052c38d80770122050c379852d07d614e438b4099891a02620a4c6df0de6052c38d807701221c8c34286370db21c5204cc71d0132050c39184e100ee024428284d102921c5c1fb85190c6e052c38d81b10e3e1cb414486de829711b40a141498e3a02643918505028614344cc86f30dbe045c236871a822f10ac1cb40998e46138404c80770122050c287801707d6023438b840708da1c4438a827f0e361bcc1d986de8133050c233871d08da1c6c21586f3035601dc04880990a1e005c1f589bf0e2e17ec4cb8597068d0266391850502861344296811f0e3e1cb436f4077828611cc03786f300ee1c7c04c81170e261c4438d81430e2a146c0a4411782860f044d589a905820b64069871b1522004a04cc077022e1c7c38880990e2609440a540998de601dc08b871f02861c8c28283c1029a1c6c24380990025045e38b871f02861c8c1f687130782053438d81170291053616c84e507020cb425e813513fd01de0a586f30e221c8c2828143002606b403b848b09e2339c06982c105861c4c1e0838080ef004c3888143029a0b041618713078201dc11540138026050a0a6c44103ee0ea40a6835f07da01f438b414d8de62e142fd85970b12169c0d6814301021c3c5488243047a290425c8d8a80ef13444c789a906aa01da0a5c06f0e350526233871c828701bc38d81490e3e1c8424381428293123438d81490c2a330c30b85f50e2a1c8c390871d05ca1b7c01f8b070e2d052639189bb0e41050e27d86f2827309e464e4131885610e40d58a12803b09b411740138dbe004c1e0801d08420fcc289800311bd004e268844104fe268c03c8d47002607fc00f4109835609241ca81090b290476243825e822f0f0421081b107e62aa2086c50d057d03fe15c826481fb11b422240f987da18ca074c1c901fd02ae270822480cf09fc0334045808a06ea04fc48701d1010603c804081231f8404f80ab115622442368719012206ac45240ab8fc202ac4528419021a1e3430b80eb8bea163c53d81a30486128c07540ab88ca1f84055878d083203e445240ab914e136c27986170b1e17d43f08a7b0346090c25180eb05ae229204fc7e1013e11cc45580fd01f22294055810d937622b207ec09f01fa11bc45240fd813e11cc45587e108321e3406980fd072613dc30b85f50022229c215817701d503f64d8809e81f311bc04f40eb8c82111a057cba109fe2eca04fc0af00aa027a057c46d013f027c38c40ab8c2e06ac6b0409f915a21cc45287e1013e22ac1dd84f70c2e173c05785f50356171c32b80d30946111c1608612813f027c05540af9106005c161851c813f0204452809f0fc206ac13680af036a033650b8678815f09ec03c82a68157119c43988a50fc222b445380af09c206ac432871900ae02ac160889105ce030c3c680cd1ac217fc35b40cd81a6335c1bf40c3835608cc342824e815713840d587330be617ec2c0857f112202ac31a850b115102be28284d11106005c161825109be22a4396878c8157015c0f082330155027e0be88ab08ce229c239809e815726643c640919106005c04840a58b1e10e204fc8731066071c3f088e903561c6402b874b03bd023e44b872101ce20ea046c3c30e4211bc38d82d1072613dc30b8d470de61a1436f408994a60d544c98129130101de095898080df11b435340598e1a1f2c0d3882680131494004404d89562d24066404789c60fe4266839a806b139c175834e80670d44047403181f20a5c5a483e4805f06a43b940098dd6069c37e4001800230345198a35001209a45b5402b868210ca000c2b318ca3184019800117262c7401680a700b214dc2bb802b18c60cdc1a2402b98ca3184019802b18be2c7414585370aee02ac015815b18bd00ae1918b6b001300045c9803100662c741598008800300045b58135009900060008bf702560132000c02f181a2c74015809f0002103c019862302e500be0918bf7011200bc58e809f0c5500be03680c4801f) (ReplayFast.packedGroup 6 0xa8c1a489cb0b8a086c056408b88d2134c6cb8023054a2fbc00d405180960bcc010810f09a213544bb898d132a257c4c880b1066a261402783cb019625ec20789631af20d240a7897f0b8a086c028404b821e00ce26884d5020200fc26884d5079a15ba010c10f09a6012c0d18021036a0c4404581190066038c247848d0922145426884af02160d3408d83e301f603d44e440e389a2134c4988515127206cc0f18a448067134c44980e309aa04742e488150aea02ac4888515095e185c30e85cf0bca08d449d89790066228a08ec4a909620a04135817c8117012c188808b0233265453881d91491022e1c58a65130a076451e404b821e134c28a84d10096006c2308197041a04640af805901160e2c53281db13090466514838b1439012e02584610035012e26884d308ea012c08785150036065c106849f061604644b58a23145228445068a1d143602a40a983350dfe356c18a411989a600ba058c0a9016225da087c3930842134426a810e8037046400d896b03b2282200dc1db003504664bb8a1103ae28ba080c3cd132103a6268827913fa14d408380e90bd217f207bc4d309a20132074c9c712f604044fe40cd8c1629d2026c2b514e90076268801d19a100fe01f846710ee013401f846d10ea03343ec852d10f1013601f850b133203a443a80f70ede03342f6804c821b148468d40f7807e11b406685ed10ea045c3c240e988da00fa066c10d007e033407488a307da0fac47588ff078201e420d80f681d314344cc803e819b03a408687ab0ffe092c06640e9821a03a4427410d8fb20434287803f08da21d43c289ef0be6330c2c3803f0a1e13444cc872d0a1a21e443883d51409043607487d9019b00fc236887505ca17ec2cb81a903ee09240da882d021a217413680cc821b030c2d281070e2103a601f80e908da21d2074c50f02621f6202ac1c9086a03a201fc87b00aa00fa082c14700f500fe43a803f0e2103f604e855881d30b7c07440f5844e0cfc24a40ed8a1218ba074c2d91651039e0558617099215642f581f2815713dc27984db09ba26ec055848d126d034605d8884817b1e14161876b088212640b28098817704fc3ed40a18a1e0a7c14d8205028e0282002c00506c902b60028154814b0014056407b800a287a038c0050a3d014600281be807f00fc0d587d8807f01ec0388419007e1354028898e80e300fc26a87ff1376185c052898f01ce0044068403f817a110403887ff0fea02ec26c8b9d0fce03a414787f9007e0e9a074c7ff1376185c2fa80bb0fea17b453d876f0916112c1b3859e80e301c44dd86171ac2035c436407191d601c406b8adc81cf09fc3b740bd817a1104277847481a31064245813a817b068c246807b814a185c03d40a58bea35ac43c408d817a1092044c3b1029502061d283b712410186124850f0b2616744f7405f838e02940d5855280bb263c0fa405b811a26c2002c6a3000a185c07640058cca03442c180f500b6017c002865d071a1a4c21880e712f9001606880f5000a068c02e869305b2120202ec0d103560016002835f0bca163c2fa80f500ba0184124824301a6128c252849d01021a4c2238ccb0582143c04483dd0d19034607480d1007e03d2074c10501fa19740d1858301d2016c02f8bd8820b1a4c2c180e900b6290432e40fd81ea10c407e40f581ea001434c810511f103d634c800501ea0416303861900f503d607a869508ca1a4a07ac06100be11fa076c00509b213cc00240e981d200144dd86a281d319fc30b806f01d21a4c002860511f21a6454384af08761a8a074c6170c0a034434988f904261a62068c5e500ba0184068868681cf19742f2858f0b060174030805b00be068c10182430a1e1224252869907ba1e8418f868c81a323dc346408181d21a1a03dc0ab09ed001634e807b010219fc00280910cba016c02f80990cca05bc11981a70402362a040c00500c2016c02f8081083a1e8c4cf8a57024a1ba4212408188e6020467f864901a21a2c1d2868281a3119c341868b00ba016c34a82e716ea04b45fe408187821a1c33286490cba01bc02d805f01ae1614349407b8d3a09f4040800580c2017c20d89990a1a1074002807b12ae0432040ccff00be10743d18004801f10643f584d909e6185466186170c0a122c282867d09ae003c04883eb00221f7c3f284a106aa060c3f3400f802e122c0078343092e1fac007c017091613bc26b800f0b6101fe55e81b8805301fc014404d8856047a00fcd0902b6039c04080d1009a007c379827d01da060434b810513fe1154322819b0edd039e0ad801f0de605cc04840d182b6007c37980d101220e842a889b7050e100c55340d18aa209ec67f811d0842109c0ae840d05460cf4005401f99ea007a040c1cf052e108a026c15b1a12134408c80f519a2150c25f83870a75007e068808104fa039c026855100f2007c1528a7a809b026404080e71a12056c068827d009a05ac06b888302e70e840ba416b836a044c4ce40d18102039c0688a7b0226148433c4113834e1262073c17308e2179a068c11302320b5c15240818102334c1be40819a12056c13e804d02d6020423980d302ee13a411c817502f21c442f6887501ce0e8425f88fb136e03443c24179874a0e743ad85bb0ebd05de239815b1a1205d40bb83a506ed05de38883a1108d)))) (q (q (ReplayFast.packedGroup 6 0x20e00288ba80bf00143ca4055800a20ea026c005111500d6002869e802f1484006400f86aa0072002c0050036005a002c4ef0d4e003c00b804d00be02ac31085a70c2a176430e857d00aa1f8c3c788b510ce22bc348808301a20dac0d38d8b119e08cc0ee81c5028e0784053889307322bfc00283ff0069017e27786a7000613bc23a8055891a005a020c00300a9005e14a8017013600f42778912802f003c02f801d002e01043c78093036a1f8c04581a7021a221202fc0ab0a1a00f402f827d0119005e048801700f202ac30a8cc30936003c45a4017801e132404e80170156185c04980fc813b003c26480ab0c32024404d86bd003a024c076409b81560236007808d012722c4244878e811b185c007809d09921564041c00f0f1e1f8c00780c110cd01f64c9801c80ef024c003400f801e02ac30b80eb001e006c05586170bea1f9c18982c10286068c3028487001e10b40a24075897a01d2039c3e3003900460c3801c801f0044007808d0c0a17d40d7879280230234342800f0bea140c3f3400f8022003c3cb8011001e024457f878880230ea4039803f011a1104041848b0d0a1fac2f58011017601f41f6801c80231fac05586150bb2004425080770fca00741dd891b0fb9020e01f80ab0c2a17643cb80bd0f0e004425086df0f2200741dd891b0f1101ce04685e50b9e000c04d8393013e10941f980730152100400e80bb03162ce407c407380e6020a054cd6501f5027e285800d0266107c229832c813735940bf408d8c2e02aa045c3d307da039a020c2d70081022622f8463000d01ee17b830d007d01e600e850d0079006e00d872c80eb006c0f840638036066202fc01b1345006600d801880b7006c07740518036074a01ec01b19a900ce00d82688063006c063402780360c02012c01b0325003600d8516800f006c263400388e60b441fd846f0062000c0038403004a03cc019400380620034013800707222eac2378135004a000c68c4033851a00ca006c39100f2037c06e806306d200c409a812f000e0032019c277056a324a006cd190806082413b800d006500c603a800700621af4006827703fa0a340478bde800f0b446a380068077006c4c7400780360b4400389e90596264c1c8803b019e33bc19383550a1a04a41ae80dd034a025a003c4730036001c168803d00a2001c1c88bab08d20cfc09784330c11014600d8051031a0e42028c00705a20e041bf84b7097a1304262813c807b0dfc25b84bd098a0aec5d5400780f600f40798006807b173419585d2800f0e44003801b05a2017c1bf40078656006c1c882d10416142c028803d000e063c148405187220224168820b064a0c7402883190a16006c260863100b6095c1ac84b705a2082c68b816301e2068413c81cb0136022c0908b8b020e2c32045cc0515f2076c60a408985a2120c192407b8722006c02fc135131d014626280cf00760dfa019c34d150100ae2128090803b014423680330056234401580330e5201ec01f8057003a20fc02887ef00be119c469408184e600fa019c051003f007c0408678803b014400e886300571f7c0198099011205bc0158d8b0d0a168a044c0330122022c01581ad01320144046846b007e0224440408d813200ac0d680510116023404f808908e600fa04fc2e5122902362fd859708b60922045c051005606b422081f7078211cc0da81cd007d00ae01580510f162664040c4ff045d00ae015878b013201442398999007e02042a1405d876e00fa015c05d0116026402887c308e606d401f80570a520144373802b162a0f043d7408b80f6026401f805104fe33fc11784ff0a860e94447407b88e6014202ec46d00a3228c450805d0f16014416b889c80a31e2c02888a10156185c30285f509b2027a028c0510f16228402ec6a7113a135c3ef4051803615c466a404d8036152a025c01b04fa0172024c2c3007d00ce037889c805706ac0a540218352067a00dc049004212bc00d83e9005605a4547402b8056134428a82a900a214d413c808a805712bc024801b07d200841a081148037012c01984690042006c18f802a803700cc028804b0042134c28a807b0802013420f830d06460b546c9801a80f700841a08051095212c428a84d1014611f4154816704d609c407b404d80a200cc25484b10a2a0aa40e180e904c60332025c06900420d040418403022a2a3c0b3803300a2134c25484b10a2a134404682a9038609ac0264049804200dc024807b1b1e0ca2024c021006612b4028846905e6134c28a8485005601244bb898512e226244bf804f04320cdc02581b5131a083c0588125020a259a025c02107e614544b5820d009501ee028801a8093012401984ad00a211a4010848500560bcc05480ad03b228f45218a370666086c03d8151019626f2056c033095a01442348021090a00ac1798a6b14ca29845268a2f0666087403d81510196270a045ca5d03b20002028c03305e600841f9851508d20c441508197041a012c4b58a23142228744f08a0d142a0124199821704b209544dc8a1902a201ea025c4d309a2057c2fc8058806700cc01f804b05fe0c1c54b404b806600fc4c682fb130900860288021021e13440258a6f14fe276413a825903b2291a025c0510152012402582f30042134426a83cb081e109404589c7138627544ee8279066a) (q (ReplayFast.packedGroup 6 0x1d6c07383f914f2327c02983c900f601cc1238047001e018c0128b3f14ce0002017c8af005e00fc016402f80a60f2403d8073005e091c02380c7001e018c03e845c805f014c1e488af00f601cc1c98089007e24a402a805702de031c0078011010a00940ab8b0d003e020c033802e807f039c01f408980ae2d1a03fc00901e204dc00e832301f101ee01b822f00de00f40da82aa80d706ac04e4053806a002402981051939014e07b80f51689010e0478260800b027c07580f5000900ce019804180822d6407b8b5e808303ac07a8cb880630fd40484007806e001a014c2530111001e050807b00a6010c0048035013601fc2a08041000e359468c80dd026a04ac0358329067e025c2058184800f00d4004809b00fe028402985410082032402280430062001c11f80bf059a010c0148135065101fe03f80a180da002203fc03500a600242a0807f0072109a03fc09b00f601060ff844d0081001603f8004813f03f4002409d814a0012042c2310009007e00f80848053007c014409b803e06da04ac2f10009024e14e8004811f007c483408b8d8e0012043c01f02c1020e00f808680fb007c6864077878a0012039c4eb000901c600f885e80db13fc0024069803e236a032c3c10009017e00f87d680b7007c4334053800a11cc029405592660fdc4944053800a02bc5d680f3159d011600f826e805b007c430400d8256003200cc005003e090401184eb03a2099c5ed89da801300142398009194a326c0798b42801300640408a7d007a00140298045188a11b40044019800a01541e0801900b601f200cc00507820d7c02a8ba100a613e45a1802d00be01945fd80b901b615340368019018a2f8a00cc01f14fa0564059801918fe09fc0ca81db1889019653e81270019017e0028b43183a01545d0802d07820d7c029805f17f602e406d854d00da016c1c2405f80aa0d7c02f8a7d025a003202fcc1d1742014c5b98137019608845f1405b80a600ec04a405594fa020433981f9000a13e4226803080a72d0c01a8056809f001403f837500ae08c2026c0490211012e123803b0299007e00f8004808300c45ea403b80762cbc3b1403b87fa00ea01fc057167d00ee1fb874c806f119c002403588e60012019ccb7197603cc5ae402780ca01a200bc05703c10016037809b000a005c01d8027091e01ca013c03b0006005c01383cf00a6022a002c093002e00ec001808300820014243842d004e132c01d809f00be02a404880bb01c600cc0078b29058216a42248d211ab100ce07685bd06a5005e01d8003002e00cc13c8080806700ec16d8005006a017c245809f0126138c0548017000600dc1918033084e109407f83f30b2218e428c403382f600cc116800a806f00ec00280350126017c05480030132027c0748017004e14ec68c8037024e04e416d848b000603fc20f8591002218e417440378652109c2128379006e04da01ac0270a7600f2013c02704fe00ec00b82790811009e04d800500be024c013803b001e00fc3428636804f026c002805f035a024c01d804f013e013407380b1006a122c4b98591004e18e401f804a809f005c04e8055011e0e22025c0c709da016c00382cd019a0a1201fc2e9013d009e01d800500be122c04d81ad0b2218e44b980ab0126013404f80270132103c26780e7016200fc01a804f06be12ec26184b5086e040c03b8083016a0b042d48a5f0476035403882e907e1009e00280ab0136005c02f848b035a0274049804d099e00ec04f80e7016200d404880bb16ae01541f580c7001e009c1e780e0802f012c0378016812b091c6534073801e034414180d1001e01ca026c0030075011e04a8d0a807701bc01d804b002f06d4056827d002d00ee01d80c1009a011c048403b809a026c03780050076030405085930b3a024c05e8b8500bd036606b80988143027403780050076030404980bd00be06b405082430bf6266a05ec06f0a0a001400d803d0106031c21683ed035610ba050c5890b4e01bc2828005081e06b451280fb01ae036411980a08077013404d86410582042c0378005036a026413c80d7171600ec04180bd00bd00ee347803a808f024c023809e821701bc05640c18d4e0014245805f0d4e001424380c08117022c1238cb881fb08c458080f715f903e607e829301ea327c5fc83d7193103c60788b3d01ea3252078c0f901e22cfa082c0eb167d01a603480de820317040b840fd81fa328205bc42b016e045a07ecca707ae2fea07dc4cb0291029e007837c811b048c008408b814e022c1fa808c807f0b8c01f40f985ea00fa07bc2fb007d03d617e803e81e70bfc01f40f1860600fa02bc057007d03be1d8803e81d70c1c01f40e9874a00fa073c2e7007d038e1ce803e803b0f9400e40df87d20072068c31f0039033618d801c818f143400e404787de011a060c01b010502de28787f2814b166c6218b8b178e3014624833b016e0e2c052407f983613fc6144025804a01fa05ec1ad144a164c2ce8d6a8083010400282dd0106024c048809f017a18dc36c40bd8006121c28385f50ab20fac00e835516520b041894005800a22ca05dc0050339023e002808e8163001445b40ad800a057a055c00503d102a60028456814f0014566409f800a225a04ec00510d1026e00287e88127001445f408d800a24f2045c0051291) (ReplayFast.packedGroup 4 0x17c024876b1462001615680208007000401a80030fb6012429180048007000400187da800b006c3f3400387da01e2000c003000200140148090800b001400f801d014d00160028065084205741a08330800b0244000c01f0002017404c4001802a006400880150002150c00780a701a6001c002841500660cf400680de8003150c00c8073081e003c01380a706f609340698007000a1054020863f008e0a0c6d182b7019e09ac0008022803300dc2078247003200cc01683f7007605bc0274015881e020c051801f002a00cc00c83f7113100a60328426804b030c2d28107016d0006014800080470144000401f80da000200ec0390a86150407b853a8033022c0188032802b02340534011808a0006000805300ee0204000807b00a601dc03780950ab60a64037801504b9002606c8a90800300dc01a807b00a60f24039822f00120004011823f028202041b980628013014c1e4822f00f600bc2208073003e011c04081f906e6009400480cb00fd00260298441010207e410a8393022201ac3794001845e0024017844103a200740dc8011000203c2008c07b003a014c1e480190196366c008808101ca03e200ec05307920b6c040400180a600bc22081f900f601d400080430222024c025807d010e0072017c06f006a22bc017874f0eca))) (q (ReplayFast.packedGroup 3 0x1bc0058007000200f400f8543000a2212006c10100f1002e00080070006002c03787cb0eca2474034805901ae08cc12485930afa00d400b400b80de000c005809901ae003400384e1001e168c31b851907e61e3c1198d8b12a605b4015400f8006163c0898248801b01bc003805a80170004003806f1109001e0008007001a000c0d5800f007a006c44481e5059e0a04187800a801f001c00680030a0a00040388787004a0262006c00700022232003c00301b2000c00380350099001e0d58060800b00d40774003800601bc3f14003800200d401b805f0de6015c00180070ee2201c00282e4800f000c01a86f300ae) (q (ReplayFast.packedGroup 1 0x4c376800d0eb9000e00480028017001c024800301ae002c03c800500062a443c8400b8006035c00383ed0099001e00288ae8003000444340058132) (ReplayFast.packedGroup 0 0x6a01bc01b8003000a0002001c005000e012400587670006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20405 : (runProg 6 (evenMask 217) (s20405,get4 s20405 0) p20405).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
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
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3907 := (m.poolC true [21] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 9] [57] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [60] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 17] [60] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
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
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  intro h20 h28 h29 h30 h64 h68 h76 h78 h84 h88 h90 h93 h99 h102 h104 h107 h120 h127 h128
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u38 := (R u102 Z1924 102)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u110 := (R u126 (R u102 (R u78 Z2394 78) 102) 126)
  have u118 := (R u126 (R u120 (R u102 Z2812 102) 120) 126)
  have u119 := (R (R u120 (R (R (R Z2928 u88 88) u104 104) u118 118) 120) u128 128)
  have u116 := (R (R u120 (R (R (R Z2930 u88 88) u104 104) u118 118) 120) u128 128)
  have u52 := (R u116 Z2666 116)
  have u55 := (R u119 Z2825 119)
  have good : Claims4 f s20405 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z5373 u90 90) u107 107),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z1097 u30 30),(R Z6324 u99 99),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z2431,Z7398,Z2431,Z2431⟩,Z3789⟩,⟨⟨(R u71 Z319 71),(R (R Z5543 u29 29) u93 93),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1553,(R Z6560 u28 28),Z1553,Z1553⟩,⟨(R u119 Z2757 119),(R (R Z7693 u28 28) u88 88),(R u119 Z2757 119),(R u119 Z2757 119)⟩,(R (R Z4374 u29 29) u93 93)⟩,⟨⟨Z551,Z5696,Z551,Z551⟩,⟨Z1829,(R (R Z6788 u68 68) u104 104),Z1829,Z1829⟩,(R Z3120 u128 128),(R (R (R Z4799 u29 29) u76 76) u93 93)⟩,⟨⟨(R u78 Z800 78),(R Z5996 u68 68),(R u78 Z800 78),(R u78 Z800 78)⟩,⟨(R Z2188 u110 110),Z7049,(R Z2188 u110 110),(R Z2188 u110 110)⟩,Z3519,Z5216⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z5401 u90 90),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u7 Z1146 7),Z6380,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R (R Z2501 u104 104) u110 110) u128 128),(R Z7450 u28 28),(R (R (R Z2501 u104 104) u110 110) u128 128),(R (R (R Z2501 u104 104) u110 110) u128 128)⟩,Z3864⟩,⟨⟨(R u7 Z336 7),(R (R Z5564 u29 29) u93 93),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1633,Z6664,Z1633,Z1633⟩,⟨(R u57 Z2945 57),(R (R Z7754 u28 28) u104 104),(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R (R (R Z4418 u29 29) u93 93) u127 127)⟩,⟨⟨(R Z651 u93 93),(R Z5789 u107 107),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1923,(R (R Z6813 u68 68) u104 104),Z1923,Z1923⟩,Z3318,(R (R (R Z4824 u29 29) u76 76) u93 93)⟩,⟨⟨Z859,(R Z6060 u88 88),Z859,Z859⟩,⟨Z2249,(R (R Z7132 u28 28) u104 104),Z2249,Z2249⟩,Z3613,Z5245⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5444,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u121 Z1277 121),Z6428,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2560,(R Z7522 u28 28),Z2560,Z2560⟩,(R Z3939 u107 107)⟩,⟨⟨(R u1 Z402 1),(R Z5597 u127 127),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1712,(R Z6734 u68 68),Z1712,Z1712⟩,(R u121 Z2961 121),Z4562⟩,⟨⟨Z705,Z5821,Z705,Z705⟩,⟨(R u119 (R u71 Z2023 71) 119),(R (R Z6842 u28 28) u68 68),(R u119 (R u71 Z2023 71) 119),(R u119 (R u71 Z2023 71) 119)⟩,Z3382,(R Z4861 u76 76)⟩,⟨⟨(R u20 Z919 20),Z6188,(R u20 Z919 20),(R u20 Z919 20)⟩,⟨Z2280,Z7202,Z2280,Z2280⟩,Z3663,Z5285⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R Z5512 u29 29) u93 93) u107 107),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1388,(R Z6498 u88 88),Z1388,Z1388⟩,⟨(R u119 (R u116 Z2646 116) 119),(R (R Z7590 u28 28) u99 99),(R u119 (R u116 Z2646 116) 119),(R u119 (R u116 Z2646 116) 119)⟩,(R Z4254 u90 90)⟩,⟨⟨(R (R Z490 u76 76) u90 90),Z5648,(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨Z1762,(R (R Z6759 u68 68) u104 104),Z1762,Z1762⟩,(R u57 Z3029 57),(R Z4772 u76 76)⟩,⟨⟨(R u71 Z745 71),(R Z5964 u68 68),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z2147,(R Z6894 u99 99),Z2147,Z2147⟩,Z3441,(R Z4887 u76 76)⟩,⟨⟨(R (R (R u20 Z996 20) u28 28) u52 52),Z6236,(R (R (R u20 Z996 20) u28 28) u52 52),(R (R (R u20 Z996 20) u28 28) u52 52)⟩,⟨Z2336,(R Z7249 u28 28),Z2336,Z2336⟩,Z3729,(R (R (R Z5333 u29 29) u90 90) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z5380 u90 90),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1110,Z6350,Z1110,Z1110⟩,⟨(R Z2451 u127 127),Z7407,(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3806⟩,⟨⟨(R u71 Z324 71),(R (R Z5547 u29 29) u93 93),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1584,Z6592,Z1584,Z1584⟩,⟨(R u62 Z2781 62),(R (R Z7714 u88 88) u99 99),(R u62 Z2781 62),(R u62 Z2781 62)⟩,(R (R (R Z4386 u29 29) u93 93) u107 107)⟩,⟨⟨Z559,(R Z5754 u107 107),Z559,Z559⟩,⟨(R Z1844 u52 52),(R Z6794 u68 68),(R Z1844 u52 52),(R Z1844 u52 52)⟩,(R u62 (R u57 Z3130 57) 62),(R Z4806 u76 76)⟩,⟨⟨(R u1 Z823 1),(R Z6006 u68 68),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z2204,Z7078,Z2204,Z2204⟩,Z3534,(R (R (R Z5226 u29 29) u93 93) u107 107)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z5417 u90 90) u127 127),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u71 Z1172 71),Z6390,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2507,(R Z7470 u99 99),Z2507,Z2507⟩,Z3875⟩,⟨⟨(R u7 Z340 7),(R (R Z5568 u29 29) u93 93),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R Z1656 u88 88) u128 128),(R Z6713 u68 68),(R (R Z1656 u88 88) u128 128),(R (R Z1656 u88 88) u128 128)⟩,⟨(R u121 Z2949 121),(R Z7763 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩,Z4446⟩,⟨⟨(R u78 Z683 78),(R Z5796 u107 107),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R (R (R (R u102 Z1974 102) u104 104) u110 110) u118 118),(R (R Z6819 u28 28) u68 68),(R (R (R (R u102 Z1974 102) u104 104) u110 110) u118 118),(R (R (R (R u102 Z1974 102) u104 104) u110 110) u118 118)⟩,Z3323,(R Z4830 u76 76)⟩,⟨⟨(R u20 Z877 20),Z6120,(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z2253,(R Z7147 u104 104),Z2253,Z2253⟩,Z3620,Z5256⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z5448,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z1314 u28 28) u30 30),Z6438,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2585,(R Z7528 u28 28),Z2585,Z2585⟩,(R (R (R Z3995 u29 29) u76 76) u93 93)⟩,⟨⟨(R u65 Z422 65),(R Z5618 u107 107),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1736,(R Z6740 u68 68),Z1736,Z1736⟩,(R u62 (R u57 Z2966 57) 62),(R Z4594 u107 107)⟩,⟨⟨(R u7 Z714 7),(R Z5852 u127 127),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z2055 u56 56),(R (R Z6849 u68 68) u99 99),(R Z2055 u56 56),(R Z2055 u56 56)⟩,Z3388,(R (R Z4867 u76 76) u127 127)⟩,⟨⟨Z943,(R Z6196 u28 28),Z943,Z943⟩,⟨(R (R Z2290 u76 76) u107 107),Z7211,(R (R Z2290 u76 76) u107 107),(R (R Z2290 u76 76) u107 107)⟩,Z3691,Z5301⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z5519 u29 29) u93 93),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1392,(R Z6512 u88 88),Z1392,Z1392⟩,⟨(R u120 (R u116 Z2698 116) 120),(R Z7594 u28 28),(R u120 (R u116 Z2698 116) 120),(R u120 (R u116 Z2698 116) 120)⟩,(R (R Z4280 u90 90) u107 107)⟩,⟨⟨Z514,Z5670,Z514,Z514⟩,⟨Z1779,(R Z6766 u68 68),Z1779,Z1779⟩,(R u57 Z3034 57),(R Z4777 u76 76)⟩,⟨⟨(R u71 Z751 71),(R Z5972 u68 68),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z2157,Z6955,Z2157,Z2157⟩,Z3447,(R Z5193 u90 90)⟩,⟨⟨Z1046,(R Z6256 u28 28),Z1046,Z1046⟩,⟨(R Z2346 u110 110),(R Z7258 u99 99),(R Z2346 u110 110),(R Z2346 u110 110)⟩,Z3742,(R (R (R Z5338 u29 29) u90 90) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5384 u90 90) u107 107),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1127 u118 118),(R Z6358 u88 88),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z2459,(R Z7418 u104 104),Z2459,Z2459⟩,Z3835⟩,⟨⟨(R u71 Z328 71),(R (R (R Z5552 u29 29) u93 93) u107 107),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R Z1603 u93 93) u127 127),Z6614,(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨(R u120 (R u119 Z2855 119) 120),(R Z7737 u28 28),(R u120 (R u119 Z2855 119) 120),(R u120 (R u119 Z2855 119) 120)⟩,(R (R Z4397 u29 29) u93 93)⟩,⟨⟨Z599,(R (R Z5760 u107 107) u127 127),Z599,Z599⟩,⟨Z1888,(R Z6800 u68 68),Z1888,Z1888⟩,(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R (R Z4814 u29 29) u76 76) u93 93)⟩,⟨⟨(R u65 Z843 65),(R Z6014 u68 68),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z2212,Z7091,Z2212,Z2212⟩,Z3566,(R (R Z5230 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5423 u29 29) u93 93),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u20 Z1187 20),(R Z6408 u88 88),(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨(R u121 Z2538 121),(R Z7496 u104 104),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3879⟩,⟨⟨(R u7 Z344 7),(R (R Z5573 u29 29) u93 93),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u1 Z1666 1),(R Z6718 u68 68),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2953 121),(R Z7808 u104 104),(R u121 Z2953 121),(R u121 Z2953 121)⟩,Z4474⟩,⟨⟨(R u78 Z690 78),(R Z5805 u107 107),(R u78 Z690 78),(R u78 Z690 78)⟩,⟨(R u7 Z1981 7),(R (R (R Z6832 u68 68) u88 88) u99 99),(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3351,(R (R Z4840 u76 76) u107 107)⟩,⟨⟨Z909,Z6136,Z909,Z909⟩,⟨Z2257,(R Z7155 u99 99),Z2257,Z2257⟩,Z3641,Z5270⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z5464 u107 107),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1365 u28 28),(R Z6456 u28 28),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u116 Z2602 116),(R Z7558 u104 104),(R u116 Z2602 116),(R u116 Z2602 116)⟩,(R Z4018 u76 76)⟩,⟨⟨Z436,Z5626,Z436,Z436⟩,⟨(R u102 Z1749 102),(R Z6744 u68 68),(R u102 Z1749 102),(R u102 Z1749 102)⟩,(R u126 (R u121 Z2992 121) 126),(R Z4646 u127 127)⟩,⟨⟨(R u7 Z722 7),(R Z5874 u68 68),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u57 Z2089 57),(R (R Z6858 u68 68) u104 104),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3415,(R (R Z4871 u76 76) u107 107)⟩,⟨⟨(R Z966 u84 84),(R Z6208 u99 99),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z2294 u76 76),(R Z7222 u104 104),(R Z2294 u76 76),(R Z2294 u76 76)⟩,Z3710,(R (R (R Z5313 u29 29) u90 90) u93 93)⟩⟩,⟨⟨⟨(R u78 Z287 78),(R (R Z5524 u29 29) u93 93),(R u78 Z287 78),(R u78 Z287 78)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z6522 u88 88),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u116 Z2706 116),(R Z7614 u99 99),(R u116 Z2706 116),(R u116 Z2706 116)⟩,Z4318⟩,⟨⟨(R Z540 u76 76),(R Z5678 u107 107),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1791,(R Z6776 u68 68),Z1791,Z1791⟩,(R (R Z3092 u52 52) u64 64),(R (R Z4783 u76 76) u127 127)⟩,⟨⟨(R Z779 u14 14),(R Z5978 u68 68),(R Z779 u14 14),(R Z779 u14 14)⟩,⟨Z2162,(R Z6992 u28 28),Z2162,Z2162⟩,Z3472,(R Z5198 u90 90)⟩,⟨⟨(R Z1073 u93 93),(R Z6276 u104 104),(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨(R (R Z2370 u14 14) u38 38),(R Z7274 u99 99),(R (R Z2370 u14 14) u38 38),(R (R Z2370 u14 14) u38 38)⟩,Z3763,(R Z5346 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5395 u90 90),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u7 Z1135 7),Z6366,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2475 u64 64),(R Z7440 u88 88),(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3860⟩,⟨⟨(R u71 Z332 71),(R (R (R (R Z5558 u29 29) u93 93) u107 107) u127 127),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1614,(R (R Z6636 u99 99) u104 104),Z1614,Z1614⟩,⟨(R u57 Z2939 57),(R (R Z7748 u28 28) u99 99),(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R (R Z4407 u29 29) u93 93)⟩,⟨⟨(R u78 Z626 78),Z5772,(R u78 Z626 78),(R u78 Z626 78)⟩,⟨(R u102 Z1900 102),(R Z6806 u68 68),(R u102 Z1900 102),(R u102 Z1900 102)⟩,(R (R Z3232 u55 55) u64 64),(R (R (R Z4819 u29 29) u76 76) u93 93)⟩,⟨⟨(R u65 Z851 65),Z6032,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z2245,(R (R Z7118 u28 28) u88 88),Z2245,Z2245⟩,Z3572,(R Z5238 u107 107)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5427 u29 29) u93 93),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u57 Z1239 57),Z6416,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 Z2547 121),(R (R Z7515 u88 88) u99 99),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3883⟩,⟨⟨(R u1 Z392 1),(R (R (R Z5580 u29 29) u93 93) u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u65 Z1694 65),(R (R Z6724 u68 68) u99 99),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2957 121),(R Z7827 u99 99),(R u121 Z2957 121),(R u121 Z2957 121)⟩,Z4494⟩,⟨⟨(R (R u78 Z701 78) u110 110),(R Z5812 u107 107),(R (R u78 Z701 78) u110 110),(R (R u78 Z701 78) u110 110)⟩,⟨(R u7 Z1992 7),(R (R Z6836 u68 68) u88 88),(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3372,(R Z4847 u76 76)⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z6178,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z2261,(R Z7191 u88 88),Z2261,Z2261⟩,Z3647,(R Z5277 u107 107)⟩⟩,⟨⟨⟨Z163,(R Z5479 u107 107),Z163,Z163⟩,⟨Z1375,(R Z6476 u104 104),Z1375,Z1375⟩,⟨Z2633,(R (R Z7583 u88 88) u104 104),Z2633,Z2633⟩,(R Z4042 u76 76)⟩,⟨⟨Z460,Z5636,Z460,Z460⟩,⟨(R u102 Z1755 102),(R (R Z6753 u68 68) u88 88),(R u102 Z1755 102),(R u102 Z1755 102)⟩,(R u57 Z3019 57),(R Z4706 u127 127)⟩,⟨⟨(R u71 Z736 71),(R Z5958 u68 68),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u121 Z2119 121),(R (R Z6866 u68 68) u99 99),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3425,(R Z4881 u76 76)⟩,⟨⟨(R u20 Z976 20),Z6218,(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z2316,(R (R Z7241 u88 88) u99 99),Z2316,Z2316⟩,Z3716,(R (R (R Z5328 u29 29) u90 90) u93 93)⟩⟩,⟨⟨⟨(R u102 (R u78 Z293 78) 102),(R (R Z5528 u29 29) u93 93),(R u102 (R u78 Z293 78) 102),(R u102 (R u78 Z293 78) 102)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R Z6544 u28 28) u99 99),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R Z2740 u55 55),(R Z7639 u88 88),(R Z2740 u55 55),(R Z2740 u55 55)⟩,Z4350⟩,⟨⟨(R Z545 u107 107),(R Z5686 u127 127),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1822,(R (R Z6783 u28 28) u68 68),Z1822,Z1822⟩,(R u116 Z3105 116),(R (R (R Z4790 u76 76) u90 90) u107 107)⟩,⟨⟨(R u78 Z787 78),(R (R Z5988 u68 68) u88 88),(R u78 Z787 78),(R u78 Z787 78)⟩,⟨Z2177,Z7040,Z2177,Z2177⟩,Z3505,(R Z5206 u90 90)⟩,⟨⟨Z1077,Z6304,Z1077,Z1077⟩,⟨Z2407,(R (R Z7355 u28 28) u99 99),Z2407,Z2407⟩,Z3780,(R Z5355 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z5375 u90 90),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z1101 u30 30),(R Z6332 u104 104),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R (R Z2448 u107 107) u127 127),(R Z7400 u88 88),(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,Z3801⟩,⟨⟨(R u71 Z320 71),(R (R Z5544 u29 29) u93 93),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1560,(R Z6576 u99 99),Z1560,Z1560⟩,⟨(R u119 Z2761 119),(R (R Z7705 u88 88) u99 99),(R u119 Z2761 119),(R u119 Z2761 119)⟩,(R (R Z4375 u29 29) u93 93)⟩,⟨⟨Z553,(R Z5697 u127 127),Z553,Z553⟩,⟨Z1831,(R Z6789 u68 68),Z1831,Z1831⟩,Z3124,(R Z4801 u76 76)⟩,⟨⟨(R Z809 u76 76),(R Z6000 u68 68),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z2194,Z7050,Z2194,Z2194⟩,Z3528,(R (R Z5222 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z5402 u90 90) u127 127),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u71 Z1167 71),(R Z6382 u104 104),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R Z2503 u110 110) u128 128),(R Z7461 u99 99),(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,Z3866⟩,⟨⟨(R u7 Z337 7),(R (R (R Z5565 u29 29) u93 93) u127 127),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1638,(R Z6674 u104 104),Z1638,Z1638⟩,⟨(R u57 Z2946 57),(R Z7755 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R (R (R Z4419 u29 29) u93 93) u127 127)⟩,⟨⟨(R u78 Z679 78),(R Z5790 u107 107),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R u102 Z1957 102),(R Z6814 u68 68),(R u102 Z1957 102),(R u102 Z1957 102)⟩,Z3319,(R (R (R (R Z4825 u29 29) u76 76) u93 93) u127 127)⟩,⟨⟨Z864,Z6104,Z864,Z864⟩,⟨Z2250,(R Z7133 u28 28),Z2250,Z2250⟩,Z3615,(R Z5246 u127 127)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5445 u107 107),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z6430 u104 104),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R Z2581 u52 52),(R (R Z7524 u28 28) u99 99),(R Z2581 u52 52),(R Z2581 u52 52)⟩,(R Z3982 u76 76)⟩,⟨⟨(R u65 Z415 65),(R Z5608 u107 107),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1726,(R Z6735 u68 68),Z1726,Z1726⟩,(R u121 Z2962 121),Z4582⟩,⟨⟨(R u7 Z707 7),(R Z5827 u127 127),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z2052 u38 38),(R (R (R Z6843 u28 28) u68 68) u104 104),(R Z2052 u38 38),(R Z2052 u38 38)⟩,Z3384,(R Z4862 u76 76)⟩,⟨⟨(R u20 Z922 20),(R Z6190 u88 88),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z2282,Z7203,Z2282,Z2282⟩,Z3665,Z5286⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z5513 u29 29) u93 93),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1389,(R Z6500 u88 88),Z1389,Z1389⟩,⟨(R u116 Z2648 116),(R Z7591 u28 28),(R u116 Z2648 116),(R u116 Z2648 116)⟩,(R (R (R Z4258 u29 29) u90 90) u93 93)⟩,⟨⟨Z493,(R Z5652 u127 127),Z493,Z493⟩,⟨Z1767,(R Z6760 u68 68),Z1767,Z1767⟩,(R u57 Z3030 57),(R Z4774 u76 76)⟩,⟨⟨(R u71 Z746 71),(R Z5966 u68 68),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z2149,Z6903,Z2149,Z2149⟩,Z3443,(R (R Z4888 u76 76) u127 127)⟩,⟨⟨Z1023,Z6244,Z1023,Z1023⟩,⟨(R Z2342 u110 110),(R (R Z7252 u28 28) u104 104),(R Z2342 u110 110),(R Z2342 u110 110)⟩,Z3733,(R (R (R Z5334 u29 29) u90 90) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z5381 u90 90) u127 127),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1119,Z6352,Z1119,Z1119⟩,⟨(R (R Z2452 u107 107) u127 127),(R Z7412 u88 88),(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,Z3823⟩,⟨⟨(R u71 Z325 71),(R (R Z5549 u29 29) u93 93),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1600 u93 93),(R Z6602 u99 99),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R u62 Z2790 62),(R (R Z7723 u88 88) u104 104),(R u62 Z2790 62),(R u62 Z2790 62)⟩,(R (R (R Z4387 u29 29) u93 93) u107 107)⟩,⟨⟨Z561,(R Z5755 u107 107),Z561,Z561⟩,⟨(R u116 Z1858 116),(R (R Z6795 u68 68) u88 88),(R u116 Z1858 116),(R u116 Z1858 116)⟩,(R u126 (R u121 Z3155 121) 126),(R Z4809 u76 76)⟩,⟨⟨(R u1 Z825 1),(R Z6008 u68 68),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z2207,(R Z7085 u28 28),Z2207,Z2207⟩,Z3550,(R (R Z5227 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z5418 u29 29) u93 93),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u119 (R u71 Z1174 71) 119),Z6392,(R u119 (R u71 Z1174 71) 119),(R u119 (R u71 Z1174 71) 119)⟩,⟨(R u57 Z2509 57),Z7483,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3876⟩,⟨⟨(R u7 Z341 7),(R (R Z5570 u29 29) u93 93),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R Z1658 u88 88) u128 128),(R Z6715 u68 68),(R (R Z1658 u88 88) u128 128),(R (R Z1658 u88 88) u128 128)⟩,⟨(R u121 Z2950 121),(R (R Z7798 u99 99) u104 104),(R u121 Z2950 121),(R u121 Z2950 121)⟩,Z4450⟩,⟨⟨(R u78 Z684 78),(R Z5798 u107 107),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R (R (R u102 Z1975 102) u110 110) u118 118),(R (R Z6822 u68 68) u99 99),(R (R (R u102 Z1975 102) u110 110) u118 118),(R (R (R u102 Z1975 102) u110 110) u118 118)⟩,Z3326,(R Z4832 u76 76)⟩,⟨⟨(R u20 Z879 20),(R Z6128 u88 88),(R u20 Z879 20),(R u20 Z879 20)⟩,⟨Z2254,(R Z7152 u99 99),Z2254,Z2254⟩,Z3632,(R Z5257 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z5450,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1341,Z6440,Z1341,Z1341⟩,⟨(R Z2586 u52 52),(R (R Z7547 u99 99) u104 104),(R Z2586 u52 52),(R Z2586 u52 52)⟩,(R Z4002 u76 76)⟩,⟨⟨(R u65 Z424 65),(R Z5619 u107 107),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u102 Z1739 102),(R (R Z6741 u68 68) u99 99),(R u102 Z1739 102),(R u102 Z1739 102)⟩,(R u62 (R u57 Z2970 57) 62),(R Z4602 u107 107)⟩,⟨⟨(R u7 Z716 7),(R Z5859 u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R Z2056 u38 38) u56 56),(R Z6852 u68 68),(R (R Z2056 u38 38) u56 56),(R (R Z2056 u38 38) u56 56)⟩,Z3390,(R (R Z4868 u76 76) u107 107)⟩,⟨⟨Z954,Z6198,Z954,Z954⟩,⟨(R (R Z2291 u76 76) u107 107),(R Z7216 u88 88),(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,Z3696,(R Z5302 u127 127)⟩⟩,⟨⟨⟨Z247,(R (R (R Z5520 u29 29) u93 93) u127 127),Z247,Z247⟩,⟨Z1393,(R (R Z6514 u88 88) u104 104),Z1393,Z1393⟩,⟨(R u116 Z2700 116),(R Z7605 u99 99),(R u116 Z2700 116),(R u116 Z2700 116)⟩,(R Z4306 u90 90)⟩,⟨⟨Z515,(R Z5671 u127 127),Z515,Z515⟩,⟨Z1782,(R (R Z6768 u68 68) u88 88),Z1782,Z1782⟩,(R u121 Z3048 121),(R Z4778 u76 76)⟩,⟨⟨Z754,(R Z5974 u68 68),Z754,Z754⟩,⟨Z2159,(R Z6961 u28 28),Z2159,Z2159⟩,Z3469,(R (R (R Z5194 u29 29) u90 90) u93 93)⟩,⟨⟨(R Z1049 u29 29),Z6260,(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R u62 Z2351 62),(R Z7265 u99 99),(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3756,(R (R (R (R Z5339 u29 29) u90 90) u93 93) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5388 u90 90) u107 107),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z1128 u88 88) u118 118),(R Z6360 u88 88),(R (R Z1128 u88 88) u118 118),(R (R Z1128 u88 88) u118 118)⟩,⟨Z2461,Z7420,Z2461,Z2461⟩,Z3854⟩,⟨⟨(R u71 Z329 71),(R (R (R Z5553 u29 29) u93 93) u107 107),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1604 u127 127),Z6620,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u120 (R u119 Z2857 119) 120),(R Z7738 u28 28),(R u120 (R u119 Z2857 119) 120),(R u120 (R u119 Z2857 119) 120)⟩,(R (R Z4399 u29 29) u93 93)⟩,⟨⟨(R (R Z620 u14 14) u29 29),Z5761,(R (R Z620 u14 14) u29 29),(R (R Z620 u14 14) u29 29)⟩,⟨(R Z1893 u38 38),(R (R Z6801 u68 68) u104 104),(R Z1893 u38 38),(R Z1893 u38 38)⟩,(R u126 Z3199 126),(R (R (R Z4816 u29 29) u76 76) u93 93)⟩,⟨⟨(R u65 Z845 65),(R Z6016 u68 68),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z2242,(R Z7097 u28 28),Z2242,Z2242⟩,Z3568,(R (R Z5231 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5424 u29 29) u93 93),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u20 Z1193 20),(R Z6410 u28 28),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R u121 Z2541 121),Z7497,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3880⟩,⟨⟨(R u71 Z362 71),(R (R Z5575 u29 29) u93 93),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u1 Z1668 1),(R Z6719 u68 68),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u121 Z2954 121),(R Z7809 u104 104),(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R Z4478 u107 107)⟩,⟨⟨(R u78 Z692 78),(R (R Z5806 u107 107) u127 127),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R u7 Z1984 7),(R (R Z6833 u68 68) u88 88),(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3352,(R Z4842 u76 76)⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z6144 u99 99),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z2258,(R Z7163 u104 104),Z2258,Z2258⟩,Z3642,Z5271⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z5471,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1369,Z6460,Z1369,Z1369⟩,⟨(R Z2611 u118 118),(R Z7568 u28 28),(R Z2611 u118 118),(R Z2611 u118 118)⟩,(R Z4022 u76 76)⟩,⟨⟨Z440,Z5627,Z440,Z440⟩,⟨(R u102 Z1750 102),(R Z6745 u68 68),(R u102 Z1750 102),(R u102 Z1750 102)⟩,(R u126 (R u121 Z2996 121) 126),Z4666⟩,⟨⟨(R u7 Z723 7),Z5902,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u57 Z2095 57),(R Z6859 u68 68),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3417,(R (R Z4872 u76 76) u107 107)⟩,⟨⟨(R Z968 u84 84),Z6212,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z2295,Z7223,Z2295,Z2295⟩,Z3712,(R Z5321 u90 90)⟩⟩,⟨⟨⟨(R u102 (R u78 Z288 78) 102),(R (R Z5525 u29 29) u93 93),(R u102 (R u78 Z288 78) 102),(R u102 (R u78 Z288 78) 102)⟩,⟨(R (R Z1443 u76 76) u90 90),(R Z6524 u88 88),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u120 (R u116 Z2709 116) 120),(R Z7623 u104 104),(R u120 (R u116 Z2709 116) 120),(R u120 (R u116 Z2709 116) 120)⟩,Z4322⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R (R Z5679 u107 107) u127 127),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨Z1818,(R Z6779 u68 68),Z1818,Z1818⟩,(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R (R Z4785 u29 29) u76 76) u90 90) u93 93)⟩,⟨⟨(R Z780 u14 14),(R Z5980 u68 68),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨Z2164,(R (R Z6996 u28 28) u104 104),Z2164,Z2164⟩,Z3475,(R (R Z5199 u90 90) u107 107)⟩,⟨⟨(R Z1074 u93 93),Z6280,(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨Z2401,(R Z7284 u104 104),Z2401,Z2401⟩,Z3775,(R Z5350 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z5396 u90 90) u127 127),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u7 Z1137 7),Z6370,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2477 u64 64),(R (R Z7446 u28 28) u99 99),(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3861⟩,⟨⟨(R u71 Z333 71),(R (R Z5559 u29 29) u93 93),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z6638 u99 99),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2940 57),(R (R (R Z7749 u28 28) u99 99) u104 104),(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R (R Z4414 u29 29) u93 93)⟩,⟨⟨(R u78 Z629 78),(R Z5773 u127 127),(R u78 Z629 78),(R u78 Z629 78)⟩,⟨(R u102 Z1902 102),(R (R Z6807 u68 68) u88 88),(R u102 Z1902 102),(R u102 Z1902 102)⟩,(R (R Z3233 u55 55) u64 64),(R (R (R Z4820 u29 29) u76 76) u93 93)⟩,⟨⟨(R u65 Z853 65),Z6048,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z2246,(R (R Z7121 u88 88) u99 99),Z2246,Z2246⟩,Z3608,Z5239⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5429 u29 29) u93 93),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u57 Z1244 57),Z6420,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u121 Z2548 121),(R Z7516 u88 88),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3885⟩,⟨⟨(R u1 Z396 1),(R (R Z5582 u29 29) u93 93),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u65 Z1703 65),(R Z6727 u68 68),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2958 121),(R Z7843 u104 104),(R u121 Z2958 121),(R u121 Z2958 121)⟩,Z4506⟩,⟨⟨(R (R u78 Z702 78) u110 110),(R (R Z5813 u107 107) u127 127),(R (R u78 Z702 78) u110 110),(R (R u78 Z702 78) u110 110)⟩,⟨(R u7 Z1995 7),(R (R Z6839 u28 28) u68 68),(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3373,(R (R Z4848 u76 76) u127 127)⟩,⟨⟨(R Z915 u90 90),Z6180,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z2262,(R Z7192 u28 28),Z2262,Z2262⟩,Z3651,(R Z5279 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5487 u127 127),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1376,Z6484,Z1376,Z1376⟩,⟨(R (R Z2634 u52 52) u55 55),(R Z7584 u88 88),(R (R Z2634 u52 52) u55 55),(R (R Z2634 u52 52) u55 55)⟩,(R (R Z4046 u76 76) u127 127)⟩,⟨⟨(R Z462 u14 14),(R Z5642 u127 127),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R u102 Z1756 102),(R (R Z6754 u28 28) u68 68),(R u102 Z1756 102),(R u102 Z1756 102)⟩,(R u57 Z3020 57),(R Z4730 u127 127)⟩,⟨⟨(R u71 Z739 71),(R Z5959 u68 68),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u121 Z2128 121),(R (R Z6874 u68 68) u104 104),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3427,(R Z4883 u76 76)⟩,⟨⟨(R u20 Z982 20),Z6220,(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z2318,(R (R Z7243 u88 88) u104 104),Z2318,Z2318⟩,Z3718,(R (R (R Z5330 u29 29) u90 90) u93 93)⟩⟩,⟨⟨⟨(R u7 Z309 7),(R (R Z5530 u29 29) u93 93),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u126 Z1541 126),(R Z6548 u28 28),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R Z2741 u55 55),(R Z7648 u28 28),(R Z2741 u55 55),(R Z2741 u55 55)⟩,Z4362⟩,⟨⟨Z547,Z5689,Z547,Z547⟩,⟨Z1823,(R Z6785 u68 68),Z1823,Z1823⟩,(R u116 Z3106 116),(R (R Z4792 u76 76) u90 90)⟩,⟨⟨(R u78 Z788 78),(R (R Z5990 u28 28) u68 68),(R u78 Z788 78),(R u78 Z788 78)⟩,⟨(R Z2183 u110 110),(R Z7042 u88 88),(R Z2183 u110 110),(R Z2183 u110 110)⟩,Z3509,(R (R Z5207 u90 90) u127 127)⟩,⟨⟨Z1079,(R Z6308 u88 88),Z1079,Z1079⟩,⟨Z2412,(R (R Z7357 u28 28) u104 104),Z2412,Z2412⟩,Z3783,(R Z5357 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5376 u90 90),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1102 u30 30),Z6336,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R Z2449 u107 107),(R Z7401 u28 28),(R Z2449 u107 107),(R Z2449 u107 107)⟩,Z3803⟩,⟨⟨(R u71 Z321 71),(R (R Z5545 u29 29) u93 93),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1574 u29 29),Z6580,(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨(R Z2770 u118 118),(R (R Z7707 u88 88) u104 104),(R Z2770 u118 118),(R Z2770 u118 118)⟩,(R (R Z4382 u29 29) u93 93)⟩,⟨⟨Z555,(R Z5707 u127 127),Z555,Z555⟩,⟨Z1833,(R Z6790 u68 68),Z1833,Z1833⟩,(R u62 (R u57 Z3125 57) 62),(R Z4803 u76 76)⟩,⟨⟨(R u1 Z814 1),(R (R Z6002 u68 68) u99 99),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z2196,(R Z7072 u28 28),Z2196,Z2196⟩,Z3530,(R (R Z5223 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z5406 u90 90),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u71 Z1169 71),(R Z6384 u104 104),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R (R Z2504 u104 104) u110 110) u128 128),(R Z7463 u104 104),(R (R (R Z2504 u104 104) u110 110) u128 128),(R (R (R Z2504 u104 104) u110 110) u128 128)⟩,Z3868⟩,⟨⟨(R u7 Z338 7),(R (R Z5566 u29 29) u93 93),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1644,(R Z6680 u104 104),Z1644,Z1644⟩,⟨(R u57 Z2947 57),(R (R Z7759 u28 28) u104 104),(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4422⟩,⟨⟨(R u78 Z680 78),(R Z5794 u107 107),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R (R (R (R u102 Z1971 102) u104 104) u110 110) u118 118),(R Z6815 u68 68),(R (R (R (R u102 Z1971 102) u104 104) u110 110) u118 118),(R (R (R (R u102 Z1971 102) u104 104) u110 110) u118 118)⟩,Z3321,(R Z4828 u76 76)⟩,⟨⟨Z873,Z6112,Z873,Z873⟩,⟨Z2251,(R Z7134 u28 28),Z2251,Z2251⟩,Z3616,(R Z5249 u107 107)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5446,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z6432 u104 104),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R Z2582 u52 52),(R (R Z7526 u28 28) u104 104),(R Z2582 u52 52),(R Z2582 u52 52)⟩,(R (R Z3986 u76 76) u90 90)⟩,⟨⟨(R u65 Z418 65),Z5615,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1734 u38 38),(R (R Z6737 u68 68) u88 88),(R Z1734 u38 38),(R Z1734 u38 38)⟩,(R u121 Z2963 121),(R Z4586 u127 127)⟩,⟨⟨(R u7 Z710 7),(R Z5837 u127 127),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R Z2053 u38 38) u56 56),(R (R Z6844 u28 28) u68 68),(R (R Z2053 u38 38) u56 56),(R (R Z2053 u38 38) u56 56)⟩,Z3385,(R Z4864 u76 76)⟩,⟨⟨(R u20 Z924 20),(R Z6192 u88 88),(R u20 Z924 20),(R u20 Z924 20)⟩,⟨Z2285,(R Z7204 u88 88),Z2285,Z2285⟩,Z3689,Z5292⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z5514 u29 29) u93 93),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1390,(R (R Z6506 u88 88) u99 99),Z1390,Z1390⟩,⟨(R u120 (R u116 Z2693 116) 120),(R (R Z7592 u28 28) u104 104),(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩,(R (R (R Z4259 u29 29) u90 90) u93 93)⟩,⟨⟨Z500,(R Z5663 u107 107),Z500,Z500⟩,⟨Z1770,(R Z6761 u68 68),Z1770,Z1770⟩,(R u57 Z3031 57),(R (R Z4775 u76 76) u107 107)⟩,⟨⟨(R u71 Z748 71),(R Z5968 u68 68),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z2151,Z6905,Z2151,Z2151⟩,Z3445,(R (R Z4893 u76 76) u127 127)⟩,⟨⟨Z1027,Z6248,Z1027,Z1027⟩,⟨(R Z2344 u110 110),(R Z7253 u28 28),(R Z2344 u110 110),(R Z2344 u110 110)⟩,Z3735,(R (R (R Z5335 u29 29) u90 90) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5382 u90 90) u107 107),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z1124 u88 88) u118 118),Z6354,(R (R Z1124 u88 88) u118 118),(R (R Z1124 u88 88) u118 118)⟩,⟨(R (R Z2453 u107 107) u127 127),(R Z7413 u28 28),(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,Z3830⟩,⟨⟨(R u71 Z326 71),(R (R (R Z5550 u29 29) u93 93) u127 127),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R Z1601 u93 93) u127 127),(R Z6604 u99 99),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨(R u120 (R u119 Z2852 119) 120),(R Z7727 u88 88),(R u120 (R u119 Z2852 119) 120),(R u120 (R u119 Z2852 119) 120)⟩,(R (R Z4391 u29 29) u93 93)⟩,⟨⟨Z564,(R Z5757 u107 107),Z564,Z564⟩,⟨(R (R (R Z1866 u68 68) u99 99) u104 104),(R (R Z6796 u28 28) u68 68),(R (R (R Z1866 u68 68) u99 99) u104 104),(R (R (R Z1866 u68 68) u99 99) u104 104)⟩,(R u126 (R u121 Z3156 121) 126),(R Z4811 u76 76)⟩,⟨⟨(R u1 Z827 1),(R (R Z6010 u68 68) u104 104),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z2209,(R Z7088 u99 99),Z2209,Z2209⟩,Z3563,(R (R Z5228 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z5419 u29 29) u93 93),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u119 (R u71 Z1175 71) 119),Z6404,(R u119 (R u71 Z1175 71) 119),(R u119 (R u71 Z1175 71) 119)⟩,⟨(R u57 Z2512 57),(R Z7491 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3877⟩,⟨⟨(R u7 Z342 7),(R (R (R Z5571 u29 29) u93 93) u127 127),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1659,(R Z6716 u68 68),Z1659,Z1659⟩,⟨(R u121 Z2951 121),(R Z7799 u99 99),(R u121 Z2951 121),(R u121 Z2951 121)⟩,Z4462⟩,⟨⟨(R u78 Z686 78),(R Z5800 u107 107),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R (R (R (R u102 Z1976 102) u104 104) u110 110) u118 118),(R Z6825 u68 68),(R (R (R (R u102 Z1976 102) u104 104) u110 110) u118 118),(R (R (R (R u102 Z1976 102) u104 104) u110 110) u118 118)⟩,Z3328,(R Z4836 u76 76)⟩,⟨⟨Z882,(R Z6130 u28 28),Z882,Z882⟩,⟨Z2255,(R (R Z7153 u99 99) u104 104),Z2255,Z2255⟩,Z3633,(R Z5268 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z5452,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1358,(R Z6450 u88 88),Z1358,Z1358⟩,⟨(R u116 Z2589 116),(R Z7548 u99 99),(R u116 Z2589 116),(R u116 Z2589 116)⟩,(R Z4010 u76 76)⟩,⟨⟨(R u65 Z427 65),(R Z5623 u107 107),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u102 Z1743 102),(R Z6742 u68 68),(R u102 Z1743 102),(R u102 Z1743 102)⟩,(R u62 (R u57 Z2971 57) 62),(R Z4614 u107 107)⟩,⟨⟨(R u7 Z719 7),(R Z5868 u127 127),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z2083,(R Z6853 u68 68),Z2083,Z2083⟩,Z3412,(R (R Z4869 u76 76) u107 107)⟩,⟨⟨Z958,Z6200,Z958,Z958⟩,⟨(R (R Z2292 u76 76) u107 107),(R Z7217 u28 28),(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,Z3707,(R Z5306 u127 127)⟩⟩,⟨⟨⟨(R Z268 u14 14),(R (R Z5522 u29 29) u93 93),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1427,(R (R Z6516 u88 88) u104 104),Z1427,Z1427⟩,⟨(R u120 (R u116 Z2703 116) 120),(R Z7607 u104 104),(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩,(R (R Z4310 u90 90) u127 127)⟩,⟨⟨Z518,(R Z5673 u107 107),Z518,Z518⟩,⟨Z1787,(R (R Z6769 u28 28) u68 68),Z1787,Z1787⟩,(R u121 Z3059 121),(R Z4779 u76 76)⟩,⟨⟨Z758,(R Z5975 u68 68),Z758,Z758⟩,⟨Z2160,Z6978,Z2160,Z2160⟩,Z3470,(R Z5195 u90 90)⟩,⟨⟨(R Z1070 u93 93),(R Z6268 u99 99),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u62 Z2354 62),(R Z7267 u104 104),(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3760,(R Z5342 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z5389 u90 90) u107 107) u127 127),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1129,(R Z6362 u28 28),Z1129,Z1129⟩,⟨Z2463,(R (R Z7434 u28 28) u88 88),Z2463,Z2463⟩,Z3858⟩,⟨⟨(R u71 Z330 71),(R (R (R Z5555 u29 29) u93 93) u107 107),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R Z1605 u93 93) u127 127),(R Z6632 u99 99),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R (R u119 Z2877 119) u127 127),(R (R Z7741 u28 28) u99 99),(R (R u119 Z2877 119) u127 127),(R (R u119 Z2877 119) u127 127)⟩,(R (R Z4403 u29 29) u93 93)⟩,⟨⟨(R (R Z623 u14 14) u29 29),Z5763,(R (R Z623 u14 14) u29 29),(R (R Z623 u14 14) u29 29)⟩,⟨(R Z1894 u38 38),(R Z6802 u68 68),(R Z1894 u38 38),(R Z1894 u38 38)⟩,(R u126 Z3206 126),(R (R (R (R Z4817 u29 29) u76 76) u93 93) u107 107)⟩,⟨⟨(R u65 Z847 65),(R Z6018 u68 68),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z2243,(R Z7100 u99 99),Z2243,Z2243⟩,Z3569,(R (R Z5233 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5425 u29 29) u93 93),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u20 Z1199 20),(R Z6412 u28 28),(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨(R u121 Z2542 121),Z7508,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3881⟩,⟨⟨Z387,(R (R (R Z5576 u29 29) u93 93) u127 127),Z387,Z387⟩,⟨(R u1 Z1672 1),(R (R Z6720 u68 68) u88 88),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2955 121),(R (R Z7823 u99 99) u104 104),(R u121 Z2955 121),(R u121 Z2955 121)⟩,Z4482⟩,⟨⟨(R u78 Z695 78),(R Z5809 u107 107),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R u7 Z1986 7),(R (R (R Z6834 u68 68) u88 88) u104 104),(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3353,(R Z4843 u76 76)⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z6172,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z2259,Z7167,Z2259,Z2259⟩,Z3644,Z5275⟩⟩,⟨⟨⟨(R u20 Z158 20),(R Z5474 u107 107),(R u20 Z158 20),(R u20 Z158 20)⟩,⟨Z1372,(R Z6468 u99 99),Z1372,Z1372⟩,⟨Z2613,(R (R Z7578 u28 28) u88 88),Z2613,Z2613⟩,(R Z4026 u76 76)⟩,⟨⟨Z454,Z5630,Z454,Z454⟩,⟨(R u102 Z1751 102),(R Z6750 u68 68),(R u102 Z1751 102),(R u102 Z1751 102)⟩,(R u126 (R u121 Z2997 121) 126),(R Z4670 u127 127)⟩,⟨⟨(R u7 Z725 7),(R Z5956 u68 68),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u121 Z2115 121),(R (R (R Z6864 u68 68) u99 99) u104 104),(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3422,(R (R Z4874 u76 76) u107 107)⟩,⟨⟨(R u20 Z971 20),(R Z6214 u104 104),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z2297,Z7224,Z2297,Z2297⟩,Z3713,(R Z5325 u90 90)⟩⟩,⟨⟨⟨(R u102 Z289 102),(R (R Z5526 u29 29) u93 93),(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R Z6534 u28 28),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R u116 (R Z2716 u84 84) 116),(R Z7624 u104 104),(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩,Z4330⟩,⟨⟨(R (R Z543 u76 76) u107 107),Z5681,(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨Z1819,(R Z6780 u68 68),Z1819,Z1819⟩,(R (R Z3094 u28 28) u64 64),(R (R Z4787 u76 76) u90 90)⟩,⟨⟨(R Z782 u14 14),(R Z5984 u68 68),(R Z782 u14 14),(R Z782 u14 14)⟩,⟨Z2166,(R Z7018 u99 99),Z2166,Z2166⟩,Z3501,(R Z5200 u90 90)⟩,⟨⟨(R Z1075 u93 93),Z6284,(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨Z2402,Z7287,Z2402,Z2402⟩,Z3776,(R Z5353 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5397 u90 90),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u7 Z1141 7),(R Z6374 u99 99),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2479 u64 64),(R (R Z7448 u28 28) u104 104),(R Z2479 u64 64),(R Z2479 u64 64)⟩,Z3862⟩,⟨⟨Z334,(R (R Z5560 u29 29) u93 93),Z334,Z334⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z6644 u99 99),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2941 57),(R (R Z7750 u28 28) u99 99),(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R (R Z4415 u29 29) u93 93)⟩,⟨⟨(R u78 Z632 78),(R Z5778 u127 127),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u102 Z1903 102),(R (R Z6808 u28 28) u68 68),(R u102 Z1903 102),(R u102 Z1903 102)⟩,(R Z3234 u64 64),(R (R (R Z4821 u29 29) u76 76) u93 93)⟩,⟨⟨(R u65 Z854 65),Z6052,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z2247,(R (R Z7123 u88 88) u104 104),Z2247,Z2247⟩,Z3610,Z5240⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z5430 u29 29) u93 93) u127 127),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u57 Z1245 57),(R Z6422 u99 99),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u121 Z2550 121),(R (R Z7517 u88 88) u104 104),(R u121 Z2550 121),(R u121 Z2550 121)⟩,(R Z3895 u76 76)⟩,⟨⟨(R u1 Z398 1),(R (R (R Z5583 u29 29) u93 93) u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u65 Z1704 65),(R Z6731 u68 68),(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u121 Z2959 121),(R Z4510 u127 127)⟩,⟨⟨(R (R u78 Z703 78) u110 110),(R (R Z5816 u107 107) u127 127),(R (R u78 Z703 78) u110 110),(R (R u78 Z703 78) u110 110)⟩,⟨(R u71 Z2018 71),(R (R Z6840 u28 28) u68 68),(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3375,(R (R Z4859 u76 76) u107 107)⟩,⟨⟨(R (R Z916 u84 84) u90 90),Z6182,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z2264,Z7198,Z2264,Z2264⟩,Z3656,(R Z5283 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z5509 u29 29) u93 93),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1384,(R (R Z6494 u28 28) u88 88),Z1384,Z1384⟩,⟨(R (R Z2635 u52 52) u55 55),(R Z7588 u28 28),(R (R Z2635 u52 52) u55 55),(R (R Z2635 u52 52) u55 55)⟩,(R (R Z4199 u29 29) u93 93)⟩,⟨⟨(R u78 Z473 78),Z5645,(R u78 Z473 78),(R u78 Z473 78)⟩,⟨(R u102 Z1757 102),(R Z6756 u68 68),(R u102 Z1757 102),(R u102 Z1757 102)⟩,(R u57 Z3021 57),(R (R Z4768 u76 76) u90 90)⟩,⟨⟨(R u71 Z740 71),(R Z5960 u68 68),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z2131 u107 107),(R (R Z6875 u68 68) u104 104),(R Z2131 u107 107),(R Z2131 u107 107)⟩,Z3430,(R Z4884 u76 76)⟩,⟨⟨(R (R (R u20 Z992 20) u28 28) u52 52),Z6222,(R (R (R u20 Z992 20) u28 28) u52 52),(R (R (R u20 Z992 20) u28 28) u52 52)⟩,⟨Z2320,(R Z7244 u88 88),Z2320,Z2320⟩,Z3719,(R (R (R (R Z5331 u29 29) u90 90) u93 93) u107 107)⟩⟩,⟨⟨⟨(R u7 Z317 7),(R (R (R Z5531 u29 29) u93 93) u127 127),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u126 (R u78 Z1542 78) 126),(R (R Z6552 u28 28) u104 104),(R u126 (R u78 Z1542 78) 126),(R u126 (R u78 Z1542 78) 126)⟩,⟨Z2744,(R (R Z7688 u28 28) u88 88),Z2744,Z2744⟩,(R Z4366 u127 127)⟩,⟨⟨Z548,Z5691,Z548,Z548⟩,⟨Z1825,(R (R Z6786 u68 68) u99 99),Z1825,Z1825⟩,Z3107,(R (R Z4793 u76 76) u90 90)⟩,⟨⟨(R u78 Z798 78),(R (R Z5992 u28 28) u68 68),(R u78 Z798 78),(R u78 Z798 78)⟩,⟨(R Z2185 u110 110),(R Z7043 u28 28),(R Z2185 u110 110),(R Z2185 u110 110)⟩,Z3512,(R (R Z5208 u29 29) u93 93)⟩,⟨⟨Z1082,(R Z6310 u28 28),Z1082,Z1082⟩,⟨Z2413,(R Z7379 u99 99),Z2413,Z2413⟩,Z3784,(R Z5358 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z5377 u90 90),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1108,Z6340,Z1108,Z1108⟩,⟨(R (R Z2450 u107 107) u127 127),(R Z7406 u104 104),(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,Z3805⟩,⟨⟨(R u71 Z322 71),(R (R Z5546 u29 29) u93 93),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1579 u29 29),(R Z6584 u104 104),(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨(R u62 Z2777 62),(R (R (R Z7713 u88 88) u99 99) u104 104),(R u62 Z2777 62),(R u62 Z2777 62)⟩,(R (R Z4383 u29 29) u93 93)⟩,⟨⟨Z557,(R Z5753 u107 107),Z557,Z557⟩,⟨Z1836,(R Z6793 u68 68),Z1836,Z1836⟩,(R u62 (R u57 Z3129 57) 62),(R (R Z4804 u76 76) u107 107)⟩,⟨⟨(R u1 Z817 1),(R (R Z6004 u68 68) u99 99),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z2198,(R Z7075 u99 99),Z2198,Z2198⟩,Z3531,(R (R Z5225 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z5407 u90 90) u127 127),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u119 (R u71 Z1171 71) 119),Z6386,(R u119 (R u71 Z1171 71) 119),(R u119 (R u71 Z1171 71) 119)⟩,⟨(R (R (R Z2506 u104 104) u110 110) u128 128),(R (R Z7469 u99 99) u104 104),(R (R (R Z2506 u104 104) u110 110) u128 128),(R (R (R Z2506 u104 104) u110 110) u128 128)⟩,Z3874⟩,⟨⟨(R u7 Z339 7),(R (R Z5567 u29 29) u93 93),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R Z1654 u88 88) u128 128),Z6692,(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R u57 Z2948 57),(R (R Z7760 u28 28) u104 104),(R u57 Z2948 57),(R u57 Z2948 57)⟩,(R Z4434 u107 107)⟩,⟨⟨(R u78 Z681 78),(R (R Z5795 u107 107) u127 127),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R (R (R u102 Z1972 102) u104 104) u110 110),(R (R Z6818 u68 68) u88 88),(R (R (R u102 Z1972 102) u104 104) u110 110),(R (R (R u102 Z1972 102) u104 104) u110 110)⟩,Z3322,(R (R Z4829 u76 76) u107 107)⟩,⟨⟨(R u20 Z875 20),Z6116,(R u20 Z875 20),(R u20 Z875 20)⟩,⟨Z2252,(R Z7145 u99 99),Z2252,Z2252⟩,Z3619,Z5250⟩⟩,⟨⟨⟨Z88,Z5447,Z88,Z88⟩,⟨(R Z1312 u28 28),Z6434,(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R Z2584 u52 52),(R Z7527 u28 28),(R Z2584 u52 52),(R Z2584 u52 52)⟩,(R (R (R Z3994 u29 29) u76 76) u93 93)⟩,⟨⟨(R u65 Z421 65),(R Z5616 u127 127),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1735 u38 38),(R (R Z6738 u28 28) u68 68),(R Z1735 u38 38),(R Z1735 u38 38)⟩,(R u121 Z2964 121),(R Z4590 u107 107)⟩,⟨⟨(R u7 Z713 7),(R Z5842 u127 127),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R Z2054 u38 38) u56 56),(R (R Z6845 u28 28) u68 68),(R (R Z2054 u38 38) u56 56),(R (R Z2054 u38 38) u56 56)⟩,Z3386,(R Z4866 u76 76)⟩,⟨⟨(R u20 Z926 20),(R Z6194 u28 28),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R Z2289 u107 107),(R Z7205 u28 28),(R Z2289 u107 107),(R Z2289 u107 107)⟩,Z3690,Z5296⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z5515 u29 29) u93 93),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1391,(R (R Z6508 u88 88) u99 99),Z1391,Z1391⟩,⟨(R u120 (R u116 Z2697 116) 120),(R Z7593 u28 28),(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩,(R (R Z4278 u90 90) u107 107)⟩,⟨⟨Z503,Z5665,Z503,Z503⟩,⟨Z1773,(R Z6765 u68 68),Z1773,Z1773⟩,(R u57 Z3032 57),(R Z4776 u76 76)⟩,⟨⟨(R u71 Z749 71),(R Z5970 u68 68),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z2154,(R Z6906 u88 88),Z2154,Z2154⟩,Z3446,(R (R Z4897 u76 76) u127 127)⟩,⟨⟨(R Z1044 u29 29),(R Z6252 u88 88),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R Z2345 u110 110),(R Z7254 u28 28),(R Z2345 u110 110),(R Z2345 u110 110)⟩,Z3737,(R (R (R Z5336 u29 29) u90 90) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5383 u90 90) u107 107),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z1126 u88 88) u118 118),Z6356,(R (R Z1126 u88 88) u118 118),(R (R Z1126 u88 88) u118 118)⟩,⟨Z2454,(R Z7416 u99 99),Z2454,Z2454⟩,Z3833⟩,⟨⟨(R u71 Z327 71),(R (R (R Z5551 u29 29) u93 93) u107 107),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R Z1602 u93 93) u127 127),(R Z6612 u104 104),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨(R u120 (R u119 Z2854 119) 120),(R (R Z7734 u28 28) u99 99),(R u120 (R u119 Z2854 119) 120),(R u120 (R u119 Z2854 119) 120)⟩,(R (R Z4394 u29 29) u93 93)⟩,⟨⟨(R Z572 u28 28),(R Z5759 u107 107),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨Z1871,(R (R Z6799 u68 68) u99 99),Z1871,Z1871⟩,(R u62 Z3191 62),(R (R (R Z4813 u29 29) u76 76) u93 93)⟩,⟨⟨(R u65 Z840 65),(R (R Z6012 u68 68) u104 104),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z2210,(R Z7090 u104 104),Z2210,Z2210⟩,Z3564,(R (R Z5229 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z5422 u29 29) u93 93) u107 107),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u20 Z1183 20),(R Z6406 u88 88),(R u20 Z1183 20),(R u20 Z1183 20)⟩,⟨(R u57 Z2518 57),(R Z7494 u99 99),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3878⟩,⟨⟨(R u7 Z343 7),(R (R Z5572 u29 29) u93 93),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u1 Z1663 1),(R Z6717 u68 68),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2952 121),(R Z7800 u99 99),(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R Z4466 u127 127)⟩,⟨⟨(R u78 Z689 78),(R (R Z5801 u107 107) u127 127),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1977,(R (R (R Z6829 u28 28) u68 68) u88 88),Z1977,Z1977⟩,Z3337,(R Z4839 u76 76)⟩,⟨⟨Z897,(R Z6132 u28 28),Z897,Z897⟩,⟨Z2256,(R Z7154 u99 99),Z2256,Z2256⟩,Z3635,Z5269⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5453 u127 127),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1364 u28 28),(R Z6452 u88 88),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2596,(R Z7557 u104 104),Z2596,Z2596⟩,(R (R Z4014 u76 76) u107 107)⟩,⟨⟨(R u65 Z428 65),(R (R Z5624 u107 107) u127 127),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u102 Z1744 102),(R (R Z6743 u68 68) u104 104),(R u102 Z1744 102),(R u102 Z1744 102)⟩,(R u62 (R u57 Z2972 57) 62),(R (R Z4618 u107 107) u127 127)⟩,⟨⟨(R u7 Z720 7),(R Z5871 u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u57 Z2086 57),(R (R Z6856 u68 68) u99 99),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3413,(R (R Z4870 u76 76) u107 107)⟩,⟨⟨(R Z964 u84 84),Z6202,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R (R Z2293 u76 76) u107 107),(R Z7220 u99 99),(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,Z3708,(R Z5312 u127 127)⟩⟩,⟨⟨⟨(R (R Z269 u14 14) u38 38),(R (R (R Z5523 u29 29) u93 93) u107 107),(R (R Z269 u14 14) u38 38),(R (R Z269 u14 14) u38 38)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R Z6518 u88 88),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R u120 (R u116 Z2704 116) 120),(R (R Z7613 u99 99) u104 104),(R u120 (R u116 Z2704 116) 120),(R u120 (R u116 Z2704 116) 120)⟩,(R (R Z4314 u29 29) u93 93)⟩,⟨⟨Z519,(R Z5674 u107 107),Z519,Z519⟩,⟨Z1788,(R Z6775 u68 68),Z1788,Z1788⟩,Z3071,(R Z4782 u76 76)⟩,⟨⟨Z777,(R Z5976 u68 68),Z777,Z777⟩,⟨Z2161,(R Z6988 u88 88),Z2161,Z2161⟩,Z3471,(R Z5196 u90 90)⟩,⟨⟨Z1072,Z6272,Z1072,Z1072⟩,⟨(R u62 Z2360 62),(R (R Z7273 u99 99) u104 104),(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3762,(R Z5344 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5390 u90 90),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u7 Z1132 7),(R Z6364 u28 28),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2472,(R (R Z7437 u88 88) u99 99),Z2472,Z2472⟩,Z3859⟩,⟨⟨(R u71 Z331 71),(R (R (R Z5557 u29 29) u93 93) u107 107),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1606,(R (R Z6634 u99 99) u104 104),Z1606,Z1606⟩,⟨(R u57 Z2938 57),(R (R Z7743 u28 28) u104 104),(R u57 Z2938 57),(R u57 Z2938 57)⟩,(R (R Z4406 u29 29) u93 93)⟩,⟨⟨(R Z625 u29 29),Z5768,(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R u102 Z1899 102),(R Z6803 u68 68),(R u102 Z1899 102),(R u102 Z1899 102)⟩,(R (R u126 (R (R Z3210 u110 110) u118 118) 126) u128 128),(R (R (R Z4818 u29 29) u76 76) u93 93)⟩,⟨⟨(R u65 Z849 65),(R Z6020 u68 68),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z2244,(R Z7102 u104 104),Z2244,Z2244⟩,Z3570,(R (R (R Z5234 u29 29) u93 93) u127 127)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5426 u29 29) u93 93),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1206 u56 56),Z6414,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u121 Z2544 121),(R (R Z7512 u28 28) u88 88),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3882⟩,⟨⟨(R u1 Z389 1),(R (R Z5579 u29 29) u93 93),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u65 Z1692 65),(R (R Z6721 u28 28) u68 68),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2956 121),(R (R Z7824 u99 99) u104 104),(R u121 Z2956 121),(R u121 Z2956 121)⟩,Z4486⟩,⟨⟨(R (R u78 Z700 78) u110 110),(R (R Z5810 u107 107) u127 127),(R (R u78 Z700 78) u110 110),(R (R u78 Z700 78) u110 110)⟩,⟨(R u7 Z1990 7),(R (R Z6835 u68 68) u88 88),(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3359,(R Z4845 u76 76)⟩,⟨⟨(R Z913 u84 84),Z6176,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z2260,Z7188,Z2260,Z2260⟩,Z3645,(R Z5276 u127 127)⟩⟩,⟨⟨⟨(R u20 Z161 20),(R Z5477 u107 107),(R u20 Z161 20),(R u20 Z161 20)⟩,⟨Z1373,Z6472,Z1373,Z1373⟩,⟨Z2629,(R (R Z7581 u88 88) u99 99),Z2629,Z2629⟩,(R Z4030 u76 76)⟩,⟨⟨Z456,(R Z5631 u127 127),Z456,Z456⟩,⟨Z1752,(R Z6751 u68 68),Z1752,Z1752⟩,Z3018,Z4686⟩,⟨⟨(R u71 Z733 71),(R Z5957 u68 68),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u121 Z2117 121),(R (R Z6865 u68 68) u99 99),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3424,(R (R (R Z4875 u76 76) u107 107) u127 127)⟩,⟨⟨(R u20 Z973 20),(R Z6216 u104 104),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z2310,(R Z7227 u88 88),Z2310,Z2310⟩,Z3715,(R (R (R Z5327 u29 29) u90 90) u93 93)⟩⟩,⟨⟨⟨(R u102 (R u78 Z291 78) 102),(R (R Z5527 u29 29) u93 93),(R u102 (R u78 Z291 78) 102),(R u102 (R u78 Z291 78) 102)⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z6536 u28 28),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2719,Z7627,Z2719,Z2719⟩,(R Z4334 u107 107)⟩,⟨⟨(R (R Z544 u76 76) u107 107),Z5685,(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨Z1820,(R (R Z6782 u68 68) u88 88),Z1820,Z1820⟩,(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R Z4789 u76 76) u90 90)⟩,⟨⟨Z783,(R (R Z5986 u68 68) u88 88),Z783,Z783⟩,⟨Z2171,Z7039,Z2171,Z2171⟩,Z3503,(R Z5201 u90 90)⟩,⟨⟨Z1076,Z6300,Z1076,Z1076⟩,⟨Z2404,(R Z7322 u28 28),Z2404,Z2404⟩,Z3778,(R (R Z5354 u90 90) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5398 u90 90),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u7 Z1143 7),(R Z6376 u99 99),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2487,(R Z7449 u28 28),Z2487,Z2487⟩,Z3863⟩,⟨⟨(R u7 Z335 7),(R (R Z5562 u29 29) u93 93),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z6656 u104 104),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2944 57),(R (R Z7751 u28 28) u99 99),(R u57 Z2944 57),(R u57 Z2944 57)⟩,(R (R Z4416 u29 29) u93 93)⟩,⟨⟨Z638,(R Z5788 u127 127),Z638,Z638⟩,⟨(R u102 Z1905 102),(R (R Z6811 u68 68) u99 99),(R u102 Z1905 102),(R u102 Z1905 102)⟩,Z3317,(R (R (R Z4822 u29 29) u76 76) u93 93)⟩,⟨⟨(R u65 Z856 65),Z6056,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z2248,(R (R Z7130 u28 28) u99 99),Z2248,Z2248⟩,Z3611,Z5241⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5435,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u121 Z1276 121),(R Z6424 u99 99),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u121 Z2551 121),(R Z7518 u88 88),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3907⟩,⟨⟨(R u1 Z401 1),(R (R (R Z5586 u29 29) u93 93) u127 127),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R Z1706 u99 99),(R Z6733 u68 68),(R Z1706 u99 99),(R Z1706 u99 99)⟩,(R u121 Z2960 121),(R Z4554 u107 107)⟩,⟨⟨(R (R u78 Z704 78) u110 110),Z5817,(R (R u78 Z704 78) u110 110),(R (R u78 Z704 78) u110 110)⟩,⟨(R u119 (R u71 Z2019 71) 119),(R (R (R Z6841 u28 28) u68 68) u99 99),(R u119 (R u71 Z2019 71) 119),(R u119 (R u71 Z2019 71) 119)⟩,Z3380,(R Z4860 u76 76)⟩,⟨⟨Z917,Z6184,Z917,Z917⟩,⟨Z2279,Z7199,Z2279,Z2279⟩,Z3658,(R (R Z5284 u107 107) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z5511 u29 29) u93 93),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1387,(R (R Z6496 u28 28) u88 88),Z1387,Z1387⟩,⟨(R u116 Z2643 116),(R Z7589 u28 28),(R u116 Z2643 116),(R u116 Z2643 116)⟩,Z4206⟩,⟨⟨(R u78 Z484 78),(R Z5646 u127 127),(R u78 Z484 78),(R u78 Z484 78)⟩,⟨Z1758,(R (R Z6757 u68 68) u99 99),Z1758,Z1758⟩,(R u57 Z3022 57),(R (R (R Z4770 u29 29) u76 76) u93 93)⟩,⟨⟨(R u71 Z742 71),(R Z5962 u68 68),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z2136,(R Z6878 u68 68),Z2136,Z2136⟩,Z3439,(R Z4885 u76 76)⟩,⟨⟨(R (R (R u20 Z994 20) u28 28) u52 52),Z6224,(R (R (R u20 Z994 20) u28 28) u52 52),(R (R (R u20 Z994 20) u28 28) u52 52)⟩,⟨Z2332,(R Z7248 u28 28),Z2332,Z2332⟩,Z3722,(R (R (R Z5332 u29 29) u90 90) u93 93)⟩⟩,⟨⟨⟨(R u71 Z318 71),(R (R (R Z5542 u29 29) u93 93) u107 107),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u126 (R u78 Z1546 78) 126),(R Z6554 u28 28),(R u126 (R u78 Z1546 78) 126),(R u126 (R u78 Z1546 78) 126)⟩,⟨(R Z2745 u55 55),(R (R (R Z7692 u28 28) u88 88) u104 104),(R Z2745 u55 55),(R Z2745 u55 55)⟩,(R (R Z4371 u29 29) u93 93)⟩,⟨⟨Z550,(R Z5692 u127 127),Z550,Z550⟩,⟨Z1827,(R Z6787 u68 68),Z1827,Z1827⟩,(R u116 Z3117 116),(R (R Z4797 u76 76) u90 90)⟩,⟨⟨(R u78 Z799 78),(R Z5994 u68 68),(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R Z2187 u110 110),(R Z7046 u99 99),(R Z2187 u110 110),(R Z2187 u110 110)⟩,Z3515,Z5210⟩,⟨⟨Z1088,Z6316,Z1088,Z1088⟩,⟨Z2418,Z7392,Z2418,Z2418⟩,Z3786,(R (R Z5362 u90 90) u127 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20405 ok20405)
