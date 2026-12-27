import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s38639 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391829) (lf 936831191771381782) (lf 57349)) (node (lf 10773348927598900822020) (lf 102265050841116) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 125907840311429) (lf 125358016593996) (lf 125907840311429) (lf 125907840311429)) (node (lf 2040037) (lf 1130514568956166192) (lf 2040037) (lf 2040037))) (node (node (lf 106507) (lf 3383707) (lf 101166881488944) (lf 106507)) (node (lf 1351104630041640972) (lf 8634058105779951190060) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 114912724082829) (lf 8855491124144743727206) (lf 114912724082829) (lf 114912724082829)) (node (lf 16175177905) (lf 1130525566220091472) (lf 16175177905) (lf 16175177905))) (node (node (lf 10403094675) (lf 1080976069815566412) (lf 999913472794493008) (lf 10403094675)) (node (lf 12148170915) (lf 126455917625396) (lf 12148170915) (lf 12148170915)) (node (lf 6107603027) (lf 1130511268005314572) (lf 6107603027) (lf 6107603027)) (node (lf 17249018097) (lf 7231979435594699227144) (lf 17249018097) (lf 17249018097))) (node (node (lf 50031738724379) (lf 8855256894083166552088) (lf 50031738724379) (lf 50031738724379)) (node (lf 1414164371814629418) (lf 128655343566906) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1843297) (lf 1130534358689366042) (lf 1843297) (lf 1843297)) (node (lf 3162407) (lf 76971720097804) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1335431) (lf 3342687) (lf 792723700276658212) (lf 1335431)) (node (lf 8412526040113556504708) (lf 1116978477548601372) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 40136939708425) (lf 15033172052) (lf 40136939708425) (lf 40136939708425)) (node (lf 1126030764565946594) (lf 134704134553680) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 112710479093893) (lf 85770967351324) (lf 1071953475720118320) (lf 112710479093893)) (node (lf 4228243499) (lf 136350985551916) (lf 4228243499) (lf 4228243499)) (node (lf 6376005711) (lf 1130480481410842632) (lf 6376005711) (lf 6376005711)) (node (lf 2007267) (lf 828743704423596040) (lf 2007267) (lf 2007267))) (node (node (lf 46732801155093) (lf 14630469643) (lf 46732801155093) (lf 46732801155093)) (node (lf 1098979476296319124) (lf 109963377180726) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 14967005335) (lf 1103478675661520916) (lf 14967005335) (lf 14967005335)) (node (lf 3318163) (lf 936823495189987336) (lf 3318163) (lf 3318163))) (node (node (lf 1286173) (lf 8855355973274968883224) (lf 1286173) (lf 1286173)) (node (lf 106115691405487) (lf 126456722931776) (lf 106115691405487) (lf 106115691405487)) (node (lf 6778806307) (lf 1103496268921569316) (lf 6778806307) (lf 6778806307)) (node (lf 3211569) (lf 738671705568083988) (lf 3211569) (lf 3211569)))) (node (node (node (lf 4630814725) (lf 3441003) (lf 7010555472807673069606) (lf 4630814725)) (node (lf 11208532105) (lf 810742496564248620) (lf 11208532105) (lf 11208532105)) (node (lf 50033081278531) (lf 123159932829786) (lf 50033081278531) (lf 50033081278531)) (node (lf 62129856929895) (lf 134702925807678) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 385055) (lf 1035926879402246196) (lf 130854232637510) (lf 385055)) (node (lf 62125695672337) (lf 8265042163909842763828) (lf 62125695672337) (lf 62125695672337)) (node (lf 62127843434569) (lf 1103486371437723656) (lf 62127843434569) (lf 62127843434569)) (node (lf 958565) (lf 675614716802023432) (lf 958565) (lf 958565))) (node (node (lf 810733704834072708) (lf 15436144742) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 105015642742935) (lf 8486529194683838267446) (lf 105015642742935) (lf 105015642742935)) (node (lf 66526963769369) (lf 1130493676490096662) (lf 66526963769369) (lf 66526963769369)) (node (lf 3244301) (lf 8781316788803793485836) (lf 3244301) (lf 3244301))) (node (node (lf 6375858207) (lf 8634085116382599184408) (lf 6375858207) (lf 6375858207)) (node (lf 141300197744817) (lf 13422461000) (lf 141300197744817) (lf 141300197744817)) (node (lf 13134604253569890156580) (lf 134701315047462) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3244351) (lf 882806691967041556) (lf 3244351) (lf 3244351)))) (node (node (node (lf 1122439) (lf 3375481) (lf 999890383050162214) (lf 1122439)) (node (lf 1515657) (lf 105564659515436) (lf 1515657) (lf 1515657)) (node (lf 8634058124478226456770) (lf 9150621011627589025888) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 1080995317645164718) (lf 138002668585030) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 5435957257) (lf 12482723851) (lf 909831584239665214) (lf 5435957257)) (node (lf 16174686381) (lf 1116991671688134708) (lf 16174686381) (lf 16174686381)) (node (lf 123709085556937) (lf 1103463281961631756) (lf 123709085556937) (lf 123709085556937)) (node (lf 1693419988264583256) (lf 909801896485928968) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 48929945346069) (lf 9150287705672744402968) (lf 48929945346069) (lf 48929945346069)) (node (lf 16711622839) (lf 9150503897146556252218) (lf 16711622839) (lf 16711622839)) (node (lf 1126021967331868826) (lf 1130493676758532122) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3277079) (lf 828759097855049740) (lf 3277079) (lf 3277079))) (node (node (lf 1335331) (lf 8043555121041219354652) (lf 1335331) (lf 1335331)) (node (lf 15235375299) (lf 136352864600136) (lf 15235375299) (lf 15235375299)) (node (lf 16577847527) (lf 134703328297002) (lf 16577847527) (lf 16577847527)) (node (lf 3293511) (lf 828753600967917590) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 155659) (lf 3539285) (lf 936833390257455130) (lf 155659)) (node (lf 125905692565667) (lf 8412616103305648078876) (lf 125905692565667) (lf 125905692565667)) (node (lf 1026930679425286276) (lf 8855491109851092566092) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1974473) (lf 138000521166896) (lf 1974473) (lf 1974473))) (node (node (lf 1155085) (lf 774702707851493400) (lf 7231979457584931782704) (lf 1155085)) (node (lf 130303739076749) (lf 9150593961442522431532) (lf 130303739076749) (lf 130303739076749)) (node (lf 130306155323589) (lf 131956831289446) (lf 130306155323589) (lf 130306155323589)) (node (lf 141303419117745) (lf 1130534363252768862) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 12013723795) (lf 125353386082388) (lf 12013723795) (lf 12013723795)) (node (lf 12282388627) (lf 131953475846196) (lf 12282388627) (lf 12282388627)) (node (lf 1794259) (lf 1130514566540247052) (lf 1794259) (lf 1794259)) (node (lf 17248952513) (lf 8781505937789120135176) (lf 17248952513) (lf 17248952513))) (node (node (lf 85232590957989897477251082) (lf 102264782405656) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 137451705688242) (lf 112163071557696) (lf 137451705688242) (lf 137451705688242)) (node (lf 193520556818512) (lf 137999715483684) (lf 193520556818512) (lf 193520556818512)) (node (lf 3309863) (lf 8781559983183671934988) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1597603) (lf 3514795) (lf 7231979450987862016036) (lf 1597603)) (node (lf 10847144912192639614982) (lf 123155772080156) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 48933703852101) (lf 1117018059967332436) (lf 48933703852101) (lf 48933703852101)) (node (lf 16175177963) (lf 16845832280) (lf 16175177963) (lf 16175177963))) (node (node (lf 918820095555379332) (lf 10469212171) (lf 936853188446388286) (lf 918820095555379332)) (node (lf 7449600047) (lf 8043600170231632674868) (lf 7449600047) (lf 7449600047)) (node (lf 7449731147) (lf 1130485978969063432) (lf 7449731147) (lf 7449731147)) (node (lf 2023651) (lf 666607517547266056) (lf 2023651) (lf 2023651))) (node (node (lf 83418980840616371454885892) (lf 1053965465221333003) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1499191) (lf 1008906378532257846) (lf 1499191) (lf 1499191)) (node (lf 135254830104726) (lf 1103486372243030036) (lf 135254830104726) (lf 135254830104726)) (node (lf 3449251) (lf 6051198665889813790732) (lf 3449251) (lf 3449251))) (node (node (lf 1279038238836817932) (lf 1008889885857841176) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 105565935583414) (lf 131954281152576) (lf 105565935583414) (lf 105565935583414)) (node (lf 15772459235) (lf 1103512761596231716) (lf 15772459235) (lf 15772459235)) (node (lf 3277107) (lf 738671708655091732) (lf 3277107) (lf 3277107)))) (node (node (node (lf 13221568645) (lf 3244399) (lf 909828290939273254) (lf 13221568645)) (node (lf 1450151) (lf 98967589650476) (lf 1450151) (lf 1450151)) (node (lf 99740291179273090748661770) (lf 8855473103149164445786) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 13503521126143666798638) (lf 1130534361105285182) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 1187975) (lf 12080701492) (lf 1071971072872398928) (lf 1187975)) (node (lf 11216124826914795126800) (lf 109963242962996) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 62128917192777) (lf 134699301781512) (lf 62128917192777) (lf 62128917192777)) (node (lf 2007269) (lf 693629115311538184) (lf 2007269) (lf 2007269))) (node (node (lf 84022336846697872777953286) (lf 1117024658043895920) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 9076653869361651925142) (lf 126456051843126) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12691900407449987383320) (lf 134702523662358) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 3162383) (lf 7453178237092054122508) (lf 3162383) (lf 3162383))) (node (node (lf 12953297041) (lf 9150611964845915668504) (lf 12953297041) (lf 12953297041)) (node (lf 17248559281) (lf 9150593976835685220424) (lf 17248559281) (lf 17248559281)) (node (lf 15369543845) (lf 1130517866820010022) (lf 15369543845) (lf 15369543845)) (node (lf 3408193) (lf 1071957876316946452) (lf 3408193) (lf 3408193)))) (node (node (node (lf 9739988966106397196292) (lf 3473785) (lf 96761721258026) (lf 9739988966106397196292)) (node (lf 58827831877675) (lf 9150485875051465343020) (lf 58827831877675) (lf 58827831877675)) (node (lf 1053962173263995074) (lf 9150666047623862812768) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 202317723713616) (lf 138003608223814) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 11879456909) (lf 1116998269764829248) (lf 936856480001867844) (lf 11879456909)) (node (lf 12953460881) (lf 9150566944242804670516) (lf 12953460881) (lf 12953460881)) (node (lf 123709085556881) (lf 1103472078054785036) (lf 123709085556881) (lf 123709085556881)) (node (lf 17249018041) (lf 7010555456314998652936) (lf 17249018041) (lf 17249018041))) (node (node (lf 84122774184073) (lf 774702704428941336) (lf 84122774184073) (lf 84122774184073)) (node (lf 12416622745) (lf 12482936890) (lf 12416622745) (lf 12416622745)) (node (lf 53332690034767) (lf 134702523695130) (lf 53332690034767) (lf 53332690034767)) (node (lf 3195163) (lf 855785093665898508) (lf 3195163) (lf 3195163))) (node (node (lf 3422871587) (lf 94568469331996) (lf 3422871587) (lf 3422871587)) (node (lf 55531042021443) (lf 1080976068271833164) (lf 55531042021443) (lf 55531042021443)) (node (lf 1108016365720846502) (lf 138002265882666) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3195211) (lf 792716003695263766) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 548883) (lf 3359067) (lf 101165405241370) (lf 548883)) (node (lf 15369347237) (lf 918820091528314908) (lf 15369347237) (lf 15369347237)) (node (lf 12027628456416746422278) (lf 131955086458956) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 61030076604459) (lf 134702926594110) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 81000833945388945089052676) (lf 83568521052171) (lf 8781505959779352690736) (lf 81000833945388945089052676)) (node (lf 129753983254668) (lf 125355869110316) (lf 129753983254668) (lf 129753983254668)) (node (lf 1062963875027697860) (lf 136355146301546) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 974931) (lf 630578719320277000) (lf 974931) (lf 974931))) (node (node (lf 7748434236364146507923) (lf 136347495596039) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1387172460461703204) (lf 9150422830154240180278) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 14698569875) (lf 137998105247756) (lf 14698569875) (lf 14698569875)) (node (lf 3187075) (lf 909801896486158344) (lf 3187075) (lf 3187075))) (node (node (lf 120407060603027) (lf 900803493995544600) (lf 120407060603027) (lf 120407060603027)) (node (lf 1564735) (lf 119859653066816) (lf 1564735) (lf 1564735)) (node (lf 15101321425) (lf 138001058660388) (lf 15101321425) (lf 15101321425)) (node (lf 3244331) (lf 675621310784782356) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1409359877) (lf 3424613) (lf 936838887815823396) (lf 1409359877)) (node (lf 12282290339) (lf 8634112140179386712092) (lf 12282290339) (lf 12282290339)) (node (lf 12101460473106039095364) (lf 1117019159478976596) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 16175177957) (lf 138004682702958) (lf 16175177957) (lf 16175177957))) (node (node (lf 139275) (lf 1008900880973791243) (lf 909834889216999492) (lf 139275)) (node (lf 12819226791) (lf 9150422829054728552500) (lf 12819226791) (lf 12819226791)) (node (lf 14027448523) (lf 1130493675550572552) (lf 14027448523) (lf 14027448523)) (node (lf 2056403) (lf 675614713715015688) (lf 2056403) (lf 2056403))) (node (node (lf 86321931657349) (lf 1035953267681312868) (lf 86321931657349) (lf 86321931657349)) (node (lf 34638307581975) (lf 1116992771199762486) (lf 34638307581975) (lf 34638307581975)) (node (lf 53332287332425) (lf 137998641971220) (lf 53332287332425) (lf 53332287332425)) (node (lf 3178761) (lf 828743704692031500) (lf 3178761) (lf 3178761))) (node (node (lf 86322065875085) (lf 1080947480969510936) (lf 86322065875085) (lf 86322065875085)) (node (lf 1581121) (lf 8855355999663247949896) (lf 1581121) (lf 1581121)) (node (lf 15504007363) (lf 1103478676869480486) (lf 15504007363) (lf 15504007363)) (node (lf 3473717) (lf 792714901499232276) (lf 3473717) (lf 3473717)))) (node (node (node (lf 11074183301) (lf 3441009) (lf 1071957877524906022) (lf 11074183301)) (node (lf 12416589989) (lf 100067101294636) (lf 12416589989) (lf 12416589989)) (node (lf 120410416455883) (lf 9150639022727563657306) (lf 120410416455883) (lf 120410416455883)) (node (lf 132507192090799) (lf 1103496271069052996) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1695879) (lf 1008906381149601846) (lf 7453367415764194721854) (lf 1695879)) (node (lf 11879702701) (lf 8633995059783214399540) (lf 11879702701) (lf 11879702701)) (node (lf 101553901350691461298487312) (lf 1103496267042521096) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 8121147447) (lf 6494001586253917896712) (lf 8121147447) (lf 8121147447))) (node (node (lf 10256632915856606773254) (lf 16643981323) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 106115288719541) (lf 136351656640566) (lf 106115288719541) (lf 106115288719541)) (node (lf 50033349713947) (lf 137998776188950) (lf 50033349713947) (lf 50033349713947)) (node (lf 3293455) (lf 747674506776330252) (lf 3293455) (lf 3293455))) (node (node (lf 15100747921) (lf 126454038577176) (lf 15100747921) (lf 15100747921)) (node (lf 5033730115) (lf 8634112164368642523208) (lf 5033730115) (lf 5033730115)) (node (lf 61029808365639) (lf 1103512761730449446) (lf 61029808365639) (lf 61029808365639)) (node (lf 3547567) (lf 999880487445512212) (lf 3547567) (lf 3547567)))) (node (node (node (lf 9740205143287027277830) (lf 3219847) (lf 12348751914) (lf 9740205143287027277830)) (node (lf 90068884532267569981440010) (lf 112161729380396) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 44535388921869) (lf 8855473108646722584676) (lf 44535388921869) (lf 44535388921869)) (node (lf 16175194349) (lf 1130517869235929162) (lf 16175194349) (lf 16175194349))) (node (node (lf 1450129) (lf 981894678989979720) (lf 999906875724726340) (lf 1450129)) (node (lf 1466419) (lf 8634085131775761973300) (lf 1466419) (lf 1466419)) (node (lf 132506252353681) (lf 137998104870924) (lf 132506252353681) (lf 132506252353681)) (node (lf 2056379) (lf 8781442887394336833544) (lf 2056379) (lf 2056379))) (node (node (lf 101715094462601) (lf 7379508360984463310872) (lf 101715094462601) (lf 101715094462601)) (node (lf 16711688377) (lf 123157785346106) (lf 16711688377) (lf 16711688377)) (node (lf 12913153249393756454942) (lf 134700509741082) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3375389) (lf 101164465717260) (lf 3375389) (lf 3375389))) (node (node (lf 15235063971) (lf 8412526031313100505116) (lf 15235063971) (lf 15235063971)) (node (lf 55531042086981) (lf 119860458373196) (lf 55531042086981) (lf 55531042086981)) (node (lf 16712081639) (lf 134706147213354) (lf 16712081639) (lf 16712081639)) (node (lf 3457357) (lf 936849887629803542) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 1204357) (lf 3211615) (lf 101166075953188) (lf 1204357)) (node (lf 99517413499013) (lf 981870486714220572) (lf 99517413499013) (lf 99517413499013)) (node (lf 12027736546106338197510) (lf 14630469716) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1630361895557480490) (lf 16845832262) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 95118293082253) (lf 1116976279532273688) (lf 999895880608301104) (lf 95118293082253)) (node (lf 3288719399) (lf 9150638997438796218412) (lf 3288719399) (lf 3288719399)) (node (lf 1062963875027648652) (lf 138001460928574) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 679987) (lf 6051198663690790535176) (lf 679987) (lf 679987))) (node (node (lf 46732801122323) (lf 688139) (lf 46732801122323) (lf 46732801122323)) (node (lf 101716973740181) (lf 8043681236124437119030) (lf 101716973740181) (lf 101716973740181)) (node (lf 12544308436063486623812) (lf 1103472078591655956) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 3252619) (lf 1071931485487415304) (lf 3252619) (lf 3252619))) (node (node (lf 119857237680274) (lf 109961363914776) (lf 119857237680274) (lf 119857237680274)) (node (lf 96111964126363120197550110) (lf 9150611986836148224064) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1859683) (lf 1130511269615927332) (lf 1859683) (lf 1859683)) (node (lf 3457325) (lf 8781325800401094754324) (lf 3457325) (lf 3457325)))) (node (node (node (lf 2483134469) (lf 3359079) (lf 91264163069990) (lf 2483134469)) (node (lf 15503646887) (lf 128653330300956) (lf 15503646887) (lf 15503646887)) (node (lf 14027399305) (lf 1117024657037197396) (lf 14027399305) (lf 14027399305)) (node (lf 15906676909) (lf 1103492972131467326) (lf 15906676909) (lf 15906676909))) (node (node (lf 647185) (lf 11543085067) (lf 111063023042630) (lf 647185)) (node (lf 1450033) (lf 9150449850652492824628) (lf 1450033) (lf 1450033)) (node (lf 16040714443) (lf 1103478674856214536) (lf 16040714443) (lf 16040714443)) (node (lf 1728691) (lf 7231799291609604079624) (lf 1728691) (lf 1728691))) (node (node (lf 6641530511650192507012) (lf 15301927012) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 105015777091735) (lf 8486511180285328752694) (lf 105015777091735) (lf 105015777091735)) (node (lf 48933972287513) (lf 137998642118676) (lf 48933972287513) (lf 48933972287513)) (node (lf 3293449) (lf 7453151215494289850380) (lf 3293449) (lf 3293449))) (node (node (lf 4228112411) (lf 9150566928849641881624) (lf 4228112411) (lf 4228112411)) (node (lf 21475369008) (lf 1026930672914825288) (lf 21475369008) (lf 21475369008)) (node (lf 8634112179769926238370) (lf 138001058676774) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3473723) (lf 828759098391920660) (lf 3473723) (lf 3473723)))) (node (node (node (lf 73735) (lf 3359091) (lf 882796792335859750) (lf 73735)) (node (lf 1351817) (lf 9150422824656682041388) (lf 1351817) (lf 1351817)) (node (lf 129207314784459) (lf 8486529217773582450784) (lf 129207314784459) (lf 129207314784459)) (node (lf 1080995317913796814) (lf 1130525565414785092) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 1140957193) (lf 12214919222) (lf 936853181466984510) (lf 1140957193)) (node (lf 16174686383) (lf 1008905279020630068) (lf 16174686383) (lf 16174686383)) (node (lf 132505178595533) (lf 1103503963624030216) (lf 132505178595533) (lf 132505178595533)) (node (lf 2023655) (lf 747672310840082440) (lf 2023655) (lf 2023655))) (node (node (lf 12282159251) (lf 8043483061248158040088) (lf 12282159251) (lf 12282159251)) (node (lf 12953526455) (lf 8043681238323460374586) (lf 12953526455) (lf 12953526455)) (node (lf 122610245066955) (lf 137998776336406) (lf 122610245066955) (lf 122610245066955)) (node (lf 3227925) (lf 101164465340428) (lf 3227925) (lf 3227925))) (node (node (lf 123155772539024) (lf 136349643374616) (lf 123155772539024) (lf 123155772539024)) (node (lf 13624713411) (lf 9150639012831959007304) (lf 13624713411) (lf 13624713411)) (node (lf 61029808136231) (lf 16443179050) (lf 61029808136231) (lf 61029808136231)) (node (lf 3162439) (lf 999880487445659668) (lf 3162439) (lf 3162439)))) (node (node (node (lf 10268844169) (lf 3441021) (lf 1071961172301299754) (lf 10268844169)) (node (lf 24741897609229) (lf 1116987273641623596) (lf 24741897609229) (lf 24741897609229)) (node (lf 1495239061920104460) (lf 128658162139236) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 16175194289) (lf 1103512764146368586) (lf 16175194289) (lf 16175194289))) (node (node (lf 1543675923) (lf 1117002667811340360) (lf 999913472794427462) (lf 1543675923)) (node (lf 3959873587) (lf 8634103146174271488052) (lf 3959873587) (lf 3959873587)) (node (lf 8855446076609906966672) (lf 138001058463756) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 2105589) (lf 909828288926007304) (lf 2105589) (lf 2105589))) (node (node (lf 828746454143238280) (lf 8486313005409049673752) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1531963) (lf 8855473085556978401338) (lf 1531963) (lf 1531963)) (node (lf 123710025195727) (lf 1103496268250480666) (lf 123710025195727) (lf 123710025195727)) (node (lf 3178789) (lf 855760900920426508) (lf 3178789) (lf 3178789))) (node (node (lf 55528894341157) (lf 98966515908636) (lf 55528894341157) (lf 55528894341157)) (node (lf 112713432342723) (lf 8486529206778466173004) (lf 112713432342723) (lf 112713432342723)) (node (lf 1892553) (lf 1130507971886301232) (lf 1892553) (lf 1892553)) (node (lf 3244369) (lf 936831191234428950) (lf 3244369) (lf 3244369)))))) (node (node (node (node (node (lf 155653) (lf 3424597) (lf 999881586957287446) (lf 155653)) (node (lf 11611185315) (lf 9150449837458353291292) (lf 11611185315) (lf 11611185315)) (node (lf 1026932878649893058) (lf 8634112166567665778764) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 1876169) (lf 1103496269726875696) (lf 1876169) (lf 1876169))) (node (node (lf 221195) (lf 83571943604235) (lf 936849889374634032) (lf 221195)) (node (lf 1351106279510409228) (lf 9150566939844758159404) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 130305886871749) (lf 9150639029324633423974) (lf 130305886871749) (lf 130305886871749)) (node (lf 132507057660081) (lf 1130534362313244752) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 12013707411) (lf 13690830859) (lf 1071971067906162768) (lf 12013707411)) (node (lf 12148170899) (lf 9150639001836842729524) (lf 12148170899) (lf 12148170899)) (node (lf 5704933395) (lf 134699570216972) (lf 5704933395) (lf 5704933395)) (node (lf 17249018081) (lf 855758700689211400) (lf 17249018081) (lf 17249018081))) (node (node (lf 50031738740763) (lf 100065759117336) (lf 50031738740763) (lf 50031738740763)) (node (lf 1414164371814629402) (lf 131953878499386) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 53332690018385) (lf 1103473179177041956) (lf 53332690018385) (lf 53332690018385)) (node (lf 3211559) (lf 999876089399001100) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1597575) (lf 3408225) (lf 101166076182564) (lf 1597575)) (node (lf 1368103) (lf 10469670940) (lf 1368103) (lf 1368103)) (node (lf 48933703852103) (lf 1035953265466703956) (lf 48933703852103) (lf 48933703852103)) (node (lf 1126030764565946570) (lf 138002669437008) (lf 1126030764565946570) (lf 1126030764565946570))) (node (node (lf 112711552835717) (lf 85767544340491) (lf 882809992917844030) (lf 112711552835717)) (node (lf 7449468971) (lf 7379517383576880857140) (lf 7449468971) (lf 7449468971)) (node (lf 7449747535) (lf 1103463281693196296) (lf 7449747535) (lf 7449747535)) (node (lf 2007251) (lf 666607516339306504) (lf 2007251) (lf 2007251))) (node (node (lf 46732801187861) (lf 1026943869403299936) (lf 46732801187861) (lf 46732801187861)) (node (lf 9002839869819446395028) (lf 8486421108292781178934) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 16577716375) (lf 1130500273425743892) (lf 16577716375) (lf 16577716375)) (node (lf 3326211) (lf 1071931485487562760) (lf 3326211) (lf 3326211))) (node (node (lf 15944730714125) (lf 9150503878454858579992) (lf 15944730714125) (lf 15944730714125)) (node (lf 106115691372719) (lf 9150639008433912496192) (lf 106115691372719) (lf 106115691372719)) (node (lf 7181492323) (lf 1130517866685792292) (lf 7181492323) (lf 7181492323)) (node (lf 3244337) (lf 6493992585651732906004) (lf 3244337) (lf 3244337)))) (node (node (node (lf 9463472261) (lf 3457387) (lf 855785095410728998) (lf 9463472261)) (node (lf 1368229) (lf 8412526040109193527340) (lf 1368229) (lf 1368229)) (node (lf 58829979639883) (lf 9150612001129799385178) (lf 58829979639883) (lf 58829979639883)) (node (lf 62129856897071) (lf 138001460691006) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 647199) (lf 1080962875676033076) (lf 936859785516154954) (lf 647199)) (node (lf 62126769446929) (lf 8412616116499787612212) (lf 62126769446929) (lf 62126769446929)) (node (lf 53331750395977) (lf 1130507969201946632) (lf 53331750395977) (lf 53331750395977)) (node (lf 958549) (lf 8781325793804024987656) (lf 958549) (lf 958549))) (node (node (lf 810733705035423876) (lf 15435874315) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 135802505322647) (lf 8634103147273783115830) (lf 135802505322647) (lf 135802505322647)) (node (lf 66526426767385) (lf 1130494776001740822) (lf 66526426767385) (lf 66526426767385)) (node (lf 3260685) (lf 675616914617319436) (lf 3260685) (lf 3260685))) (node (node (lf 10537345169) (lf 8855446045267516456984) (lf 10537345169) (lf 10537345169)) (node (lf 17248559295) (lf 9150566955237920948296) (lf 17248559295) (lf 17248559295)) (node (lf 1603345245796859940) (lf 137999849930790) (lf 1603345245796859940) (lf 1603345245796859940)) (node (lf 3309887) (lf 101165002440724) (lf 3309887) (lf 3309887)))) (node (node (node (lf 1237127) (lf 3408249) (lf 909818390100131878) (lf 1237127)) (node (lf 828759099600830600) (lf 900814489111822380) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 981897982156300482) (lf 126458870415456) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 1076488969238724782) (lf 16442392646) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 5436219409) (lf 105562176651328) (lf 936853182003937342) (lf 5436219409)) (node (lf 106114751766673) (lf 12080283700) (lf 106114751766673) (lf 106114751766673)) (node (lf 132505178579145) (lf 1130484879725854732) (lf 132505178579145) (lf 132505178579145)) (node (lf 206716307161204) (lf 936823494652805128) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 48929945346057) (lf 85772107743256) (lf 48929945346057) (lf 48929945346057)) (node (lf 136901614297241) (lf 112162668904506) (lf 136901614297241) (lf 136901614297241)) (node (lf 1126021967331803290) (lf 1130494776270176282) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3293463) (lf 792710504929165324) (lf 3293463) (lf 3293463))) (node (node (lf 2617548835) (lf 8412490002516081475612) (lf 2617548835) (lf 2617548835)) (node (lf 1017928978064244931) (lf 1008918473160163404) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 16040911015) (lf 138001863180330) (lf 16040911015) (lf 16040911015)) (node (lf 3342663) (lf 747680006213517334) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 286731) (lf 3178841) (lf 855785094605422618) (lf 286731)) (node (lf 125906229436579) (lf 8633977032190565351452) (lf 125906229436579) (lf 125906229436579)) (node (lf 1026932878448541828) (lf 9150639015030982262860) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 2040009) (lf 1130525564072607792) (lf 2040009) (lf 2040009))) (node (node (lf 42333143932933) (lf 810731504870522904) (lf 855780690921766960) (lf 42333143932933)) (node (lf 96768634421388) (lf 123156845821996) (lf 96768634421388) (lf 96768634421388)) (node (lf 114912724033677) (lf 136354877866086) (lf 114912724033677) (lf 114912724033677)) (node (lf 9445818464107209818288) (lf 5460866824533992112136) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 14161207443) (lf 126452897726548) (lf 14161207443) (lf 14161207443)) (node (lf 12550824099) (lf 136351522422836) (lf 12550824099) (lf 12550824099)) (node (lf 1728707) (lf 1103496267310956556) (lf 1728707) (lf 1728707)) (node (lf 17248821441) (lf 882780298453483528) (lf 17248821441) (lf 17248821441))) (node (node (lf 85232590957988797898440714) (lf 864774696976515096) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 137451705688218) (lf 1026926274868314176) (lf 137451705688218) (lf 137451705688218)) (node (lf 1585320401457315920) (lf 1103478676735262756) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3326247) (lf 1071933684510818316) (lf 3326247) (lf 3326247)))) (node (node (node (lf 873787397950718084) (lf 3539297) (lf 7674701308757696561188) (lf 873787397950718084)) (node (lf 10847144912193109417990) (lf 8634103132980131954716) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 44535120437257) (lf 15301640276) (lf 44535120437257) (lf 44535120437257)) (node (lf 15906726117) (lf 134705074077790) (lf 15906726117) (lf 15906726117))) (node (node (lf 918828891648401540) (lf 864785690750451723) (lf 104465953390654) (lf 918828891648401540)) (node (lf 11879702695) (lf 8264961099116549947444) (lf 11879702695) (lf 11879702695)) (node (lf 6375989319) (lf 1103466580228128776) (lf 6375989319) (lf 6375989319)) (node (lf 2023635) (lf 8191020976244990836744) (lf 2023635) (lf 2023635))) (node (node (lf 86321931657363) (lf 1117015861950873696) (lf 86321931657363) (lf 86321931657363)) (node (lf 34638307680295) (lf 1026920777310175286) (lf 34638307680295) (lf 34638307680295)) (node (lf 16510501014) (lf 1130507970007253012) (lf 16510501014) (lf 16510501014)) (node (lf 3482023) (lf 6124985642184786214924) (lf 3482023) (lf 3482023))) (node (node (lf 156132597465100) (lf 1026904284635758616) (lf 156132597465100) (lf 156132597465100)) (node (lf 105565935583406) (lf 136352327729216) (lf 105565935583406) (lf 105565935583406)) (node (lf 15369789635) (lf 1130534359360454692) (lf 15369789635) (lf 15369789635)) (node (lf 3375413) (lf 828753600833699860) (lf 3375413) (lf 3375413)))) (node (node (node (lf 10000375941) (lf 3285391) (lf 936849888703545382) (lf 10000375941)) (node (lf 12416508041) (lf 819749695819005996) (lf 12416508041) (lf 12416508041)) (node (lf 99740291233317385855918090) (lf 9150621008329054142554) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 13503521126143398363182) (lf 134703328313412) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 1433745) (lf 12080021515) (lf 122058139484248) (lf 1433745)) (node (lf 91882494649641645491191824) (lf 8043699249423435006004) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 53331750363153) (lf 137997836664840) (lf 53331750363153) (lf 53331750363153)) (node (lf 2007221) (lf 738665110377365512) (lf 2007221) (lf 2007221))) (node (node (lf 10256524826167014998022) (lf 16107044871) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 9076626847213796245654) (lf 128655075131446) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1794139) (lf 138001058545686) (lf 1794139) (lf 1794139)) (node (lf 3211535) (lf 7674539165976971395084) (lf 3211535) (lf 3211535))) (node (node (lf 15100780689) (lf 125354526933016) (lf 15100780689) (lf 15100780689)) (node (lf 1153027620231119024) (lf 123158724870216) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 130307497435301) (lf 134701315194918) (lf 130307497435301) (lf 130307497435301)) (node (lf 3440961) (lf 882786896731209748) (lf 3440961) (lf 3440961)))) (node (node (node (lf 79791760533807327459983364) (lf 3506553) (lf 96762929217578) (lf 79791760533807327459983364)) (node (lf 90067113590792198824411146) (lf 109962706092076) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1053962173398212802) (lf 131956428636256) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 202317723713584) (lf 134706147213382) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 14026940557) (lf 12886007872) (lf 107758045675588) (lf 14026940557)) (node (lf 16174817457) (lf 119858847760436) (lf 16174817457) (lf 16174817457)) (node (lf 132505178579089) (lf 1130493675819008012) (lf 132505178579089) (lf 132505178579089)) (node (lf 1153058410315284664) (lf 792708305905909768) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 101715094462613) (lf 8264916047727113371672) (lf 101715094462613) (lf 101715094462613)) (node (lf 16711622837) (lf 8855419042361449857082) (lf 16711622837) (lf 16711622837)) (node (lf 53332690034719) (lf 138001058578458) (lf 53332690034719) (lf 53332690034719)) (node (lf 3244315) (lf 882806691430170636) (lf 3244315) (lf 3244315))) (node (node (lf 6644097059) (lf 7379508363183486566428) (lf 6644097059) (lf 6644097059)) (node (lf 46734412161093) (lf 1117004865827668044) (lf 46734412161093) (lf 46734412161093)) (node (lf 16175128805) (lf 138002668585002) (lf 16175128805) (lf 16175128805)) (node (lf 3244363) (lf 855785094336987158) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 548899) (lf 3440987) (lf 84668301492250) (lf 548899)) (node (lf 12148056197) (lf 8633995046589074866204) (lf 12148056197) (lf 12148056197)) (node (lf 98531217785703672605851654) (lf 136353133035596) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1630363545429098570) (lf 138001461477438) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 81000834017446539126980612) (lf 1008889888475185176) (lf 882802289893998640) (lf 81000834017446539126980612)) (node (lf 1062946280693858444) (lf 8634112148975479734316) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 936861435992506508) (lf 136355548954736) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 974899) (lf 7453115184498247565320) (lf 974899) (lf 974899))) (node (node (lf 1220629) (lf 136348502523988) (lf 1220629) (lf 1220629)) (node (lf 1387172460461703188) (lf 102266795671606) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 48933972369477) (lf 1130525561656688652) (lf 48933972369477) (lf 48933972369477)) (node (lf 3195139) (lf 936823494653034504) (lf 3195139) (lf 3195139))) (node (node (lf 120409073885339) (lf 8265042148516679974936) (lf 120409073885339) (lf 120409073885339)) (node (lf 35738356244535) (lf 8412724209487914467392) (lf 35738356244535) (lf 35738356244535)) (node (lf 17248821471) (lf 1103486373316771876) (lf 17248821471) (lf 17248821471)) (node (lf 3309867) (lf 6493929535256949604372) (lf 3309867) (lf 3309867)))) (node (node (node (lf 2483101701) (lf 3457381) (lf 90165859631140) (lf 2483101701)) (node (lf 15503515811) (lf 8855473069064303984668) (lf 15503515811) (lf 15503515811)) (node (lf 14027399365) (lf 15435874388) (lf 14027399365) (lf 14027399365)) (node (lf 16175177933) (lf 1130511271360757822) (lf 16175177933) (lf 16175177933))) (node (node (lf 139271) (lf 1026915279751708683) (lf 936856486981271620) (lf 139271)) (node (lf 16040452263) (lf 8412580087702768582708) (lf 16040452263) (lf 16040452263)) (node (lf 14966989007) (lf 1103473177297993736) (lf 14966989007) (lf 14966989007)) (node (lf 2056371) (lf 6493929528659879837704) (lf 2056371) (lf 2056371))) (node (node (lf 99516339658901) (lf 1053967664244621323) (lf 99516339658901) (lf 99516339658901)) (node (lf 65424633159703) (lf 12214501430) (lf 65424633159703) (lf 65424633159703)) (node (lf 66526963769429) (lf 1130514567077117972) (lf 66526963769429) (lf 66526963769429)) (node (lf 3211529) (lf 7010429357724455305228) (lf 3211529) (lf 3211529))) (node (node (lf 10537312397) (lf 1116976278525345816) (lf 10537312397) (lf 10537312397)) (node (lf 175926223028272) (lf 9150503904843137646664) (lf 175926223028272) (lf 175926223028272)) (node (lf 15504007331) (lf 1130500274633703462) (lf 15504007331) (lf 15504007331)) (node (lf 3522869) (lf 81368558419988) (lf 3522869) (lf 3522869)))) (node (node (node (lf 13221666949) (lf 3457393) (lf 7231979452087373643814) (lf 13221666949)) (node (lf 1450149) (lf 7527109346167288709164) (lf 1450149) (lf 1450149)) (node (lf 129206509478091) (lf 128657491050586) (lf 129206509478091) (lf 129206509478091)) (node (lf 132507192058031) (lf 1130517868833275972) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1695919) (lf 1026920779659116598) (lf 7674728344649111994430) (lf 1695919)) (node (lf 106114751783085) (lf 9150503893848021368884) (lf 106114751783085) (lf 106114751783085)) (node (lf 101553901350691461298454544) (lf 1130517864806744072) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 7986798647) (lf 828753600028393480) (lf 7986798647) (lf 7986798647))) (node (node (lf 100615582834835) (lf 6346382606463792283672) (lf 100615582834835) (lf 100615582834835)) (node (lf 12416639157) (lf 7379562422871689527354) (lf 12416639157) (lf 12416639157)) (node (lf 1558297154224275530) (lf 1130514567211335702) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3326223) (lf 828753600296828940) (lf 3326223) (lf 3326223))) (node (node (lf 15101075609) (lf 128653061865496) (lf 15101075609) (lf 15101075609)) (node (lf 5570601027) (lf 8855473093253559795784) (lf 5570601027) (lf 5570601027)) (node (lf 61029808365607) (lf 1130534359494672422) (lf 61029808365607) (lf 61029808365607)) (node (lf 3178821) (lf 1071938082557181972) (lf 3178821) (lf 3178821)))) (node (node (node (lf 9731907717) (lf 3375485) (lf 130854232637482) (lf 9731907717)) (node (lf 1417261) (lf 1008900880974118956) (lf 1417261) (lf 1417261)) (node (lf 42336231399437) (lf 9150621013826612281444) (lf 42336231399437) (lf 42336231399437)) (node (lf 132507192107185) (lf 134703731114058) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1712273) (lf 1008916276754251848) (lf 1071964470836396100) (lf 1712273)) (node (lf 3691421747) (lf 9150593965840568942644) (lf 3691421747) (lf 3691421747)) (node (lf 8855446076609906966728) (lf 1103478675124649996) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 3113076) (lf 855785093397463048) (lf 3113076) (lf 3113076))) (node (node (lf 10268876937) (lf 810731501447970840) (lf 10268876937) (lf 10268876937)) (node (lf 136902151184537) (lf 9150611983537613340730) (lf 136902151184537) (lf 136902151184537)) (node (lf 1576312652513787934) (lf 137999044624410) (lf 1576312652513787934) (lf 1576312652513787934)) (node (lf 3440925) (lf 1071957875780075532) (lf 3440925) (lf 3440925))) (node (node (lf 1017911383462019235) (lf 8486313007608072929308) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 97926090784102505085681668) (lf 8412724216084984234060) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16175128777) (lf 138004682096682) (lf 16175128777) (lf 16175128777)) (node (lf 3490125) (lf 101165136805910) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 1335429) (lf 3244383) (lf 90164651442212) (lf 1335429)) (node (lf 125906229502117) (lf 1026906483659014172) (lf 125906229502117) (lf 125906229502117)) (node (lf 1646665) (lf 1026943867054456916) (lf 1646665) (lf 1646665)) (node (lf 131407546245323) (lf 134703731900490) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 112710479126669) (lf 10201653272) (lf 909823887658270768) (lf 112710479126669)) (node (lf 4228259887) (lf 128654404042796) (lf 4228259887) (lf 4228259887)) (node (lf 1695823) (lf 16845283398) (lf 1695823) (lf 1695823)) (node (lf 13651122103079349665842) (lf 6124985639985762959368) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 29139004497941) (lf 1117012563415990362) (lf 29139004497941) (lf 29139004497941)) (node (lf 99517816152213) (lf 8265042165009354391606) (lf 99517816152213) (lf 99517816152213)) (node (lf 12544308436063486623764) (lf 1103473178103300116) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 3260675) (lf 7674755336560062316552) (lf 3260675) (lf 3260675))) (node (node (lf 119859250954395) (lf 918817892505059352) (lf 119859250954395) (lf 119859250954395)) (node (lf 11732417495893935505438) (lf 125357211287616) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 6913040483) (lf 134701180829732) (lf 6913040483) (lf 6913040483)) (node (lf 3506477) (lf 828747003763834900) (lf 3506477) (lf 3506477)))) (node (node (node (lf 4630618117) (lf 3457383) (lf 909818389160345638) (lf 4630618117)) (node (lf 8486322024707295297670) (lf 9150666010240467468316) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 114362699776136) (lf 16107044948) (lf 114362699776136) (lf 114362699776136)) (node (lf 15906480301) (lf 1130514569895690302) (lf 15906480301) (lf 15906480301))) (node (node (lf 253963) (lf 900818890580885556) (lf 114361557975110) (lf 253963)) (node (lf 62126769446959) (lf 105565196386356) (lf 62126769446959) (lf 62126769446959)) (node (lf 16040845519) (lf 1130500272620437512) (lf 16040845519) (lf 16040845519)) (node (lf 9224480056518695862450) (lf 675614715594063880) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 702645114753925252) (lf 15301640203) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 101717107859607) (lf 8634085132875273601078) (lf 101717107859607) (lf 101717107859607)) (node (lf 66526426865689) (lf 1103512760522489876) (lf 66526426865689) (lf 66526426865689)) (node (lf 3326217) (lf 7674512144379207122956) (lf 3326217) (lf 3326217))) (node (node (lf 6375596059) (lf 119856968712216) (lf 6375596059) (lf 6375596059)) (node (lf 106115691389105) (lf 1053952271081701448) (lf 106115691389105) (lf 106115691389105)) (node (lf 1876069) (lf 1130507971215212582) (lf 1876069) (lf 1876069)) (node (lf 3506491) (lf 7453277320681902964756) (lf 3506491) (lf 3506491)))) (node (node (node (lf 188423) (lf 3424627) (lf 909818389160575014) (lf 188423)) (node (lf 12416589961) (lf 102266124582956) (lf 12416589961) (lf 12416589961)) (node (lf 129206509461699) (lf 9150612004428334268512) (lf 129206509461699) (lf 129206509461699)) (node (lf 1080995317913796782) (lf 134703730999366) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 3288473613) (lf 900822189115768890) (lf 104459510792254) (lf 3288473613)) (node (lf 132504104607919) (lf 1026919677798547508) (lf 132504104607919) (lf 132504104607919)) (node (lf 123709085573321) (lf 1130525561388253192) (lf 123709085573321) (lf 123709085573321)) (node (lf 16577781943) (lf 8781397851398063046664) (lf 16577781943) (lf 16577781943))) (node (node (lf 819738705199775878) (lf 8412417942723020161048) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 106115288719513) (lf 8486403096093294919738) (lf 106115288719513) (lf 106115288719513)) (node (lf 122610245001371) (lf 1130525562327777302) (lf 122610245001371) (lf 122610245001371)) (node (lf 3162391) (lf 882782497342308364) (lf 3162391) (lf 3162391))) (node (node (lf 123158188490904) (lf 6641602571436743295004) (lf 123158188490904) (lf 123158188490904)) (node (lf 14161584323) (lf 128656283091016) (lf 14161584323) (lf 14161584323)) (node (lf 13208400242012121219110) (lf 16845832234) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3211591) (lf 1071938082557329428) (lf 3211591) (lf 3211591)))) (node (node (node (lf 13490069641) (lf 3473789) (lf 114354578571306) (lf 13490069641)) (node (lf 26941055082509) (lf 11543412780) (lf 26941055082509) (lf 26941055082509)) (node (lf 1495237412451287052) (lf 9150666049822886068324) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 141303419363505) (lf 1130534361910591562) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 1812111379) (lf 13422878792) (lf 1071971067906097222) (lf 1812111379)) (node (lf 92484965266054652776169490) (lf 9150611980239078457396) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 8855446076609906933904) (lf 1103486371706159116) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 2105581) (lf 936849886690279432) (lf 2105581) (lf 2105581))) (node (node (lf 1269787) (lf 8633886957998994522136) (lf 1269787) (lf 1269787)) (node (lf 34638576115755) (lf 126456320278586) (lf 34638576115755) (lf 34638576115755)) (node (lf 15101321423) (lf 1130517866014703642) (lf 15101321423) (lf 15101321423)) (node (lf 3195173) (lf 8781505939988143390732) (lf 3195173) (lf 3195173))) (node (node (lf 55528357404677) (lf 9150404801462079504412) (lf 55528357404677) (lf 55528357404677)) (node (lf 125907840311491) (lf 8634103159368411021388) (lf 125907840311491) (lf 125907840311491)) (node (lf 16712081637) (lf 1103489672657010736) (lf 16712081637) (lf 16712081637)) (node (lf 3293521) (lf 82469278236694) (lf 3293521) (lf 3293521)))))) (node (node (node (node (node (lf 286725) (lf 3473749) (lf 1071939182068957206) (lf 286725)) (node (lf 12148056227) (lf 105563585773596) (lf 12148056227) (lf 12148056227)) (node (lf 918844288368394372) (lf 9150621000632472748108) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 16712081609) (lf 1130517867491098672) (lf 16712081609) (lf 16712081609))) (node (node (lf 352267) (lf 100064618266635) (lf 101166881636400) (lf 352267)) (node (lf 97318390243469) (lf 119858310889516) (lf 97318390243469) (lf 97318390243469)) (node (lf 112713566560397) (lf 128658296356966) (lf 112713566560397) (lf 112713566560397)) (node (lf 17248952529) (lf 134706147213400) (lf 17248952529) (lf 17248952529))) (node (node (lf 14161191059) (lf 123154362794068) (lf 14161191059) (lf 14161191059)) (node (lf 12550856883) (lf 128654940913716) (lf 12550856883) (lf 12550856883)) (node (lf 6107586627) (lf 137998105100300) (lf 6107586627) (lf 6107586627)) (node (lf 17249018049) (lf 7674701293364533772296) (lf 17249018049) (lf 17249018049))) (node (node (lf 85231410240267290920763402) (lf 8043618169236979400728) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1414162721943142426) (lf 136351925076026) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1585320401457315920) (lf 1130494776941264932) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3227943) (lf 1071933684510670860) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1335443) (lf 3440993) (lf 936849888569327652) (lf 1335443)) (node (lf 10846928735012479320070) (lf 9150566931048665137180) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 44535120453641) (lf 1053967664244621396) (lf 44535120453641) (lf 44535120453641)) (node (lf 1126029664987136202) (lf 12348989528) (lf 1126029664987136202) (lf 1126029664987136202))) (node (node (lf 112711552966797) (lf 1053928081825431563) (lf 104465953243198) (lf 112711552966797)) (node (lf 4228243495) (lf 7527091336166825705524) (lf 4228243495) (lf 4228243495)) (node (lf 5302214727) (lf 1130484879457419272) (lf 5302214727) (lf 5302214727)) (node (lf 2007219) (lf 7453151213295266594824) (lf 2007219) (lf 2007219))) (node (node (lf 83417800140907063963435012) (lf 1026943867054456843) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1098977826827436180) (lf 9150503894947532996662) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 16510599378) (lf 134702523645972) (lf 16510599378) (lf 16510599378)) (node (lf 3350935) (lf 5534689831825006821388) (lf 3350935) (lf 3350935))) (node (node (lf 156132597514260) (lf 112160387203096) (lf 156132597514260) (lf 156132597514260)) (node (lf 105015911309487) (lf 128655746220096) (lf 105015911309487) (lf 105015911309487)) (node (lf 6913024067) (lf 134701180977188) (lf 6913024067) (lf 6913024067)) (node (lf 3309873) (lf 828752501322055700) (lf 3309873) (lf 3309873)))) (node (node (node (lf 10000343173) (lf 3162479) (lf 882806693175001126) (lf 10000343173)) (node (lf 12416589991) (lf 8633886968994110799916) (lf 12416589991) (lf 12416589991)) (node (lf 58829979607107) (lf 125358956118106) (lf 58829979607107) (lf 58829979607107)) (node (lf 61030076833871) (lf 1130525565012131902) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 647215) (lf 1116991672695062580) (lf 111063023157322) (lf 647215)) (node (lf 11215908654132681342992) (lf 8633977045384704884788) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 62127843418185) (lf 1103489669972656136) (lf 62127843418185) (lf 62127843418185)) (node (lf 958517) (lf 828747002958528520) (lf 958517) (lf 958517))) (node (node (lf 1237015) (lf 1080992560946429963) (lf 1237015) (lf 1237015)) (node (lf 7010591510958326464662) (lf 9150611981338590085174) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12691792317210304249880) (lf 137998775959574) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 3293453) (lf 675616915825278988) (lf 3293453) (lf 3293453))) (node (node (lf 12953297049) (lf 9150593950447406153752) (lf 12953297049) (lf 12953297049)) (node (lf 12953526449) (lf 119860189937736) (lf 12953526449) (lf 12953526449)) (node (lf 15369789637) (lf 1130514568285077542) (lf 15369789637) (lf 15369789637)) (node (lf 3350935) (lf 936849887495585812) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1368199) (lf 3424633) (lf 936839987864404006) (lf 1368199)) (node (lf 58827026571307) (lf 8265042159511796252716) (lf 58827026571307) (lf 58827026571307)) (node (lf 1053955576194228418) (lf 9150639026026098540640) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 1974385) (lf 16845045830) (lf 1974385) (lf 1974385))) (node (node (lf 9731940489) (lf 1026926274868150283) (lf 8781587032269226901566) (lf 9731940489)) (node (lf 132504104607917) (lf 8265123228703135580212) (lf 132504104607917) (lf 132504104607917)) (node (lf 114912724066449) (lf 1103464381473275916) (lf 114912724066449) (lf 114912724066449)) (node (lf 1693419988264583256) (lf 74772696612872) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 48929945329673) (lf 6641602569237720039448) (lf 48929945329673) (lf 48929945329673)) (node (lf 12953526453) (lf 1026922976333430842) (lf 12953526453) (lf 12953526453)) (node (lf 1126020317460381850) (lf 137999044395034) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3326231) (lf 7674638245168773726220) (lf 3326231) (lf 3326231))) (node (node (lf 2885984291) (lf 8633850931400998748188) (lf 2885984291) (lf 2885984291)) (node (lf 1613893) (lf 1035940071327039564) (lf 1613893) (lf 1613893)) (node (lf 131407143526567) (lf 16442245162) (lf 131407143526567) (lf 131407143526567)) (node (lf 3457353) (lf 747680007421476886) (lf 3457353) (lf 3457353))))) (node (node (node (node (lf 548875) (lf 3277145) (lf 882806692369694746) (lf 548875)) (node (lf 12148121765) (lf 9150485866255372320796) (lf 12148121765) (lf 12148121765)) (node (lf 1026932878649892996) (lf 128656551526476) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 1117024664420122824) (lf 1103512762401538096) (lf 1117024664420122824) (lf 1117024664420122824))) (node (node (lf 42334217805837) (lf 900803497418096664) (lf 7674701315354766327856) (lf 42334217805837)) (node (lf 129754184655012) (lf 8634103141776224976940) (lf 129754184655012) (lf 129754184655012)) (node (lf 130306155323533) (lf 9150666053121420951658) (lf 130306155323533) (lf 130306155323533)) (node (lf 974965) (lf 5534653800828964536328) (lf 974965) (lf 974965))) (node (node (lf 12013756563) (lf 128649974677515) (lf 12013756563) (lf 12013756563)) (node (lf 12550824083) (lf 8043618185729653817398) (lf 12550824083) (lf 12550824083)) (node (lf 1728659) (lf 1130517865075179532) (lf 1728659) (lf 1728659)) (node (lf 1157561459784024256) (lf 7674728314962298044424) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 85232590957989897410068490) (lf 105563317338136) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 137451504287898) (lf 1116998268757901376) (lf 137451504287898) (lf 137451504287898)) (node (lf 193520556769360) (lf 1130500274499485732) (lf 193520556769360) (lf 193520556769360)) (node (lf 3162411) (lf 6051207677487115059220) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1089541) (lf 3375461) (lf 855774095059959844) (lf 1089541)) (node (lf 88859811120685952352403462) (lf 9150611967044938924060) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 48933166948361) (lf 1053968763756265556) (lf 48933166948361) (lf 48933166948361)) (node (lf 15906726093) (lf 138003608961118) (lf 15906726093) (lf 15906726093))) (node (node (lf 918828892453732493) (lf 918828887084204043) (lf 1071961177267748926) (lf 918828892453732493)) (node (lf 12819243183) (lf 8633895980591412068404) (lf 12819243183) (lf 12819243183)) (node (lf 7449731143) (lf 1130488177992351752) (lf 7449731143) (lf 7449731143)) (node (lf 2023603) (lf 8781316786604770230280) (lf 2023603) (lf 2023603))) (node (node (lf 99516071190675) (lf 15033491552) (lf 99516071190675) (lf 99516071190675)) (node (lf 34638307680279) (lf 1035927976699134006) (lf 34638307680279) (lf 34638307680279)) (node (lf 16510599318) (lf 1103489670777962516) (lf 16510599318) (lf 16510599318)) (node (lf 3514795) (lf 666609713483513868) (lf 3514795) (lf 3514795))) (node (node (lf 10537361557) (lf 1035911484024717336) (lf 10537361557) (lf 10537361557)) (node (lf 105565935550638) (lf 8486421118188385828936) (lf 105565935550638) (lf 105565935550638)) (node (lf 15369789603) (lf 134701314818086) (lf 15369789603) (lf 15369789603)) (node (lf 3391797) (lf 7453232284685629177876) (lf 3391797) (lf 3391797)))) (node (node (node (lf 11074117765) (lf 3309935) (lf 101166210547750) (lf 11074117765)) (node (lf 1515687) (lf 8633895976193365557292) (lf 1515687) (lf 1515687)) (node (lf 99740291233317385788735498) (lf 126458467762266) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 132507192090855) (lf 138001863196740) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 1695889) (lf 900819990092513334) (lf 130854232637528) (lf 1695889)) (node (lf 11216124835161333678096) (lf 8265060178308352278580) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 101553310987325458780586000) (lf 1103492968507588616) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2023543) (lf 738665111585325064) (lf 2023543) (lf 2023543))) (node (node (lf 10256632912558071889926) (lf 16107044875) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 9076653869361651826838) (lf 9150666024534118629430) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 52232909905947) (lf 1130507970141470742) (lf 52232909905947) (lf 52232909905947)) (node (lf 3244303) (lf 7453223273088327909388) (lf 3244303) (lf 3244303))) (node (node (lf 15101075613) (lf 8634112137980363456536) (lf 15101075613) (lf 15101075613)) (node (lf 1597507) (lf 9150611991234194735176) (lf 1597507) (lf 1597507)) (node (lf 9003074083391570215076) (lf 137999850078246) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3473729) (lf 936830091722801172) (lf 3473729) (lf 3473729)))) (node (node (node (lf 9740205138888510980100) (lf 3539321) (lf 12348604458) (lf 9740205138888510980100)) (node (lf 90068884478223274941366282) (lf 8633995055385167888428) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1679437) (lf 136354475212896) (lf 1679437) (lf 1679437)) (node (lf 1657386792661942320) (lf 138004682096710) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 1187977) (lf 12885426187) (lf 999906875724578884) (lf 1187977)) (node (lf 132504104607889) (lf 8412724202890844700724) (lf 132504104607889) (lf 132504104607889)) (node (lf 123709085524113) (lf 1130494775330652172) (lf 123709085524113) (lf 123709085524113)) (node (lf 2056427) (lf 7453277314084833198088) (lf 2056427) (lf 2056427))) (node (node (lf 10268893321) (lf 9150359763266782461976) (lf 10268893321) (lf 10268893321)) (node (lf 136901614280857) (lf 9150566947541339553850) (lf 136901614280857) (lf 136901614280857)) (node (lf 1576312652513886286) (lf 1130507970409906202) (lf 1576312652513886286) (lf 1576312652513886286)) (node (lf 3277083) (lf 909828289194442764) (lf 3277083) (lf 3277083))) (node (node (lf 11208532131) (lf 7527082315773431414812) (lf 11208532131) (lf 11208532131)) (node (lf 55530505183301) (lf 13690896460) (lf 55530505183301) (lf 55530505183301)) (node (lf 15504023753) (lf 16845045802) (lf 15504023753) (lf 15504023753)) (node (lf 3293515) (lf 101165136658454) (lf 3293515) (lf 3293515))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490139) (lf 828753601907441700) (lf 77978150488493595035746308)) (node (lf 15369412773) (lf 9150503880653881835548) (lf 15369412773) (lf 15369412773)) (node (lf 12027736542807803314182) (lf 1026940568519524436) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1630363545429098538) (lf 134703329247300) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 81000834017453136196747268) (lf 1035911486239457304) (lf 936845484885590064) (lf 81000834017453136196747268)) (node (lf 1433647) (lf 9150620983040286703660) (lf 1433647) (lf 1433647)) (node (lf 1062963875027697804) (lf 137999850315814) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 811091) (lf 630578720528236552) (lf 811091) (lf 811091))) (node (node (lf 29138736029715) (lf 136347495596043) (lf 29138736029715) (lf 29138736029715)) (node (lf 11363716796102272647188) (lf 7379562420672666271798) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 46734814781461) (lf 1130534357749841932) (lf 46734814781461) (lf 46734814781461)) (node (lf 3219847) (lf 74772696842248) (lf 3219847) (lf 3219847))) (node (node (lf 120409073868947) (lf 8855337958876459368472) (lf 120409073868947) (lf 120409073868947)) (node (lf 35738356244511) (lf 123158187999296) (lf 35738356244511) (lf 35738356244511)) (node (lf 17248821457) (lf 1130507971080994852) (lf 17248821457) (lf 17248821457)) (node (lf 3326251) (lf 828744804740546580) (lf 3326251) (lf 3326251)))) (node (node (node (lf 4630585349) (lf 3506533) (lf 936838888352776228) (lf 4630585349)) (node (lf 12282355879) (lf 126454307012636) (lf 12282355879) (lf 12282355879)) (node (lf 114912455598217) (lf 1117021358502264916) (lf 114912455598217) (lf 114912455598217)) (node (lf 16175177901) (lf 134702925660222) (lf 16175177901) (lf 16175177901))) (node (node (lf 253969) (lf 1053936877918584843) (lf 107764488273988) (lf 253969)) (node (lf 16040583343) (lf 8486367063997741006900) (lf 16040583343) (lf 16040583343)) (node (lf 16040730831) (lf 1130494775062216712) (lf 16040730831) (lf 16040730831)) (node (lf 1859795) (lf 828744803935240200) (lf 1859795) (lf 1859795))) (node (node (lf 99516071190661) (lf 1080989262411497483) (lf 99516071190661) (lf 99516071190661)) (node (lf 101717107957911) (lf 119858981978166) (lf 101717107957911) (lf 101717107957911)) (node (lf 53332287332377) (lf 1103496267847827476) (lf 53332287332377) (lf 53332287332377)) (node (lf 3227913) (lf 7231790286609372577804) (lf 3227913) (lf 3227913))) (node (node (lf 86321998758028) (lf 10201235480) (lf 86321998758028) (lf 86321998758028)) (node (lf 21475369022) (lf 112163608428616) (lf 21475369022) (lf 21475369022)) (node (lf 15772442819) (lf 101166210785318) (lf 15772442819) (lf 15772442819)) (node (lf 3359035) (lf 81369766379540) (lf 3359035) (lf 3359035)))) (node (node (node (lf 13221798021) (lf 3482023) (lf 855775194571587622) (lf 13221798021)) (node (lf 12416491657) (lf 8043618180232095678508) (lf 12416491657) (lf 12416491657)) (node (lf 120410282221763) (lf 131956025983066) (lf 120410282221763) (lf 120410282221763)) (node (lf 131407411994831) (lf 134703328460868) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 113261375783046) (lf 1035927978913873974) (lf 882809986475393086) (lf 113261375783046)) (node (lf 132503030849709) (lf 112162266251316) (lf 132503030849709) (lf 132503030849709)) (node (lf 114912858317001) (lf 134699301928968) (lf 114912858317001) (lf 114912858317001)) (node (lf 2040055) (lf 747672309632122888) (lf 2040055) (lf 2040055))) (node (node (lf 10268893331) (lf 7379400274593406222360) (lf 10268893331) (lf 10268893331)) (node (lf 101717107974297) (lf 8043645209526441345082) (lf 101717107974297) (lf 101717107974297)) (node (lf 1558297154224275482) (lf 1130517865746268182) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3178773) (lf 747674508655378444) (lf 3178773) (lf 3178773))) (node (node (lf 15101075601) (lf 9150666008041444212760) (lf 15101075601) (lf 15101075601)) (node (lf 5033746499) (lf 9150620998433449492552) (lf 5033746499) (lf 5033746499)) (node (lf 65428391780423) (lf 134701985955882) (lf 65428391780423) (lf 65428391780423)) (node (lf 3195205) (lf 909808494495481876) (lf 3195205) (lf 3195205)))) (node (node (node (lf 10268778629) (lf 3391869) (lf 882809985133166634) (lf 10268778629)) (node (lf 26941055131685) (lf 1026915279752036396) (lf 26941055131685) (lf 26941055131685)) (node (lf 44535388872717) (lf 126459138850916) (lf 44535388872717) (lf 44535388872717)) (node (lf 17248952559) (lf 138002265997386) (lf 17248952559) (lf 17248952559))) (node (node (lf 14027202705) (lf 1026930675263766600) (lf 111056580591686) (lf 14027202705)) (node (lf 3959857203) (lf 123157382692916) (lf 3959857203) (lf 3959857203)) (node (lf 8265082710607389065360) (lf 1130500272888872972) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 2105595) (lf 882806691161735176) (lf 2105595) (lf 2105595))) (node (node (lf 12416393365) (lf 8043591147639215128600) (lf 12416393365) (lf 12416393365)) (node (lf 16711622809) (lf 125356808634426) (lf 16711622809) (lf 16711622809)) (node (lf 1576312102422429726) (lf 1103492969715548186) (lf 1576312102422429726) (lf 1576312102422429726)) (node (lf 3490077) (lf 7231979437793722482700) (lf 3490077) (lf 3490077))) (node (node (lf 1351717) (lf 8633886960198017777692) (lf 1351717) (lf 1351717)) (node (lf 97926681079912863791333380) (lf 9150593979034708475980) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1974503) (lf 134702523875376) (lf 1974503) (lf 1974503)) (node (lf 3178833) (lf 855766397270605846) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 1597573) (lf 3277151) (lf 90165859401764) (lf 1597573)) (node (lf 125905692565637) (lf 1035913683047972892) (lf 125905692565637) (lf 125905692565637)) (node (lf 44535120453701) (lf 1035951066443415636) (lf 44535120453701) (lf 44535120453701)) (node (lf 131407411962059) (lf 138002266783818) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 112711552868493) (lf 810733703893778460) (lf 936845485422542896) (lf 112711552868493)) (node (lf 7449485359) (lf 9150666019036560490540) (lf 7449485359) (lf 7449485359)) (node (lf 5436465227) (lf 138002266234954) (lf 5436465227) (lf 5436465227)) (node (lf 2023669) (lf 666607514460258312) (lf 2023669) (lf 2023669))) (node (node (lf 46731190542357) (lf 14630469639) (lf 46731190542357) (lf 46731190542357)) (node (lf 101716973625493) (lf 8633977046484216512566) (lf 101716973625493) (lf 101716973625493)) (node (lf 12544308434414017740820) (lf 134700106858516) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3285391) (lf 909801897425715208) (lf 3285391) (lf 3285391))) (node (node (lf 981886983818403986) (lf 8265060162915189489688) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 11732412989545260630046) (lf 8634112159970596012096) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 7181475939) (lf 137999715713060) (lf 7181475939) (lf 7181475939)) (node (lf 3522861) (lf 8781343814799604269076) (lf 3522861) (lf 3522861)))) (node (node (node (lf 2483200005) (lf 3359083) (lf 91265371029542) (lf 2483200005)) (node (lf 11879637157) (lf 136349911810076) (lf 11879637157) (lf 11879637157)) (node (lf 1663051) (lf 16643981396) (lf 1663051) (lf 1663051)) (node (lf 8855504637150434525356) (lf 1103496270666399806) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 385035) (lf 98965106884660) (lf 12348751942) (lf 385035)) (node (lf 35737416605713) (lf 900818887158333492) (lf 35737416605713) (lf 35737416605713)) (node (lf 1071978771065200842) (lf 134702523547656) (lf 1071978771065200842) (lf 1071978771065200842)) (node (lf 2007157) (lf 7453160220494521352200) (lf 2007157) (lf 2007157))) (node (node (lf 810733705035423890) (lf 1053968763756265483) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 135802102669463) (lf 9150593966940080570422) (lf 135802102669463) (lf 135802102669463)) (node (lf 66526963769417) (lf 1130534358286712852) (lf 66526963769417) (lf 66526963769417)) (node (lf 3178765) (lf 666609716570521612) (lf 3178765) (lf 3178765))) (node (node (lf 4228112407) (lf 8412724187497681911832) (lf 4228112407) (lf 4228112407)) (node (lf 12953575609) (lf 1080973869248577608) (lf 12953575609) (lf 12953575609)) (node (lf 1603345245797105732) (lf 1103489671985922086) (lf 1603345245797105732) (lf 1603345245797105732)) (node (lf 3522875) (lf 792714904183635988) (lf 3522875) (lf 3522875)))) (node (node (node (lf 319495) (lf 3473779) (lf 936839987327451174) (lf 319495)) (node (lf 1515697) (lf 8855301941074556616748) (lf 1515697) (lf 1515697)) (node (lf 129207314800843) (lf 125359358771296) (lf 129207314800843) (lf 129207314800843)) (node (lf 8855513644349823500462) (lf 138002265882694) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 5435957261) (lf 981886982408585274) (lf 999903577189695550) (lf 5435957261)) (node (lf 12953460909) (lf 1035926877187506228) (lf 12953460909) (lf 12953460909)) (node (lf 132505178595529) (lf 1103512759717183496) (lf 132505178595529) (lf 132505178595529)) (node (lf 2023607) (lf 792708304429465608) (lf 2023607) (lf 2023607))) (node (node (lf 1253401) (lf 8486204919017992585240) (lf 1253401) (lf 1253401)) (node (lf 136902151184567) (lf 9150485882748046737466) (lf 136902151184567) (lf 136902151184567)) (node (lf 120410684874907) (lf 1130534358420930582) (lf 120410684874907) (lf 120410684874907)) (node (lf 3211543) (lf 909804095509184524) (lf 3211543) (lf 3211543))) (node (node (lf 123158188490896) (lf 7527046286976412385308) (lf 123158188490896) (lf 123158188490896)) (node (lf 15235326147) (lf 9150666034429723279432) (lf 15235326147) (lf 15235326147)) (node (lf 16040911075) (lf 104461456883754) (lf 16040911075) (lf 16040911075)) (node (lf 3227975) (lf 738672806958759958) (lf 3227975) (lf 3227975)))) (node (node (node (lf 13490135177) (lf 3506557) (lf 5906153514) (lf 13490135177)) (node (lf 1351106279510458404) (lf 8412697176895033917484) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 114912724082885) (lf 131956697071716) (lf 114912724082885) (lf 114912724082885)) (node (lf 132507191877809) (lf 134704133767248) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1812127763) (lf 13422362635) (lf 122052099637318) (lf 1812127763)) (node (lf 12282405043) (lf 125356405981236) (lf 12282405043) (lf 12282405043)) (node (lf 8855446076609772716176) (lf 1130507969470382092) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 2007277) (lf 101164197281800) (lf 2007277) (lf 2007277))) (node (node (lf 32437673631771) (lf 9150395792063801491480) (lf 32437673631771) (lf 32437673631771)) (node (lf 34638576050203) (lf 8855491099955487916090) (lf 34638576050203) (lf 34638576050203)) (node (lf 14967070927) (lf 137999044771866) (lf 14967070927) (lf 14967070927)) (node (lf 3227941) (lf 909804095509413900) (lf 3227941) (lf 3227941))) (node (node (lf 10773132750418740527108) (lf 100066027552796) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 125907840344261) (lf 8855464088253328293964) (lf 125907840344261) (lf 125907840344261)) (node (lf 16175112393) (lf 134701986136112) (lf 16175112393) (lf 16175112393)) (node (lf 3342673) (lf 999881586957139990) (lf 3342673) (lf 3342673)))))) (node (node (node (node (node (lf 548869) (lf 3490133) (lf 828753601236353050) (lf 548869)) (node (lf 15369281699) (lf 900805693018800156) (lf 15369281699) (lf 15369281699)) (node (lf 8412634141899923931268) (lf 126457528238156) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 2040049) (lf 134701986283568) (lf 2040049) (lf 2040049))) (node (node (lf 614411) (lf 702645113813434392) (lf 1071957878195994672) (lf 614411)) (node (lf 130304007577741) (lf 8634085127377715462188) (lf 130304007577741) (lf 130304007577741)) (node (lf 130305886871693) (lf 9150666050922397696102) (lf 130305886871693) (lf 130305886871693)) (node (lf 16174948529) (lf 138004682096728) (lf 16174948529) (lf 16174948529))) (node (node (lf 10403111059) (lf 123151745449995) (lf 10403111059) (lf 10403111059)) (node (lf 12282388643) (lf 9150666023434607001652) (lf 12282388643) (lf 12282388643)) (node (lf 6107586579) (lf 909804098395127820) (lf 6107586579) (lf 6107586579)) (node (lf 17248952545) (lf 855758701897170952) (lf 17248952545) (lf 17248952545))) (node (node (lf 85232590831888008332066826) (lf 9150422813661565763608) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 105015911276699) (lf 109964048269376) (lf 105015911276699) (lf 105015911276699)) (node (lf 193520556818520) (lf 134701180600356) (lf 193520556818520) (lf 193520556818520)) (node (lf 3260711) (lf 7674755338759085572108) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1597587) (lf 3490145) (lf 101166076330020) (lf 1597587)) (node (lf 10847144907794593103878) (lf 119857237147676) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 48933166964745) (lf 1080989262411497556) (lf 48933166964745) (lf 48933166964745)) (node (lf 1126030764498763978) (lf 16443179096) (lf 1126030764498763978) (lf 1126030764498763978))) (node (node (lf 774704907479523460) (lf 10470088732) (lf 909831590682116158) (lf 774704907479523460)) (node (lf 7449468967) (lf 819754093865517108) (lf 7449468967) (lf 7449468967)) (node (lf 6375989323) (lf 1103464381204840456) (lf 6375989323) (lf 6375989323)) (node (lf 2056439) (lf 7674512142180183867400) (lf 2056439) (lf 2056439))) (node (node (lf 83418980732527781374738436) (lf 1035951068658057312) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1098979476296204436) (lf 112162400469046) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 14899888278) (lf 138001058529300) (lf 14899888278) (lf 14899888278)) (node (lf 3416479) (lf 5682263784414951669772) (lf 3416479) (lf 3416479))) (node (node (lf 156132597514252) (lf 981868287690965016) (lf 156132597514252) (lf 156132597514252)) (node (lf 864796144299327662) (lf 9150666030031676768320) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 15504023779) (lf 1130525563267301412) (lf 15504023779) (lf 15504023779)) (node (lf 3326257) (lf 738671707447132180) (lf 3326257) (lf 3326257)))) (node (node (node (lf 11074084997) (lf 3211631) (lf 101166210400294) (lf 11074084997)) (node (lf 11879637129) (lf 9150395803058917769260) (lf 11879637129) (lf 11879637129)) (node (lf 99739700883462732043010058) (lf 8634112174264247173210) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 110620845065368920025317422) (lf 1103512763341062206) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 81605370723245044590002182) (lf 12080021511) (lf 114361558040656) (lf 81605370723245044590002182)) (node (lf 11216124835161333678124) (lf 9150485879449511854132) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 62128917192781) (lf 1130511267736879112) (lf 62128917192781) (lf 62128917192781)) (node (lf 2040053) (lf 693629114103578632) (lf 2040053) (lf 2040053))) (node (node (lf 30238650343447) (lf 15704342539) (lf 30238650343447) (lf 30238650343447)) (node (lf 9076653869361651925158) (lf 125356540198966) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12691900403601361141784) (lf 1130500273559961622) (lf 12691900403601361141784) (lf 12691900403601361141784)) (node (lf 3326221) (lf 693631311247785996) (lf 3326221) (lf 3326221))) (node (node (lf 15100780697) (lf 123155503644696) (lf 15100780697) (lf 15100780697)) (node (lf 17248559289) (lf 8634085142770878251080) (lf 17248559289) (lf 17248559289)) (node (lf 15906676933) (lf 1103496269055787046) (lf 15906676933) (lf 15906676933)) (node (lf 3375425) (lf 101165002588180) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1122313) (lf 3449251) (lf 101166881308714) (lf 1122313)) (node (lf 58826892337187) (lf 8633977040986658373676) (lf 58826892337187) (lf 58826892337187)) (node (lf 1053962173398221003) (lf 128657893703776) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 62129856716849) (lf 134705073340486) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1187981) (lf 1053947873035026443) (lf 1071961172301512766) (lf 1187981)) (node (lf 132503030833297) (lf 8486484157588052852788) (lf 132503030833297) (lf 132503030833297)) (node (lf 132506252353741) (lf 1130488178260787212) (lf 132506252353741) (lf 132506252353741)) (node (lf 206716307144792) (lf 1071931485487185928) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 10268893333) (lf 7379472332187444281368) (lf 10268893333) (lf 10268893333)) (node (lf 106115288703129) (lf 1116994970223018042) (lf 106115288703129) (lf 106115288703129)) (node (lf 1826911) (lf 1130500273828397082) (lf 1826911) (lf 1826911)) (node (lf 3162395) (lf 792710506137124876) (lf 3162395) (lf 3162395))) (node (node (lf 2886000675) (lf 9150359765465805717532) (lf 2886000675) (lf 2886000675)) (node (lf 55530505150531) (lf 1053954470104957004) (lf 55530505150531) (lf 55530505150531)) (node (lf 135805726941351) (lf 16844898346) (lf 135805726941351) (lf 135805726941351)) (node (lf 3162443) (lf 82469278007318) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 286739) (lf 3342681) (lf 101165405093914) (lf 286739)) (node (lf 11611185285) (lf 109961632350236) (lf 11611185285) (lf 11611185285)) (node (lf 56630151028807) (lf 9150666036628746534988) (lf 56630151028807) (lf 56630151028807)) (node (lf 1925227) (lf 1130534360165761072) (lf 1925227) (lf 1925227))) (node (node (lf 80999653353768227677749252) (lf 83571944095768) (lf 855780692129726512) (lf 80999653353768227677749252)) (node (lf 129754184654988) (lf 9150611975841031946284) (lf 129754184654988) (lf 129754184654988)) (node (lf 130305886822541) (lf 131957099724906) (lf 130305886822541) (lf 130305886822541)) (node (lf 974947) (lf 630578717441228808) (lf 974947) (lf 974947))) (node (node (lf 14161240211) (lf 131950455947348) (lf 14161240211) (lf 14161240211)) (node (lf 1482805) (lf 8633913996089433210934) (lf 1482805) (lf 1482805)) (node (lf 14698569923) (lf 134699570364428) (lf 14698569923) (lf 14698569923)) (node (lf 3162371) (lf 882780299661443080) (lf 3162371) (lf 3162371))) (node (node (lf 102814874558611) (lf 7527172385566955733016) (lf 102814874558611) (lf 102814874558611)) (node (lf 1126004372998078618) (lf 12885590080) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 141302345490641) (lf 134702523777060) (lf 141302345490641) (lf 141302345490641)) (node (lf 3195179) (lf 6124994653782087483412) (lf 3195179) (lf 3195179)))) (node (node (node (lf 872488965) (lf 3391845) (lf 8781505953182282924068) (lf 872488965)) (node (lf 11745419427) (lf 125354795368476) (lf 11745419427) (lf 11745419427)) (node (lf 48933703852041) (lf 1080990361923141716) (lf 48933703852041) (lf 48933703852041)) (node (lf 15906726061) (lf 134706147819630) (lf 15906726061) (lf 15906726061))) (node (node (lf 918828892453707908) (lf 94563637493771) (lf 107764488126532) (lf 918828892453707908)) (node (lf 16040468655) (lf 100067638165556) (lf 16040468655) (lf 16040468655)) (node (lf 7449862223) (lf 1103472077786349576) (lf 7449862223) (lf 7449862223)) (node (lf 2056419) (lf 6124994647185017716744) (lf 2056419) (lf 2056419))) (node (node (lf 99516339626131) (lf 15033171979) (lf 99516339626131) (lf 99516339626131)) (node (lf 30239992635415) (lf 1053942375477051446) (lf 30239992635415) (lf 30239992635415)) (node (lf 135254830104726) (lf 134700107087892) (lf 135254830104726) (lf 135254830104726)) (node (lf 3383707) (lf 6493920523659648335884) (lf 3383707) (lf 3383707))) (node (node (lf 10537361549) (lf 1053925882802634776) (lf 10537361549) (lf 10537361549)) (node (lf 105015844192430) (lf 8633995070778330677320) (lf 105015844192430) (lf 105015844192430)) (node (lf 15772475619) (lf 137999849701414) (lf 15772475619) (lf 15772475619)) (node (lf 3424565) (lf 747678907909849108) (lf 3424565) (lf 3424565)))) (node (node (node (lf 13221601413) (lf 3408241) (lf 999900283486847014) (lf 13221601413)) (node (lf 1368201) (lf 9150404810258172526636) (lf 1368201) (lf 1368201)) (node (lf 113813212455107) (lf 8855491117547673960538) (lf 113813212455107) (lf 113813212455107)) (node (lf 132507192090831) (lf 1103492972534120516) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 1433735) (lf 100064618512438) (lf 882809985267433534) (lf 1433735)) (node (lf 11216124835161333661712) (lf 8412634130898297126964) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 101553901283135817486237712) (lf 1130514566271811592) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 8121147495) (lf 747672307753074696) (lf 8121147495) (lf 8121147495))) (node (node (lf 10256632915856673923078) (lf 16644104312) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 9076653868811560468630) (lf 131953610063926) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 52232909840411) (lf 1130511268676403222) (lf 52232909840411) (lf 52232909840411)) (node (lf 3260687) (lf 738667310608580620) (lf 3260687) (lf 3260687))) (node (node (lf 12953264273) (lf 8855473066865280729112) (lf 12953264273) (lf 12953264273)) (node (lf 4765294659) (lf 125357748158536) (lf 4765294659) (lf 4765294659)) (node (lf 1892455) (lf 1130525563401519142) (lf 1892455) (lf 1892455)) (node (lf 3522881) (lf 81369766608916) (lf 3522881) (lf 3522881)))) (node (node (node (lf 9740205143286557491204) (lf 3187075) (lf 114361557975082) (lf 9740205143286557491204)) (node (lf 90068884532267570048622602) (lf 9150503889449974857772) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 44535388921925) (lf 8634112179761805312100) (lf 44535388921925) (lf 44535388921925)) (node (lf 202317723467824) (lf 1103496271471706186) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 14026940553) (lf 109960223162440) (lf 936856480538820676) (lf 14026940553)) (node (lf 8855301943827497320592) (lf 8486511179185817124916) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 132505178546321) (lf 134699569987596) (lf 132505178546321) (lf 132505178546321)) (node (lf 2056411) (lf 792708307113869320) (lf 2056411) (lf 2056411))) (node (node (lf 12416393367) (lf 94568200896536) (lf 12416393367) (lf 12416393367)) (node (lf 12953526425) (lf 119859250413626) (lf 12953526425) (lf 12953526425)) (node (lf 12913153249393756454942) (lf 1130511268944838682) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3293467) (lf 936849886958714892) (lf 3293467) (lf 3293467))) (node (node (lf 12013838499) (lf 8043591149838238384156) (lf 12013838499) (lf 12013838499)) (node (lf 55531042054213) (lf 9150566957436944203852) (lf 55531042054213) (lf 55531042054213)) (node (lf 1892581) (lf 138003608223786) (lf 1892581) (lf 1892581)) (node (lf 3375437) (lf 909828289865531414) (lf 3375437) (lf 3375437))))) (node (node (node (node (lf 1106053) (lf 3162463) (lf 747687702794911780) (lf 1106053)) (node (lf 15369281669) (lf 112160655638556) (lf 15369281669) (lf 15369281669)) (node (lf 12027736546106405347334) (lf 1117012562409111636) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 1630363545428901930) (lf 16443179078) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 112709673787525) (lf 1080947482513244184) (lf 96762929397808) (lf 112709673787525)) (node (lf 3288719403) (lf 126455380754476) (lf 3288719403) (lf 3288719403)) (node (lf 1062962225558880396) (lf 16845832309) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 811059) (lf 8781280757807751200776) (lf 811059) (lf 811059))) (node (node (lf 29139004465171) (lf 1106004) (lf 29139004465171) (lf 29139004465171)) (node (lf 1387172460461588500) (lf 900819986669961270) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 48933972254741) (lf 1103464382010146836) (lf 48933972254741) (lf 48933972254741)) (node (lf 3227907) (lf 999873890375745544) (lf 3227907) (lf 3227907))) (node (node (lf 102265051635858) (lf 9150485864056349065240) (lf 102265051635858) (lf 102265051635858)) (node (lf 35738356211743) (lf 8486529200181396406336) (lf 35738356211743) (lf 35738356211743)) (node (lf 140752589668560) (lf 1103489671851704356) (lf 140752589668560) (lf 140752589668560)) (node (lf 3375405) (lf 7453160227091591118868) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1409392645) (lf 3539301) (lf 101166210170918) (lf 1409392645)) (node (lf 15503581351) (lf 9150638988642703196188) (lf 15503581351) (lf 15503581351)) (node (lf 13490495625) (lf 15704342612) (lf 13490495625) (lf 13490495625)) (node (lf 15906676941) (lf 138001460543550) (lf 15906676941) (lf 15906676941))) (node (node (lf 385041) (lf 1080958476085461003) (lf 999906881764573252) (lf 385041)) (node (lf 1071961176731410598) (lf 8633941016587685855284) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 14966972619) (lf 137997836435464) (lf 14966972619) (lf 14966972619)) (node (lf 1859763) (lf 7010438362724686807048) (lf 1859763) (lf 1859763))) (node (node (lf 99516339626117) (lf 1117018060974129252) (lf 99516339626117) (lf 99516339626117)) (node (lf 105015777091751) (lf 8412724203990356328502) (lf 105015777091751) (lf 105015777091751)) (node (lf 66526426865737) (lf 1130517865612050452) (lf 66526426865737) (lf 66526426865737)) (node (lf 3260681) (lf 666609715362562060) (lf 3260681) (lf 3260681))) (node (node (lf 2080595991) (lf 8265123213309972791320) (lf 2080595991) (lf 2080595991)) (node (lf 175926223028272) (lf 1008916274136907848) (lf 175926223028272) (lf 175926223028272)) (node (lf 15772442787) (lf 134702523793446) (lf 15772442787) (lf 15772442787)) (node (lf 3391803) (lf 1071938082556952596) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1105927) (lf 3539313) (lf 8781505954281794551846) (lf 1105927)) (node (lf 1515685) (lf 8633913990591875072044) (lf 1515685) (lf 1515685)) (node (lf 129206375243971) (lf 136354072559706) (lf 129206375243971) (lf 129206375243971)) (node (lf 131407411994799) (lf 138001863344196) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 1187857) (lf 1116992772206690358) (lf 8781532989073698357310) (lf 1187857)) (node (lf 12953460911) (lf 981883680853753908) (lf 12953460911) (lf 12953460911)) (node (lf 123709085573325) (lf 137997836812296) (lf 123709085573325) (lf 123709085573325)) (node (lf 16712130743) (lf 7453232278088559411208) (lf 16712130743) (lf 16712130743))) (node (node (lf 12282175639) (lf 702645110390882328) (lf 12282175639) (lf 12282175639)) (node (lf 136901614297269) (lf 8633941019886220738618) (lf 136901614297269) (lf 136901614297269)) (node (lf 1558295504352788506) (lf 134700241453078) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3195157) (lf 7453232280287582666764) (lf 3195157) (lf 3195157))) (node (node (lf 105563586494608) (lf 131951596797976) (lf 105563586494608) (lf 105563586494608)) (node (lf 5570617411) (lf 126457259802696) (lf 5570617411) (lf 5570617411)) (node (lf 65428391780391) (lf 138000520839210) (lf 65428391780391) (lf 65428391780391)) (node (lf 3342661) (lf 936830092259754004) (lf 3342661) (lf 3342661)))) (node (node (node (lf 13490004101) (lf 3416479) (lf 936853181466918954) (lf 13490004101)) (node (lf 26941055131661) (lf 1053936877918912556) (lf 26941055131661) (lf 26941055131661)) (node (lf 1495239061920104516) (lf 9150639028225121796196) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 16175194321) (lf 1130525565817438282) (lf 16175194321) (lf 16175194321))) (node (node (lf 1204243) (lf 1035937874518523976) (lf 114355115524166) (lf 1204243)) (node (lf 3557187603) (lf 8486529193584326639668) (lf 3557187603) (lf 3557187603)) (node (lf 8855378520966094717072) (lf 134702523580428) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 2056429) (lf 101164197134344) (lf 2056429) (lf 2056429))) (node (node (lf 12416393353) (lf 8412526029114077249560) (lf 12416393353) (lf 12416393353)) (node (lf 9150449853405433594008) (lf 8634112156672061128762) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 15101321435) (lf 1130514567479771162) (lf 15101321435) (lf 15101321435)) (node (lf 3522845) (lf 7674701295563557027852) (lf 3522845) (lf 3522845))) (node (node (lf 55528894275619) (lf 9150395794262824747036) (lf 55528894275619) (lf 55528894275619)) (node (lf 97926681115941660810297348) (lf 123158993305676) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 2040039) (lf 138001058758704) (lf 2040039) (lf 2040039)) (node (lf 3211601) (lf 882787996242837526) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 1204359) (lf 3318163) (lf 792723699068698660) (lf 1204359)) (node (lf 125906229436549) (lf 1053928081825890332) (lf 125906229436549) (lf 125906229436549)) (node (lf 48933166964805) (lf 1117015860944044116) (lf 48933166964805) (lf 48933166964805)) (node (lf 9224444023324234498250) (lf 114361558278224) (lf 9224444023324234498250) (lf 9224444023324234498250))) (node (node (lf 95118293049477) (lf 900805696441352220) (lf 999895880608448560) (lf 95118293049477)) (node (lf 3154468903) (lf 131952938975276) (lf 3154468903) (lf 3154468903)) (node (lf 5436465223) (lf 1103458883646619656) (lf 5436465223) (lf 5436465223)) (node (lf 2056437) (lf 6493920521460625080328) (lf 2056437) (lf 2056437))) (node (node (lf 29138736029701) (lf 14630838362) (lf 29138736029701) (lf 29138736029701)) (node (lf 1098979476296319140) (lf 9150485880549023481910) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 12544308436063486509076) (lf 137998641741844) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 3293443) (lf 8781559980984648679432) (lf 3293443) (lf 3293443))) (node (node (lf 119859250946194) (lf 8486421091800106762264) (lf 119859250946194) (lf 119859250946194)) (node (lf 106115691405495) (lf 9150620994035402981440) (lf 106115691405495) (lf 106115691405495)) (node (lf 6778806339) (lf 1130514568150859812) (lf 6778806339) (lf 6778806339)) (node (lf 3178801) (lf 6125057704176870785044) (lf 3178801) (lf 3178801)))) (node (node (node (lf 4630683653) (lf 3391851) (lf 828759099599880230) (lf 4630683653)) (node (lf 12416508069) (lf 7527082324569524437036) (lf 12416508069) (lf 12416508069)) (node (lf 58829979623499) (lf 9150593986731289870426) (lf 58829979623499) (lf 58829979623499)) (node (lf 1957999) (lf 1130517868430622782) (lf 1957999) (lf 1957999))) (node (node (lf 253959) (lf 1026919680147488820) (lf 122058139484230) (lf 253959)) (node (lf 62126769446957) (lf 8043681235024925491252) (lf 62126769446957) (lf 62126769446957)) (node (lf 1712209) (lf 138001058430984) (lf 1712209) (lf 1712209)) (node (lf 991349) (lf 7674521149379438624776) (lf 991349) (lf 991349))) (node (node (lf 810731505810817156) (lf 1117019160485757030) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 105015642841239) (lf 123157516910646) (lf 105015642841239) (lf 105015642841239)) (node (lf 53332287234073) (lf 1130488178931875862) (lf 53332287234073) (lf 53332287234073)) (node (lf 3195149) (lf 8191020978444014092300) (lf 3195149) (lf 3195149))) (node (node (lf 6375596055) (lf 8486511163792654336024) (lf 6375596055) (lf 6375596055)) (node (lf 12953575601) (lf 1117002666804412488) (lf 12953575601) (lf 12953575601)) (node (lf 1603345245797105700) (lf 1130511269750145062) (lf 1603345245797105700) (lf 1603345245797105700)) (node (lf 3162431) (lf 8781442893991406600212) (lf 3162431) (lf 3162431)))) (node (node (node (lf 581639) (lf 3252619) (lf 91265371258918) (lf 581639)) (node (lf 1450121) (lf 9150449846254446313516) (lf 1450121) (lf 1450121)) (node (lf 129207314768067) (lf 8634112177562782056544) (lf 129207314768067) (lf 129207314768067)) (node (lf 1080995317913600174) (lf 134704133701702) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 3288473609) (lf 12483354682) (lf 1071961172301365310) (lf 3288473609)) (node (lf 11879686289) (lf 1053941275965423668) (lf 11879686289) (lf 11879686289)) (node (lf 132506252353743) (lf 1130534357481406472) (lf 132506252353743) (lf 132506252353743)) (node (lf 2039929) (lf 74771488653320) (lf 2039929) (lf 2039929))) (node (node (lf 13745439023113) (lf 8633778871607937433624) (lf 13745439023113) (lf 13745439023113)) (node (lf 12416639129) (lf 109963645616186) (lf 12416639129) (lf 12416639129)) (node (lf 1126021967331868874) (lf 1103472078994309146) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3227927) (lf 76971719868428) (lf 3227927) (lf 3227927))) (node (node (lf 123158188458128) (lf 774704903452196892) (lf 123158188458128) (lf 123158188458128)) (node (lf 14161633475) (lf 131954818023496) (lf 14161633475) (lf 14161633475)) (node (lf 15504007335) (lf 138001460477994) (lf 15504007335) (lf 15504007335)) (node (lf 3260743) (lf 738672808166719510) (lf 3260743) (lf 3260743)))) (node (node (node (lf 7379382255801213173892) (lf 3539325) (lf 130849266401322) (lf 7379382255801213173892)) (node (lf 1351106279510458380) (lf 8486484153190006341676) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 130306155323595) (lf 136354743648356) (lf 130306155323595) (lf 130306155323595)) (node (lf 16175177937) (lf 138002668650576) (lf 16175177937) (lf 16175177937))) (node (node (lf 10134659219) (lf 1053954470104891403) (lf 130849266401350) (lf 10134659219)) (node (lf 12550840499) (lf 9150620987438333214772) (lf 12550840499) (lf 12550840499)) (node (lf 1728595) (lf 1103489670241091596) (lf 1728595) (lf 1728595)) (node (lf 140754267570412) (lf 999900281473581064) (lf 140754267570412) (lf 140754267570412))) (node (node (lf 50029725442067) (lf 98966247473176) (lf 50029725442067) (lf 50029725442067)) (node (lf 32439015923739) (lf 9150639005135377612858) (lf 32439015923739) (lf 32439015923739)) (node (lf 123160269373646) (lf 1130525562596212762) (lf 123160269373646) (lf 123160269373646)) (node (lf 3309861) (lf 936825693676290060) (lf 3309861) (lf 3309861))) (node (node (lf 10773348923200854310916) (lf 9150422815860589019164) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 112713432342661) (lf 9150611993433217990732) (lf 112713432342661) (lf 112713432342661)) (node (lf 1974501) (lf 138000521019440) (lf 1974501) (lf 1974501)) (node (lf 3375445) (lf 909809594007109654) (lf 3375445) (lf 3375445)))))))
set_option maxRecDepth 524288 in
private def p38639 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xec419b834101ce03549069213022248446ed8d4b1bee35ac15181b70106126c35886af00b6472407180df1c4632fc02184b10156459c24583e2a42b485490b82751ace06dc6a352179aca06dc6a252159a8206dc6b052119bee48446c8521383664702908c2751bb5483e437875aa3cf016c8f3520b80d2031c8e1d1c30e6148261268dda8edb212c3b6520785621bc411883ae9b33366465884211b3946e637883bb066e0ea205dc0bb23de383a05dd1b901761bdc901c2b9051947f614c805d0de2031c8e4874d07621c641d48785065208928efc9e107620ca41d451d9a3b21e028dcd1df02ba480c9068d8124160ca49038cdf00b202ec1428e0f1be60a5c8fe87110eb61e044f08dd3068235748dc81b7029147f68ef815d2416480c05d82851c1e481c66f80df00b237cc14b82730de21acc35387310f3e01a490482c500620ec469e83ab02ea0ac41a551dfa4160ca490180bb050a383c9038cdf01be01646f9829723fa1bc48ef83ab03ae0ac40d98dd31a7a278401887810e221cc40348e3102be0ce46ae520d835e47aa905c6f123be0ea2904c05902ba059c03480311a79481e12a8e30a40b21bc3c05203817647bc8ff520190e21da28ffc6f7051d47f605d86f70de2032c1d582e323f7039c14751f990de1f628fbc0c70e9a1c648fac7dd082147ce3b491f190e21d2a8f7c6f123db0ab41df83aa817702ec71851eb8de21bbc0cd51bd8d661a9c0318065069646f205dc0bb23d31bc41de83aaa3cf03f438ec0c70e9a1c643af814a81771bc405d871ca3c703fc0ad40bb819637cc05d82ad1c1e09d46d582771a2a013405382b11ba60ca419c8d5d035e06cc8f151e58ec2212c3c351e39b0203f40db805d1a7a095466f815f0062037c8f0c14900d21d6c8ecc86f0e6146ce438875681771bc48ef83a92366477c05d91d91be5477e1de8e30a3b347646ae51dd8902119a8ecd1d9237303dc07e91b8a3b744cc74151d980b61bc41d483ab06520a5415881511ba6475e3b181e7044a47563908788a3a71674309872f8e5e20f241fc877107d47463c480c70e421d428e7c6f10dde472a05dc0bb1b0206dc6ae8e31239b1bc419c871d877a0ea205dc0bb016a1bc4377819b035a06840d78d3d1a2a00dc047873f0e2a1e8406080b50de21c741d583b1077e0b1470740bf818202fc4f0c1e704491c7606080bf0de21bbc06982b1055a47346e98e0f1be63a240f3857f13c20ea419482250f0e1c743b091cf1b02067c07b81070202357469e814d02c23a1a8e7c1b7236635724f0c0c1017602d437783b1239e0b146c0879f0e221e340e6826b030605f44f051cf8de21bbc0e6819aa39b1bc437781bf037635746c091cb820e067a8e4c2c5238f031c8e2c79f238721bc3a451c18096029a8dfc4ab1cd946f637880cf075d46ee06583ae90a719ac395c72b10a546e68da8d80a36f08548bd51b58de21bbc0cf51b3867238c28d8c6b10d4e14aa8d7c6f1235b0ad41d551aba3321612372c51b100e1b94396c72d10d546a60ab834aa34f026c24c51a587ca12628d1c6cf0dc1449643187278e4e21d48925181a3021ed28d0c8630f5b21dc3d6519b8d96466a394c8650e521f2c1d9519f85720eca8cec0f303b9466e17e8320a3231bcc2c4919110e91cbe397887390e61bca1aec6d70d8e1c141ae86eaa3334624411519783e200aa3e3c72f0f8d4656280855486db04cc1b651938e5e1f1c1da436d8d8e0bfc1b683209007200c394887990f21bca8c8c87710451ebe3d783b50e521f2a8c7c31322c31bcc8b087aea31b0ed48c5c7c923131c9c43a86f2a30f1afc371485b90b61a6a408c86710051dc640888810ee11ffe3ff9185910220428c1c81123032204430438b8de20e2a3b9c77305db219c3d742db85da0b6c06a48398ce21bfa1e9c6f310e621e43978729102220e441885530b7a16fc34883d30082176c0f185078a02141c1f980150fa621bc387517f8b0a13f64328867104913ce27980cd09f945f600c8027080907be0f7838ca2f71b2c1b2831ea2f3059c07f8138a2ef1e048bac86f0f3d0e36378838ca2e703342bf47bf90de1efa8b8c0cd03b145be03080ed02e601fa000c0070006000424f84230822052c8b6c7df22d7212c3b0516985fe0c7a8b3c0d10055459636085c322c71bcc418916190ce21e20f8c1ef03e21aea8afc4b708d54576076816d03ad456e25d80d4a2b31aa435a8528a2af1274268515581da05b40ec51538a9644cc89c481790de205a8a8c167229f03fc09d514d819207728a5c591229312cc27d51478dda1bc45c0514581e20bba8a1c4cd22831f6489fc86f0fe914b615786608a4f14b43558526a27b165437f513b8b1e1bfa89ccccf0a9e336a89bc1d703b244d638586fea25b0f6489651338b2244c6259857ea25f0184077843500fd44b623e912b8962118a894c50b0a1a1ae4351820b063d087e37983b310ea21dc3e4420b843e082c015510d90f21ca43d788750e4e218c88651278da2150437251258d7e1bca891c55322431bcc408911f910221ca88ec6bf0dc616fc88dc863105f21dc41751198de61e6442a887aa22f18ec37f5115887e155a889c4db09da0352888c6bf0da21b92887c6bf221b1b943498310a2170afc337510985f20e4c1c05107857e09f2370c6bf0dc1441626284c917e9) (ReplayFast.packedGroup 6 0x5f490380bb06fe174e6b185d91ae50dfe05d926f02fa481c2e9837e8ba31bbc07191331b910dfe6e185d50ba2325430892730aa20dfa93bc7490f1a09b413781e503063614063825901be32d22e9c0bb24de18440be85d70ba61764939855119360dfe88f837f228d447e34d86f3223e216293ac7490f1a031c0c18270a4e71bbc3768c52a4e3458c2df526f82fa02ec9038daf0bb2379a935c0eb24b701340535227810a01740f3924f239b09b43c18c8990e21e3a617d2270f0928ce02e924e82fb481c35786a70bd205f45198bd18dda2de41348c84946728cc0be8085240e496435386af0bd2473c05d923b053a1bdc37a8bd11ac6079c92787810f061c4438a879f0f1e09b43088d77248e1a2c6bd80e30cce32025e8c6f702fa47341468085240e1a9c35785e9017648ec37a86ef17a21a2c644866716f2372473081e7095a096490891fd030631325e8c6f702fa473414681f5042228cc0428c2f240e496435386af0bd202ec91d829d248e49b45e88dc503ce493c3c187150f1e09ac3778c4d04b2060c66780df23f92f4637886ef0dda18445e88b77188e31bc0c0916514620fb40528c02a39b481c35386af0bd22a5a519d23b01761bbc8e68a33094612bc2568e61226639a28e6c6ef0d621a9c07180db24d63432519d1ff02fa481c92c86a70d5e17a48e780bb24760a7437886ef1466032c06683ab152e075413b857f239928ce8ff817d185e481c35386af0bd2473c91d80bb0dee1bd491f868b24b62a5c13b8d0519ce3434333842514664934650526ba26614928e6c08519da339c689926b249d05f69039259017648ec14e817d1b5e379c65b84ad01be47346788c4922a5499e3a4886f0e7947368e6817d196e379c9338425084237ac6f180eb0916497e02780aaa39b05f465b8de723fe499c624c4271bd905f6617920724b21a9c35785e9239e02ec91d829d0dee48646d78d651bce12b48e680ef249a05f412c828d1b12078c11387810e221e7c1608cf114ff036c13d82c88583010c053417d853a1bdc3778259051a36240f182270f0a1c643a68b79146a05f40c080c7058229fa5bcc6f116f528ce37886ef18922de40c08a32a49b018c925816d00fd492e02180450369473605d8de7185e481c35386af0bd248ec37b86f50d1637ac3338bd3084637b2617cc2f239a376a8a9c02f243a01b4113873100261c443ec8412985f473c61791ff0836481c35386af0bd202ec91d829d249a497c8a98277152d454e92c8ced1a0a328492784ad243930be20d92070d4e1abc2f491cf247602ec617921924ce454c908925aa2a7454c923c4b1248d454e14e86ef0dda49b492580df195a333c8a98611188d49b625484ad1cb9492e92c86f10dde1bb49258dc31ae6397492786110f0a2ddc6238719030649a2925d26d249e1e2490e8721199e1f84925526d8de21bbc3768d631b8a18441ea8b77188e104c0c187258fc6031c3928752a43b1e043c487110e421cc43f0921ca4cf481c92c86a70d5e17a48e780bb24760a746d78de7196e12b406f926701d649b406992471bd20f5420987d90fc21c4439087310f1201b40028226a4db473c6b2921900c61bc41d780d5065212cc1158def24d71e140dd871924d31d3406352678dee1bd43459261a4220a7437886ef243235946f38deb196e12b43338c4916f2060c92bc0c70e921d3438887190e621f7490ed21d00d930be90386a70d5e17a48e780bb24761bdc37a925724be10e43459261185d499642f87dca4c715fc2924c2f80fa273c130860b190e30bc29d8e28a4c3199c6f5525f883610e492d525d8f12207c3f0525ba4b21a9c35785e90dee1bd4345925499031bc43768c8116f209a4164525980ba017c6e15255810a0a7437886ef0dda49542518667190231245bc826905921e7c38887490f02031c92781831ac549566e48e61249e12b492a52578836481c05d923b053a02cc05c80e3247a494c21c8dc91cc2493c92ac7890e421f8420b52538dde49468998deaa49b02cc14e924d249e47346dc524f83ce089a926c0b901661e2439087e1249a473470c524d8836105a925c3d50825492621c807ea48f1bbc37691dca48b0f5420c524380ba27846eb5241839a15fa91dd23b0de20ea41de8df6a477481c05d923b1c0a48fe3779133247b1ac43538524a47736cc6eb81e7054e017419482250f121c843f084a300ba38246ff8423246b176420b520781761bc4158920723fe482491d83ab075e0d641a08df7076202d4151808500ca1bbc67c8277058a1e7c3d087110e2a1e3439f9235226603cc91080d523d606b425881a1011e001401b826d0c2234ca91ac6f70dea1a2c54f86671aaa06dc1218d7b1b4647ac0d09234a47702ec90492070562019437891e907560ebc1a08df719f20ec4377921b0936128c25780d501e607542bf8e80a437021413b80db243548e607b80fd236a359291bc06900060522165c2cb018d48d606d80392467023c16292318e7e48be43887a0a45b12c406a5225a44a031a915c85f0ebd48a63af922790be1d32912c74f22d60522903c243240d0b2e3a882cb24471c843d25221a43e35fc0df8d3ea43f06dc0dd8d5aa43b001c209521b853a472402d805f1aa1486604180851ac9484607180df19a5481e158806501761bdc37886b30d620a3490383ab075e)) (q (ReplayFast.packedGroup 6 0x481c05d86f10dde1bb491d829d02fa0af41978dc51a8649dc02d8dc3095a1c446d780850e2a0ea419491e901a611ac01391b51ac606dc07e928c8e2b0cbc90382bd1b8a02ec91d817d077a1c466e184ad1a86016c93b829d0de21acc353834b075236fc1d880d324ea36bc90d808519da031c92387491b921c44333879f05990cbe0be80bb24760a7490386f10dde1bb435986a700ba0cbc1a583a91b7e034c38a846b004e0f341ec91b50e3235446a78d45095a176492787890e421f84209841f1ab11c6690c83b100ba0a746ed8e191ad6079c25685d9036e089c90d878519f21c64923874d1c462a0607180c68e2b0cbc15e8e1c865f095c197464791021ed2197c26100ba0af40be80bb24760a7490386f70dea1abc35385e90c8e0cbc6cf8d9d1962212425685d90e2a1a2c6d18667084a2f4c90e86030c16089c1158c71190e07ac199911c8e2b32c46ce805d0dde491c8968ceb1b32454a197c0bb24760af402e829d240e078c1978ccf06fe49b472e80df044e4874322c4271ce90cbe0f180bb247605f415e8647240e0cbc37b86f50dde1bb438a85d90c822a0434584bf0962477c235808104f6009c32291b50ba52a0637b828d1bce09d454f4715a47621240f192070d4e1abc2f4805d01760a7411387810e221cc438a8ccb006601a40b18e64927b0f6424c484981be036c908924719411c5605d84ad0f021c443cf873d24761bbc3768849127a491c258912d1942119c663808104f600ec38a493d817648ec14e86f70dea1a2c6698667190232da424c7810e221cf437786ed0066487421284211092394c8f483d901a611aa424c6ef0dda491c258912d1a02119c040827b0e2b11b4049464780ba0a743778d531a8232a46a881e301be12b42ec8227243a10942108d55225a353a197c2bd02fa02ec91d829d240e1bc435986a717a20ea41a58647065e350c12b8d511a82176413a9226865f481c91d817d057a2f4432380850d4e1acc37883a906960ca405d86ef0dda016c424832f23d2034c2358027150246d46b1432fa40e1a9c05d923b057a1bc45e883a906521acc0be834b0c8e016c042829d03ce27843c187150f1e09b413a827704c2095c6758d9d1962483425680df242a0cba424c085053a37140f389e10f061c543c7826d04ea095c6cf46479a8a37a402d86f107520ca405d829d0dde1bb435786a70bd247f4069846b1b5e379c01384ad0bb246d45ce893d0456485c3c287190e9a212406382c30c8d47f637883aa97a32f441de8dda97a3481c1de80bb247636e435386af0bd20a7470c85d917a2489a8efc6ef0dda119c68284811cc10af692083bd23be49bc94281e70176184402e808724760a7437886ed07520ca44f087830e2a1e3c13682bd1749477e05d92850c2248c4920926f0952021c91d829d065e06dc2eb827504ee095c6b0920d19d5175e0f3805d0de209b43c6878f0e221c543cf878323be0b12197c1e700ba0a7437886ed23fa031c13a874d0e321e1492789e10bae0ca419783a906e20d945828c910d8a0c448d086e2a50b02ec91d817d010e12a4937924124624a1494592872472017414e86f1077a0ea4194928f241a33c413d9288a51f021c90b928d818e1d3438c875f02a14a2e06b80e301be036c6f58cb719e20ef40308177008601fc05584e103bd4a1e9459287242d4a2e8fe81e32513095c6c45287a36a040468f91eb0342017414e86f10dda0ef490683a919e20ca401b808f0e7a1cfc38887150f021e8411582c90c822a6a942d2410dee4a0e12b828ca463490405d817d2476351437b86ed0c22095c6a0828d246149ce3c7922f059149060be8d4b240e05f46df80d30de21a9c359834b075249cc0db81bf0dde35ac9208e2ca4e7481c0be86f10d4e1acc1a583a9076202ec254923b0dde1ac46ed921b19f248346b59273250344cc29452738176376c308926f0952021c91d829d0dee1bd43458e2301c6199c939527f84ea33aa8b7c04522dd49be903926f1b7149ee0188068a4eb1bbc0db81bf1ac6373c920d24123d549be05d9207247636bc30886f70dda095c1468d85246309d454d4dbf8de21acc35391e906960eba1bfcdc50bb239720bec17d239e02ec91d829d240e1bdc37a86ef0dda4864937837f0ba649d46e292591b8612b493b8a810c8249ec3459247096244b467684671b7e09dc01d846d059248c4049527d90e21cfa93dc6f10dde31545c182690306471e8e382c89503481c91d9277017649ec540527781c6036c6e4924719d92a0605d92070dda1bbc6e184ad24b248ec14e86f70dea49f4164879f0e2249dc5408c4f23fe491c345527d84ea361412b8db8a4f71bb43338dc9248e47fc6768277153549d605d9207239e05f41bf85d324de486493a527984ea367c12b8e1ca4eb02ec2ec81e700ba48ec14e86f11cba49d4322826d0f1a1e3c38887150f3e1e0c4f0832907520ec416382c50cce036c73092471a09191605d85d924761bc437786450c8249ec92391ff1a0a2a1452d80db24f149ee91d86f70dea1bc4377868b1cc231545c180e324f3060c8fe52758176176491d829d0dee1bd4378827504ee36746828259248e1a2c73092110946199c9398269170549ce0f3805d0de21bbc3768c4f16fa49d40c18711018e1e7c3a682cd0e320ec43c283a9192b0ca44f0437fa39e) (q (ReplayFast.packedGroup 6 0x9aa3dbc8770f6d48e63c99231903e1d12909c0e9050a496a4d7d1ef1acd25ee43287ca92bf257c4bd8adf023a27d24afc95f0236048450f495f935e048c4af51cd884235ba38fc81f0e3d1b8e37191c38de6218c43b8874a327031c8e1806aa2eb212c3a74e758cfa197a372c6bf0a0214ec372472d8e5a201a27ec4fd0b0d1ed68c987b490cb219c4324d4d8ea2031a400cd6d239e353234fcd4b0baf473c6b5439590ee2002163c2f5062506760ce869f058e175c1ca4d95897614ba69fc5f50cc52c3e1308cc28baf175c6fc86ef0de2067c0cd920d0202068467e8d2b0102036c01b808f0e7a21bc3c68cfd010237e46ef829704da079c0f28dbb1b2a08fc70945d7a39e1bd437b8b0f1a7e484c2eb83cb241a095c1494d3f8d661a9c37b834f069208fc1469212961f1acc35386f7242632641a7923906910e561638d6d072a2c3c64cc3b11932451a587c19d058e35b41ca92130d3e359c14d86f50dee175c1e58d6524322c3c1468d6304aa079c656826d01be2d5e3c691750589175e37686f10bad0e561ca869f1ace0b1c6b6829b033a0ca411a8b571ac52df63338b7c96af01746b2921903ce47344f043958d3e067458783951ac52c3e37b9213051a08fc6b545d799322d5a1cac69f058e1bd4111839507961a7c0ce86f70dda4a0c54d4395a28e0b1c2eb80631ac61a7c6b38d6d033a1acc3538c99068e0d7c1ca80d701be038c0eb81df195a35ec889924c872b3264194805d05361bb469f8395161e1e243c0881f10de1d443cf82c90cca39d44a380c69ceb1bb424d80d50cbe03cc6c084a31af52c3e02e8b0e9a7f017416287a310be1e14587c9e11ac9175e6b18d6d0d661a9c37686f11a7e0d3c1988c99161d0b1e34f819d2462359c1638d6305321cd48ff817d242a39d48de80e701aa12e425a8d771af6021c07185d71ac948e611f828ca463485435986a7239e49048f4834b058e37da34fc19d0d3d35861dd8d6a8d3f1a7c90a86ed0de22a6c16e83aa8d3f451c35986a70d3e35b490982dd193209746b052138dda2a6a64cc6ed19320e4c5d24c998dda2d2a34fc25d0d3d1f1e1d987c70f691a7e8e786ed0d3e0b7454d469f8dda2e9435986a70692451c3768e1307262d2a0cec19d228d0dee273868a833b1acc353819d06f61a7c8e7924123fa0d2c12492131bae09e41218d8c8f570bd4188c6c506211a7e6b5837b833a48548f4419d833a0dec91c8d6c833b0dec34f87b511021eac19482f924b249046ef819d1b76384c11f82451b2a09d46fc419d865249046ef819d04f2483467e419d9c2632646ca831104aa09446618df9033a33f413b8dde833b037c90d91cf1a9a067469580f902be1c443ab9230a4831bc4920525986520dec3788d6d248348541d7437b86f649046b291cf1a8a0cc49048daea4830dec1c892408d3f1a7c1c8837b070a0be4920cd652473473c91c523b8cce323a6b0c249068d0dee1bd8d6104ae35aa6b0cd6104ea359c12e8d6a86f70dec1c886ed24820e4c5d2923b24b20f14906871919ea09e46c65259a41a33e413c8d90a4771bd491d81f50dde1bb4378837106ca0dbc6488b0513a61afc0cd8311039a1ecc63387d110da449a920d1cf072248e291dc2530795443688686f2a4731acc35386ed16960d24126834ea42f166c88e469f8d3e1acc376838305f20bd45a58b0506a60c848a986f11ada485490b83aaa4631bbc378819d1a5604940d0819a833b1bbc378819ca4371bbc378802f006233f4695819d820206c40ce52178dda35ac1ac83651559485615a82ad02f9484e9068cf4a3fb473c35986a70de20ae40be82b523d20ebc1a5920d04861c6289cc0e72425366637682b5096a356633b865e8eaf1d5c43887328ff735943088d768fdb44e4656473585721bc40be82b5075e356416382b902fa0ad48de86b30d4e1bc4194834b07560ec48e792190f4a496439a80d70172036c07187fb1b1212e425a84bb242237246868d7b1d0239c473089e1008602ac1ea854f0f1211b440f87ed088d36263768d9c8ff7369c6f547a5852e0a646d74735a4b2473c16287a310be1e1439a87a513c236e23d2d2591b5e08940f182591b111cd616287a310be1e1439a925924321bb43d2822b13c208942e78cb71bce001432d806d0cee10946f547a5858a1e9440f87fb24b21bb46b18dc3196a3664332865f093612ec8e481bb1b9d36666cc8dc901e6369e25a80d49b331bbc24f8425238e134c0dd85811b9e350625d857e858f0ae40be82b50dda1bc48d783b1075e0ca411c83410cb6198c33286770976090c1279211058e0b3c3d1885f0e2e1d7c6cc82971a81366602d8def247206fc0a84d4180b60ad43768663097612e40428d99244206fc8da8e6919b6369c73b80f703ca00cc1ea8014858f48446a28297058e35546a887a31a8232a4212805f10be00cc39a806ca3e303941605153820246d26accd591ceb0ad48f44d9d8cc617d432f4d4f80c6353a6ccc6ed0cb6198c332849b0595356615c817c9a9f0ce40ad4d4384da340606391f10f1d33ae437878c8e331c6493f8cf0998f0ec41664c818dde1bb423391df08da00bc0484c2f985e27825e9c85f0f092f466a28d1f196e2e760af81488e43037c06d8ca08e3309ec13b8d888e2b217c39a471180ba49ea197c6111b890af602d928c82fb) (ReplayFast.packedGroup 6 0x10ac03687310e6621bc43887810f1a1f54113827107ea168c1e94e578dde39b425193289ca7320491e8445096e312437684ad093e395c99086ef0dda12dc23583d9079a009c01191330542020c02c8dc91ca6079c01a842100da1cc4437870f0f0200544f080fb01fa0ca469b8d5502b605ac7114e578dde476c91e4c818dde48f422284b70afe1604376846b07b20f34233846d18920a840dc808300b2031c3a4874d10de217c39e87f50fba395c72680351902370c9698dff25ae477c13b8092a5af10ac26652d38dde1bb423583d90046119c37b82ab25b64c1406a4c81888a1bbc376923d096e11ac1ec857f08ce11b41e68c490542020c0dc8059018e1d2443787f50e9a217c3ee8e571c9a00d43a588710e261cf42c081e7002a05fc6408e65085e133272bc05908222d8e21384211cad111691e844516c6397491e844516c61274964c6ef26512d8e37784a5093e4cb2222cc49088a2d8c9648e5c96c7111491e8c9d1cda4a1c5b18e5ca50f1bb49904b638dde48f464e857f0b023124150808303720164063874b10e21e3c3a4886f0fea0df437686f11b86079c138843f1cda48d432c866522ae39842738b62a46b016496951238372020c91a4c9d897639b2222cc490542020c0dc8059018e1d3442f87dd247a159c22292c9193a191420883d7224549e602c8e7f800e01b2222d23d0dda39fc2228e7b09764c82222cc490542020c0dc8059018e1d3442f87dd0e9621c43c78769088a4cac159931c9cff4a1c62482a1010606e402c80c70e9621c43c7837d1cfe371470081e724f209aa73fcc490542020c0dc8059018e1d3442f87dd0e9621c43c78769072248f4376844525ae4c6474382b70822106421385cf0cb219dc73f532b98920a8404181b900b2031c3a6885f0fba1d2c438878f0ed248f422292d71d0d4a1e91e86ed265639ec25d9286a6573124150808303720164063874d10be1f743a588710f1e1da491e844525ae3a1c157931da64a1042743c0590dda4c642088419084e173c3318e86a63312cc25d8e82a5af01649954c49837248f40419319189249463778de7093e4942624c6ef096e15fc2c086ed08d60f641e6846708da01646f38de3189210843ec87dd10de217c3fa874d099a031c6f5829525ae4a5a98cd23d0dde4c6498e84a309524cb68998e70a63b4c64154931ca65710942084c4980b23122994d1331cc14c9e07880d4a63348f498c8df2a64b109c74353198dda12ec98c9321856648da98cd319263e4c8498e532386624782990cde7094a37a298fc29b054a36ca98ec1b901060164063874d10be1f746f3931b80b237a41ea8c499892104298cc4bb259f1bb4943523581fa396619882bc9c5b3a2471682a3095a020c02c81e70bb24742689ce59010606e41be8d129cb3036407092ce9a273a2415186ed0dde39a42568059018e1d24437873d1cb2382c5c18e81248e12c49878d1297071bd437b86f1097e199c3458b829cb339647448e69095a0a8c02c80c70e9a217c3ee82491d1239a42568059246a373a72cc6ef1cd210842128e59225a3a0298bc5e9262b17645bb4e2d9b9e38b4903530f84ee4c3a989c6670c924c4602c86ef0dda10949708641099e11b420883cd08d14c3e96092fea61b38dc1d583bb1c314c2e37893019b764c041d5530986520eba96dc6ef0dda4b6a983c3d9260b03a424c52db896203d496d846aa6070ebc1a0852ea6030eec6dc4e498176392297fc02f0125495e2ec9256a5fb01644f052fb8e2a1e4296bc4b90dde1bb4235802325ae197a97cc2cd22ee278297ac49d00b20f5497a52f780b24bd62128412a5e727843c0921d25e321bc2e7879f25ba196a977c27324bd4bb62e792eb8cee1962974c0df01b233d2973c7f5099d4b9616d83bb23794b8e07980d4a5af1bbc37692d708cd4b8602c8425082d4b7e0088410a5bb199416652db804603526acc4b50dda356296cc2750e694b5e27580d4a5ab039c06a52d38b9e4742968c6ed0cbe37fc33e8e60a59f344c9238e80a59b34549238e82a5970df40c652c986fa1bb4378861117014b1e42f8716a58b4a5c6ef82a31c914b0e063874910de1cc403652c188da119a95fc15f02954af60ce87fb1b014aee308844ca52f0a8494b52b98ace4a72716d1b91c594ade38a87f8888b0a841be8011002606342228270a4af016492b52b58e4a105a8e6c3cd07b24734208526da4da39b42528e7aa5671d2406352b1a5320a6c6ef52af818e47168e282cca55b12ac71b52aba5560a9c1548dbaa557374c1528e48a553176492751d1a3a2089a942c6ed25094a9e1159177059948c69188788a54b079c1be827304d54a5637786f1252a0e4c5b752a38dde2e4294fc059253d4a8638a87a280e30164038529f806601a294ec6a70d6214ba94dc05924154a6615082971bf14a5e1548df2a46f178c33151e180b248dc40f8789044a003c00291e0a46f016439c8763246d46fe25791bea52b1bbc59a52939bf20cc46a352918de20ab41d7528fa4561daa946c81f0f254a2e6c0837d1be54a2607f8d4e8fc71f143f15287855e4a1633c865ea4cf499c06352838e96031a8f9c37d018e47cc0c2527f9bae0df46fc527b92f60ee293ac05901b249d293bc15f1a4d49d6047806b24df1c543a0525b86fa09aa92cc6f1249b0ab41d55241810a)))) (q (q (ReplayFast.packedGroup 6 0x12ec98c8b5b24f23722732c1830ae919e62ec8c4c889739942258dbb0cf2060c92b92cf1c9238dc98bc6ef0d5e1a9c93cc5d90bd2313292bc183010612ec25b8e371c9238ec2ec83d525ea4c148edc7db228321c43f4444b8896399624d849f09464b3c736444b8cf2112c96792ab0dde4b3c04181b900b2031c3a6885f0fba45043a588710fd21d2443787f50e6215fc2c086ed1cda399421784cd08da476c2338e5ca3b7060c04192792576379a8a0c059084a0dfa225c1b90cf2020c02c84bb096e4aac063874d10be1f742258dc323b63712225c08303720164063874b10e21fa43c784b70306495c2128c9d1cba450422586111bcd495e04181b900b2031c3a588710fd21e3c3a4886f0e6212ec25b818324ae39748a09279088d495e04181b900b2031c3a6885f0fba1d2c43887690306495c1be92dfa5be063292bc0830372495c6f9530d894239a2985c37d16dd4c2602c80c70e9221bc398806d000a4742980c2e701a919e633c93011c6d4c1695d8ddea60319e495352b5809e02a2953c183254b1bbc378925396de0df46f35141854a0334041846d08de11c47268d05009e379c95280aa8cf3020c02c849f084a19e496792ab24a639140dd9140a4a719e496792ab084a127c041805903724506063874d10be1f741bfc411082e0f341ea914706fe39ea33cc425093e020c02c91411c8a36ec0dd86791c924aac2ec92b48cf3034c24f808300b21bb425c8e3b24a64bd42e786790cb5494e3ee885f0e9a031c14f8ddea283127c25f808300b206e48a092ab097a031c3a6885f0fba1d2c43887690e9221bc3fa873103720334212849f0306020c02c86ef0dda10441e68007002211a4035818708da05740d084cd0b0207628a0c4b90372109424f808300b22e0c0638c8185420a946d74b8380b21d2c3a6887110be1da43ee841107a706e40c1808300220f540c6837d1bd1060e91e83d30306037c070846123de3202222c6ef2265060e2228b83250e45049038182a28347bc0c14b839706060c8f7817c8307060c1e98e369707060c22292cf170637fc73fc2991b852e0e1e98445259e060c71b8b7780b21bb437882b507560ebc32f866307620ca433285cf1bfe4a9c6e1418383062ddc1e9923d170605f4230c6ef08c1395e37682950cbe19dc6e482991c092e0e0c184451705362606387490e9a21bc42f87310fba39fc2084b8387a648f43778d89056a11868998e3e83072ddc377923d088a15fc2c083d30106016424f842508c2395c72492071bbe37e4151866709a61ff43e28753018e060c5c14e5785664502230c425093e2ddc377923d088a15fc2c083d3010601649668e491936395c0c180c724a6118272bc6a70d5e17a472b52cd884a127c02c9141052a0ad46ef8dbb03ce498420883cd07aa451c71d52618dda1f643f0886f103e1fd43c484d3044e19942e7865896ef09245bb525586820eba91dc6a70de21ac46ef83af068214aa8a0c49f0dda197c33186650b9e45025bbc3d3247a2ddc8dec6ef226647bc71f4b79895a01645bc83cd07aa451c1bf8645082d451e37786ed08d537368de80d496f312b402c84110832109c2ec8dcc96ef0f4c22292cf1c922ddc2ec91ef1b752dde02c8445247a1bbc2bf858107a64b3c7248425228e118425686a70d5e17a40418b7716f1450620b914109a5118625686ef0dda1d243a6886f10be1fd43ee84cd0822105c23683cd08c20dfa8a3c42507a611149678e49095a1bbc91e857f0b02020c02c83d508221f643ee886f10be1fd43a684cd087e451c5bbc183018e0a54153930a888b0f4c91e84bb088a38dc0be80d30de20f4c986844587a648f425d84b3088a38fc0be80d30de20f4c91e84b3088a38fc1d583bb1c4511161e9923d0976392425b84b30dea1bdc376844516ee1a2c92a92071c7637e4308923aa4ab48f425d84b30dea1bdc5bb868b07a6392422282a3084a12dc24d808302f6016435786a70dda1bc42f492550c22494c06381831701495602c8e0106fe4952929c74d10be1f748edc42500b2476a5bbc24916ed477e063874d10be1f7421291db87aa10425bbc3d3247a111425b80d30de2476c5bb8e3b07560eec70e4b77a47a12ec35386af0bd20f4c72480d30dda1bc43088b770bb24c028edc3d3247a12ec7248445054612dc24d80d3010601643788183018e1d3442f87dd0f0a4c2c0f385d925ea08b49848e3a888b48f425d83d3088a476c9038ddea3b748f425d84b30dea1bdc222868b084a0f4c724817b0d5e1a9c2f48c489caf2de42ec8b831b65326e14e82a71b65312602c80671bae36bc2ec9260888b0f4c8f78dde87a748f437783d301c211149944b5b89663982222d23d07a603640708c9b01be3204929837d01ae019c37786af0d4e1bb43788c491ca64b3c22292cd0bd2491c2338dc9090a17645b1843b16b5394e03282ab01a9312691e84b71891326e37791331a19111637792cf226639c474186110889320637791331c0931261e980e101be48f425984bb263239c47028deb06fa184412484458d5e1a9c37686f1262e37221e9d23d0dee1bc462482a106fa111425b8c811ca60f4c9698dff0f1a477c0448277051e296a3c6c6ed09464c8473643d38dde1bb491e84b708d60f647268c9b079a119c236843d0ace020c6e18e570c7e4ca40f3803500b2) (q (ReplayFast.packedGroup 6 0x1bbc37686f11c6e3974235925107b20df4726842b1705130624f84a31cda1bb424d8de70cb2060c37786f11c6e0df45b584c10bf22d6205dc7a5097e0dfc37a86f70c8a1a2c05d8183185d326e0418059018e1d3442f8785030647241128329252930be7448e6c8f4b0dfc05d8dfe8c8b02ec3788645056a0ebc3d283371c311e961bf8dff0f4a39fc5bb47a58de20ad41d783290106016425d8dc31cd20a640dd80c7185e379a322c0bb1c6e060c37786f12616379c05dc4bf06fe060c37786af0d4e1bd437b87a50d16191490380bb0bd23a2433c8db28c8b12fc1bf86f50dee1e943458183238e19140dc8e891c9119163d292c503060dfc8e38645084a020c02c86ef0dda031c3a4874b10de21c43fa87e9193639246ef8667254e133c9608e3a99371e94962808300b2031c3a588710ed21d24437873103060dfc25f86f50dee1a2c8e3842519360df490f4c9b8dde326a744c667237d1e96322842503061bbc37687a5056a197c33185f317891e9632292870dde1e940dc92790afe160496647a5884a0dfc04180590f4a4a646c44c4f810601641bf9299018e1d3442f87dd0e9621c43b4818324fe4b7a3d2c37f0f4a313c98f82991b75313e3d28645084a31260418059018e1d3442f87850e9621c43b4874910de1e7c39881830dda36bc6ef930900da173c00180050cb20634112866507260b323d2c37f1bad191625f837f03061bbc37a86f70dda1e9432292070d16471c62481b924f239246ef84b70cce38ec3088c4e9893060c1bf87a50c8a481c25f86f50dee1a2c8e392c5084a020c02c86ef018e1d243a5886f10e21cc43b48e89243e0df46248e48a43f060c04180592649471e37786f124fe2dba744c4bf0dea1bdc34586ef1bae326e6f98c498cce3152322c7a501a61bc425d864524f2495490f464589761e9406986a70de21ac498186448f4b109425f837f03061bd437b87a50d16326c62481b91c9246fc3338e891bf146fe3778c549d1301646d98e890bb24872624c37f0f4a05f43d28c49084a0dfc64d8183237e39946dd51bf81060164063874b10e21da43a4886f0e62060c0bd930900da17640018e492516063273ace651bf1326e9558c9b017531261bf817b097e10943d286a70d5e17a437a86f70d1631246f947a581a610941bf80590dda1bc425d87a5018206ec93c8dcf1c160eac1d783b106524bcc6f747a586fe39d48df87a5053e36ca8dfce7501a61bc432283af065212e40418059018e1d3442f8785237e4bf46e251bf810601648ef4e758de2034c32283ab076210941bf80831ce946f603691b98e6221bc3ec84109d13034c37883af0652490c6d94e7580b21bb46eb8daf0532031c98492f10e912e0e3048b588c8b109432284b9019a034c212837f010601643769299018e1d2473a886f0b9e1fd432d8665099e2e0c2368e3b1bf211c423791c719fa4bbc719464589720dfc04180591bae377c14d8b83018d0dfe15c837f0556191424d8e8923724b448df92c91cd146e6744849b055612948dc92db16f249b28dcd2d31ce13a2624d849f093a4b4c72e4645a4a619140dc91ef237a49e2322d1ef0c8a060c6f38e879c6e399637786f1261538b67368b5b896a3982322d25306fe0aac04186f10c8a0e441d791b9065238b45ad80bb1d0e03f491d82a3057938b6322837f05561bc41d7834124a6060c04180591b2a02ec95c8e2d096612dc6f58e7105463992743c64506fe0aac37883af0682494c0c1808300b235546a292db0546354c732c0c7254e45043a54d958d4e1ac46ca4645a4a60dfc15581830106016492b9285258a031c3a5874d10e2217c3f487dd260a39947448d1325a64c6c32283d5254e3a1a732c08300b20dfc1559257250a4b147325257a4a6020c02c92571d024b1406392cb1c7e12cc72252cb8e9621c43f492531d02060c04193211a2612cc25b9319254e39c2740c4bb096a3a0292bd25303064b2c9629256a60b377c71f8e4925b64a9c71d52cb8dde1bc425a92bb9c7e4c2c6f54e898e9a217c3ee874b10e21da41bf8183010601649698411263600449654d138306020c7448def1a264a9c73b5253a4a60dfc1558065264d494e8f79252a54f0f5495d4e2d9c5a37ba929d2531c6e4a9c929c37f24a606e498e5253a4a64b140c1808300b2031c92b874b10e21fa49948e451c9212dc71d83d526094ca692992c501060164063874b10e21da43a4886f0e62495c212818326420df4992c18d000601b2990cdef096e4c6e3a6885f0fba4c6a98ec2451c25495e04180591ccb031c3a7884b103a3992929c1830dde1bc425d927924ae494c71b5279837206ec72252578106016493c80c724ae4c741508e12a63b495c6ed5279a4ae12e42128b831c25495e122837e9ceb1d3442f87dd0e9621c43b492f525ee0f4c71d4b5b96f2388a1bfd1ef06fd112e14f89e086ff112c1bf8e3f03062d6c5bc8e371c924c5c6dd4b798dda0abc73a4b5b88960dfc71f8dbb03061bbc35786a7096a38dc2f486791c910dfe225818306fe126c5ad92cf25921bbc24d857f030605ec37686f1095a49b47418467225a13845b1928b16b12d6e5ad91bf1d1212b49524b5b89364b3a1bfd23d08962d6c0dc808300b24b3c95580c70e9a217c3ee837f16f24b221bfc0591cda4c941bf4b5b83061bbc35786a70966) (ReplayFast.packedGroup 6 0x92405b832f18920f4c0c192ab1739312605b819d193a12dc6f38c478c2239725cec0e10936016437786f1161a473c0cf80f70202379c6e18d511a620214198815f2449019e24d80b7033a01640338085018e1d3442f875f17a218446e28d53173a34ca5e8c0591aba34f45ce8dd280cf126c02c80671bd236bc6a280870662031c9148bd0961b02dc6b9432f83062c3412486f10dde067c08080f7239e02dc0ce86b30d4e0d3c5c184b7065e30be0de8d5d1aa62d6e3088d44865f4a5c070849b016e067402c8b5b16ee0214063874d10be1d7c19780590bb2357469e8b9d86622e725adc6a70d5e17a4070849b017637145ad8d529707473c94e4b79a41a34525bbcdf30bb236ba5b5cdaf1a8a2d6e1988b48961b038424d80b7033a01646c082a924321fec25b83d3018e1d243a6886f10be1fd43ee9310930b02dc6c08d630bb21a9c35785e90552038424d805907a6250c063874d10be1f749704183816e1bbc37882af0e4a0dfc0c18d6d1c7e067c00f9327016e20046b686ef0de2067c0808d2b02be486c02c849b097238ec71b83d51309060e9678725016e1a9c35884bb161a060c4f0c9e11af52c3605b84bb07a6126c392837f00b2379c04282a1018e1d2443787311619060e05b84bb09721a9c35881831aee27868e7852e8307278405b84bb07a6126c068872506fe0abc02c86ef0de2060c8e7819f004a03dc0808b5b0b9e4bd405d87df0542212c6a28d1f0ec24afa5adc6b30d4e08ec1228348830702dc25d83d309360334392837f055e1bb46b282a1030602ec236846f08e2173c6b78ce70cb6013c17080aa93c302dc25d83d30972126c392837f0dde1bc45ad8dc51bd235dc152808513c12d6e05b84bb07a6126c64083d5010e1094392837f00b247da5acc19f003e4c9a5aad2bf1a6d2c3605b80590dde1bc46b991cf033e35440808d310062057c03449e1a39e067c6a980f71cb1261621291b900d51e968fc87308e4b12d45bc43d3837a07046ad91cf1afd060e043842500b21bb405d80c70b9e1d2432d886f0cca4b9a05dc059010e1c9497a40b78176035c06f80e1016e060c702817d03130ad425a91e91b99060e8f780b78176037c0c183d31cea09241e981830176036407080b703121e9467e8e49248e38ec308898490af0edc3e787d110ae442a4c2cdbb1c921bbc35786a70dda17a471b85d9188d237642b87e98fa21f3c1dc47a5830639941e9c0bb01be375c6ef82491b5e02dc6f98183262e4a920c4c6ef0de24aea05bc0bb01be035c0c186ef0dea1bc41e984b516f2375c6fc837d11ba03541598db3016e1e3458683cb25260dbc4c2815b01fe38240b28d22816f0f4c25a8b790176037c6eb8df906fa1bc40c186ef01ae237406a82b31b6602d405b808300b21acc3538329069e0d1c4f0835902de06243c443d381760dfe07080df1c0a097471140bb86fe02ec1e9817c8983016497c43d387a602ec376849b056a367205dc3d30176130495687a489832d542604189903e075c3b781a103111e962308e448f1b4a54951467986be0d1a260c3d31bce12ac9288dee87a70dfc1e9817d07a6130405d86ed0de20ad41d78679052e1e343d284b50cc608e437683d3056a02ec37883af098219e414b878d0f4a12d432f866507560ec40418059088a373c0dd92ae8f4b0ca40418dc90682355407e81b705791e362608679052e0f4c37882b5075e0ca41d583b10176020c02c86ed13c21e243c0881f10de1d443cf80c7059a06ec3328e810cbd19e61e980bb1b3237aa1e9c1830cf20f4c743464581d602b21e9c67907a602ec322808300b213041bf92b1018e1d2c43887e90e9221bc39e81830dde1bb43c68e3f1c924a9c71d924709624c3c67e478d96aa19e66f380bb1bd6377c1e9864501060164260837f2562031c3a7884b103a1d2c43887e903061bbc89985751a250f4e05d864501060164260837f07a64ac4063874b10e21e3c3b486ed05661e343d286791c7d1e9615980bb0306020c1be818d0312003c07d81a104d609cc13b82751ab234dc6868da3250e014406680a68f1b0acc3768deb0cf312d491b43d387a619e45aa8e36865f0cbc6e946799bce0f4e05d8645010601641e992ab018e1d3442f87850cf21e341be8dbb255239223c6c1830dde1bc45b746799b5e060c1e986a70d5e17a437786791be50f4e05d864506fe020c37683d316b61e3494c87a516aa36ec0f3923525d52d560c18e648f4b02ec322808300b20dfc3c69299018e1d3442f87850e9221bc3cf83d316b613040c186ed1b9238fc0f389e1246a0ca432c929525b91e3605d864507a6379a322c1b908c249e21e9c3d30c8a0dfc94c84c10306020c02c80c70e9621c43b4878f0f1a36ec1be818d0312003c0d0826b04e609dc13a8ced24d636123c6c74d10be1e1425a80590dda4bb4927464586fe4a6426080bb03061bbc35986a70dea1bc46e48e3f03ce06e41be8c9b04ea368c12b834707964a545aa43d3898202ec1bf81830106016437786ed0c8a12d472b8ddf0372031c624874b083610844388de30ed21fa433b912d07a6197c6f480cb088e11b427b4645817637aa260c37f098205f426080bb06fe366470244c186fe37fc1bf8df90372375c62784271c1102ee1bf80bb0936031424f84a31cda1e345bb84c1093e1274986849b0306))) (q (ReplayFast.packedGroup 6 0xac41d78341017a48843ad8b9c816f019c37786ed0de202fc05b91cf033e009c23580d31b7d02de05b8d65030602dc6b38d63017e019c0be80bd016a030403386ed0de20ad425c83ab075e197c1d883290cca130205fc0bf0306019c2e9817c817f060c05b8d631ace02dc6bb80bd016a030403386ed0de22e746b282b507560ebc1d88329098202fc33287890cbe196c40f84b50b9e1f846bd92f51ae502f603380bd03121f641bfc761240d062605e86ef0dda1bc40c4819f004e11ac0698460831302f40c18067016e358c6b382990f0205f205ec067017a175c8f7837e817b019c22286f105620ebc1a083ab0d3e1d7c8f5915303421f64903920d039247fc0c48785017a09968fe8734817b02f405b819d1a46375c67a8dff1c0a00c40af8265084a49d23c2cd47052e35123afc6f100ce0eac05b86ed173a359414b8d671b2a4b9432f469f80ce111437882b10756019402c86ef0f0a47ac0cf915301ee072406a849b0d3e031c04280871bd11a7e03386f105620ebc19b832900b21d3442f875f0d3e49dc0a4469f80ce1bc415883af066e02dc34f47d9a3de019a3c2c067088a1bc415883af066e02dc6b5444580ce1acc35384450bae473c1bf925925220eec1a545d781be019c05b89ae888b019c22282950bae473c6df45d78de2019c14a83ab016e358c14c8d611acd174e03391cf056a36fa222c067088a4854230d1cf1b7e019a222c0b71aee358c23084a7093a35fc2228d7a88c302dc6bb808700ce016437880c70e9a2e746b2885f056a1e1464a83ae8307019c05b86b30d4e1bc415683ab075e0eec2eb834a80cf02dc02c86ef0dda1bc403381831ada37e440091cf033e0dfc01380f70202118471d846b08d238dc24d84b9096212dc2368ddf258a39247228085037e2d540634461816e060c4008d6d0dde1bc40cf81011a56057c033837f2436067404384611b76377c19786111c92174c94d81bf1c8a1d6e25d92868ba7129471b4461810e02dc0c188011ada1bbc378819f020234ac0af91eb0342019c1bf921b0e221ccc438873f0ba606fc7228461241a33f423880908ba7019c0c180b7100235b437786f1033e0404695815f06fe1c44398886f0eb603dc02c814a8307019c05b80590dde1bb40c185d3065e1d844c280b501860f4c25b857f228e119c8d883cd07b211b48e78d671ae636045b18591082235ec3ec913f16b5261637686ef016e1a9c37886b1130a27846b949858dda1bbc35386f10d622d644c28b0c96ab01643a4874d10de217c3fa875f16b62d546aa4b5b884a199c2674b0d816e01645864b59816e01648e78b0d9ace48646c080df095a031c3a4874d0ea221bc42f881f0fea1f744268b0d239a451a586c0b71b0212b46b380df09624c4c6bd476189724a1a2e9c183016e01642e980b501860f4c25b914723620f341ec91cf1ade35cc5b180352379174e033931f0dde02dc37885d31bfe35cc6e180df239e067c08087608ba7019c0c186ed0dde1a9c37886b10ba627868e78985833e009c23584b70a5d174e98f8781016e01646c08d671ac6174c25680df130a451c1ec8d6f08424c2490e800b044d261605b84b1096e26146bd47818dda02dc02c84b9228e009c1ec91b51ade359c6b98d632432359401a842101be01b4398886f0e921e04063924f093e173c9758d7a8307060c03380b7033a2e748e7837f185e4a5c5ce86ef0de2067c08080f7239e49b405b819d00b2278404380c70e9a217c3af8b0d16b2184495f8d3c96b3016495f8d1e961b2d6c6ae49e180b237a46a98d33010a057c38e41838306278458647619aa21d846984183830627868e791b08ec30cc40af91e086ff48349744183830602dc6bb928707aa129403380b71ace0a6c06f8d631aca079c1bf8d7d0dde15fc2c080b700b2109c2089261226635ea1bfc0b71ac635940f384a5010e0a6c06f819d00b21bbc37686f107a6031c8e887490b9e21bc32c879f0fea199433b82c91af609a421284cf087e2dba197d2992562375a0c1c06709762e0c05b84bb07a612d41bf849b00b2359c6bb8d7b1ae60a6c04391de80cf02dc0ce80590dde1bb4378818300ce35b44008e49033e486c01381011a56057c19780850546184471d846b1c6e126c25884b706fe38fc7228425037e464a197cddf00cf060c37786f70dda019c3b082ab13c20cbc5ce84bf08ce11ac9838e528ec3019c05b86ef0dda1bc45ac876108d635cc013819e8ec32d640c192ab016e067437786f1161a473c0cf80f702022ddc62391cf1bd235140de876096ef01646ae8df31ba606f419891d717a11d8637786f1033e040407b91cf016e067402c8087095218446d78d1f1a8a057c19881490ec2212c3a780c701b22dae9068cf096b3060c9558067016e016437786ed16b211ac01383cd236a36046b185d3095a10643f0881f0f1202dc02c924f1ac92d660c186a70d622e748e7852a93c31bbc3788b5880cf092403347fb810a0af2197c0b7033a35ec6c092db0ff5019e05b832f13c2034c0ce80671c5a379c3088e5d25b639824f0c0b7033a12cc98c84b71ce218446f540678d4e0cbc06980b70d62019c96d89e080cf02dc1e981832556067437786b30d4e1bc45ce91cf033e0d3c07b810100ce03645b58b790c2248346844b6b8d4e1abc2f48b7716d52e7605b92bc865f) (q (ReplayFast.packedGroup 6 0x4a223eec6cb22d11f660338cde8f87019c66d47c180ce335a3ccc06719a51e4e0338cca8f1f019c65d478d80ce32da3c4c06719611e160338ca88f03019c652476980ce32823b3c06719851d8615a8da68ebf2d5c136475b80c605bc0ad475180c6059c8f1474f8b6a00aa3a6c7b110aa1e62388c0df0e211d2e246913c8e8b039c05480a70d4f076435381d688c3018c230473f8c760a3238cc27704ea3d32357d22f0f1d1a9e38591168d3f0ec40eb45d7a4561f02221c57f0a121592197c62f051d092e40f87c2833b41241988fee818f138c24840bd90de1d9a05bc24b1c3a02dc1258e12816f02dc8f581ad241a021c0bd86b30d4e473c1258349033a1bd405e83cb018e1e34221843f0bae0cbc6a5805b037a1a7c12087191b22349c67c803d01b6060a34fc0bd049637da2ebc0b702f61acc35391cf04960d240ce86f5017a0f2c377920d0dee1ac42eb869f25021252125c0bd016e473c03386af199e38ec7008d530496095498f805b1b8a367c19881e3044a1e2440f8745241a47ac68481a10e43020406d827b0072023a357c2610d5d1c7e00a871f0f111abe0338cc3018f021c8f581ad034248348e780670dde32ec65487211942329414d805b037a00dc1a7808f0e7e21c43a58785018e334c253913319b50d3e0338277196d02f603380bd048a091c65f425b804e102a05ec0b7239e019c35986a7069e02f48e7817b033a483412d825f0e49096e1e2825b0d5d1a7e34f878c8baf175c6a5472580ce32fa357c78d00ce1bdc65a8ccf195232dc198843f0c222c9c66f872509291a7e21f8b268baf0cc46dc40b780ce02dc2eb8cad049635aa2ebc0b700ce175c05b824f0e9a0df435780b700ce1d3c3a8869f047e32fa34fc06719761bbc37b86f119620a3434f475380ca0cec0ad475180ce1d6c3f6474f80ce32ec66786ef0dea1bdc66f875f22661a2c3b0474da41202da357c0b7048e1aba3a4c02908151abe0338245197d175e661824b1c2517460b4852a8ae3340413840b7816e35ac0338261195905de024912e816f02dc70980bf80ce2c3a05bc083017e019c37781b9263e02dc91e913302ee333c6e28e011cf639c402e84a301c6199c063874910de1e7c3fa85710e9e03b403081d703be492c2c087688ae3331c7004177816e02fc37a86f70dde48f4899868b0ace4c7c0dc80830d661a9c2b8875109521abc0bb83470bae174464c8db9192e388c21f805d01c6199c3c286f30e9221d443788770fea208c8ab84cf0b0e108c70c45d19752199c7114177817e02dc91e86ef226615c43a886af09521bd437b868b263e06e404180670e9a32d42e88dc900c203b40bb866703ae077c925858100fe106c26987fd0f8a1d4c4a587848e9b020c0dc80bf263e02dc91e87510d5e098402e84a90dde44cc90880c70e9a217c3ee80670dde44cc669805d0952332c1ea85d90826108c66b46af8d5e37da3a8c7511c611da603f841b09a515c637a86ef22664c7c0dc808307620f2c2b884a90d5e09840338cb52422334c02e80c70cce47123b0c0670dda1bc465b8cd306fa18445be457187621bbc899806719be383c7418255093a038c6d5857104ea37ca3afc067196e1fb4732475180ce098466f46af80ce098465d469f84ea29522b8cdd300ba4722160d25d044f0174113426b8ae2031c8ba881c816f02fc03386ef0dee09ac6678de906fa1abc05b84bb0afe44cc3c0828d04aa387205bc067199e010c1be8dc500ba380498f81b9010639dc05b88710e960b04738869f0e9f05dc70e469f81da018492442c181c6128406340b780ce333c07680830ed21e3c05b8273058244e40d0869f1a651abe6f48e010dee1bc41478d0904ee296a135d23f04d5174e3a780c684d702fc37786f70ba609ac6d7837d247a12ec2bf86af0f020a3412a8db88d5f36cc6d78dc90dee1bc4147849519da11c413b8a5284d702fc2e9931f0372020c37786f700ba48f425d857f0d5e1d7c1be81e70f0209cc146876104d609543c9881f0ea2388c3c2c49d15011e0602180ed00c21bdc16080ab038e124421b807e8ec31bdc14682551bed1d7e98f81b90106375c6f58ded01c61d7a357c4bb0dde15fc2c0805d263e1bdc37686f1051e12543b0837d0d5e3814686827714ae295421f8a528d5f01740dc8083093a1e0467a8d1101c6031c3a6885f0d5e34123c0c49d06fa03b402e80610372020c37880dd08e2031c8918a530e9209dc13c886f1a8e36343fa816d008e133420d807e8ec34c7c0dc80831bae33c46f58ded01b61d7e24e80c70e9a379c42f86af87aa108c8fa469f81f606122ebc6b30d4e1bd41a383cb0f19174e98f81b90106019c65a8cd3196e32ec02e80e3093a0df40f380c70e9621c43b4878f04d609cc13b8275194232c4026913901ce329405380fb034206120c4c0150312023a230c16d02b5111607a837f896603520c4d2c70e81060e9338092817f02fc0c181892579099616b80d48313097c03386af0d4e1bb43788cb51986333c66f837d0c2217a498a8cca83074b3c25d923c817f019c65b825b1bb502f612f8cc2816f09ac00781e7031a37142a78dce80cf019c8f780bd016e0dfc03340bd80ce02fc3ec920d23fe099405b80670fb2481c05f82b100ca47ac37883ab075e072406a84bb068202f46a381bf1c1502fe03380b70de2) (ReplayFast.packedGroup 6 0x386636e81570a51384e6e188249c1f201c43586e09c17204428d4e098d320e12702c8630dc1380638486fe9bff208c41283951bf3219428d86910dc137de34785bc9be714cc28c83e5093212fc2c64def930a11e26f6c1931bd714242b04de985aa4c024bdc97b0769379e0e580d49bc70afc13f4ddf824606a26edc7770de5375e8c28dba9ba7021c0408dc49b9f021c0428dbe9b9b470c3704dc985ba0f2a6e2c4c708f1370e43286e09b7f167430c4dbb8a02155a6d9c05d0fc249948ea92690016089a6d7c087095220a234dc5db10761a6a49ec467127a11aa695c0f31a5536ae93e87da9b47038406c80df1ec9367e2098d9d8f4a01b21bfc0f306fd366602d885d22da05426cad20f0e7936463d2806a9b1b108421390929b0b3e242ec8f7c9b03010c0544d7f820e11826bec57d1af714242af4d77820e065a6b9c63b092d05260de8331029132de28485770abd1e563c8879524ca1ff420b84d30b9e17643328cb69adf04040d6819696c70a7c0f38b6299cf18ac6734d6d81c6036c7c34b79a4fa32245bc4c2f84ea07946174d6b8e6201b26b3c3bf03bd3596019806c8e9f16dc3a74d638fc610426b0c085054247ca2b8c08505420df42b84d5d991209c26adc33101f2112c8f28148833b06748534d5987921bfa699c1b31a65313e1438c4e9087210c40985529aab078c94f91d90449354e17e831e9aa316440ef4d4f805e10ac23a8d4b80d6351e93780909a8b18b43124d3787760e9a699c16703ad1a2603180d48d071a2434186fe9a63036401780689a5716440ee4d2386fa0a8405e8ceb1a3e003c1384d1f86fa06e40c24d158756344e1d68d11860a0e32686c2ad0889342609d814302060c7a682c3cf0821340632780d499fb018c3b04cf996aa102267ac4bb196933c61a1833f0d7533b615a915a99cf16a43124cdf8c52189266dc0bd030d335e23a809099a709dc5b14ccf829645ac38d487f9996039c43f4ccb8d0a19fc37f428985121bfa663c82925cd330e0128220997f04bc102802a9977145c0934cb79e3e32d615a86609963127c7884cad94aa1d52654d16106211c6613b871904aa3a4a652c1e7240a33ac112827106520de41d34ca181be1c44034802f1e7132760f88220993701b48ec844a992f325c0af81651ffd326638a806c992f3e5c0b18fd4992b1b2c363837694af0ce452b4c81879e104a3a5c0a90e960772627c48d0155312607f815a988f06dc07e814a985f0a5c939826c97a318b437f4ba9a2c617025cec02502120c841104b83856a03525bed1850aa52de6047800504d92dde1bc83b1074d2dbe38a806896c7023c91c826c96b748ac0a5475f810a09d40f2875e96b303cc0ec4b57a5f601b25aac3dd07b61aea587c04d0512123c0554b0d837620a2540c2b50759295e6a78109071a0ea252ad20f0295294e0fe877d0f21278614c887781b600e413d8876935f03cc27a49858fe621624a5c0db053200e40f1827b044a1e0c902927d0f3e023c16281a107624572440c78722d6054243fc4fb0e9613da3a2c04b03661d121a6c6dd068d0d161a286ad069921f692e841290f703f40a8475f852e1d7a43bc0812465060e040818290eb01748e845078a0a141a05dc4a50175130614c84c090e3017c90e486f810a496a433c0e125ad217e04392a68aeb12bc2ba485d894e491242dc08124e9215624f92f6909b020497f484b853e489a036c05900d901a602c806880df0164037406b80b201aa2e0c6c10b8106160418184844b017411240938102024a04ac081012909b6042826c830f020c0c3418d8106063220ac05f0829104e02f8412811f02040474449810e1122208c05f0821106602f8418882f017c20b422980ba08a2116c05d045908ae02e822a82a3016c0a8414b80b6052a0a6c05b0299053e02d814e8293016c0a44447810e111a048c081012121162638476862b1b1418a43138d8a0c4a18bc6c5062d147e361851e8a3b1b0c28e451b8d86146a138c08504e11136043844c8dcf1afc37345198d861462137c08504dd062e041818a8b871b042e145bd8d8216f22dfc6c10b7d1d4e0b787529087219c42d483190ce20c238bc85f0e2d1df642f877c8eb3217c3ac482990de4aca387c86f0e1d1f9e43788448fa321bc3f347cf8fa21f3a3dec7d10f791ece3e887b28f3b1f443ce47778fa21dda413c829104d20564148814900f20a440347f390521fca3bac8290ee920f642a88429077215441d47f190aa1fc23f2c8550fc920ce42a88328e4722043914821910220f23e2c7c51041203e3e2880e8ffb1f143fe47d78f8a1f5a40fc81f10991dfe40f877e85f7212c17d481d90962072406c84b10191c4e43887128fab21c43ea477b90e21dea379c87f0de5216643e86f28f5321ec379469b90ba1a6a391c8590d350bee3d482fa802b1c8c00a471b8e36005238bc71700291c4e38980148e1f1c3c00a439986fa06e415083988897017422542c78d8a0b1a400c0f322950c8e3658322864b1b2c19246218dda188211dc0650475158637785608c4b1bb431245638dde158a2b2c6ef0ac9157e377855e82b7018c0ad407f80c201fa2e6c6c90b99188e37686228c4f1bb4313461f8dda187a190c6cb06410c9e3658326863f1b2c18f46eb8d8e1baa1c7c6f1071d0e26378838887a706e41e947ed82d6))))) (q (q (q (ReplayFast.packedGroup 6 0x16742de4f858d221a4c7c2524b86aa466a924c3ed0b791ec63d888330b7e1a3c34b918723420c523d8c7b110d20c543499186a48f0fbc72b524588b2125a921c59b0b7a11dc3f98834a47f16a4310523d8dba149291dc59d105a20843094845930a211291bc63b014a0a3a12dc01904b548d602780ae9f671b147d952339da641142109046a45f40dc824861120a121464188850a45316742df8e699cd220da913c113062948861768310a43f0834193521d8da21b8a90dc6bf0a7a3732906c6d30b46447a904c27b1eb1481e1f89164a3fb1314334515b8b361b0488f514b8cee13ea87dc67f09f542868cc8586a1370fc42de507b900e1462831c6310dfd416e35f903da31240ee43186e69d4b1b847528862a0731afc7f3c5331b993f6e1898fd38f6621b43704dff9bfe161a7dfc5bf1f7b20cc3d84fbb85e60c4a7dbc6d90a553ed635f86f29d273a4c3794fb3a2c21eaa6fcc6bf0a66216443c88071bf13eb621f86129f3314d47c9c5010a353e462ce8269087e18627c5c5010a6a04847c2c51b10130c4c3d988088bbb177435d4f5786ea39fa7a8c7a90e5619a278dc7a91e3320cc2de485390a61ea22d3c5a70d753bc63688e2c9ddb168c1348ee78e5e1852772c59d0b7d3ac63d98eb09dc721ac8884ee185ea463a76ec5090ac93b6e017806b24de213276bc6cb0dfd3b4629989cc9d9f14cc2808e0b9c1621e2761c8030a3119b63369189109d3af635f8dcc9d671b5438286ea9d6321b48c34ea58d8a46221c0c26910e6191c1c0444d894a0f5420c91db08993a7e07a84f88e1f01740f1870e895312a41ea85d908313a7604384a710513a5e0f181fc9d1b0d9c6c8c135064d361624186fe9adb42d421590c69963011c03f4ca199262a844cf8baa992f0fbc8b24b798b86446c8c34b6380c6149a52bc59d0b811c6602a8cf8831306241bb871903ae0ea412b8325139f06b41c649cda38644424cfc2bf043d203e39588688f2b25ec888471985fe0ea20c4c1df0daa1c0c1d486eb03121ae452b41898daa0ea437881df0e06075c36386ff06f21bac36f8581071a06b40d78193031e1d6c1d680d305620ab415a852b0a4e1ad428585910bd24844235826103121c647758eb31dba3b447788e9f1dde3bb42ec81610c22273238ccda30e32274c3ca8031101e428483586112135203e4078427085e4252407c549101e01aa3cacfbb1f7e18447d84719a3ea3e4c8a58fbc8313077c2c883ad056a0ab4158829501a616040eb81a116f22d8c0c48da30f2a1c64831903b20b63eb44e78f568e331c6465081e70e6233ac9029241146609dc6c247958dbe1e54308899f1fa63e1487d90ff006209dc217885a933f325c8818f8b084a00bc4cf4c97884e15244078070939f109c018899f84ee216a3cac7191ea240e481e802f07aa12942138d9108211c6636f871920f63ecc83e842f0f291c6636f871920fe3edc2138795a3fa1c4238cc5d913a106265b187191d1a06247478ee71d9e3b8c76f86670bb211c44cf8633139d062602d80870c223a5c78c8edb1d5a036c01b827707aa079c07c81888e333b8478d8cb10e323c4478e8ed71ada108c3ca915a96c7325c5b18ea51e3a058475e4b63992e3a345b18e9d0c223ab25b1c16116c53a3675886111d85325e64b8e8d02be059480286111fcd3a3674681631f2218447cc4e8d9f6a18447ed4b7993a62de4903802f0062334e79e81631e492de65bc8b6302c23a3475880371dc92de66698ea31d163a747568ea71d36001c24f80db04ee176420c8b790fb5481e906920702c64822906c15f02ca4832908c6270c5a118a906cf451dca3f9a904cf251dca3e42903cf3d1dca3ed28fec549101f203c39d51f582be05947f44ee581b609dc047923904dd334e7458e9d1d36036c0f38cd296c73a5476c8f231dca3c7406d803704ee18445b151f381e6039c79d51ef893e10946ce8416a3d309d49204c2f8c2230ba8f1c02f08e202428f0c54f088d475e13b91d6a3bf014409f51d7811e48e492051d18196077a8e7c6ad239b1ae429551c7836e03f40c24a57870e295c29551c582de14aa5b7cb6f0e8146fe937808e997700fc65d51bd885a46e628b85448eaf10b428b875700d546d619483aca3270ab41d647578eae049a8bac7130e6545a606583ac8e3b016c38e515b83ce49025adc1b716b61dac0c2515780aa00aa8a9c1e504f249028a5c1631f72098474f51478b621b6c35d513f819a032c32f512f813a0a3a357c297058a1abc9205123852e079413a826ca243199c16650a78dae0d5c3755093873e3ffe18283889fdf166c2df4fd586d60c827cbc13306413e26106831e9f0f1c1437f41438202065a09ec143003204f27b2c6c510e53d3631486fe9e3f03ac27c4e938eee06a2744c6c30f513a1e2ce8dcf0b7a210641888409d071bbc37f4e818e021bfa73fc6d50dd539ee401851e881b1b143d44403880600742064e778f521cac3374e7581d602aa738c04f090a0f642024e6d85e639a63d983109ccb1adc2e64e618d86448272ec98508f5395e1ca882f0b7a1a5428c4de3810202146f14e4d85fe0c9230bc8731042185a724c6dd0a5d0d2636e83489c8b08541934e3f8e16165a71dc7070dfd38de3d4883d0c310c8e17e83229c631b740ab83489c5b1afc3714e238b52187a70ec4590abd) (ReplayFast.packedGroup 6 0x1cb43734ffd80c645622b9c7650f8a15ca7ecc6ad0a5d3f5e7eb8ef7085a42ba7ebc427083e3bd2218c4311fa7159c5b14fd1a3420c4a7e6cfd11eab3d542138fbd884a431a7aad0bd0f8710bc85d458f9cc610b472544319f9a10c42c787c29a5b079c43a488983f20c5c7de85c28b1f106c21084271cce163c69688889ccf3aac72a4d2d884e1084033841b0dfe243c2c890f09113109c210842500ce106c73e8ea921dd10c621887c31f9a163c033841b00c6008c00b8e671a5a10b421790e921763fe472f825702c640c40ba86ff04ba171c84a84070c76123c444827b1efd34b6033841b217a43dc2158d2d21d528ce14f8a329ccf1f0c7e685911ccd3a9e80984f6921f03440648489255213da471c8e30a6e18044a448e391c60afc487494992920afc4744b6f81be019480b8f55006609ec5b7884c9ccf163c033841b01a2032487e8e67085a10bc8768ea721f1163e7e98fd91fae3ff42c7825d21313ff612e9095085e425a7ecc425084e3f642c792db218d3f66865825d213d3f4e7e98425084e164c2ca91009fa701947eb8fd320c2163c4804fd7a17a42fc217858f21753f4e7eb82991fb2037c7e9825720653f4e0b1842f1fa606f49914fd38e16033c7e983ad06be226a7ebc2991fb2037c38580cf1fae058c2178d5506520cc41d68fd29fb3018c7fd8ffd085e163c7fc4fd78b2643f27e9d0d90b1e43727e6c7c30862106c0308b631d623f347e88fd71e2a3c4c2148fd31e153f5e7e8806116c63ac420d8fd71e4210747e98f0e9faf3f440308b631d62106c211841f1e1a3f4e2c98d2d82ea008c00b8d2c9fa3018477b8efd08463bea7e6c7c31f9716445b14ed58c6a1bfa758c06323613ab63688eb11f753aae01180170d921022753cccb0dfe122427b4ea3a5b21e3274dcfd3058d34b620484050c6e4b7a491c69306251f0e3e1892c9203019482f8ed520b91f96819842f206110c648080611d4610c49648fcc886324047e885910f86240425f841b01a20324945892b09f617fc2fa8923124e10c429b890488634a2c49586cf0dc221a43f2843107de2412480c9010842106c74d8ea71a5a01843c092869d4f109c2128fd69d37106c4808421084e10947ec8fd71a5a01843c0858f1d523f2a480c7c300c23aac753841b1d362402753c0611d4d3a6e03080651d36018c8a58ead0bb2249c36c85e925631ad42954ea9a52e1bfa430c6e10e462182753c59112033aa42118ea6913b1f7c932916b24d200240a547c38b02227494589012582106c3e180d1019201847908cd525614b8635a86a90a554b7e00f80171dae04fa44ec901113a109c8bf92d2a5bb0a9499152db84ba427296bc2270652440a969d28b129d43ce877914b21e5227694592c111394b468b08fba913b240420d87c301a2032487b8e6311394b3e38492589a5b008c00b86c9081234b2966d0fb0dfd4b2e017920aa56313ec87d92b0a2ff45fc37352c5884242ca958c6850dfd240603092b112023bdc21790bca02717fc2034901a57e10ac21792b10986132420d901302ba1f0c06481df078e4b1436486ff0c6e18c448052c9885e3f3a962c023002e4b22809d2bf085610bc95884c30996106c0118017258a404c964c40921d5404e809842b085e43aa809c42f0b7617240328063002e3fec82f8fcf206600c407c81e3253e1cc4399920f24fa1dec0a5814903fe06dc86d827320260ef4933914d1f02068404852c788b2187a962c17511354afe94592bf258314f42988912a57f4ac40308f14a57b156c2bf52bb8c76029424c52b189924ac4211928b12921b9c4318727129113f627e86e6a5731b0c81e52b1a562018420e842508463c3a959c3d5088d479e0db91e6a55f008c00b92aea563008c00b841b255f17fc20447c381a20184377857f0f854ab643187ad06214aae0fc85c2a553008c00b86330b8e101a953d29b1ded367e00980051b3d4a96179920ca5471f54399529d8b3616f294dc425085642ba94cc73123f210426d5cdab01214a5e01180170b8e102294ac6390dfd4a4e090851e9dab01940308423085e3b52948c0611e46176478a5289a5420b22881c063200243dc19885d921c62a048814f8f81a2018c944857e9d5f0194031806125223abc0b28f8ea5230194030816302c23a6a945cb6301a2018c2bf86d5251314242954881910208b287dc0d1019243ea943c0c901a2227666584fa910f227444352858c72086c732ce65063d4a06032806305fa0d2a8a5c0d10192452a93fc7370fbe1094208800700d521c64388226a4f30f3c20f8410a4ef078c93ac2a7044d031620980c5044d32662668c990ff149ce02180e500fd49b606680cb0cc5475e242874387b2118a001c37d04ee1d0c0c28003001e475a3a1c76f0eda4a343a1886f000a023a935c54f03190e760e082a90739475e14b91d690f706dc43d4d4d80b606fc6a6526781ce06bc05352618a160f8435d5113853e08b250dc97b0dcd27c62cb8b632225256e052863b09291eee25c861d07c211922aac5550f75228645089f112b6048450d49f18236048c4d548a192ee27c408e8ada910f221c447812311152276930889d02422282930c11d023622f292dc863105e16f22aac8150aa91dc63b881a6a4b31bc437f52578dba1aea92ac6d724a70d8437543158d2e0c52928c3ef249f)) (q (ReplayFast.packedGroup 6 0x21c2748c1e72225399e02881409b1b0b441104d8187e2295a6aac12312e214dc4be4d3392ae255429b896098073fbc2df859d180532b65eb864117b528265618bb902462822602cc3107e23012468c02f11a1329e2e188510cd52dbe8f2814e961f078c1528224929303946c0490f808a03fc0b4813a920b27744f183f113bd16ce2d9802a92031c24345444787a211bc22348e9871a0eba468c0d9237e01a2449c10f0aba067a442c0e71a65220e25b92bc90ff18b42da84570c3d20ae3838ed48cb7007493082fd027d07b60f6823a8cb31964069865a8f0b1dec3c14711809e029a374c42908ea00ec06e849f079e49e43ed92650faa1fe41f985350999163e024843700fd0cce367833288630bcc88f43338b36496c8c342518bb249d202bc0d1019201940318061083610c4199858f00ae1e141288427006210842128fe51fee4004763825d1e8a3fa406c86e909ea452c23690050bb2095c7ef9031246249da374c06300ae0ccc1288427083601843c28425200210847fb890f1aae3f4c89d900284a3018c030841b1d82108c20f8ebf1d72243c1288b6300c601846538785227519f60d780a88b17140428c43c7904616320a4d1990b19019e2ad819880af0ccc02b8425084e019c218858f25b60194832815f01f2037c38882990e62483c9028257029240d48718d5503c60ef496b40679f963f4c19983c7195a015c213843102be109407c858f00ca4a2c44c858b10561f3c033906506de23a412e909d0e221cc490781490769019e20d84270842399c0339286878f0344064841b078e13ec332843100ae057c19984250842109c03286870cfa363482c90f30e220a6425685d90e621f9c325467d8836034406483c7255e13ea1e3c43100ae057c19984250842109c2c7841b00c643bc293856722fe224c03290650046005c204836f06be17bc4689103124d015e02b82510666015c20f842300c20f1c786841b00c21e6466880630a4e164c75443c780ae3f2c128d28b120a14c429b892a80af106c030833304a23c8420e8f0f0dd20184218858f01f20f1c19982511e42127c02b8f070cfa033c8da858f066609440308f21086203e41e3849f0cfa03240ef92bf06be234202bc061019219f40ee887f00ca3b6402b82a5066206f491280e304ba3bba43fc08101063a540d78ec88cfb01940308ed900ae0f141de8eef1e0e0a640718331037a4894441835b110909460308cd50f82106c06880c91f9613ec12887092599094620d80d1019210c41e38fcb09ea11b427d806500c23b6407c858f03ba068443f8e95006e24043ae876324fa475404880db1dde19f4791929104a249dc766490180c2019476c80cf029205348da8f0690ff018466a87c1083621fa1e3c06119aa1f042c783330862106c064815d12023c3c20e8f21078e3f2c0ef43c7878e3b2c966490180c2057466a87c10b1e032448081df078e1bfc20d92969203106c374d29700c233543e08e910dfd163e7e680610dd232f42c746e99f9a1ba420d8eab00c2163e392841b0b1d238e07c814a8fcb06fc0a546e98666108421390b486672c3c1998e1700c21e4c20d8f550b1f3f2c9434333961e10c420d80d10192018c011801704ba163c19991f5212e10bc84a8ea700c21e4c7638f6301b200c423686e90e6601a2374c0d9006249f40498257203e09e483443338836163c7558431161e00c403087930046005c06f8f1102be2dbc763890105321c44399877b04ae1f940f18d5506663c5c24784090b7607fc10086c50dfe0f1c37485ff11c637344a44f178046005c2024e9d88fa10125b7cf1102be037c018841b16de2404388873324fa1dec12b87e51d3a3dfc2178f809d3b078c01180171e2e09ec23681ff0b76101a5b7c0d10192008c00b8ea708fa11b40af80df1d5600c4030879300d21cc4399927d04ae2dbc14c8f171d3a332c4004f17812640c413b901a9d3b015c7c18f7d037e3a72788c0df006201843c9841b00c63fec21781651ff201a4399873924fa488c7638f431e2211b4049827b04ae3f72788c06300ca3f8c14c80d10192008c00b84f7080e19942e482c904f63f72763ceab10ff034443f477d84f6078c14c88771d8e0ec43a0877d17a63a5c112830f06520dda763c27b011d163e587858f1d8d3bae12b83249dbf0afc1dc458f9f96163a765c1d3039a0d94443458f8b1e106c06880c921f613ec34280610f261bfa763cec7085e10b48744ec7a1d610ac87b4ebb837a4b72587c06108623bdc5878f149d23164c5b14b0f88362c3c03085171e164a5c29b853100c233243c986ff1fa6018478b8593195b4a2c4954b0f80c2018c75d8161003e417c6568e91161e3b1c0d78198961f01840318ebb02c2417c6568e9119921e4c0648017161e02a4053863b00c6149c37f83c70b264532587c06100c63aec0b080f9036e052c3ae91b3240232b474880d10342049c0c3803f007a3c2c76591d71e22153c78b80c9161e0184664879301a21bfc2c9857e995b01840318ebb01f23b7c76381b7195a417276fc03700c2018c75d80f9003e06640d081270eaa1d649078741029602d40478eeb1dbd417e03185270aee4a2c482c9050a7a244a82ec0370346049a775c27704f23bac1288ecaa06309ec0494189877a06223b2c56f0f8a1d9280bc1e30449404e13491088e5b) (q (ReplayFast.packedGroup 6 0x4abe02680a89db3167484d4d3f8a663e122aec4b10b2d11462288ded1a7e4abc2ae923d0a4a0eb476c52af8196034c16a8465051e00740544d3f8e120b947ec828d051e013405480cb01d634fa2aec6b90aba0e32956c85922c20c4c40386990a394aa607580a8a52f048c6fc5291900e147a943cd8105c249fe0fa828ca25f0e441d9509983ea0c4281ac17b1bd5407e38392589fb312c425c868a9f9b14440ca85609b9f130c6e74f859f0a3a927c1c6a321311e562ff87949c9308441464d1387b23e0a51cc1991a251e5622891010f2a139c38392590d4a0e2481a912e8f2b1bc474084511c923f341c5838d07220c141d682d5051a07d43ca8a390d8a30dc93d8c2a94733f7456d927b15bd1e567ec8a390d8649ec3ca4fd9960a1b0c93d8afc9f9b11447248199004e0c34235838901a6407a724c6f10e120b94146828f20020a2423586a5004e38060cc838c88a32294700855d08a2018c0678fcd071239241d64fcd914a018c2ae8fd888a31144452819508aa3f3293dc59d24e149d617992aca25f37a4897926b856a1a2a92dc0a3051d3f366f4828d051e028c101802a9c0311443788e0105ca1a94147838909020e8469fcd3f1f9944be6f4912f01a940d625c90349d833b04293524b896213ea921c46b09621262709ce130b0d460e8c18556a46307d48b252118d7e1b0457d51f580ae23ea8f7c05711f146d6013801d027d46c68d18b00a33314cc37344e589ca03528bfc4b125c544060119100a2b31b1c38186fea29b142c015514b85720ee2893c1210dc9448693d86e0a2331c1c2cb511382f636ea881c2e105254406068846a9be7218c4358395104e37ca87ec6d90bd13b863628ee0a1f71c1c7ef50f9900e20d2879c6d90a4943c60ab8526978f14cc29b8bc68e5b1cb428d50ed8d6a1aa429250dd820e066284fc0f309f542769688b3aa0071ae480150998d3a149284ac5332079248e8c4887910c60bb44919186a0d3498423550659bb606aa830c59b1e35200e401851ca0bf20fc4278668886314042184ff98d863fe282ec6d50d75258e091812112c541661ef80270d8e1bc436a852f24c20c140ad503585c21a2a818c50d0d7521062ce884124a11ffe2808dbb0ffe146280fc3ad0a1a0564724501b87de401672b8862a0071ab42924d6d9ada3bf2740c6c71d01400626c84b912013e1e3638f869083210430c4ffb8c8230ca7fccecd15f93fde25f868a9fd3015424c4fe587fe12627e8c7b306251e565cd8c7f18ba2d1c2998794947332446338b4b147214cc17981231fa244427f1c401043a173251dca3b024630e27efc4e70b2d3f7635f86c315c13f361728900870b1a5c1c24f83842217327bfc05711753df68b083169ec714c42998bcc9eab14c42998bd89e8b0fbc52b489f80ae227a7a1c05711dd3c8e26481489e2f00640cb4f1185be0a4a777c6c11d993b5617688110a361a641894ecd8b3a38da749c6c302463a4a763c6d1155d3a5e8c488631c8b44445574e238a6214cc5634c9981c23262001c29b000532fe1098cbe9ac306e46b04571837215c25cec0ff173937be070927e9bc7142470c4dcf87da490a6ccc0e32241359e07091ee9ab706fc6cc4d4f837a356a05dc0e10175130606f84c099af18bc1464c4f81e2359a5adc0fb20b9261601c9030928b06ec935493580663a5a499c0dd19ad24a61569326921b03f45ad490781ba353a437c2a110dd217e252885e8aeb07042ba485d80be217242dc02f10b5111e24e844691cf18bc91f48e586ca391245bc0eb189d213606c884c916b1afc89348b185fe0e22456c62b1c4522463818e7e8f3704cc925437386e63aca140c2810c5222443158935119618bc45b81f90f3522ae02682208f3702040428ed5116d0a064658891050222b423686c50f3622ac4658891116122ce2ec8870916322c414048af8326158a452c56111471ae41c6479b85021b144524281915a021c0408085128a228c318893303f20a043cd87f3115d22c63628087010a17d44a185a31c6d22ae31e87a9010e021441e86190b4617bc4a148a58c7218d476389349147251431a88b49123232c4488eef1145161626385849147373c04188ab115a1b140408dd31162073447288a49123232c3628985119622ac6e788ad1ba622c40e688cb115a22ac3158081010e11ec6e78dd31162074c317846d027a0754056892911420fc4451811b112122ae6e788ad0d8a021c04088ab0c5e241c3d487f1115f11ec1f8890c915722ac6e788ad0d8a021c0408ecd1bc622cc3d487f108f60fc445748ab9b9e1b14473862f0c56446445548e59bb6069a455c081010a22ac6f788e49ddf1fc42064ed98d5a0e226f7c1f9050124a60408925810a3cb2459c907116618ac45a49078c7218bc49948b1915a021c0408085125218bc31588b1124a07e4140879b0fe611ec1f889069b9f22b46f7872f1b9e22e431c893a8e5f1b143974def8d8a021c0428617010e0204042911904fe199c6f748ad915a18dc48148ffa23209fa456c93b0d8a3b64456862f0c7623fa76cc085010207e476ac2811d9b1e74764c6c50de522b636288ad0c5a3b22765c305068d3b2676388b491ff23fc763c72f1b9d3b0691e87509d7f48443104eb98cde203c3734eab81be21c2754c6b906953a9e17f838e9b3f0f3c20a48719b3e) (ReplayFast.packedGroup 6 0x140409183f1100517ce2998b3685f7048c36182fb10f221cc17691851f762b3c5a38c4522264afa17dc6c3150a3b3c545417f8bfe17cc0d082fb0f2a05fc3ba86c310f220c493d925103f229ac3028aa08eeb181c63f471b81ce029a2f9d2df02fd0bee0d3846708d212c425c80271202034c0d081aa83f704744bf417fa5b2069c21e817f076207ec2ce92db05f517ae889838c85f71b0c439918515d62abc2808dbb0da2447c0bd82f1071907ee361887910ca2bf42f585fd16022b2429b91a282ff068436181a706f210f43ba89dd0f2a21e4418925102fe17cc564417f94921b0c766826710e6461443c8831010a167457588c7160214046dd86cf259a447c0bf927b249e0bec0fd83e90e3527760d0846708d2034c01381ab833206aa3bac5ff15f906ae51c838a834f27740d586330c6a37b44f48a1717ce287c53b808d0d8a21643ba88a502f6069a522c2f3147f1b146544a1793d227740d586c50c6230ac482863514f527a657189dd835618cc3188635087a37b44ee92c10c6618c431a86c313d239740918a4d148927a65fd8af91ff22a324eec43d13ba27a413f8a169013202428f4a17835618c46f68a2f13d228fc4ee808d02461b0c83249e9835637b44f48633142d27a651f89dd035618cc31881231fed27760d586351bda27744f44a43a52220d24eeca4313ba28fc09183f114db1b0c95649dd835618d43198ded147e277409186c310b21dd48a94a43835618c431a8a90947f29b46f681ab0c6a10f41bc86310c66276c521808b147d29b621e81ab0c6618c44e0cad504fe2bf2391c59b0d9e44722fdc2f30da61c8a228c53315dd06ae0d590fb14da17ec53686c9259e27045c78a6d138211442fe843d1c6e37e2761c391233d38de3628c3714f6308461e8bc10a7a1bcc3d4887924361f3c3d9883d10ca1a3c1dc861904ea443a6fcc9c115c5377e43187ad06221a5c88e4a6d88a227045094a3185d60f2a509cae3142630da4e0c1ab21f627042fd89c11bda28c451e85eb14d928c60d590fb14612f1e36d834a946328c40919034946328c44e085fb161528c64e086c9259e28c40918bc71bf22e525e3c9c10d86114421e8a3102464a5c7c285370bfa2f1c5328ddf0de60bc47e84de38a1248f2518c9c10d8621e44328af50a66468c2f58b008b4f1b742d349f5906249424f2c6c31d85270671b89c108a249d46f18ded13ea279451b81f914620fbc3028a0aa4eb38dc4e0845124ea37b44fc89e903f24ae24aac12112a94ae6361927aa4eb37b43038a2ca36349d48884e37938206ac87d8ded257214cc5144ac38d862abc7688af4938306ac22891b11586270471b509d8d86458271bc1230d86378c52686f11d022a626f1c6f11d0231da4e0c9c121f64a5c09186c32139270609192971f0a14ec87d8de3138124061758900958711440d591b102461b0c9728ac31c6e21e41768acf02463eec5284e379586048c361887905da3eec5a34ac382461b0c21e8ac310f20bb48498e37159e181c52f4e37860a377c3038aa09587048c3618e370de61ddc9738ac3257d4b9e3038b989c6f0c1421e92e71bbf1b0c379877710f20bb4091831706261a5c71b827904ea377c10f817b07220e3a973c607151d40d636186f30eee40d40d252e588a206ac8d892df82464b5e3618922a3632c1496b92df23614b8e1c88388a5bf1c1c38086c310f221945858af50a66391296bd2d723614b6e8498abaa3632bf48d892d98c0e2c2a8d8d1b10d8621e441885f324a22b228d8d1b11fbe2bd28d8c6c310f2219429991b0a5af1c2455d86c3087a2bf476686f30f9e1ddc452817b060a0e241c88a49034e09dc1db4fbf9f7e2b42968c1f905e648a2966c6d325931b0437152079066493a7f3c6cf230d3a4e3628904835706ac61b85ff03561144515cae314271b1453d8c2b120b07e493d41ab9bda11440d589f9120a284c4f292070bfe28aa518c6c310f220c42e0859b0be228c2482c5ff120929b63618a3514521b3c7f349e38a663a92482c4511bda06ac482843d14da285a482c6c313c6241430b4b4383f22b46179831094db09fc51747f383f22b3c95c851714ad09fe1f886c310b221e476687f3106211ec13c8d80835717fc22881ab04fe10f409186c3148a29b404686f310b23a4c3d987f302f63eec23d83f11a222d0a536cbfb149b07e47be4a4582461b0c5368a8d07e2458442c8fbb100e293428e84ff247909fe361843d15a229140468e5d10b21fcc23d83eb0bfa2b120d5c5ff04fe11440d54ff78d861bcc3d98ff6a2a72294561c17b0349294e3618a5283572b0c36186f30f661ddc0d54ff9811a40d474941ab82463fdc04681aa9fef3004567c1f9062d2b0e3618a9114a629c213fc5ff04fd294e1f886178b3a3c6a23cc8310b7909fe13f845108f2167436188791062426c56a44798d8610f457d8acf1486023442c87f308f60fac3028ac281171b0c0458ecc84ff11441bc843d04fe2bf456a808b87e21b0c42c887923a61fcc41882a308f63604046808b03ca294c8a9427f8d863fe476686170de621645678a4315da18fc3ce87f3011a1c1c13f847905723fda736ce6d0de54b064fa89e5142628ac903c1f9240d4afe182839f071d4af636d8eca9cbb1b0c72e4ff9a52e1b0c7fc8e5d948a2be456883f1011a39727fcd2971ff1)))) (q (q (ReplayFast.packedGroup 6 0x10fc28c4aa395960ff42d38aab1c463f745538aa3139a2aa2551cfdd154a2b644e68aa295b314041f585190b1610fc4038ee315592b06280921b0a312a964e68aa4954f2b2c2d38e231fba470c8888aa69557388c5668ac115562bcc56c8e0f15c92b2e2d383fd15953fe6280843f1d7314c428cc3eb0986146423b87f11009383e1f586d11c1d2c9e15f8eb895972b2c7fc8b2718ae304c3258be0964f14cc6c08b350a6636042f58b2707d62c827fccae71595383e707858a95cf3fe46364acb984230f487d8d811665169e8c58e2307fa2b8c7ee83050de221648c4881510c62b2c2d38ae89597498c55fc17b0719169e5658abf07d6468c4f285a715cd498e6dd8ad5243710fc582518b87fa462c90d8c3ca48706d407380aaa4371b1442c8815060a0e340bd921b18ad488627f89e4a43736ec609843f192139761cf8e5ca333006c01484048b4f13fc2d3518b87fa462c8cc520d8d2227922d3c6c90b4d46663628bc11842462429e903aa3171b147fed1891ff2218c8cc4ff9979631047fc85370bd53fe65fb83eb17953d561fd85cc98cb486c4cb4c3f8a6614dc29d899297ab1b443678b2c87fb27141fe8df907860e2a59ec0d324c50ff60c983fd0c6e007405084011da10ff60c989c51ffa462c7fc83e507fa17bc8498b3d1c462b8c5858e4510c60e542c58aea967b1b149108c3d167a315c28089e5234e14c47aa82f3241a2f5259ec6c5167a318461f92a518c94886921919f2441490e9039221a2023a9290dc5350a722f22903cc2121f714f45e05059984215044da4ff983261b2431b92cf0b9a180c10390fb1ff206bc8869058a34f2cf42988b1ea33f14cc8c7c5371795462e6fc83c313893ff60c781930b5a16ac8b38ffd1ff1454e3678b00987f30fc2808c1e9c47388c5638af30a622b82711d1531c4614f455e5153958214dc56c511f965214dc58d49c59bf217fc3864997938a265c29889b2911b015c44651139fbe0e22886c0f3234d43ee06490faa0b3443482c8498818f022c063510d892e06bc1c551018da21b3c5a450fb81a2440427d8490a0f703240ef50658b46190430a4e978d7e3a5a82cc44f09f53ff62bf8ffca06b3f7c1c74ff99fbe00ac7fbc18f07193f7e185830d00553f460ad852e9f0b06d407381de9da3490c24b4ecf90e6461488a4ecd8d8a1a4c6e64ecb8a7e052272ec6dd1d9538de25b857e9bf31b2431b92589bb709d43354dcf8d2e48823e5c2bf0f9644bc1c44d818da23a92642c4c71ced301e15f866a97f71b1459dd18b07712cde3688b4a95f31b3c75e4aef83f22de49558ac38d2639a254bc1f9148a2cea546c1f91cd9294e31a9258949b1b146ed4a398d8a463a50bc6c10c2d0c561768314938307e452249018d7e27345a348c78c664b3a423c6b7071120d688d86e08eeb1b3c603476f8db21aea045c60701151ca6368876e85f71ca48c3408b81160bec61e455d875a0e2217dc08b0aba0bea3b7c6c50dc517c618683888abb17d43628c33095f1b3c37142fb81162b8a0d3c3ef24a205fe83d883482331b0c8c4408b834e05fc31986fb01161574233408b82fe18cc318843d011617c408c8774835707e48b24119834e05fc04586330c6a18c421e88c708d2119c2f880d30d8610f408c82fb0a021dbc8498605108e09fc59392a5180d046621e8c45142e1dba045c1a702fe18cc3188a39034e05fc31a86310c66199421e88c708ce034c234802701160de4480909303560bec2578119138112be545827f17ed0bee542827f17e106ae36184af18fd022e1bc81a10356022c17d89c081172b540458afc82ff181c0bf4a1786e641623bac6050ee91e561f883ef175d1dd663c8c67181a32146e78bda82ff05fc0d38775223105fe0bf87950bfe31e43618b051536324450b8c6693d31ecc4f44a3998a628e463c47958bfe069c0bf8c790f2a314c51ccc9118ce30342808533143f0fc44f249dd8a620fbc28c417f8c0e05fa423ca8b14d62a5c6e78a708eeb12c43ba417f82fe1c1c7ef884690c31a941c6484782fe069c23384b12231207e02a84088edf1b0c4ee417f8bfe05fa325c3eb0a6217ae28089e48ad70bcc430456987e2395a0c2c2392579046629985010d86474c777887910e60a8c4328811230a468c28d85531b7604642b4856b0c9606149008846895f31747688b4688f7481c402851882ff11ec0bf81a7087a17ac50f86c3095e31fc55081f910f221cc176918515a236ec51c8b50895f1404361866506f229348e98eef25ae21e443982a3023221948c285531b7612bc0dd81850ede207c7f3864a949b1b0c62e853310e63a948c286d11b762d1c51cc17b1a21287e3618c4118ae31145428a178a6607e488649e98d260c422f5c6c315d62c2c5618873060a46142f5490188ce034c361843d1202277643991851b7605ec68a838a938331fc550827f182524065f88c4504fe2a12463c9c1149111ee0d3847b118e1e564018794918f1b0c23483df118e31fc609887910624a1a463c8c718ba294c5fb48c78a663a94366852488f705fc0d3843d13f22bf45758b0b15ea1404299847b15aa200e170923688f70fc428c880510661fc46c0847b03ea0224148417f8bfe05fa3bac4e708cd05fe0bf8775160a048c3618c79149a2a6a3bac5ff034e06843ca817f0d86314c63c8b05181a) (q (ReplayFast.packedGroup 6 0x29425fdc501164d22d635f8b8f14f6462437988630f6622d457181f91382443c7f38b330a8230cc4da86d90b4f08e42d348b58d7e462443187c9116a2ccc1da83911ffd22d645a8af3136904c609883fd18fe04c45fd8aa096872c2c5a18b5097f704c4648813117f61b044828b0a990b04c46364c158c6612625fdcc1517f530460898c10982b0bfc1c681ad18230d941904c0d8a16451a5fdc13111621b041c88bb1a31a2eaa5c4c6c1043d2df62998acb8d8240f2560c7d10e7929864188dc30d1e16fa396c5010e5a07d4530472d8a660bfc19281130e592aae360918910e649ec42788210cd609d45554a6194c21b9a2b5c6d10ad52aee52b8aa78a2e0c5a54fc6e114c3446c772482d8c664962394c3f107de2ec2302cb7d105904c6302813107fa3172302c6050262319a302c1310c0a29cc36087a91066494439446058c0a04c48c581f915e91ca63058a648c0b1b0487d927a8a331b044cf436d8e5231aa189c2f302420c4a098c13105070dc4759427f861a0e320a4c051198504c61fe8131050605245cd8c4504fe300463c836d18fa18145e78ff918550db657e86c52312213c5538a9084ff3054622414994c214641418a6102920db436087a910662aec13f8a9f0c0a29ac7fc8a7a84ff0db41418a61029204c436087a910662aec21f827f195218145608bc103f20fb452b4abb95aa30346088a7103f2181452b8bb514fb0fbc5f645198c0e323a1b6c13117120526530828302920db45fd8a7d13ae274c4da86050a3129f617f8abb14fa2a6a55dc6c110f2204455d860515962f6c5e0843f04fd2fee3038c1082930db45308283026231545f889bb183218140a484c317892986141813117f6298487886c1190a29c454d843f108a0fc453d4c858d820afc8858c851819442e360890515aa10fc13f8ae2a1e304c45fd8b89a4ea2a12530cb8914c22e445d2843f04fe2e3a5fdc28302622fec1b682ff0d824a445548a71153625bc53eca7d14f52fee1b682ff17122e445d2898d171e29f629a87fe85070ff4378921b050631f453e828307fa2e6c5488afd057e2fea53ec28307fa04c45cd8a7d182b30ac1b682ff0d864a1c4e54a7d94fa305476ac6c315510a0e378921b02620a0c654c6c118aa2a7c6478859100e2aec4828b0895770bfc1b689d7195230ea509c53502423b5443c479d82423df2141c6c107fa04c455d910b05062a6c53d87a910664944336c60b14d50a0e1b686c1057e49d437988730f521e743d991851066284c94b81f905062b44044922702f646546dd856709ca43c45a544e5887a0afc36086f30f3a0a0c04491070f5220cc52b861107ca13943365227871a06d41789226a52f2c14928860b159149d693a8aeaa2172aec3608131252e442c956896f149221e44088aa514f54ab69528abaa2170bfc885836b255706b419052a58d822aa294bc6c125232aa45424abb8d8229845d2929106da2aea948c13117222e9453086c125222aee4828abaa523263417f8b8f0d824a1e43c8811195332a47cc50fb83ea43ea93ac6c1120a314a931c6c12311486e3198e809557167430a4131832604c436a8ded0a1215f42b2838d08ca0bfc186801d248604fc0b3852a8263064c2848565251611541c683051fbe2aac09891d0a41b0d8c3754131826202840da48ff857e23fa8c7c6c503f23f5643c82ed10620c4434b85be91bb23743374857857e215a272c4bf0925135626a84e49953044c7ea4b1d83f232a2562c6070c792a3636189f593ea21e2533cb1d14ce2a345624abf82422a8a3ffc43f07e22afc3ff518b8d8249ea2c5c3f10b1643e687c85c2a2170bfc1c650fb86d61f7223bc4c508ed14664d28ff913310ff61fe851921430bfc7fec19307193bae29f8bbe9dc71cac3e64ecb9dd60c8275cc50b0415052636185350291383e07981de964f146c089835306412bce1b48f968a33180c28c436786ce3e5a325c4b708cd1466300851905fe46dc3254ae78a161aea4e2c4b108cd192e30089c50c963084325860115cd192e300851915e62c9c629864b18192c9e3008b2717e2315c5e283eb0a7a2f2e9068ebc967746cc3ed4b278d8618045938ff91ffa304a593c6c31ffa2f82579cbed187a2f0426186bf0a7a3b2c4e689b50f362cca429c2bf10a519b615f866c95d30eb44584ac195c62b045748ac4958314c45604ae9887e140475c8ac88c97192c5ed4ad9809e06d2565c4c31d9520ee3208c068e53190463144fd824228e21fec60107fa2c2c27e851907fa3f746f6856710762b8a27ecaf507fb0ff428c85ff1bda159c27e8c6d0d8a2b6227ec5191bda159c1fe85ff09fa1b14394883b8a664282394c6c517da2b2c61d44fd8a32064c27e92bf0e522cfa27ec6c509fa20ec1fe85190bfe37b42b38ad99926304c565c4c723212aae1d6838a907713f463645fd896e119227ec5191bda159c41d85fd15562b2c1c884fd0d8a29ec5c7899f18752b2e0c9838a955717f43628b95151631ac554c2bf167520ee28c8ded0ace0ff441d8aa909fb14cc27e4aa9907617fc5fb918f17962e545458c6b098a2c9a41dc6c5184217fc3d4872b17da2f0453d8b8f1876130c88545db90d220ec2ed4aa7898e442a552c1211f312a8e1798a388b4f0d7c8d445198c060ff45658e230b4e2aac5518ad3158e2b845748b030a02) (ReplayFast.packedGroup 6 0x188431284b90d921f2c01186ad102a22944b786c9102a16a431786250c4212e43e580a5246e231c148852d0bda172427d849892df16a431786250c4212e46898462920b0e8406a48a58f96064c452838b1f1e33b240ac62f0dda44d2011c38d0712064c1d080d50046118c6fc83c1246d1f2e04c82e3051d1ec64dd85391789169e00b802300c2102c21d40c782620734063451b84a60c7a218c3711121031e0988431060a292406387070c66139c2cb851b035e0e32063c8151536031c21888150b4e30dc3e58b0503f22bbc28b87b08f9730dc29d879b13a5169e21888150dba04c42d38af31919169e0638431102a169c482896f060a1f2a4b7c6c1156e07e443c916505da2a9a482c6dd02622bcc61a48158862031c40a890514f604c429d81c712dd241609889051632071c55d4b198a760c143cd89d70a761f2c4c64905920a167457181f9223a1a4c9144905860a0d4c2b54815886204c448288151541241621885a70dba1b040988af317564a944824af38e06494a524c3051ff9169e09885a7154204c42d386c1116b2eac5548c928b4f1c0c853451b892a24f4227915e886322d458c85a70a362a6c360859d14f629245288a850da210c22d3cb19116a031c09881c715e6169c55dc53b157625fa4b3cb430a6e14ec4b34b4394c6150c4b44b2f965e14dc29d8998965f2f04594c54313692bce61b853b13a522d658c88b519222bcc5854a4b88fe1bfa45acb2916322a6c30588b50d8227d453548b59482292c17988b496532c64063860b16522cbc5828bdb03f2325a597c60b15761b044fa8ac89653169c61b4b1d93b214e45f04b1985fe273c7654af395424b445a84adf8d5a2b1e0ad852a958b1b445a74aad83261592555c27b11a12a763a8852a89e3137c27880d4952f16743094a67857e329a530d1010dc127365308878818f2b2c06349c18dca0c7a3ffc50b24c20f8a3e5c2bf25c62e2228dca87026111ee1f889cc818f031c23d8131150e0c1417f86c10f961ffc62b850110b2201c28d8121038e27623ffc6c1148e1bcc3d98b428f9729e457089c1166111ee098830505fe2a1c23d860b0ffe30da23dc131060a2a1c17f82f10c1622d453387cb0a022bcc23d83ef14d51f2e3e58a8494cf2bac280847b07de2b2245acae3245207e453d47ff98a6140453347cb83f222d40fc8a451631169e57192d11665031e09880c70f962a1c54b87ff18a214042d347ff818e1f2c54b8131150e1ffa54bc0c70f9630f2543c5771bd91f2e09886f1158a4562063c7cb018d295e54e81f9160d031e06384e5839a04c2063c6c102623ff461e80c718a221cc2f5918507ca0fbc5ec84e114ae0e32063cc3d1ffa1b0409886f109ca1c1c3198ed718ae140454388730bd646141f283ef018e29a2543cffd187a139409886330e0e1bc476b8c570a021b0443985eb1d2646141f283ef018e2b1a272cc3d09ca2a1a482c905160d2a1e7fe8c5689cb14042724a5782f636ec21e81af09251f2e09881cd026222441b087cb1ffa04c47fb8a8714ad299e36089e507de299a543c8910eb629de2c8852694af1bc409887030daa22443638ff70b2e1d6c2bd838d20d206bc24983e5244214aa3e5cc37026222441b087ca902b0d8444847cb902a0e3c7fe81310daa2244378921b0d8e3fdc3ad81af0a4e15ec899906909260f94927883118762e3c3e58a7a902b205409848b587de22d240ac891038e072c0c447ff98ae1ffc609455384860d2a272caa117561b0464982bf1ffa315c42c9189100e20543e4851b0226154c0bd855709ca07d40fc8325161527361f78bb28b4f30d450f8c0a8aa744bc1c743fd8c822aaa098c55307fa3174098855307fa169c17f83051399169e098855307fa3ff453b89cd14ae1b7457e8c2b188a3b347528f8b0d9e272c2d38c74939b2bf452b89cc94ef1afc42c880714ee1e6c54385330a8226aa543cc2b17f6311253bcb470da21afc6e68a578a6630aa4e6cd81168d154e52b855305fe27345788a87060a2a5a4e6ca771822295c2a98305139a295c54549cd9576273253bca570aa60bfc57a4a57963a154c18282ff0262295c2998adf165e270453b4a578aa62c740988a57060a2a6c0fc91b11695295e2a982ff163a04c41828a5715592c9e3258fd0963b04c458e8b7d14f52c7658e855315e70bc45794b1d8aa60bfc0988305163a14cc5714b1d991e2b8a579c6c116392b0e56185be8fe71b6435d85b38b6216ca2a9c5530fe6319a55dc6c103f221e41768831157527364e08b288fe7154c4e681310d823084545887905da20c43f949cd939a32142a98c2115ea14ec57989c6939b32a4642855318422bd428086c110b227344038b27167d32a62a98ffd188132162a98c8498232b2c0984a578d822732518c35914571c2451848b59cd2295a396c39123191b961028213005515ae955838c8aa704c42a98a2b0dca3ff4849856b15362d2c4e08b048ad714cc35f859d0ad6241474b456b950a140435f8a490ad62942372ca2b0aa604c47fe909306ce1cb46298b3713a63044372472da12614cc2ce872d166a1b4445a911c9457154c09883fd186e28ac61b8367212626d459985410da22a7c45ac1f522f5154e09886bf212a22d2063c63309c6031c2488567087a154a647c6bf0f5220cc37987b32312218c7228d810fe6))) (q (ReplayFast.packedGroup 6 0x71c9915325a64a392c70a842704c23312992c41f085a385c1308cc8a6471a8434e86a50df21bf436586a307520eb41c682d9056a188434585910a52022c65b90dc92f71b444bd5321a62e1a7435192aa83a3074498ec60926394c7e36586c71c461b245ec81f91ec730a47b18c5aa63b1b1c553510b86be442a4f8c57b13e14c6e60e8541135926fe299853b137d4c66510812113ed443e1af910e95db1b24365853302462bb298bc69d0d46018c2955315892a102a4eac12113a94c4e01f9244a6230d94515530f8d8221e2986c39324060eca985c099052516fe15c85bea6131b048b141438286159272bc1f91585381672b8e04a60f037c94f530581da0762878d0f10055446e25d911a915f116445751138a123a92010c0290042006c8895303a5424a7a97cc6dd02ae14aa072c04301c91816280859d07e216f421f86048b3f12ec97c41ff84f6004c003878324fa1dec4c281ff0b3e0f9c78d5301820204142b052ff86a6354a97ec45507c522ce25688b2a5f7036403647c7a2120e4c3e352f9856a197a97bc02f011d4bce07e8186a5e312dc3a152a1a5420b12976c02f00d50e0e17c8382a5d702140418f468d5f079413a86aea393021414b827523911f5e823833121491d1e3eb8746a5d3011409f4c5981da077a611cc59184614cc63952e7801a21d600988749d931ecc76452e587b217f291fc62b247d4b8e37d828ca5b718d4146503588b215926efc5610aca12dc1ec890520692b0e6ef868f1585377e6ef9186a513037c944806c8e9301543a48220a5b3015411052d7981600ac0968320939b1b044e652d38d6a15842b283e10bf94b463778e80a58712dc231496ba58625ac2998968a59f29e4544853512d94b0e2a0853b14e520662b7818724022062428c66910a216f2960c21524fd4afe22f855ea57b1434295435186a2466a93fc3511aa516fe2ce883324fe16fa82fc6ef1dad184e82f8612a57301547664f1f89023c7a956c635259d3aae14c8eaaa5570dfc29252a58362066294bc05925854a4607182c9099e1e9e3fe87a6a51706fc4715287895649e293dc49f24f149d625283d50821352e21684731a9549b60838066a4af12c42408645015200740268cd708c91d5e0188756a4a70f0c37f524f837e0542922c3cf083e145c1f95229a09a0cc4855522781be01b2912c273011d3f4e2d79206925b1b5449692d31fa61b3470988f2a44312b40f1887ca42310f430f492b8a66384a493c123147123ce945892b11e6249c906c6cf1c5939b635f8e6c91e7015c2fc88f2901f203c8c34d6b8d6e1aa41a5470f80661c3c6b55175a2ea01b2904c847240f18bc310471f83c61c7c5874def893e37ba6ccc29d1b3135ce0528d729fc718ec7f1498581b626128f3c62d248946c63629210a34f1b5c381920c8efb03643be474b81d61d2a8cfc05b2449329614f8ca49aab04746aa489d80b6227243ec5d910fa09428cac42b006a01aa80fc08323cd011e02391969cf7407c09842e38d8639ea169c2e305a603528a9c11d1c15451e022807ea25f048c163440580a6101288fc30306411dce3b982c692f725ec8c343b7857e0eda7edc11b1fb5446e1579326a21f01f4885c15702f1057e7e38efd02be3fca4f0d085204e3dc44f0904ca1f7056429550f1976e3192853c1571c321ae41a450958d561ab408840e581ca02aa001c0db000541ae11881f28bcf179c35d4b1b9afa035255bcb1b156d41a6029813ea0cf0c145734dc39b862eaa818c50b07c540861828af295cf1b74573501da4da1a2a5f1c54117c54066328862084fb09a413e47698aee37aa1a7c78f069e1da27ffc6d920613ff665381de9ecf419c90490189d471bbc7514f4f9e9e41ac7b3827920413d3e7a7827504f63d7a7a7cf4f04ee4072751cbb71fb91e263c780b71d461e227fcc13303bd22960c888a49fbb142492b4f8f855e188239ac5eb18ad0d3e1a78734926700ec4994f8b85fe0c82775c10702b50d9e17f83669d9b0f640154ecb85ca0a4a75cc4d90d153a961ef84629637447c29e8b1a9d2f1b2468986c918ca3ae23d7c7af06213a4e1c883489cd31b147ee4e459f1e2d8a6f6c6b725c23e5c190812f02b5373615a8662990b32145504dc3970a0e4c5a84d8185fa0d32689c2fd24ad2c7e2888191163e17f42b24b1f8abe1584232819122cd2c6e58b8b1b0a662c7a5c0c3931701330e018806a8c2b208430a4ca98696042c35d4ca781960eaa647d085204e09d48384b03956209a45814c85992209a45c24c658dba40c2608c12f0055298e532853314c5302e180830300552fee35f91011b992ede1838bb6918f019406788c697b329a4544853114f12ede184802a971312cc27a4b7d8362110a5a7cb4f132215045db4b4f8a7614cc4c9499798ca265c7758c1e8177431c862904d215642f477e90cd20220a9c2ec81b9017524b648b894f0a6624b25a1c6dd0a1a0c2435d4aa7954e2c668cf920695e71b748d44aef82660c9a55dd23d0dba1ae41a34ab7a34e2cc2553cbe1187a14c4636498987262622081c103020a1aea524c0cd03bd25be0e180d48ae3079c2b8481589862052463c06307560d12452c5110ac117b68a99186804716a43178621004617b40c9838b056a34522f6c5ed12dd20561f5853121dd17b631780a504220a42011c5a90c5e) (q (ReplayFast.packedGroup 6 0x1b2436386bd0dfa0ae4505898b0a7e15045df8c29187217e4618859b159a4b3c16e8b8d077223743e484bf098e20bc5f585bd014a4692566c1f9144b458c7f7498b83a20b0436486c7135626cc29e89910bf226b415c8e571fce25a443682dd0f9e0ee44c54a0b8d921b1c1708a0b135626cc72b896894171b1c2cbc53f0a8218245df42c1a62e0b040e886c7183e26a42a18b4f0bf2165c60e42c183a20b044da86c7187a150c5e042c185521b2436385f9185630cc4b98c3d0e46395c0fa82c114f525ce0e5861685831bf4168828c855325cc16082a90236288a4b9c1d10d961b2445086c7144a2b344b9851714152b9629e89910bf212bc4d64acd83a2289409189b48b2f1b3c2cb4a258d961b2445086c712ae258469985170bf20ccc4ae4a0b8c0a3552504c2d70795185e37c89f101a9181636586c712fa17e4199897885831b1c365853b024204744fb42a98d962b8a0e8c1130c2e0dbc0e8807d038a05e40e782a90c0a1be437e85f90492090c1e5828d05621a24160823a8c0b0aa430b836f0226074403e81790df20d0412483ca8553074430b836f00fa07142fc81d30d960aa416b826303ea181450485331452048c57a4a098d8e282a302c6c7187a28943918c328553185c98b81cf0d3a1a8c06a82a9096e1492154c61706de074403e82a904c61be41e581cf262e03546be81d100fa044c30b81c506de05e40e981cf264210ec02a83e503ea4c5c350869d0dfa1b2c35190dd221e14940aa83af0ace33b40f7861f00560fe458b8a090a6628a45768123159a2bc43028ae494131b1c3658b0b0246282258bd165144b1b2461542a98c2e0dbc0e8807d039e071416e83bf2642044c0bc931701aa0b0420d815d08760aa41ff83f902aa459a154d31701aa126c364869d0d46096c292911b0afa12dc0cc8cbd006201bc154873085831b2434e86fd0d46006c01480a70a4a4c8425b93150875074630b836f03a21b2434e86c70d46385c30685cf144a0b0465e8d671c4220042924a258d3a1a8c0b6852a8c2f289430b8075162e1b2420483d904c20f340e886c70c1a0964127825f0b9e363c6db8df51c2e386c0f18299094a089c92e8418962f28941308b171c2a107c70b4b17944a2c5c1308e14962f289430b86a50d8e1af428b8bbf04c2093c579921d162d3866216842f1ca1289670c8a249c9f078c71cc299044d386634e86a32389289670c81d10c2e0b040ae8e390d921b1c70a860d0806173c70b84271ace01bc710873108fa289271cce1903a2185c160815d0d921b1c216806f0e6218348fc85cf1b3e385a70cc6171c6a386465e8caf03a21b24363860d0b9e093412e8cb319720a640f182270f161f8c6628cc9264a367a70cce35195e074430b86c90d8e18342e7840308da32f4126825d196632e414c81e3044e1e0c3c5927d0fc6261464f804f1c32332271ac257197938663648e19083e108c6628cd10916100a70cc6c91b3e105466283cd08110b0636486c7000a00c401b803f007a331464f8caf0c1a100c738824304a6173c2458cc9199a32cc65c8cd1094a0a6421182c1082d36be2c084f89b5747e43e94d75a48a4a8c0374b5b893e450c93a4a2d890a102a43ec48b2569185e03e841b03a20574089869d0d46185c7c1852b02de21f470b8cbd006201bc398873323f246cc93a8e1b145a33dc5ad8d691c3249b2516c4b701ce3c7c80c843a90fb3e0c089807d0c2e106c3518517145a001c0028031006e00f46648cc5193e32bc21980e7048633440ee8cb3093e06bc6ba887d0aca350466e4a2d8d461a74295816f00fa28b465e4d75896e12148ca4d7181ba49d42388daa945b145c7c1861700fa106c0e8815d00de1cc439991f924fa28b421d8e4b01e612cc69584f924ea06842368e4f1e3e33fc06c8090945b185c0ae841b00de1cc4351869d0a5605bc7c18113221e1a8437e8433145a034c066849b0afa12dc25d81dd075a187c0d082a9035e472c098827310b633da154d1f91ae249d42088e6f1cf238e46ba800d01c20aa40dc92969ae3016472f8e5b1cd638d46b880e1055206e46d74a2d8d461a74295816f1c2e01f430b815d083601bc39891f9086617e439d87fd0e6649f4351869d0a5605bc089910f1f061b2437e90190196035c07380f103864c8c994840b08da12549368a2d1a1635e40d18090945b145c35e8d67093e133429990610d921b1c3658afb024628b2994d275079a0f64208849f1cdd4c8e00d8055263b08ec13150198e6247e420d92750226077480c8e1b232b1b241ec87430816156c56c5019883628942428e19910606d2512d1f924ea386a33cc1bd11c5194e07091948c2f185c406807d1f0616440ae869d0d4614ac0b78e171c4237bc65e46178bf2160420d815d0226152488791010b2f1af437142d988e232620e8d31d03a6182498e81d10d3a1a8c98b859701aa0b6429245978df215ec26f859685b34c7470c86c70cf2406416c8653038e185c505ca3d0d8e1b2c58581231879282636486c7146e28b45128a210c0a285230bc6c90c2e28246158c33259a2cca504c6cb0a6e048c56446178d921af43658a230a2e14dc50486171415406635086fd20310b6637c82d90dfa1a2c2c8931c8cf31a7435282350cf1386698e81d126460d7c34e86a50d464c5c70c91a90af60ac406a5323a63a) (ReplayFast.packedGroup 6 0x198c79b45d38c3a174c35d45dd8aea15c4799810b0212338c67085dd1b99198e00f857501aa035c2ef8f2b048a12945a791f3248a21c474545d3868623a22bacf370cc63cec2ef8f2b0ba63cb424d805d020e3c9c04182450aea3d0425d84b91e7e3ce40dd92ce8edb499493a457583ce126c0838f27048a09442ec878b1a5a1f8c0dd85751e7e0f5425b8f388cc7174c796849b019a15c479985df1e56041c793824519fa12cc79b8f411e7e17640dd8d2c8ba72d3c74580df045915d624d9245082515c60838f2701ee15d42e9876d0ae212ec25c91a51e7d15c62e9876d0aea20740838f270bbe3cac2b885cf1e6e3cb40dc824501ee009c0f3837d1a5a28cc0c684a50f06152c79c8c8908d6183c13845718aea20740838f270bbe3cac084810b003e035443a85710cc5469679c894506fa3cb22b8c05d0c1e15c4796487590ea3cfc2558f3690eb338c6708f37093e3cec43a84a51e7121d633084eb0f76148c35d45d38aea20740838f270372177c795805d010609142e993030aea041c79381b9010609142ef8f2b00ba20742e9801f093647cc06a481d803e035c99680d5096a3cea2bac1071e4e177c795801f1e8221d406b932d01aa3cec25984b11e6e3cfc79c854f095220742ba48759e82041c79381b90bbe3cac02e8083048a220493492651e6e176443a8418910312b479b45df8676177a2f3c2492349177e0858109004a08ec6708ce30db2177c35d4245852a179c7a08025266209142f1823a848b4cc41228f2f0536471a2f3d331053a22022f2c5e50bcd4cc6795829f1e59369e1578da6913b2274208532fa3aa3a42996c0e124394cae20e8d04a653037c90e51c7a38e3cca90ecb4f1d15207640e87de848b0914798488184923cba116cf2f001f0974798400b837a016c198800b24d20af45e9800f0459002e004800b110145de33380e3052a0ac47958f2d04aa3ca45199177243947668ec806ca607127c79b524182b63c925bbc29704ea4c0c5bb924098cb0ac46718ce1004a043499486bb18ca1b6411d5329804a0ac42f291c7047534de69b8f30a6473cc411f8f28a6431f7c3f0916b23aa052c0078226a62f47641155315844a4764038515796aa455a6bfc1e30532038c25d84b91e7e35fc79c52cfa4d2499492292749aff021c24f805f248a49d43f0926523aa49a411281bf03760ca47928d7f1e4d4a8e9228f2f01c600cc036873123f246947a084b924ea3ce2947c87b0bb21f848ea9276a4bb0384036524588463cf290ec27505910cee19d8f30a3a712b420b51c7866e3cc2696c0851a5909566ae8254a38b1764256926517a6104c00982509abb038c15384251165212e13a884a84ab3a2c12a8f30899f11b42678f33037206f47938f2524da072c44144cf896e02d40608ce319c233d46e69253075619943078379099e3cb46ae87f68313062479851a59e5e0a7407184251166467e7959195849a3cc28c0cf3102e305c48a1ce8b1e1f109c79e41898eb605bc0838f2703723ccc1de9169031130fe1288f36969f0984798487b8bb20f3c25684188bc321ec94791c68bbb17842ee49a993523c3c21290ee935310742108f20932f265c5a78c3f0a8614f44d4511180a204ea86ec53b0a82306a5d0c63505c21f125bdcba116f60e4c5a44cc7968e2e6c1c98b7494b729441c98a5a9313260c4c4898c95172e3c5ca8533175529065508a8b0a6629ea501c29b198d277e5c68a0302462ae24edcb5102462a8a4b4c96b259d25960fd89b492a7254c4b289df0242276a4b2c11b023a29024a9c96912a6048c4b25019980a31ca7d6c0f9233d2bc60428af09db706cc7354e8180aa102a73cc0d91db539ae0258140945b013c3648a2c9cb7014c0a04a2d87b228b250ec0e1085e134c95b806a93f3005465149f387b210224b1c71d113a0044208495d92ba287409089f283f7258c0fd89f89ca31adc4744e1b821a065a077c0ef228d35f628b841f1321359e5998b6907262e3a6aac01b00521022655c5a31f59307636d823905fa46a2598c4c70b191f1e15f87c6962f44448c0910895e30a848cf479784f209dc7d146158d82474a13ec27d04d218543cb421f8d8a087a576c2691ecd2b961ea84a508312b361068aee941718d474049d5804e143c4c5c1970ac925de18691de922b0a44488c0e901511f16106828c8f4b09242f44605897232d22cbd26f1099153636386cb160e275461c44af81da32c2206c5e90c190f9e0d08d7083d3038406f8e02829b03e40a641d183c607a4188411f890a4ad203dd1f91015005600a81d10a2e01ec090811f0a6e1af44cc85f9095e27421dcc59b0b7a20cc20642c180de0aa63d29274823f1b1c4ec4115890203ac25884f680f71b1c3658b0b0d961b2429b853b12e218144bb40158d962b8c36382c1002a165c16081d10d8e1af403d40158582074436386bd002a01ee57289b2802b1b1c160858107724c5c0e8869d0df21a8c0b28115023e14fc2a08bbf187217e46188015197a10dc127807b04b2316470b85251c2a36dc6c783cb079e48846768e2e802b1b1c3648c290b36244448a83b90582160415481d10d7a1bf4130824d04ae32cc65781e303f24b3c1498099014a06bc0ef8beb19560ef41ac906110e6131c1f38cc1166246447a880150bf615343e2857487730b042c082a903a2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5c411f8f29253e043c2e78417095a17720a7c14f1e6d08b601a842b24b90626005815d02b60cd479841478652002c0ae8147248105462ec8150829f2d3c7458f0f029e3cec11691951e560a645a78e8b265222cc0a8c1511e81053e79691951e562d3c745822d0532127c994842510e2173c6ae8f41029e062479982b5077611ac3448f2488d7338c67081bf1e7e33d4226c67510710eee8ca8f2b010a127c5a78e8b084a08b414c932900b236220c4d1951e56079c042849f169e3a2c212822d05324ca402c8d89093e2d3c7458425045a46547958299031208943c592050e62489c0038d62831306f4792832903110e7613982c8867b10cc19bc47d09ed0b36212925c85671dfc39c425580664762122c49f083a32020a7cf371e560914794814f1e82357490e42458532017c996849b04aa3d0425c84bb1e723cfc04383d5248a47dc00581bf1e4a2d3c74592750fc21f8c8ea873b00e215c40ae8244829f0ae46bf92a31d15043e005810f0ea63c92087c73119d60acc799920f037a043c194814e821f035c065810f260647ca159c0cb047e3ca406b833704760784155cb771e590a8601980d700d90916194815a83db16a42e64151801e3cbc7988f3d265219dc25a82451e5a1cc467581ed1e560acc0a84245969e3a2c0058ce319c20914038806d19a600b401a80330eb63cd4794833d066a10cc2e48cf8848b109c79b41ed80164814519844b0b9e0ca43ad8f2506623ccc15a83bd0cba183c65241518bc6090c32e8f2d1e52183c891410f80b207b47968f29010a0a84019920a82170f5420c405b81ea369a005cf370c3a3c9c00584ab094a127c79f8f391e76156c899400b803e0e7479f800b02a23d0425d80d523e6002c0a88f41124a0e7479f83bb021e3cac79b810b1e4a016c122801f169e446c9228e8b1e5e362415587e10fc6475439d8575028e01c2155cf37021e3cac922801f02a23d041ce8f3f22363cbc5a78e8b1d56173c0858f25048a016c00583bb124a36240de8f3319ea19c425d80d50c3a3c9c013927508223ce4009855b099e118a0a8c00b073a3cfc00f81511e5e111479d8f37021e3cac1dd8245169e0b320a8cf37021e3cac1ce8f3f0016007c5a7837f1d16357479d400b821e3cac79b810b1e4a09141558151089a3d042ec800b1e660ab47978f2d22ee28cc79d878b0fc612a443d8f39225a3cd20a8c0d3021e3cac1ce8f3f1e6e042c79280f7016a4cb49948f3b1e5e174c15781511e823cb43b185d9265d11360878f2b02163c9412280f7056a3ccc79681bd06621fea155c10f1e560e7479f861d1e4e042c792824501ee156c79c8087055611347a082b51e6606f472c444d8c3a3c9c1ce8f3f0ab63ce42a5810f1e563cdc2ec844d0c223cb2155c0d3073a3cfc0858f2501ee02d499693291e763cbc2e982af02a23d04796875d228218747938f370a96156c42f8f38821f2d3c745810f05563cbc994810b1e4a0ac479981bd1e5a0214122869e821f0e7479f861d1e4e043c086810b1e4a091407b802519c633841dd846b1e821794492823b06520af40de8c651e6511ae235824f1d16179c79b446b873a3cfc00f837f1e750eee00f80d7265a03542598f3a873b467c3578f2f1e6e1e847a085d90776042c792839d0cc6177c19483311a6e3cca1ddc10b1e4a03dc1568f2d1e660cc4235924e873b1e847a086af1e5e1874793810b1e4a03dc1bc818f07760ab47998331073a175c92743bb8d5e3cbc0788f370f423d042ec810b1e4a06fc122801f0cc64cb42ef8f3b066245fc7998f311e720eec42e81d702ba4c82331cf370f423d042ec810b1e4a06fc12286628f431abc797810b1e4a06fc30e8f27048a03dc157881d124a1c7415e815d06520cc479983bf01e20e9c0c781d68d5f4874994892502163c9412281bf0d3f03dc669871c8cc736cc97384188c3b042c0bd90952579177e79b810b1e4a03dc00f80d7265a035479d84b309623cfc6ad8f388bbb178c7a045d382163c9400f8d0d01ea3ccc72983311e5515c62b8806c8aeb489c2b8c005044911ae8f28e9082ab0cc4112410b9e6e042c0aa8f4105663cac2358f2d055e3cbc15a8f3308963cc419481071e4e0df49948109071e095c794828b04ea296c357446b821605547a082b31e5601740838f27056a3ccc796837d03ce0abc79793290ae2034c041824501ee009c3c18bd3191248049348271031a1294307846a82ab15d43c1810b02aa3cbc1558f2b1e5a079c61f4575820e3c9c08581551e5e0ab47998f2d06fa0aac79581e70ae2034c12280f7004e32249008271031a183c308846b8a9611ac79c41558aea3cac5a78e8b00b2041c793810b05623ccc796837d2652032c07b88811ac205540d0869f26521abc991457591024ca490e857100ba041c7938083048a49a479b8f0f238915c608580cb020e3c9c122801f016a06ec0dc8f3f1e6633b45a782b11e823a2c7958f371e1e22ca085cf3702163d0400f857501aa177c795824501ae2d3c8f982cda48a22cc745410b8ae23ccc083810b0212338c67082cd0d76056472842cd8aea1874330866519c2338c0838109021615c479985dd0ba63ce400f80d501ae3c9c12280f706860ebc1d6837907620b6c79782cd0f4248044a285231e7d18766708ce3020e042408585711e6617742e98f390b9e) (ReplayFast.packedGroup 6 0x14ec2a18a0692cb0eac156926a83f707ec4b28a2302362b8a4d3c6b70d6a15560ac811084d7005c00f806104d50e0e0c085010aaa0e0a4bac9fd02462cca135c14102f1083e041854f094e09aa101c203041e00aa3b9ce0b1409197632e89a7024625d20d2c18102361dcc0d249b3949a350a4bec97d2632047408d8ae092fb26cc4b0812312f9382e1c989fc89fb0bd427e4be38a762f8a3b0c0f30ec132966528e0a82ab0a940aa433d89620cf24eac45513a903ae0759256963f009458f40c78b76031a001c1b900053c2e25292b29d97127c9954eb58c76417a1d3c341074d0d3e8ff834e959b0da45664eab81b24bb2754c2e525b53a8601792fa9d2f05b462c4e9189623c7a745c1612515396631a8eca90e306cc4384e53835a21d2712c08125d521f6075887c8cb71b7432d404780c2011a654c3091951344e31a8290963f006458f456b85fe15aa5cec019173921563658d128f471bbc7ee47838c6640023b2c76511c519f607392b4882f039c33e439d80a2465a122c3751121088e13b92f6822b078c128878b0fc6176425682231ee2045420d84168447078c12892050e62389401c82cd1dfa045c12f9084822b078c128878b0fc6176412290b517a61e8c15381f504460454862848510aa421413180e30cce0e74072411583c609443c587e30bb204543c1805f07aa4bd477e8e5324e504560f182510f161f8c2ec8081010e00344a18f71218a48842f785f5083604548638245216a101e02783d9090a101a729d16f02da3f1c7f9803d01f21c4a42ac5d924ee48143988855000e0b3472948558bb249dc3c587e310aa394e12f8efc866f12c419b43c187821bfa4d4c55b22bd1aae3558ea88aeb15d44d484270846107c78645758aea394c21684291e25394e874842f1e1515d62ba90ea9ca34a9c85d4e0587e214cc7024e498d7e21e475e88310d1e4922722d0050dcd27963d489e510661a542de4e0b9afe04c26d9c63b24b63f7a6d3c6c920c5161e29a85869b3b12ec32f4d898d86454a6bfc63b24b1358e36492949abb498c3e445758aea43da6adc63905ba39222e9c7090ba5350e09181a48e4341cc7b98277210d0bde6458c930c8232420ffc08100b20364965411783c6017413d803901021e0c0ff927d0ef61c4c39081fd05ee045c51c4bb98d821b0c5dc414388b2050c288813b00a6012c8f34d378e163b5a696c0851a85343607881de9a0314ac07f8ac699fb4994682435786ae354a671c31f0d5a1baa670c6c31c15334e17e8e96994b18b492c4c81873e0c1471841ed8c5607b2336cc810cda1604520480f8d9e203c3344c818a6229ea3a3c03b07e61d1c0484c658d8a3f525f4c2ab0d6a40d23cec6c50f392ef61f782e294271b1450947298e9e337a33dc729177a0fb45f446738cf619cc37f4c3f8036009409d4b778196075a5a7c137025e16ca4d6c05319f125e618e91de92bb25744d6811d024625e24d6c9ad02362b7256bc0e70159296e0278cf881731f6c3998411017201aa1d3c2b1074d28661c98b8693df03ec3ab49bf884224924cdc4a723c12516166849f253124966ce9274846308c457948e984d24192440c105229921ee1b58f8890ef012c954487582020662438c0e710bf012c054485d8e0e1d4a428c6d9047246a40ab91cc9073034c1578ebe906b18b4963481d906a170a3fdc36915dd1e8631782908f3f131c334477f8c6638ea10cc13704311d6e31a820f22051d4e3768f4c8c9b19347e9474d8ca2340239ecc0b06491c7e93f805106a10d5617e83551c611abe3488e0a8d530bf41aa8af28d3f083497f46638c760a4a10cc2191c990ede15f83b71dc619aa32ec65d1432046c56b465d823a04844f7461d896247722f3c9bf2635179625b80d48bbf1bec1e5415f82be177c7ca81651d69177e0b181611d4117764cd899d0a66268a2ebc29d10ed174e17283ca8aeb26a42158f148ae3166c42844cf8e7a1cc43cf884d25f6131416444a985e63f6a235c74d06211056378921507550eee3848ed6867718bc31243358b6e0aae22c8d448543032488680f32572125213ec62d0c7604c211fc6fb0922125c07580a683131adc354834682e319042d1827c82a324b4722414f89420704414414782024a92087c0f906621c7a009c6590cc212e4312400f932e3f1a005d19f1e62002c14c825d1e5d002e0058f37029e127c8f9400ba33e2d3c745810f1e52078c0a780d70196004c0058731240a0894194814719d6003c1558f2e828f043c79481e300161cc49028225029e035c5a78e8b00b2051c49288288017043c7948b4f1d1600cc005814f01ae334c034410f84ae3cc2009d19f00163c9479981bd029e035c5a78e8b25ba2d3c7458cd30017053c0788f371e5e043c795829902e21cc48fc92050312002c0a8822700261052005c1710e6247e40c48f2f021e3cac14c920500163cec24f841100260894194875b1e6106265a7914282e32d3c745814f01ae002c0b8815b02ba46040384171969e3a2c797810f1e56053c06b80c90016338c67083290dba05c479f85211e7a109c150806d00e23ca401a818903e2455c79a417185322d3c745814f095647cc92282cd0aea001c6b1878a821f002c087833b02b5043e79b815d029e035c5a78e8b021e1cc494f9322821f0574797814f01ae2d3c74591f91e62)) (q (ReplayFast.packedGroup 6 0x25c24a480f908e0cea3a7c0af246a01340f6458986d21f72221c4bb08850aae31684590556188c2d78cf489ef387435a82aa89531f3c7da43f3977e11ec5e643c7802e144495f802a878b005c3a743b9825a0dc600b89c084d73b7c7718c0682a3026419741398c5e1bfa064c1ad03ad02ee0d9813c80cb00e413c81e5011e48e44374061802e04dc6084057802e18bc197805b0c45005e05d801706e202ec7598016803f180c20540178176019402b8253019202ec0308365003e005c09d8326819f46dc3064061802e007c06481390176018444c88c512263d041ac8abf11ad018603080c900ae02ec445888f110e0f14067406180ae005c00f80c90272018208cc2a7140103461e783f280c70f3c91040618176018c03083c502bd032605d836f00ae094c47a80bb00c6473c8bd405780ae02ec032c1cd02a1015e4a780570d920ee405d8eb101a2032430185ff09ee13ec31b913480af0f1c1dc84bf01760194030801f002e015c0fa814104d6221c13184a906b218242fc88c7230e218c4178119117e22f444588c3118214ec475929d0b12203a08cc06103ea019413180bb06b204622c4d28f1f9d04668c388630f5a3eec08c88ce84d702ec031836f04d5015e1e38017003e05041dc84bf0176019403180610b1212a41b7825700ae18242fc88871d323e8c7cf8fa71f523e3406f829902c622cc44b880f1129162600b801f0282018c030826b02be221c44580cf111d0f1e1dc8fcb11e6018405d836500ca098c10a83b9097e162444f8937122623e42989247078d1626479806101760d94032826303ea085425f88bb0bf2233441288f316c6159c2c448259046209441788650dc214cc4848fef121522ee47984bf01a2032427d85f511a622ec2c648d38a7a14cc47748bb904a2194411839523461b8447b893112161a444ee43b991760ee48fa80bb00ca01841b2860304c623340fa88d291ab18b469b48d380c210ec1f28b79127123363669281118f1b4436785f911a922ee1dc91f51176018421d83e50c0617e446388be91770ee48fa88bb0176019403088cd06b2098c30181f5158624e2466c06108760f9430185f911a522ee77883b9a3ea018445d843b126e17e449f889f118a0f941dc48bb8c0647d244fc6030bf224dc49f80bb06ca01940308263111b07d49848fee895302ec02b8f4306de0d641b2888d119a22ec29d86d10242449c2548e9b11e2227c46d8a8702a123d605d8063038a09aa1ddc633077523ae0328eaf1f5d23669028731244d232624f84109137095c72640bb80ae02ec4a085f911f50c4e21e8cb6817748344a7860b1192483405d805723de0dac1b088cd1e863dfc02b88f50d82226c44691610625232690686030c0247ba44dc0bb06be232444d80bb06ea244a464cef111b1198e0528662914f42747dd489b9136236445386d100c6149c0e38567125623ca453c0bb06d2236444d86d1114e461c43187ad1f762322453c8a70246232244dc0bb06ea253a2e3c0b500d50e0e0998f8a817702ec2e3888f0706226c2e380c900ca018c79a81dd022604cc45e892d0a561aac75688ce91a7234c19988d4918f0ccc46043838706226e79e894e8b8f3cf42e3894e8cbf166c78c45c78176226c32f88f307073cec79a85c70266018c463852711d6159c1c885771ca63a9c1c148c791d625ec46c465f8cbe14cc03185271e6a159c0898dfe8cbf160483d45c780c63cfa067c063061e34fc4798f3f113502ee05d80ce8b4f48a47f940cf82ba018c030801f002e04fc0af40bb8d9605748fa8f3d1d620324031806103be075c7a08113035a02ec48991cf0ed22d8c18f891b1aa2164c0fa850108761bfc1f285cb0a3a43e449b40bb918e0ca4064815d03ae3d040d681df0d9647d475880d1019e01940308b631aa2164c1d6843b0dfe171c2d3877f0c5a361432f80bb0a76245a463c0c902ba075c7a081ad03be1b2c8fa8eb101a2033c032806116c635442c9843b0dfe171c2d3877f0c5a36142b5865f1a2a231c05d853b119d3d06031806102bd3cfe0e3826a9e7b182c8fa47d78fae3fd279dc0652042231a2edc59b0bb52b660298ad89e730e341c586b7060a2a049034f378d82418279ac06100c605e2206c24308193cce06983ae985f009c00f8f0d197e4bfa4b1c0e3185d227644e8f6f01c63d8244ec0db01ba420a006c963001a2272798c081010e3d22752c559096e3a92578c0f915e11ac636e852b25c21ac435c8ae69e5f43dc33390969e5b1b043618c2895cf2b9c87843f78a2e00fc1fb4e678dde1aec288c5110a1e00aa72dd0cd0cce4212269c4a30cce134a578c1bd15e1386e7338e5b0b992fe619d84b9240d0446288811096df06f41988b6f02a92c360418b0c97cb0e1c70d4bad975a2f941f78bf89403036445947738ee62802532c5370a662992522ce23148a2ada795c1f91f6514a628485289e5316d422f86268f2f1e5c0054f27987a14d46364f258af2158a78fd16d188d3c4e042829724d104568669027218e42f408a904c9e1f3c2c8ed92749e1b0d4c8cd4e0b87e2290c84d4711892a1c442484d438b36492203cc07904c51c7606d871c949b1b041f790609453131c337434982ae0d7c1a449238d7e248a511c4b509f5247e51485331445237e25c84628707237c46c8917114e247c1c98382940b) (q (ReplayFast.packedGroup 6 0x256a173c63505ce0a32532c63905190bee36782fa94c730b45f38d43177527ae32c90cc92831ab46d948bd917a25044f54a5383ea19aa4fec6cb1c75242e069890a9167036445943b985fe0ee20bfc53302fd27be3778bd089a7038c269422381b2088a46ac6ed11a9274e2738c14937f009c58f494581063cc2267c6bf1e590a8606e84ce821f0174087409b81360a823bec05922e9196e013865a8d5f00bc3be468d8d1a1aba459c03b1a9520660dd8818908310944a247b7806a26fa3c2c16513dd0a9e15388b28bf71b142fd475782ca1d5a2bdc57b17b11d6e3838a528af7298c532853d14e508de051875a830b1e140c28369243e1edc106878d1f121ab435c8acd0d3e17bc2fc8b370a4a14ac2bd890f01aa08dc16882628f6f06142f7878506d23e2435b85f908061a7c35686b9243e04d459b8e1d206214942bb864a8f1b18ec04e8f108f0b061434f85f915ce416c71685430da2260a2f5cb550627014c20542278f0a089a0c2c5ef0bea06120d3cef1156d06160d38369183a06120d3c1850db60bf411c83530696069c93f8b9d0bd5069e0c285f9062506160c28ac51c5906160d382fd04720d4c57981a70bf206122f5d27f040a1c7c1a888810e3e0bf436d835304720d1c2d9923d0b3e43f20c2c2fd0db60d4c11c834707220c4c93f818503ea17ac3c686bf1d7a27343498a9116ea0e0463c478d8a86272c8c589d28bd7061493f8bdb14d62d7c191826904b21e32189c2fd0db60d4c11c8347082a0c4c19187dc86270bf436d835304720d1c20a924d194e0c4c191c2fd0db60d4c11c834b0d96056460686e486270d4c191914704c5069e2fc8ae71d36069c4fe81d311e62c5c42087b707de2d2c5898a510bd60c4a4fec537108323cc5b48c3714f62ccc13487c703a62e3a0d3c5f9034e2b9a189c269166a0c4c42047b78da21b84431886d0f6e1f3c54d89fd17491ede3db882f24a2396a0d3c1a70a6e2ca274dc5f9166f2b9c58c81a79d7a1a443688b371666069c5a34e998a7a150c4e34b818426014c19349fd857e2e041d9488b9d7a1a4436889831666222c4fe4e8d966e38b270ec36911de3872119c23303e52d3e5a781309ccf16c41fc850f25f9396e61b8b69171e404c53d4e1d921200941b84dff8b6240c21dcc36907723e2a6f4c2131d19317e2998c5e9bcf3fac0b18ef297ab0a649444b8b90ea0e3250fca1f1d792d065a08b64943f1a4436886cf17aa287c5914b419656309453a90131715287e50f8b409bc730ac29d89ca967330cc29d89d095bb30cc2998c6288a3114456e4b2d967214cc5964b17962e2d1a4d5d0dd135535466a88213040a34fa6efc5671af536ce35c8303158d361659f85331665354618f8327026e23ba69fc06111de0c82358c3010d6116ae2d5828c8ff708543fd4b9b827a002a58bcb9b18f22a445ba8269162d2ff61f58bfc91e70da436586f105fe1f747c58205042604b42d9876e82a7073c478412b8a1a23ca088c1530256044210bc21525fd081e10b8207005534de082906899db032c06984f8944744fc5114cd380c23c325a1c6c90dda16a45a148f38dba43ea2d5d2af051d082e10585ab11e532fe27584d901a926f606681dc935726f429989aa94630e7c51844ef945e2a440468c0089bb137427780d4987f0e9406a43ff88d20ffc0518ed094b7124452d849490a30d7c4284c118aee378a088c191022106161cf8359030927ce273866312b64aec02a89f298170d947c582ff22f6081410986cb0de222043b787f3126204b45db476f91021dba5dfc50b0fe52ede17f917b06ca084c5c1c38d1f162d8e080813a96a7396c8634b4f85fe0d947c44b1ba376076258acbe115cf3bc45904abf8a762f02543c6550cae035250cca87162a2a1c50c8b52950f2d7c1c98b2094031b0478d49dd846a0ada3b8c7710aad27061b78dc892f70b4416f80d492e7032c0ee497192e225cc238846f1ed525ce85884751ed925c67b790c308e642ca4b7c19f036925568a58662929f3bac7c24941917a2552358cc3f064909961748264802f005c358493f802e399a288c0170a2124e600b8ae6873b005c1ce4203802e080a3b0c0170ec124de00b8db28e53005c394473d802e1cf22f2c0170bc9220600b88808b67005c2d947f3802e1fca498c017169d1d3600b874c925b005c916492b802e455a494c0172571016e00b805a9237005c5c14617802e185a48bc01712e5099600b826485a7005c1694913802e377a485c0172555242600b92d6920b005c88d48fb802e25ba47cc017163523de00b8ecc91eb005c75148f3802e334a478c017120923be00b8c0a89e3005c27848eb802e2eda26ac01709a91b9600b86e491b7005c7ef48d7802e4c9a469c0171251233e00b8de8919b005c96a48c7802e379a1bfc01706fd231600b8cbe9187005c6764445802e111216dc01705b5082e00b820a9183005c89440d5802e0352015c017005522fe129868a917b048c08e897091770bfc1b48f88913f0f14903489597ba2ecc1f98895179122663658752912f005c95d917f1ae505fe1f88e050d1e1a440bf85bc912b131c87748658a762192447c5af0c41222e29d8d88910f1b2c88b486f8a2e28e2335c63b014a0a422dfc72b0b7e19aa432c5692075211e00b9035032a387422c86290e52188c67684eb104b) (ReplayFast.packedGroup 6 0x3c9c4ec4b7983ea2fec5acc9ab0e46179a58dcc0f18f6321c5958c388b0b161460042e387e230e20a1c58b0426081456f8365163604ec067821506362da45a58bfd004e1c1437a86fb022607d4365825918ce050c2dc81030d9a0b8c1f28b5908750b8e1718b791963459463f4b7996f226aa633c58b04b2084c1028adf06ca2c6c09d80cf042a0c6c5b48b4b17fa4c0408088810aca009c37d825b0bfa4b8460dc43b19da004a5fed1710afe149a390c2f70e412fce4d58fef0bcd2e2e648918b18fd2b7e129858a952f312c7c98c308e3f147c61542e397f60b8c8b28c2886db44045308e1310c620fc62e8c6706da2a5a2c5c36524fe13ee4a0831e877744048c3434f996201fc0228326819f0d9406782591d36033e06781cd09f6033c1b2835124fe0d3c56f85ff15be181c06784fb0f360d944cb871f05fa1b743658cf915be49fc0fa83511aa2142c93081ad0aca0eec66585750b152b7e27d92c109f61c7c17e80cf06ca0d440978eb314451ede06f87b689f7033c0e68365019e13ec3598321063e0d3e37a81b304a60d3a27dc4fb019e2b3427d80cf06ca35447c480270a162b7a27dc0cf09f607144a091b6933b009c36c8ac68aa70abc32c8d9d21e513ee27d860709f6154c58a48c592820c822a9c365019e071436589970776332c76644fb819e0d944ce8321063e04bc09b84fb02620f1451181ef826e1b2c36a86bb035a07bc44044fb819e0d944ce8321026e04bc18f85530d96288c38286d5079633e40e481b309f63e1c462850b24c21aec24985b50c79288e365860d177e35424cec0cf038a25022a9c2530aa523965fe8c268cff306c1f58bf28aa70d94067831f0a372bbc193812f0d5a1ae456340cf86ca154c359831f041a0d94067870b0aa61acc1909139069e154c1b286b30a35154e33f927f0dba0d9417e80cf0aa6074c17e8b688cff033c0e988e50d9619fc06783651122267458a48e5819e0d940e98f1511ca473c19048e5819e054c028836503a63c544488215040a22047db860c82a70d9479d8326819f0d9439283651d66033c17e871f06a249fc1b28f30819f054c06787090c66417c1b282eb2622288c7c588e51e39288e3198b8b1a823ae42bf48e59e6615fa067c8e502a6033c35c86ad06062b1c6f48e1d1e7e0d946d9860c91cb17d40a9836511ca08141098f4106421adc4778c0b041a07d42f786d904a6103431f8d431a8a288c6a5913f0bbe1c426a1c5ef087a115c0c28c7f1a8632427a0c6d90d960c6c44087f3025a3402472c6d906ca0c9c18f86b91539054e1b288e524fe0bf436e815306e60c8e5b4855282a723940a982170c1a0c8c93f4f219fe242a4198904a91cb0d9475981531e423d04472860c9e833cf479fc2150c193cf61b28f3b863e1ae43568a9c9e43054c27985ef080615f20a9c60705d6054a78ecb8b20060c825c5c7510a4d16ce36c85b30bd118c62398f0e82a70d9478e815324fe0bf40ab8f2082a71c241b28f1d0796054c1d78f33056a26bc345863108060d9478e81530e120f2c79989af0afb15d458a41538e120f2c17f81531f161d44293857d17153cd601a88409e3b0d9478e927f06a21c7c17e8f31a2a23c8636e85529e3b1c241b283cb1c162edc1d74f158ea2447c0ad4e959d2a3c8478e8f1508e23c3a796c9970f812c9e593802708d13c6e871842b21a93ab678d8ead084210ac86c4f1ba1a63c0421290ce9e331bb42d78fff177e00aa771c7430c49259e4b38eaf94f214e44b64bdd804e1022257c4af1d35290e5218a98979313cc227909e912b13cc44a499597ba2ecc2638bc8931f26544c784c713253ab6781841d1e09270e31289a1875e177a4cec7c31d5d13164d089c3098a26723d3cead1da513463d384d09343130c26489a09dbf115c70e4ed19236189a0b1d04d02c63f8259bcfd7166d3b362018d6c9d63100c47b8d4498d3368c0384815a20a303c61c881518d13abe85e8fbd1df90ace15989349d5b411c212904a8027004c3104ea79d4614b400985b522cd3a8e1e286209d3745bc1934e8d80a6102233fc67f16b344f45ac4bbb88062eea732d0151ea609e481b4e51804e007409d4d099a120c9a705c0cb03b136ce31b83fb1cc908061598200948729e45218a8e9a970ad41d7458b97822f3c5da858b1789350e91d8ee49a2700c4017800a995b32b45ef434f869e0f2a58dcb1b07952eee7288bbb258a3bea308d0c92186184483747c38f863bec2118ef68f87109c3e14c1d83c6045c71c4be78d6e0f8a59bcb3721692d9608e8a4294eb2d941348a7494870fbc521925097b309a453c4bbba536107477a4ba581e613e25b4c31f064201448a74b4b8db236cc295831f0642143488849eb85ee27aa59bcefd084242f227dcf3309f52cd61f789e58d862792595c59b1c152abe43c8e2d106237da39ece8d0e7a2a462f78a73a20238b2173c2e70152344a39ec73d1c5a0614880473d9de229cc82d8aaf1666145c491421b8e7a086c942831f026a2a422f9c5f316552ca64178395163f16f434a851c8e7b086c31d83250e7a1adc7aa473d84360c9439e86b71fc52c5e5298ee4919f233c98580d496270da458986b31f11162610a858896271b2c31a921f041a0b843bf813505260b9c0544a9b80520b8410192da95230fec4774a73942e2d1a4add2bb11ee)))) (q (q (ReplayFast.packedGroup 6 0x132433f4b298426081476f8d45139b16d4484457b998e2a9c4e641ef8af618242bd814307522ca40f78dc30bf22e0e17b865916f3321483c41ef8af615f418f86b9064e04d409681ee965315ec2be831f0d720c9c09a812d0e7a07be5a7807d063e0c0435686b9028617e40f785248af70c7c18086b70d5a0bc435c857d064e044c0a1857b0bfe133c58a866f1b862ca45048c9107022a9c5de4b7587d60fbc5ff4b298286370c58a8135025a0ea466f8b2911ee31fc33d90cf21aa109c2e88f008cf70fb41f78bea8cdf17d488081a71d7915ee18f83010d6e0bc42be8327026a04b4089814307522dd46e1866f19262f842bd8db3121119be0a18dc3099e2c543378a0910f220c4648925118fd15ee27980af220a40ac8718f7720ee09e42bd466f82862c542678dc307522ca420184f3015e31fc40a91892056438c7bb90d3109e15ec13d866f0cf52dd639e8b2916962c540d3868c969f262c22f8e1c87032dcc1c08a8e9413282453c4b4b83da18ac47b862496533b7c6a2468d8d7e46244318af90dc21a346154af99c922cd45f646b195f22dea2bec57d0fba084c594457d8afa182c44a857d0c121ac45a78b4b14e62762358c6b1042a07d40a183a9169e2d2c5ba825916ef379c8554b75998e370c3918b7a8d6315f468480770d620c9c0a18c4916962ddc8a2931c96b3485c4d54b4f92822da20f7c57f22e6034c0f7457d8afa0d3c03982591a112cc665690ac96530bfc5c14adf973a056a54fcb7715d1231665b8e00912b25047c446eb8e061baa2bec8c50afa085418f86b90d5a34022bece51112a3a3444881430afa3c546958526941330d41c08b6693871bb45e8491f9b860bdc85648ef8e06338a46ad0e31e0e109486d48958286076a411cf1b1e0d1e7e36a8d008eef286485544ef8d8249c21b9cae711290d965f08bcf17ae4b3459043239e0e108486d41ef85de4c720d4cee51fde320a0a9c6b713d623ba0a1c14303a6050c1b2815305fe06a41cf8e308353050c1b98365019e054c60586090b1207bc45d8de9169e0ee43ee8f8b004e0bfc1c6819909de07d40d482f7099e1ea4419872b0d520c8c62d87218f3e2ffa354cc8d231631ea277c45507f21c8411f83a1141106a61b2814303de054c5a788bb0b12302c1b984cf22023af417f87dd071a05ec7c5811303ea1ea437988330eee0c8c48f84ef0351054e0a1815306cf4bfc12186a88647462c8b28c031fde0fc461641539046033c305860303de054c0fa820d0bf22e2c8808ebd1116133c43987a9104220cc1918c23148231e44748b748647462c61b8fef18bd07be067860903de050c1dc8de918160d9c458802700520c8a445cc3b0a6631aa390c3f917f91c7e3708863105e0e5438f436783de050c17f83b9004e0d9c700471f8b861c7a0f7c14303de4bfc10282fd0dda37a436586dd02ae4ac449c41ef90461c841b283210d5a1ae419381431bd2387429281cf04a607bc1e58f3311863ca42bf41ef819e1bec2fc81ee8e433cf418d81431bd2387401380290dda0d943658bbf110207bc12985df1e660c8c2bf8ec083df050c6f48e1d0b6a033c03e81ef1dbe0f6460d4143819e18241b289c3028607340678721153e0c6c1b2814303aa1c2c5b488d50746222c06a48d5879608f41a24721828607345db872091171c2c4f8472182862a7c10a80cf06ca2b7c38583cb042604ec106860b0bf20754799891b2272009c0fa8b2907ca102c46a8721111645946f14b2982862a7c59485911656033a594c365153e0c6c5b485268e431c845504adf84a62a7e8bd86ad0d724bfc680414386ca050c4e1c32106a225022c5c2b1075d050e411814286473ca467a83c68287033c2c5820502862a7c1d185f90dba182c10a84cf0636044c0fa86cb15be0c8c59486b50b722d5491e8567165612fc26a89c317f6458c5f949c3842a133c4e18215099e2cc48d58c5c966307d44e64b2b84b210ea594c58b153e033c1028213028617e456f831b0d9624e2191c58b153e033c102821302860c8c09785f915be0c6c36583c512712b7e376865904a605f254fc1430dba162c18d836514c3090c1a349eb88ae3512191c1430b160c6c1b286dd0645270e8d58a968287050c411c609019d161629d89c686db16d431341ef8b6a18920a1c58b041a08140a18061042622041b6813103de117c55641ef82860db4378858b041a2b7c18d820500c204c42da81ef0d96084c44086bb0d9a04bc0ad8c67022608541b285270ace15fc6a08e37096640c41f2858517f6179c19989aa8b0b0f942c28b53192516165308e1310c631745948c2086db162c1068205028601840678c6710460db430589eb0cb20bdc5fd8c8520fd0db60a1812f1046056c2c5820500c2033c633821503ea0d946f6852716b227ac2b3910114c2218c435882f104e0db481883e507f2170c4e1858518b90db62b3843d06d927ae22f8d6f1db927263208c74938731ac61d8c7d1c0a2a7c60448238b1608140a18061019e319c56f821506ca182c6f689c917f627ac0fa88231386032c0698ed10bbe1892411c113104527262c5821518ce2de2411c45719262a5c6098b31104620bc1ca89c8952f307c5fa8c5b165631824e4ca9718863fbc4e44c43952e3fbc6218c5b1f3230a2633c5f9019d2ff626a91390925050e5db814297f7) (q (ReplayFast.packedGroup 6 0x2cac1f283d916aa1b340fe85110c7e0dcc79482f68a230dcc2888a8b1482299c63f4511a2ca31ea1b9cef11b090cce56e833318b907f638f8e95163631a439891f903fa3cbc256841083fb2c6c54b81fd0a3e2014419872b0b861c820fecc31185207f42b84247804e0bfc700421b8afa23cc09641fd983e30e42638bea826b100c1b9412d8afa04b409a89cd041a086c31c867a826b15f4096820d1f120c040a183a9139a04d4303860b11de091c47285110aa619640fe8b3102863e2490f81fd0d5a1ae41d487750ba21ab435c857a8eeb05cc35686b90a4a44c446a457b8a4a44c43e145538bee04d2288c57d139a04b4123863b1f121adc76f8624848f15f4096820d026a273467186fb0cf507f66638d67143229345bd4135825a3e24359857d139a1b2c09a81fd0efe3874123860d00fa13841fc843a848f04b410686cb026a3e2435981fd0efe091c35b86ad0a2218ec3d2828c8a2318ec35c85530519091e2be89cd025a04d47c486b303fa3874365877f0af618342be812d041a07f44e68e1d10fe1e3454341fd826a04b42be8b13025a08341398143075215f40ae830f03fa106c03e82470e7a370c2fc8774848f15f409a81fd00fa04b47c483010d6e1ab435986b9139a1b2c3178e1d0a22091c1ec8ee30c3e12ec2924247887644ec29241fd825a487c089857d02860ea42018b1505ce204439e83810c1a487c10689cd02ba0c3c2e7824703fa40a2123c877051507f613989111eea41d401c81e503fa1de43bd92050e6628cc6989053048e3c02408c143025a083490f8f890c1a18bc0898b1505ce100c1d48811052621de4a488771d59204635b86ad0f4a0b7c543467b922a0a3209ac12d174204b409a8f890d66050c38688868af70fe435b86b91dbe0f8a173ccc71b86359c3de83ef0a3e2014403883310d637dc37041358afa04b4106827302860ea44e6815d061e04d439e82e71b8615ec20d807d0cf61dd617b8659205e3c24019806f0e661dec0fe81e520f119ee2be8143075204b410681350e7a27341738dc30bf215ee201857b16290e0633d8b75185104d60968ba1025a18bc7c486b302861c3476b412d825a181c2ff812d026a050c1d4857d139a1b2c3ba877f09ce0e043198e1d0dde02dc39e844f127a370c8f887668eeb050c2be89cd025a20443048b15080602bc26783a9143e1cf40d38dc30cf63dd43ba867b063e40a41788a0920ea09e44fa8a98943f04d409689d58d962172408c5f50259069e39e8dc305f104b62be89cd025a069c10a8db31c39069e2be8135025a0e040d388911021214e8c5916509de2f6c1f7859b185920460a187958e7a133c17b8aa11926214c5d54381939a3b7c70e85b51a89069e2fb81430afa04b40d3873d099e370c2fc82f9099e21e440888310e7a370c58a838103ea462c6484381899e0c9c18f811305e2275450441a7939a3b7c2d78d44825b15f40a183a9139a069c3008215064e0c7c09686b706022d2c39e8dc30bde2e0a0d3c1351122069c63f8ef1168d069e09a81a70702144c477860b0eeb07d4346c6c110f2462c8b288310f2a298a289c73d0d8221e44188c91187a3b646094381834e0e04305877503ea144a288c5111c39144e3608879106245942778fef0d1e1a5c6028ebd0a261a323bac3810c1615f40d386c1139a0c9c18f811305e22be443c88311022287c53a8b1f0a27144c1f8877522b630147788b228eeb1dd460286d3164929d63058a74943f287c61e8f9318ad0e0609a88910c1a069e0a181a70bee17e4360873d10f220444188dc3162a19ec91886c1064e0c7c08982f1163e28220d3c5f90bee2c540d3838095f31ae41818b4e834f07d40d38a750a6e11ec8b24381828617dc58a857d0d822734193831f022604b435c8b4f10f220441c08a750a6e11ec28e850118ad29d65998ef118791ef66e185370d1b3bc4599438188062c541d4868d1b8619ec86a41a795f219ec8b24135834e181c0d3860b0c020e045e781a70c0204d41c08c7d0286331c2fb86590752242462e86f30f7a2d0429890e70cff272463c4381826a069c0a1860b0bee19641d486c10f521cac33f8a19195a29d40fa838094eb29ac8178bdf1bb641e233fc143034e04d43608879106217dc33f81f51fde325c619467f8d821bcc3de8879102220c419381130cfe27561f78b1e939b084c6c849098d86377453a8c248cff396c5994381a3162f6a0f7c659195a29ac817907904f23dea09ac1a70afa17dc3038f570daa1bec0f78135040a084c4844135864e0c7c0968135060200aa0f7c027003a16d42858013169e2cf20d3c14303de07d410a84cf034e1cf46e182f910f220c47728c90834f069c2be8b2903dd0be65b98b4518ee0be41c041a783de069c10a81f50cfe17e42678c7f10f220c48b28fef180919fe0d3866f8bf229ca288c02708be14444c541a783de08540fa8b150cde069c33f48e593aa242233fc4cf192221e463f88311e8a30f20d3c1a703de084c102857d0cfe3b7c4e68cde8cff19bc0a18dc3034e07bc1d4867e8cdf19bc0d3467f842a100c3768b150d96332c12c8eac834f07bc10a81f5034e2e2c0a181a71b8607bc10a8b15075215f459484030af713cc40a90e321a619ec7b141a7828607bc10a8b1503ea0ea42be873d0af62ca42798403034e43548718af911ca) (ReplayFast.packedGroup 6 0x133c177cc7f20c2322a0f7c1c31742050c0028609048e1cf40f785ff0c0e2c542fa83a90d9631fc17c8c3d07de38cc66590cf1d5a0bbc2ec824f20a50be686b907907de0d3a177ca171905091e00e80270c523a8a0f7c1430bfe18243038b150bea370c5bd8cc70f7a359c80d91a28387070c096800510fe0c04123814307520be40f783f907f614441938005038621fc09681ef048e0fe419983db07ca45940fa82ee83df0be40e1812d000a21fc180824702861cf41d481ef0c1621fc17b8b78869f30d45ec8b6683df04b417c81c3000a21fc180824702860ea419986010a2207bc193cc7d18ba1ea45e7872b099219fc33441ef85f2050c1d490a305f200140e1887f048e0d3c0f781f510a507be0a183a9025a0c0419381b303dd0d3e43f814307520fbc1b290ac85f3050c00281c310fe1cf46e1860b1432180466382471ace0fbc17c4301841a19aa17cccc70d8241845bd4247828604b400281c310fe1cf42fb8dc30bf22c541d4824707b6007401385b3133a090c57742478b6240c42fc801d004e2f24756824f0b65070e0a182470e7a00141d481c30c1617e448f41c3848e001409681c3066618042018247025a00140e183330c0213cc17c834f063e07d412c857506010d3e35c8be68667050c39e83a91b86183417b87fb132e439a0e1c5f70b62070c2f7840285f30be430584f3000a0be42fb8601025a0f641ef843d048e050c1d4834f06da0ccc756436d875232b45e08bcf0c2a435c1f88bae869f04b40a18a190aea0cce12c82ee8603214c5e742f987b20f840968005048e0c04301814305f23e24566894085f31cf46e184cf0a260be2180c1430e7a370c1d484f303860bdc86f90e521ae10744ca4247800a0db42da82470bee0f6403b83df025a182c180825915de338c1a786fb0196004a180c4f3025a15d45dc82ef03ea0dca177c32715de1e7a12dc395198e359c2b48f9317e1091e09683d904b6091c2bd8aee848f0014123825b07b201dc3068b2b09f5096e22d8ba4848f0f642da85f9038713cc58a86d90bd2093c2ba4077842a07b2002c143075200140e180b700ee18cc1234077800a04b403b825b0bee196212dcd51026716d44f5407782860ea40e180b7025a00140d086cb0e1a221c4e18ed70e7a196489f8dc300ee096c247848919260bbc0ae8f9702662bbc181896f1aa2399c58a825918da132483b908d1eee3c1413b88d085df04b46a883db1339096e0968dff1aa1070e00281c30c0e04b400281c30d96096c7cb86b30899096e0968143000a354422b873d1b86070c30486330752265c72182478cea3b5a0e1c12d0286354422b873d08aa009c32c913f048e17dc0a183a91b861c340e18ed6848f121c7fc896e83871acc3b38259063d00160028607000a182c0e1421b96e22e541c98b3e838700143008403000a17dc0a183a9095e02dc0e1812c83fb032c066866083871b2c0e1831f0642084c09781fd048e35420fec3c50cb1070e35c86b703f900160a184af000a0ea405b86cb089900160968005139a12bc3fd8f970d722b340a186b70d5a2bbc0fa81330c7e094c12c8525038612ec6a08d51015613e42a583e307ca100c20d85f90436096c658888b15160edc520425b9b86359c88090390665086e1d48e950a3e368c68990db124a43820fec3e31aa1001644a80050c1217fc20181fd162901de15782ee800b12bc096821b000a01dc21b8259063e1ae435b830107c634fa002c21b0c06050c2fc841b095e0ee41f2825b1702102c1ed8433079a13ec0fa82530486001456386cd17f62d642f3400583ea0ea428f90db21c2438c783908f20aa0a6493a88410fc200148ea8adf0b4e089228fccc70a3e370a1dcc43b096a0ee210dc143025a12bc4cb84f3043615f412c834f064e0c7c039913f025e1ae435b83011aa22d2c75883e28afb050c1d4857511aa100c8be8b810b8a46646e1821516961cf2257c12d1aa2009c00e84af159a04cc2be86070bee196422f819f833e490a2bec12d095e2bbc6a883d9097215ec4d786090771147e880881c895f225425745118d822422257c6cb0f7612e40968d511282144418f821507b212bc36c851f0cee15ee5958b150aa709642ba451f8cb2117c56f8d410a4d144600e802924c224fc3768466895f0f7c1ec82470daa1bb43778b26877333b42fc866083fb07f433b84f284370ea43bb41fd895e15d2096c1fd025a15f41dc802705fe231410d436598763fec61b421b828604b44b98ae883fb07f4096857d0772009c17f84551c0107f62be81fd0436182c09687dd03ea3e2c4e68589099e01f41dc802700520bfc37886cb11021fcc3048e01196e23dc22f843b0e7a0bdc25f8f510d51086e2be81fd06ca181c096858908061f740fa86cb0bea096410d857510ba1cf43468bcc86cb07f4448836486e72f045e7916306e50d96096857d0b1223cc30641fd83fa181c0fe8609025a15f447985890806050c3ee825906ca46745538d6c84371bc466541fd8afa04b410d81fc86e70dcc2e1421b8c161f742c483b904b213cc20187dd03ea0bfc37886cb0aea086c2cc824686e73fbc1f88bac848f1b543ff421b89de2f3a0fec12d028607f46768ae883fb050c2be812d11760ee42c4821b0c1a1f7412c82470a96106c12982ff139a02bc7c5811303ea0f34378815d0d96))) (q (ReplayFast.packedGroup 6 0x69e1b38076833b1a3c2774153846a0eaa09ac3cf1e69047671686cf0da22cb205fc35300ef01dc2ff8143000a04d405f836b1b86331c03b85f5034d02fe08e8143026a0ea403b800502a618d405f415382a601dc08e8707028604d41d4800506d62e1463f8aa1017e22643198c85033a324460987b9107a36fc7c8843d196e315a05fc0bf13f9054e03b811d13aa1cf208ec143000a0dac09a811d0e7a370c03b81b102a62e8464241b1828600141b5811d0e7a2eaa0a9cb8516a21ed4884411d80ee1824002836906d6265c0a18135000a0dac58a811d1b861bb40a941a7a2024b2208ec00506d62c541b48e99026a04740a186ed0d62054e0a18135075201dc00286cb04c2332c46a4135800a226c09a82ff139d04d60a1800506d22a7a08ec5f500ef00141b580770e7a324c0a1800506d601dc09a811d044e18e40a94135834e00141b580770e7a04d417b826b03622a820d3c14300ee1cf4002836b175504d62f7811c80ef00141b581a7028601dc1d4800504c2093412e836b026a370c5d5820d04b62a82106c2bf10ae0ecc8208ee921161f3407084250e560a9c6034077800a0dac03b81a7992604d6548811c80ef047403b82151c9a014c0a185a905fe08bc12383e50c0617bc002836b06d204d410688f700560f6c61e8e51155a069a106c3e5020a04048be8c3d206a069e58e8734826b014c880918710d221b439587cf026a069c47b802b115a0fec31f8c0714d647f453841a785fe04041c78391076904d61f28b87131a150c5e58b8e823b00141b582330e7a324c0a1800506d608cc39e828b1b860ea409a82f70cb2047420d830f034e09cc106902f1756097412682612122415c78482c300660acc03641a78e7a069a145c143000a0dac09a82330f2a06c61068e4d05fe050c2ae838d01960b4439f828b0362217a173cba307fa297a0d3cc931b8631fc0d38aa0846708cc0a1800506d6133c17c820d0c5e0b9c5c28bab16a246243e4930c85f300141b584cf0466050c1738dc3194108ce123823285cf04d4880800506d6133c371417f934a26d40bf89c6848f0bfc0a1820d19ae0b442ae422f83e608bc2ae4233826a00141b58143099e29cc45a8aa0844f1cf45508b8519262eac5a88c850f8d069e28c8baa826b17e408ec00506d618340028261023a069c1068005026a09743318402834f04d408e800506d2097412b81a70d960c6409b812f1d1a0f643c48bbe826b050c002836b026a08341198e4d162a0ea408e82730b9e0c3c12e824d0cc6091c39e8226848f091c002425b8c5e1f12119c11d0286001409a82470e7a083413985cf06d60c3c12e824d0cc608cc1d48b15044f370c1c08f012052414c844893503c60a641134233800a047409a820d026e0c6436586f1126208cc3b742478c5e054e12e87c4826b091c0a181350e7a00141b582571c9a0ea40a98b14848f04740028319028604d439e836b06d20974126825b097e2f844ec89cf0752370c123831d034240b484790551e0e1abc0d98f7884b70c6439e89cf07522c546e18eac826b047409a8005049a16bc87e86570caa231a0a9cdc302a5091e75785391872215c5c6411d800a095c1b4811d034f2504192411d800a04d41b4836b0286069c12383a9162a04740a94247863231241c688750aee149a09ac00504c200141b581430e1a0da4365825d04ae093409a82471afe1c3436582471c9a0bfc4e1870d194a044c4cb873d071a2d8c0258f4f148629a2123c9970f821c3436583a9162a076c0d08ed713861cf46e19055211e40b478386af1ef212342478822826b00141b5836909e6265c201813520b620541c090ee834f3944746419f809201fa0cec73d15421cf46488b851756404c5a84153833a054c191419da19e3c0421390d482a710b420f8f02823b1dcc6b3811d05cd04b69258496823b04744c44005825a15ac0a98609028604b400286cb02a6217439e88911b860ea40e38707033a18cc3bf84e71d0602dc3b38d51089e49cc49e419d82860014448819d042a2c54365815310ba1cf46e183a908060e04851419d825a00140a98707063e1acc6d386ad0c0e133c0a186cb10ba1cf46e1877f1c7620ac17886b90752071c1808b27034e2824304831f0d961acc303873d0cca100c58a847b205241d48688ccb0ce21a0486982f912c642220a9c1530ad604b20a9c0051122091c0a9865902861cf41d4891e82a70014448812d1aa2050c0968153064204bc089831f042608541028f970dda0014365850b0b6a1aec366819f0606106c193825b06362cac1ec812d000a054c18f8f97064204bc18d81430752094c12c824302b606cc0d68b771306067480587d724ea1f7c3f1916b0e76311c6348eb686373c5453b425b9b86359c4c4853b04b50c0e0968153063e084c190812f0dda0854511419f8aee0f1a0a9c12d1aa2007435686b9000a0c0428d831b041a0c0c0a9819e864f0fe4316845709c2124212dc6e104b6218a123c12d0d96091c37882ff0fba3e2c6a88213025e2efa123c12d048e0c84097831f042608142f780051122050c2fc825907521b2c78c8a230e7a370c3b343018aee1492123c005025a071c4a041ef81a60eb20e1c50b20b9001600282ff025a3e5c7c5814318924284293917303bd00160968d510386001430385f50bfe091c39e81ef07ca) (q (ReplayFast.packedGroup 6 0x36c78944fb893a11bc433444f83fa077a1fdcbcf04b62ed21f9c01917b90c26194927304be09647b89085204e0a641844319896a1982184c117202d0c1e01280190441079e82384ab209d017602e81e6853f1b0422741e783ce0a7c6964207919a0a4a099c6c907f610042e288eb005624e48f5813283e747ec2d5413793e20352099c30907e502fe36b86ea815f17fc0e688910bde074c734897d027a04cc8498a3d182202fc005874f015e0bdc32c81f3026e3e7205fc159040e140405f8a82840f0c1c0468bb3040e268a183c96d14d2081e29c8d88826707342f781d3027a22444be86c90e1618dc09982f70cb234f437f41f385ee31446258a831dda2db209bc18116ba261c5b388590a7204da099c6370b522d0c18c813309f6081c18381f28a1b32fc24a44fb826600ac103840103d913de65f8c1489df0fec20088ea899f1b0c3628ada898b3e3c75344af94f2048c4f3449383f21e72096c12d09e50e9665f878309250c9e005879704f63ec210ac30505c218d4197838d013212bc10a4151860a0e241c683a5095e0c9c16f8150895f16d40c783c50406027c3d0449793ce046c4b6448f8c520bac38581d50e9a123434582350b222aea246c62901aa1d347ec8622890f16bc174847b950e17a2088c309022111de60983f11879116e12d8a7c88a32a6c015444f942e45948308b0503f22a4a221c6c10886418454a44438d8206ac8308afe862b07e418a43ff80a2088218ac6c1062908c6183823087fb0c1483543f98d061252068cdab01a10fce286855482731bb409c43e384863aa21e3c04908110e560508fe88363070c1ca81b08773071c0e143b781423f920d8c00503610e56052873d065e094c3d04381872a1ad41c0417f800a05fa0b8c17120b10c5643c831509dd0ed631684530c460c8e3168453096a12420bfc1c302fe0c8c16e923685a70b4c19743b3887249ca1cac45915590e063768459106a22bc0c984428647070c0e283810dbe2b2c191896886670ccc73143938f9623c2109c6df17c617720bfc3811596084c0e181c502fe15044328c20870307340e1437382661bb490483890ce624da1a9c6df25921b4482d811d0bf22ada0d8c1b11de2395c528433b85ba0a32155c4590676203c35a82aa86170c2c1a9436b800a08341b58a2f18564b7c57e436b800a0dac1b6837315aa248c0918bec86e727b450889230a2e416a1b8c3891d86335a1b5c00506d6070c491811306da096c88781fa86d71afc8c4836d10c60fb42f685f91591070e0e1836a86db1afc55741c39c5a1b440e1436b800a3b1c96443698c5208521b3c59b03f213ba109c21317d90d5e2fc845086ab199c94843538b6e07ca1a7c01d07fd0d260028c9c841f06ec10742a1805e0a82087c03d021d0aae42382ab09ed0c8e93183228667108472a42d3901e482425c82d2864f18bc9038a87002506760ce8e2c8647218c8c38e571d8d096e1f883ed178108362f78603041a2c6482d420da0b608340e3825a860347f423b863f24210b3632e895884b7001471686cf146a2c0496f8c32848f034c1d54241860a0d22117c1d3154d040e0818e1a844f07144cb421785ba05f2109c53317ed08160ea874c838725d449141b19d8e38b20d4c5971a6106160f1811704a105c6299858482b32fac0468a7882a706fc3b240af9e2e02ba0a1c635119d047608e905a825f2fd45f58535134502fe0468bee80ef1384895400580ee001417e86cb02861b641a98239068e2f1c20a8c0d02b20dc2002c6cb025e0dac44881531aa2001437882ff038621ec05f4005825e0dac0a98143000a22446a8801d00521b5430386010d9601dc17e835724aa182c37d86f50486091c49c834721da329c8a44153825e0dac0a987dd1f160814109888100ee4be40d8812f0daa0dac1134137900e3e4a097c005030a1b2c09786f105fe01dc34f821725fe08141098939026e30bc1e280c718fd04de097807725fe084c10286cb05fe1bc449c83532336085c11785b91ca2090c810412f800a050c365815300ee0d4c17e879b1e1a085c97f86dd026e04bc10281710c6606a4669860904823cb449c892b24c2091c876849709b22df20d4c0050c664bfc17e8353028627f4273870704b505c60a18185045e01dc97f81f50d3e085c26782cd10f21aa441881a916e631cc5478c77057e05c2135d261092d02fe2da8130800b02fc1178005042e4bfc0fa83010c0e2244305840309e6154c5ed918b179d0906120826b00fd0c0605f800525fe07d47868113042e0614180431f8cda2a22113c243063d054e05f8227000a0bf40a18af302a60d52113c0bf000a1b74113831f800a0bf45b4834a86070e041f94301899e1ea44198c7f06020c0a18dc6c117510c6611a801285c70b8c607430390b21ea440388330b821a542cd851d18610c067f7901885f329e45f5808d14410b9e614853518b50b365d38b9905ce2e7a161c6210c4616d423142b7898a263a159c03305990a2e3cb8fa084d7329c1a3425b917e46bc5304247a4c2296a119c2b70d1108be0d88077017e089c10982050dda0bf436586dd12720d2c2da81590dc9089e12181b0842b1d3431041a78056117c394407980f203520c2c07705fa02fc36581a70db608e40c286ed0b5e32a46068370834f416c0d3820da41a2ce20d8d2ff00ed) (ReplayFast.packedGroup 6 0x41340b181651f5621c4270829081830154825815d24e6252400284e1209a04f48aa8fab02c23f8202ac1f1208e127c02a84bf02ba024c6db8db9077e16040eb844707ce1e9c05a849d02ba024c0f883bf03ae0f9c05a80c10e160ec46dc8db700aa111c8238273226e0a24143903f25420aca1f3c3bf0b0207c4823849f00aa12fc0ae80931b6e36e42238ed30f4e03841f3849d95ae1c6c236804f099a411467e87f887cf36e46db809302ba01540f883bf088e3b4c070870b0762411c24f805f051244dc80a828707cd111e4a486a723e10efe0f8815d012607620f8c05503663eac1df81f087cf40fc8e49036877f057402a9273083606cc7d581af200e03ec04181a1208e04a6094904c83ef153c824412980be024c2c78259208a40541e7803f0a2e3b2c3ed87d523661c4c1fb81f702510a4602581b3110a033c8bc405580aa1274822815d0126058c2c78ed280ab3d4c1488055088e0374823805f02ba31247d58eeb200e068c0ad80f7077e410c6b09036877f0efc8c94291893a41141488fab02ba024c2c781f183e23b4a148c055093a41147a9815d0126163c14883db9da600bc02984bf1b720f6c1ee83d910aa412482387a707ce45e2148c05305220ab41df80c91a290d268248d71208d015624e904502ba024c2c7849d208a14ec0028f5301ba05746db8db91da6098c017925d00aa1724399927d209a058c0b28fab0ea245e469b86dd034248941a4453b82ba024c2c78ed30a4710bc8264511883a411a24ecf53093a4132223c4a309424144482904e829f053c3e9434388ea1d1a150c0050279035e002813e8127035c04941f182ca41320e4ced30ca61cc48fc8ecb208d04d6729854b0ab6111c82440d781da035c82280f320963b4c09a904681af03cc82580d7093e411a06bd04d01ae0a840768ed30392058c0b2833f0ea23eaa0e4c0d71da60a842b580cd019623347a98eab0e62483c0f88fe1188e401c5f2838703920eaa0f8c2a1067e04240ad81cf22d1035e15086b70d5a1ae42b580f3209603340658db71b72410c0738f5301da235c769903f0536413406b81b9037a401c7f0904706863aac39891f9119249d41e69049064e14ec23681f0868705740b28eeb1f560c146b740d79da600bc040856b01ae4a5a150c57b209a03cc8258343208a0a8424ec6e9208d0a8615080cd0196235c81f80ed1da615ac24e43438542033406588d7207e03b4769856b068612762b48e7886fb127482443438542033404980cb11ae03b4769904d01e6412c6db8db902c605947d580ff0a4614845aa839d03e2411a150c0cd0126032c46b903f01da3b4c2b580f3209611b42388475209241141ec92e525e2183c150905109460a7433383431d561cc43f38648868703b4769904d1b6e05740b181651f56014c1be80ff07890a86236809301e6412c238904908ea41141ec8327200e4b9430780cd0196235c81f80ed1da6186c81b829704ee0d0c1378ceb05410df602980ff0a810d0e6db8db906f20df4821925323590b663fc926524f507c681f9015056649bc4c2414fa3f23b2a049c0f32096413c04985832099024e827904701ce3d4c076809305b24122049c0ed1da600bc04980f3209612842b58c9901e240fc0768ed30102017c079904b094215ac06b80cd1b6e11b423a87bb208a40dc1ec8743052e1194307814f0f22322494687152506353475582b303763f840ae8055200e041c2a0414f84ee0a5c02f826d2246078480a89290b0a14440dd81bf200e041c7f04093a0a215f4040805f01e6412c250856b01ae03346db8db9053a134c3fc87f70fea1c5493e8829029e2c3407682b3037e410c8038ed305b23f840178eab2092041c049815d08da11d40ad90450686444c0f8892885673b4c15990148b0b1c54750457d81e240fa2bdc0e71ea50b66769802f01e6412c25082d90ad703cc825904d085e03b47694093812615a613b90368abb064c79c44d58d4220d21c0c3810261133e45e8991140e046c55e441594762c1a148c8eb0699085e10b8414842308440528639052112ce21e8844891f0bfc7fb448d8d8a46321dbc6fb01323c420d3c63b09aa0edc4ad4195832a069a243c6c30de511ee3628ee70d2e28e21e8c949038e49ca193c55b25850a2e1e88473133609965608090847b12cc06a42398d82133a0c4c6cf0bb63f9a09bc327051501e61328078815f424c05791ed015e0e8c09b81890b5218ac2f7801283131b740ea81890b5e08e423d418986b21c2c05783a3026e075406a889113e2183209bc0af07461c2c0ea848c815f0d64385848f0dba22440ea80af0c56177c16b81370492121c30640af86b21c2c6e481d3091e157400281cd027a22441e582d704ca114c25c888f03120dac4be80af1f4a180c5858aa103f231fa0c4c23d0312004a057c00506b222443858dc9015e18322aec35911221c2c0ea848f0aba1adc312862b0bbe0b5c3138137150e18322aec3590e16123c36e889103aa0d1c11c823519ce04dc3064555895e291a2a9c6bf0de627a4716421da26a26ba104d1870d9e2f5a015c21d041200aa0b8c17117f5150647a815a8a771aec0f8810d1251147e02f8087094a49a228ec299202d146e77c8eff0a9e3b1208cd0431de642947b48119215911e62ce911508f2204a28cc6410b7d144e3628f7c8a23))))) (q (q (q (ReplayFast.packedGroup 6 0x4134211849f0076001c2c0800301ee3b4c07080c1099a3d4c2368eab0e6e03fe406836b0a9103de01d80ef82e60a8206bd04d08461db2060c03b10fa412c049885f209a001c2c080e1085e030201dc03b01dd0326213904c818311b4242837d0999014e81b8223207d00ee0608ed3005e00ec82280530342001c00181c7035a401c0648fe101fe1d443b480d720960f6c3d3814108da11c482492f11d8204fc460831281af000c896904d2092019482340c9800606dc0648591209e311c3ae920125e6152c2a7912d2091032607e81b7000629548258ed300061cc42918eaa818300ec82280070126071c2c7403ba09a06840608fe100760114769403b8076001c001842d0282241c459846d2096412425885910ea21b7488985248183001c06487df0182411a064c00322d6311c08240c1a4f64a1c825804b8b22413a003c003000e106c06080d7208a012c06481a101ee11b42408f530076050421c8ed282833aac06c8d4681ef030402584b1012613e40608db71b72332a064c04b0182024c064848110bd032600380c91da601f415040c9800e030420d8f5300063aac39c9223009612c404980c9202a03dc27c846d1cca39e207bc6650d0e19dc81f9051053a29fa064c0070182000c02584b10126014420d80050c0618240a084f9004a11b411082731cf1015607f80051cd5012e02a80451da64124003841b0006411c06481b30096454402ad0490182001c20d800301263f8421c904d208e3b4c07b805524ea3d4c3ef885f22d611b46238f0f200e152c0a340f781ae411400181a1116603be0d98f5281af03042198006819301547a940c18182411402980c901fe059c06b40c99fc2412c077904f01824114003841b0006411c21b8ed301ee37bc2a5916b188e401c2ad90491e1e015423680c8826b47e490784110022052a077c093026a3f8402280ff01de413482585830ace03048228053000636dc6dc81b3035a059c3a88f53200e37ac09f82fd1aa60f6c105834d03be26dc20592530a9e120c8244135828a159c29340ef8ace0304822805322a2149a060d04b0182413c250904d0b06000c04980ef1fc204d40df9007035a394c2a581d90ade05cc40d8ed30e2a194a09ad04b01de3f840018161208d03be0498167008a07640778ed281830f9482580070006058c7f080c102e64c140d081b3035a3d4c80389331b2a311a060c00707ca058c7f0904b00063b4c3298731241e1f4409a80c082c710ec022c0ff008a05a406b41619e3e3b2a083c09308da11d442f8f5281df000c0d081b3120e3d4a003c113000e41340028e23132e28e455182f115e62ada003c0ef000e411400180931cfe1c048a4904b22de0722082c1ad200d03be36f8e7f0daa1bec3808705020e413c8268007012636dc6dc80ef0b06412c096804b03661d2a077c003209a001c822842d132615240b3880b1fc214a40774007820a411c0018093209a45bc769842702ee058c8b581f72096127c07080070fc61cec7558f5303663b6c06781dc800f11b4082904700a6000c0499275082241241e680071ce2120c47b8e8d00d63d4c2d6873302c249f48038091188e06848a88fe083ef000c245847d1ea601948244177a08e000c20283d9209201940644105820a03fc826852b0daa2a9a0b1c7370006109c6f78eab2096122c7a94161820206b40ee80cf1c3503be90780ee820f45bc76940f7800637bc8b580ef988e394c80340d19d9600ec23a80d0819321c47a9407b80f6151a060cc47200d01de7698065884e01561ea84a525323aaa001c09302ba03bc769904d02c605947d58751000601540ef835d132d01560028db900aa412c0778ed302c641340b28fab0ea2000c049815d01fe01dc6db81a100ca1da42c8904f0b2a401c0608f53005e03648da9069208a0a2c8248a4b225501de0eb80cf0279019606481ad1cba065a001c0ef1da6058c82681651f561d4407f80552096024c00184db01ee01940d68c3f032d0196032903f01de3b4c0b180552096000c81b82970b22413c2c0904d02ca3eac3a880c11ea6036402c815d1b6e36e48038769041e412432d807681ef015482580f70007024c0ae80c11ea603bc769904d02ca3eac032903f03b206840d69007020e410c0019036820f03bc769904d02ca3eac049815d02c607640d690070342077c3a886dd01fe03047a9802f01b201548258db71b720e8c19f9253125a3b748249133209e0a2c822848920d217ac2e58d5280cb0154825806509b6234c02a904b01ef16440778ed302c641340b28fab15761d42032c0ef1da6058c82681651f561d4407f80c11ea603640ae809303b2313c0d081ad20863604803903700ca477c80a40ef80aa412c21c80f7020e413402a904b02ba03bc7d58005099e150c448897c81ef0154825815d02ee411407b8fab02c2413428b9047083e2f020b0c0550872412a07bc1a100aa412c0838591209e41340ae8177208a03bc0d684e1000a401c82381bb250e1f6c97491b5240203dc980912b03ee061a083c055209605740838fab087203ba083c055209605740bb8113209a05847f091551d2e41140608f53036a041c7758e5d06ba25bc4cb854b0a12106c91e9047110618c482441f1999613ca060c0c103663eac02a904b02ba41340b283b31da5030602a904b02ba024c0608ed303b2) (q (ReplayFast.packedGroup 6 0x1c7d58053200e03ec0138f53209a000c0c6818b018606dc0dc81a11fc2410c46182ad0742414481f80eb22ba07748258ed30b02199c50e4067896e009c7a9904d000e3eac04991d7208a1794033861d08ce411c825846d00fb053c98940678c1e001c7d5904d004e3d4c25b91d7208a145c01f8f8b06f2014c80380fb0006024c14a903700ce049c3aa8ceb1a460344137904303c2079413988c3202a48fc4554067804e3d4c04981a100ce02a400e92c280cf014c0138f5308ae0e3435b88db1072010c026826280a7009c7a9904d0126014c825807d209e12dc2ad80d523ae0a54822842901660684033819b0032043405480a7071211b413988c3055a414481f84a306a902ce029904b209a009c7a9807d209e12dc2ad91d7208a001c7d5800301663f8407c8cbb0eaa47e493d904681a3183c14a837904e240da059c07d209e009c7a981af24d901f60138f53035e02cc0138f53087a014c82580c1209a001c7d580031292121482285170852281c03e89568167009c7a9843d00a6412c060904d0b0612840d0894908da12148228429016613343fc9265020d02ce029904b209a009c7a981a1087a03044a48485208a10a40038fab007e11b42c184a102f6000c05980b101c640fc09d92131fc240dc80a81e502a6141c3b840c19da603840344053804e3d4c21e80931b6e36e4258848100a6413c06081a1129202a43228ed300d2007406f8465207e18bc6ac913d03b903060038db91b6e024c0138f5300a6413c24084b1209a10f47d580c1129202a4322887d1da601a400e904506d6037c2328517144240fc317915914163a7a060c027035e3d4a029c4810ab60c9c30e801d0b6a02ac317920722763502013d04d000e3eac00180c11da6036482384271d56009c80381a30f0a014c00680d72089009e0608ed30006413482384271d561cdc40687330faa1cc48fc843d024a413c0038fab0ab6009c89690450a2e0f3c93c8d9f0a8e0fdc2568188804f10f40608125209e156c82384b7209600340d0926d0afe009c7f040c181a2411407780c081a3411c826814702963f840038fab000636d428b841f028203440a280c1209e49e440084ad0cee41420a5d04d000e3eac001809302da01fc0248d7d2089051e21c80c0828b145c3ef880d232215120a0ce8b22da4a1a060d047209a001c7d58003209600340d081a3200e04ec7f080271106413c2c180c0804f001c7d580031b6e1604060904f0ab6164c03380272586270c8af40c1893e06fc060413ba4da457471f9154824b3b4c06c806881ff3b4c12f903e80d3413482480071f563b4c0188059000601a4825842f0b0612840358a1d0e621cdc406812501fe46e48224125902e47e425085832092000c25c904720a2474c2ea88c90a92190c8c3856d07ae2c348c140ffa09a01a482585831da610bc2508003000e3eac018806b0e761ff4266846d0e86152c769904d209610bc0038fab000600c40358731102e160c250856c80d341340038fab1da600c40018093096201a407f84f5083601ac39891f9086641348228107a50e411a07fc4b1000e3eac0188003012636dc6dc846d090211f423f8f53208a10b403581410e6206840d187bf241e401c74580d503ba3f8414a83b124a635dc821837903820e6a034c581209a001c7d58ed30062000c0348737101a03fc8de904481ff03fc049833c820b0aa403540ff9da603fc80a80030126199434384e70cee40fc82880df053a4c1c39c922314fe0b249778f5281ff172421984031b6e36e4244913c802307040ff400d802240fc0068ed300061e9c2b4885a8023094c00680ff1da6001c7d581250022041c82580dd006e000c03487310e6647e493e91e3209204144649046824b041c82580071f5600dc0448003209a05140068ed302823aac42d846d0e6609cc8d98125061e39942e48748801b412c083800d209a412c09d81458846411a09dc0071f5600dc1a4904a820f412c82285112096411400180071f56413449987410eb2037428b8cbb00220d0a006c4370019041620d80930f4e1a1c19b40ff9da640540018aab207d007e738804f090a0f6400f400d9ce23d4c06e80ff07b2411c24f8093009201fc0b690470006024c7f0852725c212dc2f28295001a407c0de90072086156c4d4891b1d7d03fe82380f788464132029c0071f56068c07d87310e6602f493e8187000e3eac0d181bb0372413c82184b711a6014a077c3d9009210d474e40d78a9644b2060c0f90ae61f9203bc0071f5603ec25580031032152c896904500ab4a1c59d8cba8097194c95b84fa800f001c823403b827a04ec02887dc800f00ec0258f53000e01547f04007828a035c049803b00963d4c8e0863b00ee411400380031b6e36e42938577028e44ec80381612095012e00380c12096012c53b40d7812600ec42f8f530182412c00380d70b22079a025c0c12096413403b9045083e00ec0038003121e3b4c755873123f24a1c02540d78076413403b9045083e001c2c080031a0a03fc3ef40c1a09a01dc822841f0076001c2c0849f020e037416c84cc80ef413401d8003208e0304825887d1ea6035c82480770182412c21a916e81af030482583d908fa10cc20240c1a08e413401d80030126108c06087f90e2a035c82480f71ea63aac0778ed281ef121442f40c1a08e) (ReplayFast.packedGroup 6 0xf424a803f0e2249643518aac807f03a480e403d806e139c25f86070dde18cc76b91b10c12377c6368aa7235500de31986ef1dae022c2ad8861105900b631982e1051a18cc37780370dfe369c75a82ab005a486c0fa82e10d4a18cc1478389013a230c34584e709c6136461f803e806f1be401e8707006e0274052870903b900fe522873d18fe30f459a8be0807b00b431986ef0ab6218437f82e1007a115410192e2807b00b42ad827e805b00b47e6855f0d46143c01b80a308a100de31986ef07f20a3a016c2ab000a022a013ca871fa5007e4be8b9a801b037c891803316ad001e1e283688007027c1474001a08e000400680030872052a001d0471da603240038fab0062007c824904700060b02006c00d0002411c20d814b0f4d0036825800d01c2038c07f400d8002000c0038fab003e412482392750fc61cec6618ed302da009c0d0800d1ea606bc80380fb2096021c09440278002411c00f9049000e3eac001802d2096009c8aa8ed30f4e00c40708104804f00b48258001208e007c82480931b6e36e42c0802702da111c7a980dd08e22d6c20d814a804f00b4825801f2092411c2528ed30f4e009a016c001208e007c82480071f56000c01685810b2241348278037007a05b47698065084e3d4c93a887d0fbe411440691b8807b007c82480071f56000c0ad8eeb196e042480383210a9e0b3201bc093006e075c003835103f63eaa01bc157000100b6000801f2092411c1ea80071f56000c8aa8ed30062413403284271ea649d405c887d0fbe1f54822880d2626145c236836b0a8d009e00f9049000e3eac001803101c2012c03590450e761ff4266846d08e219f47a94001804e00040038fab1fc203e400f9049208e0f54252805f010e00fc93a803d0eba450493e8f0b0892010c827854f200e00b40d081af1ea600dc04a871304ce40da016c1bf000e3eac07c801f209212940438003209a050421190452096097c43e802d207e1c747a94043a08e007c82483d5094a3f84000803f083200f43ae91410892168c3078f0b0a961d8c125927d2402173c93a8053206e01540218067208601a480381990be2066a034c3b10c7e007c8248db50aa20e64369832d0d35019e25d8dcc80ab0684033900700aa07346a040678342001c7d581af120a3d4c81f803701b6024202ad037000e3eac07c8003121a347c1bc91ad2085014e823801f20920f542528001007a1d748a0922f0891010e69580f7209500f600f9049208e3f8400083d5094a009c0038fab01f2017c04380030fca19e4827904304b2405401e804308921fac38b81e5206d010e04988c3003e48ba01fc0071f5603e400f904907aa129400180930fb61f7c8a0916b08921f9433c904f2086230c91740279fc2411c00f9049000e3eac0018ed30062009c0219274804f3b4c06490468003001c7d58fe1003e412482384a5000611b4000904508e63d4c0138ed3246600fc68280438fbe1f8c8b5873b0b8e238a013c0071f5603e400f9049094a000c0218949082e0684803904d036e107c65d81350ea900067f08001209611b48238093004e3d4c0298ed3086a149c2c88b8880a7007c824800300ca4132013cfe10002412c236801f2092411c25280071f56000c6db8db910fa06bc80381b7004e40fc0298ed30062037c826842700d604d43984053886a0f440f84027809e22dc6ac8683227a13cc707843502f1000623680071f5603e400f9049208e0f5402f80870006024c238846f1ea64114027867d24be105c0d09007036e009c071903f050a413481b9015000207946674027836e001c7d580f9208e007c82480530eba48ac900851f030e0a542a7904f119a12ec0134053836e001c7d5800311c500b6049829501aa12d4013d051054640da00fc0271ea6019c021904d000e3eac0499047003e02a42368481090a412c03e9044803f00b4827904d208e001c7d58053200e03ec0138f530006068402a801f2089019e016904f00a6401c0138f53209a10f40498db71b723b4c03480c101be412c81f84b10902411c2138067034201dc3418dae80cf001c7d5800310fa0dac822851700f64a1a016c02d004e3d4c24290450902412c236904d000e3eac03e9046805b12dc0038fab00a6401c07d80271ea64134001809300ce411401680ad015603940d0801d1da632ec3c284630eaa02d42a58cda805b001c7d58067208a00fc029900701f6020c0138f53012609cc016801d008601342fe8ed3202a183c02c85e5052a40dc0f2826d0f221c5c1e79046805b019c8228ea5005a12dc0038fab00a6401c07d80271ea6413400180931b6e36e405481a119761d5405e80a708ce26fc969854b030e02d40db81b90eae3f848218ed319e21182053c62f0c1e06848038007012636dc09c90371a46410c46183c30c423a8c4d383a880cf009c00f8f52805b014c0138f53209a001c7d5809300ce156401680a70a2e4114242925f009e030a016c0670ab2014c0138f53000e3eac049802d007e4114242925f01874b944898f38814f001c7d58053200e03ec0138f530006024c053876b0e2a1d640618127208a068408f40c38126019c25b80071f56014c80380fb004e3d4c8268003197606840618ed30ca6412c24080eb0b2234ac16d84f88187010c4a484550167236c1c640a781261794033854b06f2))) (q (ReplayFast.packedGroup 6 0xe54335407f831e069c378921b00ae11f4077923680af084413e8d73092a0f9402b89471d0e24ea039c081010a0d8c7ac40478de2002450580ac801301240418081010a00240c98f46801300241088049008e021c040808508b23d72023c087010a24ec777894680131bbc5058049125e00244a68903128a020c0408073098e11745d28f4a80131bbc505892f00fe00242ad8081010e02140248f5c8013142436a81910dde282c02486c7034202046bd845f0162029c3d088e7008e0e747408009001502c66bd845f0d8e04e40c88203076d029e0438081010a2a1c7ae862f08ba14b41474049814e18d49688083010e24840248918814f029405380ad929a020c043892f1242240c6e987ef1bae2462053c1af125e029c4a680a5015a131c48140ad8106021480440a79d223b7204fc9210c8e46140418087010a155c70488e0812f472c36a88930a5d00a604c809f014a15740c78cd7004e00a41e284c480ff240c4a68073928e021c0408dc50fde20843238083010a18641c288e080cb0204042806516d64862032c00500c900260588009010202147478f5f0eae3d6a032c28122b101267308dba808718bc1c9403f85062542012c5f90239006e72b80050dbe38b482d86cf06ae388a00ccd351a42199c69d400f8c12181c0ae8019003617fc518800f0c12181c01280430bfe28c4175870907620684652803f0806265c85a8d6d060605fc5e7404394560e8451882eb076203cc0ec81a109ba17fc65f84030506265c85a830302fe2f3c01f8b368037006451583a10c0e13c40ae80190de228c40ea81cd0bfe1604175870907621994304801b0c6618d433880ad113a04f402a84031f723f147e4800b1f823664251847509a1006e2ff868b027a0154032401985d6006400d80430c521c24102868a80870064314801b0c1219dc26f84e70dda1884350821c8037006430486070e12006a007c13d00aa003a01fc60904b2093c4cb927313c1006e0ae80250ea5006617583b10cca057430386090032006c0248329007e0734515822702be421477e834100021304838403f82ba181c3048019003601242ff8073001e01fc7e3803f02be30446bb80431f3606045b98b5d16ce025c5bf407f9f8e150c55f4073803217d430485ff0c0e0bac0ae897d12ba133c4af88a10d9e150c3708863105e3b940fa826307c6323c4a940498c0e17fc3048b1502ba006400d815f02b60fcc59b4025932e389a00ec58b04c5006e304801d003628aa00ec13d039a089c713401b8e4a17fc00d92530c6a0ffc01291de80371c943a282eb0e4a18241d8844d027a06840e682271ee2409c84285d72199006612780010c12057493982590c0e17fc8d882eb01da163c00c8c1513a6265c33b8f71204e42f484281852199006612c860902ba49cc72c80ed00fe00742c7916f0032181c2ff801b162a093c175846500920dac03980a7148e29bc547849707da3f02053cf67026e046c5814073946e279c57689fe809349cc72c82eb076206840e689af014d00660ae8607003609643049273049e0bac1d880cd0b1e00640d081cd132e278200cc0cd00fe0064069927305d60e943849305032e137c0248fd91e4a25c4072404985d6268200dc60924e6093c12c85f50bfe0bac07c801b003a01242dc80ff01a60e9406e8677097201cc47c9273009225c472c82eb076203940d081cd014d037651582eb02fa034c93983a50652396400091b102020cfc08287a319e211a41848521132e12f406e913c820b33dc6fa894b1b1d040636e86ab0a5503fe30482eb01f201cc12780ff02020e8c06a410184660d1207fc5f51b9a28aa072c36b01c903e6076807e81ef18cc1bd40f5814a04b495d40ef81ea13cc31d812c81d318d417281f2805300a431785b70c42237c31240e581d22852053c0e512e2029c4f040eb9a4a349c37f40e993462b4c5f781a516c100f601e811881bb137c26b863c807704046b781ad0075035e0908a6c81a30a5c0f291e8819300141bb40c383ea050a060c5371c89019e3818066817316dc1fe40b586be08c2055c35b190102a610889f2814f084c09740a3a1ba0b9a04bc53916c9025620d896680fb01f45e740938066236428e407d8c021b145f085ef2386082203dc3591b9101de39587f1106649241f68599060101ae30a8f5108de2802034c2d5051d019e382821a80cb3494226405592fa070c4504053948e29e42aa8a6c8097048c536403f807e281469940439372305c29c8bc2807f25845068539144100f685590a5084e3bca016c005007a00b4182838d006e156c0454037806e010c3198685092100b601b802d0e0e0e040218633007e012c02986850e21014e01b803f000a022c00e89a90e0239a4384805307220e2a029c73d1761012e065809709ed00fe0028043005a00dc3838381007e08fa021c03d006e18cc021804b006e00b42ff8701000a0f9437c86ef0bea182420483dd00a6419c39e4053888631fa025c04f0d0a1252021c005006e17fc3808e6907ca115404589a9071a0c1439e85f505dd00fe045845908aa26a405940378bfe00dc01ec63308b22fa419a8623032a19443a68cbf104900de01b803f0e7a00f201fc5f50c6600b4021803f09b213ac3438677187e277465f403f8c66125401f87108087064c4308e7a807b17d401b802d0c66) (q (ReplayFast.packedGroup 6 0x33fc64f8d0f079e037c03687330faa0fd40128127863e07e45854025803600941af8cf6824b1b1c364860d0836016c37e808904f6261414987410e2a3a8466a8969063e32f41af811c82131b2436384330c19041e35086fd0c49040e12b81031c2a32f4219807d1c2e109c713410585324c5c9134103820632f4121800100b637d406f8e2f0d921a8434e86c7081a385c20d82a68207016c121869d0d4a37d465e80011c2e037c01a842100fa489c2fc87311c4e47e49438e2b19ea0d1c7088dd919360cc46a487510099038601a80331b2d029e75d8d2880f31b2437c86c70dfa1b2c09e810880b701e43508249014e016c87e40a780f217e403e825d04be040a03cc6a5020e09741248079014e0414070812515e63432092c10704ba092403c80a7020a0eb436380a700f209740928dc31c2104963528388823f196417b8e2e820b1a8434e86a50d8e1bf41568f8f055e0d1c1c48dc305ee391a070c6c70d92041c03c81050c19029e36386c9020e094c03c825f0492097430680a701c2041608f914481c31b1c364860d0d4a038457980a31c4d038620d86c906a6363c0008cbd011600cc0f188630f5a389c00a90dd0be601bc7dd8200814f1a8434e86a50dfa0ab408240a38d8e05c203cc6c70d92041c12e860d0d960b5c16e80a300f2389c026813d122e006e36489ab003625aa03cc0a305d20b7416b824904ba094c34e86fd0d4601e429281c5088a12dc388836a81471b2408386c70c1a0ae4129825d0492097c16b82dd01461a8434e86fd0d961a8c03c8525088a12dc21d862507ca0a7c63f40a38d921b1c645860d0df21bf436589d91b1e000465e81e301c203ac09e8917014e2bec61480a301b9029e36586c714ae1be437e80eb027a245c01980a703f229e44b480dc81c3044c02640a78d961b1c57089d908361be435e86fd01d604f448b8af51cee3cdc29a80e107d2338428180a6823f0b7c168861682371b1c3658aa106ce2c2a08ccc790c8231f2087cc6f139231c2083c25f020d042602a80ea820f097465e86870c12035e71080d700f904167c783470e79040e65e8e2101af109470b407d82122f5c0028ac900fa001456486c5020a2f6c08780d702061ea4303851917bd04160878107179e04145c3811902360c1408f8d5d06e1047e083888d179d046e0028ac9020e2f3c360810f16be0bd45128f3703ea046c33583fa823700145648a0f124e2f0208ccb21000a2b2417986d3020e2f3c79b915b154614545e0410f820e2f3c087836714d5043e0028ac8821b048406e40d7800a2b2408680d7231e29aa06bc63b176a1bec0818f5701ae2662035c59d00d5035e5e0825b01ad04360838bce821317dc08141078c02040a082c28302072f8457380cb17c1010e02185af17f1040606d827b058903fe1268e26818314dc06040f996e607e455840b1a38602c2077cb5504d503965248688811702c41dd402d805a38dc04540dd94721a6467040cba24a02c2060c53d184102c68c386cf0d261a3c37380cb1866030429b8bd70162180c63a40cb8dce17e44288b2e818300142f640b190de2802056c6c9020500260048fac8153002408740a780121df204fc009252d025e004870e810f002415e408580120b2a026c04d1c4d020e26a89ee81031b54285852a80ff07e47df4077805e2f52039c46b220d01260398c570092182c5e2407380922f142fc920d1899012603f8c5500e601dc62b800515d61b1402482451e46310203fc0770c0e315a039c07318ae01de024905a80e726ec3008c45000a2bac0248c1907de4a4c2fb88050cbe3132024c049188a01cc3008c568093106c02487b118310126024807318ae469c6208531183101ce29b8c18809301cc1418b9100923062039cc5700cb0ee41a9404980e6019462b804917e20fc4060860917890196303807280931b7c024800500c90126039863300ee310400d8533150a1b9c0528df30d2201244f18aea80930024039863300ee006c5428c41014a0ec40d885330dce37cc3488863105e2c5c62986ed09fe21ac413846d0cca16ec48e88990f360bf442a89bb0b6e16d42c685870092286c89080e30942070420d8a0280ef01cc0028aeb1cae2a1430482e1015101ce002807318ae2bac0328e5715862a140fa836d09520fc44aa8bf080e7182c039800515d501ce62a8bc507de45940fa81f9150a01cc3358bf1151a314c31780771d1101ce0258a2680cb30645138aeb0246248c62b406180c209e413d8dd480c3361c13b8d8a809b0054692404789560134023825d2179015e4bc831d0291013625584a121ed011e25584a721ea425c0238f8104ee41f2023c273008e0134819827520f90126052863b00c20c9440f8499112e16548e8403f9c160dfa004c009007e218c8c386cf12861b9c48c85370bf223f201fc727001300fc004808313662462004c009115100fe00288ca8013254401f8065000a23b400486070102021445c88cb129a1b1447f4047890239d2004c08700ae02040248009008e341c04f887280af012402b8e25008e002404b40578012012471b8081010e02147ae40478092020c04080851e8e011c0248057246e464c0398d0c80af00840c780490012011c378921b00ae084413e807f019622c433592371252363415780f524120d3a03fc18f0092011c13e807f12b6) (ReplayFast.packedGroup 6 0xe400986bd00ee17e401a803300da4a2439c829b2446463416740338d9600c401780331a3201bc67440358d921b1c36582730116025463d8a57006902563658b090d92395c63e408b8d8e1b2c58486c91b0607e463d920d18e101de12b804080a300bc8df8ea0806b1b1c3658b090d9231ec0288035244e0414398807f240a168471c4035806200d444440518d921b1c63d86cb1612166c7f7807f106e2d343d9835f0a9a0c5a020c6c70d962c2402d801b010607a4031807d0072004c364826303ea17e4000829900a2057403887310e72481491182c904e601dc63d8c8b0082166c0f0807f262901de7368225011646840e840518d962c2437c86fd00a2025407540518d921b2c028813f027a0c1c0d9827300ee33da04ac9d7024230ea048c05b0df218141e540839c6a004c02d826301063354365801500de328a041ccd5002632bc65980390d3a1af43518c9f022e14741948a9d13f1018e01c801300361b2436386bd0836018c6688cb3010633140488caf0c1a078c2e78e39183a1e2c64f87e3145a3324666849f021502460318e348107006c0318cd108523352031c01b00c6020c70c8e7c8107006c031841b0106095c71040838d921b1c00d860d0b9e397c0098dc700721af46d08e4f183a1e2c68587e3145a2b947374063884a10bc73140398036016c7018cb903d200e43989205002636c43638063010602446fa817513b202546c581e31c0e028c0e68c95065208a458782fb1319025602d82571be9024604186cb027a016c0ba8df48107016c69080151c0d018e01c873324fa016c0318d2102ca381a031c15d00b61b2436591b5027a06840318cf3005e24cc0488dfb08da0c4a031c15d0d9602ea01cc05b0d921b2c1168dfb00723594750806d00e2362c679803102ba34846fa8057236a04f405283128073016c2178e06804b004c00d805b19a2371c7018da103d2095472740138036004c1268e2080270934121805b020e009436486c70c1a106c0098df51b1e376401c800d1c5e00fe307865880271af405882350d421bf4009803e80831b1c3648c7b0dfa1b2c96c88ab1c2a1264171403f8d8e047a012c1070036009201cc0330d8e1b2c3338b09053a1b24944922703f21cec63d8c270ffa2b1481c84d2804b17e412680d6803b016c0308cf319d209d4677401b8d3a1a8c48580950836006c081801d1b4a10cc72a80e1004a03fc6e540259cc61a74351806301823a1200ec03f012a106c081801d08660104041802500b647e490280d100720312068cd831466361a062cdfd1b6237ec1e780c48073393c01c8d9f1b79020e0818095003600fc00e84330082020c012c7310836489c01240838866106c8fc80d1010637846cf8de481a3106c6cd8d9f1b2d020e8fc8ceb0836016c0418dfd1b3e37ea041c41b0d3a1a8c06f829701a209d403683790e72488c16283b1074e14aa00ec0db0036036434e86a30a4a14ac2e7801d002a006c363808305ee34ec3f68e2e810715fc37c86c70d46020c67684f902e24be40e783ac803b006c08186f90d46028c2bf92f9003a45a439e808309f1007602d836f039e23c400e40db8206006c04a80d900b61a8434e86fd0d4613b47c18621047a0ac4131852b01b60ce439e40db8dfa1a84310805b051a173c36382f71c1a36a46f88275154103662e7869d0d46030667a8524807f00fc34e86a3121500fe04a84330206006c20d85f9196a3374083803e812b006c08186c90d8e01f430685cf012a33540608cc5083e3322060ccaf19aa016c65c86c90dfa100c245846d0526327c060898509ae13a43a08bd301aa393c1588cb2812b1b2436381030c1a173c03e805b0d921af406c809501b5041e1268cbc8073016c6fe8e4f1b81006e00d85f9007101be0ba80ba804b106c02d86cb00da01bc012815d02ca02ec69040e18836173c02d8cd51c0e398c219803301be395403683cf0e6247e49028413095a3a142f18dcb018b078c06240398036173c081805b0d921af403e80d90072335406dce071cc6108472a84030916343c7138c1d049a372a01cc07d0206016c364809519723304664829b00be107c662840308fa122c2368ccd193e129401c80db04f6060c0e0880119b1025603e805b0d921b1c37e842d084e392c6fe8403091611b41498d0304f606a40ae809481b332bc6cd84271b49030603e80c1263d006e00d8f82807f33146648caf00c632ca012c05b01be0364679401b8d8e1b24306841b02060424020805b0df20dfc2c88ced08da006c6fd8dfd1972381c0128d21024a33cc750926f020d00960b28d748037040c0848041003600946cd401b8206042402086c90d8e183420d80e101be01b4399927d06fe1644676846d0df2261401f8e630036340a01fc10302120104012401b807e006a070c103021201040128cc8808303846628041195d00961bf859119da11b436386c90c1a106c08481030df200946578d971b4a037c036873324fa1f549898d19020e33a4092c03f2271041e02d8061109900961bf859119da11b408481030df204940128e91007e006c66a8e550f6e39ca01fc59106fe029401f89c112e5006e2c88e910d921b1c3068567097e44e4093801b020e443c39e41278d8e1b2435e81272322316a093c6c70d96049a012c46d0d8e1b24306841b0206016c37e86cb0526)))) (q (q (ReplayFast.packedGroup 6 0x26f40738085065e07d405885ff231600ba01bc0330722005c31a803723a201a496d8383035e07d41c682f1013e1ebc06f4037806e17fc40180410c12015e5dd807c808300cc00b8c5911f607bc182824f15e500de0208725006d00ce019804184b24b6a019c6350e4a00d431a801700ae1c1c4b240178e120b9400b803300e2139c07b804123fe027446191188083005c0198071039a182406785d303a6040c09e808a8067005c0ea82e50c6a005c0e685aa802f1c2431a801700be00ca00bc609019e005c4cb87090c6a040c09e8d390065005e17287090c6a270400b80b50d160ad402083ae816b1c244e086350ec2047a00bc157016a03a411b801681d307140744125880642d208fc217006504762ff918f005f00bc63f4079805e01e203bc02f00ed03e601780f8823700bc17c4119805e276200fc02f003d014e0178052821f00bc20a410b805e322a084c02f02b1041e0178476820b00bc2574103805e25f2080c02f05ed03fe0178dc281f700bc4ef40ef805e2c92075c02f15c103860178a7881bf00bc5d540dd805e324a06dc02f182503660178b8481af00bc63640d1805e30f2065c02f14b103260178b10818f00bc5b340c5805e293a060c02f13fd02f60178a3c817700bc4fb40b7805e27ea058c02f1921019643c82ed00c902ae01780c71bf231fa053c02f16a1028e0178aa0813f00bc5854097914a012204ac119021d00be065866f005d024e10a8150812318bc32882c2811f158c024408b84c21e02044c0b500a10216469820681070fac03e405f80be1bdc19d405f84b21c941d883bd0ece02dc16e879300be1bbc37682730f1e0a6c4249237138a119c3258799093612e41e980850cce1f6203cc083015601e44ed8c3c810700145854079838a28f203bcb0b02423c9c06e40718c7600fa037d0b72162153c806406d8aea10ec03e406594a61eaa006c00d01dd018e006871880c300341b9405b801a04e202cc00d1385015e006875a80ab00344154017801a005a028c00d127101360068ca4808f00341e04045801a26b2020c00d255900fe00691348077003492c4039801a356201bc00d199500d6006913c8067003437f402f841a00ba018c45b00f900be01786bf165e40f2017c06500fa240429b8c2a804b14fc03e401d8d8221e46e7831a80270fbc009401b87de01f200ccd7f001b003400d80450031006e00682610099006634e86a30a550056214807c801b0054304800c802b005400c807d0036109c217800d003a139c72f4015803201f400d84270d3a1a8c29580150d8e265c697816b1c2d006e00d8f830b22006400a8ca3197a1b1c0ba89968037006403e8cd10846332200cccd500fa1b2400d8018803b01f436480198806006200dc07d0032398c36483f300fa10942368f83001a016c3518e7d1c0e139c23e848b01be39cc687802f2262152c01b898b1e1606841324019a64a0cca009c60900f9003601d800d02de05d41b7835f02ba00d402d801b010607a401c80130032005473e8dcb1aae199c7428ebb1502390200cc05b03d2346c00c8d171502029a006c03b0106018c01c801300361b1c365800d1b8e009469a813d003a06840d98da10d5e342a012c0390036004c0068dc7053200ec02d808303d2018c36486c70d7a1b2c018806d0e621ce412b80bd24463684012809306521b4c064805507620ef40d082c5020238f4685832b035e35e407d81b9012e027c0c380150b4a110402385051085007602d81e90d921b2c09e8057034206cc13980511a150036031807d0bf200e401a86670076016c00d808303d2018c00986c704ae00cc03687310e724814911800d1ba236a414c81e301260ca406483b1077a04040208019002a3a12006c01d1b0636b401f800c803b016c0f4806d0e72488c39886c90d8e1b2c02c801d00c233a468c806f114225f4391895c80df481405e81a1035e357c07d8d870d8e112c68f83291b260ef406440618532481402d81e90d8e024c727832901920ec4162827304ea01840e686c90d8e047408d8c7e80c31b2436386cb00aa347200ec29900da1ce4911873324fa1b1c00e809302020ca41d880c8803b1b2436386cb1a3200740d088a1033a25f200ec089003a023a02cc06d0e6649f4398920500b61b2c09e81a100b2018404740598d9604f40d986c719d2078c049832901920ef4020403b806a016c00d808303d2018c03e803900261b2434e86a50d96098c2fc806f1c42000433382991c5e0164398873324fa00ec7158cf5068e01e40d0804d23be06cc1838cf704e64bda01dc4a10075016600d80130072018c041803500b6098c03e85f900de07a437c86fd0d963a840368cf7006202ec075403b80b22c346b4803b009901be02d81e900b21b2437c86cb0d46057403887310e72488c03783b10796071471080010cce0a6471782c519ea02441398e2b0abe0c1c2508199161a35a2037c739244607d402d81e900de1b2436386cb00020a64162807701162ae43918ab281171b243638553231e2e6203bc6c90d8e1b2c6458ab515862e5a037c731240a07d436486c70d960aec000806f191608ac71c8e6d0da207ac88e8af680df4834364869d0d4a1b1c35e86cb231a21e4512839105da2bec1a38ad116890106365813d0ea206cc672815519f500d6020805b0036020c0f4806300fa) (q (ReplayFast.packedGroup 6 0x28c134809f05ea008c06f804100e5008e058810b11d220fc427883b01bd003600680d88043004c06e400d8042003200ec01d0006002a00ec0df01fe123404540138026007406880d70c1217fc07389e5005d00760688005013e4274009801d00960b1c05e8121038e046200ec5ff005e004c00e8023006600b406540338bfe00bc383805b006500b62ff802c803b004c002804b003a03040fc801900a500b60d5802e805317fc014401381a217fc009802e804f009c0018130805742fc807854f21710066002809f01be0c3c3628019060a1cb41c4401981a2000c04f80bd024600b2005c00b0032009c27240198032002e005808b061e00ac082811d021d00ae051800b011603742ff802a8017010c051803b060a022c362830f008e01240458513014600ec18286dd01160c3c37881f503f202e4017862b0b5207b4056805107ca04cc0278a6d0236002a024c043014600ec182866501160c3c36280b110f20bb40238acf005e01a436285132312213c6ed847a808f040c07d815706be3a4c4cf4043a12600ea020c1f9012100fe1b7801e8077022c362887905da053c045830f00730514068403598ca00ba016caa3014d00ae18a802e80533cac0174027804618ac006c6f1003200fc0064019804e0344361801901be2aa406e40278bfe008e002809f005e463c00c40218df6000c31680aa8033000c051400d81160014734800d01a2000c01d870d0bfe00bc05181f909261bcc08c87b3159e2b4400e8113014e443c00d400d800a034403b8007838a0462001c007039a00640c78021001a02c4049862f23262a04001400d8032001c0e68021019205ec011802f001a464c91b802c801b00640108387031e1bc436e80270c760294335800d0405009e011802f003203240bd802c80430e2400c80c90092008c017930f00460bfc04f801905e203240bd802f0d820bb401080b106223b3c0fa866b01b50086176800705fe027c1788019039a1bc402a90990c5e00a43d040198716001c01380210b260062010c6f1000e01540e680271e72167c0108d11071a0eb435686b705fe0ac404f85e900c202c2013cd11000e071c451838d0d5a0c347e840218282001c1c581cb0042228c0724021800e073401180210de2015401786c11e72033c2fe859f01620f8406a838d05621ab406e80db0bd204040354021800e001401a4007804600bc360802b0042036c01380070c9a00e41c5817b016201247674039804e032403840278042036c06b8023005e1b0406e8027007202d40728107096500e601080dd01ae00e405880db087e008c01780db0d82041c4224039804e00ac317838d07160bc417f83910086010404f80df03ea480c10f4027805600e42d7802717f202644bd832e807303240bd8021004600bc058802d81b60344083813e80430084026870d009a0f2491b402b8de200ac064802d01b618ec052804d004206d43868005038a0f0c01c838f12ee198a016c02b0192042c011802f08da01c406e802d008e0404083857080e3001c1c5402b805602c40238085000e0e2490482f10c9e19440618040808f008c017804701b6042c2cd80d701ba00b4038884f105e041c2de4071806e18bc3348a290c7e0ae4001c003113d011e31786f1014a013401092370e1a011c169402b8216035c011802f0056036c31d804d00421c3406e80050a32027c40280d100f22a9408c402b804600bc21f802b000e035c085859b01a21404002809f14263d9408c85fb0482029a015c60f005e042c2cd80dd005a040430940238bde00ac2ff8005013e008c058821100c3042c080806101b500ae2ff8d5b0de200ac6b185930e1901a62f7810080931404068402d81ba131c06b402b819200b404b80490d6a0f7c01540618e5e32aa015c639016600ac56c85cc805b0324047402180320294380800700d20084016848f043232fc4ad402d80321c040038061005a0294034863b0a1900d600c86f1014a18ec06481b5038e164c01a80491a6e4aea02cc35900e1007e2188005013e10c40a48431003e0734002807b0232051c1ac800f00b2040432c813d1f9101668498005028e144c77080cb0bde03e200fc70b00b201ec0e68431016e2b5c0578005028e007c04f8109114e031404680ee816f10c400280bb028e052c0609093016d052e0a38ee080f710c4002809f0e16052c03d839f1d92001404f8147058e03620a5c4310295053e7dd80a682930524053414b814e0014218809f0293051c55140b7954602da038c0711471051e21880d1039a00140a2c09f024602f20a1cf6f210609ec8124141816a012209fc50108f101f6207807c8277107403e4139899601f209bc42300f904d6210807c825f109403e4129884e01f2093c42b00f9047e29c807c8223132403e40f7883e01f2074c42f00f9039e298807c8093158402440e58aca0122067c579009103260c98048816b1424024409da3a20392007c005001d01a631a8068812317bc017408b800a027a042c007116101c617a82f30191017e261807c808328fc04f4037861a3fda019ca170161001e170800704ae4b6a003c5ff000e00dc0198017075648dc4b940078c6a005c01b8033000e0eac0018972800f00cc0178017006e0ea47fe83ab194e091c4b992db03ea462c05880070222024201bc033002e18d401b897303ba) (ReplayFast.packedGroup 6 0x437a00fc3b509e50046015813100b2439a001c001001200a403080690026005c0058007004e0054007800308a601ea007c01300520004007801700623002007c08300be3082001c3e5092209f431680590056439a000c0290026001c008800100fa009c40090af005a003a000c013001201a4000800300ce009a001c00901a6002c00b80131aaa08ec201802900d212d4245803d00a6000c1e340018012034c00580170026355411d80010052100c00880070042009c40084b509621224876861f003e039c1b28c33187615c4615402d80a6149a010c017002604dc0748ef722de096402983c7079a3fb47e180a92045004600480290096057403480d30026005c00590b52156355411d8001054a00840b68efd002200bc01340118026005c20180090936001c400848b219600447b84021808238a400980171fe62dbc0f19027239e018a004c013000e0024014909e801f03dc0948ef4801300840ae8013004e00940b6817304be09641278009210a3f1c0718ff3004e002c0038115217a32d424f90ab0b4e2bc48384009804e00a400486fb008d00260098137001600941278001004205cc0b6815d000e002465a806720da3fb46a78fc28013004c09b8025049e000412c825f004205cc0b6807501da00b40ae800f00ce0a940338fed21823f0c8408331037a128c004400f8076003c01b828d1d4604c2016c0210026005c0058007000a012402786fb213e009c012805304be096412783451ad60e4465a8621051a08e48c6803f005a0054073829f007100b65a98c8f006900860098007008200a4023909f0df6009c016812b0042093c012c025005f3bf409790bc804b03a409b8ef6804301c4009805100e601dc029802f04c601cc0108013000e0134012809b056d01461a58345060a016a026c0210026005c017805300e6098c77e809b024e0492016c013000e00a484f802700e20084005806f009a015411d802d0ea20172026c025003e044407389b0805b00b42d380210342013402889c702222602026c001215640448668ff30b4e0a940dc80fd09461784043837902720192016c04d005901460d6805102bd0026071800880cf429409b90aa80ab019c0368259002e09841278081061600ec03c8059008e015485a408180da0984013824f000e196403d811500fb04dc857407b8cb204ec00a802b21fd01e603c90db21c604ec86a407980f2436407b90d280f3005409b90ce80cf005c6aa405580ce039c02a407781e603b400b8d5500d9016602a801b00b1003e00781dc80e7003c04e40038102000a038c00f23a1019e033800280df003c227406b817e000a034c00f03dd0196007821a80c3003c4de405d801e253a02dc00f075501660078cc680ab003c6b34053801e3a5a028c00f18b1013e8d38002809b003c8b4404b801e2922024d2550005011e73f800280871b5c00140418daa000a01fc00f171d00ee00783a88073003c5c94035801e2972019c375000500be00780f1013900b600781de804f000c30580030bee009a015c09500360d92013c003218e00ac85d812901ee3bec859825f210600b4300824f04b2101c00090252186009c01790a9056a432483786110bb2212a013c00f218e04a477d802b004e0ca40b683ad1e41009e86381291df6097c8418001005614743c3916b004e05b40b98ff1029a3f12017c3d502da05cc7f880a91f8900b600190c702523bec303825f113a3dbc841802b1c3e09648128143049e000414c81e3183a045c80b825100fa432432c860f005a0ad483790a900ba0e5c3af402d801e0ca433081ef02da3c82015c0031c3e431c00590bb025203dc77d90b324e6067c12f8f6f0c0e093c12c81fd210600048128185219100a64488002804f000c0098891218e009608f80251841007e00186011842317400d80030bee3cdc631401d803a005c615401d800a000c00f8c2111220d8400f8c2115c62ccc00182450039008e1b08002803f003c001801f171e16040028ae300423d5c305811111ba319415c82bf03ea4b8c53d4021801e076a00fc0030c0e30ea00ec2f303f628e2006c00d011d006600d8808802f180400140138c16000a007c28300050036037851b026a00aa005c5f70005001e30380038116001c06c8003061e00e436286f30f660034849814e800f000c18780391dc1000e003800301b200340e2811909fa0342003c00d000e074c00f400780161b140038859104e035c08880d101ce1632005c603006a00ec0174007801a037400b8013001e009c045800701c200a406340078116002c007800d0242001a007c005001a003c00c800b800a027c06e800d002e002c02c800e80330dbc0814013801e00fc006400f81ba003400781190c1217fc00c822f0025006606e800d002e001401780eb231e0382009c0dd0c1217fc017801b13c9003600680d10026022c36186f30f6602f489780d880270064005400d8042003406f801301a2036c00e8ed50145007600c80d91d1220cc002809f09fa3ecc08c81f5003a0ae401180b100b6071c38640239db22994017401d81be1fa4243400d800a027c00680d109fa0464011802d003a3ecc0fa81ed09de10042d486ed011100b6016802f006600ee0fc80a280673ecc006402d800a39a4016800c80470014734800d004600b6032809e804702c4002800d0042))) (q (ReplayFast.packedGroup 3 0x6c4f28ae280030974000400d84ae0002004c0330001001e01180008007006c79b400180260024069800100d6000c01280170026001c004800100d6012437d80d300060044006804b0dea010c0078305008a442a007c0130002001c004806b01a6009c400804b00b6429a006c061019a003c07a8027100212c409680a124ce0032008c00901a6000403580030026005c00384f300ad003e007801501d23bd2007d0b5024e3bf2001c043049e014c02840018012034c005800700020f94001865906320c8c0078026800700041f28009005201840348013002e002c0038003096213cc6b9801f005604c4008805901ee) (q (ReplayFast.packedGroup 2 0x31d45a489d10242047c17980188003005400680010026003c001800f002e30ac086801c8007001c001859b0036004200ac013001e005408f8003003b005c00489ca802b005c0038c2b0b36005400dc07f1665005600b8c2b001a00040098011803a29ec33180311e6d003e0098009002e25fc57e8ae3023e) (ReplayFast.packedGroup 0 0x4c00280170016000c0008c328007001c004800f0002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38639 : (runProg 6 (evenMask 217) (s38639,get4 s38639 0) p38639).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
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
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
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
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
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
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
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
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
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
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1882 := (m.upC 36 0 [38, 32, 44] (by decide))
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
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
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
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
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
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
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
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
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
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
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
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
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
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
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
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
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
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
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
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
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
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4725 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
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
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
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
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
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
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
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
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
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
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5914 := (m.poolC false [27] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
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
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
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
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 36] [57] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 39] [57] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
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
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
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
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6553 := (m.poolC false [27, 43] [57] 0 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h61 h63 h64 h69 h79 h80 h84 h85 h94 h99 h106 h107 h108 h110 h116 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u20 := (R u84 Z970 84)
  have u43 := (R u107 Z2189 107)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have good : Claims4 f s38639 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3708,(R Z7283 u108 108),(R u1 Z3 1)⟩,⟨(R Z888 u20 20),(R (R Z4978 u63 63) u127 127),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1757,(R (R Z5742 u63 63) u127 127),Z1757,Z1757⟩,⟨(R u116 (R u84 Z2707 84) 116),Z6512,(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3881,(R (R Z7690 u28 28) u99 99),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5288,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1954,Z5863,Z1954,Z1954⟩,⟨(R u116 Z2917 116),Z6680,(R u116 Z2917 116),(R u116 Z2917 116)⟩⟩,⟨⟨(R u65 Z418 65),Z4542,(R Z7843 u108 108),(R u65 Z418 65)⟩,⟨(R u121 Z1270 121),(R (R Z5411 u63 63) u127 127),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u57 Z2089 57),Z6072,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 Z3301 126),Z6848,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨Z609,Z4810,Z609,Z609⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z5583 u63 63) u127 127),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2454,Z6292,Z2454,Z2454⟩,⟨Z3498,(R (R Z7018 u99 99) u108 108),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3757,(R Z7518 u108 108),(R u65 Z26 65)⟩,⟨Z915,(R Z5019 u106 106),Z915,Z915⟩,⟨Z1822,(R (R (R Z5773 u63 63) u106 106) u127 127),Z1822,Z1822⟩,⟨(R Z2767 u85 85),(R Z6550 u28 28),(R Z2767 u85 85),(R Z2767 u85 85)⟩⟩,⟨⟨Z291,(R Z4082 u106 106),(R Z7729 u108 108),Z291⟩,⟨(R u7 Z1143 7),(R (R Z5312 u63 63) u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1986 7),Z5956,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2951 121),(R Z6738 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z456,(R (R Z4647 u63 63) u127 127),Z456,Z456⟩,⟨(R Z1337 u94 94),(R (R Z5453 u63 63) u127 127),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R u107 Z2228 107),Z6126,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3326,(R Z6874 u108 108),Z3326,Z3326⟩⟩,⟨⟨Z652,Z4856,Z652,Z652⟩,⟨Z1581,(R (R Z5646 u63 63) u127 127),Z1581,Z1581⟩,⟨(R u57 Z2516 57),Z6382,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3546,(R Z7083 u85 85),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3805,Z7579,(R u1 Z45 1)⟩,⟨(R u84 Z999 84),(R Z5198 u106 106),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1882,(R (R Z5822 u63 63) u127 127),Z1882,Z1882⟩,⟨Z2826,(R Z6586 u108 108),Z2826,Z2826⟩⟩,⟨⟨(R u7 Z314 7),Z4294,(R (R Z7753 u28 28) u99 99),(R u7 Z314 7)⟩,⟨Z1198,Z5356,Z1198,Z1198⟩,⟨Z2036,Z5994,Z2036,Z2036⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z6760 u108 108),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R Z491 u106 106),(R (R Z4706 u63 63) u127 127),(R Z491 u106 106),(R Z491 u106 106)⟩,⟨Z1384,Z5494,Z1384,Z1384⟩,⟨Z2261,Z6180,Z2261,Z2261⟩,⟨Z3375,Z6900,Z3375,Z3375⟩⟩,⟨⟨(R u7 Z725 7),Z4885,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1641,(R (R (R Z5671 u63 63) u106 106) u127 127),Z1641,Z1641⟩,⟨(R Z2585 u54 54),(R Z6422 u99 99),(R Z2585 u54 54),(R Z2585 u54 54)⟩,⟨Z3609,(R Z7129 u28 28),Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3858,(R Z7615 u99 99),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u116 (R u84 Z1016 84) 116),(R (R Z5246 u63 63) u127 127),(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨Z1918,Z5845,Z1918,Z1918⟩,⟨(R Z2876 u127 127),(R Z6636 u99 99),(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4419 u63 63) u127 127),(R Z7783 u108 108),(R u7 Z341 7)⟩,⟨(R u84 Z1221 84),(R Z5380 u106 106),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2067,Z6030,Z2067,Z2067⟩,⟨(R (R Z3092 u52 52) u64 64),(R Z6823 u85 85),(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨Z550,Z4749,Z550,Z550⟩,⟨(R u84 Z1429 84),Z5540,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R Z2344 u110 110),Z6240,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3427,(R Z6982 u28 28),Z3427,Z3427⟩⟩,⟨⟨Z811,Z4929,Z811,Z811⟩,⟨(R u65 Z1704 65),(R (R Z5707 u63 63) u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u116 Z2644 116),(R Z6462 u85 85),(R u116 Z2644 116),(R u116 Z2644 116)⟩,⟨Z3649,(R Z7217 u28 28),Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3715,(R Z7338 u85 85),(R u1 Z12 1)⟩,⟨Z897,Z4996,Z897,Z897⟩,⟨(R Z1762 u106 106),Z5747,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u116 (R u84 Z2711 84) 116),(R Z6520 u108 108),(R u116 (R u84 Z2711 84) 116),(R u116 (R u84 Z2711 84) 116)⟩⟩,⟨⟨Z247,Z3982,Z7697,Z247⟩,⟨Z1121,Z5296,Z1121,Z1121⟩,⟨Z1962,(R (R Z5867 u63 63) u127 127),Z1962,Z1962⟩,⟨Z2924,Z6708,Z2924,Z2924⟩⟩,⟨⟨(R u65 Z427 65),(R Z4566 u106 106),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 Z1277 121),(R (R Z5416 u63 63) u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6080,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u126 Z3305 126),Z6855,(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨Z623,(R (R Z4825 u63 63) u127 127),Z623,Z623⟩,⟨(R (R Z1495 u85 85) u94 94),(R (R Z5607 u63 63) u127 127),(R (R Z1495 u85 85) u94 94),(R (R Z1495 u85 85) u94 94)⟩,⟨(R (R (R Z2478 u16 16) u46 46) u64 64),(R Z6356 u85 85),(R (R (R Z2478 u16 16) u46 46) u64 64),(R (R (R Z2478 u16 16) u46 46) u64 64)⟩,⟨Z3505,Z7026,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3763,Z7531,(R u65 Z33 65)⟩,⟨(R Z941 u20 20),(R (R Z5041 u63 63) u127 127),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1829,(R Z5777 u106 106),Z1829,Z1829⟩,⟨(R u126 Z2800 126),(R (R Z6556 u28 28) u108 108),(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R Z295 u69 69),(R (R Z4119 u63 63) u127 127),(R Z7736 u28 28),(R Z295 u69 69)⟩,⟨(R u7 Z1149 7),Z5319,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u7 Z1993 7),Z5964,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2955 121),(R Z6744 u108 108),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z465,Z4659,Z465,Z465⟩,⟨Z1341,(R Z5466 u106 106),Z1341,Z1341⟩,⟨(R (R u107 Z2238 107) u108 108),Z6134,(R (R u107 Z2238 107) u108 108),(R (R u107 Z2238 107) u108 108)⟩,⟨Z3333,Z6887,Z3333,Z3333⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4861 u106 106),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R (R Z1602 u79 79) u127 127),(R (R Z5651 u63 63) u127 127),(R (R Z1602 u79 79) u127 127),(R (R Z1602 u79 79) u127 127)⟩,⟨(R u121 Z2538 121),Z6398,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3559,(R Z7091 u108 108),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3821,(R Z7591 u28 28),(R u65 Z65 65)⟩,⟨(R u116 (R u84 Z1003 84) 116),(R (R Z5207 u63 63) u127 127),(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨Z1894,Z5829,Z1894,Z1894⟩,⟨(R Z2849 u63 63),Z6600,(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4310 u63 63) u127 127),(R Z7762 u28 28),(R u71 Z319 71)⟩,⟨(R Z1205 u20 20),(R (R Z5362 u63 63) u127 127),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2047,(R Z6002 u99 99),Z2047,Z2047⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6775 u108 108),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z514,Z4722,Z514,Z514⟩,⟨Z1390,(R (R Z5502 u63 63) u127 127),Z1390,Z1390⟩,⟨(R Z2267 u43 43),(R Z6194 u28 28),(R Z2267 u43 43),(R Z2267 u43 43)⟩,⟨Z3382,Z6926,Z3382,Z3382⟩⟩,⟨⟨(R u80 Z798 80),Z4892,(R u80 Z798 80),(R u80 Z798 80)⟩,⟨(R u80 Z1652 80),Z5691,(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨(R u116 Z2602 116),Z6432,(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3615,(R Z7136 u28 28),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3862,(R (R Z7636 u85 85) u99 99),(R Z162 u20 20)⟩,⟨Z1032,Z5256,Z1032,Z1032⟩,⟨(R Z1922 u69 69),Z5850,(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),(R Z6644 u99 99),(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z363 71),Z4462,(R Z7798 u99 99),(R u71 Z363 71)⟩,⟨(R u84 Z1225 84),Z5395,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2071,Z6046,Z2071,Z2071⟩,⟨(R u116 Z3115 116),Z6830,(R u116 Z3115 116),(R u116 Z3115 116)⟩⟩,⟨⟨Z574,(R Z4774 u106 106),Z574,Z574⟩,⟨(R u84 Z1434 84),(R (R (R Z5550 u63 63) u106 106) u127 127),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨Z2403,(R Z6254 u28 28),Z2403,Z2403⟩,⟨Z3443,(R Z6992 u28 28),Z3443,Z3443⟩⟩,⟨⟨(R u1 Z825 1),(R (R Z4936 u63 63) u127 127),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1720,(R Z5714 u106 106),Z1720,Z1720⟩,⟨(R Z2665 u99 99),(R Z6472 u85 85),(R Z2665 u99 99),(R Z2665 u99 99)⟩,⟨Z3663,(R Z7244 u108 108),Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3733,(R (R Z7358 u28 28) u108 108),(R u1 Z16 1)⟩,⟨(R u84 Z903 84),(R Z5002 u106 106),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R Z1787 u43 43),(R (R Z5751 u63 63) u127 127),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2735,(R Z6534 u28 28),Z2735,Z2735⟩⟩,⟨⟨Z269,(R Z4011 u106 106),Z7704,Z269⟩,⟨(R (R Z1127 u85 85) u94 94),(R (R Z5302 u63 63) u127 127),(R (R Z1127 u85 85) u94 94),(R (R Z1127 u85 85) u94 94)⟩,⟨(R Z1971 u110 110),(R (R Z5871 u63 63) u127 127),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u57 Z2940 57),(R Z6724 u99 99),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z436,(R Z4581 u106 106),Z436,Z436⟩,⟨(R (R Z1310 u28 28) u30 30),Z5429,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u121 Z2128 121),(R Z6088 u108 108),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3318,(R Z6863 u99 99),Z3318,Z3318⟩⟩,⟨⟨Z632,(R Z4839 u106 106),Z632,Z632⟩,⟨Z1553,(R (R Z5631 u63 63) u127 127),Z1553,Z1553⟩,⟨(R u80 Z2489 80),(R Z6364 u28 28),(R u80 Z2489 80),(R u80 Z2489 80)⟩,⟨Z3521,(R Z7041 u85 85),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3778,(R Z7547 u99 99),(R u1 Z37 1)⟩,⟨(R u84 Z945 84),Z5047,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R Z1839 u52 52),(R Z5781 u106 106),(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R u126 Z2809 126),(R Z6568 u28 28),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u7 Z302 7),Z4227,(R Z7742 u28 28),(R u7 Z302 7)⟩,⟨(R u71 Z1172 71),Z5338,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u71 Z2007 71),Z5976,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z2959 121),(R Z6752 u85 85),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z477,Z4674,Z477,Z477⟩,⟨Z1358,(R Z5471 u106 106),Z1358,Z1358⟩,⟨Z2253,(R Z6144 u99 99),Z2253,Z2253⟩,⟨Z3351,(R Z6891 u28 28),Z3351,Z3351⟩⟩,⟨⟨Z683,(R Z4865 u106 106),Z683,Z683⟩,⟨Z1606,Z5660,Z1606,Z1606⟩,⟨(R u121 Z2547 121),Z6406,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3568,(R Z7107 u85 85),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3828,(R Z7596 u28 28),(R u65 Z69 65)⟩,⟨(R u84 Z1007 84),(R (R Z5221 u63 63) u127 127),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1899,Z5833,Z1899,Z1899⟩,⟨Z2855,Z6610,Z2855,Z2855⟩⟩,⟨⟨(R u71 Z329 71),Z4342,Z7770,(R u71 Z329 71)⟩,⟨(R u84 Z1209 84),Z5369,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2054,Z6010,Z2054,Z2054⟩,⟨(R u57 Z3022 57),Z6807,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R Z519 u43 43),(R (R Z4731 u63 63) u127 127),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1421,(R (R Z5508 u63 63) u127 127),Z1421,Z1421⟩,⟨Z2313,(R Z6208 u99 99),Z2313,Z2313⟩,⟨Z3388,(R Z6959 u85 85),Z3388,Z3388⟩⟩,⟨⟨(R u80 Z802 80),(R (R Z4897 u63 63) u127 127),(R u80 Z802 80),(R u80 Z802 80)⟩,⟨(R u1 Z1666 1),Z5698,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2625,Z6446,Z2625,Z2625⟩,⟨Z3620,(R Z7155 u99 99),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3868,(R (R (R Z7648 u28 28) u85 85) u108 108),(R Z166 u20 20)⟩,⟨Z1049,(R (R Z5267 u63 63) u127 127),Z1049,Z1049⟩,⟨Z1928,Z5854,Z1928,Z1928⟩,⟨(R u116 Z2905 116),Z6656,(R u116 Z2905 116),(R u116 Z2905 116)⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),Z4482,(R Z7812 u108 108),(R u80 (R u71 Z368 71) 80)⟩,⟨Z1235,Z5399,Z1235,Z1235⟩,⟨Z2076,(R Z6056 u85 85),Z2076,Z2076⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6838,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z580,Z4787,Z580,Z580⟩,⟨(R u84 Z1438 84),(R (R Z5571 u63 63) u127 127),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R Z2425 u63 63),(R Z6266 u99 99),(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3451,(R (R Z6997 u28 28) u108 108),Z3451,Z3451⟩⟩,⟨⟨(R u65 Z847 65),Z4946,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1729,(R (R Z5731 u63 63) u127 127),Z1729,Z1729⟩,⟨(R u116 Z2697 116),(R Z6490 u85 85),(R u116 Z2697 116),(R u116 Z2697 116)⟩,⟨Z3675,(R Z7252 u28 28),Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3752,(R (R Z7502 u28 28) u85 85),(R u65 Z21 65)⟩,⟨Z907,(R Z5013 u106 106),Z907,Z907⟩,⟨(R Z1791 u43 43),(R (R (R Z5767 u63 63) u106 106) u127 127),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R (R Z2744 u54 54) u61 61),(R (R Z6544 u28 28) u99 99),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨Z287,Z4042,(R Z7715 u99 99),Z287⟩,⟨(R u7 Z1135 7),Z5308,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z1976 u110 110),Z5918,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u57 Z2947 57),Z6734,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z450,(R (R (R Z4587 u63 63) u106 106) u127 127),Z450,Z450⟩,⟨Z1317,Z5446,Z1317,Z1317⟩,⟨(R Z2157 u46 46),Z6114,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z3322,(R Z6868 u99 99),Z3322,Z3322⟩⟩,⟨⟨(R (R Z647 u69 69) u79 79),(R (R Z4848 u63 63) u127 127),(R (R Z647 u69 69) u79 79),(R (R Z647 u69 69) u79 79)⟩,⟨Z1574,Z5641,Z1574,Z1574⟩,⟨Z2507,Z6372,Z2507,Z2507⟩,⟨Z3531,Z7052,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3784,(R (R Z7571 u85 85) u99 99),(R u1 Z41 1)⟩,⟨(R u84 Z952 84),(R (R Z5053 u63 63) u127 127),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u116 Z1863 116),(R Z5786 u106 106),(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u126 Z2816 126),Z6578,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4251 u63 63) u127 127),(R (R Z7748 u28 28) u99 99),(R u7 Z306 7)⟩,⟨Z1182,Z5350,Z1182,Z1182⟩,⟨(R u71 Z2019 71),Z5986,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2963 121),Z6756,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z487,(R (R Z4690 u63 63) u127 127),Z487,Z487⟩,⟨Z1373,Z5489,Z1373,Z1373⟩,⟨Z2257,(R Z6156 u108 108),Z2257,Z2257⟩,⟨Z3357,Z6895,Z3357,Z3357⟩⟩,⟨⟨(R u7 Z719 7),Z4881,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R Z5666 u106 106),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2556,(R Z6412 u28 28),Z2556,Z2556⟩,⟨Z3594,(R Z7118 u28 28),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3833,(R Z7608 u108 108),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u116 (R u84 Z1012 84) 116),Z5233,(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨Z1905,Z5838,Z1905,Z1905⟩,⟨(R Z2872 u127 127),Z6620,(R Z2872 u127 127),(R Z2872 u127 127)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4366 u63 63) u127 127),(R Z7777 u99 99),(R u7 Z335 7)⟩,⟨(R u84 Z1215 84),(R Z5375 u106 106),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2059,Z6018,Z2059,Z2059⟩,⟨(R u121 (R u107 Z3058 107) 121),(R Z6814 u108 108),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u107 Z535 107),Z4743,(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R u84 Z1425 84),Z5524,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2332,(R Z6220 u108 108),Z2332,Z2332⟩,⟨Z3415,(R (R Z6972 u28 28) u85 85),Z3415,Z3415⟩⟩,⟨⟨(R u80 (R Z806 u79 79) 80),(R (R Z4903 u63 63) u127 127),(R u80 (R Z806 u79 79) 80),(R u80 (R Z806 u79 79) 80)⟩,⟨(R u65 Z1692 65),Z5703,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2632,(R (R Z6454 u28 28) u85 85),Z2632,Z2632⟩,⟨Z3642,(R Z7167 u108 108),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3876,(R Z7659 u85 85),(R u84 Z184 84)⟩,⟨Z1082,(R Z5275 u106 106),Z1082,Z1082⟩,⟨(R (R Z1948 u46 46) u54 54),(R (R Z5859 u63 63) u127 127),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u116 Z2911 116),Z6670,(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨(R u1 Z389 1),Z4506,(R Z7824 u99 99),(R u1 Z389 1)⟩,⟨(R u57 Z1248 57),Z5404,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2080,(R Z6064 u28 28),Z2080,Z2080⟩,⟨(R u126 Z3200 126),(R Z6842 u28 28),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R Z596 u108 108),Z4794,(R Z596 u108 108),(R Z596 u108 108)⟩,⟨Z1447,Z5578,Z1447,Z1447⟩,⟨Z2429,Z6274,Z2429,Z2429⟩,⟨Z3488,(R Z7005 u108 108),Z3488,Z3488⟩⟩,⟨⟨Z882,(R (R Z4951 u63 63) u127 127),Z882,Z882⟩,⟨Z1739,Z5738,Z1739,Z1739⟩,⟨(R u116 (R u84 Z2702 84) 116),Z6500,(R u116 (R u84 Z2702 84) 116),(R u116 (R u84 Z2702 84) 116)⟩,⟨Z3691,(R Z7273 u99 99),Z3691,Z3691⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3710,(R Z7287 u108 108),(R u1 Z5 1)⟩,⟨(R u84 Z891 84),Z4989,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R Z1759 u106 106),Z5743,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u116 (R u84 Z2708 84) 116),Z6514,(R u116 (R u84 Z2708 84) 116),(R u116 (R u84 Z2708 84) 116)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3895,(R Z7692 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z1102 u30 30) u54 54),Z5290,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1956,Z5864,Z1956,Z1956⟩,⟨Z2920,Z6688,Z2920,Z2920⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4551 u63 63) u127 127),(R Z7845 u108 108),(R u65 Z421 65)⟩,⟨(R u121 Z1271 121),Z5413,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u57 Z2093 57),(R Z6074 u99 99),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u126 Z3302 126),(R Z6849 u99 99),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z615,(R (R Z4812 u63 63) u127 127),Z615,Z615⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z5585 u63 63) u127 127),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2459,Z6350,Z2459,Z2459⟩,⟨Z3500,(R Z7019 u99 99),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3759,(R (R Z7524 u28 28) u99 99),(R u65 Z27 65)⟩,⟨Z917,(R (R (R Z5020 u63 63) u106 106) u127 127),Z917,Z917⟩,⟨Z1823,(R Z5774 u106 106),Z1823,Z1823⟩,⟨(R Z2769 u85 85),(R Z6552 u28 28),(R Z2769 u85 85),(R Z2769 u85 85)⟩⟩,⟨⟨Z292,(R Z4083 u106 106),(R Z7733 u28 28),Z292⟩,⟨(R u7 Z1145 7),Z5315,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u7 Z1987 7),Z5958,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2952 121),(R Z6741 u99 99),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z459,Z4650,Z459,Z459⟩,⟨Z1338,Z5459,Z1338,Z1338⟩,⟨(R u107 Z2234 107),Z6128,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3327,(R Z6880 u108 108),Z3327,Z3327⟩⟩,⟨⟨Z657,Z4857,Z657,Z657⟩,⟨Z1584,Z5648,Z1584,Z1584⟩,⟨(R u57 Z2518 57),Z6384,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3547,Z7084,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3806,(R Z7588 u28 28),(R u65 Z62 65)⟩,⟨(R u116 (R u84 Z1000 84) 116),Z5202,(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨Z1885,Z5826,Z1885,Z1885⟩,⟨Z2832,(R Z6588 u108 108),Z2832,Z2832⟩⟩,⟨⟨(R u7 Z315 7),Z4302,(R Z7754 u28 28),(R u7 Z315 7)⟩,⟨Z1202,Z5357,Z1202,Z1202⟩,⟨Z2041,Z5996,Z2041,Z2041⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6763,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R Z492 u106 106),(R (R Z4707 u63 63) u127 127),(R Z492 u106 106),(R Z492 u106 106)⟩,⟨Z1386,Z5495,Z1386,Z1386⟩,⟨Z2262,Z6184,Z2262,Z2262⟩,⟨Z3376,(R Z6910 u99 99),Z3376,Z3376⟩⟩,⟨⟨(R u80 Z795 80),Z4886,(R u80 Z795 80),(R u80 Z795 80)⟩,⟨(R u80 Z1642 80),Z5685,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R (R Z2586 u52 52) u54 54),(R Z6424 u99 99),(R (R Z2586 u52 52) u54 54),(R (R Z2586 u52 52) u54 54)⟩,⟨Z3611,(R (R Z7130 u28 28) u99 99),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3859,(R Z7619 u108 108),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z1017 84),(R Z5248 u106 106),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R Z1919 u69 69),(R (R Z5846 u63 63) u127 127),(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨(R Z2877 u127 127),(R (R Z6638 u99 99) u108 108),(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4430 u106 106),(R Z7787 u108 108),(R u7 Z344 7)⟩,⟨Z1222,(R (R (R Z5381 u63 63) u106 106) u127 127),Z1222,Z1222⟩,⟨Z2068,Z6032,Z2068,Z2068⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),(R Z6824 u85 85),(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨Z555,(R (R Z4750 u63 63) u127 127),Z555,Z555⟩,⟨Z1430,(R (R Z5541 u63 63) u127 127),Z1430,Z1430⟩,⟨(R Z2345 u110 110),Z6244,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3428,(R Z6985 u99 99),Z3428,Z3428⟩⟩,⟨⟨(R u1 Z814 1),Z4931,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1706 u99 99),(R Z5710 u106 106),(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨(R u116 Z2646 116),(R Z6464 u85 85),(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3651,(R Z7220 u99 99),Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3725,(R Z7353 u28 28),(R u1 Z13 1)⟩,⟨Z899,Z4998,Z899,Z899⟩,⟨(R Z1763 u106 106),Z5748,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u116 (R u84 Z2712 84) 116),Z6524,(R u116 (R u84 Z2712 84) 116),(R u116 (R u84 Z2712 84) 116)⟩⟩,⟨⟨Z265,Z3986,(R Z7698 u99 99),Z265⟩,⟨(R (R Z1123 u85 85) u94 94),(R (R Z5297 u63 63) u127 127),(R (R Z1123 u85 85) u94 94),(R (R Z1123 u85 85) u94 94)⟩,⟨Z1963,(R (R Z5868 u63 63) u127 127),Z1963,Z1963⟩,⟨Z2928,Z6713,Z2928,Z2928⟩⟩,⟨⟨(R u65 Z428 65),(R Z4570 u106 106),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 Z1279 121),(R (R Z5417 u63 63) u127 127),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6082,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u126 Z3306 126),(R Z6856 u99 99),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z624,(R Z4828 u106 106),Z624,Z624⟩,⟨(R (R Z1497 u85 85) u94 94),(R Z5611 u106 106),(R (R Z1497 u85 85) u94 94),(R (R Z1497 u85 85) u94 94)⟩,⟨(R (R Z2479 u16 16) u64 64),Z6358,(R (R Z2479 u16 16) u64 64),(R (R Z2479 u16 16) u64 64)⟩,⟨Z3506,(R Z7033 u108 108),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3764,Z7534,(R (R u65 Z34 65) u69 69)⟩,⟨(R Z942 u20 20),Z5043,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1831,(R (R (R Z5778 u63 63) u106 106) u127 127),Z1831,Z1831⟩,⟨(R u126 Z2803 126),(R Z6558 u28 28),(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R Z296 u69 69),Z4203,(R (R Z7737 u28 28) u108 108),(R Z296 u69 69)⟩,⟨(R u71 Z1161 71),Z5320,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u7 Z1995 7),Z5966,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2956 121),Z6745,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z467,Z4666,Z467,Z467⟩,⟨Z1352,(R Z5467 u106 106),Z1352,Z1352⟩,⟨(R (R u107 (R Z2239 u99 99) 107) u108 108),Z6136,(R (R u107 (R Z2239 u99 99) 107) u108 108),(R (R u107 (R Z2239 u99 99) 107) u108 108)⟩,⟨Z3335,Z6888,Z3335,Z3335⟩⟩,⟨⟨(R (R (R Z678 u16 16) u30 30) u46 46),(R Z4862 u106 106),(R (R (R Z678 u16 16) u30 30) u46 46),(R (R (R Z678 u16 16) u30 30) u46 46)⟩,⟨(R (R Z1603 u79 79) u127 127),(R (R Z5652 u63 63) u127 127),(R (R Z1603 u79 79) u127 127),(R (R Z1603 u79 79) u127 127)⟩,⟨(R u121 Z2541 121),Z6400,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3563,(R Z7097 u28 28),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3823,(R Z7592 u28 28),(R u65 Z66 65)⟩,⟨(R u84 Z1004 84),(R Z5212 u106 106),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1895,Z5830,Z1895,Z1895⟩,⟨(R Z2850 u63 63),(R Z6602 u99 99),(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4311 u63 63) u127 127),(R (R Z7763 u28 28) u108 108),(R u71 Z321 71)⟩,⟨Z1206,Z5365,Z1206,Z1206⟩,⟨Z2048,(R Z6004 u99 99),Z2048,Z2048⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z6799 u99 99),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R Z515 u43 43),(R (R Z4725 u63 63) u127 127),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1391,(R (R Z5505 u63 63) u127 127),Z1391,Z1391⟩,⟨Z2295,(R Z6196 u28 28),Z2295,Z2295⟩,⟨Z3384,Z6927,Z3384,Z3384⟩⟩,⟨⟨(R u80 Z799 80),(R (R Z4893 u63 63) u127 127),(R u80 Z799 80),(R u80 Z799 80)⟩,⟨(R Z1654 u94 94),(R (R Z5692 u63 63) u127 127),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨Z2605,(R Z6434 u108 108),Z2605,Z2605⟩,⟨Z3616,(R Z7148 u108 108),Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z163,Z3863,(R (R Z7639 u85 85) u108 108),Z163⟩,⟨Z1044,(R (R Z5257 u63 63) u127 127),Z1044,Z1044⟩,⟨(R Z1923 u69 69),(R (R Z5851 u63 63) u127 127),(R Z1923 u69 69),(R Z1923 u69 69)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),(R Z6650 u99 99),(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4466 u63 63) u127 127),(R (R Z7799 u99 99) u108 108),(R u71 Z364 71)⟩,⟨(R u84 Z1226 84),(R (R Z5396 u63 63) u127 127),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2072,Z6048,Z2072,Z2072⟩,⟨(R Z3120 u108 108),(R Z6832 u99 99),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨Z575,Z4777,Z575,Z575⟩,⟨(R u84 Z1435 84),Z5563,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2405,(R Z6256 u28 28),Z2405,Z2405⟩,⟨Z3445,(R Z6993 u28 28),Z3445,Z3445⟩⟩,⟨⟨(R u1 Z827 1),Z4940,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1723,(R Z5715 u106 106),Z1723,Z1723⟩,⟨(R u116 Z2693 116),(R Z6476 u85 85),(R u116 Z2693 116),(R u116 Z2693 116)⟩,⟨Z3665,(R Z7248 u28 28),Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3737,(R (R Z7379 u99 99) u108 108),(R u1 Z17 1)⟩,⟨(R u84 Z904 84),Z5008,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1788,(R (R Z5752 u63 63) u127 127),Z1788,Z1788⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z6536 u28 28),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨Z270,Z4022,(R Z7708 u108 108),Z270⟩,⟨(R Z1128 u94 94),Z5303,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R Z1972 u110 110),(R (R Z5872 u63 63) u127 127),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u57 Z2941 57),Z6725,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z440,(R Z4582 u106 106),Z440,Z440⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R Z5430 u63 63) u127 127),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2138,Z6092,Z2138,Z2138⟩,⟨Z3319,(R Z6864 u99 99),Z3319,Z3319⟩⟩,⟨⟨Z635,Z4842,Z635,Z635⟩,⟨Z1554,Z5632,Z1554,Z1554⟩,⟨(R u80 Z2490 80),Z6366,(R u80 Z2490 80),(R u80 Z2490 80)⟩,⟨Z3524,Z7042,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3780,(R (R Z7548 u99 99) u108 108),(R u1 Z38 1)⟩,⟨(R u84 Z947 84),Z5048,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u116 Z1856 116),(R (R (R Z5782 u63 63) u106 106) u127 127),(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u126 Z2812 126),Z6572,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u7 Z303 7),Z4231,(R Z7743 u28 28),(R u7 Z303 7)⟩,⟨(R u71 Z1174 71),Z5346,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u71 Z2012 71),Z5978,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z2960 121),Z6753,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z478,Z4679,Z478,Z478⟩,⟨Z1361,(R (R (R Z5472 u63 63) u106 106) u127 127),Z1361,Z1361⟩,⟨Z2254,Z6148,Z2254,Z2254⟩,⟨Z3352,Z6892,Z3352,Z3352⟩⟩,⟨⟨(R u80 Z689 80),(R Z4866 u106 106),(R u80 Z689 80),(R u80 Z689 80)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5661,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2548 121),Z6408,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3570,(R (R Z7111 u85 85) u99 99),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3829,Z7597,(R u65 Z70 65)⟩,⟨(R u116 (R u84 Z1009 84) 116),Z5224,(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨Z1900,(R (R Z5834 u63 63) u127 127),Z1900,Z1900⟩,⟨Z2858,Z6612,Z2858,Z2858⟩⟩,⟨⟨(R u71 Z332 71),Z4346,Z7771,(R u71 Z332 71)⟩,⟨Z1210,Z5371,Z1210,Z1210⟩,⟨Z2055,Z6012,Z2055,Z2055⟩,⟨(R u57 Z3033 57),(R Z6808 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z522,Z4734,Z522,Z522⟩,⟨(R u84 Z1422 84),Z5509,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6212,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3390,(R Z6961 u28 28),Z3390,Z3390⟩⟩,⟨⟨(R u80 Z803 80),(R (R Z4900 u63 63) u127 127),(R u80 Z803 80),(R u80 Z803 80)⟩,⟨(R u1 Z1668 1),Z5699,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2626,Z6448,Z2626,Z2626⟩,⟨Z3632,(R Z7157 u99 99),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3873,(R (R Z7651 u28 28) u85 85),(R u84 Z179 84)⟩,⟨Z1076,(R Z5270 u106 106),Z1076,Z1076⟩,⟨Z1931,Z5855,Z1931,Z1931⟩,⟨Z2908,(R Z6658 u108 108),Z2908,Z2908⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),Z4486,(R Z7814 u108 108),(R u80 (R u71 Z369 71) 80)⟩,⟨(R u57 Z1239 57),Z5401,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2077,Z6058,Z2077,Z2077⟩,⟨(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),(R Z6839 u28 28),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u80 Z583 80),(R Z4789 u106 106),(R u80 Z583 80),(R u80 Z583 80)⟩,⟨Z1439,Z5575,Z1439,Z1439⟩,⟨(R (R Z2426 u43 43) u63 63),(R Z6268 u99 99),(R (R Z2426 u43 43) u63 63),(R (R Z2426 u43 43) u63 63)⟩,⟨Z3454,(R Z7000 u28 28),Z3454,Z3454⟩⟩,⟨⟨(R Z859 u85 85),Z4947,(R Z859 u85 85),(R Z859 u85 85)⟩,⟨Z1734,Z5732,Z1734,Z1734⟩,⟨(R u116 Z2698 116),(R Z6492 u85 85),(R u116 Z2698 116),(R u116 Z2698 116)⟩,⟨Z3677,(R (R Z7253 u28 28) u108 108),Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3753,(R (R Z7505 u85 85) u99 99),(R u65 Z22 65)⟩,⟨Z908,(R Z5015 u106 106),Z908,Z908⟩,⟨Z1818,(R Z5768 u106 106),Z1818,Z1818⟩,⟨Z2748,(R Z6546 u28 28),Z2748,Z2748⟩⟩,⟨⟨Z288,(R (R Z4046 u63 63) u127 127),(R Z7719 u108 108),Z288⟩,⟨(R u7 Z1137 7),(R (R Z5309 u63 63) u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1977,(R Z5926 u99 99),Z1977,Z1977⟩,⟨(R (R u57 Z2948 57) u61 61),Z6735,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨Z452,Z4642,Z452,Z452⟩,⟨Z1322,Z5447,Z1322,Z1322⟩,⟨(R Z2159 u46 46),Z6118,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z3323,Z6869,Z3323,Z3323⟩⟩,⟨⟨(R (R Z649 u69 69) u79 79),(R Z4849 u106 106),(R (R Z649 u69 69) u79 79),(R (R Z649 u69 69) u79 79)⟩,⟨(R Z1577 u63 63),(R (R Z5642 u63 63) u127 127),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R u57 Z2509 57),(R Z6374 u99 99),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3533,(R Z7058 u28 28),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3789,(R Z7572 u85 85),(R u1 Z42 1)⟩,⟨Z969,Z5054,Z969,Z969⟩,⟨(R (R Z1866 u99 99) u108 108),(R (R (R Z5787 u63 63) u106 106) u127 127),(R (R Z1866 u99 99) u108 108),(R (R Z1866 u99 99) u108 108)⟩,⟨(R u126 Z2818 126),Z6580,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u7 Z308 7),Z4266,(R (R Z7749 u28 28) u99 99),(R u7 Z308 7)⟩,⟨Z1191,(R (R Z5351 u63 63) u127 127),Z1191,Z1191⟩,⟨(R u71 Z2023 71),Z5988,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2964 121),(R Z6757 u99 99),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R Z488 u106 106),(R (R Z4691 u63 63) u127 127),(R Z488 u106 106),(R Z488 u106 106)⟩,⟨Z1375,Z5490,Z1375,Z1375⟩,⟨Z2258,Z6166,Z2258,Z2258⟩,⟨Z3359,Z6896,Z3359,Z3359⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4882 u63 63) u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1637,(R Z5668 u106 106),Z1637,Z1637⟩,⟨Z2560,Z6416,Z2560,Z2560⟩,⟨Z3595,Z7122,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3837,(R Z7612 u99 99),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z1013 84),(R (R Z5234 u63 63) u127 127),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1909,Z5841,Z1909,Z1909⟩,⟨(R Z2873 u127 127),(R Z6630 u99 99),(R Z2873 u127 127),(R Z2873 u127 127)⟩⟩,⟨⟨(R u7 Z337 7),Z4374,(R (R Z7778 u99 99) u108 108),(R u7 Z337 7)⟩,⟨Z1217,(R Z5376 u106 106),Z1217,Z1217⟩,⟨Z2061,Z6020,Z2061,Z2061⟩,⟨(R u121 Z3059 121),Z6817,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R Z540 u79 79),Z4745,(R Z540 u79 79),(R Z540 u79 79)⟩,⟨Z1426,Z5527,Z1426,Z1426⟩,⟨Z2336,Z6224,Z2336,Z2336⟩,⟨Z3422,(R Z6974 u85 85),Z3422,Z3422⟩⟩,⟨⟨(R u80 (R Z807 u79 79) 80),Z4921,(R u80 (R Z807 u79 79) 80),(R u80 (R Z807 u79 79) 80)⟩,⟨(R u65 Z1694 65),(R (R Z5704 u63 63) u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2635 u52 52),(R (R Z6456 u28 28) u85 85),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3644,(R Z7169 u108 108),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u84 Z186 84),Z3877,(R (R Z7668 u85 85) u99 99),(R u84 Z186 84)⟩,⟨Z1088,(R (R (R Z5276 u63 63) u106 106) u127 127),Z1088,Z1088⟩,⟨(R (R Z1949 u46 46) u54 54),Z5860,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2913,Z6672,Z2913,Z2913⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4510 u63 63) u127 127),(R Z7826 u99 99),(R u1 Z392 1)⟩,⟨Z1256,Z5406,Z1256,Z1256⟩,⟨Z2081,Z6066,Z2081,Z2081⟩,⟨(R u126 Z3201 126),(R Z6843 u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z599,Z4795,Z599,Z599⟩,⟨Z1458,(R (R Z5580 u63 63) u127 127),Z1458,Z1458⟩,⟨(R u107 Z2432 107),Z6276,(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3489,Z7008,Z3489,Z3489⟩⟩,⟨⟨Z883,Z4964,Z883,Z883⟩,⟨Z1744,Z5739,Z1744,Z1744⟩,⟨(R u116 Z2703 116),Z6502,(R u116 Z2703 116),(R u116 Z2703 116)⟩,⟨Z3694,(R (R Z7274 u99 99) u108 108),Z3694,Z3694⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3712,(R Z7289 u108 108),(R u1 Z6 1)⟩,⟨(R u84 Z892 84),(R (R Z4990 u63 63) u127 127),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R Z1760 u106 106),Z5745,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u116 Z2709 116),Z6516,(R u116 Z2709 116),(R u116 Z2709 116)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3915,(R (R Z7693 u28 28) u108 108),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1114,(R (R Z5291 u63 63) u127 127),Z1114,Z1114⟩,⟨Z1957,(R (R Z5865 u63 63) u127 127),Z1957,Z1957⟩,⟨(R u116 Z2921 116),(R Z6698 u108 108),(R u116 Z2921 116),(R u116 Z2921 116)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4562 u106 106),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 Z1274 121),(R (R Z5414 u63 63) u127 127),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u57 Z2100 57),(R Z6076 u99 99),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u126 Z3303 126),Z6851,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z620,Z4818,Z620,Z620⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z5586 u63 63) u127 127),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6352,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3501,(R Z7021 u99 99),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3760,(R Z7526 u28 28),(R u65 Z31 65)⟩,⟨(R Z938 u20 20),Z5034,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1825,(R Z5775 u106 106),Z1825,Z1825⟩,⟨(R Z2770 u85 85),(R (R Z6553 u28 28) u108 108),(R Z2770 u85 85),(R Z2770 u85 85)⟩⟩,⟨⟨Z293,Z4107,(R (R Z7734 u28 28) u99 99),Z293⟩,⟨(R u7 Z1146 7),Z5316,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u7 Z1990 7),Z5960,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2953 121),Z6742,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z461,Z4651,Z461,Z461⟩,⟨(R Z1339 u94 94),Z5462,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R (R u107 (R Z2236 u99 99) 107) u108 108),(R Z6130 u28 28),(R (R u107 (R Z2236 u99 99) 107) u108 108),(R (R u107 (R Z2236 u99 99) 107) u108 108)⟩,⟨Z3328,Z6884,Z3328,Z3328⟩⟩,⟨⟨(R (R (R Z675 u16 16) u30 30) u46 46),(R (R Z4858 u63 63) u127 127),(R (R (R Z675 u16 16) u30 30) u46 46),(R (R (R Z675 u16 16) u30 30) u46 46)⟩,⟨Z1590,(R (R Z5649 u63 63) u127 127),Z1590,Z1590⟩,⟨(R u57 Z2521 57),(R Z6386 u108 108),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3550,(R Z7085 u28 28),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3818,(R Z7589 u28 28),(R u65 Z63 65)⟩,⟨(R u84 Z1001 84),Z5204,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1888,(R (R Z5827 u63 63) u127 127),Z1888,Z1888⟩,⟨Z2837,Z6592,Z2837,Z2837⟩⟩,⟨⟨(R u7 Z316 7),Z4306,(R (R Z7755 u28 28) u108 108),(R u7 Z316 7)⟩,⟨(R Z1203 u20 20),Z5359,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2042,Z5998,Z2042,Z2042⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z6769 u28 28),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨Z493,Z4711,Z493,Z493⟩,⟨Z1388,Z5497,Z1388,Z1388⟩,⟨(R Z2264 u43 43),(R Z6188 u85 85),(R Z2264 u43 43),(R Z2264 u43 43)⟩,⟨Z3378,(R Z6913 u108 108),Z3378,Z3378⟩⟩,⟨⟨(R u80 Z796 80),Z4887,(R u80 Z796 80),(R u80 Z796 80)⟩,⟨(R u80 Z1649 80),(R (R Z5686 u63 63) u127 127),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u116 Z2589 116),Z6428,(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3613,(R Z7132 u28 28),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3860,(R Z7623 u108 108),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1027,Z5251,Z1027,Z1027⟩,⟨(R Z1920 u69 69),Z5848,(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨Z2878,(R (R Z6640 u99 99) u108 108),Z2878,Z2878⟩⟩,⟨⟨(R u71 Z361 71),Z4447,Z7790,(R u71 Z361 71)⟩,⟨Z1223,Z5390,Z1223,Z1223⟩,⟨Z2069,Z6034,Z2069,Z2069⟩,⟨(R (R Z3094 u28 28) u64 64),(R (R Z6825 u85 85) u108 108),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨Z561,Z4768,Z561,Z561⟩,⟨(R u84 Z1431 84),(R Z5545 u106 106),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R Z2346 u110 110),(R Z6248 u85 85),(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3430,Z6987,Z3430,Z3430⟩⟩,⟨⟨(R u1 Z817 1),Z4933,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1712,(R Z5712 u106 106),Z1712,Z1712⟩,⟨Z2652,(R (R Z6466 u85 85) u99 99),Z2652,Z2652⟩,⟨Z3656,(R Z7223 u108 108),Z3656,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3729,(R Z7354 u28 28),(R u1 Z14 1)⟩,⟨(R u84 Z901 84),Z5000,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R Z1764 u106 106),(R (R Z5749 u63 63) u127 127),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u116 Z2713 116),Z6530,(R u116 Z2713 116),(R u116 Z2713 116)⟩⟩,⟨⟨Z267,Z4002,Z7700,Z267⟩,⟨(R (R Z1124 u85 85) u94 94),Z5299,(R (R Z1124 u85 85) u94 94),(R (R Z1124 u85 85) u94 94)⟩,⟨Z1966,Z5869,Z1966,Z1966⟩,⟨(R u57 Z2933 57),Z6714,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4575 u106 106),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 Z1280 121),Z5423,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6084,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R Z3315 u127 127),Z6858,(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨Z625,(R (R Z4837 u63 63) u127 127),Z625,Z625⟩,⟨(R (R Z1498 u85 85) u94 94),(R Z5615 u106 106),(R (R Z1498 u85 85) u94 94),(R (R Z1498 u85 85) u94 94)⟩,⟨(R (R (R Z2480 u16 16) u46 46) u64 64),Z6360,(R (R (R Z2480 u16 16) u46 46) u64 64),(R (R (R Z2480 u16 16) u46 46) u64 64)⟩,⟨Z3517,Z7039,Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z35,Z3775,(R Z7535 u108 108),Z35⟩,⟨Z943,Z5045,Z943,Z943⟩,⟨Z1833,(R Z5779 u106 106),Z1833,Z1833⟩,⟨(R u126 Z2806 126),(R Z6560 u28 28),(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R Z297 u69 69),Z4211,(R Z7740 u28 28),(R Z297 u69 69)⟩,⟨(R u71 Z1163 71),Z5323,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u7 Z1996 7),Z5968,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2957 121),Z6747,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z469,(R (R Z4670 u63 63) u127 127),Z469,Z469⟩,⟨Z1353,(R Z5468 u106 106),Z1353,Z1353⟩,⟨(R (R u107 (R Z2240 u99 99) 107) u108 108),Z6138,(R (R u107 (R Z2240 u99 99) 107) u108 108),(R (R u107 (R Z2240 u99 99) 107) u108 108)⟩,⟨Z3337,(R Z6889 u85 85),Z3337,Z3337⟩⟩,⟨⟨(R u80 Z679 80),(R Z4863 u106 106),(R u80 Z679 80),(R u80 Z679 80)⟩,⟨(R (R Z1604 u79 79) u127 127),Z5658,(R (R Z1604 u79 79) u127 127),(R (R Z1604 u79 79) u127 127)⟩,⟨(R u121 Z2542 121),(R Z6402 u85 85),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3564,Z7101,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3824,(R (R Z7593 u28 28) u108 108),(R u65 Z67 65)⟩,⟨(R u116 (R u84 Z1005 84) 116),Z5218,(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨Z1897,(R (R Z5831 u63 63) u127 127),Z1897,Z1897⟩,⟨Z2852,(R Z6604 u99 99),Z2852,Z2852⟩⟩,⟨⟨(R u71 Z322 71),Z4322,(R (R Z7765 u28 28) u108 108),(R u71 Z322 71)⟩,⟨(R Z1207 u20 20),Z5366,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2052,Z6006,Z2052,Z2052⟩,⟨Z3018,(R Z6802 u108 108),Z3018,Z3018⟩⟩,⟨⟨(R Z517 u43 43),(R (R Z4727 u63 63) u127 127),(R Z517 u43 43),(R Z517 u43 43)⟩,⟨Z1392,Z5506,Z1392,Z1392⟩,⟨Z2308,Z6200,Z2308,Z2308⟩,⟨Z3385,Z6953,Z3385,Z3385⟩⟩,⟨⟨(R u80 Z800 80),Z4894,(R u80 Z800 80),(R u80 Z800 80)⟩,⟨Z1659,Z5696,Z1659,Z1659⟩,⟨Z2611,(R Z6436 u108 108),Z2611,Z2611⟩,⟨Z3617,(R Z7153 u99 99),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3864,(R (R (R Z7645 u28 28) u85 85) u99 99),(R Z164 u20 20)⟩,⟨Z1046,Z5264,Z1046,Z1046⟩,⟨Z1924,(R (R Z5852 u63 63) u127 127),Z1924,Z1924⟩,⟨(R (R Z2902 u54 54) u64 64),(R Z6652 u99 99),(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),(R (R Z4467 u63 63) u127 127),(R Z7800 u99 99),(R u80 (R u71 Z365 71) 80)⟩,⟨Z1228,Z5397,Z1228,Z1228⟩,⟨Z2074,Z6052,Z2074,Z2074⟩,⟨(R u126 (R u121 Z3155 121) 126),Z6833,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R u80 Z577 80),Z4782,(R u80 Z577 80),(R u80 Z577 80)⟩,⟨Z1436,Z5564,Z1436,Z1436⟩,⟨(R (R Z2422 u43 43) u63 63),Z6260,(R (R Z2422 u43 43) u63 63),(R (R Z2422 u43 43) u63 63)⟩,⟨Z3446,(R Z6995 u28 28),Z3446,Z3446⟩⟩,⟨⟨(R u65 Z840 65),Z4941,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1724,(R (R (R Z5716 u63 63) u106 106) u127 127),Z1724,Z1724⟩,⟨(R u116 Z2695 116),(R (R Z6480 u85 85) u108 108),(R u116 Z2695 116),(R u116 Z2695 116)⟩,⟨Z3668,(R (R Z7250 u28 28) u99 99),Z3668,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3739,(R Z7491 u28 28),(R u1 Z18 1)⟩,⟨(R u84 Z905 84),Z5010,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R Z1789 u43 43),(R Z5762 u106 106),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z6538 u28 28),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨Z272,Z4030,(R Z7713 u99 99),Z272⟩,⟨Z1129,Z5305,Z1129,Z1129⟩,⟨(R Z1974 u110 110),Z5902,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u57 Z2945 57),(R Z6727 u108 108),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z443,(R Z4583 u106 106),Z443,Z443⟩,⟨(R Z1312 u28 28),Z5431,(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2145,Z6100,Z2145,Z2145⟩,⟨Z3320,(R (R Z6865 u99 99) u108 108),Z3320,Z3320⟩⟩,⟨⟨Z644,Z4846,Z644,Z644⟩,⟨Z1556,(R (R Z5637 u63 63) u127 127),Z1556,Z1556⟩,⟨(R u80 Z2500 80),Z6368,(R u80 Z2500 80),(R u80 Z2500 80)⟩,⟨Z3525,(R Z7043 u28 28),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3782,(R Z7557 u108 108),(R u1 Z39 1)⟩,⟨(R u84 Z948 84),(R (R Z5050 u63 63) u127 127),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1857,(R Z5784 u106 106),Z1857,Z1857⟩,⟨(R u126 Z2813 126),(R Z6574 u99 99),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u7 Z304 7),Z4239,(R (R Z7744 u28 28) u108 108),(R u7 Z304 7)⟩,⟨(R u71 Z1175 71),Z5347,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u71 Z2013 71),Z5980,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z2961 121),(R Z6754 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z480,Z4683,Z480,Z480⟩,⟨Z1370,(R (R Z5487 u63 63) u127 127),Z1370,Z1370⟩,⟨Z2255,Z6150,Z2255,Z2255⟩,⟨Z3353,Z6893,Z3353,Z3353⟩⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R (R (R Z4867 u63 63) u106 106) u127 127),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R Z5662 u63 63) u127 127),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2550 121),(R Z6409 u28 28),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3589,(R (R Z7114 u85 85) u108 108),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3830,(R Z7601 u108 108),(R u65 Z71 65)⟩,⟨(R u84 Z1010 84),Z5227,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1902,(R (R Z5836 u63 63) u127 127),Z1902,Z1902⟩,⟨Z2863,(R Z6614 u108 108),Z2863,Z2863⟩⟩,⟨⟨(R (R u71 (R Z333 u69 69) 71) u79 79),Z4350,(R Z7772 u108 108),(R (R u71 (R Z333 u69 69) 71) u79 79)⟩,⟨Z1212,(R (R Z5372 u63 63) u127 127),Z1212,Z1212⟩,⟨Z2057,(R Z6014 u108 108),Z2057,Z2057⟩,⟨(R u121 (R u107 Z3047 107) 121),(R Z6811 u99 99),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u107 Z523 107),Z4739,(R u107 Z523 107),(R u107 Z523 107)⟩,⟨Z1423,Z5513,Z1423,Z1423⟩,⟨(R (R Z2318 u46 46) u61 61),Z6216,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3412,(R Z6964 u99 99),Z3412,Z3412⟩⟩,⟨⟨(R u80 Z804 80),Z4901,(R u80 Z804 80),(R u80 Z804 80)⟩,⟨(R u1 Z1672 1),Z5700,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2630,(R Z6450 u85 85),Z2630,Z2630⟩,⟨Z3633,(R Z7159 u108 108),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3874,(R Z7652 u85 85),(R u84 Z181 84)⟩,⟨Z1077,(R Z5271 u106 106),Z1077,Z1077⟩,⟨Z1937,(R (R Z5856 u63 63) u127 127),Z1937,Z1937⟩,⟨(R u116 Z2909 116),(R Z6660 u108 108),(R u116 Z2909 116),(R u116 Z2909 116)⟩⟩,⟨⟨(R u71 Z370 71),Z4490,(R (R Z7819 u99 99) u108 108),(R u71 Z370 71)⟩,⟨(R u57 Z1242 57),(R (R Z5402 u63 63) u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2078,Z6060,Z2078,Z2078⟩,⟨(R u126 Z3195 126),(R Z6840 u28 28),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u80 Z584 80),Z4791,(R u80 Z584 80),(R u80 Z584 80)⟩,⟨(R u84 Z1440 84),(R (R Z5576 u63 63) u127 127),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R (R Z2427 u43 43) u63 63),Z6270,(R (R Z2427 u43 43) u63 63),(R (R Z2427 u43 43) u63 63)⟩,⟨Z3456,Z7001,Z3456,Z3456⟩⟩,⟨⟨Z864,Z4948,Z864,Z864⟩,⟨Z1735,Z5736,Z1735,Z1735⟩,⟨(R u116 (R u84 Z2699 84) 116),(R Z6494 u28 28),(R u116 (R u84 Z2699 84) 116),(R u116 (R u84 Z2699 84) 116)⟩,⟨Z3689,(R Z7258 u99 99),Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3754,(R (R Z7508 u85 85) u108 108),(R u65 Z23 65)⟩,⟨Z909,(R Z5016 u106 106),Z909,Z909⟩,⟨Z1819,(R Z5769 u106 106),Z1819,Z1819⟩,⟨Z2757,(R Z6548 u28 28),Z2757,Z2757⟩⟩,⟨⟨Z289,Z4058,(R Z7723 u108 108),Z289⟩,⟨(R u7 Z1139 7),Z5310,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1981 7),Z5930,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2949 121),(R Z6736 u85 85),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z453,(R (R Z4645 u63 63) u127 127),Z453,Z453⟩,⟨Z1328,Z5450,Z1328,Z1328⟩,⟨(R Z2161 u46 46),(R Z6122 u85 85),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3324,(R Z6870 u108 108),Z3324,Z3324⟩⟩,⟨⟨(R Z650 u69 69),Z4852,(R Z650 u69 69),(R Z650 u69 69)⟩,⟨(R Z1579 u63 63),Z5643,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R u57 Z2512 57),(R Z6376 u99 99),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3534,Z7067,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3801,(R (R Z7574 u85 85) u108 108),(R u1 Z43 1)⟩,⟨(R u84 Z997 84),(R (R Z5056 u63 63) u127 127),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1871,(R (R (R Z5788 u63 63) u106 106) u127 127),Z1871,Z1871⟩,⟨Z2821,Z6582,Z2821,Z2821⟩⟩,⟨⟨(R u7 Z309 7),(R Z4274 u106 106),(R (R (R Z7750 u28 28) u99 99) u108 108),(R u7 Z309 7)⟩,⟨Z1196,(R Z5353 u106 106),Z1196,Z1196⟩,⟨(R Z2024 u99 99),(R Z5990 u28 28),(R Z2024 u99 99),(R Z2024 u99 99)⟩,⟨Z2965,Z6758,Z2965,Z2965⟩⟩,⟨⟨(R Z489 u106 106),Z4695,(R Z489 u106 106),(R Z489 u106 106)⟩,⟨Z1377,Z5492,Z1377,Z1377⟩,⟨Z2259,Z6168,Z2259,Z2259⟩,⟨Z3372,(R Z6897 u108 108),Z3372,Z3372⟩⟩,⟨⟨(R u7 Z722 7),Z4883,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u80 Z1638 80),(R Z5669 u106 106),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R (R Z2581 u52 52) u54 54),Z6418,(R (R Z2581 u52 52) u54 54),(R (R Z2581 u52 52) u54 54)⟩,⟨Z3596,(R Z7124 u108 108),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3839,(R Z7613 u99 99),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u116 (R u84 Z1014 84) 116),Z5244,(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨Z1911,(R (R Z5842 u63 63) u127 127),Z1911,Z1911⟩,⟨Z2874,(R Z6632 u99 99),Z2874,Z2874⟩⟩,⟨⟨(R u7 Z338 7),Z4390,(R Z7779 u99 99),(R u7 Z338 7)⟩,⟨(R u84 Z1219 84),(R Z5377 u106 106),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2062,Z6026,Z2062,Z2062⟩,⟨(R u121 (R u107 Z3060 107) 121),(R Z6818 u85 85),(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨Z546,Z4746,Z546,Z546⟩,⟨Z1427,Z5530,Z1427,Z1427⟩,⟨Z2339,Z6232,Z2339,Z2339⟩,⟨Z3424,(R Z6976 u85 85),Z3424,Z3424⟩⟩,⟨⟨(R u80 (R Z808 u79 79) 80),Z4926,(R u80 (R Z808 u79 79) 80),(R u80 (R Z808 u79 79) 80)⟩,⟨(R u65 Z1695 65),Z5705,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u116 Z2640 116),(R Z6457 u85 85),(R u116 Z2640 116),(R u116 Z2640 116)⟩,⟨Z3645,(R Z7208 u99 99),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u84 Z187 84),Z3878,(R (R (R Z7669 u85 85) u99 99) u108 108),(R u84 Z187 84)⟩,⟨(R (R Z1098 u30 30) u54 54),Z5286,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1951,(R (R Z5861 u63 63) u127 127),Z1951,Z1951⟩,⟨Z2914,(R Z6674 u108 108),Z2914,Z2914⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4511 u63 63) u127 127),(R (R Z7827 u99 99) u108 108),(R u1 Z398 1)⟩,⟨(R u121 Z1265 121),(R (R Z5407 u63 63) u127 127),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2082,Z6068,Z2082,Z2082⟩,⟨(R u126 Z3204 126),(R (R Z6844 u28 28) u108 108),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z602,Z4797,Z602,Z602⟩,⟨Z1461,Z5581,Z1461,Z1461⟩,⟨(R u107 Z2438 107),(R Z6280 u108 108),(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3491,(R Z7016 u99 99),Z3491,Z3491⟩⟩,⟨⟨(R Z885 u20 20),(R (R Z4965 u63 63) u127 127),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1750,Z5740,Z1750,Z1750⟩,⟨(R u116 Z2704 116),(R Z6506 u99 99),(R u116 Z2704 116),(R u116 Z2704 116)⟩,⟨Z3696,(R Z7275 u99 99),Z3696,Z3696⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3713,(R Z7322 u28 28),(R u1 Z7 1)⟩,⟨(R u84 Z894 84),(R Z4992 u106 106),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1761,(R (R Z5746 u63 63) u127 127),Z1761,Z1761⟩,⟨(R u116 (R u84 Z2710 84) 116),(R Z6518 u108 108),(R u116 (R u84 Z2710 84) 116),(R u116 (R u84 Z2710 84) 116)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3974,(R Z7696 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1118,Z5294,Z1118,Z1118⟩,⟨Z1960,Z5866,Z1960,Z1960⟩,⟨(R u116 Z2923 116),(R Z6700 u108 108),(R u116 Z2923 116),(R u116 Z2923 116)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4563 u106 106),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 Z1276 121),Z5415,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u57 Z2102 57),Z6077,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u126 Z3304 126),(R Z6852 u108 108),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨Z621,Z4824,Z621,Z621⟩,⟨Z1485,(R (R Z5597 u63 63) u127 127),Z1485,Z1485⟩,⟨(R (R (R Z2477 u16 16) u46 46) u64 64),(R Z6354 u85 85),(R (R (R Z2477 u16 16) u46 46) u64 64),(R (R (R Z2477 u16 16) u46 46) u64 64)⟩,⟨Z3503,Z7022,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3762,(R (R Z7527 u28 28) u108 108),(R u65 Z32 65)⟩,⟨(R Z940 u20 20),(R (R Z5035 u63 63) u127 127),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1827,(R Z5776 u106 106),Z1827,Z1827⟩,⟨(R Z2771 u85 85),(R (R Z6554 u28 28) u108 108),(R Z2771 u85 85),(R Z2771 u85 85)⟩⟩,⟨⟨(R Z294 u69 69),(R (R Z4118 u63 63) u127 127),(R Z7735 u28 28),(R Z294 u69 69)⟩,⟨(R u7 Z1148 7),(R Z5317 u106 106),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u7 Z1992 7),Z5962,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2954 121),Z6743,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z462,Z4654,Z462,Z462⟩,⟨(R Z1340 u94 94),(R (R Z5463 u63 63) u127 127),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R (R u107 (R Z2237 u99 99) 107) u108 108),(R Z6132 u28 28),(R (R u107 (R Z2237 u99 99) 107) u108 108),(R (R u107 (R Z2237 u99 99) 107) u108 108)⟩,⟨Z3331,Z6885,Z3331,Z3331⟩⟩,⟨⟨(R (R (R Z676 u16 16) u30 30) u46 46),(R Z4860 u106 106),(R (R (R Z676 u16 16) u30 30) u46 46),(R (R (R Z676 u16 16) u30 30) u46 46)⟩,⟨(R Z1600 u79 79),Z5650,(R Z1600 u79 79),(R Z1600 u79 79)⟩,⟨(R u121 Z2535 121),Z6392,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3551,(R Z7088 u99 99),Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3820,(R (R Z7590 u28 28) u99 99),(R u65 Z64 65)⟩,⟨(R u84 Z1002 84),Z5206,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1893,Z5828,Z1893,Z1893⟩,⟨Z2848,Z6598,Z2848,Z2848⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4309 u63 63) u127 127),(R (R Z7759 u28 28) u108 108),(R u7 Z317 7)⟩,⟨(R Z1204 u20 20),Z5361,(R Z1204 u20 20),(R Z1204 u20 20)⟩,⟨Z2044,Z6000,Z2044,Z2044⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6772 u99 99),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z499,(R (R Z4719 u63 63) u127 127),Z499,Z499⟩,⟨Z1389,(R (R Z5498 u63 63) u127 127),Z1389,Z1389⟩,⟨(R Z2266 u43 43),Z6192,(R Z2266 u43 43),(R Z2266 u43 43)⟩,⟨Z3380,(R Z6920 u85 85),Z3380,Z3380⟩⟩,⟨⟨(R u80 Z797 80),(R (R Z4888 u63 63) u127 127),(R u80 Z797 80),(R u80 Z797 80)⟩,⟨(R u80 Z1651 80),Z5689,(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R u116 Z2598 116),Z6430,(R u116 Z2598 116),(R u116 Z2598 116)⟩,⟨Z3614,(R (R Z7133 u28 28) u108 108),Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z141,Z3861,(R (R Z7633 u28 28) u85 85),Z141⟩,⟨Z1030,Z5254,Z1030,Z1030⟩,⟨(R Z1921 u69 69),(R (R Z5849 u63 63) u127 127),(R Z1921 u69 69),(R Z1921 u69 69)⟩,⟨Z2888,(R Z6642 u99 99),Z2888,Z2888⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),Z4455,(R Z7793 u108 108),(R u80 (R u71 Z362 71) 80)⟩,⟨Z1224,Z5392,Z1224,Z1224⟩,⟨Z2070,Z6040,Z2070,Z2070⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),(R Z6828 u85 85),(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u80 Z573 80),Z4772,(R u80 Z573 80),(R u80 Z573 80)⟩,⟨Z1432,(R Z5549 u106 106),Z1432,Z1432⟩,⟨Z2401,Z6252,Z2401,Z2401⟩,⟨Z3441,(R Z6988 u108 108),Z3441,Z3441⟩⟩,⟨⟨(R u1 Z823 1),Z4935,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1718,(R Z5713 u106 106),Z1718,Z1718⟩,⟨Z2657,(R (R Z6468 u85 85) u99 99),Z2657,Z2657⟩,⟨Z3661,(R (R Z7234 u85 85) u108 108),Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3732,(R (R Z7355 u28 28) u99 99),(R u1 Z15 1)⟩,⟨(R u84 Z902 84),(R (R Z5001 u63 63) u127 127),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1771,Z5750,Z1771,Z1771⟩,⟨Z2719,Z6532,Z2719,Z2719⟩⟩,⟨⟨Z268,(R Z4010 u106 106),(R Z7701 u108 108),Z268⟩,⟨(R (R Z1126 u85 85) u94 94),Z5301,(R (R Z1126 u85 85) u94 94),(R (R Z1126 u85 85) u94 94)⟩,⟨Z1969,(R (R Z5870 u63 63) u127 127),Z1969,Z1969⟩,⟨(R u57 Z2939 57),(R Z6719 u85 85),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4578 u106 106),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1288,Z5427,Z1288,Z1288⟩,⟨(R u121 Z2126 121),(R Z6086 u108 108),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3317,(R Z6859 u108 108),Z3317,Z3317⟩⟩,⟨⟨Z631,Z4838,Z631,Z631⟩,⟨(R Z1499 u85 85),(R (R (R Z5616 u63 63) u106 106) u127 127),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2488,(R Z6362 u28 28),Z2488,Z2488⟩,⟨Z3519,Z7040,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3776,Z7538,(R u1 Z36 1)⟩,⟨(R u84 Z944 84),(R (R Z5046 u63 63) u127 127),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1836,(R Z5780 u106 106),Z1836,Z1836⟩,⟨(R u126 Z2807 126),(R Z6566 u28 28),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R Z298 u69 69),(R Z4215 u106 106),(R (R Z7741 u28 28) u99 99),(R Z298 u69 69)⟩,⟨(R u71 Z1165 71),(R (R Z5326 u63 63) u127 127),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u7 Z1997 7),Z5974,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2958 121),Z6751,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z472,(R (R Z4671 u63 63) u127 127),Z472,Z472⟩,⟨Z1355,(R Z5469 u106 106),Z1355,Z1355⟩,⟨(R u107 (R Z2241 u99 99) 107),(R Z6142 u99 99),(R u107 (R Z2241 u99 99) 107),(R u107 (R Z2241 u99 99) 107)⟩,⟨Z3341,Z6890,Z3341,Z3341⟩⟩,⟨⟨(R u80 Z680 80),(R Z4864 u106 106),(R u80 Z680 80),(R u80 Z680 80)⟩,⟨(R (R Z1605 u79 79) u127 127),Z5659,(R (R Z1605 u79 79) u127 127),(R (R Z1605 u79 79) u127 127)⟩,⟨(R u121 Z2544 121),(R Z6404 u85 85),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3566,(R Z7103 u108 108),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3827,(R Z7594 u28 28),(R u65 Z68 65)⟩,⟨(R u116 (R u84 Z1006 84) 116),Z5220,(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨Z1898,Z5832,Z1898,Z1898⟩,⟨Z2854,Z6606,Z2854,Z2854⟩⟩,⟨⟨(R u71 Z328 71),(R Z4330 u106 106),(R Z7769 u99 99),(R u71 Z328 71)⟩,⟨(R Z1208 u20 20),Z5367,(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨Z2053,Z6008,Z2053,Z2053⟩,⟨(R u57 Z3020 57),(R Z6806 u85 85),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R Z518 u43 43),(R (R Z4730 u63 63) u127 127),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨Z1393,(R (R Z5507 u63 63) u127 127),Z1393,Z1393⟩,⟨Z2310,Z6204,Z2310,Z2310⟩,⟨Z3386,(R Z6955 u108 108),Z3386,Z3386⟩⟩,⟨⟨(R u80 Z801 80),Z4895,(R u80 Z801 80),(R u80 Z801 80)⟩,⟨(R u1 Z1663 1),(R (R Z5697 u63 63) u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2613,Z6440,Z2613,Z2613⟩,⟨Z3619,(R (R Z7154 u99 99) u108 108),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3866,(R (R Z7647 u28 28) u85 85),(R Z165 u20 20)⟩,⟨Z1047,Z5266,Z1047,Z1047⟩,⟨Z1925,Z5853,Z1925,Z1925⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z6654,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4474 u106 106),(R Z7808 u108 108),(R u71 Z367 71)⟩,⟨Z1232,Z5398,Z1232,Z1232⟩,⟨Z2075,(R Z6054 u85 85),Z2075,Z2075⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6835 u108 108),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u80 Z578 80),(R (R Z4783 u63 63) u127 127),(R u80 Z578 80),(R u80 Z578 80)⟩,⟨(R u84 Z1437 84),(R (R Z5565 u63 63) u127 127),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R Z2423 u43 43),Z6264,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3447,(R Z6996 u28 28),Z3447,Z3447⟩⟩,⟨⟨(R u65 Z845 65),Z4944,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1726,Z5730,Z1726,Z1726⟩,⟨(R u116 (R u84 Z2696 84) 116),(R Z6484 u85 85),(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩,⟨Z3671,(R Z7251 u28 28),Z3671,Z3671⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3750,(R Z7494 u99 99),(R u65 Z19 65)⟩,⟨(R u84 Z906 84),(R (R Z5011 u63 63) u127 127),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R Z1790 u43 43),(R Z5766 u106 106),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R (R Z2743 u54 54) u61 61),(R (R Z6542 u28 28) u99 99),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨Z286,Z4038,(R (R Z7714 u99 99) u108 108),Z286⟩,⟨(R u7 Z1132 7),(R (R Z5306 u63 63) u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z1975 u110 110),(R Z5914 u28 28),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u57 Z2946 57),Z6730,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z446,(R (R (R Z4586 u63 63) u106 106) u127 127),Z446,Z446⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5444 u106 106),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2151,Z6102,Z2151,Z2151⟩,⟨Z3321,(R Z6866 u99 99),Z3321,Z3321⟩⟩,⟨⟨(R (R Z646 u69 69) u79 79),Z4847,(R (R Z646 u69 69) u79 79),(R (R Z646 u69 69) u79 79)⟩,⟨Z1559,Z5638,Z1559,Z1559⟩,⟨(R (R Z2501 u108 108) u110 110),Z6370,(R (R Z2501 u108 108) u110 110),(R (R Z2501 u108 108) u110 110)⟩,⟨Z3527,Z7047,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3783,(R (R Z7568 u28 28) u85 85),(R u1 Z40 1)⟩,⟨(R u84 Z950 84),Z5052,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u116 Z1860 116),(R (R (R Z5785 u63 63) u106 106) u127 127),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u126 Z2815 126),(R Z6576 u99 99),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u7 Z305 7),Z4243,(R Z7745 u28 28),(R u7 Z305 7)⟩,⟨(R Z1177 u85 85),Z5348,(R Z1177 u85 85),(R Z1177 u85 85)⟩,⟨(R u71 Z2018 71),(R Z5984 u85 85),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2962 121),Z6755,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z483,Z4686,Z483,Z483⟩,⟨Z1372,Z5488,Z1372,Z1372⟩,⟨Z2256,Z6152,Z2256,Z2256⟩,⟨Z3355,(R Z6894 u99 99),Z3355,Z3355⟩⟩,⟨⟨(R u7 Z716 7),Z4876,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R (R Z1630 u16 16) u30 30) u64 64),(R Z5665 u106 106),(R (R (R Z1630 u16 16) u30 30) u64 64),(R (R (R Z1630 u16 16) u30 30) u64 64)⟩,⟨(R u121 Z2551 121),(R Z6410 u28 28),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3591,(R Z7117 u85 85),Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z88,Z3832,Z7604,Z88⟩,⟨(R u116 (R u84 Z1011 84) 116),Z5231,(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨Z1903,(R (R Z5837 u63 63) u127 127),Z1903,Z1903⟩,⟨Z2864,(R Z6616 u108 108),Z2864,Z2864⟩⟩,⟨⟨Z334,Z4362,Z7775,Z334⟩,⟨(R u84 Z1213 84),(R Z5374 u106 106),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2058,(R Z6016 u108 108),Z2058,Z2058⟩,⟨(R u121 Z3048 121),Z6812,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u107 Z529 107),(R Z4741 u106 106),(R u107 Z529 107),(R u107 Z529 107)⟩,⟨Z1424,Z5517,Z1424,Z1424⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6218 u108 108),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3413,Z6965,Z3413,Z3413⟩⟩,⟨⟨(R u80 (R Z805 u79 79) 80),(R (R Z4902 u63 63) u127 127),(R u80 (R Z805 u79 79) 80),(R u80 (R Z805 u79 79) 80)⟩,⟨(R u1 Z1674 1),(R (R Z5701 u63 63) u127 127),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2631,(R Z6452 u85 85),Z2631,Z2631⟩,⟨Z3641,(R Z7163 u108 108),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3875,(R Z7655 u85 85),(R u84 Z183 84)⟩,⟨Z1079,(R Z5273 u106 106),Z1079,Z1079⟩,⟨(R (R Z1945 u46 46) u54 54),Z5858,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u116 Z2910 116),Z6664,(R u116 Z2910 116),(R u116 Z2910 116)⟩⟩,⟨⟨Z387,Z4494,(R (R Z7823 u99 99) u108 108),Z387⟩,⟨(R u57 Z1245 57),Z5403,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2079,(R Z6062 u28 28),Z2079,Z2079⟩,⟨(R u126 Z3197 126),(R (R Z6841 u28 28) u99 99),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u80 Z589 80),Z4793,(R u80 Z589 80),(R u80 Z589 80)⟩,⟨Z1443,Z5577,Z1443,Z1443⟩,⟨(R u107 Z2428 107),Z6272,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3458,Z7004,Z3458,Z3458⟩⟩,⟨⟨Z873,Z4950,Z873,Z873⟩,⟨Z1736,(R (R Z5737 u63 63) u127 127),Z1736,Z1736⟩,⟨(R u116 (R u84 Z2701 84) 116),(R Z6496 u28 28),(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩,⟨Z3690,(R Z7268 u108 108),Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3756,(R Z7515 u99 99),(R u65 Z25 65)⟩,⟨Z910,(R Z5017 u106 106),Z910,Z910⟩,⟨Z1820,(R Z5772 u106 106),Z1820,Z1820⟩,⟨Z2766,(R Z6549 u28 28),Z2766,Z2766⟩⟩,⟨⟨Z290,Z4074,(R Z7727 u108 108),Z290⟩,⟨(R u7 Z1141 7),(R (R Z5311 u63 63) u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1984 7),Z5954,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2950 121),Z6737,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z454,(R (R Z4646 u63 63) u127 127),Z454,Z454⟩,⟨(R Z1336 u94 94),Z5452,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R Z2162 u46 46),(R Z6124 u85 85),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨Z3325,Z6873,Z3325,Z3325⟩⟩,⟨⟨(R (R Z651 u69 69) u79 79),Z4854,(R (R Z651 u69 69) u79 79),(R (R Z651 u69 69) u79 79)⟩,⟨Z1580,Z5645,Z1580,Z1580⟩,⟨(R u57 Z2515 57),Z6380,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3545,Z7082,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3803,(R Z7578 u28 28),(R u1 Z44 1)⟩,⟨(R u84 Z998 84),Z5197,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1879,Z5821,Z1879,Z1879⟩,⟨Z2825,Z6584,Z2825,Z2825⟩⟩,⟨⟨(R u7 Z311 7),Z4290,(R (R Z7751 u28 28) u99 99),(R u7 Z311 7)⟩,⟨Z1197,Z5355,Z1197,Z1197⟩,⟨Z2030,(R Z5992 u28 28),Z2030,Z2030⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6759,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R Z490 u106 106),Z4702,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1379,(R (R Z5493 u63 63) u127 127),Z1379,Z1379⟩,⟨Z2260,Z6172,Z2260,Z2260⟩,⟨Z3373,Z6898,Z3373,Z3373⟩⟩,⟨⟨(R u7 Z723 7),Z4884,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u80 Z1640 80),(R Z5670 u106 106),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R (R Z2582 u52 52) u54 54),Z6420,(R (R Z2582 u52 52) u54 54),(R (R Z2582 u52 52) u54 54)⟩,⟨Z3606,Z7127,Z3606,Z3606⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3854,(R (R Z7614 u99 99) u108 108),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u116 (R u84 Z1015 84) 116),Z5245,(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨Z1914,Z5843,Z1914,Z1914⟩,⟨(R Z2875 u127 127),(R Z6634 u99 99),(R Z2875 u127 127),(R Z2875 u127 127)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4418 u63 63) u127 127),(R Z7781 u99 99),(R u7 Z340 7)⟩,⟨(R u84 Z1220 84),(R Z5378 u106 106),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2064,Z6028,Z2064,Z2064⟩,⟨Z3071,(R (R Z6822 u85 85) u99 99),Z3071,Z3071⟩⟩,⟨⟨Z548,Z4747,Z548,Z548⟩,⟨(R u84 Z1428 84),(R (R Z5531 u63 63) u127 127),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R Z2342 u110 110),Z6238,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3425,(R (R Z6978 u85 85) u108 108),Z3425,Z3425⟩⟩,⟨⟨(R u80 (R Z809 u79 79) 80),(R Z4927 u106 106),(R u80 (R Z809 u79 79) 80),(R u80 (R Z809 u79 79) 80)⟩,⟨(R u65 Z1703 65),(R (R Z5706 u63 63) u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u116 Z2643 116),(R Z6460 u85 85),(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨Z3647,(R Z7211 u108 108),Z3647,Z3647⟩⟩⟩,⟨⟨⟨Z189,Z3879,(R (R Z7684 u85 85) u108 108),Z189⟩,⟨(R (R Z1100 u30 30) u54 54),Z5287,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1953,(R (R Z5862 u63 63) u127 127),Z1953,Z1953⟩,⟨(R u116 Z2916 116),(R Z6676 u108 108),(R u116 Z2916 116),(R u116 Z2916 116)⟩⟩,⟨⟨(R u65 Z415 65),Z4539,(R (R Z7829 u99 99) u108 108),(R u65 Z415 65)⟩,⟨(R u121 Z1268 121),Z5410,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2083,Z6070,Z2083,Z2083⟩,⟨(R u126 (R (R Z3210 u94 94) u110 110) 126),(R Z6845 u28 28),(R u126 (R (R Z3210 u94 94) u110 110) 126),(R u126 (R (R Z3210 u94 94) u110 110) 126)⟩⟩,⟨⟨Z606,(R (R Z4798 u63 63) u127 127),Z606,Z606⟩,⟨Z1464,Z5582,Z1464,Z1464⟩,⟨(R (R Z2451 u79 79) u127 127),Z6284,(R (R Z2451 u79 79) u127 127),(R (R Z2451 u79 79) u127 127)⟩,⟨Z3495,(R Z7017 u99 99),Z3495,Z3495⟩⟩,⟨⟨(R Z887 u20 20),Z4977,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1751,Z5741,Z1751,Z1751⟩,⟨(R u116 (R u84 Z2705 84) 116),(R Z6508 u99 99),(R u116 (R u84 Z2705 84) 116),(R u116 (R u84 Z2705 84) 116)⟩,⟨Z3707,(R Z7279 u108 108),Z3707,Z3707⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38639 ok38639)
