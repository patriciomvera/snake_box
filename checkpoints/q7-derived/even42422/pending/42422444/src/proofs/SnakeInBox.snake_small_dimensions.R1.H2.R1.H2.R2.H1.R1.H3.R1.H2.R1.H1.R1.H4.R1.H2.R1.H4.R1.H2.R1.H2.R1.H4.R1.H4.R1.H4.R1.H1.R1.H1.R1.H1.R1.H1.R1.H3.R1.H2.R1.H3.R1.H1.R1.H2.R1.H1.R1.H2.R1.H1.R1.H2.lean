import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s27927 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1117019160754192486) (lf 57349) (lf 57349)) (node (lf 15235063971) (lf 134705073717260) (lf 15235063971) (lf 15235063971)) (node (lf 3246987285079943315464) (lf 101164197412872) (lf 3246987285079943315464) (lf 3246987285079943315464)) (node (lf 2040055) (lf 122057200042026) (lf 2040055) (lf 2040055))) (node (node (lf 13490069641) (lf 1026937269984591912) (lf 13490069641) (lf 13490069641)) (node (lf 26391299260428) (lf 16443179034) (lf 26391299260428) (lf 26391299260428)) (node (lf 48384216547396) (lf 828753600296828940) (lf 48384216547396) (lf 48384216547396)) (node (lf 3293463) (lf 122060287049816) (lf 3293463) (lf 3293463))) (node (node (lf 12013707411) (lf 954868681233039424) (lf 12013707411) (lf 12013707411)) (node (lf 1107989974287270054) (lf 138001058676774) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 123160269373598) (lf 972858890352525332) (lf 123160269373598) (lf 123160269373598)) (lf 954848892238331932)) (node (node (lf 18143888236565) (lf 1026943867457142880) (lf 18143888236565) (lf 18143888236565)) (node (lf 14161600707) (lf 134703462613062) (lf 14161600707) (lf 14161600707)) (node (lf 66527500738633) (lf 7305703374689027883040) (lf 66527500738633) (lf 66527500738633)) (lf 1116998268757737479))) (node (node (node (lf 1597573) (lf 837755299711893532) (lf 1597573) (lf 1597573)) (node (lf 88255274378863047984037892) (lf 1130500273425743892) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 99740291233317385788735498) (lf 122054918340616) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2056381) (lf 107764488208452) (lf 2056381) (lf 2056381))) (node (node (lf 6346382602072256233604) (lf 1117018059967332392) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 8707709976289488437388) (lf 1103472079396962336) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 47834326425623) (lf 891789699013197836) (lf 47834326425623) (lf 47834326425623)) (lf 3260711)) (node (node (lf 117108525670533) (lf 9150539933640156676168) (lf 117108525670533) (lf 117108525670533)) (node (lf 105015911276715) (lf 1130512369530224682) (lf 105015911276715) (lf 105015911276715)) (node (lf 123709958062240) (lf 101165136740374) (lf 123709958062240) (lf 123709958062240)) (lf 105562444922920)) (node (node (lf 990895282853224596) (lf 1103473177297993736) (lf 990895282853224596) (lf 990895282853224596)) (node (lf 117111478853765) (lf 134704670638160) (lf 117111478853765) (lf 117111478853765)) (node (lf 1957999) (lf 122056528953376) (lf 1957999) (lf 1957999)) (lf 116554004594699))) (node (node (node (lf 2483200005) (lf 8412724189696705167388) (lf 2483200005) (lf 2483200005)) (node (lf 126455045701766) (lf 1103469879702585366) (lf 126455045701766) (lf 126455045701766)) (node (lf 5436465223) (lf 666609717644263436) (lf 5436465223) (lf 5436465223)) (node (lf 3227907) (lf 14899675240) (lf 3227907) (lf 3227907))) (node (node (lf 1187975) (lf 8412724198492798189612) (lf 1187975) (lf 1187975)) (node (lf 11215908654132681342992) (lf 1103500666699710496) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 123709622493385) (lf 855765297221812244) (lf 123709622493385) (lf 123709622493385)) (lf 3350935)) (node (node (lf 12416458903) (lf 981901273039814740) (lf 12416458903) (lf 12416458903)) (node (lf 4362592287) (lf 1130534360165761072) (lf 4362592287) (lf 4362592287)) (node (lf 55531914428452) (lf 882793492458504218) (lf 55531914428452) (lf 55531914428452)) (lf 900814492534374444)) (node (node (lf 14966841503) (lf 1130522262853320712) (lf 14966841503) (lf 14966841503)) (node (lf 98531217785703672605851654) (lf 5903624711100845686792) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 974899) (lf 882795693897973796) (lf 974899) (lf 974899)) (lf 123154631229526))) (node (node (node (lf 188423) (lf 102261695397928) (lf 188423) (lf 188423)) (node (lf 90068884532267570048622602) (lf 137998776270870) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1728595) (lf 76972793479180) (lf 1728595) (lf 1728595)) (node (lf 3260685) (lf 122059078893638) (lf 3260685) (lf 3260685))) (node (node (lf 5435957257) (lf 981886980462428218) (lf 5435957257) (lf 5435957257)) (node (lf 409620) (lf 1103490771363348516) (lf 409620) (lf 409620)) (node (lf 9224371956933029675210) (lf 720657309608706068) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3318163)) (node (node (lf 972865490509791368) (lf 1117012562409111638) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 106115557105825) (lf 1130514569895690302) (lf 106115557105825) (lf 106115557105825)) (node (lf 127008828350631) (lf 107764488110106) (lf 127008828350631) (lf 127008828350631)) (lf 981886979388424203)) (node (node (lf 106113677893777) (lf 1103473177566429196) (lf 106113677893777) (lf 106113677893777)) (node (lf 57729796874311) (lf 7010501413119470108680) (lf 57729796874311) (lf 57729796874311)) (node (lf 2056371) (lf 999907980068044838) (lf 2056371) (lf 2056371)) (lf 1035951066443415563)))) (node (node (node (node (lf 548869) (lf 837755296490520604) (lf 548869) (lf 548869)) (node (lf 12013887651) (lf 1130534357749841932) (lf 12013887651) (lf 12013887651)) (node (lf 119310502109321) (lf 882780300735184904) (lf 119310502109321) (lf 119310502109321)) (node (lf 8121139304) (lf 855780693203468336) (lf 8121139304) (lf 8121139304))) (node (node (lf 221195) (lf 125351037157416) (lf 221195) (lf 221195)) (node (lf 95119232770189) (lf 134703328296986) (lf 95119232770189) (lf 95119232770189)) (node (lf 48384216432660) (lf 765688907835981836) (lf 48384216432660) (lf 48384216432660)) (lf 3244315)) (node (node (lf 945853788350218387) (lf 8486484164185122619456) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 1107989973884518550) (lf 137999850012710) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 1843297) (lf 82468741005334) (lf 1843297) (lf 1843297)) (lf 1008892087766876188)) (node (node (lf 17594132414484) (lf 1117018059967381604) (lf 17594132414484) (lf 17594132414484)) (node (lf 1613893) (lf 138003609075782) (lf 1613893) (lf 1613893)) (node (lf 13282196222757368004680) (lf 891813892027105312) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 954873081225707592))) (node (node (node (lf 1204363) (lf 8412616103305648078876) (lf 1204363) (lf 1204363)) (node (lf 125355869642914) (lf 1103490770289606676) (lf 125355869642914) (lf 125355869642914)) (node (lf 119860392116362) (lf 6051198665889813790732) (lf 119860392116362) (lf 119860392116362)) (node (lf 1941725) (lf 972886383511928902) (lf 1941725) (lf 1941725))) (node (node (lf 774704907278172292) (lf 864785693569187884) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 7449485359) (lf 1130496975696117792) (lf 7449485359) (lf 7449485359)) (node (lf 1777753) (lf 122055186579468) (lf 1777753) (lf 1777753)) (lf 3244331)) (node (node (lf 10256777031044682629126) (lf 1117002666804428872) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1126003273486450858) (lf 1130522265135022122) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 7181475939) (lf 891795196571336726) (lf 7181475939) (lf 7181475939)) (lf 5771689995)) (node (node (lf 1302559) (lf 134702523547656) (lf 1302559) (lf 1302559)) (node (lf 954873085387358340) (lf 16845176912) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 7449960495) (lf 6494019616045590200356) (lf 7449960495) (lf 7449960495)) (lf 1008922873824018516))) (node (node (node (lf 10000343173) (lf 9150611967044938924060) (lf 10000343173) (lf 10000343173)) (node (lf 26940786663433) (lf 1103473178237517846) (lf 26940786663433) (lf 26940786663433)) (node (lf 7449731143) (lf 738667307118837772) (lf 7449731143) (lf 7449731143)) (node (lf 3293443) (lf 891817186803892286) (lf 3293443) (lf 3293443))) (node (node (lf 1695883) (lf 9150611975841031946284) (lf 1695883) (lf 1695883)) (node (lf 12953460881) (lf 137999447556128) (lf 12953460881) (lf 12953460881)) (node (lf 136904298930377) (lf 81369229377556) (lf 136904298930377) (lf 136904298930377)) (lf 3260743)) (node (node (lf 14564139159) (lf 1117009263874195540) (lf 14564139159) (lf 14564139159)) (node (lf 12953575583) (lf 134703463465030) (lf 12953575583) (lf 12953575583)) (node (lf 1099008066820260036) (lf 765702099425329178) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 1026915279751708683)) (node (node (lf 53330676293661) (lf 137997836943368) (lf 53330676293661) (lf 53330676293661)) (node (lf 127007486173379) (lf 666607518621007880) (lf 127007486173379) (lf 127007486173379)) (node (lf 64877763379250) (lf 828759099599880230) (lf 64877763379250) (lf 64877763379250)) (lf 126450683002891))) (node (node (node (lf 1237127) (lf 1035933474257109032) (lf 1237127) (lf 1237127)) (node (lf 94569476931722) (lf 134700241584150) (lf 94569476931722) (lf 94569476931722)) (node (lf 5704933395) (lf 828750301761896460) (lf 5704933395) (lf 5704933395)) (node (lf 3244303) (lf 122059079090246) (lf 3244303) (lf 3244303))) (node (node (lf 9731940489) (lf 8486529196882861523002) (lf 9731940489) (lf 9731940489)) (node (lf 12416606375) (lf 134701180911652) (lf 12416606375) (lf 12416606375)) (node (lf 1126021967331868874) (lf 999890386673778708) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 3285391)) (node (node (lf 972878685320413320) (lf 1035953265466703958) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 869299194305052832) (lf 138003609010238) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 135805189808295) (lf 12348882970) (lf 135805189808295) (lf 135805189808295)) (lf 1035930178205564986)) (node (node (lf 15100813457) (lf 134702523580428) (lf 15100813457) (lf 15100813457)) (node (lf 57729259986953) (lf 828753600028393480) (lf 57729259986953) (lf 57729259986953)) (node (lf 9224480056518695862450) (lf 999917875672842278) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 1117015862219309152)))) (node (node (node (node (lf 286739) (lf 1116978477548240924) (lf 286739) (lf 286739)) (node (lf 55528357404707) (lf 137998641610772) (lf 55528357404707) (lf 55528357404707)) (node (lf 972888033719779464) (lf 999907978054778888) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 136905708437688) (lf 972874282441506864) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 1400971) (lf 1008926169741606952) (lf 1400971) (lf 1400971)) (node (lf 103915728511117) (lf 16442327066) (lf 103915728511117) (lf 103915728511117)) (node (lf 119311307415701) (lf 909828289194442764) (lf 119311307415701) (lf 119311307415701)) (lf 3211553)) (node (node (lf 5704491029) (lf 1026926275271098432) (lf 5704491029) (lf 5704491029)) (node (lf 16711688377) (lf 1130534359494672422) (lf 16711688377) (lf 16711688377)) (node (lf 6510215200) (lf 720658409120333846) (lf 6510215200) (lf 6510215200)) (lf 85771235967004)) (node (node (lf 88521223348365) (lf 1103463281693196296) (lf 88521223348365) (lf 88521223348365)) (node (lf 6778593349) (lf 134703731048522) (lf 6778593349) (lf 6778593349)) (node (lf 61030076604459) (lf 891800692518862880) (lf 61030076604459) (lf 61030076604459)) (lf 1008916277022687304))) (node (node (node (lf 1597587) (lf 8486457122796149047324) (lf 1597587) (lf 1597587)) (node (lf 125355869642884) (lf 134700107169812) (lf 125355869642884) (lf 125355869642884)) (node (lf 5033730061) (lf 828743704692031500) (lf 5033730061) (lf 5033730061)) (node (lf 7986864191) (lf 111063023091786) (lf 7986864191) (lf 7986864191))) (node (node (lf 385041) (lf 8486457131592242069548) (lf 385041) (lf 385041)) (node (lf 4228243495) (lf 1130507970812559392) (lf 4228243495) (lf 4228243495)) (node (lf 53332287348809) (lf 122055186776076) (lf 53332287348809) (lf 53332287348809)) (lf 3178801)) (node (node (lf 10671546515) (lf 8412724213885960978504) (lf 10671546515) (lf 10671546515)) (node (lf 12685107357) (lf 1103512761998884906) (lf 12685107357) (lf 12685107357)) (node (lf 15369789635) (lf 82470352060438) (lf 15369789635) (lf 15369789635)) (lf 125351036780555)) (node (node (lf 2080595991) (lf 1103489669972656136) (lf 2080595991) (lf 2080595991)) (node (lf 1026937276696404100) (lf 138003205652568) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 16040960177) (lf 828759099465662500) (lf 16040960177) (lf 16040960177)) (lf 1035944471856726100))) (node (node (node (lf 11074117765) (lf 954857684640038952) (lf 11074117765) (lf 11074117765)) (node (lf 57727649128485) (lf 134702523662358) (lf 57727649128485) (lf 57727649128485)) (node (lf 14966972615) (lf 101164465209356) (lf 14966972615) (lf 14966972615)) (node (lf 3211529) (lf 7969885260326791331908) (lf 3211529) (lf 3211529))) (node (node (lf 927828394321723526) (lf 900822185827434554) (lf 927828394321723526) (lf 927828394321723526)) (node (lf 417827) (lf 1103475378200330276) (lf 417827) (lf 417827)) (node (lf 1117015867454554312) (lf 6051252713483388846100) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 3178833)) (node (node (lf 12416360585) (lf 9150593983432754987092) (lf 12416360585) (lf 12416360585)) (node (lf 35738356162593) (lf 16845832272) (lf 35738356162593) (lf 35738356162593)) (node (lf 1099008066820014244) (lf 909818389160312858) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 94565113888779)) (node (node (lf 10625756967207516225552) (lf 1130484879725854732) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 1035941177416278150) (lf 675614717875765256) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 2007251) (lf 909828290939273254) (lf 2007251) (lf 2007251)) (lf 1008926172627337306))) (node (node (node (lf 40134926016521) (lf 109956934729768) (lf 40134926016521) (lf 40134926016521)) (node (lf 1417261) (lf 137999446966298) (lf 1417261) (lf 1417261)) (node (lf 14698586323) (lf 7453205258689818394636) (lf 14698586323) (lf 14698586323)) (node (lf 3178773) (lf 999917878088761418) (lf 3178773) (lf 3178773))) (node (node (lf 11879456905) (lf 7822320312737077985344) (lf 11879456905) (lf 11879456905)) (node (lf 12416508055) (lf 138003608797220) (lf 12416508055) (lf 12416508055)) (node (lf 15101305045) (lf 891794095449096212) (lf 15101305045) (lf 15101305045)) (lf 3219847)) (node (node (lf 50029859659795) (lf 136347495776342) (lf 50029859659795) (lf 50029859659795)) (node (lf 4765294659) (lf 1103490773510832196) (lf 4765294659) (lf 4765294659)) (node (lf 1108012517094375590) (lf 118753162035226) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 1116994971498381370)) (node (node (lf 2617548835) (lf 1103490769752735756) (lf 2617548835) (lf 2617548835)) (node (lf 57730333745221) (lf 7453250292487068925960) (lf 57730333745221) (lf 57730333745221)) (node (lf 2023543) (lf 7453277332776530870314) (lf 2023543) (lf 2023543)) (lf 125353654567012)))) (node (node (node (node (lf 1106053) (lf 774704904928591900) (lf 1106053) (lf 1106053)) (node (lf 6778331173) (lf 1130493676355878932) (lf 6778331173) (lf 6778331173)) (node (lf 6107553867) (lf 122054918144008) (lf 6107553867) (lf 6107553867)) (node (lf 2056411) (lf 122058542874686) (lf 2056411) (lf 2056411))) (node (node (lf 3020136461) (lf 1035951066443415592) (lf 3020136461) (lf 3020136461)) (node (lf 8707709976289488486564) (lf 16846143514) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 9002984002601856041108) (lf 101164465848332) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3309861)) (node (node (lf 117108525670547) (lf 954873077937373256) (lf 117108525670547) (lf 117108525670547)) (node (lf 34088820293658) (lf 1130507971483648042) (lf 34088820293658) (lf 34088820293658)) (node (lf 123709890961569) (lf 765694405394120726) (lf 123709890961569) (lf 123709890961569)) (lf 94560953106443)) (node (node (lf 103914386137229) (lf 1103469878763061256) (lf 103914386137229) (lf 103914386137229)) (node (lf 117111478853827) (lf 138003609108554) (lf 117111478853827) (lf 117111478853827)) (node (lf 58830449360938) (lf 909815092638990368) (lf 58830449360938) (lf 58830449360938)) (lf 109960223342664))) (node (node (node (lf 1409359877) (lf 1026906483659030556) (lf 1409359877) (lf 1409359877)) (node (lf 10847144904496058220550) (lf 134700107366420) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 4966613004) (lf 7453151215494289850380) (lf 4966613004) (lf 4966613004)) (node (lf 901182) (lf 14899675216) (lf 901182) (lf 901182))) (node (node (lf 647199) (lf 1026915279752052780) (lf 647199) (lf 647199)) (node (lf 35737416605737) (lf 1103492970118201376) (lf 35737416605737) (lf 35737416605737)) (node (lf 66526963769429) (lf 675621314945531924) (lf 66526963769429) (lf 66526963769429)) (lf 3326257)) (node (node (lf 10134659209) (lf 8486529204579442917448) (lf 10134659209) (lf 10134659209)) (node (lf 864795044787617948) (lf 1130514568956166192) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 1876069) (lf 747685501624123418) (lf 1876069) (lf 1876069)) (lf 9329000488)) (node (node (lf 12819112095) (lf 1130514566271811592) (lf 12819112095) (lf 12819112095)) (node (lf 47834058006599) (lf 630578716367486984) (lf 47834058006599) (lf 47834058006599)) (node (lf 1949872) (lf 101166076264484) (lf 1949872) (lf 1949872)) (lf 1117009265149542484))) (node (node (node (lf 13221798021) (lf 102260353220648) (lf 13221798021) (lf 13221798021)) (node (lf 1400875) (lf 1103490770423824406) (lf 1400875) (lf 1400875)) (node (lf 6510223439) (lf 909804095509053452) (lf 6510223439) (lf 6510223439)) (node (lf 3326217) (lf 972885278631592004) (lf 3326217) (lf 3326217))) (node (node (lf 3288473613) (lf 9150485882748046737466) (lf 3288473613) (lf 3288473613)) (node (lf 1466515) (lf 138001058660388) (lf 1466515) (lf 1466515)) (node (lf 6107578394) (lf 7010483405318030360596) (lf 6107578394) (lf 6107578394)) (lf 3342673)) (node (node (lf 14563942537) (lf 9150621005030519259220) (lf 14563942537) (lf 14563942537)) (node (lf 106115691389105) (lf 16443179112) (lf 106115691389105) (lf 106115691389105)) (node (lf 57731273252903) (lf 891806189405683738) (lf 57731273252903) (lf 57731273252903)) (lf 900822189384204346)) (node (node (lf 15100813471) (lf 137998104739852) (lf 15100813471) (lf 15100813471)) (node (lf 48933166964805) (lf 6125057697579801018376) (lf 48933166964805) (lf 48933166964805)) (node (lf 2023635) (lf 101166210678822) (lf 2023635) (lf 2023635)) (lf 119856096428122))) (node (node (node (lf 9740205152082650513412) (lf 1035937872303685672) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 26941055082509) (lf 137999849668634) (lf 26941055082509) (lf 26941055082509)) (node (lf 14698569875) (lf 6272631652368769122316) (lf 14698569875) (lf 14698569875)) (node (lf 3162391) (lf 122060286918736) (lf 3162391) (lf 3162391))) (node (node (lf 1543675923) (lf 954868679890862144) (lf 1543675923) (lf 1543675923)) (node (lf 12819259543) (lf 1130534359360454692) (lf 12819259543) (lf 12819259543)) (node (lf 123710025195727) (lf 909808495569223700) (lf 123710025195727) (lf 123710025195727)) (lf 774704907143184412)) (node (node (lf 85232590831888008332066826) (lf 1035947768177016922) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 13624713411) (lf 1103500669115629636) (lf 13624713411) (lf 13624713411)) (node (lf 57731273498665) (lf 7305649331493499338784) (lf 57731273498665) (lf 57731273498665)) (lf 105562445103168)) (node (node (lf 6644129827) (lf 134699570298892) (lf 6644129827) (lf 6644129827)) (node (lf 48933703852041) (lf 891813890416492552) (lf 48933703852041) (lf 48933703852041)) (node (lf 974951) (lf 891806191687614506) (lf 974951) (lf 974951)) (lf 126450951569419))))) (node (node (node (node (node (lf 90117) (lf 136347495776267) (lf 90117) (lf 90117)) (node (lf 11476983971) (lf 138003608600588) (lf 11476983971) (lf 11476983971)) (node (lf 119310502125765) (lf 7305793433487435923464) (lf 119310502125765) (lf 119310502125765)) (node (lf 2023655) (lf 122058140155952) (lf 2023655) (lf 2023655))) (node (node (lf 900799099506311300) (lf 1035944469373550632) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 97318390292645) (lf 16845832218) (lf 97318390292645) (lf 97318390292645)) (node (lf 48384216547348) (lf 7453232280287582666764) (lf 48384216547348) (lf 48384216547348)) (node (lf 3326231) (lf 130856782774376) (lf 3326231) (lf 3326231))) (node (node (lf 14161191059) (lf 9150539929242110165056) (lf 14161191059) (lf 14161191059)) (node (lf 1107989974287270038) (lf 1130507971215212582) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 1008928926708908190) (lf 122055723646996) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 85770967367708)) (node (node (lf 18143888236557) (lf 9150612004428334268512) (lf 18143888236557) (lf 18143888236557)) (node (lf 15235342531) (lf 138001997496390) (lf 15235342531) (lf 15235342531)) (node (lf 66527500738601) (lf 792721500716531744) (lf 66527500738601) (lf 66527500738601)) (lf 1116998269764829248))) (node (node (node (lf 1204359) (lf 9150422815860589019164) (lf 1204359) (lf 1204359)) (node (lf 125905692565667) (lf 134702523645972) (lf 125905692565667) (lf 125905692565667)) (node (lf 120410416439491) (lf 5534689831825006821388) (lf 120410416439491) (lf 120410416439491)) (node (lf 2007277) (lf 107764488405060) (lf 2007277) (lf 2007277))) (node (node (lf 702640716170477700) (lf 1117019159478976552) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 3288719403) (lf 1130493677161185312) (lf 3288719403) (lf 3288719403)) (node (lf 531473140380483654) (lf 909804095912099852) (lf 531473140380483654) (lf 531473140380483654)) (lf 3309863)) (node (node (lf 954848892909928580) (lf 1008916274136924232) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 9224227824150620029098) (lf 1130514568553513002) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 123709823844512) (lf 101165136936982) (lf 123709823844512) (lf 123709823844512)) (lf 109960223064104)) (node (node (lf 990895282853224588) (lf 1130494775062216712) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 125907571875973) (lf 16443490384) (lf 125907571875973) (lf 125907571875973)) (node (lf 7449960551) (lf 6494001601647080685604) (lf 7449960551) (lf 7449960551)) (lf 116557561380948))) (node (node (node (lf 4630683653) (lf 9150593952646429409308) (lf 4630683653) (lf 4630683653)) (node (lf 26940786663461) (lf 1130491477466808342) (lf 26940786663461) (lf 26940786663461)) (node (lf 7449747535) (lf 8781316788803793485836) (lf 7449747535) (lf 7449747535)) (node (lf 3252619) (lf 130856783380590) (lf 3252619) (lf 3252619))) (node (node (lf 1302673) (lf 9150593961442522431532) (lf 1302673) (lf 1302673)) (node (lf 11215908654132681310224) (lf 134705073881120) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 15101272277) (lf 882786895388688404) (lf 15101272277) (lf 15101272277)) (lf 3162439)) (node (node (lf 14563942551) (lf 1008922871206690900) (lf 14563942551) (lf 14563942551)) (node (lf 4228341791) (lf 134702926594110) (lf 4228341791) (lf 4228341791)) (node (lf 57181383196708) (lf 891800691847462938) (lf 57181383196708) (lf 57181383196708)) (lf 94563771711499)) (node (node (lf 999903581619609750) (lf 134705073684488) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 98531217821735768226848774) (lf 6124985639985762959368) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 811091) (lf 90166933454884) (lf 811091) (lf 811091)) (lf 125353386082390))) (node (node (node (lf 319495) (lf 1116994970222805032) (lf 319495) (lf 319495)) (node (lf 90068884532267569981440010) (lf 1103500666028621846) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 5839167571) (lf 6051252709085342334988) (lf 5839167571) (lf 5839167571)) (node (lf 3293453) (lf 108858631127110) (lf 3293453) (lf 3293453))) (node (node (lf 3288604689) (lf 9150566947541339553850) (lf 3288604689) (lf 3288604689)) (node (lf 3355738132) (lf 1130512369127571492) (lf 3355738132) (lf 3355738132)) (node (lf 1126021967399051474) (lf 7969714097152671875092) (lf 1126021967399051474) (lf 1126021967399051474)) (lf 3178857)) (node (node (lf 972878685320429716) (lf 1026943867054456918) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 106115288670369) (lf 138001460625470) (lf 106115288670369) (lf 106115288670369)) (node (lf 135805726941383) (lf 111063023042586) (lf 135805726941383) (lf 135805726941383)) (lf 981886982677020730)) (node (node (lf 123705863938193) (lf 1130494775330652172) (lf 123705863938193) (lf 123705863938193)) (node (lf 44535120453641) (lf 7305649318299359805448) (lf 44535120453641) (lf 44535120453641)) (node (lf 1859795) (lf 909818391173873702) (lf 1859795) (lf 1859795)) (lf 123154631311456)))) (node (node (node (node (lf 155659) (lf 900805692213231644) (lf 155659) (lf 155659)) (node (lf 15235113123) (lf 1103464382010146836) (lf 15235113123) (lf 15235113123)) (node (lf 118760746303684) (lf 7453376393276635529224) (lf 118760746303684) (lf 118760746303684)) (node (lf 8121139288) (lf 891809488611885104) (lf 8121139288) (lf 8121139288))) (node (node (lf 352267) (lf 126450683002920) (lf 352267) (lf 352267)) (node (lf 103915728511141) (lf 138001997414426) (lf 103915728511141) (lf 103915728511141)) (node (lf 119311307530437) (lf 828759097855049740) (lf 119311307530437) (lf 119311307530437)) (lf 3277083)) (node (node (lf 1220629) (lf 9150566950839874437184) (lf 1220629) (lf 1220629)) (node (lf 1581241) (lf 1103500667102363686) (lf 1581241) (lf 1581241)) (node (lf 53332287299617) (lf 82470351618070) (lf 53332287299617) (lf 53332287299617)) (lf 1026906486276390940)) (node (node (lf 17594132414476) (lf 1117019159479009382) (lf 17594132414476) (lf 17594132414476)) (node (lf 4899512387) (lf 134703462809670) (lf 4899512387) (lf 4899512387)) (node (lf 13282128667113555558440) (lf 101165808025632) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 109960223178824))) (node (node (node (lf 1335435) (lf 9150485866255372320796) (lf 1335435) (lf 1335435)) (node (lf 1026915284114751620) (lf 1130512368053829652) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 981897982089117834) (lf 6124985642184786214924) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1941693) (lf 122059079745606) (lf 1941693) (lf 1941693))) (node (node (lf 139275) (lf 9150449846254446313516) (lf 139275) (lf 139275)) (node (lf 3154468903) (lf 134702523744288) (lf 3154468903) (lf 3154468903)) (node (lf 53332287348821) (lf 76972793921548) (lf 53332287348821) (lf 53332287348821)) (lf 3260715)) (node (node (lf 1252047976952643590) (lf 8412697192288196706376) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 1126004372998078634) (lf 138003608846378) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 6778806307) (lf 909809593470238742) (lf 6778806307) (lf 6778806307)) (lf 9328836648)) (node (node (lf 2214846491) (lf 138001058430984) (lf 2214846491) (lf 2214846491)) (node (lf 1026930679425286276) (lf 138004682096720) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 13503516619794991923246) (lf 828755800930730020) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 1008922874092453972))) (node (node (node (lf 11074084997) (lf 1035913683316555804) (lf 11074084997) (lf 11074084997)) (node (lf 57727649128487) (lf 1130494776001740822) (lf 57727649128487) (lf 57727649128487)) (node (lf 13893198023) (lf 747674506507796492) (lf 13893198023) (lf 13893198023)) (node (lf 3318163) (lf 972881979022901310) (lf 3318163) (lf 3318163))) (node (node (lf 1302663) (lf 9150620983040286703660) (lf 1302663) (lf 1302663)) (node (lf 105564995944592) (lf 1130534359092019232) (lf 105564995944592) (lf 105564995944592)) (node (lf 15101272265) (lf 972858889278275604) (lf 15101272265) (lf 15101272265)) (lf 3293511)) (node (node (lf 10805747849) (lf 9150566961834990714964) (lf 10805747849) (lf 10805747849)) (node (lf 12819325087) (lf 138001998348358) (lf 12819325087) (lf 12819325087)) (node (lf 1099008066820260004) (lf 792723697592205338) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 1026915282369413164)) (node (node (lf 53330676293649) (lf 1103512759717183496) (lf 53330676293649) (lf 53330676293649)) (node (lf 927851487757353094) (lf 7305586267904576503816) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 2023669) (lf 855785095410728998) (lf 2023669) (lf 2023669)) (lf 9329000534))) (node (node (node (lf 1368199) (lf 105560230330408) (lf 1368199) (lf 1368199)) (node (lf 102266125508746) (lf 137998776467478) (lf 102266125508746) (lf 102266125508746)) (node (lf 6107619411) (lf 7010483400919983849484) (lf 6107619411) (lf 6107619411)) (node (lf 3260687) (lf 1071978770393317446) (lf 3260687) (lf 3260687))) (node (node (lf 10805715085) (lf 9150611983537613340730) (lf 10805715085) (lf 10805715085)) (node (lf 12416606359) (lf 137999715794980) (lf 12416606359) (lf 12416606359)) (node (lf 15101305051) (lf 101165002522644) (lf 15101305051) (lf 15101305051)) (lf 3309935)) (node (node (lf 50029859676187) (lf 125351439925334) (lf 50029859676187) (lf 50029859676187)) (node (lf 869299194036617376) (lf 134702925938750) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 1108016365720846534) (lf 104458973855770) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 102261695397895)) (node (node (lf 15101075617) (lf 138001058463756) (lf 15101075617) (lf 15101075617)) (node (lf 48933703852101) (lf 7010510420318724866056) (lf 48933703852101) (lf 48933703852101)) (node (lf 2040053) (lf 122056931606566) (lf 2040053) (lf 2040053)) (lf 1035953265466703883)))) (node (node (node (node (lf 548883) (lf 774704903586414620) (lf 548883) (lf 548883)) (node (lf 6778298403) (lf 1103469879568367636) (lf 6778298403) (lf 6778298403)) (node (lf 118760746303624) (lf 891787499989942280) (lf 118760746303624) (lf 118760746303624)) (node (lf 1121531563521802424) (lf 122057602498608) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 1663115) (lf 1035947767908483112) (lf 1663115) (lf 1663115)) (node (lf 130304007577741) (lf 16844980250) (lf 130304007577741) (lf 130304007577741)) (node (lf 121510330671253) (lf 101164465651724) (lf 121510330671253) (lf 121510330671253)) (lf 3244321)) (node (node (lf 10182981046450943836164) (lf 9150611986836148224064) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1531963) (lf 1130500274902138922) (lf 1531963) (lf 1531963)) (node (lf 123710025212121) (lf 999887088273063958) (lf 123710025212121) (lf 123710025212121)) (lf 1116978478555529244)) (node (node (lf 121506840682645) (lf 1103464381204840456) (lf 121506840682645) (lf 121506840682645)) (node (lf 55531042054213) (lf 138002265931850) (lf 55531042054213) (lf 55531042054213)) (node (lf 60480320979018) (lf 999907979665391648) (lf 60480320979018) (lf 60480320979018)) (lf 1026930675263766600))) (node (node (node (lf 1597603) (lf 954848890023739420) (lf 1597603) (lf 1597603)) (node (lf 1368103) (lf 1103500665894404116) (lf 1368103) (lf 1368103)) (node (lf 5436383245) (lf 7010429357724455305228) (lf 5436383245) (lf 5436383245)) (node (lf 966766) (lf 122059348181066) (lf 966766) (lf 966766))) (node (node (lf 647185) (lf 954857686116761644) (lf 647185) (lf 647185)) (node (lf 7449468967) (lf 1103489671583268896) (lf 7449468967) (lf 7449468967)) (node (lf 66526963769431) (lf 675621309711040532) (lf 66526963769431) (lf 66526963769431)) (lf 3244337)) (node (node (lf 1237139) (lf 8486511190180933402696) (lf 1237139) (lf 1237139)) (node (lf 12953559213) (lf 1130534359763107882) (lf 12953559213) (lf 12953559213)) (node (lf 15369789603) (lf 972859989864153110) (lf 15369789603) (lf 15369789603)) (lf 125353654517800)) (node (node (lf 4228112411) (lf 1103490769484300296) (lf 4228112411) (lf 4228112411)) (node (lf 1630279) (lf 16846143592) (lf 1630279) (lf 1630279)) (node (lf 1949932) (lf 7453277329477995986980) (lf 1949932) (lf 1949932)) (lf 116557561544788))) (node (node (node (lf 13221601413) (lf 1008900880973791272) (lf 13221601413) (lf 13221601413)) (node (lf 57727112224777) (lf 1103486372377247766) (lf 57727112224777) (lf 57727112224777)) (node (lf 16040714439) (lf 855760899175301132) (lf 16040714439) (lf 16040714439)) (node (lf 3227913) (lf 891820485338775620) (lf 3227913) (lf 3227913))) (node (node (lf 1187857) (lf 8265042167208377647162) (lf 1187857) (lf 1187857)) (node (lf 417811) (lf 1130496975964553252) (lf 417811) (lf 417811)) (node (lf 1794139) (lf 6125039689778361270292) (lf 1794139) (lf 1794139)) (lf 3211601)) (node (node (lf 14563844233) (lf 8486529211176512684116) (lf 14563844233) (lf 14563844233)) (node (lf 4362584112) (lf 134704671424600) (lf 4362584112) (lf 4362584112)) (node (lf 1892455) (lf 792726996127137818) (lf 1892455) (lf 1892455)) (lf 1116987273641295883)) (node (node (lf 10805829789) (lf 1103464381473275916) (lf 10805829789) (lf 10805829789)) (node (lf 1035941177349128326) (lf 720650709317664776) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 2007219) (lf 101166210482214) (lf 2007219) (lf 2007219)) (lf 1026940571136852058))) (node (node (node (lf 9740061023700435124228) (lf 981894675969933352) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 26941055131685) (lf 134701180551194) (lf 26941055131685) (lf 26941055131685)) (node (lf 14295916739) (lf 720652911562194956) (lf 14295916739) (lf 14295916739)) (node (lf 3195157) (lf 972888577166475338) (lf 3195157) (lf 3195157))) (node (node (lf 11879587985) (lf 8265042170506912530496) (lf 11879587985) (lf 11879587985)) (node (lf 16577405095) (lf 134701181108260) (lf 16577405095) (lf 16577405095)) (node (lf 15101304989) (lf 999907978860085268) (lf 15101304989) (lf 15101304989)) (lf 102263909990407)) (node (node (lf 50031738740763) (lf 1008926170412744794) (lf 50031738740763) (lf 50031738740763)) (node (lf 5033730115) (lf 1130512371275055172) (lf 5033730115) (lf 5033730115)) (node (lf 1108016365720617126) (lf 6979977242) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 900825487650652224)) (node (node (lf 2885984291) (lf 1130512367516958732) (lf 2885984291) (lf 2885984291)) (node (lf 48933166948361) (lf 828759097586614280) (lf 48933166948361) (lf 48933166948361)) (node (lf 991351) (lf 122058140106794) (lf 991351) (lf 991351)) (lf 1117018059967332359)))) (node (node (node (node (lf 1138821) (lf 9150359765465805717532) (lf 1138821) (lf 1138821)) (node (lf 6778363941) (lf 1103473178103300116) (lf 6778363941) (lf 6778363941)) (node (lf 7181295691) (lf 74773770665992) (lf 7181295691) (lf 7181295691)) (node (lf 2056379) (lf 104465953521726) (lf 2056379) (lf 2056379))) (node (node (lf 80999653353768227677749252) (lf 1117015860944044072) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 8707655931444491223180) (lf 16442523674) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 9003002017000365523092) (lf 855760900383555596) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3162407)) (node (node (lf 10537312389) (lf 8265096218100487585864) (lf 10537312389) (lf 10537312389)) (node (lf 34088820228122) (lf 1103489672254357546) (lf 34088820228122) (lf 34088820228122)) (node (lf 123709958095064) (lf 765694407004733462) (lf 123709958095064) (lf 123709958095064)) (lf 94567328481320)) (node (node (lf 121506572181645) (lf 1130491476527284232) (lf 121506572181645) (lf 121506572181645)) (node (lf 125907571876035) (lf 134703731245130) (lf 125907571876035) (lf 125907571876035)) (node (lf 1941733) (lf 972865486348484640) (lf 1941733) (lf 1941733)) (lf 1117002667811340360))) (node (node (node (lf 2483101701) (lf 85769021210652) (lf 2483101701) (lf 2483101701)) (node (lf 10847144907794660253702) (lf 1130534358286712852) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 5369266188) (lf 666609716033650700) (lf 5369266188) (lf 5369266188)) (node (lf 3162371) (lf 12348883024) (lf 3162371) (lf 3162371))) (node (node (lf 647215) (lf 94565114232876) (lf 647215) (lf 647215)) (node (lf 35737416605713) (lf 1130514567882424352) (lf 35737416605713) (lf 35737416605713)) (node (lf 66526426865737) (lf 738671705165348884) (lf 66526426865737) (lf 66526426865737)) (lf 3244351)) (node (node (lf 12416376981) (lf 9150611991234194735176) (lf 12416376981) (lf 12416376981)) (node (lf 1564735) (lf 138000521101360) (lf 1564735) (lf 1564735)) (node (lf 57731139018789) (lf 765699900402040858) (lf 57731139018789) (lf 57731139018789)) (lf 136348770959400)) (node (node (lf 14966595743) (lf 134699301863432) (lf 14966595743) (lf 14966595743)) (node (lf 56630687899719) (lf 5903588682303826657288) (lf 56630687899719) (lf 56630687899719)) (node (lf 1933488) (lf 122058140057636) (lf 1933488) (lf 1933488)) (lf 119852807929867))) (node (node (node (lf 7231862348606289805445) (lf 1008908577555300392) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 58827831877675) (lf 1130512368188047382) (lf 58827831877675) (lf 58827831877675)) (node (lf 6510223433) (lf 76971182866444) (lf 6510223433) (lf 6510223433)) (node (lf 3178765) (lf 909835983359918150) (lf 3178765) (lf 3178765))) (node (node (lf 5435957261) (lf 9150539925943575281722) (lf 5435957261) (lf 5435957261)) (node (lf 12550824099) (lf 1103486373316771876) (lf 12550824099) (lf 12550824099)) (node (lf 6107512858) (lf 7231844334202947633172) (lf 6107512858) (lf 6107512858)) (lf 3178841)) (node (node (lf 14564139169) (lf 1117009263874359380) (lf 14564139169) (lf 14564139169)) (node (lf 106115691389089) (lf 16845832296) (lf 106115691389089) (lf 106115691389089)) (node (lf 61029808136231) (lf 909820588183601178) (lf 61029808136231) (lf 61029808136231)) (lf 954865384912748602)) (node (node (lf 10805813393) (lf 1103469879031496716) (lf 10805813393) (lf 10805813393)) (node (lf 57729259987013) (lf 6272631650169745866760) (lf 57729259987013) (lf 57729259987013)) (node (lf 2023603) (lf 1071957877524906022) (lf 2023603) (lf 2023603)) (lf 1117012562409111563))) (node (node (node (lf 9740205152083120300038) (lf 1117002666804314152) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 26391299309604) (lf 134701583253530) (lf 26391299309604) (lf 26391299309604)) (node (lf 981901281160872082) (lf 828752500785184780) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 3211543) (lf 118754235842640) (lf 3211543) (lf 3211543))) (node (node (lf 1812111379) (lf 8265096213702441074752) (lf 1812111379) (lf 1812111379)) (node (lf 12013854871) (lf 1130496976098770982) (lf 12013854871) (lf 12013854871)) (node (lf 123710025195679) (lf 972858889278717972) (lf 123710025195679) (lf 123710025195679)) (lf 837755301926486044)) (node (node (lf 85232590957989897477251082) (lf 9150621008329054142554) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 14161584323) (lf 138003609059396) (lf 14161584323) (lf 14161584323)) (node (lf 66527500755017) (lf 828753601639006240) (lf 66527500755017) (lf 66527500755017)) (lf 981890277923356683)) (node (node (lf 11208532131) (lf 137998105182220) (lf 11208532131) (lf 11208532131)) (node (lf 57729796874249) (lf 101164197216264) (lf 57729796874249) (lf 57729796874249)) (node (lf 974935) (lf 999910179359768618) (lf 974935) (lf 974935)) (lf 126453166194790))))) (node (node (node (node (node (lf 155653) (lf 136348770959466) (lf 155653) (lf 155653)) (node (lf 12013854883) (lf 134699570495500) (lf 12013854883) (lf 12013854883)) (node (lf 110514274869385) (lf 882780299124572168) (lf 110514274869385) (lf 110514274869385)) (node (lf 2039929) (lf 101166881767472) (lf 2039929) (lf 2039929))) (node (node (lf 1138699) (lf 1117009263874179112) (lf 1138699) (lf 1138699)) (node (lf 97318390292621) (lf 134702925594650) (lf 97318390292621) (lf 97318390292621)) (node (lf 396363501956268052) (lf 828755799320117260) (lf 396363501956268052) (lf 396363501956268052)) (lf 3162395)) (node (node (lf 12013723795) (lf 105560230510656) (lf 12013723795) (lf 12013723795)) (node (lf 1107986675349635222) (lf 1130512369261789222) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 123160269275294) (lf 720658405899059222) (lf 123160269275294) (lf 123160269275294)) (lf 85771235803164)) (node (node (lf 15944730714125) (lf 1117015860944126048) (lf 15944730714125) (lf 15944730714125)) (node (lf 14161633475) (lf 1103500669249847366) (lf 14161633475) (lf 14161633475)) (node (lf 57731139051561) (lf 792721502327144480) (lf 57731139051561) (lf 57731139051561)) (lf 1116998268757737483))) (node (node (node (lf 1335431) (lf 864776897476165660) (lf 1335431) (lf 1335431)) (node (lf 125905692565637) (lf 1103486372243030036) (lf 125905692565637) (lf 125905692565637)) (node (lf 113263322349706) (lf 666609712409772044) (lf 113263322349706) (lf 113263322349706)) (node (lf 2007261) (lf 909835988728627270) (lf 2007261) (lf 2007261))) (node (node (lf 774698310208405636) (lf 136347495776296) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 3288719399) (lf 1103473178908606496) (lf 3288719399) (lf 3288719399)) (node (lf 531473140380483606) (lf 909804097522712588) (lf 531473140380483606) (lf 531473140380483606)) (lf 3162411)) (node (node (lf 1237015) (lf 1026930672914841672) (lf 1237015) (lf 1237015)) (node (lf 1126004373065261234) (lf 138000118448170) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 1859683) (lf 855766397941694486) (lf 1859683) (lf 1859683)) (lf 116557561364520)) (node (node (lf 990895282651824268) (lf 1103475376321282056) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 125908377182341) (lf 16846143568) (lf 125908377182341) (lf 125908377182341)) (node (lf 61030076833871) (lf 828753601907441700) (lf 61030076833871) (lf 61030076833871)) (lf 981901273039798283))) (node (node (node (lf 4630814725) (lf 8486529180390187106332) (lf 4630814725) (lf 4630814725)) (node (lf 22542605918217) (lf 1103472078725873686) (lf 22542605918217) (lf 22542605918217)) (node (lf 5302214727) (lf 675616915288408076) (lf 5302214727) (lf 5302214727)) (node (lf 3260675) (lf 130854232637544) (lf 3260675) (lf 3260675))) (node (node (lf 1695889) (lf 8486529189186280128556) (lf 1695889) (lf 1695889)) (node (lf 12953460909) (lf 138003608764448) (lf 12953460909) (lf 12953460909)) (node (lf 14564368585) (lf 891794094777647124) (lf 14564368585) (lf 14564368585)) (lf 3211591)) (node (node (lf 12416376969) (lf 1026937269984608340) (lf 12416376969) (lf 12416376969)) (node (lf 11732417495893935505438) (lf 138001461477438) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 125909316706469) (lf 87966299193370) (lf 125909316706469) (lf 125909316706469)) (lf 981879286095626284)) (node (node (lf 1318945) (lf 138003608567816) (lf 1318945) (lf 1318945)) (node (lf 127007083520195) (lf 7305577260705321746440) (lf 127007083520195) (lf 127007083520195)) (node (lf 811059) (lf 999917875538624548) (lf 811059) (lf 811059)) (lf 125353654517846))) (node (node (node (lf 581639) (lf 900825483422728232) (lf 581639) (lf 581639)) (node (lf 102815948431523) (lf 134705073799190) (lf 102815948431523) (lf 102815948431523)) (node (lf 6107603027) (lf 6125039685380314759180) (lf 6107603027) (lf 6107603027)) (node (lf 3162383) (lf 999917877820325958) (lf 3162383) (lf 3162383))) (node (node (lf 5436088337) (lf 8412724206189379584058) (lf 5436088337) (lf 5436088337)) (node (lf 294932) (lf 1103492970386636836) (lf 294932) (lf 294932)) (node (lf 1126021967399051466) (lf 8781370836397368541204) (lf 1126021967399051466) (lf 1126021967399051466)) (lf 3228009)) (node (node (lf 972878684649324680) (lf 123152416637014) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 869299194305118384) (lf 1103500668712976446) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 135805726941351) (lf 12348686362) (lf 135805726941351) (lf 135805726941351)) (lf 1026922978950807610)) (node (node (lf 123708011454621) (lf 1130496974353940492) (lf 123708011454621) (lf 123708011454621)) (node (lf 57730333745223) (lf 7453223270889304653832) (lf 57730333745223) (lf 57730333745223)) (node (lf 1859763) (lf 8781559997477323096102) (lf 1859763) (lf 1859763)) (lf 1117015861950873696)))) (node (node (node (node (lf 286731) (lf 85767678656540) (lf 286731) (lf 286731)) (node (lf 8338730055520019054755) (lf 1130485979774369812) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 972888033719779464) (lf 891787498379329544) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 8121024600) (lf 909823887121399856) (lf 8121024600) (lf 8121024600))) (node (node (lf 614411) (lf 7114244136) (lf 614411) (lf 614411)) (node (lf 97318390243469) (lf 134703730999322) (lf 97318390243469) (lf 97318390243469)) (node (lf 117112149942421) (lf 7453277316283856453644) (lf 117112149942421) (lf 117112149942421)) (lf 3293467)) (node (node (lf 1946329107) (lf 9150593972437638709312) (lf 1946329107) (lf 1946329107)) (node (lf 16711688377) (lf 134705073930278) (lf 16711688377) (lf 16711688377)) (node (lf 6510280784) (lf 7010483406417541988374) (lf 6510280784) (lf 6510280784)) (lf 1035913683047514123)) (node (node (lf 15944663597068) (lf 1103458883646619656) (lf 15944663597068) (lf 15944663597068)) (node (lf 6778560579) (lf 138001997692998) (lf 6778560579) (lf 6778560579)) (node (lf 13282196222757367775272) (lf 855771895499833376) (lf 13282196222757367775272) (lf 13282196222757367775272)) (lf 981894675969933323))) (node (node (node (lf 1597579) (lf 8265096193911231774748) (lf 1597579) (lf 1597579)) (node (lf 125355399856260) (lf 1103492969312894996) (lf 125355399856260) (lf 125355399856260)) (node (lf 5436432453) (lf 6272559594774731063308) (lf 5436432453) (lf 5436432453)) (node (lf 1810621) (lf 108864000032838) (lf 1810621) (lf 1810621))) (node (node (lf 139271) (lf 9150485875051465343020) (lf 139271) (lf 139271)) (node (lf 4228243499) (lf 138001058627616) (lf 4228243499) (lf 4228243499)) (node (lf 48934106603593) (lf 999917873928011788) (lf 48934106603593) (lf 48934106603593)) (lf 3309867)) (node (node (lf 1252047977422446598) (lf 981894677043822664) (lf 1252047977422446598) (lf 1252047977422446598)) (node (lf 12953559227) (lf 134701583761450) (lf 12953559227) (lf 12953559227)) (node (lf 7181492323) (lf 909809595080851478) (lf 7181492323) (lf 7181492323)) (lf 119856096297000)) (node (node (lf 2214846487) (lf 1103486371437723656) (lf 2214846487) (lf 2214846487)) (node (lf 8412670170696942895236) (lf 134705074339928) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16040911055) (lf 7453250307880231714852) (lf 16040911055) (lf 16040911055)) (lf 1026937272601968724))) (node (node (node (lf 13221568645) (lf 9150620974244193681436) (lf 13221568645) (lf 13221568645)) (node (lf 57727112241161) (lf 1103475377260806166) (lf 57727112241161) (lf 57727112241161)) (node (lf 14966972619) (lf 765688905285713932) (lf 14966972619) (lf 14966972619)) (node (lf 3350935) (lf 122058542219326) (lf 3350935) (lf 3350935))) (node (node (lf 1695879) (lf 1116987273641803820) (lf 1695879) (lf 1695879)) (node (lf 1466419) (lf 1103473179177041956) (lf 1466419) (lf 1466419)) (node (lf 16711950553) (lf 81370839990292) (lf 16711950553) (lf 16711950553)) (lf 3342663)) (node (node (lf 12416458901) (lf 8412724220483030745172) (lf 12416458901) (lf 12416458901)) (node (lf 105565935583390) (lf 134703731900490) (lf 105565935583390) (lf 105565935583390)) (node (lf 1099004218327990436) (lf 909817289648668698) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 1035922479140667399)) (node (node (lf 10625612834976808796176) (lf 1130534357481406472) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 8486430125394151096454) (lf 675614716265152520) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 2056437) (lf 882806693175001126) (lf 2056437) (lf 2056437)) (lf 136348502523990))) (node (node (node (lf 1630343) (lf 1116998268757737512) (lf 1630343) (lf 1630343)) (node (lf 837764100167843978) (lf 1130534358420930582) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 5839151171) (lf 7231844329804901122060) (lf 5839151171) (lf 5839151171)) (node (lf 3293455) (lf 122059347329098) (lf 3293455) (lf 3293455))) (node (node (lf 11879456909) (lf 9150620990736868098106) (lf 11879456909) (lf 11879456909)) (node (lf 12819308711) (lf 1103500666968145956) (lf 12819308711) (lf 12819308711)) (node (lf 14832853205) (lf 972878684514615316) (lf 14832853205) (lf 14832853205)) (lf 3252619)) (node (node (lf 50029725442067) (lf 1117018059967332438) (lf 50029725442067) (lf 50029725442067)) (node (lf 869298094524989600) (lf 138001460822078) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 1108016365720846502) (lf 108857020432410) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 1116994971229945914)) (node (node (lf 8265006124671624773776) (lf 1130507969470382092) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 57729796874309) (lf 7305658325498614562824) (lf 57729796874309) (lf 57729796874309)) (node (lf 2007269) (lf 1071978768245833766) (lf 2007269) (lf 2007269)) (lf 1035953267949748324)))) (node (node (node (node (lf 548899) (lf 8412490002516081475612) (lf 548899) (lf 548899)) (node (lf 3020234789) (lf 1130491477332590612) (lf 3020234789) (lf 3020234789)) (node (lf 118760746287240) (lf 999910177078067208) (lf 118760746287240) (lf 118760746287240)) (node (lf 1121531563521802424) (lf 96764003221552) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 1155085) (lf 1117012562409111592) (lf 1155085) (lf 1155085)) (node (lf 130303739076749) (lf 134704670638106) (lf 130303739076749) (lf 130303739076749)) (node (lf 9003002018649834406084) (lf 972878683977744396) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3277089)) (node (node (lf 10537312403) (lf 9150620994035402981440) (lf 10537312403) (lf 10537312403)) (node (lf 34638576050203) (lf 134702523826218) (lf 34638576050203) (lf 34638576050203)) (node (lf 123710025212065) (lf 828753600967917590) (lf 123710025212065) (lf 123710025212065)) (lf 1116978477548142603)) (node (node (lf 103914654638221) (lf 134699301421064) (lf 103914654638221) (lf 103914654638221)) (node (lf 6778691653) (lf 1103500669518282826) (lf 6778691653) (lf 6778691653)) (node (lf 60480320978986) (lf 891800694129475616) (lf 60480320978986) (lf 60480320978986)) (lf 1026930672914726923))) (node (node (node (lf 7158066364012550996100) (lf 9150539909450900865052) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10846892702916925472774) (lf 134705073782804) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 5369315396) (lf 7231790286609372577804) (lf 5369315396) (lf 5369315396)) (node (lf 7919747134) (lf 111063023288394) (lf 7919747134) (lf 7919747134))) (node (node (lf 647179) (lf 9150539918246993887276) (lf 647179) (lf 647179)) (node (lf 7449600047) (lf 1103490771094913056) (lf 7449600047) (lf 7449600047)) (node (lf 66526426882121) (lf 5903633724897170210836) (lf 66526426882121) (lf 66526426882121)) (lf 3260721)) (node (node (lf 1302679) (lf 1008916274808094792) (lf 1302679) (lf 1302679)) (node (lf 12953559197) (lf 1130507971886301232) (lf 12953559197) (lf 12953559197)) (node (lf 15504007363) (lf 122055857864726) (lf 15504007363) (lf 15504007363)) (lf 126452897726504)) (node (node (lf 4228112407) (lf 1130512367248523272) (lf 4228112407) (lf 4228112407)) (node (lf 47833655337027) (lf 138004683014254) (lf 47833655337027) (lf 47833655337027)) (node (lf 15973843120) (lf 882806693040783396) (lf 15973843120) (lf 15973843120)) (lf 1117009264881107028))) (node (node (node (lf 11074183301) (lf 1026915279751708712) (lf 11074183301) (lf 11074183301)) (node (lf 57727649128457) (lf 1130507970141470742) (lf 57727649128457) (lf 57727649128457)) (node (lf 16040845519) (lf 882782497342177292) (lf 16040845519) (lf 16040845519)) (node (lf 3260681) (lf 972885277557784644) (lf 3260681) (lf 3260681))) (node (node (lf 1140957193) (lf 8412616119798322495546) (lf 1140957193) (lf 1140957193)) (node (lf 1532083) (lf 1130500274499485732) (lf 1532083) (lf 1532083)) (node (lf 50033349713947) (lf 6272613642368306118676) (lf 50033349713947) (lf 50033349713947)) (lf 3244369)) (node (node (lf 14564139157) (lf 1026937270387376212) (lf 14564139157) (lf 14564139157)) (node (lf 4362584096) (lf 16443490488) (lf 4362584096) (lf 4362584096)) (node (lf 61029942616135) (lf 101166478606362) (lf 61029942616135) (lf 61029942616135)) (lf 1116987274916986924)) (node (node (lf 123705863954589) (lf 1130485979237498892) (lf 123705863954589) (lf 123705863954589)) (node (lf 1646665) (lf 738665108095582216) (lf 1646665) (lf 1646665)) (node (lf 2056439) (lf 972878685722574886) (lf 2056439) (lf 2056439)) (lf 1035947767908483083))) (node (node (node (lf 9740205138888510980100) (lf 1008916274136809512) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 26941055131661) (lf 137999715434522) (lf 26941055131661) (lf 26941055131661)) (node (lf 14295916691) (lf 7969714092754625363980) (lf 14295916691) (lf 14295916691)) (node (lf 3227925) (lf 122059347525706) (lf 3227925) (lf 3227925))) (node (node (lf 792721505079361672) (lf 8412616123096857378880) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 16577405079) (lf 137999715991588) (lf 16577405079) (lf 16577405079)) (node (lf 14832803997) (lf 891794097059708948) (lf 14832803997) (lf 14832803997)) (lf 136348502523915)) (node (node (lf 50031738707987) (lf 9150593986731289870426) (lf 50031738707987) (lf 50031738707987)) (node (lf 5033746499) (lf 1103492972534120516) (lf 5033746499) (lf 5033746499)) (node (lf 9076870067985174806694) (lf 122060286918682) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 900825487919087680)) (node (node (lf 2886000675) (lf 1103492968776024076) (lf 2886000675) (lf 2886000675)) (node (lf 57729259970569) (lf 7453277314084833198088) (lf 57729259970569) (lf 57729259970569)) (node (lf 8121147495) (lf 101166479114282) (lf 8121147495) (lf 8121147495)) (lf 1117018059967332363)))) (node (node (node (node (lf 1204357) (lf 7822257242551085383708) (lf 1204357) (lf 1204357)) (node (lf 55528357404677) (lf 1130494775867523092) (lf 55528357404677) (lf 55528357404677)) (node (lf 7181393995) (lf 999917873659576328) (lf 7181393995) (lf 7181393995)) (node (lf 2056429) (lf 891820490707484740) (lf 2056429) (lf 2056429))) (node (node (lf 95118293082253) (lf 1035953265466703912) (lf 95118293082253) (lf 95118293082253)) (node (lf 8707709976289488486540) (lf 16845176858) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 9003002018649834291348) (lf 855760901994168332) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3211559)) (node (node (lf 14295474325) (lf 8412670170690432434248) (lf 14295474325) (lf 14295474325)) (node (lf 32438948806682) (lf 1130511270018580522) (lf 32438948806682) (lf 32438948806682)) (node (lf 1013431976714764448) (lf 792716003158392854) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 102258474024971)) (node (node (lf 846764701413179532) (lf 1103472077786349576) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 125908377182403) (lf 138002266128458) (lf 125908377182403) (lf 125908377182403)) (node (lf 1941677) (lf 87967910199328) (lf 1941677) (lf 1941677)) (lf 1117002668079775816))) (node (node (node (lf 4630585349) (lf 1116978477548617756) (lf 4630585349) (lf 4630585349)) (node (lf 10847144907794593103878) (lf 134700240945174) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1695823) (lf 7969660049559096819724) (lf 1695823) (lf 1695823)) (node (lf 3187075) (lf 122060287705176) (lf 3187075) (lf 3187075))) (node (node (lf 81605370723245044590002182) (lf 1116987273641639980) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 91880723694654925561987088) (lf 134700912476192) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 66526963769417) (lf 747678904554307604) (lf 66526963769417) (lf 66526963769417)) (lf 3277119)) (node (node (lf 14563860629) (lf 9150620998433449492552) (lf 14563860629) (lf 14563860629)) (node (lf 4362592315) (lf 138003608895536) (lf 4362592315) (lf 4362592315)) (node (lf 57181383442500) (lf 101165807435802) (lf 57181383442500) (lf 57181383442500)) (lf 837764092583575563)) (node (node (lf 12819095703) (lf 137997836746760) (lf 12819095703) (lf 12819095703)) (node (lf 56630687948871) (lf 630578721601978376) (lf 56630687948871) (lf 56630687948871)) (node (lf 974947) (lf 101166076461092) (lf 974947) (lf 974947)) (lf 119856096297046))) (node (node (node (lf 1105927) (lf 1026922976333217832) (lf 1105927) (lf 1105927)) (node (lf 90067113590792198824411146) (lf 1130514567211335702) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 6510223377) (lf 972854491231764492) (lf 6510223377) (lf 6510223377)) (node (lf 3195149) (lf 8781560015069509140550) (lf 3195149) (lf 3195149))) (node (node (lf 2214731785) (lf 1116994970223034426) (lf 2214731785) (lf 2214731785)) (node (lf 12550824083) (lf 1130507971080994852) (lf 12550824083) (lf 12550824083)) (node (lf 50033282596890) (lf 7305631310497920057364) (lf 50033282596890) (lf 50033282596890)) (lf 3227993)) (node (node (lf 14564139145) (lf 1026940568519524438) (lf 14564139145) (lf 14564139145)) (node (lf 106115691323553) (lf 1130511271360757822) (lf 106115691323553) (lf 106115691323553)) (node (lf 131407143526599) (lf 93463857414170) (lf 131407143526599) (lf 131407143526599)) (lf 102263910219834)) (node (node (lf 12953329821) (lf 1130491476795719692) (lf 12953329821) (lf 12953329821)) (node (lf 40136939708425) (lf 6493992579054663139336) (lf 40136939708425) (lf 40136939708425)) (node (lf 2056419) (lf 7453376409769309945894) (lf 2056419) (lf 2056419)) (lf 1117012563684425818))) (node (node (node (lf 9731907717) (lf 116554004594728) (lf 9731907717) (lf 9731907717)) (node (lf 26391299309580) (lf 138000118136858) (lf 26391299309580) (lf 26391299309580)) (node (lf 1744981) (lf 7453223273088327909388) (lf 1744981) (lf 1744981)) (node (lf 3227927) (lf 14899019856) (lf 3227927) (lf 3227927))) (node (node (lf 1812127763) (lf 8412670166292385923136) (lf 1812127763) (lf 1812127763)) (node (lf 12819161239) (lf 1130500274633703462) (lf 12819161239) (lf 12819161239)) (node (lf 123160269373646) (lf 81370840432660) (lf 123160269373646) (lf 123160269373646)) (lf 864776899690758172)) (node (node (lf 85232590957989897410068490) (lf 1117012562409242714) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 15235326147) (lf 134703328591940) (lf 15235326147) (lf 15235326147)) (node (lf 66527500754985) (lf 7305658338692754096160) (lf 66527500754985) (lf 66527500754985)) (lf 1026926277485690944)) (node (node (lf 11476967587) (lf 1103500665357533196) (lf 11476967587) (lf 11476967587)) (node (lf 57730333745161) (lf 972878683709308936) (lf 57730333745161) (lf 57730333745161)) (node (lf 7986798679) (lf 909820590197129258) (lf 7986798679) (lf 7986798679)) (lf 1117019160485757030))))) (node (node (node (node (node (lf 286725) (lf 774704900767809564) (lf 286725) (lf 286725)) (node (lf 15235080355) (lf 137998105378828) (lf 15235080355) (lf 15235080355)) (node (lf 119310502125705) (lf 7969876220142187741192) (lf 119310502125705) (lf 119310502125705)) (node (lf 66528373178456) (lf 855780691592855600) (lf 66528373178456) (lf 66528373178456))) (node (node (lf 106507) (lf 123151745466408) (lf 106507) (lf 106507)) (node (lf 103915460059301) (lf 138001460477978) (lf 103915460059301) (lf 103915460059301)) (node (lf 46734747664404) (lf 7453250294686092181516) (lf 46734747664404) (lf 46734747664404)) (lf 3195163)) (node (node (lf 14161207443) (lf 1116998268757917760) (lf 14161207443) (lf 14161207443)) (node (lf 1107989974287171734) (lf 1130514568285077542) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 122610177917086) (lf 855766396733440022) (lf 122610177917086) (lf 122610177917086)) (lf 981870490002604060)) (node (node (lf 18143888187405) (lf 9150621013826612281444) (lf 18143888187405) (lf 18143888187405)) (node (lf 15235375299) (lf 134705074192454) (lf 15235375299) (lf 15235375299)) (node (lf 66527500509225) (lf 882806692772347936) (lf 66527500509225) (lf 66527500509225)) (lf 1116998270033264704))) (node (node (node (lf 1597575) (lf 9150449837458353291292) (lf 1597575) (lf 1597575)) (node (lf 94569074278532) (lf 1103489670777962516) (lf 94569074278532) (lf 94569074278532)) (node (lf 119860593516682) (lf 5903624713299868942348) (lf 119860593516682) (lf 119860593516682)) (node (lf 2007229) (lf 108863999836230) (lf 2007229) (lf 2007229))) (node (node (lf 774704907479523466) (lf 9150422824656682041388) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 4228259887) (lf 1103475377931894816) (lf 4228259887) (lf 4228259887)) (node (lf 531472590289027094) (lf 972854491232206860) (lf 531472590289027094) (lf 531472590289027094)) (lf 3195179)) (node (node (lf 1252017190627065862) (lf 109958277021768) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 1126004373065261226) (lf 1103500667370799146) (lf 1126004373065261226) (lf 1126004373065261226)) (node (lf 6913040483) (lf 891795194960723990) (lf 6913040483) (lf 6913040483)) (lf 9060401192)) (node (node (lf 8117414157133615890572) (lf 1130496974085505032) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1026937276696404162) (lf 16442523728) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 7449960527) (lf 747687703466000420) (lf 7449960527) (lf 7449960527)) (lf 981901276328181844))) (node (node (node (lf 9463472261) (lf 1026906484061798428) (lf 9463472261) (lf 9463472261)) (node (lf 57727112241189) (lf 1130493676490096662) (lf 57727112241189) (lf 57727112241189)) (node (lf 7449731147) (lf 675616916899020812) (lf 7449731147) (lf 7449731147)) (node (lf 3285391) (lf 891817185193279550) (lf 3285391) (lf 3285391))) (node (node (lf 1302667) (lf 1026915280154820652) (lf 1302667) (lf 1302667)) (node (lf 11879686289) (lf 134700912672800) (lf 11879686289) (lf 11879686289)) (node (lf 16711885013) (lf 909808493555564564) (lf 16711885013) (lf 16711885013)) (lf 3227975)) (node (node (lf 14563860617) (lf 116555346788436) (lf 14563860617) (lf 14563860617)) (node (lf 12953575611) (lf 134703329247300) (lf 12953575611) (lf 12953575611)) (node (lf 130307497435301) (lf 972865486348091418) (lf 130307497435301) (lf 130307497435301)) (lf 1008900883859898412)) (node (node (lf 53328528777233) (lf 134699302060040) (lf 53328528777233) (lf 53328528777233)) (node (lf 127007486189767) (lf 666607517010395144) (lf 127007486189767) (lf 127007486189767)) (node (lf 679987) (lf 828755801064947750) (lf 679987) (lf 679987)) (lf 126452897726550))) (node (node (node (lf 1122439) (lf 1026926274868150312) (lf 1122439) (lf 1122439)) (node (lf 837764100167843978) (lf 138003608682518) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 5704933443) (lf 6272613637970259607564) (lf 5704933443) (lf 5704933443)) (node (lf 3211535) (lf 972886378143219782) (lf 3211535) (lf 3211535))) (node (node (lf 5436219409) (lf 9150593969139103825978) (lf 5436219409) (lf 5436219409)) (node (lf 12819308723) (lf 1130514568150859812) (lf 12819308723) (lf 12819308723)) (node (lf 1126020867820241098) (lf 828753600833699860) (lf 1126020867820241098) (lf 1126020867820241098)) (lf 3309929)) (node (node (lf 972878685320429704) (lf 1117015860944044118) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 869299194305118368) (lf 1130522266477199422) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 131407143297191) (lf 118759604551706) (lf 131407143297191) (lf 131407143297191)) (lf 1035930175722176523)) (node (node (lf 12953329809) (lf 1130500272888872972) (lf 12953329809) (lf 12953329809)) (node (lf 48933166964745) (lf 738665111048454152) (lf 48933166964745) (lf 48933166964745)) (node (lf 1728691) (lf 91266445082662) (lf 1728691) (lf 1728691)) (lf 1117015860944044043)))) (node (node (node (node (lf 548875) (lf 1026906483658653724) (lf 548875) (lf 548875)) (node (lf 1351717) (lf 134700106727444) (lf 1351717) (lf 1351717)) (node (lf 110514207752328) (lf 7969885227341442498568) (lf 110514207752328) (lf 110514207752328)) (node (lf 136905708437720) (lf 909823888732012592) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 1155211) (lf 136347495612456) (lf 1155211) (lf 1155211)) (node (lf 130304007577765) (lf 138002265882650) (lf 130304007577765) (lf 130304007577765)) (node (lf 121510599237829) (lf 882806691430170636) (lf 121510599237829) (lf 121510599237829)) (lf 3178785)) (node (node (lf 5704425491) (lf 8486529200181396406336) (lf 5704425491) (lf 5704425491)) (node (lf 2039993) (lf 138003608813606) (lf 2039993) (lf 2039993)) (node (lf 6510280736) (lf 7305631311597431685142) (lf 6510280736) (lf 6510280736)) (lf 1035913685531148316)) (node (node (lf 17594132365324) (lf 1130480481410842632) (lf 17594132365324) (lf 17594132365324)) (node (lf 5704851525) (lf 1130534361642156102) (lf 5704851525) (lf 5704851525)) (node (lf 61030076801099) (lf 7305793446681575456800) (lf 61030076801099) (lf 61030076801099)) (lf 981894679258415176))) (node (node (node (lf 1335443) (lf 8412670146501176623132) (lf 1335443) (lf 1335443)) (node (lf 1026915284114751620) (lf 1130514567077117972) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 5436432397) (lf 6493920523659648335884) (lf 5436432397) (lf 5436432397)) (node (lf 1126034063100707004) (lf 1071965575314260038) (lf 1126034063100707004) (lf 1126034063100707004))) (node (node (lf 253969) (lf 8412670155297269645356) (lf 253969) (lf 253969)) (node (lf 7449468971) (lf 1103486373048336416) (lf 7449468971) (lf 7449468971)) (node (lf 66526426882133) (lf 972854492306014220) (lf 66526426882133) (lf 66526426882133)) (lf 3326251)) (node (node (lf 10256777031044682629126) (lf 9150566955237920948296) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 12685107373) (lf 138000118644778) (lf 12685107373) (lf 12685107373)) (node (lf 15504023779) (lf 972859988790345750) (lf 15504023779) (lf 15504023779)) (lf 123154362794024)) (node (node (lf 4228128799) (lf 1130507969201946632) (lf 4228128799) (lf 4228128799)) (node (lf 1026937276495052932) (lf 134704670769240) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16040902862) (lf 999892586770808868) (lf 16040902862) (lf 16040902862)) (lf 1035944469373550603))) (node (node (node (lf 10000375941) (lf 1116978477548781596) (lf 10000375941) (lf 10000375941)) (node (lf 26940786647049) (lf 1130496975025029142) (lf 26940786647049) (lf 26940786647049)) (node (lf 16040714443) (lf 792710503452590092) (lf 16040714443) (lf 16040714443)) (node (lf 3178761) (lf 891820483728162884) (lf 3178761) (lf 3178761))) (node (node (lf 1695903) (lf 9150449853951027707962) (lf 1695903) (lf 1695903)) (node (lf 483379) (lf 1130494776941264932) (lf 483379) (lf 483379)) (node (lf 16711885001) (lf 1071938082556821524) (lf 16711885001) (lf 16711885001)) (lf 3195211)) (node (node (lf 14563942549) (lf 1008922871877861460) (lf 14563942549) (lf 14563942549)) (node (lf 1581121) (lf 16443179088) (lf 1581121) (lf 1581121)) (node (lf 9003074083391570215076) (lf 101166210138138) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 1035922481624170540)) (node (node (lf 10625756950164884652048) (lf 1103463281961631756) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 1035937878814244998) (lf 999881589775319048) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 2007267) (lf 891813892429758502) (lf 2007267) (lf 2007267)) (lf 136348770959446))) (node (node (node (lf 1122313) (lf 954873077803057192) (lf 1122313) (lf 1122313)) (node (lf 102266058326154) (lf 134700912082970) (lf 102266058326154) (lf 102266058326154)) (node (lf 5839151123) (lf 7305631306099873546252) (lf 5839151123) (lf 5839151123)) (node (lf 3326223) (lf 111057654382666) (lf 3326223) (lf 3326223))) (node (node (lf 10805715081) (lf 1116994970223198266) (lf 10805715081) (lf 10805715081)) (node (lf 12819308695) (lf 134705073913892) (lf 12819308695) (lf 12819308695)) (node (lf 14832853149) (lf 7969876226739257507860) (lf 14832853149) (lf 14832853149)) (lf 3187075)) (node (node (lf 50031738724379) (lf 1117019159478976598) (lf 50031738724379) (lf 50031738724379)) (node (lf 1597507) (lf 1130534361105285182) (lf 1597507) (lf 1597507)) (node (lf 1071983720075411622) (lf 108858631045146) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 1116994970222805003)) (node (node (lf 1335331) (lf 1103489670241091596) (lf 1335331) (lf 1335331)) (node (lf 44535120437257) (lf 747672310303211528) (lf 44535120437257) (lf 44535120437257)) (node (lf 2007253) (lf 828759099868315690) (lf 2007253) (lf 2007253)) (lf 125351439925259)))) (node (node (node (node (lf 77978150488493595035746308) (lf 8486276978811053899804) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 55528357437477) (lf 1103472078591655956) (lf 55528357437477) (lf 55528357437477)) (node (lf 1663051) (lf 972852292208951304) (lf 1663051) (lf 1663051)) (node (lf 136905573990584) (lf 1071953475720052784) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 1946263557) (lf 1026943867054456872) (lf 1946263557) (lf 1946263557)) (node (lf 6936768500368374268044) (lf 138003205521434) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 9003002018649834406036) (lf 122058139861004) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3195173)) (node (node (lf 14295408787) (lf 1116998268758081600) (lf 14295408787) (lf 14295408787)) (node (lf 34088820293674) (lf 138001058709546) (lf 34088820293674) (lf 34088820293674)) (node (lf 123710025179297) (lf 999890386807996438) (lf 123710025179297) (lf 123710025179297)) (lf 1116978478823964700)) (node (node (lf 121506840682637) (lf 137997836304392) (lf 121506840682637) (lf 121506840682637)) (node (lf 6778560517) (lf 1130522267282505802) (lf 6778560517) (lf 6778560517)) (node (lf 60480320782378) (lf 909815091028377632) (lf 60480320782378) (lf 60480320782378)) (lf 1035937874518523976))) (node (node (node (lf 872488965) (lf 1008892084881113116) (lf 872488965) (lf 872488965)) (node (lf 88859811084653856798556166) (lf 138003608666132) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5369315340) (lf 7305577262904345001996) (lf 5369315340) (lf 5369315340)) (node (lf 966718) (lf 118759604551760) (lf 966718) (lf 966718))) (node (node (lf 385055) (lf 981879282807259180) (lf 385055) (lf 385055)) (node (lf 1450033) (lf 1130512368859136032) (lf 1450033) (lf 1450033)) (node (lf 53332287332425) (lf 675621313334919188) (lf 53332287332425) (lf 53332287332425)) (lf 3309873)) (node (node (lf 10805764245) (lf 9150593976835685220424) (lf 10805764245) (lf 10805764245)) (node (lf 12684992669) (lf 1130512369932877872) (lf 12684992669) (lf 12684992669)) (node (lf 15504007331) (lf 738678302235164698) (lf 15504007331) (lf 15504007331)) (lf 126453166161960)) (node (node (lf 10805829783) (lf 1103492968507588616) (lf 10805829783) (lf 10805829783)) (node (lf 56629748359235) (lf 5460866824533992112136) (lf 56629748359235) (lf 56629748359235)) (node (lf 15973843120) (lf 891813892295540772) (lf 15973843120) (lf 15973843120)) (lf 1117009263874179083))) (node (node (node (lf 13221666949) (lf 1116987273641295912) (lf 13221666949) (lf 13221666949)) (node (lf 216195324652584968) (lf 1103489670912180246) (lf 216195324652584968) (lf 216195324652584968)) (node (lf 1071978770998051014) (lf 891789696731136012) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 3293449) (lf 107759119499332) (lf 3293449) (lf 3293449))) (node (node (lf 2214731789) (lf 900822187169611834) (lf 2214731789) (lf 2214731789)) (node (lf 1466531) (lf 134702523777060) (lf 1466531) (lf 1466531)) (node (lf 6107578442) (lf 828750302298767380) (lf 6107578442) (lf 6107578442)) (lf 3293521)) (node (node (lf 12416458889) (lf 9150611997831264501844) (lf 12416458889) (lf 12416458889)) (node (lf 4362469408) (lf 16846143672) (lf 4362469408) (lf 4362469408)) (node (lf 61029942616103) (lf 882798990016725018) (lf 61029942616103) (lf 61029942616103)) (lf 864793387331960843)) (node (node (lf 12953329823) (lf 134699569856524) (lf 12953329823) (lf 12953329823)) (node (lf 44535120453701) (lf 765686706262458376) (lf 44535120453701) (lf 44535120453701)) (node (lf 2023651) (lf 122058140074022) (lf 2023651) (lf 2023651)) (lf 1035947770391609434))) (node (node (node (lf 79791760605864921497911300) (lf 1026930672914726952) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 24741897609229) (lf 134701314785306) (lf 24741897609229) (lf 24741897609229)) (node (lf 14698569923) (lf 720652913172807692) (lf 14698569923) (lf 14698569923)) (node (lf 3293461) (lf 1071967769371410506) (lf 3293461) (lf 3293461))) (node (node (lf 1204243) (lf 9150485886046581620800) (lf 1204243) (lf 1204243)) (node (lf 12819259559) (lf 1103512761596231716) (lf 12819259559) (lf 12819259559)) (node (lf 1008927827197329564) (lf 909808493958610964) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 85771235426332)) (node (node (lf 85231410240267290920763402) (lf 9150612001129799385178) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 13356277955) (lf 134703328395332) (lf 13356277955) (lf 13356277955)) (node (lf 66527500755045) (lf 118754235842586) (lf 66527500755045) (lf 66527500755045)) (lf 954868683447631936)) (node (node (lf 3422904355) (lf 1130514566540247052) (lf 3422904355) (lf 3422904355)) (node (lf 57730333810761) (lf 882806691161735176) (lf 57730333810761) (lf 57730333810761)) (node (lf 8121147479) (lf 8781505956480817807402) (lf 8121147479) (lf 8121147479)) (lf 1117018061242564708)))) (node (node (node (node (lf 1335429) (lf 837755298369716252) (lf 1335429) (lf 1335429)) (node (lf 6778298373) (lf 1103475377126588436) (lf 6778298373) (lf 6778298373)) (node (lf 58829979607107) (lf 972852293282758664) (lf 58829979607107) (lf 58829979607107)) (node (lf 2056413) (lf 909834889216999492) (lf 2056413) (lf 2056413))) (node (node (lf 95118293049477) (lf 125351439925288) (lf 95118293049477) (lf 95118293049477)) (node (lf 8707709974640019669132) (lf 138004682096666) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 48934106488855) (lf 891789697402585100) (lf 48934106488855) (lf 48934106488855)) (lf 3227943)) (node (node (lf 14295408773) (lf 8486457146985404858440) (lf 14295408773) (lf 14295408773)) (node (lf 105016045559979) (lf 1103490771766001706) (lf 105016045559979) (lf 105016045559979)) (node (lf 123709958095008) (lf 792716004769005590) (lf 123709958095008) (lf 123709958095008)) (lf 102263909990440)) (node (node (lf 990879889489035404) (lf 1130493675550572552) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 125908377215173) (lf 1130534361910591562) (lf 125908377215173) (lf 125908377215173)) (node (lf 15906676909) (lf 972865487422292000) (lf 15906676909) (lf 15906676909)) (lf 116557292945492))) (node (node (node (lf 1409392645) (lf 9150566931048665137180) (lf 1409392645) (lf 1409392645)) (node (lf 15503515811) (lf 137998775828502) (lf 15503515811) (lf 15503515811)) (node (lf 5436465227) (lf 999880490532110348) (lf 5436465227) (lf 5436465227)) (node (lf 3195139) (lf 118759604682840) (lf 3195139) (lf 3195139))) (node (node (lf 1187979) (lf 9150566939844758159404) (lf 1187979) (lf 1187979)) (node (lf 11215841098488869093392) (lf 137999447359520) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 12691792317210438565960) (lf 765693303332225044) (lf 12691792317210438565960) (lf 12691792317210438565960)) (lf 3309887)) (node (node (lf 10805764233) (lf 1117002666804592712) (lf 10805764233) (lf 10805764233)) (node (lf 4362592303) (lf 134701986414640) (lf 4362592303) (lf 4362592303)) (node (lf 57181383442468) (lf 855771894291628058) (lf 57181383442468) (lf 57181383442468)) (lf 864785690750451723)) (node (node (lf 14966579351) (lf 1103500665089097736) (lf 14966579351) (lf 14966579351)) (node (lf 98530627489893313900199942) (lf 666607513386516488) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 974931) (lf 999906880422182948) (lf 974931) (lf 974931)) (lf 123154362794070))) (node (node (node (lf 73735) (lf 1035930175722176552) (lf 73735) (lf 73735)) (node (lf 90068884478223274941366282) (lf 134700241387542) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 12396644407632502259728) (lf 122055186137100) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 3244301) (lf 972886377069412422) (lf 3244301) (lf 3244301))) (node (node (lf 3288473609) (lf 8486484160886587736122) (lf 3288473609) (lf 3288473609)) (node (lf 409636) (lf 1103489671851704356) (lf 409636) (lf 409636)) (node (lf 122610245066955) (lf 7453205263087864905748) (lf 122610245066955) (lf 122610245066955)) (lf 3277145)) (node (node (lf 828750302433935496) (lf 119853881704534) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 106115557171377) (lf 1130512370872401982) (lf 106115557171377) (lf 106115557171377)) (node (lf 131407143526567) (lf 122057199534106) (lf 131407143526567) (lf 131407143526567)) (lf 981886982408585274)) (node (node (lf 15100813469) (lf 1103472078054785036) (lf 15100813469) (lf 15100813469)) (node (lf 48933703852103) (lf 828752500516749320) (lf 48933703852103) (lf 48933703852103)) (node (lf 2056403) (lf 891803991053746214) (lf 2056403) (lf 2056403)) (lf 1035951068658057312))) (node (node (node (lf 13490004101) (lf 1008922871206674472) (lf 13490004101) (lf 13490004101)) (node (lf 24741830492172) (lf 138000520839194) (lf 24741830492172) (lf 24741830492172)) (node (lf 48933972254741) (lf 999889286625263628) (lf 48933972254741) (lf 48933972254741)) (node (lf 3277079) (lf 130856782774352) (lf 3277079) (lf 3277079))) (node (node (lf 10134659219) (lf 8486457142587358347328) (lf 10134659219) (lf 10134659219)) (node (lf 855785096216887446) (lf 134702523793446) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 1008928926708908190) (lf 999917874464882708) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 900805696441352220)) (node (node (lf 1286173) (lf 8486529217773582450784) (lf 1286173) (lf 1286173)) (node (lf 13624729795) (lf 1130514570432561222) (lf 13624729795) (lf 13624729795)) (node (lf 57731273269289) (lf 999890387479085088) (lf 57731273269289) (lf 57731273269289)) (lf 1035933476740448320)) (node (node (lf 12013838499) (lf 1130522263121756172) (lf 12013838499) (lf 12013838499)) (node (lf 3837319128084159971396) (lf 122058139828232) (lf 3837319128084159971396) (lf 3837319128084159971396)) (node (lf 16712130791) (lf 122057199845418) (lf 16712130791) (lf 16712130791)) (lf 1117019159478976523))))))
set_option maxRecDepth 524288 in
private def p27927 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x17c06e81ad039a049c79c86928b9b1ba4355435b8b9a28441ad8821132d0d6e1ad85df1ee629fa2efc5cd1422177c410c15302962a6430f86190a4613f22efc9970bbe173450881551505177e54b88210bbd3d6e1bb83ca8bbf177c54e46638d5a1b843314a3f94ea1a96076828d0595177e02f85cd14220d6c129824d150629d453c805503f60bc41768227147e2a1c0a68271051a0a0c7ad8a7113b229f479680dd006e0ab403a864f0dde19e435281270022097a2e6c35b02162a0c18585cd0282055c0ad8a3f132e2a5c03080390bbe2a1c0da8f6f0cf21bbc3278f7314fe03cc165882100ea03544ec828d14ea094c54e482187fa2a722efc2ed1e163e522e6ca8314e217340d78a4305de2a1a2e6c5cd14fe188430f810b03422a0c18585df142a3d5453a80ed011e3e645438f9b05e228fc79082cb00c23dbc53e8f2d04e219fc15681f30dd220827cdca8306b629e47bf8245028a265a7ccc5cd14fe188430f810b03422a0c18585df142a3d5453a80ed05da0bbc53c8a3f0596018c0f88f6f04e20a1433f8a7d1e5a1ba415588218d56097a2efc61b104a208418cc2cf067a0c622e6c6210c3e042c0d08a7115060c2c1ad861b0b9a209441083511ee22a1c12182ed14f1173653886210c3e042c0d08a83061617342ef8a15011e3e6c24b8f9906a22a1c1778161008e03a40514f9b8216285453880e315060d6c0a4815d147e290c4cb80611ede093c124867914ea29e4377805105da07ec3588a87044e0a9c1a8827105813e6608889009eab023c076828d1ea93e5e0f585229f2b29e41248a7e9f27142427e46498d5a005c37086489f2312a47c7c5f30c153e3608582e09f17077c2914f89859e3e1e10a82de9f070b3c18c486b8b4215b21adc61b1f0621841ad886b067a07141aa435b9f063e1c543835b15053e1e7c381250bc2175419d830b06053e1e7c18a83028228fa7c1c61b10c218847c1833b067a21ac7c2c30b06cd3e0e7be888c9f030b3c1704f7f8bc217541844f7d8bf618da7bdcb61088e2dba339c6730de219427bcca7d0b222a3a7bbc61d0b753dd61ba80169e6303a47984f7384aa2a72774c0c3018e3ba250aca151ee627440c089d89ee7061c0c18a10942b2854538818513b93dc616782de94873d6c51f81ab14853dbe09380fd01f228427b6c0bd1e1a1a9a7b5c6ef0d493da630c8b231d562c8278ec0910c3609bc0f78f1c9ecf02f479a8ef09ecb1bb434f4f638d263d6637686529e6f018c1248f58825f018405e8f37025d3d8630c8f5f8126109a7aec08f01493d6e0d681b114e13d6601c80729eaf17842ea8f0106091976378865c9ddf3bbc15f4f5580a2028234ec08b00c607d47a0825f0d3a3d4e37886a69e6b3cd434f4f5180c63d027a7c45116713d3602980a49e63023c02380a08d3704e40d0464d888e11245bf464b8d9a02f4326866e8c7b1a6c351863d0c96193c3658f309e9719a405e4643817a1994334863d0c86193c3638f319e6201da7a4c0bd078219a47a3c6ed0d8d3d16031806516093d0e0f7826e9e8307d411b4b398c32141a59bc619088e112459c8eab166d3cfe7558b889e7b01cc00281269e77191c05e4f398dda19f279bc67d1e6b1bb433446478c8e19aa35bc64b0d6d3cce0d88a669e6300241e04f2f8b222972796c089011629f2795c051044d3ca637786789e4f018401d80dd1e4b01cc776c0bd1dda193a791c6e90d153c8630d820304dd3c7e10c89628c8f191c33f81269e3b0a9403180bd0cd2190c34f82349e37023c0514efb9df61a6a78cc1b1024d3c5e377869a9e2b1bc43434f1383fa09ba788c6ef0d853c3e3438f0d8de2199a785c1b90c363c261ae834c9e0f1a3c0e746fb8c42187c30d808f03461c4412d86fa9dd7186c1a680d1069e10f40e680bd1dda1a3a504ceeb0306023c5044f058bc21754034806b06093c0e06182ca9e03186c0dc835b06993bfe09380731dfb19e477dc6ef0c9d3be63488ef78de219ca77ac61b1de70244135466d8c961a8a118c6a3017a192c33642298452007c1184ef183ea08d2777c0bd0d623bb637786649dd705fc0c0818314762824774c04f01413b9e5c78eab173d3b9630e85b29dc701b41bb83ce9dc3008476fc033044d3b762fc86349db711442834ed98be6182276bc205040e17a276ac5eb06221842769c5f30c6d3b4615b83529d9f1804766c5eb061e1842765c5fd0776128a764c6010c1d3b1e0e0834c9d8b18042f5830d0c253b0e267860e9d8318a42d94ebf83920d5275ec1db023a068275dc45b0a193ae607982ca8c1f17ac3074eb78c360c9419382db04d13ad616480d09d6712b4758c46309013abe00e803107513ab67528287812207f4134426783fa0a1c1334eab8126112c1bf842a9d533aa460b83e1181d3aa67508c1b07ca3032753c69b0dde1ac2194c61b065e0ca2752c61b06513a8e22881bf09fd3a861fb83df18253a7e03683ca80030024002800108820f7c24f83bf02523a763648e9b8dd219fa74cc0c9019a00d2100c1ff040217a274bc06d08960f2a74ac5b31d2711540684e91820611ea30ac5ff0c293a3e06080cb03d9185e2f586168a03019c078808289fb140406784fc9d1b107426b4e8b8406099a744c41d09b93a1e2ec85d1061e1334309447588e611d401a4e8588d6135a1ffc3bb07fd) (q (ReplayFast.packedGroup 6 0x31c02f861903f2190c5978ba9055a0f8c05e86690dda1b1c21383c106ea2e72321c05f018e033c0d482bd1f463cb42d7855303f20fa433c864303762cac5698ba48c87190c02f80c7019e06a415e8fa31e5a16bc2a981f907d219e45548abf15a70ab422f80bd0a1219bc3668ad28c87017c06380cf03520af47d18f2d0b5e154c0fc83e90cf21864321845f0a122b4c36386ed0cd202f415684fd16552b4e02f861907820dd427e8af48c870fa40fc8f77019e16bc2a982bd1f463cb40d48ba5164a2a4c0df8315055a29843218253166e2bac0bf81831eaa27ea33cc6190daa1b6437686c10d8e19bc1e080bd06de0dd4156842b164507e60fc8b6d03822eca0fcc1f915a62da40dc8ac483f30fa406785af0aa6017c30c81f903822b645b18af9078219e43614b419f26117a57cc009002a2be20fcc2bd16d20bb45ab41f783f207dc2e4441f855a0c54009801502fa107c1314b119ec22dfa321c05f0c852b562238ad495eb033c063805f0c322e64755842b17120dbc1bc8af495ab186456a844903762cd257eceab173119363268b8f088a2e7a56ccb69037e2952567c66501790af656c8b0f15fa033c56785af0aa60af40db8ad900be2a64562808901ba2d0458880cf0b5e18642ee85d50ae22e94755843f17312d0656c89ec962306a405e86690dda1a7c063861b04623d047a14afd857a06f456c8afd05622da257ecad9161d2b3e15e81bd159e2b7656e82b3056a2c0a56ecb1105622dba567cad9176a2b7415e81bd15b218645878b6915322b3c595831515fa111c2248b359e7e2e6257ecacf165607d454c80890352033c063805f0c3202f433386690de21bb435386c704c616445cc8eab08562e241b783790ab62bd67d78b7a959f2a6404481a9019e032c063805f0c32186c137803303de07f42158af11732091401d8447046202f42a9855b0cca2e24377864f159d2b7615e81b715b2037456242bd95b20af45334231846208da56cc1bf03823dfa56ac619088e11247d64a839d4e0b0a53fc2c51de90af615e8a7f15062b4e0dd81c115612a0e09282bd14fe2a0a567c3cd07aa01da541cb691eae2b1253fc1250bc2175419d830893db09345d949eb83ea0c544f2c27104b91a8e05e86650cf31bbc27e86d10b4b142422f43698dda19f47cd42bd857a07043518b0f03522bd41b48a7f15060d642d2436983522bd406e805f011203f47cd85df0cf219fc0bf81830dde1ba42d2864f0cd61a8435d8ad506b20da235dc05f048a00ec039436993d63d5456c42bd8d4603740d4805f057a2bd41b48a87166a03f47cd85df0cf205fc0c186ef14ea27b432780751eaa00ec56e436983520af435180dd038a031c02f86210c360ac477f8245049a2b3c1358a9d01fa3e6c2ef867d02fe060c37685a50d760da41a2831513ca3d545694acf857a071431085a5058a0da215ec1c5024a070c35180dd0352017c53c8b0301fa3e6c5a085df0cfa278c0bf81810dda287435d8ee9057a2bec156831506890af6138805f1f520a2457e8acf054e093c01d82bd00e63d643594b4194f2022435180dd0352031c30d8183039a2cdc34a83150dd22bec330826b04e200dc04d4b3781fa022451f817695f32a1c07e8089038a04940e180dd019e032c063805f0c3e186403a864f0dde18ec00b836f085613f45b0852306e60dd45ae8b5f08060f2a53acb6307aa033c06583e307de2d7c7ad8b5c947f186434386f10d22279e7c981ce8d470d3c0928fbd0b4b03740d48af50b4a29fc3518a751f4229f41558eff049a2a72351c0dd0352033c02f824503e23bfc79e82b30dc22a7c3518b368b4b06a457a8a3f01ba017c0448f9b0cf219fc37786e90c9e19ac35085a513ce2b5401b824500e52bd606e8249054a3bfa2d2c05f03523e6c33f86e90d4219e4377864f01ba033c2d28af91dfe01cc159800700762bd459bc2390aa616ba57cc245049a3eaa57acb331f422be22d2c05f03523e6c33f86e90d561a84335808901ba033c06181f5055602f411e8553059616bc138825f04ba3c4c2d2831503822dba51fc0dd0352017c51f80891f3619e433f86ef0dd2193c33586a11f7e0924122824d15aa1a9457a4ad58352033c56a81f5055602f411e8b370aa616bc5a04fbf81ba06a4067805f1dfe01cc15282ab0566001c01d8ad504723ea42a985af166528fe06e81a9147e3bfc15282ab14fe3ea453e4a3f8492091451f8a7e9f7b17842ea8b0f03820c227ddc0cf088a111c5c48bb51f73159c2d74fb78b222e627dac2b516653ece1a882c29f63159c571825317193ebe1ee83c09dff017c79e86e10d4608d400880071dfd3d0e7a18b2a9e7b017c32b86811e793cd679a823a9f5b2aec7558ab69f572bd47d08b2e9e270aac0fa808b0cd61a8405e823d0aa616942d78bb49e1b3ce43444b13802e02f4786863e8d5b1b843564ad58c362b5458980911e253e860fe8fa08d7f06cc04486be8d9b1b043664fa9811e186c142826a8d7f0d140bb86bf0dc21a327d3c1fd044d3e9633380bc9e1f0c5405e8f0f02ed3e8e0488f209f43186c048828304d93e7e7b181cc9f3b0c540bb4a2180be03547ce4a19806e00e450c89d11eaa28827cec09b00ea3d6432f4f9b81fa049a7ccc31504b93e5623584d89ee7022c12e4a978b5a3b92508c2b906ad208619e83528bbf) (ReplayFast.packedGroup 6 0xdd40b9441f8b5e154c21f80e10112017c15680bd0cce19a437886ed0d0e1a9c363869f083e18745c48fb9161e177c5d9461d80be05ce1f183c082d72e940708173011205b402f86210c3a186c0488f2104d609bc5878271004a07f40688af1058e091459e82a1054a3bbc04e816b101105c65cc8ba5019203142298b8906ea0f8c4fb8b6902e22cac32989e71e6528de5418ef08ca7186c0b6834d173203840b9808900be194c1518b3d141b0d645ab4653887e194a504cb99087e0384044805f0d8e1b2437686e90cd219fc05e82ab161e0bf44f2cf9b14cd05c630d8ba501c2022402f8f2104de2c3c0f781fd15e2091401d80770c9e1bbc31d801702e227924fbc45317120f8c06280c9087e03840b9808900be06cc20c8b2b055a194e05e86670de21a9c20e842d085e09845bd8a0304e23d3220cc05f0c363c841378b0f03fa0ac420c8af08bbf09347a04175800a01d20b9c17302de05d44fb8a6702da186c3298b69069a0d3c2ef8ac51e022d5a4fbc17502e6194c5b489e785de2d5a4f2cba5011210fc4f28b2b05563d9a4f2cba5087e022478e8b3d0cf33ea4337c42f1405194e044861b062a2cac0488f210ca609bc5878b9903de07f41588af1048a00ec5d2805f01c210fc11880bd0aa6199c2d786f108a618fc7ba8b888ca7186c048826f00661864227842a8837017c30d8b231726024479080e1083519362b885ae8c63024c2278426883709bc1f18b0703fa0ac45738419817a091401d86691eb201da0fccfb9170505b60fc816d03760af60708ba483f305b406e80e1157d05ee0fd828d1e5505b615e80cf0c3207e40b68a8b1d563ee454f416d83f20af47d18f2d0352033c02f816d02f606dc0dc81bb13ce2bf405e86670de21a1c35386cf08363ee430c841b1d562cac20c8a0901fa05f418a8b68883329b420c8b6e8837296c5908b5f083303f418a817c82f705b40fc82bd1f463cb40d480cf00be186430d8631038206fc4f3866f0832194c755841b02f61a1c3788667017a28347bd831511c22cdc2d38aca82f705e40bd80fd062a295220dc0cf057a07e433c44198cde18c40e0816d03f2033c30c861b13ee10643268eab1ef60c5447085a708363a9a326cf610c9910664fb866f019e0af40fc86310382279c0df816d1eee3e8c79681a90186017c30c80bd0cca199c37786f10c9e1a1c35386cf083227947558a0901fa05f418a8b6114ea1084517c00900e9282652a8a5d083e10824f2cb5f062a27924fbc66f019e0af40fc86310cf307044f38fa315c62b4a337c0cf057a07e431881c113ce3e8c7dc8b210ca62d7c18a8a468c632e7c772441995962dbc504831504e205f4008825c83ef19bc05e416d83f20af47d18f2d0352033c02f861902da06e40dd8b6913ce2cac57e80bd0cce1bc4353841917123aac5da8b99062a164426a82630c6207da20cc2bd019e07e40b681bb171d05b60fc82bd0352033c30c8a37038206fc0b689e70cf227dc3298eab1f723dec18a8a0d166e1062506ca6d088e2972329c1bf038207e415e8fa31e5a06a455b8a3f0ca527de7d18b211f722b8a4f3c9e7055a0abc5af8fb916dd279e7d18b1916423ee4321467982da28dc0df81c103f20af47d18f2d0352033c02f8619017a199c37886870d4e194c7558fb90cf2279c0bb801101fa098c7978a6c93cf28dc0b686790cca1bbc34781c10352186418a89e7156119e633486ed0cfa19e2329ca5b16422d7c07e8f9c82db05bc50680bb148e05b420ccad5159505b615e8fa303f22b8c05d816d02de05fc7bb8f2d019e032c02f8181030610642238f61145e27dc5bf8f551dd22b9c138803b03e6097435486ed0c82194c00b807506de0f541e5441988323a9a571cf69088e2cca523c17f03f23ddc15e8fa31e5a033c02f85af1f722e3455b8b2117060fec0c189e513e61aa47aa86ed1f623b9a506ca37037e070415e8fa316962834515c64315f1283651b81c1037e2d2c0b7817f03f23ddc15e8fa31e5a06a406180c700be186405e86670cd21bc437686a70cfa2b4c4f28eab141a2b2c55d859104c2026413880a713b928360b7817f037e3ddc15e8fa31e5a06a402f818103063e6c50689d51eaa291a4f2c17f156e06040c18a2b13e63d5477489e515c52b4e15e8fa31e5a06a402f80bd0cd21bb433e8ad2969705fc0fc8f77057a3e8c79681a9019e16bc7dc8ab714b62c845af8183055a27cc7aa8fb11e4e2b8a51bca371dca0af40e182ed03f2033c7dc8b4a9dcf194c03d4a37857a07e457e8fa316563cb40d4805f0c3206f45b48315055a02f451b86670de21a1c3538b9f02ee00441318b89176a3aac7db4afd8c322e247dd8afc946f05fc15e8fa303f22cac0de8b69055a0c5479681a900be186405e86670de21a9c5cf8b89176a2b14755818103062e6451b8a030b223ba413882609d4f18647734b9f83f20af40678b8f9f722e220fcc1f91dc92be658c82af16dd293e7968a4f02fa03f45334a4f862a2caa523ca4f13aa291c77489e583e6279257ac05f02510d16165834f06892a7e15e8fa306b70d6c7bc8a9e884316442104ad98186031c0514679857a3e8c53e81a900be19e2569c2bd1f4629f40d4805f165619e60df8f9b149d190e1568fb483f3033c063861903f211142208427172507e606785af0aa60af47d18f2d0352))) (q (q (ReplayFast.packedGroup 6 0x3a320b8c1710cde114c326466f8c360244137802513c519360b886471732191c7d4866f1749107e05289bd085e263a0b8c1711dca193420f8a988c9b242420fcf4f0c8d05c67bf8ee502e21b3c3268f4f083d1d7e05289c48d9f11540b8841f814a04fc4e2417182e219347a7825d814a27140a28b5682e3097422a8171158a039420f469b9726039455d466596c603945584653814a266c07289bc88331a6c051425d84ba0ab41558b0284bb106458c417188aa3cb45958653087a114c7a280bd0cd21bb434f825d14f22a2c0fa81710479097621e84531e8a02f433486ed0d3e199c37886a708a63d1422a80c5059609c412e831516062d7c5b681f50ab208f212ec25d03ea2c3a329c4550c420d9c05281451389191e22a864c8843017c21080bc884f10f42228fb916bd108602f864682db09c415f40a59dca02940b6441985622bea052c0a50797115454c41718ab22a720b6c0a513ce2a620b5cf110c9d029605280df01c22cec0b580a501ba194a0b5c16b014a037c06a80e102da186430d8b3b16c62eac506831511c22e942c88b93089a10620b6c0a501c2035406f80d302d605b430c861b16762d8c4fd8a0d062a023c3af841f01a102967bb80a502e210f41e58427079610f422284199ec22e4a1e5c43d0882110c21f8ea71f722c420b8c0a5079605c40d98a6d150505c61e580a51f4605c420c82fd0842109e0fc8ee48843022402f8b25084e0abc05e86690dda19f402f8f9b14c110660b883cb014a3e8c0b5841903f220245b14419946e108420c8b62884f2eac210c453170505c61e580a502e20bb45a84171879602947d1808900be05c42108a2b017a109c5b1442180be16bc592855316c62a7c5d482ad07d23d220b8c3cb014a3e8c044805f083e28ac05e8b630cce1bc436783cb083e02947d1816b011219940b8844d13ee10845c9441f88aa2e921e5c0a502da18641e5841f03662a0c78585071211107e20f80a507960bb44f38b5690133e8c0b5816d0c32141c20cc6190c362e245958bb51d56106220fc3cb083e3b92213c6670de21b3c0528fa302da1864283817182d602245da8b2b02e210845cc441f814a3e8c4f38b6902d6186430d8b2b083e0c545cc8763084d0f2e1e58ee488430dd421043cb8796029417688de87970f2c77246659f462cac33286ef0da220221e5c455079624260d98b6887970f2c46fc45516ad0f2e22a80a51f46022402f83cb017a2da42efc2ad16550f2e052805f0cd21bb433e82f113c902961e580a502da2ce42ef465382da186c1a683591e162ab21e5c3cb1dc915d679a80bc883706ac56243cb88aa177c052426b85563bc2052c0a516c602940b6861904d610f42838ba484d70f2c05289e702d618642ee85d50c3603242288455089a27dc51b8b09172615d42ad897911be164419e865312120b141354419862a3edc47043cb974a0296052816d0c3228fc283417581220342052c41902ea02945b441758c3210fc59a40a5814a10644f58add1712186475580890366017c05e86670de21b3c0b581750796106c5038bb487970f54036836f079505d633386f10d0e1994377864f036605ac044805f13da0c540ba817c940f10845cc49ed8c323aac20d49eb82da186432685af00da3aac2a989e3161e06cc0b5808902da186430d82b113d60fec5ce8b2f085e0c54503876301da03424f5c9ed00be02f433286ef0c9e01dc003823093c7186c048826b0cf30b1c06840a5814a2da220dcb990cf22caa052c41900be3b940d9843d0112113c2298b7f160a0ac405e86670de21a9c15880c501920224216842f16e627cc7d48053164227ac052441996d20ecc20c864d15ba1104044805f036602f41d9864d0cd21bb436386650dde193c5da83e30882282430e855b161d10665b483e308820adc044805f0366106c56e80bd0cca19a437786ed0c9e1b1c20c89e3026e01d400480390c3a28ec2ad8a1c93c7017c310861f0bc21754180813b00ea068401d8a18883302240d9805f017a199c3788687019205ac20c8a4e8837113c0d984410112017c52380bd055a0ac420d8afb1f5210bc4f14a47889e110433386690de21bb434386c7148e18745d98559161d291e0d9816b0112004c1ba817d062a106a0b5c16b0c3205b45238506953f0dbc1ba8a5517252a0e0d58a4305fa2ac253ac0ed145d29b67858b6294ab1864215c0930855291e0b58a3f88aa3b9251bc451170528be03580d0941b27ec7d48b248c9b17742ea864c83a301ec7b181d09413017c51749f788aa2eaa404cfa30c3220224f3c16d1671202659283e31681194e15a80890366017c05e86690dda1b1c0b6861916462bec3298edb1641194e2ad8173164918c621f8b82857b11542834171857a02240d983150c323aac3188bb517121124157805f017a1994377864f0cd21bb4363865300d6199c37886a7174a05c430e8553048207bc2d1826282e3024c30c81708ca72ed45c4844900be2c3c2ad8a2f078118c630c8eab17120f8c5d2416b82d63b922efc16d0c3628341a6417186de10a20b5c6190c622e645d2843f01c205b402f861b02e205ac59585df016e06cc79981ab16d22b141a68f0b05fa0d3c59e8b0f049228da2efc5af0aa62e6421f80e10112017c20f8b69141205cc5c48fb9161e2ecc15581f5049a08c20b9c43f00be) (ReplayFast.packedGroup 6 0x97a0bcc08902f105f6044817c878301941e0409b810e026a1dfc065077d0f0e03283c28473018c11c423d80c608f211bc063046d08ee031823a82530184094412b80c204aa096c0610259049e030812684c7022c13146418dda1902361c6ed0dc91b0637686dc8ceb1bb433a46bd8dde2b3a31dc6ef0c751abe36086d88d4f1b8437546a38dc21b9a34cc6e10d311a5e37486de8d2b1ba434a463f8de218fa322c6f10d2d005e32280168c83190400b463f8c7e005a31dc63b002d191e06e805f0c8d09ae031826a8d3f03f434dc0611e311a2e27a8ebc8c2b17ac30a42678122099a054c08f0151152e2f6854a884b024c2124429812610a2120c06b048109be048826e84d30244134468781223a2a136c09104d90c9630d8324892f17bc24b44e38c32138a272c61909c9139e30c84e689c3186427043cd80da0f32050c08f0141029e04780a68a9317b42a445518bda15422a6c5ed0a99153e2f6854e893b17bc24e44998bde126224ac5ef0929126e2f7849a8107019c04146118bd61842309c5eb0c250cae30d832a864f186c19343238c360c8a274c61909d10f3e03683ce87a301b41e840bd882e02f2342c5ff0c1d19fe1bf8e968a03012c280467d814a2702337c0a5137119a605289b48ca702944e446479f3e01ca321c271044d074628583f903a1173606f8f36833f0ccc14c419d833e18b40ce441f883e060c0c08c38883f31c40c28cde8833022c0d98315083205da051c08f01d6028a1e9c06d07a5106e0dd8506883305c41314369837614120b8c5cd0d1502f605685e10baa186c05e8305037a0d3453f8369017a05c42ea85e1060a02b4078808f008e3c2c310861f083105c605685d50bc202f418281bd02e23d3c3238ee482e319bc0568f0b0c3617542f080bd060a06f41a6841b158a188430f81a3165605c4501441b815a3c2c32180ad06d217542f080bd060a06f478280f11e16106c0468b0f1656280c03182ab0306035c7754369817a0d120b8c183058a1bec37c40bd817a186c0568359069a030c0638f0b0c42187c0b88369008e05440d080a286d302b41ac8f0b056e0cec310861f0346054450a8353104905c6056861b06b20d340e0875e817b107c056861b06b20d340e08f0b05de290c0b880bd1f521d7c0a88f6f142a19f437686890cde023407e841d02f109763778684817b186c0568359069a3c2c1778a43018e02f420f81c1165609741b48643957e10bc4ee425d8c3602b41ac834d1e16188430f825d10110da60678a4302e20da40a88f6f0cfe1ba47898fbc817b02944d189a70556164405e89cc883f02b430d8359069a07041778a66879703e4093435b80620eba1a2c0a5135505c60308063149502f60468063014a186c4de8653087e02f433486ed0d3e05c411e81ef03ea09bc4d34171814a154c2d78453139215644da40ad815a2a3c0b88fa306b619ac5458375088a2a1c53e82ad014a265c7968a93153a0f841a2841f14e10d1603281af01ca02f433486ed0d8e0f042a983cb0b5d02b61a28b45068a263c05643459eee3b9405680a5068a107c4dc434582e202b43218345083f055c20f4667836e0342332c033075d107e2f085d5027e0c0a1a2c66b068a02944da841f06ea19ac05289b5137a27241f08065055a03cc7d18f2d0cca0b2c3528271133e07cc7cc86a90dda1b1c1e085530b5e11544e24665814a0d8c4d5464382e202b40528fa3134e055c58b463183f608b2213c133021109860fd822a83f3030c0628506815b3ddc77280ad02e201ac05284550cd616bc2a981f9135e2d84558842716c619945af8b6d01e201941ba83e107821b0c37786d108be142c2168b670c622d720fcc171015a19ac7d18f2d0c3206cc0fc8b2317261a6c5bf8b9d055a019422083e10d4507e60d98171015a11542d785530cd63e8c796826101e20d1435e82cb04e2190c15683150de6199c0fc8abf156e2b2406d837507c227741e086a50d8a2a8c37881f30d4e3e620fcc2ad04e219ac1a280f10b5e154c03580e501ae0da40fc876b008e0dd40f980831f320f5435786cd0781199e18a82ad04e20d140d980bd0cce1bc434386a713c51dae575828d13f51bce33584550c36018403286f314b606fc5174643868a3e8c0358aa9164a2cbc59080e507c201941ba83c10d861bbc368845f0a1610b45948b1d0c630134204808286d3039406b89fa868b11143184261814a269c32989bd136a2724156843f00ca0dd41f08f48815b2da45cc890902e23e8c79683450c861d7c07886bd059609c44cd8b570ed602b45da8b2b0b220c5413082f10d520da4533499b888e2ed23b5cfa30c862424796861b176a2cac2c883150ed63db413046bd8c423e122efcf6d04c50d160b88fa31e5a1d7c33589d9068a03c416582711f46177c35e8909133602f433386f10d0e1a9c4848fa316560c544f1cf9904c2004420e817c868b3e8c2ef89d90cd61af44cd834493b310f42228b8e93372e940728ac48d7b01945c4466b88a63ee21a2c0f112123e8c79682c5017a19ac37486bd1f462cac18a8344931f02940ab89ae92f3019c025808289ab13542e4417182e23dda470c66b0179237e0a283088cdf19bc4ec4809808e2b620b8c5e10baa05c418446cf8996148a12ec151034105c60b881bf04b919be2178a9282e305c4772464d88d6)) (q (ReplayFast.packedGroup 6 0x113c1c3842496330cb458c4f3d8c360cb43174f378a5214f279ac5bf09053cce279851e9e5f18ac31481a313f727ec0d04f2d8a5e152257ec54b0a92016457e4f2b813210ea793c39b074600d21adc01d06b53c8610b82b905013c762618af88153014c0544613898e184a69dc08f1a753c661cf8410942b285403b4f139ba63c3e2168dcc990b09e46424f0d8a4e1722783c0931e0b13bc2724f018bfe184277ac4cd0c253bc60f5836c99830cd46604eeb84363dc2660c4f519813ba625987bc98e30ccc0478091058a31c2773c08f09ea3af608e81a49d4f0cd40478e8a9d43042c0d24e9799a2060c6144cdf99be1ccc2bb873699bf15f42c187ec99ab085410d873298d714a429f4c67812231ac6338183030a3352633cc6b011e0244616818118cd313e047809102de026466f8c4f04e63132745c4f303ca068a6b3c41d0b2532d604984ed19b132ce6598c23030632d26a5c11105c134ee0ee819c99db10742cc4cdf811e02446248d4904ea352a66cc47109cd33060ee81a2997f006c0158226992b023c69c8cbd030e312a63aca5b053d31c62ce829c98d7023c0488c4d1a76061c65f4a6d888a29b262dc29f173f006c015822c973b2e7c5ce8cd9030a31aa5cfcb9f1a7d314e014801b0bde048a5dac7a709721f425d9c1dd06cd2eae0ef81a2974b061c0c08c5a973f33040c38c52973b06040c18c329733061463a4b9399da359c0c28c94971f080c1204b898b463b725c1c25b062d2dee104820b0bd12dce0fd824096df018c0f8863a96db03f40974b6981da0a147ae4b6781e62d8e0dc80d096c303cc5afc1bb01a12d761418b5783fa09b25a5c5290a812d16217842d1869291e52383be8cc709d404d86631ee52d062328e8c9013010c4044b3d89de0692339c3f308fe19cc03a4b3b81f203f461246738ce6044a59cc63f0ca12cde0d881771e1a04a259ac05900692cce0f982771ee52cbe29a8b2b8c0617a2594c4490aaa0f02592c0c50482007c0414b238b2a0cec12c8322964316f43194b1d852603b47ae4b19868e0c9a58bc42d0a192c4626686168ff30cec3fc4b0f83d613c42914b09838a143a3ffc5270a7d1f5623184ab09051f26278862e8f5f13c424a47678c021842386c7c90112021c3b3870d031a042c0468b0909b61ebc57c87d48f93021c3b3870d011206343e487ff098e04443d74b098ece1f843864767811a02243b384db0fa91fae23884948ecf1d9c27786190fd51d9e044808b06620c743b347eb8f921ffc2f587eb0c5d2c1e2cd85ba960b166c3174b038bd60ec619b859d0c5d0e9e1d3802107612bf61bc83a895f7183c2eb854a95f313b42388496955b11c424d431b867a0c6a3f0c089010e2b123e4caad0fc217cc3e4860a956f12e43054aad955a3e4455b8f8b0e192bd61cf849c956f2ab455b4af181e6146c0dd8e94956f2adc2914aeb8b6616843194ab78112021c55b4ae78bc6152c2a4805906f60ea2571c4af09052b7627784e295b30b341704ad58a6614c401a47c989661f22569c47109c12b3e197862e959717dc30541e383c607540684ac9823a125a562c11103192ade0e2818a956312bc3054aad8112023427584f10faa13743d74aa986760d52551c2c50b6d0c76167831c953f02340458a98953b022404381c903151fe60e283668fd70234045859b0fd61fe454cc5290b31137623284dc9527018c3658f470cda2a3e7a5800d046d2a2e04684470d792a1e04780eb01a12a0e00e822694ff0ddc2018e9e938307344e0809a94fb014c78d4a7980aa08b2538c25514db0dd41f4816b878205ac03b465b807e018406b8a6707963ca432d4a67830e026a52dc5ed0459293e01e80df04aa0fd403b4a4b807a0f741e08a4782d601d22d5c5550b55290e2658520947f026c4e081ce832f0aac0fa81969477014c7ae45b18b6218ba2aec55d0ac617a251bc62b0b6528ae122826a85230a443174a2189ea18ba50ec383070217a250cc08b055a3c3a2efc08b055a0c542ef4a159df608da506c37d07510d861b0862e940f07c435d8efb04690d7e1af862e94070fe403a86590d5e117a4fdc04f1eb927de1a6833113c5199e034866693db0abc7a549eb80323c6a4f3c04f1e35273607680511399279618a81b302ed278e16a8ea493b30cdc2ce829e939b0a347ae49c983823a4a4e2c371077d270632e8690937b08dc00a83c085f30be42f449b988a20f4a4dacef7022526be7b181ce93570ddc4d3c4511d3d268e1678316933f142c0e7499b82523a6c00b499786ee3a7a4c7c5eb0c5d242631585ba904b1af4783480988fe044a3b5c37707a51bee331809a8df3009411346f380a23c6a378c45306ee0f32377c37107811bb60c88f1a8dd7011c78d429b88a6034214bc29b0c560a5a374c0eb1eb91b9e04d865f1eb201ca12fc3770759065e04d866304bd06560ca81970c5d0df61be837b0bd11b9603986a19dfa1a7a14ac051052a3d72051c04f0322028a183c26b0d423a6c34f42ff85fe176c18341d180be0742118c063046115d603185748c7b019431e4419855a1062370c08b1f311b7e1538fb28dbb021c51043cb835a0f2a36cc1ad15e91876220861c8d3b0aac34e46c787f23a8203bc05f00ed01ce02f807280f3017c03c407580be01d203dc05f00f505de0448176846b018c11a425f8116) (ReplayFast.packedGroup 6 0x18ba1c5c38b00ce3de45fd42938182009c00c83ab1eba0a4c29c82710cee1a64110438b81420fa41f18e3a8523390c71985911be50286607806d014238b41fd8e26814302841488c0e8527030401380191e360ea40bf89b4852301b45e340a182b602820b6c16d07de0fd4731416d9c9e0fec72940a1981e0f64036806b0cea36246be80a11b0205b41c58293051a35e412280c100323c6c0368ab500ce19a414884f30e5e116c6c8438b818200647ae416d80da01a468780f900d635f401c83d500ba009c00c8c6f010e03544f5816d0cbe026c13886f91af21aec0f886510c7e3bdc1c581131b1e11f41d4416d80da31bc06a806b1afa00e40b649eb80da315a0b6cf5900e609346ca40a187b201b433a8c0f13d6315c1ec8c0f0cea01b44f5817f00d635f42e686570d6e0a9412480df018200640b680a093d701b40348d0f01f201ac6be85cd0ca23bdc01c83d5022611f45e7838f1b1d26d623e81128ceb26d422d8c0f07f60fbc4f583d901ba00e41ea806d004e00646b680f9035a073c3498675022611f41d48e529adb01b40348d28936b27ac60783d900d201b469380f901ba00e41ea80270032398c1fa8ddf1c9e01cc1d4865108fa26d24f5c3d900da06046b683d902fe303c1fd818700da27ac6504fab80d2019c0af4f9f8cba026a37cc0190df13e76060835f0595303e033806d181a3e743638c0e9f3b3e7426183d5004e00641d48f509f3b01b403380cd01963e662828c109eaf3b3c3f24f5180da019c7a88c03181a0fb46094f519c5230241eb8c1a9c530f847d549af935e01ca5fbc59b1e590a46060835f05220b2a5e2c0270032123c1d4466f81be092415286bd025e193c00280728ae701b40338e511d5215cc1ef8c1a8ae701b40338ea9183d0f661ea8bc50cde0f6471483e307ba0f9c2b98bf71ca915ce1ec8e2907ce0f8c5e285730cde3d5c71b4e5f83ea08c2728c3e707d20f8c73d4e29978a15cc33783d907aa01b471483f307f2393c7cc8e269c5301b41ea8e291cbe0fbc7cc8e5097fb0aac7a84a07848a281a1ecc66f0ae62f141ea806d00ce2ff41ec8c0f181a0fac7cc8c0287b32ff403383d507b2305c1eb8f99180d0f665fe806707aa0f7c1ec8c051f332fdc7abc14d0a452ff6036806717f22ff41ef8bfa9c3b09e47774cf384863d5a675c027003217bc2f683ac97ef009c00c8493075119be5e2857319d633cc70e815509860f5c0338bf707aa2f3a05ec0bd0cdd38765e28ceb00ce3e7a6a1c2d5064933ce6758fb3178933ae5e28ceb07de0e2403681551f3133ae2b98bc507aa01b40aa84c31c3a2f3e0138019075115ce5e28cf30ae62f3c767806719d6055460083db17ed33ae1ea8d42979f3b3c1ea806d02aa350c7ce457399e615cc1f48cea8ae715cc06680cb0f7e14145e74cf39f6a2f147d78cf300da05547ce4fb5978a3ebc7d9c06d00ce05545fc4faf80da019c7d98faf181d3ece679806d1f5e39441f78e5e99e715cc76787e519e62f127d8c5c105c13ebe2b98ecf1f5e1f92679ccf31f5f12d43df4cf387aa009c00c83a9092201b40338c0f178f2f1c1fc83fb1ccd2f1e72f83fd1cc52f160368067178e2f1467883fb19e92f1e5e383e319e53dfe01380191793130c1d44bc780ce2f245e3457380ce142422d85731efe2f1a7d6c6c91e8e3a6c7a5800b02513dfe2848f7e9f570f6c6024fa98a5e152a7bfc5731efd3e8638981c90f053dfe22d8ecf00ce3e847bf8c169f43019c22d8f9f82aa2fea6f5c2b11dfd33ae1f38deb1d0115ce2b98ceb08b601b47cf8fa107fa055472f4fa19d9e3dfc03681551ccd3e7e1f383e90ae633ac22d81551cf515ce22d857319e70fa467e4573819a032c036850519e515be2b985d70add3e6e0d68c2299d7116c6758f9b029e116c71b8ecf1efd3e6e034806702ce0f5476784d109223e6a7cece1d07ea0f747164e1d9c3a0fa47114f9b80da116c7ccce2707ba38826a1c49109a127ae06089ea98af315c6a1818518dd315e0c3818118ad3e4e2f68b049f0b17cc3194f7f897a12c43e64bd3867a3b4a5e0c0cd004e10925b6c1b116d92efe10c8f7097772ee45e08bb703062efa5dccbb9177606145e94bb9830e06045dc4f7b8436150a7bcc06d00ce2fe41f08c00979301b40338bc907c22f120b5c015000e05aa5e8c06d00d2019c5e883e117953dd616585ba9d0737ac7414f6986623da27b9c59b0a913dbe19982c506d93db63278f11077d3b563008ed49d0701b40338e6b1cd20fec6084e6b87c60f846104ded8b3e18ba525c37114952f3e036806900ce30745e7849f182137ae06680cb0a0937867358deb1bc215546f64e6b9d0639a42ab8e6a9d0715642ad8e829ed313bc0d04bc38ab22f0a7b3c62f09ea0ea26efc06d00d60fa41268dde97bb092c5ee4da785060b2a5f7c4ef0c5d2f9e03580671ece2fbc6d3824d17cd2fbe0358067048e094c5f74f6780d6019c60d8de7048a370a7b1c249048a36c27b0c06d00d63d6e297857098eb189c63a4a098caa1b241f18a09077d3d5e15282308c7b18f411b4f4f84de09a47a6c2d51e930cbc19246ad83e20acc11b468d88a60f32331c0c50b5d19861bc842a82ef0c5413a866102ee001400886628cc31a3479186ad0cc21b84003809a8cc70a8c3314f45855608f27a1c20304d13d0607480829e7f)))) (q (q (q (ReplayFast.packedGroup 6 0x20ea488c965122226047a0884692cb09644b288390bf618dc19d8f4e92cb04446f345bd84b2360420b85bd1532390c4b2884f12e204441ca8463090d259625489651f5f13ac28d4e439532390c244c111072a1222721c84f159620ea2decd81082e16f42758e431f3b12a428d4e439c8604444248acb1071390e7bc896d1b13118c24145bd9b1209642de89651b1f390c4c14d89931225ac6c488468b7b09642de8f7f1306363c4b645bd8b7a21027bfc1111ef33cd43054f5188c60e542404f458c360b545974f418392143a77ec37f089610924b2c4b9095e259454c89629d53102c02684129b0313bc6c04e838bda2b3a729c5290b2539462c3857b11392b3e30d8ace8f3701743cd477380ba1dca3ccc05d0f3131e62fb8c789c9f12cc4a24e45895e258a721c4ab12d938a62e382de9c2b074c0684dfd885637ee1c383790a9107f610581fd0a95379e6f385989be312bc41d4de78b86120a2deca990b3221242de8ab69bbf07240c749c18bfe15aa48cc4b3097a2462363c9c10d8d370e4808a9911f936262318d889b5f113c2db4d9d867a23aa6c7c1110fa936260888ae29b03138c2e88619159d35f67be896c9abb08942a74d5986160bfa6abc1630812057a6a9c11109111bfe02e86fe9aa301743c44189839206226a6c20304dd352625b84b9095624a26a3cbad0a162b0a646c4830b8e0b8263cc4b30c1526be06e89ae82ef0a9c0bb4a71888a29c251fc0d7147d28660d98a188bbf06cc2ef41d181c20742403c0e1100d31d62bb83b898b3188c63a4a0981c22822161c0e70585303e06e81ce8b5711242d54bf581e6303a407c08f101d2fc61f48e28966f03f459b4a67807e299a370c2ad0dc11b7e07186de8dbb00dc36e47a989da1ea21e5c06107952f5e0238f408e3316740558719018a3d745f2802108511c662ce80ab17ca3d7a055c7ef17ad029605280ab010e02342ce859b0e3208a463e47198b36167438c47499ebe10941c284e2815702ac0528087011616742cd82290e3231e2055c59d01563d0c1348033084a113c225808d011615bc6bc870c816b156c31e40a5814a1d245f880ed0b3a02340458dfb1e8609a40fe80b497e316742cd8f5d00a21c64044808d1a991d260528bf1018a109401980210b3a1fbc2cd822f0e912fc62ce8f5d003e0144134874897cb18ac3148b1d89c6179c75247498116166c6d787198e32086410a87488157021c04580aa863b0224045831c8fdf03143a8c26900661092052c08701160294055c7510b3633cc3f740a5810e022c05580a5163a083c13f8d46963b02340458087190e166c2ce8dad17ca2c746fe804717e2094c38c4be5811602346d68087190e166c2ce8df117ea03a45f24bf5810e022c0468c871eba011c5f2cbf1049e1c62052c0ab0b36167404680871e862fd413481fd016a03b465280a518fa091c38c40b58b36023404380b5014a2f9463e40b58b36022404680e901692fd62ce80ab17ae0224043808d18b12f9664682430e312f5e7ae8731803e09a205acd511a9a02d438cc73104361c6205ac0b517ca09246d940b5848609145fa40ab8b361674055800f000602d4044808d010e022c2268425006600841bc837f045e09a46268d491aae35647ae8b1d01d235746a98bd707ae093c03b864f1e220f046bcc52d0b3135b62288a7e9a8f16742cd8a9f0e91343e08e849a8ea316743a84cf3843609fa675c10b05c932a6260851a99070b541804c6f8bf618ca3ffc579042e1ffa62ec02f003a08b2607c36303d905ae0b5823897cf17942b84bd18bce0c125e7cefd00e918f60b5863c979b11540e08502979307d47a24bc780aa048a5e2ce351c8a16446fa4b99872a2d2a33bc6771732351a5e0c4f1092d2dbe079852096730f8c0b64a8f8c0614bc2b549c193823aa24f5cea505063ab2363c9c118361b1c60f4829923a044441449c19ca22f1a4dac39512b1173601b85cc901f019c0748e92900f0fe4285845e8dd703a437547bf83fa08aa3d4c47109c51be62f4837d0dcf14dc01a45cd81aa1b9a2b9c573042a086440a4573900e086c40743d98b3a0b2a1d8c4f307610ee62fa8608814302843d484b30f3d028625c84af0f7d0176034806700ba02841dc8bcd00ba2f421dcc06907c60fa469843b788ca12021c5c3590b750c7e0f88cf280bb15cc1c583d5004e00645e4857300ba0e2c5e08e8307aa019c60c8f7f178a033406584ff1d9e134424584e684cf0c7c13343b5844e153a1c5c05d1ea10a4e06b89c0814b021c0468c8280bb02841f483e307b215cc1c5815b00d61be44f583b7076a379c02e83e907c60f7401c80f907aa395c5f382931b85017602e83b907aa0f741f189b507d2029406082951c2a0a347ce43b9835a037407c85cd04920a943278f591e523c5c36c83bb07722a3a1dac3e307d20ed4655818701ba00e402e8019004a0f2c33d865d0c86026a1dac0dd07d20f8c01c80f900d6017459c8de7076a370a59cc3e3019a032c2828ca8876b021c1da43b787c60fa46ce43b583e20edc35d83b516710a4e0f88292876f07c4122808701aa1aec3278f291e2e2dbc09483b7016e08da4f5c57307aa2f1405083dd07c60fa472b49b599d62dda37cc4c307d20f8c1ee83d5179e395a34cc47b0bd115ce2b980a08cef061c0c08c5c8ceb19f43174669868a) (ReplayFast.packedGroup 6 0x23c248cc0c715b11d263a48d4912323a823a4c91b0e9224da48dc94312a212d448d4937926e12b44b34ea1929212c44904e53812a10ea345c4f5023a1a2c51d81a49be311342824daf85b60b7401a4d0f86f21092646c41d0b312a8e27a8aa2964714b42d18b231db92c1619885ed0c362c1263fc45b1cd92f9620e84228c1f0b3416f448b8bb2122c3074719868e1c62599c5710ada2c762298e9e95b3070475b494f8676253a2ccc4d70b8616fc2cc8637115f0964457494f8c020b54198894e9547131c4b2427f85c609fc04a8ea0938314bc2a6494f86463d0c4a7468596320d1c342427984f20b924c0c3790851259608e849c92ab16745674927896612f4493494f861e320a429c21b0432214a47ec6030a6e17a2463c21b0432215a459c4f51a1d211e7a18322906309a475240979062025c4238f5f089e1bec214803304d20de41c2832d1d4a0b342278ec11f1a126a423c8311ebe113c052884690cb160443248b1864e09642cc48af86760c9a428c1c906ad211e21480331ebe09a406289e30c5636ba422c4ed08e2125457c837900ae0eaa41cc4b512c520ce10a889690631ea404b48198392204c1ab4817898a125a37cc6030df1205615c83528e9b166c2d947318bd6186c16a86010bd11c661858c828df7167455146498b660f642dc452785aa0caa244c46b129111a62318960814b16742d94097812e0294315859d085200cc13489e2876b07740d3421f8b4608262fc8632814b025c4b28f5e812f025c104859b0e3216745f280a5106622cc04c8955043608a463f40a5841216745f28097014a166c41784171ca6087c2d18830843f166c4178417076a394a052c0a50412167404b859b0c56105c10f8df10b36167420b8e5311620ed62d08fb6843f22bc4ab842312a617fc308821f062223f210fc9c1042a2202052c0970412166c2ce8417014a37c42ce859b10a2029677e8417115e17cc56c40978412166c2ce841717ca025c05288470a4e2062052c59b0b3a18a405283b502223eba052c8c7013204440c7896b038a1f544c04097882e025c7de82090b3616745f280a5012e105c2118845043e2124233c5ff1d99087e20b8838814b025c104859d17ca1c64052862b0c520264088883b082e2b1421b818f09c62c740d580e5070a09647a18731084a35e413e827f024610f418f8c2a812f025c2338313082e0e547298a990b522e6421c8435043e2ccc06d86fa88cf360404bc2090b3a2f9404b86290b3620540888467129e2322233c4890be6323204bc0a50b3a105c7dc80970846205a04bc3950b3a0c4c20b81110872025c1ca8e53153216a42d1874d1732121c1098b3308ce11a4324430d85aa2c641a38601061a3d0c1804fb98b36167421188c497cb18a40558be49f6f3bf42ce856f1f6e3d0c58c4fb78c063bf42ce856b070e1094722c0c5156f0b2c2dc4aa9838a2aa24c0c51f1301270616f85c5059a16642c982590b420c8c2dc833b1da122c64578ab71161248e727894c8ea3180c1824749895e12ec49146859e86320a2e3c2e505c2171c2e084870a761822244c111128e39147bc43b581323ee21c5c4c90c1d08263a88fbb09121a141c588331dfa105c2118831041220bc1da8425089e2a3a104c417041220ca1c5c48913821224342838b116602644aa821b1f6e0a021c5c48913821a143a88489082e3bf47df84231f861d241c5821b1ca616842da82b71f830264140438b865a255c4a985ff0c220e2c1934749882e108c7e18df112ae254c2f587491f813f0e20b8209115d3efe2f98fbf15b3026421c8ad90712182c30484a907e2102c48e4fbf915e21462f986090b0621426f8c09915b3086c729828110971684409c2b70b711a163a88fbb09122b6440988190a4e2704423452784360e546f8884f0a82170c2938481109612a43424df18a82170c6f88480902712244e084890ea23eec56c841710263efc58c84171f7a212421185eb0e9221147e0c425070a3d127dfc41704122052409cfbb102620e67de88391f1d204e7dd85f30c1612bc4094fbd872a2a6421c827717313eee277833116393ee61ca84389f5f231c1ca848708c622ea56cc751091204447d7862d15b23a927d7cb1d09c60cb41c2874908493e7625784b912c53a6610d82e4991b3e7430549c193820ed6019802107691d260628dae884714b42d185928413323472940ab9f5e1cc40558f430e920cc40d184231d32138c0d282090bb204dc0a683049f6f0adc2dd47518ea23ed619682d5068e0c923f7c21b17311d4624487ef0ea236be1658dae9f67026413f4faf805e09a279ac09908710ed61c3837907691226197848913c5390e19d8ed29bcf3b442dd4dc385aa0ca26c0c39519cb0444667c2e10b8e121a646c5a10b652ade2d18e52929f1a142548c8c8913253c24449c1884a259622785b2929f16ec141854b1e7e16ca4a3c11109723cd455b4911999e33940c18c42907711e42714839895e20e2244c4890b7b0b142dd448984b23bf46c0832f0c36105c2448dc30b7a2a644198947107612a44888ec912b5244625484b31f5e253a41dc5fb0c16256c4c784eb1e82253a2dec955128a35e42fd89530b32165c29285a11382255c30584a909663ebc4a6448984ca3604197861b082e16f44c784eb091212a4764448984b2244454c84891ea2)) (q (ReplayFast.packedGroup 6 0x36b42a8820f1f1a3dc47434dad8b36046c7c78ffd04fe3a2c70283891dbe152c29883a900ae3e342d0827f1b5a28dc7f98b09034d36ce19e88149b5b3d8c714848098fb31f46d982751b5937be2cd854a990b37bc6428daa9ff3024c7fc467d83820c920d2c621034a19f2801c0bf0595400628284e49ffb166c7fe487590ea3b627fecbf71dbe3ea2745ce8b160d220e02c854890eb220c25c84bb126615f443a4e8b823613d42cd8e8b0b66198c76f8bf69fef3f4c1654e8b8b363ea408d874d0cc7198c1654cc1818a0b2a08dce05066a3a2c7028cc102353f1619a81a283ff17940ff8fc4823707747fb8e051ffa046c19a859b058a0a74111826e9fff096c13d411b9fee166c7ff811b044e00cc29983a90a913ffe702819c950700bc5414ffd84fe166c2de4ffb92c210744b84ff986f200d27fbc1dd1fed35e612d8d789fef38142cd854b0aa214c41d4805703393fd607c81289af310746bc4ff39186085444d4ff18b7a089a7f7ca5501593fb67b888e29fd70ae444a47ef8bf61fba478c4811ee223c27f3c2151b553f961808fcf82920c22702cfe500a23f9c7028bf70b363d740768fce9fd30cf41aa4fe79c0a166c7ef85509fcb381456c4fe389de11e456e84699dba139a186c30d08d2252a7f0c87b08b6226a7b1cf7111b538162cd8e051ec53f7e14685ba9fbb24841db892e9fb7180c7eccf950bd13d8e51d80ed0b75090e1218bdf1ec636927ebc903067a236a7eac305020e17a27e9c0c306993f467ca83009f9f198c2db4fcd9cd239ac73e4bf987c20fec5fc4fc98986148a7cac2d71f2925ae035896a9f7b06fc0b34bf382660582121c24317e53e5616c80349c0b38141468b069f1b18cc31c85f91ecf23b419e89148cdf018c3374f51875214c42a54ead867a18da727ce4f0a0938160298e049d0f23bc2d188ec8487093c1218be89c9f074c0d04e05866e166c2f6854b0bba14c47b34aa3980238141248dd891e72a8c48648f191b60e3c46c41c383a6070a25bc8f111ee240c25b890c91e323c425d84b911e5385619e831697e737247b18bf29afb236c47188e71f7a23626a4c101020617a20edc1db1c2932360dc834c929f253c6e4824d17e506960d1814f034912b643d8885095a223a641ce35193210bc71d4b21983e1b74657472f8e5e15f43ef4aa39216240c7de88f692d701a4065895f869a0bfa4aec09d0345253e125825517d113ee27d8a42928313cc3174919895213cc7c5440d8032009c033806d075e1032055c27f0156077c13f84f30a4523ee0a5840c8fdf17e44b7458f8436232a244c5d9159102ae13f84c31f1e0b54055420b87f62672055c20b0b1e02ac7e4848881570cc413f84f31062007c3748ea51e8600cc05581df09f2148c212813d02aa139c2ec83048b1f0cc444c894889ab0cec40a420b84fe0cc44188ea504163a1c398438b8bfe0e2a244cf5112c10c36232848884ff163c254827f11f6135418689830fde179c16682e102163e744a684f5092d1fbe13f88fb09aa0cc444c89628b1f09fc47d84d5061a260c565896289ab09fc18688fb09aa26242c784b312d5163e47d827f09aa25ac47d830d04fe1354565898889ab163c3f784d504fe23ec1988c79191a25722c7c4d504fe23ec7c78f9d1c9d135647d827f061a0cc42c785e71f9e13522c7c27f0b1d1afe07d86be920b3ad41b648bb9f1a125a13fc2d504fd1b9e29a86e6916f19344b3489996563df213fc27f06623522435c21b0b330b9416f810b0b8a3f4c24d427f8b3213d418683311d4a0964198832506763df431b88bd0b8209fa3f7c4711f9d166616a87ef0b1f0c3447d886a89ab25dc2cc8b210b1e13544b6486b86620c9419d8d7c8e333d0c38c47ef861a0cc444c87ef119a22fc294859909aa22f23f7c30d06623ab43f7886a913322642f38fce91330cc4418801f064a0cec43584ef0dd2042c1ca888d8c6e16fc243486b861a0cc44ad82d51d4a20c459182591e86082c4ac8fcd0c0621aa423c5770b062262307c33b1ef9122e16a884719050c36186891911f6122c3078331191a253c4b5460f929e2572245c48b0662183c646894f05aa3a9412c888d1176086c454c2b904f513562fd8f7d1f2a22dc26a460f8662183c64688a88c1f0cc4646890504363df419d860f064922de19d82cd0649122e48c848b129e22da245c48b129e257a245c7ef128213d4551848b1fa125064a0894f929e3df2590cb210c7222bc2ca4fd38712150213fc21b04fd3f4608e84c7092d3ec67d88636923313bc1988fcf0bb2179c4188ea5003e3d0c37480ab12321414062830f1eba0c1409b81a2815713bc05584e49f9f13bc1988add09ce24646f84fcd8a52165214dc06d05353f2e27a8cd89f930e541db4fc7943a0f4a7e2c5491f8701641134fbf889a3d7a7dec38f096e0eda7ddc0d70cba299a575c5fb15d53ee602981a49f6f3c9c2a44edf80b23b7c1d4491f9be2139a47dc33111f6166c48f854b059a083c16f4faf818a141276ec44d08493ade1c48f729d5b233416a8325067618dc2e082df042a2292558c5f715613a862cd8fa89a9317cc31b8b2b86760c9256cc59b0aa11ba60d086e9034924de00f80330751247e47d8ead0a95246e2f6852f1655220e441857b0afa21ba441c91f0b0e220a47dc5e50a6620c2478c8fb097a) (ReplayFast.packedGroup 6 0x33740c18cc4997b32f40c18cd298d331a40c08c509a7b061469e4f1d84aa01ea785c03b00e91ad634a86b49e1303f40944e8f81fa05e2683c1af1a0d399642284e69b27127c25f4d7f86ea11141e04d59806e01d268bc4f11f91344e2d08a3699d3012c11682271953167c2a4499f81ca267a63ac44b06fe0f4a549ca930782003c00a8230979f0de476e419f8b3a067a584c23f044d1ff62788ca88fcb178c27184e7070e3b722f8c6190be11f1e18581dd06d51ed602c8ff88f07167479e404586e6011400b476d83723c2237ac091011e0a5c38d4669807203ec0c080dd02f219a403a4673888a0dd41df460f807219ca2f8c4ef131d0ef606f8076839703741e58039179d03360e58f911e8a072c0358069019a055430782fe819b072c06683bd1d9e0c2c7be878300d60cec19e8fcf05aa1db21dec1cb09520ee403480671612057a0e5c1cb1f1e072c1dc805d00da019c25984130f15072e767879b021f01b40338412819b3b3c1dc810f019a12cc63a86030f8d02862548ac9014103360878d590bb20ee406681cb1f4103366ac810f077a3a3c3e680cd019601b403485051a26127c6c943bd821e17640e5c7cd09522b243f2410f9ea23c7476785f1021e3d5c3da84630945043e78e8e651d9e1e6c2628f511d9e3c746ac8f3b019a032c2828f0b0c061ff41de806b00d2345c73286f507721ed47be833b067e0d0417f815b02aa35fc67481cb021e35f2785cecf1e3a3c2a7abcf1d1d9e1e6c2628e65819a032c2828ecf1cc93d4678e8f459d9e1f3279dcecf0f053c762f8860a959313d4564481789ea047440b4c7580ba1e2c036806709520284208805d0f160e7c63a87c29ccb01b40358de91cca3c2e2f886330ab6180c3fe4d598be201ac03486370676356277ac3dd1cad1f7e1cf8f728e5f01ac03485e50bae0c121dccf571dea1cbc1dc87de9deb01b4035856f1dbf16847c24ebd8c0619d42f283089d17166c741c39f1e591f9605087b509561f92722c56704810b0e15482c29c0b13bc273480f8382203a533c0d714cd20ee277883a83fb167c0fe47eb89da1faa6d6c601061e3bd26bec0611e7535e60308fac948f06b47fa4a0987de00f403a46d994120f8c74d86d9002600145234b6d81122db2482cfed04fd09e613c83568b6f3ad4482862b0b6d336602b83a89783130c5e04b898b5e16ca0eac51b0a46075474a4b838126139a54bce811cca0fa460e494181d23d7248cc531073a1522479cff909cd05de06c817690eb3d442a847ef9e1602b2345c5e50bae0c0a334cf150ca1187e2f987ee896f15942f444238c0611d47ec40bd817a13d421183371c0a3af20fec5330446152a0d2c1fd04dd02f605e852f0b362fdc2118fa9044a0ea41bb8027005a2b9c7578223066e38142f6861f152e2eac137829d0a0219a425b87490349187e05e852f0b362fdc2118fa9044a0ea41bb8027005a2b9c7578223066e38142f6861f09e63d144788501096e19d437c8a8f05f616b40ed84d102cd19d63018570896f180c37c82e90ae1046e2ac8878817b166c2dd8423066e381405e811b096e2eac2808423066e166c33a44b78b3617b4567887482370adc25b811b09de13cc479868b104235f2345c59b08461a2c11280bd096e1e6c19b85490bca14c47f989188d172b6405ec4b70f36108c19b859b0bda3abc3458225044614045b98ff9017a18bc25b8423066e166c2f6868b16e614043cd82231d5e08947fc80bd12820ea41bb838909de13443a48b828d17108c19b8e050b3617b45c48acf0d152e2627984ef0c3e166c1c484b70bda152c2f285d70a62283402684d10e920f3c5c1c6c71fb919d62f684d10e9219d225bc423066e381425b8bab1c0a108c19b84b717061a2c111859b0bda13443a48b89053a140433a4b8996ba23c25c1c4b708462a5e2cd8e828d17166c14f868b0a9525962998dee923336bc4f548f184de0a7243ac59b053e153c345c53304dd198e08a8426896f13cc3a48f8e891309bc14f442388462fdc25b839d0b363ea402c852f11e23a2c11381fb0952122459944b79ffa108e211891911e1108e21184b711e212a408e8af8896f1d24478442384fe046c47884a91d1612dc4b28422896f12dc2cd811b0cc512de13f811b11e21a2c211c4b710ea108c5c448f18b3623c47d48bf719b23b7c78e811b11e22fdc2cd8fa900b2089c2f68025005638147458cd9152e28dc2d68e44952f250454b81e30345198e51b86630b7523c608d8cd911e217b42cd8fed1f1e2e2478e8423122e24544678d79121523c666c811b0b3617b47f68f8f171236b45c188f09fdb186c19889409e3b047478e4e458b3616ec7818e449f1b042c78e4e4583c6141c28f48f191b6218c10a8e2911e136b67c688ce99b336b408d8e8b0b3640345fb8fa90712083c7228cd904fe3e3c8038fed2012230c45688cd08b6107421a4423970623bc43188e3042a1074211500d84fe046c7c78b89200e2e0c8064e459a1e113c722500d91b23aec4735009a0122e0e19e8815059e2e0a804c8ef11ce238c20e9008a01709cc4d1500991b2116c21a5007919e22ac7c6cf8d1ee1401612c89a29fe7024475244239fe6108c7b888ec9fe722946d988ee9713229c45588cb119a0cf45c44b8390c6229419e8b829f1b08544364dad9f1e046c7fe827f0b36))) (q (q (ReplayFast.packedGroup 6 0x1f3a5f3c33d0c691f1e12d87c697c7176c2f2856a8e77132c209416d87d205b2119cecf04650dae74b8cba84af318c69b818519a108ce119873b04a6095412680bf0036024401582570ee23ed429388010596089c6d182ed1b61095e39d823304a63dc2119c36b0466095c2cd8bb9819216bc2da42579d9e095a400c0911b85095e05f809104ae0b2c4008dc30ee120065dc873b04662004015824117c6373c1238f7097c7024c0478559190237442178dd297731cec119825706d602fc16588010afe1e742cd802b048200a400d8be317ce2ee40aa8f1902452f9e0478091066e0a7c5e1c20f1ee12ee611988010e2e2ee40ad84129773023c5dc8bc317b92f8e047815702a2067438b8bdd0ab2325465e818117ab06146324257900a3ed463887710eaa096c18587550e76006c048802b044e3f9a119c36b1d42083c297867517aa0adc119846704ae1cea5eac6031d42083c65f8bd51d9a3dc43b84be1844e17942a54bdd98ae33125eac08f0122167c5ea4bd99e4605f25eac32f053925162ed8be690a730a429d8c348c2313ac273436b8c220dac30080bf00363b0c041436b86d618423e3c5a31bed0dae3fb801b012200ac39d85791002180c402836b0f8e1e1c7da8c7106161dc41158755042e20de12d8daa8f8f0cec39d80c701220d3c1a682d5065220543aa436b900a1cec3fb808f0122149c3b8836b0f0e0cf45cf87c7052e1d5415c821704b636a23e3ced10f0d0dae04885270ee2006c0158c7104561d5466a836b056e3ffa1b5cc710eaa0c2c04885270ee2032406380930f8e0dac38b813f03d6313c181850517a91fb61ec85b28c23184406387ed106e20043b48ed5069a1dfc19e801b0056090439b822d17d6091c5f048378fda184441b8559128a15e439d80c700563b541a682410e3e214c5f54945818e00ac3fb87651daa0d343be833d04822faa3f6c611106e006c048802b05aa0ca411787ed0ab225143a58cd504822f624a2c8370ab2006c015822f0c2215e401582410e36086c5ec47ed803600ac04882d5065208bc58c80bf0fda1d3c10d82410e6e0b2c5ee8bd8918303242d746118c06184447c8ecd01261f74402841d182918464a2833b0126230427485d90bc615c417686111efa1f3a460c945167e024c27584e70bb2178c2b882ed118218443fb873b0b0a1e725edc183039d2f562f384e90fb925162338944967f0324063850490a7006c015822d01220cf43be87210432214a4a2c0910a4e1dc43fb801b00561cec116821917c2214e5ea831517b520de41b846710a6201247cc0c9018e141a429c09318161fdc42988c111f21e741c88c02906f20dc76787f70af21cea47cc02d00360ebc20e8cb50fb92306016801b08263cf420748538192031c7cc48378e6e006c015824117da091c1168be28f9b167c1d28d5c8e0703b478d410d85a6043417045439d82146a0eac9c703aa2e9a1b1c3e315c107561f18b8a814302840ea836316b1028646085eb0ba21c0c05087cc86c7150c59f8363056e07142f7883706ae23e241bc543167e0d8c15b81c50bd620dc25c8357120d20de4608543167e03cc0ab901110a612a441b87c103a625148064b3f8a86055c7fe885303aa271c5348b3f007203e406f900ea02323047ee500f80ea193c794812aa01b172c2e98b67145e0c227fec8c10bd617bc7fe500981f204aa11cc1f1048a08e27fec3d50e913f762f585ef0e91258e4ab8219110923062a181df12c6075476c48538a8607540a08b589067214c41988c08a873f7423f81d50bda17ac7fe84b9111e25b410c85429ffb07547fe4f1f9e3e221a7fecffd0952401e31285229ffb17ac76c89669fdf171416f4fdd83aa17ac2f78ed9129125362f685ef129a086443f4d478952351c55e850b174520be2f685eb105e21227ecc1b51fe928260708a089c9f17ac2f78921022220aa4b1c5eb0bde2524088883c84bf17b42f7825e9083076c6f1482f8bda17bc41784b91081251631185b308a6104a395c6250c462bc2393cf450b65075625486250bd6188c4a289630e4e223c3958111097220340ea888692c712a408586250bda189c2f586230f861f3c4b687cd022215e441e896f12c6259c7ee85b30b5a393c6a38ba292c7189431181d59fb207523e1c4a90c4a17b431184b90b06258c3e287c315e316ec5788522928b17ac2f789451291202e088880a9fbb188c2d985ad03b525162f685ef128a160c43e4fd98c4a07a429144ff8c4a17440648b8309fd20de2f788370222250a381c5ef0f3e04443814b87893e2e1a7e7c60306113eb66fd8424944317bc19b8a209f430e1426f842a9eaf352401a4f518b3e152a7a2c45516c11be67ca86f8832b17b40ca859f14753cf61d784c107553cee0d88d349797017c0308065179539de314862b034529e60fd8a789cbb17bc30c84ed0c5d250602389409bbb3fbc1bc80ac9a7b015c24a4c699bba34f46344de589ea126a6f1c6270c4a06826eec18718d1312e0c38181189508ee158823a9a83156454940b5889202d2671c49f148d14f61c8853c8ab7338c6f18e5b0ab639da671cce31bba15546f24ce38ab2155c72e4c6d98da29bc0c389d698db06140c089da98ab31540c2818118d9315662a81871a8133166628c36997b32f46154ccb987a332c0c18ce299a7330c0c18cda998b) (ReplayFast.packedGroup 6 0x1c1c5aa471f858e007438780830bda17bc1ad840a8e3725bc2c1888a8e1f1c3c4dd4711895e2492387c2c70e1e0454018801d0bda17bc1d78f1b136210cc4c6470f8bda0b1c00e8031004600a42f789c3075e26c42168433136e263422688411e351c2609881088e0f008c01485d30ba23a540df81088dfb10bc0c38ab88def202c43746f5971e2dcc14f4045808a1bd41ea85ed0bde0e9c5bb404584e21bdc037805f07e60f741fa8baf17161c1c0a4815502b61bf451c8ac701f20f2c32d8e9b140a0a141468b2d15e63bf404581f3008a2e6a383c6f707ea2d6237bc6f50dee26ea380c0330042316237ec99307ea29a237bc6f507aa0b1c041804d16ee1bd45d383f1174205745a746f58dea0fb41f583ef175e271c0ae8b5884bf014c12f46f587aa17b42f783a716fa0fec1fb89b116f205745a345ff8bda17bc1d345c793de2dc477e842f16e904be0978d7900260efa2c9c5931b7a37641228c008b27164c126824717bd164e6d2825317d1156e0ec85208a4f253c55141ff83fe08a2281c50317da034226ac30f05fd128e32f8f390d3d0c9e1f183d7181108ce078822f809a020a115cc1907d239820c9c0bf0456166c193819304e20b2c5dc8193045609c400d802b0bfd064e115822f03261cdc38d8ea1041e200460a4193846608ac11785870326128c40087590ed22fdc1cf86f71f1d128e00d802b044e1d3a0c9c22b045e064c3fd833997863a820c9c1930466161c193822f04562d045e9877f0eea3a2c3bb432798e208ac2cd8327061608bc00d80910056089c750874f0e6e1fec3b48215106d0c9e00d802b17c2302a117c2330afa1ce40c9841d0a5a00ac2a982410192024c01685930b420f4c2ad422b84660c9c2c183390e3608ac11983270672160c00d80910056086c11787210e720c2c58c88370e3d08ae11983270b06024439c80bf06720d3c165802b003608ac38d81930126023c10d841d18f9107e27981df0d9d0ce625182330b3a09c41938583011e006c048802b045a1bd414f82b7065e208438f432780360244015822d0e661fc41938c710e96335419c876504b60c2c6d5433998e21d2c60582cd1f0d0c9e04887330efa0c9c3b288010a4e13543a543278e66006c015822d011e024419e88150e963b4414b4193864e064c19c85c7083d1bde3ad84af0eb9171e00d8029024613bc78380c9018e00b42e38e9f0d9e14122e3c01b0052048c2778093011e39dc27385e30dee171c2ec856b0b423e1411946f7803600a4091808f09de024c27385e31cee042c01683af0af6152a2e3c5490fb9107e193810b0af60c9c08582e50672064c047801b00520c9c0918e77021627643a2821b0fa617b4482841e867308cc65a86f7064e042c19c857b841e0b9219cc59b196a08cc75085510fae0e7c2bd4193864e042c119833903be064c08e8bed176a3de43d34339864e042c06380bf0052006c0918c53196a0ce4638859d03da13c4567841f9f021d8a19cc707038a1d1404c818e864f107c3808233038a32d419383390dfa1c1428787ab0e12171c3a346fd864e1c3c3158d3b06723ae42dd4339818e02fc63881ed066e1c3a193c1c50466024c0f581df09d6139428b8327003632d401683af06721ddc3be87790dfa0e54257811119dd0ce61ab82b71dbe16e2193c09309ce178c2e886190b36152c583862f05160ce472183268e1f023c59e47058e0a12bc25c87c08e0b1e8c25987aa8e031c0420f81c50e0a1f44387850f0fa11c3e77482328e0b032406384c309e2141c28d4701883e07143d387010e0e1c142e387448e0b1c1c0888f8110021d8a380c41f03be08cc5da8f8e8b8f0264088818e883f171c119841f0def1f4c2c1872c883f171c119841f0dee1ef425a84b30f1e31343e846f7811e0674383867709861f4463c87bc883f023c0ce87070fb2107c3d3457b8af61e3a2e3c6f70b8d107e088841e8def1c04119808f033a32d437b870502223de420f84af0f951c1611987250afa1ec237bc2330dee15f438747018466023c0ce8cb5003600ac750820f0e22089c3d687050e011eb620f81111ee220043ad4711846632d438887b3128e3dfc3f184a90e1713ac291470595621c122e3c08f033a08cc3858cb50466171c08887ac8b8f32d411985c70f5b1eb42c187248b8f2b8c2e387c495c7118c571432781260244193832b0c5a179c27344a3846631c425146778cee332a488c4c10a451c2e38585830ded107e20f8c670192023c2c8891105ca083c75085ae883f024c047841f198d313627884c115e930567b8871e8e9f08cc38d85830afa1d2c750874e93b3023c04889d88fbb337c11945ff844e3a82251c77d0b061c82119c5ff046632d43ee8805083a3a143e7438b805a00a423d42338bfe08cc1c587b90946118c3e74bed8192031c049900089471fa43dc83b30f9e12ac2fd84a28bff08cc064802d0bfe0f4a5f5c2ad1af917fe064802d04663a7c2ff8ec28eab023c014801b024605340d1438b8466032401687551d3e0e2c1e9475597da2fac3aa8c15012228dc4f14c158f0e1dc43e78b83867a3df23aac755012220140478ea70e2e02647da877104b631340b787dd1d4e1c5c04c8093011e024465a84eb17061ee43e785e718161dc412d8c89190e10b475884a91f2d302e1968ff297db02945f5c5a118de)) (q (ReplayFast.packedGroup 6 0x66013803b008a006407080750c9e3ca405a89e906c6273c206815b0292276c1e589d2881b0d8c4e7862513fa028439985230282274c34f89d686c718940aa813b029a27f44e985230b8e276a05ac019086610bc1b1804504e21b740bf801901c2009c01d80750866193c794859d0c4e083c14f80ff0c4a17bc20680b50246055409d814d00ae148c5598b7914ae171e39981ad025902d600c842f086618942e88a27016a28b2206c6250ba2061c0c2840d0dfa02d4559440d812217b42f7815b15122a541d380a10e66103439543638c4a17445a38b4d016b0de41b14019808a16743138027041e0a7c07f85ef058e0b1413880b5003217fc091802100ae171c4fc45ff8c4a189c0d14019829e053409b8709003205fc36e89f8803317bc091801900ae18940dc817503da27e428d844d0bfd02d6518804504e227e436e81851521009e3878027016a0a0c38087650bda17bc3b186ed13dd1d963878027016a0a0c38086250ba21d94217843306c62dd2387c027016a0a0c38085ed0bde1d8c01389f9004e02d414187010b8f171c2ffcb9108622dda2e3c6250ba20d8e76e84e3085102d6574802713be011413886dd0bda17bc217843315ca2b7c1bc83af00ae285c0c28a72804f009c14680b50b3a01b404785ff0b65009e2e3828d016a01bc07f85ef15c20f8c0528af3004e103c1b183ad142e1bde0278122875b17b42f78e4f1052160c37b4363851a2b8405a83ad0b8e11041428ad100be174c0bf819114e60ca450b80fb14320d8a013c28d011e17b42f78053075e009c2ffcf4515dd171e1468ae8875b0a340708ae886c71db456d40b5858a02d406e80d515421a944ed40b5875a02d41ea85c7051a2b7c574825f06c5171e1ea85ff16ee0f8c2e340b5875a17b42f782c5016a2ba45bb86a50506016438083ae816b0eb407f85ef04e202d43878777156627bc36e817f030e2f1c513477785061c043b2c5ed0bde1d8e02c83ae8e1f17bc5508adf13be1b740bf8187142e199602b8122816b0eb42f685ef051a2b7c02980b506f20eba05ac3ad051a2b7c029828515a2022c550805f01fe18942f685ef0ba22b9421f866500ea001401c8a17024605fc53984e714320e9c09583af03562b6c3678377016a07dc1578af7179a2bba05acae10d9a05cc2a98aef04822f3405a4665887e193c32c8f110d5e201c5778aed1ada04ac570817315e6154c2ac824115990eb6162803d075a19941468ae907de1c3c2168ae48e1f0a3457480ff15de11347af84d314e606ac2f780750cd2193c32a8a1704ba1a54027812302fe267c0bc8aed01fa04f45224665858a0eb433289f913be0a0c38086ed94023b7421689f48ccb03fc138866507de0f745c08efd08622e42332c66508662ba2332c5ef0dba05fc0c38bc7086628c21d6caa1157a1a9421989da86b7282c53389d2816b2bcc57b8ae1159a0acc12680b4825717b42f7801f0cc904262f68627058e167433c8175011e316a07fc5ed058e007462e870f021203fc1d6814d022a04ac5228a7315421a7c06e8e9b0caa01146ac8f1b13bd04ae2f685ef06b61c3c01d83ad021204540a680ff003a0b1c3b1812b0dda094c5be476381ba035478d89da825717ac1d6810902aa053407f870f01ee18942f685ef0ec60fcc785864f1e52148c399812b14d2094c29d8881114212e444b4763875a04240aa80ff0e1e2a540228a630d423c2a3aeca690d3e2a6a376ca890dca295a1d6c1090e1e007416383ad01ba035455586ed13d10eb608480ff0e1e0b1416385ed18ba2b5c01d8777004600a433c877d087a01bc018801d0bd617bc0b38b4f0ec60eb45a3875d07de1d923bec43d022a053c0f68b530ef314243a78b4e8eef042407f870903822d52384c5cb0ba60c0a084c5d30ba21c24084477581ba1da674d86550eb7011403a47079c8a16ca084c5ed18ba008c0148679006200742f7810915d22bbc22683af15ca10b456f41098e1e042401180290cf21d6c21e85eb0bde00ec3838763008a01d43b2c6590d5e169426847638e1e01bc018801d0bda17bc2ce8763075e103a383c2c70b3a1c1c5d1476388a616ca3aec0451e151d6e07080dd157a056c5a7410982121c3c03785ed18ba03dc576803b026605945318737024e3a6c32a804500f2094c5d74737816e02bc0da8a0716ca0bb458541098e1e12a42f68c5d004600a431281090a12148c28d8b6108a210f439b81410eb2285c518803b0e9d1d6601c80a10e9e2e0424f8a5e8e9f03845014737895201bc0998164821301bc39b85ed18ba174c2e8810902821d2e56b8a230e8b1ccc050473789522fca396c72d0e66291424f8ae08e6717b42f58733129a12bc4c1821911351cce2f685eb0bde12ac25989628e5b17b40508a171462284c38fc50b1e3d1c3e163870f004600a42ce85b30e3e16b406881310e5a007404185b302621ccc01180290b96174c2b387370e561d14181815102ae1c1c3928bad0e8f351c39c849f14c91d16011802913920bb45aa47398bd617bc4a188870f86259a39bc1310ba617440a981088e6706a42a983d501ee2e9c53481270d061b343968567171611041e183c1093e0dc45d7840916f91cb62e585d30ba20c140a881088e4b29645c28a29170e028238fc59d0b6600c438f872188a60f4a38fc2c70e1e167438f815d02a6) (ReplayFast.packedGroup 6 0xb1c2ce83030256007c023824102770a7c2d985ad04de0d2c084412b82ba071431280830d9e16cc5aa89c9038213fa07fc04b00e5029604f8019028e04ea04fc1c50c4a148c052809f008a03fc09c8b531fba01fc039874a81ff0714052809f008a03fc2e585d30bde0b1c2ce81630092048c03989d9060607140b1804901060644120812b0b6619ac20541918c4a148c03585b30ace27245a98d4714a22d645c38738813f071404f8166814b01140e280190c4a17b417880a5137e058453c899d0a4626ec399871e814b054402282f1014a28cc0e28190814b054402282ed05e20714138819714c602945b283cb050a0a3433d8b2715da3d4c0f986e11529065e0a882f10323167431285eb0bde148c3a4807f00e61cb433585b280e717b431840458032172c2e9859d04e201144d08aff02a205141848a1b1492196c4f08b0d101e16ca022c019008a01cc04f813b829226a204fc069003204d4084843d038a17ac2f78271137e401c3a483d513760394285845f13521b4c09d865d1322299c3a2898d051a2672039c0450272051451181c5008a0b1409c8147200e05145a981c50c4a189c138874515ae1a9414181a713d22c5406b818714ce00fc0cb882f0cbe3d941358bc90af231aa022c271008a0644039809f02ba294432d815302ba288a04fc15d13d101ce0c88073008a03fc13881f1041a027c18389f114b2196c514430781ca01e436a86d31e7219741ad8221835a127c096420d8bde0544024812302fe27a45288b49169e06b42858001147d07c62e585d3014a0544182419180e6011400c85cb0ba609c44c989b3131a0c140d680d70cb626440aa89bf093e04b434186af137601e6220850b07be117a039c045003218942e585d30c4e17bc163859d04e201b4039830900f2264c4c6865b13221d542d981719392270a03cc5d30b960114039830902a2057403c40b580420f3203cc271014a07143128627034e17ac2f78523013e142c03c89d31416061c050882d095e210a03cc1c50c4a148c05a806d058e167413885b31472064c4e48078816b01b42f682c70b3a09c43a2865b13be2e7c50081c11d2902964fe8a630cb628ca04fc9f91462196c52f4079946a196c5004045838a172c2e98045060a174c2e583090b3a0b1c00c828d00f20a1404f8993134a271c4ca8247060d027e0a88de30dd501e6036808f0b6627245774045808a174c2e7828d050a08340e2801901fe18942e582710ae20294039830900f2027c123899d15c22f5c0ae880f0d9e1d1c576409f838a027c4c989a5137626cc0d682ab01ca11046a0409f811e18942e88067008e2f5c0a8815d101e00d4367840b0e4a0de43968559172a1384593869d083a224a03cc9c7165a29a45d38b8b02a2022c15581ad01ca11040138a3880e7172c2e98304804f03e46be4019813e0374039807905de0bb400c8285004e00ec13880451e16193c3288f291e2e191405a8a0704720acc122855303e209ac1108b2d0ab214ec5988b1f1636114c3b540b594921a7c53b409f80e601e4176809f00320a14013803b154e2a94122826b1e2e193c1b14079813e01cc013803b016a05240aa8171155e284c52081b501f2049c74d8655008a2b1c129807882e305c403980b50292064452980dd004e07cc13880451e16193c7b586e114790646013817100e602d40aa827103220374013803b0ed20f2a0b8c073016a05240aa809f00320a14013803b149a287c5538775079502d604f807300320a14013803b0b8e17fc0b880b504a62cb20b8c01900e6027c01382850b8e17fc13881f302e2037431f4171955e29040b88a6e8c7f0064039809f004e0a142e385ff007618fc5298a850dca094c5b5463f804e07cc138863f14c62a540b8c1710d3d18fe01381f3007609c431f8a3d0dc21aa47ac875a8c7f06bc00c806f013e05842f780ff0dee05fc013803b0c7e303c4d7869304a63ce43ae463f835e009c01d85090e661da409645ff82760bc45098a1f144a286c06e82ad140d171e04f807300320a14013806f0c4a042c0b082f10b8e148c3a245c795822c9c58580dd03a70aac503409f80e60064142808f004e18942e585d3058e09c40a6815b0282027c28481d903a60ca43b68309145e10f428d84510eb2298c39b8b65174203e40708b27081b022c5f541d3943e282c0c8ca0f03e61a7c33d86811ea619b437081d2813f01cc0a0815b029a0064142802704e2027c5198a1f14161ccc0f9819102fe283c34f8b370d020c5433681d3944a0bb45158a1a83232fd40d481b9141e04b451281718cf63d4c370409f80e605040ad8019050a009c01d805f04e21d145938a63011607cc07c8737024e19ec7a9863f013e2fd40dc8a950dc22d9204fc36f0bda17bc04f83af16f20dc41b98b851dfa2e52039c5ef01fe00640398191050a009c1628271162a07cc511840d02fe074c54080fb13ee2d0c370817113c910360398019011e009c01d82c7058a10340a18667036e2d4c21e877903d910362f780ff003201cc0c882c7058a01bc0b2840d03da06ec5aa440d8a2e2d520c8c1910ded01ce013807304a62d62039caab01ba009c00c8285162a07cc01d82c7056e09c4039864f0ca23dac3228221081a05fc54086e103560d4c323440d94fa2d1c29d8b5886c7011403c40b594f6293455380dd0dc9))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2c4621817304a630a45b9816b0aa630dc1f48c250d3e1a0c74d86cd0caa01d4004861d187505ce5db80dd02e630a401d86e5184905ce0588c43176e03740b58c3707d201ec3278f29064102c65db80dd016230920b5c56716e502c60588bb70d4a03f404481a9084102c65db80b1055e0ad41548c2d186630bc0de8c23184a05ac614803b04a61b920b5c34b16b9046e77e8c38816f114461f4033838230fa012c203185a07ec614802b004a0abc6218571055e310c1518c2f016e00ca037c06f00ca110407081970c9e3d647888f1702e6046c611816b18560bb45c78c330e0230b20b5c3e9049a15640b5411b80de065c3278f1102e60fa41d982f1029230ac209824d0235065e1f180e11e3a01ec7858c2f049a30a461581fb05e21c1c6114173976e154c30e817306de065a384c44d187d1c1e07083e1032601ac22082ed05e60ba41208c330aa606d45258c350e0e30a4785864f1e223ca430e8013024d1c1e0da89d1139e17fc02c822701ee0a0c2068c2c8e0306d432246fd98460b1c07882410aa61bb404183d50dfa058c6ab8407186a30ec61b837108820f043648e9b06411bf6078830b02ba0f6461e82c7184e30ec37b8707186d1bde072822100f21abc34146ed858e309c0788c41032601ac025804d10a6270461a8c3105da0ba46198c3b07da0c2c0ae807f05960f6461e88f50a1624c419e852111aa3a54197867c8d9701ac17d85e906fa041c23a847a8d730dd41e043cd87aa0fd41e683771869172e0d681af1846169617e8c32816f022c2b38c3700ca310406980c5018602fc05b8bb701de1a7461d8c27185e1104151827304a23bbc15f86b90d5e172a05bc567186e3104069803b07d2094c03b864f0cae02dc35b8c2f054609cc15f40b7987602dc2208443186e159c62140b781e6309c61d80d31e523c442a9808b0b4a30dc30e80130d9602dc1568c3305fa049c61146cb80be053435e45a581e6309c61d80c5007631041fd853b0aa6083c32b86590d461abc620825307f6162c403885314fe30f20e9cefb00ed00ce61d86cb01a603c45db81d31856169461b8033048116960788bb71876034c06280c307c63c2c61f86590d5e16942824033806603141e946cb887e110461c8c75186d1aa615b81c5010203d2353cf1d18811a962218c3a8d3b019c07880d08ccf06bc15386bc8c8b022c1568f4a8477191432f823b02830504618465f829230c2322cc3b028a01a4220843f088630dc61c8c4301260dfc63a867f0c8a180c2b3807f1fa108ee5db816905e230ac11d8647849a310211dcbb7016610f461e89d1139e05a417a82eb05de30cc61d844107f230dc03d8fc70c9e154c78b823a8c8b10f40498441088630dc61f8c4306fe3a7c04089c88c7f30c41788c2a8bff0df459a45cb835a308c03c8147828e30f22e3c559188116ae2218c42852f080c0fd829701e20f643358a37053d1536019823f07a5081e1038203185a083c06280f1185e0a5c13985ab080a31042a6885304a221522d5c0331d3d15e674f80c5010515c64e48c3e8a77038403b44ff81ce117a270c2f118610d8e2268fa086b70bb461843218d3e309218fc405045d0c1e0458e5e858f055c61842c3987a0b060ae8c3084db309c135c1bb187d099e0c98c408463155c125823104ab02246124231854a018c118831f1dde07bc0fa8c2904e230b4133826d064220c2106cc2701ea06bc4e48c32801b000c0068a1483e301ec5db41b9971e30b200ac3e1037207c400a82c304aa2edc6188157184e092c61582ed186606bc07382a9058209c422080651e8e3d2c045820c802b005412a824b176e30c4615815705da309c130c351186500562aa83e10552039c2208065002a0f043658f470d461a9c2c5858d0b562a7c1308f4a802b0aa4073855507c21104032800f002a0f0c3658f470d463d2c2c6826186823b4a00ac00f0552039c2208065002a3d2c2fd83410c6d00561b88c35002a002415480e703e20afc138855507c23d647b286c300ee08dc2c58bb7185614e40268261185209cc106cf43185907c61f086b31e8e06e6594836f06ea065e61c8edd187d0646618814502922edc1f38c3c82e3309c0a6c1ab184904ee0a28c3082573674489410995d22b7c21989de81ff240c0888826814b31a466b40a1813e33dc2188c3a813f10cc022c42d1871006600c8045013e266407f814d02b605044c889bf1326028424f89b3138601b405240ff8032027c4d440a58376029204fc09f00ce01142e585d301fe055c0ae814514262b0452081970142127c1848ab51586070405240ff808a2aac07f815916a503fe04f8a23008a2aac03380a1027e011455585cb0ba62944181849f03722d245aa80a588a2042204fc04502a2052c555404786e22ca2022c1c5003209c402280a5008e264c04f815f13220bb432d83cb135a263433d8285051a3d4c4d2899d03e61b844ca409f8032011c05289931376027c022806b0b96174c31382c70b3a0554181812b02761bd412080ff006610f41e9413b847e1c1a095c5cb0ba6029400c8047013e05541818993137601140358627058e16744d9844101fe1bd411f812b00aa296a095c0450b3a189c37a823f00d604ea07fc1ad01ca023c14289a5132a022c07e8d7d055e05c44e54047808a03fc04f815d014a01ac2e585d30c4e) (ReplayFast.packedGroup 6 0x3bba022c04b1f4d00be01780151886114c620819300ce004406840159882064c033801d002a155c2aa8c2b186e30ec0228c29009607ec0be8034808b310400a8555186e155c6158553008a081c1204045988200542a98555186e30ec2ab8c2b032600440228405186a027c2258a2e808b020c59280b4802b005461d403385523d2a00ac2c3002a1c340318c3718820f8409d844900ca064c1638c2700f21b543578f4707820dd461c8c3f02e2113401981f6802b018c61b8c41002a30bc07883e1027611242d08193058e309c008856f145e05340228c35081230f403c86d51e8e07d41e0416b8e1230e2022c063186e16842b78c410326004400a8c2f01e228bc61f844d008905366208015185e03c4376808280c702dc620819300ce00740318267185e092c1288c2b1852012c0fd803506ee0e0c67440639882064c00880631856212c61780f1145d018e1638c27029a31040c98033058e309c1338c2f02d6018c36f8c330d4a08c2031c0631882064c033801d0d661ac47b28a8b046e1ab461c81ef18520dfc025803482e70a9422083e10ab213fc36a8f471eca26f2097c441035a0f7c24f8173001e04ba0b9c3df02e508d6227869c828f0b1c613850b028d05ce0d6849f02e5080622083d70ddd074622883d302fb0ddc1bf836e823730ec011cc3100130bc41768c23001230ca00ecc2502fa308c0d88089004630dc00e80f707ca30ec2208d7c80ef031474f402f8102046c61f4023816e00c474f83d5049e3a6c32a81d1176e01dc6158023185e05ac3534023805e111c011407783a22edc1278e9b0caa1a0433683d5003a080403b8c2f0166008a0e8c24f0d061abc1638405080e309c61d8c35187a027c0e88c2f004609b42d5407787aa0074323823500ed08061248201046b001c11a424f82fa308c12784df83623092127c17d184603dc093400d849a00342ba402382fa308c00e80f7004600a400880d10d3a034c0798c3b176e309c0d681271afa3a6c0018655049d111e3528e451885108662084b71dfd0c5625b8c4082fb05f4183cc3305de30c2131c0b7186d07d661f8375089a30e20bec1f50372108479181f507ca309419d84e11856041c0828029005e27444e784470aa6157461b8c41096e098c0d9801d01ee00c418a830702fa1114269842b187112de008824b049a30bc34e8bb6888f16bc0fa442183ea0f9461281b309c230ac0318089020e041400e89d1139e238461d8441087e30dc61c855d18e907d60fa83e5827630ea131c261185907d662184e1185607d42ab8c4083eb30940d9833b09c230ac0318105003a00bc1308c2d03ea0c541f286e104c630c41388591028a30e45db8421060e09145418c28884300c421e842487cb022400e80f70d563d4c7918fa502fa112422384d3186e3aac61c426184de3d24134412d8ac215a42f4401d84c2007462182b502590cae1958128803b06e400e432b9d3a19ca00ec261005e00741378c2d055a04b200ec02900460984018801d005e27444e78daf065609041dec55f096d0cae00884790a0e30fa14bcf491e860caa130c023005200bc0088c2b054a0aac6178c2d04c219e4134426198560acc106cc430373115461f400b8c0608fc2b64009836a018409d800904c2193c7ac8f111e52049c0058013041a310c3358c370882187432285530371098609d824f80ea0fec6204009836a018409d80030012001401d812718521a0c79c8b730d9a154c30e8c370ace310c106c443056a3d2a100c2490779074609d81d100f230da0e8cc3f06fe0f5428584a913a2273c20a84ff0886310c79f8eab03a2137c61487210ac6080467441d1838a01b415b8c410326093c10681d0849f31041288193041e0f540368405186a214c1278c330d522722127c6df0d661b0c2c58553084107460e282b7176e03d412789c904c20742136c45304cf0044133869c847b037403a41739af20efa08dc9a706fe0ddc0508c348163080c291403380220aa434e8c2e802330ec0088173186e10fc08d4011806630ec09d826d052e02c46158063187604ec12a81a905623d2c7b2823d002235f209dc0e101ca04ea136c55302e630dc1368bb707ca101461a8173186e108663a80a087cb05cc61b80cf07a10dbe5a28c3884db09b4620417382e60a5a135c3d7138905ce61d8441016230ac0d4826b184e039461f81c11866309459d82b102e50b0636a845e852f30fc0df8c22806700cc619426d816230ac1268c3f016230ac0d481bf0382308c6f58c32840718a42dd416b81c6037c09dcc27058e2eda058c13b016104b61ad8c32816304b416080b0825b09b40b58c228163033c058854d025a1bf42dc40b1858e058c61e8c23186e127c17482ed01620a5c1018f4e852f30946198c2d06560c5442c413b837e30fa058c297184604ec0584297852e02c2190c6830d9a0f0a14bc297018608fc09282c7184e310437e8c2f04a230c4614804b12f208b40ae852f187a33a42028320852f0b1c61380c316e609046148c4104a230c4617815d06160b2c61e8297064330dc37b8c3a816331040588c3e825b0c8409640b1837e06ec61180b1184d0c866208135184630fc0dd8c27058202c2096c2411882391461b8553035230f41f281351846127c09686830d9a0f0c0cbc441187505ce0448d7c82d73104058cbb701ba)) (q (ReplayFast.packedGroup 6 0x2b54112855089bf07f47db44b780da104c3b944898222236a225ceaf0cc9111e2f282d91f6d10a647f85a31201108615882ad1b8d0f960c08fe887a3176c2f085e716f609ba1e7ce711cf210bc65642058bca176c26283cf07a2081459943d187a2130c26284c70cfe3a7c228838109520f947c884210c9a3aec49f44219ff631fc49443e59f2222dc4c243d180da131474f80c90cfe11441c083cf098e0f44210892b125a24bc439858307c910865fb83a51f290f462628e9f0cfe11441c084c709860f444ba838112e610841f2cf851cea16441f28e008843161c44843d1898a19fc74f8451098e2c747c8838112fa0f4422d8e6d0b2237fc1f2c2d504dd0f4622d8e7e879b045c08f8034876f04cc37c42c383560b0a1c3c1ab0cd104be072812e80f3039403c432787c20c9a06fc0df1e3905de0d9817684a3131412841718b9e05c20a0c30f028109ae220826a846b024c11a4385811e29d21c1c0d51ab1067e162819e870313b4569437f85b23f521b7c59d09110d6e2618b0e862b037c538430785ae23f2182c5811ca10bd61bb838109350b1e0758a7c8587035c5ed42b383623c22155c0d91c390a962ec8bd0853716b41e38a8e82e3175c2f285dd02e109b61db8b1709ad099e2628af484c7167451042558b9212042928eb681eb0b24583409d8102027407a425388e2205a0c8c3350321094608f83a10931093e1cc8494849b05bc26c42498216068211dc5ed1bd908e62f787c880c70ccc03142378bce0b5c47942318e4e16ea106ca83178d081e10c82019fde14fa023c065008d003e007856c83eb06fc28241f188821b620e9c1ad039d07462f282d905ae3c9c7b941b9812a09d46424197943a3a7a0c8c30b17650116141804482fb267c77c8808803b00742208f6c82eb02fc06381ec82e70e5424340238666008a0b8ca1d079d05ae2278660808f011c224864a829b16747974147870e10a20a0c4cf0c2d04ee2ce85bc82370cdc0d040b983d2290a05bc59d0b7502d6049844d16bd0286196836680df17642f3830280c70b141b2403b80d600ea019c39f0932178c7b9401586620052017c583110d005656e80151c09008e2ce8e5c802b19f46f8401183821412007c5e50bae0c02006c0e3006500260fd8b7304523f0c5fb40078046003c5db801501a6002461486bb0cb21abc0038c3b017603140088c4107f605c422f4009800e0a9461782ab185a0a0c1434007800e02e40048c23002a034c06280bf001e2edc00684211855003661d8197186e110c61f8c430ace0742003c02f000e0d6c61540078012308c12a84df001a30bc03780091846005406980c5001e2edc02f86bd1e963c94337864f1eca001c03d823707aa0eec2a983d1186d003603782550012308c00a80f3184e06b461d80d3018a003c5db805f0d7a3c94327803d00f600340318c3480df005406280bf0629018e1f18c3d14fe30da017c02f004730ac0118c3a807707ec2ff4023801e008c5db402f8012308c61981b5002a034c0078bb70c8e37aa006c3f900f5002631f8009186e171c0068c2f054a003c5db8249001230dc11d801501a6064431e400d860e002461b823b09c230ac2e3801501a6003c5db82b101e6309c0d78c3b07c60032004c65f187630f411d801501a603140078bb713a2273c1fc802f185e03cc613816900120bbc17a82eb185630cc7e382b1035e154c006c00d188100be0078015056e050407a4015802a310200ec3e30a7500560078bb7016a00540c980110aae1564621829b186d00560078bb7002a01ac615824d0e6a007400a4025847200ec0e9401d8c0601b4035894500d20c1461b800f176e01bc61d40158326003c5db801d002227444e78015049a094c6158c29186228bc0fd82f3087a0ba41f285ff186a00945258c36804b30d422580a0802b0054621800f176e00440128063185615bc0178175185a0f945fe8f170c9e01ec0078bb707ea0ff461a8c3d1ada30fa031c025002a064c0088a2f016e30dc5f18c3b001e2edc1f48193003a27444e7813b00c630a40fd86030bfe30d4100803d0d9a196429d4025801e2edc01280b5823630aa04fced70481018e0078bb7007629b40b54025802a310c0078bb700220acc0178175185a0f945fe8f170c9e018c61b84490049018e0078bb7079a003c0f8402f8566003c5db843d07ca098c012c3e90c7900560c9809e801f02d40318015188631040c98067003a27444e780f1185e30ec0a68c2b0aca003c1288c291862012c0fd82e9006a0ef42ff838506dd003e0a68c2b188203c46178c3b005e30dc1f08441058e309c0078c23028e13fc36b86b70dbe1692007c14d185631040788c2f187600bc61b83e10882034c031855300ca0b1c6138067003a06b40b984ff0daa1b5c3688f470d6e0f0410086df001e0dd461a8c330d7a30e402680251ff105ce062801102e314242828c3e829b00bc61b8c4118760f8422080f1185e034c06280630aa6064c1638c27096e0a940a6817280c700bc61b8c4103260b1c61380631856156405a80c501a603c425b8c2f187605cc152844107c205360a38f9b152502d662080151886064c033809f802206e406840639882064c1638c2700ce00445c78b730b9630b4614806301a200541064063811600bc61b80651882034c0788c2f18760a8c13982510882) (ReplayFast.packedGroup 6 0x360c24f80d9054e2db4222812f1b2d03be033804b080a154c20483d5038a172c1108295033a2e94179827506420a4c0e6814501de291c4068c9b1c0e19ec15c8fba864303e41ea81fb00120a3c116827107362a3c32d8363193e184c65142f3974a071420484050096019c05d8d0914c2349c6228d25008a03ec03280d7025e346450c84451a550a56040829502f616ea149c0b301c6382c24f832119c503be07c8409044207142e58553080a0f541a881451c1603bc1de832b1c1908860e285cb1c9634bc6b881810442329c0bd8e1106a2038c0e682758d263ce41e542218302035c01f84a3013609c40044145828a127c1a88e0a817707ec6848d1d188a34440d580bb06a234940d4c2ed1a410516692849f1c8d03be68e8e111c16385c671849f0441021607780851a62051471d40bb830200fc3218292810b012c0fd822d085607ec120855f0aca103421280ef009601cc033839b0a8e02140488fa3088e16f43658d2d085e311c1448940810b07ec1208553081a10941ea8405017603bc17984410352023c0428cb91a5a347c68d8d0b188e1ae4073803f04ea06147cf86c4810b07ec1208553027e0bf40a28df5089236147078e0901ca0ab4042444981ce0a8c71a8085811e021422080650d723d1c7a5842f193a06cc63041a98a8e0e6c21581fb0482157c2068425080a03bc179804b00e6019c2238f2703520bf408380ad1fb506a61cd82410aa6110403283d514d634b468f8d1b0b7a023435c80e70546342c7a38f4b03520af479d442b881a16e2212c3bd03f6151412043bd86f2012c03381fb1ff2024c0398f771f2a0ef2206c1fb0096019c5b98009045a1514147839b081a0d8e30e8362881b03bc2068009051a109409f8c47085e34b2212cc77085e3662206c0bb009607ec116839b001209c45b985450aa60a341ea8405081203bc179844101ca16b4212840d00f2117c6998e810a1207d2206c3d50daa1b4c7a3865d0d7233e45338ca485e734a40a28e2c8443112419040ef8176102420283d5009601cc0fd806701de33f473d8e631752127c804822d0d06151c36686731cde024c7fc8447077a0496547824081df07ec120822108120f540338553024a110417986830d9a17fc1e1849f1b3e3a0407780b485e702ec204869f199a402424f8d76824b15142a982210176102420283d5009607ec0338b8d1b2a33d40778157045a0e6c2a381251ade0d8c0d8869f0d061b3417943638126113c21584470b790bce07c80671cb639a422a82f303762a1c20680db19410bce407842f1941049630181250122111c18189c91cd1088605d8409080a0f54025807300ce06b4179862b1f462e3c2a985450abe08841e586831e721b3434983631cce267c0bf818719420a2479843638aa6024422085ff07860de424f8fdb06c63a02110cd0119ea11041108631893e0c82315c3d5080a102417981c5024a02ec0fd804b16e6154c2a2822d02c60e6c17685ad084a18ac68086f719e918ae07281ad01f20f2c74e840c8c3b113c52a440d8bfe37e47248e5b087e10322ffc4410c7d151630180bb081210140258a8f0bfe15ac31485e30a6a125c1d742f387aa101473184091cf6127c05d8cfd19c61a0c36686731cde2ea40e281250096019c097c1fb1ff20b64039822d02c6151417985e908f2260205dc0bb02a238ea05dc0bb01ee18ac31881ad081210141ea81271e721a4c0978e671ade142c4cf82c302fe328407489e6825f03dc0d681270d061b3416c804b03f6110412085530786127c5d881028177019c0fd87b50c6218ac204840507aa012c30e8b730aa602ec7318e6f088a191a05dc0bb010a0544318862b08121014072812f1c5902ee5b98553011e18c43158409080a0f5405d86470c7a398a323c63f0d923a6c110869f1aed18fe1e186b9093e39ca31ecca1085e396a097c1ad088204bc6be80fd1aed040e081891b045918c609c81511a4518ae0a581511b151876793822c8bff17fc3004613893e0caa300c04b0c6117fe54784051e5917f629181bb0a3517d62468e908bc323ec291454f978e19942a745cd861e180430945cb8b9606c40d681b51a7d172e2e581ab036634322e5cd071a09171e08882e48b7b01ac01a824108f2246a1dec44f0482198423c83bc8b5702447494381812e0e022d2c06700923d5a2c8c21510c5162e08a819c8ae3022c1518f4a8ad318a47c544e18b3e13840fe8f268ac7176c2f2856c84cf18ac750828b0b750956315862d066e20f41338835065e208c2b188490ae215a442685fd08c60b3c12a45758c5a18ac2658af08ae31c4c38b84a909562bc44214569866e158c424832f066e208c3158bc31f51158e19b856284cf0cdc4278337065e208c1338569107e193441e45699f1a3e02200c2d9084d099e1338337080221242b1c32f10460b3c408821905bd100619b8843107a18ac741882b07ff12c475d4267866e21341338337065e3e044114267866e210c1978823107a18b40858267066e20f40858af9098a20ac1dd862d08e2126c1c484a904e2116c21d83ff080215fc2e642678bfa210c167883f08d6158c41582671e1a21222b1c4b11d9515361bb84948a7f17d42be860889131224411453b8306001a091c12302c113862708548824700c401081228a4b14942c1858711e91496432886689c3))) (q (q (ReplayFast.packedGroup 6 0x23645df887a84c7098c13f442b8afa24e2212cc991c7610cc7114423830a1b72206c40d084610bc2168c8e8847387c2198c90881b324c71884311c41015e27a8497093a11cc02b43cd908a3f2a02bc05707550ef627a84c31f150ee62fb860880bb01742d5404580ba0112042c05d01090ede02e83cc876b017427043ad80ba15d21b7c05d076d0dae02e84de86c70174223423780ba08da118c05d0461074602e81d0816b017405a435180ba1b9a195c05d1fb50c9e02e8ad486470174281432180ba1caa188c05d0b6d0bf602e8f4483b701740ed42f380ba3e52152c05d1e4d0a5602e8b668527017433c428f80ba2a1a0f1c05d03c509d602e89c884c3017475a425780ba3a52068c05d01a100d602e8034845b017423a4221876202aa0fdc21b0b8d07862558480839b13347c541a98b0615dc43c40cd86622fba035c921072a24ea033c4b311a1017602e806b062201ac03380cc818307ac1b3406b80d61e6c0d4806b018106a606684f100ba07ac7e4417b9b8a30741228de8825b11745894067899a019a034c3b11eb9019e02e806900ce07ac0b3410f89da2ab2065c3311a8501b619b829880bb0174035c06d00ce1cec066405d80d60c3c02e879b0e46032c02e82190f2608543a0859f041e3ea408740cb80d60c3c3cd805d0e46032c087c53f0f2d032e02e86031ec21e4c3cc858318d501ae066806b0996043c035c06b02f61e6c02e806900ce059c25481e080d701ac0bd879b018301743c581a9159501ae096838900d601a415280c109861eba060c0cb01820732096c12d03f601a403582ff067607141aa812c83f701a40338fab02ce07ec6a884c3092204741dc8d8703921bfa0fdc4a9021601743c5846309090786565878a839b22cc0f641a9835212ec25a879e83531e2c257878882f701ac03482a50e5e1cc44b5415d89e2146a0a2c4f1122104b63b980cd0996019c25b410383c2257202bc0571f7102960f3836c80e701cc60d8ef51cc501ce59c83271825012627a849c80671314019403f8ace3a7c228803f0b66150c31481590a3d00fe74f80c50ace16e4041804917ae28dc08180731d3e031422885670106012423385b30c52167401f407d80fa0daa01fc03f17ae00244e0812d02ba02942b98c7b028a36e20aecbd702b212743a48b9302a315cc6e24145886636fa097c12f030a060c670412f800e060463940a598d214ec052412d98a235842198d64820716cc31483b507b103be31185b280fb095c0c38181189101de27584f108f501ce03985e70af2007c176807d17ae159c004830b00ee28dc191836f156d01de03985671d8201da06ccd351b4232c432d8d02813736842858e7c80ef35342e889551e8501ce33f807305da02b4174812c80e72f5c0ae815702a2002401f89c10c46189c31281a700ee026c14f8eab00e631b42b98adf15e62bb41f883ac81372f5c7a186270c46002400c82a080ef189433f84e680e728b40038431144d012e1398c7a807f0134202808306ee101403b4009809607ec0048083018a2dcc0398997007d01ce033804b03f601cc0048083017e2dcc04d855f0a023ddc116803f01de180c2a3822717ae283416a80d881df0e7421140d984ce23c204dc04b01362dca004c1fb0012090205dc08b010e02346434085879a1262022c6190bd211e4022408183be13cc08d404588ee00d2004c00903f600fe025822d0a5e33a2004c1fb048207ec02586010a8e089c7ef81fb00ce02140c986011e4e03dc02584050136151c1cd83630c06154c022840907aa03bc040815702a20bb400485cb007e036467d4081825e03bc05d81fb00ce02140c986010096101404d839b1f2a157c301804501021024039830313922d442d281630206384a097c0ef0176012c0fd8067010a064c0408405013618041cd8f95044e151c15b829d032607ec13082ed139238e206cccf119ee111406c40ef8c02019c042819301020114301804b07363e54077815706060a6c5b1410393d61db2077c067009607ec20280850326026c300854707360d8c7ca8f27008a10240778163020604bc2178abb14ba2e5c37b8b7e825f27544ee89ff0dee27ca077c1fb00ce02140c986011e4e162c0a0839f08120114025840501360e6c7ca822701ee16842a983d502a20bb41858f4901de04bc40e881f1562208a097c6390c663e1419e85fb120d03be2e5867717ba2e7422080d9196603bc19e8f8501fd03be7c2848881b318c409340bb83f6012c113828b121102ce25784b9110d00260228009196d026e0fd8a8f04590116042819303f6012c033822d02663c9a004c009008a026c0258d091a3a34942e58d11017603ec0c0835101c6250414481cd1a321a4478a89e4813704fc0ab8d20808b0bf40d44009810a064c20283d503f6012c0338b73008a0024147817b0aa608b45478271088e0e6c7938363065203dc0998d2b1a12349c68c8c45088a061435c86c51e2a19744f28a671a4a1db4688403f81de019c02581fb080a02140c9840907aa03e401f8009051e08b4547844707360d8c18181570b96366c6c886131b2d00fe2a98409080a0f540258067025e055c64981fb1c6e00fc24f8e26807f026c01f81851ac9026e1598fd91ad500fe01f867b0d061974366822704e2026c05980d90786382a097cd45157e366c6c88d8d18e6) (ReplayFast.packedGroup 6 0x7ac0b441c3898a125c262824f076d04c609881c2833f13f471e413386661674099819e8693025c2724321997a312c5ea8d3886233e74491430983d60512182c13305310c0e2f78954853b03ac14e42fb851a16e20b6c16d17e2300c1f68c0c85eb2fe45fd83e91c4d09860f2827e83af0d941b381d704c108fe297819312321524599823f040908ee19b823a85df041c181429780a201540d342918a5e3d6c1bb8b32840b0e7410242218b3e0daa059c0b3052d059617482fb02c9081629783a50971019e033841283530d8428f419199822e220c2c193054a0c9c2a44115822a2fca0a8c40500123d6a09acd4902c904ce379829c801f003c2cd8edf0b6502e62808b06816314cc1db40a9818a033c0f6406f8c36088202bc0a91282105201fc485019500be12c8fb2801f003c01780b100ae01bc05c803f0326132c1908133038a04d42be8f8f12d212bc4a984f112aa28444624135801e02c444e821f113d04ce0c983ad05aa1b3c5218ec10cfa115423940b1805e15dc007858310d200fc03780b905aa064c26583ad165602c205cc00f0172168401785f3026604d42be890f17ce23a209ac00f005e02e42d081330be621745f38866826717cc2bb858310be2f9c434406f801e01ba05cc00f005e16cc2dc859d1de60adc7fb80b9026615f4487882111d104ce42e8867113a227c42a833d0f8d02e62bb858310be20844344057921e15f4433402f9f6a04cc017800f007e0d2418581eb00ae290c22a80b8826700bc007803f03260c2c0f583ad06cd02e6007802f007e16cc31480a583d61b3a037c0b900de31e405240b9908e31e405c40a5814a225a017cedf005d029e06785ae80df22242be8968805f390c0c8800f0b6616e416486fb014e3bcc3148a3706160d9c0eb8057005e04cc27e82290be6182c03784b3192e37cc6dd80b904ee22e2099c47109ce11343d440b98c0a15dc38d40a58afa25fa037c833108e3dc4472403f860a06a4182842b10ed003e01f830b001e0d24052400f807e0c2c00781eb0265003e301803f061604ec007832d0915003e007802f805e3e3a007c03f0616003c06180cf0692075c09a836701720bfc037868b0c4218b42b38151023e06140418f9102cd061626284bc82a3057c0b1849b098a08ba007c03f0616003c052c0570b5a16e41ae813280af064c13080d112120292007c03f0616180c0c982ef04c216b451b800f06ce08fc02b8137076e0c0c1e48be280af180c0c9803f06160bbc13085ad0b6618a418482c90276064451b80a706ce3bcc10280570ad619fc0a88af91db505460a884990522249c49a4151845205446568cff030a35d2102c60302860c0c5f182f504090c260c984c5078e015c2b542ef92120d9214ac9fb1f8904ce769833b1f0a344c1b340b9832628dc188834906cd01fe0618fae80b717bc30c84710bd100fe01f819300fe016c0e084b503820e1202dc03f017201fc02d85a10be604ca128c16105de05a2099c33b0c69016e23c84c51dca180c0c9834d0b7204cc02d84130d3a0e0422b4133832613142dc8ee50bde180c251856d052a1a742f185370a6a1054128836f076e058203fc03f017213140c98133074216b423981bf03760c240a28ebd00fe13f411f855f045a186425e43a18b7211d41c2c19307b104ce76f813280ff131403f83a108210c261e2866b1f9e179c12882f2826700fc05c847902663b942628603032616e402d856b0826015c34e84ed028e106a02dc23f078a0f1c2b083b705260e1434e84b904520e8402d41338c06064c2b685630bc60c24128813306a1137e0c98293016d12f62f7819308163aa41cc832a897317bc116832a801f180c00744b58b5a11ca1ecc5b908e603141ec40b99dbe02e40c984b5018a033c2dc83d987b2095a25ac03f0172064c23984798b7211d606187ec88e7141428380d1099607a438544578b5a0f1c20d81470ad502e601f85f30172182a20dc5ad078e115a04ec1db01a20a4c04e40b9895200bc05c85ad0a850eae46f8300805f00bc14b858312450a5e43e84b310fd00be7ce84af097200ba05cc193099602e42ad80d0810b188c2dd40678cd63f3a01fcedf007d015e29b841a807f0eac23a85ef0a4a00fc2f382d50ac62f8c17b82e90cfe0f4402b84fd1d82139a02bce1905220cf446b858710c100fe1d58475007e12f430185ef1d82015c2b587e509f9015e33f81970c363b1c056403f9f220a5c301847509be0eac11f8473019e0d34292803f05e238f470c8499067a019a01fc0cf018a064c01f856b0bc614d45648085076e07b41178160807f033c0628193079200fc1db8a3702c2015c0f6447383263b0420d856b1d3e11cc2a6441b8bc614d420d42978c06137c721829688370edc24b43ab88ea130c23a83ab096a16b40ae84f108f2106c29144b58c0615ac270847306ee1eba1d5c4f10bc614d425b83ab0f5d11d67c784b50a06160c23a450390e212bc43744e1897a3a7a26fc56f0ac615b42ee85cf032e12f606286488977006478144b79a7a125a058c35506a6071415b80b08407080c28d44b58b0e160425d8880894716b41e3856e893312f42c0883889130704068448595523da2050c3470141120611f867488f7118c088848280cf019c469447988e2399223bc4c309e2147223ac711123911267b888d8888f)) (q (ReplayFast.packedGroup 6 0xcec75f40cd82ba228c0998915019a213446582b9042a3f02066c15711da051413f859d1316098c4ac80cd04fe006404240cd82ae23b40668b4112f505b6254806e828b051419d8157019623b20a2c133122a05b44c38355038a05742c782df0b8a15044da8391028a24f20b6c4f302ae2c14476406d9ee2083c1a989a3056e096403641579ee204cc48a833d1346083c0b682b704b209cc465806d02ad05b60998821122905760ae833b1e9a05740998f6682bb04cc48a859d1bcd055e42681330742245208cc119017904ce7da88ed02660774185833506da0adc16288cb1146155c4c541338266232c7da88ed059e055a099cfb511da018e167830b0266018c12c833b062d055e7c388a2800f0e147648006816309140b6400782ba001c058853900d6055c107851b09e605cc0bb8b99098105ce0bb81730b8615020bbcb4b12b502c60ae80070a3613ac27980b102ee0e245fb8247052612f45f284c0852715ec0ab424792960e3c497417782ae146c27584f302ba05dc4a5883f040704442bd417782ba055c003851b09e614840e285a10af607ac07f820302221194260841d1d120d5c1aa859702ee10e2101c4f303d603fc0e288350f72130420e835517ca3cd47eb84bd116a2fdc0fe8225040902c603580b082af001c28d84eb09e605740ab8ec900d6080c058c84912ee255c23280b08407057428d84f3000e055c764820309d6091c2c2821909c1091e4428811112a04441f64203927621ec41589210432171a0abc51b0c522bec0ae80070a3613ac27986291d4216ec56c838904661bc4363830d10562484058c111090d001e28d86290b76148428d84f304060b1c0f4855b03d6001c1c284eb0c5a18a4165829f05420a4c1d985ad08261bd40ab8b11016239046eb82471b750a86290851b09e6080c163855b000e0e14275862d0c520a7c150829308a616b420986f502ae2c440588e2d1b9e091c6db42038a42156c28d80070c5a18a420581e908a6080c14f80d0840707a40f58f74800f146c275842502d6156c29081eb084a080c5b7851b09e618b40ae85091eaa3ae46d38007082600240ab813f05fe278c1a6400784e20f54229840501a2137c0148bc70846001c6528cab195e2ef421f8576884715e467e8d730846306a2bcc42f1ce91096101851b09e63d54290840b082a114c0ab81eb0ab63ae426f84248aef00e43a7406d8b3a01b22bac08b13d915ce3488f1501fa05e426984fc8acb10bc64c4563918e158645082151191157e15c85568ab33b3c2ac42058c0617b430d820505aa28322acc3851251155e10a8ffe8a9f3dc4411454d844a088c01a45458b3616cc79f844f1a1e3dca2a1c8231042209a29fc0dd00f514ee436833d10c514d6032808d088a3d2a28ec27f1de50a5e28e84f316ae186c1988f930f7e077c14b45258d1a16ca28ec27f16ad0f8e5dd812f07c62f721f4c4ef07d112b60488bc51009122e256887b110a122c447450785723f02199cd570a9104562cf86031e5a3ea42978151022a088208cc39f02321522097c12f1a8a04bc5d28cc8853b0ccc1ae829c860b178c3e6822c853b0a7418242ef85de17a2281cf031982141a058c88f112a193445240338b361f7c0198919016113c63018bf71d420a4402c8b08845708ac7e644e582e23b8c2a444e180d60e9c6e044c1909e04444ad44bd92b2044442644b98222221225ac8b50222206a0f3c5fb0a1e1fe431b41339ede079c099424984923e02257c389079313041e4430389e20c0a1edc0991e410d8e0858bc0824313b4090423f9d0608fa023c3db008d04ce162813285af0b5c1b140a18616028224ec67d0a090d1e1a3849c89471c6458c43c98fd60f22225c44b02c104662f181191bc90f462d1852d07a112761858062852b079427983350529126e6a4854e89330c2c778448b871e3ac2242cfeb117d11e60a5841288eb239c46d84ab11b911ce45a88bd0956230a234cd8f12ad115e04c88bc8857260c42481c9122502ce059889b111e12ac44243f3929225641dd892080d70fcc035441b92da255c3ea898287fb3154669800686fb0df434c43f9927e1074497427d813209f21fac61917dd08ae11583fb1cd630421f9c391071e255a1f8c7050f721fa425587ce87db11940b943e9923e138a122c6f10d8d01f603e8bba82db09140b683fd07e20fdc60243dd97ba2eec1ee8c55000e0fa40c18cc287d3336c1ee8cdc848b05b412283f307d6306a122cc0907f2395a0b6c16d048a0fb41f78c1e848b305c1fa8e7a80fb01f4122832087b30f645f443e587ca155c2ac8e2e87cb373c2aa8dda87b3373c1f18dd282db396472a83fb180d00de01c8037000d01ce0b6807285eb0bd46008e3b07c638b21e8c25b0b290f26278849d0ffa17842fe8eda824311c4090837909cd0d46597835106550e8618c83e51f010e761c4843a825b0e340964385801e3b6214fc091011e0a7a1c0c3b501790b6e070807484cb0cbc7f983b705b60994752412188e211a43d441198242046419342638c36098a066c61b0199040e199810286df174c1e841f181ba07c2005c5370015073627981cc86d70dec2fa403180623f8a11bc2d9046d00761f1801c83730adc0dc436781c6199a012c2450049065607581948557021c155436584b20ca2126c46b0499093e085810e82d3) (ReplayFast.packedGroup 6 0x101c6a7838717d1007600e8be912821bac0578005023613bc7af401d9ba600746e680af1af6001467384171412193c788825d04d6353c07d81ab03023a140bc40b5803a37341ea83d70cfe373a057c003016a375a034cdd700d2008476e4069979e3734226800519ce353c07d8173190237540018f1b02fe2024338825d00d235ec7af84d302f202bc0d8860f1a2a04fc5f44069800a339c6ea8d4f01f606ac0be8dd2809f000c18f403d80b2104c1d4401d86f23b746eb4013800a339c0df81bb1a2a35ec6a7818103a500461228dd2800b00f40028dcd01d2374a002cdd3003a373c0088dd5007a000c22083df000a1b543688f5913ce32041c18be90272052c68a8d7b093e06b40094005803a0014027801100d2104c66c4069803a373c0088dd5029601e46bd404f807a000c1bc8dd114fa0a82002c47d1b9e00145f480111baa0f7c02780df1901001623e8dcf002237541ef8441000a14241b68559097e1b6c3608dd91e221b5427f8673078637246e883e5046a05ac0a584fa803b374c0278c81085e0072027c003007a279a008c0691ba6013c6e68491009e373401e800314fa33640088c8080d3132c002404f81d200f65808aff000a00f46408003009e01a201ec0050a120b146e6803d17d203546bd80d309e6148c7998d6d07b1035601e82c51b9a05fc0028d4f053e2fa42848dd31bb206c406a83fb070610bc32786591ba209743578e8f09a6198421e845e807b00f46e98005058a373406b81531baa05fc28481c50a42036c6e783df08820bfc0d681d3093e004c34740db880a26aa06bc0d703be35ea00ecefd1ba1001608f8dd5003a036c6e980050a1611e46bd401d9ba6001408f8dd50a1635ec0a78dd6800b04f46e6811f1ba6036c00281371a2a04a4220843f1b9e374420280931bb200742938617001e226a094cdd7000a047c6ea8129093e373c0a7c45106d104a6002814f1b9e04a40d88d4e829f375c0dd800308a237640c980d08253047c6ea8dd301b60f5400080130c9e04a416d8be88253052c002c13d1b9a047c6ea8dd301b60f546bd8005080a04e46e78d15093e11040d680130da201e2009cf111e520efc0098128800b35ec06d83d517d200140a780d3190100166bd811f000a059a069c3830caa1a54069400582fe2fa46eb811f1baa374c06d83d51a9e06ac4cf86930d223d6478a823d000a05e42698ea3082504f66eb813d1af6052c08f81771ba504f61c4811f01b604f468a8139082904f66e9813d01d1053e00189e6827b06b46e9811f1baa05fc4cf85731a9d047e6e980db02a604f45f48d15023e373c2018dcd1a9e1a84504414d88a2122208fc14f1af604f468a81ad02a62fa402f8dd301ca036c1ea844103e212846eb8dd90326353c044807b0d123d2c0068dc9023e32040c18e8f085e135a006c003001a0a9c6ed82751b95047e0a98be9029e35ec09e8d1501b6353c1ea811f0d4214fa03dcbe91eb201ea074c00301d101ee1c1807b1902149c08fc9cd0b25036e0ab80db029e35ea06dc0db0006047c4f38dcd048e374a06dc0db023e37346e98247038a000c5808199033605344c740db82ae036c2684177885a374422683691f7a141208fc11f02af036c6ea86170e91047e06d84d1074e375c2cd874d08aa3c045c440eb86ee055a06dc11f1b9e03ac1bb80db02af269c6eb411f82ae37546e983df01b62bfc5808559093e375c68a811f022e04dc0df8d7b0a161e4427e87eb09da11c411b83511266141422a8ddb0b4624d206fc3830caa1a5406f849f1a2a04dc6bd850b01a5037e1c186550d2e193c79484bf0a1635ec09b80df1a29036e08e83d502ae37546e9847d000605dc6e7840b0826110453e814b027232046bd8d1501b6142c6c986c1058105de08e815702ee10543f586eb1d5610320bbc11d1bb2374c001848d092629f4640817718ea098a0bbc19303862bfc580830682af1244075cdcd1ba6000c08e80e993ce091a06fc2b31a9d00f60a58d7a803b110c6ed82fd1bad004621783791ba1000e6e9801d1b9e11040b98c81007a37540748be901d635ec0768dc91bae05dc06280df047a000c0ab8dcb03f21c2c008415780be0d9c0ab40df9ba600746e7844102e6320401e8dd501d22fa40758d7b0cb21abc403401d803a37340748be902e632040768dc91bae05dc1bb89b90aa6376429380df0cae1a8c18b401d807a03a40b98c811ba60e2400e842d1ba2105433f41738526375a074cdd301d232040b982c286db127c17fc1391a290b0e2198dcc807b375c01e8c810527374c2178dd108662f3c6e640d38586353a01ec17701d203b45f48dc90526374c6eb82ff1b9e03a40758d7b01da3724220817701a6031432b86590d6e1abc22f85090a4e1b7c0088dca803b03a45f4803d1b9e0dc40768dd30a4e00742dc85a118dd0bfe6eb81771ba635b46e68dd905fe320407480ed17d2149c6e48a4f0cae10b43518dd118ea154c18bc00f0b190bfe6eb8d6d1b9a0b162198dd2854310bc640429f826e3452149c0df1bb1098e2178dd082ef374c06283d502ee37541f583df1b9a265c6e7417782ee03141318a7f1b99098e6e983ef17d203a4123c433190109162168dd082ef374c1ec8dcf07ae37340b9c0e91902374c062842f1a1e37420abc6d1100d051619882d51d4a096445441339e9a)))) (q (q (q (ReplayFast.packedGroup 6 0x13e2cd8035000e130c0338afd15ce17b402780ad0bd20b5400384cd00ce02f42cd8549098601dc1d483770a96083c57e804d0b760bd43818c83001e1122027c59b006a152400384c300ce152c57384cd00ce3abc026807d0bda014c5e3834505f2057a01ac0070986019c2cd85dd0a66013c43a803509e608ec113403580a200d202cc4c30b363fc443a405180ce14bc0b88147070a001c0aa810b0986019c26684a9061a120c4a5895b07e610747124035800e130c2cd8067009e17742f685e5141a14cc2988ae7099a12a4026807d00a2100401a4055871e3aca028c52f02e2064c306808f0f3a0f7438b404f80b201f40268007099a14cc027859b0aa2089402a852f04820144029814704d202ec033817100f6029c31680c100e62e240a4843d1796172c05a8385105502d61fe812f17760c845ce8a0901c20ac477640a7807a01f428f407b8b36051c2dd835908190166027859b0aa2089429781910b75014e03380bc809f001c2668067017a001c266852f00b20e1406680530a62019c2618cd902e2051c299804d00fa090403d80399022213c41f882b009e15fc01c40779106152a003c03d000d0136033803d00fa166c2f680770a962b642ee85e50bae013423b8a0c80ef02e4033c03d00fa290a01ec8f90b3602d401e88f91f7e01f42cd85ed0186033c0e081bf015a0ec42d98b891d422fdc133862f0472180c289807702a20b5c033407792f2112a01ec03d0a062c1a01ec74d03f223e422a82bd04ea029c750803d12f20eb418581d6807b0af40538fbf11f207e413a80ad052a034c2cd85bb1d422fdc0df85ed01ae144c0ff8a831dc201dc2ae803c81af3a8403e859b0bda0d7c106815e81a701f468b40b583f2095a057c5f70c0d01f603e859b0bda02bc28c85bb01a63ae414589550c5e323405a40d38b3602bc2dd85190a2e17b41ae81a9016b151405640af80fa166c2f680070a2a08c42dd85b301261fbc1b085b10516400a003c59b000e16ca03ec59b00fa133457d407d8b3616cc03e81eb03b207a40578007099605640ad814309863a842f68965016a2554120895e816b0b2c4b283851d420904121848a80fb3a842cd874d118208c203dc07d00f62f72057c5190a2a001a04dc8a7067a22aa03dc0cd111e0eec43d407996462622006c00d10d901d62b18ad680d3189c2e98ea4806f00dc18a40278bf6118c255850f1b1214343198637035e039422182b5004e129202fc0cf018a032412b405d86763d32027c83d077620aa00ececf003900e620e8e5a803b0e144a84013801e0ee2008c89b121a2614461855f11cd003644d827f1d7e2042002c1b30c89000e04d8e80800300346bd80111b9a00040098dd3003a37442178c81058e2c041bb805300062fa41ea800519ce00e407080750ca23bdc0bf8d4f01f6044c23e805c8027374c00e8dd11e1e03ac00040038002013c05a40018002374c0068d7b003a37442168dcd085e0b1c6404001801a35ec0008143000605cc6408dd300a6004c6e640039bae000c5f4800d1af6077c6e78dd507ce00346bd8001036e017c0008107000a339c01c801d1ba2373c1ba8065011a05cc640808f1a9e374c07d80e1002601d46e6864f06f618ec0f7803480bf0fa427e405d832a0eba001c00d1af604fc000cd151ba6001467380f9003a37446e7837500ca00346bd808d000610bc2168c811b9a28ec6a781b100ba03840738be91b920564142828d1baa371c6d2849f000207cc4cd405d8362373c0068d7b003a374402e8f390a6a375c0dd828f08aa376c15482af1b920a146e3405d836200146738dcf001a35ec7fa849f1baa05645f483d900721a8403a4013803a0912006c01d1ba2003421f8dd2801b00346eb807b00d2376c03c8dcb035e00346ea8dd7003a3744046800519ce000c0578be90072037411e805f0caa108434a805d0026142c6e940af80d2376c03c8dcb001a375c0e28005000602bc06b80d3084201740df816281af375c00e8dd100ca373c6e980db1e1d034e03c8dcb001a37540028ce701a606046a740d3835e00746e8808d0d7a1a3c4cf8dd280d3034c034405f80be035a069c00d1bae034c03dc07b1ba5034e03c8dcb056a06bc00e8dd1011a001467380d317d2017c01c80dd01af3bb411e40d38022373403c8dcb056a00346ea8dd701b6373c0328dd3035e00746e8808d00060394285882502fe29f2057c0e51ba501e60068dd51ba6000c6eb81731902023c13a8ddb00f602bc6e7801d1ba20dd46ec8b291e8e1b5403c40af8006023c0a6407b9baa0f541f583df1b9a26ac6e7400d9bae02bc03d800d02e6034c1ec40d58dbe0d9c35840d397ae3202006c00519ce375c0698be90072037403a864f1e5200341e58d14801b375c05a81731902014c0578dcf000a339c0698be90072037403a864f1eb206fc00681ab1a9d0036047801d1ba21114032808d00061af400680d11b9211546ed857516d2371a069c0b500f6000c117407b816a0f5400e8dd1015e373c1ba844500ca001467380030812374c5f48dd901ca00e403a819300f6193c7888f2907820f9413a8dcb035e19146e3805d037e353c68a80fb024d02d66e68011803a0042057c01d1ba235b4789401d803a01a60b98c80803b00742268dd6803b374c0578d7b00d2001467380b5003a373c755867f09a6) (ReplayFast.packedGroup 6 0x17b402f852f00ee180c022405f80aa167c0678b8880ab001c2cf805f0a09014e3dc8d530e2d004e0038b3f011a001c27e807f0bca32a4019813b00a6015411789ab0ece0bd400940558bca167c1da8101020a0cca029c1d10bca32a4117830f0b3e179403b800700620bac179891900f500ce0038033167e014c04b85e505ba0ed402a4097865e07f4003849d08a21154092408d800e02343a64053800e0cbc0198053013e167c5c480c9012d027e4a2856f08aa127204bc033000e01fc2cf8b89019e095a029c32f000e167c2288505093a031c2ed85e505ba0ed4654829109c900ce01982d50652167c029854a80ab07f4120859f00ee32a40fe8801040900ce2f28f490bc6025c767805509d200ca02ac32f0bca3fcc2f180bd01760ed2019c5ed12aa0cbc2f28ff3000e015401984f680ab175c30d85ed0a5e178c07b809f1d9e25540628531000e167c29280b1095213442478ad901ea3e3c02a40b1819e04ec062800703da17b44aa85310bca167c05885b50172094413284f68163175c30d85ed0a5e178c04f80cf0276031400381ed1d9e14c42f2832f0b3e16ec05c825101620994752807d0e92014c0bd40f78a5e167c5c4407b89a2048a009c559002601ea07ac59f01ea25e4107800709fa246458e80f710020e14115844881ef167c48c8223044a08b4179854d076e109a07ac0331d062302075c5a11f0a083c2a7820f04063d8a070c3850199037e10d820081ab035447f8429041103562338385120502e628082330aa102d62f6849a807f00fc06a4027807e009a02cc03f0169011e01f8046807700fc5894037807e35f200bc03f002d009601f81f6801b00fc470400b807e1902002c03f1ddd00062978f7300020e8c05c8ea1044e180c0028ea102a20d140c98001151e14bc1cd83a305e6151c05c81850bda0bbc6a4804502d6154c005832f06960ca44f582bd0512380c5ff8e2b006e38ca005c39b000a064c1d182f30c0617b4297800101723a840a883451236151c0c2810705de35240d28d57191a077414e4001878e00140c986030bda14bc00784030c2a3a840a8834507360e8c179891b01be00ec1808751037a034419d8001073e0df42a685470712083c1ea85390aa63eb400380f50b1214147e986e31e0a003478b803d04960162002c52f1bde14bc0128675001238b405c800b000a103a012c52f004a100c7b9402580163bf471a8e3b16b6180c29785ed0ace0dfc01280eb044100965fb8553080a30041ea800b0ace000471d80e1004a36f41cf8e3f0c2a001c05982870a4e37d44e68bc919323c5c327838280170e143018a8f001638ec1e28efd0206100c20280f6820738d42168e2281ef14bc5ad85ed0c2a10541d184ad06560a9406fc107026900160048c010a8e38ec0028e35089e3eb2002c0e1088201941ea85531afe1b247a38e9b01be0b541b782f71bea386c0028d6881bf2d6c48d80df054a03ae047856481bf03dc0838d230d3635a2069c3950432037c2e28540811b11541b4408b92ea21444854089990a06e413b8db0810f0a5c56f40559bc2033201fc3851d9e00fc38a80550f0a040c54e87e6807f021c08c8087063a1dbc065833b00aa1e1401f810b1f6100c60188380810f01540e6808704fe022c044808d061e358a045c08701a6022c08940d3863a1d5a045c08701161a1c075844d01a636cc5c1872881a71c7440a833b03ea1352045c0890116034a089c73f0e7a3ab42fd874281d7021c28e80890116357a069c30f1aa9021e07580d30112021c62f40eb81d613f2069c1130b3a0224046808b01a6356c14285ba82270cdc2ce85f10112022c089877b06361d82051c0a30a45015602a811b023f1334762411b80aa040e0818a9f1005040e00387f480ab040c02a81198fb6044e044808d09b501560898ec5098e1e94267878d00aa1eea089cec5098e022404684dd1d0a1e82081ced502060c743b7410382261c5427783350112023413f81030f060d242e98a8d0cfa113419141138112021c08c8753158a1edc0c68113049d04663f080230f6d044e1c4808d1e6903ae2778619160503a643688110392226a06fc21905c5037627a85110a1a071425481a7009202541ce40db9f0606047c040d789621432069c61b1606025c2778fbe81870d4c7b882b7041e401414c40c18b362baa05dc2d90cc502e629b8480816b116409640ad8c0608fa03ececf00f9029e7be855880fb0e1443d407b91b22e0c47b406780ce24743ca807b1262009c2ac407b870a36b449d4067870a173449d4059979209ea029c2830b7501462968d66809f166c08c404d809a0e140a088e6809b3b3c47388d310b6161c76c403988ae20f201ac2191129001e03e800709d61b3c003859b007218442cd8dfb006900f645a84b5199d00e62388ae6806b001c275807d1dba147a003c0071f2217b401a85d50b36175c2a580070986019c2a4893700ee089c1d884cd0bb62b9c48d83a906ee0e2457e84a902ba00e46a9894b17ca256a01ac0670b36001c26180350a9201dc49b8059000e019c2cd8035009e01442618ae7009a00f43af85ed05ce17a2028c0070986019c2cd80350a92013c03b83a90a9624dc57e80ad007a133405e8ae70bda17a41bb804d02920554107807d044e09c416a85bb056e1c0c028800f01b1014622483e30a85)) (q (ReplayFast.packedGroup 6 0xe1445e4091870a223a047c38510ad02361c2886c81170e1441e4089870a2212043c385106902161c2895b0b8e213a03fc4eb006101ee09d8385119a01fc006821b00f63dc4477407f870a03044b84075870a261403a801880f70e1403d8985000e0e1403f807d001a233403d8985010a00b4184838512b613040694085872216147bd407f870a003403d898504c213cc05584a90a4501f61c288a480f70e14466850904fe213c58c8259114a08547d94079870a001c1ca800c80ef20ec00c407388e2006202dc61b05aa016a038cee7009d01ae0858029821e0062007c4c91d890036014800f001a01ea007c84900d6255c088800f00ed01ae014800d06b6244a014c02912da260c00788eb059e0ffc013802d12ae13b423884c51175003e0078028801b0034014c01912da11ac014403784f2377a007c00f109201ac01b89570222106a01bc06b130600dc262896d00cf0ffc016403789da11c400689130c322be425b810b022e0cb43fb82e1059a019c01b406b801a244c1ad800f109201ac275800d014a244a035c95700d6339201bc07901990036038807306260d3c00788490fe6260c215807d06820cfc4b685fb09a6143c2888633095200dc221835715f20434073810b001a2f640c4407d801e0d3c215835480e323ac038800f801e01f4039891280fb01fc007c00f00fa09fc475400f82fe003a041c45b005901fe1a7807b922601fc03d891280ff07941858f6e80fb15847b8407b866a0a54164849880ef3e04475407588ca09b2039c8a109d601cc01888c90ac2141c0a2884880e723ac1a7812b102a232430c806300e30e84424400f84aa1674007406f872200b2036cecf00d30e14483400f801e0fd2033c00f06a1018e00783b080bf003c7f6405b801e17a2025c82104e6385201ac33d018500667678385009625dc01a804b12ee00641c880499fde150200cc97d009625dc294802d00320b945cc85410216252c1c484c5009101561c48391079200b2025c04b0066238c02580190276242c029c33d00d9012e00780190b362414471804b06720332025c8bf11c60f444be40198032001c1c2804b1b5a25da025c019070a012c6d6889480970e14025883f04320064029802d12fa171c294894b095e1502029c585040d012e6d68018808b0e4c0164031801e255200ccecf003200c41c2890a806300c41c2897480630e1441f8019011600c44718485026620fa018c3851706258200dc1c91e820fdc28840199daa0e1400c801b00c6238a00dc34700333ed447188bf1f122252007c085003217bc00d85eb0bda0e9c114800f012a0424017c3850ac5003e00d802d001e2e9c5028bd703aa271c12f8030801f006c01685ed0bd6003c2b189df15d22f5c105402b870a01aa00dc02f011e006c048802b18b2400c185801b012200ac0478c59070a011201bc31108d100be1ea8037070a012c07880f3082600642f685eb0452158c022899d154205540a4802e80970e140258019059500de1c280370097012c02985ed003217ac2f7805512da25240fd88bc80ab188c57540538bd6188c575883c809717b42f580190ac607746758de2806f00dc0768efd0bda17ac00c82290ac62ba4572842f13bd00de01b84bb01a100963668024808b17b42f5822900e900de22980ee80630fbc5be402f948a072c50b401588e20052016cecf070a00b41fc802d125e3a142ac402d805a22b4017803100ce086c01b827f008a01ac1d3804b010e01a2025cfed00de12a42b440458bde05b41e64037805a22b4018806704361122018c0bd005f20ac01688ad00fa085401888f7089200b4456802f163100c601688ad00fa0854283882a805b00b401880bd088e019a018c02d105623641678d4b12420e8401188f6805b0b5419783250676029a002c0e7000900a6746898880130354255890680073214044804b1915000601981fd0b3e000c0008009060a00a47c08f710216083c7a88551074a1004193402991ba3a1c6374009806604ec2cf8001019a17e40048e870c6500267c080ff07420cf412a80c280070004009813b000e09c400d802d017e03240c9817507a600a4041803100121b1c00187908013064c049808f09a212440044031805a03241e9800700e6064c2ac879d0f2212cc0574029800200b406483d303fa0904003813b02ea031c009803304e200a465485e50bae00c4208834d075500c6063834d1fc900a60c98093011e00a41cf83f10cca3a04004cc8302920362000c0330b3e14bc5fb8ea10c06000433a856d0522101420185ad1d0603ac2cf8e8307aa001c138817f0012023c0c983f1164100260ed8114800304ec2cf81fd0066004c00086030a5e2fdc2f682e905da002414d8e831f5a00dc0228f07006101166ee85e906fa0e2c098809c806f00cc1c2800700263a841078bf701d62a3c17d8a7f079e3dc423a400980020bc417682e91d420024297826f041e2fdc1c480770c060e1400385ed017a011422480370ebe02b42688749016a058454b80a9032d00de2f686530bd20dac7268e011a6a3084681853b055a06d407c8071006e10f44cb8dfd1cd2111473a4045808a016c1f88052800314bc03b86031d422fdc0038001052202f40048e41068a0004301852f0bda064c05684d10e9202d40b28045033d004e00384fd00aa031c0fe80130b3e) (ReplayFast.packedGroup 6 0xde01782e4802300dc02f80130022029c19e8053017220540444011806e017c0098011008b16741c48395001a2fdc2a880e11786017407b80a500a20002008c03700be004c0348011001a011420f807c8023017c00980070021004e198801280d3142408e838900d23dc4013c02701dd01a61078ad9005d00de1c480af00d201e4094803702261f5404a4033813a00cc167804a806f00dc042407980f201a2094c0cf016a07ec2e3800d041e2b62034c0af0172021c092801d0112001c034800c824b07245088088815f002405780a702430e8404340af801202bc08a80ab0faa03ba08acf810b3a0452057c0090b3a02bc7c0811582220cf4061c101018502be055804d000e003417280a18432025a03bc217024101a605c80d507b6021a009c61b1f26007a000c013000201dc1c04037822200da019cf7101560b92018c073016e131424a83990033031476e8018801300cc006811500d200c400d8009019e360400e4009822a00240438085804e022a004c009026601b2004cc6f0b42021440c8008810b3d0423d80d4803701a40188073016e006c042810b092e12a4262808381061432018c0af006101a602e80690066003419780a082472c8c07041219696017208fc00d017f3cdc02e408f8212023a05ec083016902ae04e8111014d017e05e805f1682017202fc4f50c52017c05e80a701aa0cf431b85bf01473a3402e40939c52136200fc01f0239008604980c4803f13cc0068115066202ac254811f003e179c00c80c51dba008437480a31755007e27983311fe620c400f86e90146068c0f180bf0a35047e006805d023e0cc420e821b15320b7c12c82cd1d49047e08e811500ba001c006802f17320ef405c405f80be047608a827e82373a1403641158066003402e8529022a02f41988069064a179c062841711610456019800d0662017403480a1883a14a4458403b80762c62040c4611d1201ca015c11d0101003e01581eb09960d6c00780a10236021c085830b02d21bac63440a183d60284088835b023600ac00780d10276044c7c4809c81a30454068402b800e047c09d822906b600bc1d3802b061636d208dc3350216079427981a0820f15ac07040f384320032047c08f1e560342063c0c71e8103761ea83c081af0f541df40cb87aa0c5a016c3e1005903262c2802c818f12c4016401989c60062062c4e7003102fe27c8018817b13bc00c40b789da0062057c4eb0031013e767804e80b30e5c02c405b8a5e180c02d40ad89e203dc30f8632810b01a417082cd1e9101fe06681c90161005e74d801680fb01344198f7080033b3c000407b8106033a038c071003901d610c808c807700ec02e407181aa3afc0434069816e0adc19d813b06a63df4034403b8a520964676402381ae00b200dc01b00ba0364011803b0031006e031800d003603b4038847109da166410c80ba8037018c02e800d002a0d3c2948075005a0ffc00d407580ba018c00680150a52131403a81210fd5006e03480ed0116006c29e407580ba0cbc00c803b00e201a40458ced115e3afa038c0190083193402e403b8c9a03b200ac05d00c6003409d83370b3a14a40388015007613d401a804d0c9a00642388599023a094c10c810901b900ee29480f301b203ac2fd8c6f1f020b3c7b886370b52169c08580410b92084c1a180dd08de11b422e803a802b1674031805d001a14a409d807105aa0054326801880e30cdc02e8069006a03bc16a801500320d94676406380020cdc038405d80c601ec06380750192017402980ac80bb017403a80c909ea00c4031407580f6031c031805d074202b4181807b018e02f405f81c918de212c1ab406380f6031c06280c9015e01d405f81c900c501d603d80c7000e00341ed807c80c7284403e405d810a02bc03d8063018e032402e8019074202b403f8074810b018c042821500f9018e03180c5815e01ec06380c5015a032c19d881500f9031603d80c71b6601f2031c05d003218640318075818a02fc01380bc80bb0314091807b018e0174057810704fe02b419e8f7120160d4a02ec0bf00f6031c03a80c902363afc02e80ac80eb134c03d80c700ea0cec19e8f4d015901d603d80c7017e0d547d881c5021601d40ce850b08fe394a083c07b018e048c05f80c9020e00de0e48036824701ec0638123024a0cf40568129000e0032094c0af04363fbc05780c504363a64042854108fe02aa092c0af000e003410d82df0b8218da091c123015a0b5419788990179048e03d80c70236032408084f31fd20714124411b82de01ec18c80c6801b0e140064119870a164208bc38508e500261c2800880030e140004115870a12e2074c38501d100e61c2803880230e14008403d870a00f204dc3850135044e1c284b4821f0e1429d4109870a3f82083c385098104161c288c682070e1423a4101870a095207fc38501fd03e61c28fd681ef0e1474340f5870a1f3a079c3850f0103c61c2878681df0e1446e40ed870a259a075c385119d03661c2890c81a30e1440840cf870a210a066c385103503261c2884e818f0e1448b40c5870a256a05fc385130902f61c2897081770e1444d40b9870a22d205ac385118502c61c288aa815f0e1446640ad870a23ba054c385114d029e1c288da814b0e143b8409f870a209a04ec3851045025e1c28862812b))) (q (q (ReplayFast.packedGroup 5 0x19400680010132002c1c4805500de0e340198437088200b40c5818f0366042c0148e85023609ac19f835705760092019c00d000600040058055071a01bc04c8027088a10b4016818b0366144406c80ed067e0d5c15d8c6f008e037a016c00300ca06bc07483db0ffe085c06c80dd1f663f040e38f470ae1002e0138065001a002c0d780771e563cd422080e506ea00fc13e86451e8e1b0c05f8441005a035c065855518dd002e013800d0132019400180771e563cd422083750316063c0d980fb00660874108800b00760d5c046403b854e039c29a40339e563ecc7e085411696039c29585de804f009c00180331efa01b2019c8151efa0242013cf7d0129000e000835b0005006601180390875000e019813b005e00ec00880270c06000c15b84a300ba3f0413d825b0139000e0088033000204ec114803b0032009c30184c50616015c00186851de500ee000813b006600bc00684f500ba04740bf8027069e00ec0008f8901de17ec637886b0c6e0b9404085a90d7d00ee7b88096803300cc0068019006f0324037811e80670044000813b1d1613c2013c13b012a0304000813b001a00bc00e8f71007602a200ec0b700e6166200cc091017604240114013842a02f2008c0e1043e0172007c0b700e60062000c001061600440078215000204ec017859b15d60252007c00f000204ec00882e50026044c7c3832d059a1a1402e86030245003e0078001066a04747b8804d01de040c0f340139ee202aa007c0130022001c000800f01a60032009c0070002003c09d800d1d3202e2008c00102760044003800f006d0046044809108c6000405d80b30906079c19a80d080030004019801300a200441678f71003a012c05c401d9ee20b3c00e8eb10096045a00ec04b0129004e019801d00be004c01380a6803b01440008033002200f4029801d024a021a029cce5010a033a028c03300a2014c0048027804e0132029c051022a0002028c0090066000405380f900a601c2019c0010066014405c8009014e014c0904051800e0034008804480670004003800d00a22efc189850900220cf403a888d022200cc0344075800e00345df850902fe3dc410d8069859e3fa441083191c2a038c0d582a3057e1ad40e74051800e00340088051000e007c006805d0a5202842a0405180223394024809d0436002401e400180a203ac000800d00ea3dc2000c05101d603c40468f89016201b402e864d0001014606a8011001201b42318051000e078406c405181620034022c21b0091004600880510162002402280d480a30044028805f002603ac7c4808c80a3004413880d501fe01b43ea80d9000e) (ReplayFast.packedGroup 4 0x54004800d012a00e479080908017009c004c003001200740018009002a006c020800a80370004018801b0056000c0068037021d00ae00d801d803a3df4077401d802a0e84013859d0185006e006801b043601bc024401b8002006c00f800d020a009200ac00300da005400480eb001a17ec31b8f710432043a00ac00d000602c400a801f1dd603aa00ac00d0006027c058806d18de168410d88131f81002e19e80ee800b0074002800b002a000200ec005001600ac000400b801a001400f800b003a0004077821b09ea0ecc4358c6f040217642f185a10aaa041a00ec00b1dd60032005c003000a007c05880a917060252002c0050006002400e809f01d60b3c001800100da0b84126810b016e01cc24b800b0952131404180d8803b00142ce8003001200740808035013900761d0800500060024006800101de025c0798041003900b606d835480170004167836305c100160138003001a002c058833f0682000c06680b100ca00040868025042600b40028357038a01fc68b80b4800b08640328005087610d422282aa800b01942208004805b000c0008055016a01fc02c8510804b000c00080950092007402a8e85016a10b403f85108017009c00680010016022c10d801d05be0114742864d05a60b442188093083233ca005c0270006)) (q (ReplayFast.packedGroup 3 0x34047801305ca0ae45088281030e01ea008c095019a031c05a400f800a042c172820f1d420042006c001000a1f7c298800e8017002400080b700e600840278004801300240708be500b90026004800500b611840514009800a000400480ef0bf618cc07b8e8b015900260028001067a2e0c07a802d009e022a002c01b003a11ac2fd80030012002c00f8015000a00347be8b8309ae13641a0809b02320b9425380fb002d0076004800b003e003404a8eeb01dd002e004800d001600bc012400b8036003400e801508d613642fd8005094e03f4742800b0682005e030821b1d32012416f804306e60b4400b8126803b) (ReplayFast.packedGroup 2 0x3b3c001800500c60002001c003001201b4002800701b20104006806680130014003800900160034007800100e602dc0088013019e026421b84170189004e0008023003200e4045838900d6377a007c00900160034000800f00520e24008800b0012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27927 : (runProg 6 (evenMask 217) (s27927,get4 s27927 0) p27927).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3918 := (m.poolC true [28] [2, 4] 0 1 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4233 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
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
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [57] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 39] [57] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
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
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h26 h28 h30 h38 h46 h47 h54 h63 h64 h76 h77 h84 h87 h90 h91 h102 h104 h107 h116 h117 h120 h127 h128
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u27 := (R u91 Z1341 91)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u214 := (R u190 Z3878 190)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3882 u208 208)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u142 := (R Z3456 u213 213)
  have u148 := (R Z3509 u208 208)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u164 := (R Z3653 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u181 := (R Z3801 u205 205)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s27927 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4704,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u65 Z847 65),(R Z6090 u47 47),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1840 u164 164),(R (R Z6846 u28 28) u116 116),(R Z1840 u164 164),(R Z1840 u164 164)⟩,⟨(R u121 (R u91 Z3048 91) 121),(R (R Z7685 u47 47) u116 116),(R u121 (R u91 Z3048 91) 121),(R u121 (R u91 Z3048 91) 121)⟩⟩,⟨⟨(R u76 Z185 76),(R Z5151 u84 84),(R u76 Z185 76),(R u76 Z185 76)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R Z6254 u28 28) u77 77),(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),(R Z6961 u28 28),(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,⟨Z3428,(R (R Z7849 u47 47) u116 116),Z3428,Z3428⟩⟩,⟨⟨(R u65 Z421 65),(R Z5613 u117 117),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u91 Z1389 91),(R Z6412 u28 28),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R (R Z2450 u107 107) u127 127),(R Z7168 u116 116),(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,Z4084⟩,⟨⟨Z653,(R Z5839 u117 117),Z653,Z653⟩,⟨(R u65 Z1700 65),(R Z6634 u104 104),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2680,Z7437,Z2680,Z2680⟩,Z4461⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z4975 u117 117),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z887,Z6128,Z887,Z887⟩,⟨Z1897,(R (R Z6881 u47 47) u116 116),Z1897,Z1897⟩,⟨(R u126 Z3199 126),(R (R Z7743 u28 28) u104 104),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z294,(R Z5181 u84 84),Z294,Z294⟩,⟨Z1128,Z6294,Z1128,Z1128⟩,⟨Z2204,(R Z7020 u116 116),Z2204,Z2204⟩,Z3503⟩,⟨⟨Z484,Z5670,Z484,Z484⟩,⟨Z1484,Z6468,Z1484,Z1484⟩,⟨(R (R Z2505 u104 104) u128 128),(R (R Z7252 u28 28) u104 104),(R (R Z2505 u104 104) u128 128),(R (R Z2505 u104 104) u128 128)⟩,(R Z4140 u84 84)⟩,⟨⟨(R Z701 u77 77),Z5978,(R Z701 u77 77),(R Z701 u77 77)⟩,⟨Z1753,(R Z6674 u104 104),Z1753,Z1753⟩,⟨Z2825,(R (R Z7486 u47 47) u116 116),Z2825,Z2825⟩,(R Z4555 u107 107)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5036,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z966 u84 84) u87 87),Z6174,(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨(R u7 Z1984 7),(R Z6899 u116 116),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3321,(R (R (R Z7766 u28 28) u47 47) u116 116),Z3321,Z3321⟩⟩,⟨⟨(R u71 Z319 71),Z5292,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1206 u56 56),Z6334,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2279,(R Z7059 u77 77),Z2279,Z2279⟩,Z3613⟩,⟨⟨(R u76 Z578 76),(R Z5753 u107 107),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R u63 Z1563 63),Z6532,(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),(R Z7299 u77 77),(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩,Z4206⟩,⟨⟨(R u71 Z751 71),Z6016,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1788,Z6733,Z1788,Z1788⟩,⟨(R u57 Z2941 57),(R Z7544 u116 116),(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R Z4596 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z5111 u84 84) u117 117),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1047,(R Z6216 u104 104),Z1047,Z1047⟩,⟨Z2083,(R (R Z6930 u77 77) u116 116),Z2083,Z2083⟩,⟨Z3376,(R (R Z7824 u47 47) u104 104),Z3376,Z3376⟩⟩,⟨⟨(R u7 Z341 7),(R Z5562 u117 117),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58) u154 154),Z6374,(R (R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58) u154 154),(R (R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2342,(R Z7077 u104 104),Z2342,Z2342⟩,Z3756⟩,⟨⟨(R u76 Z594 76),(R Z5794 u107 107),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1646,Z6580,Z1646,Z1646⟩,⟨Z2655,(R (R Z7354 u28 28) u77 77),Z2655,Z2655⟩,Z4391⟩,⟨⟨Z798,Z6050,Z798,Z798⟩,⟨Z1824,Z6797,Z1824,Z1824⟩,⟨(R u121 Z2960 121),(R Z7615 u47 47),(R u121 Z2960 121),(R u121 Z2960 121)⟩,Z4655⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z4907 u84 84),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z854 65),Z6100,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1859,(R Z6861 u116 116),Z1859,Z1859⟩,⟨(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R Z7703 u116 116),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z5159 u84 84) u107 107),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1108,(R Z6262 u77 77),Z1108,Z1108⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),(R Z6977 u104 104),(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,Z3445⟩,⟨⟨(R Z436 u77 77),Z5627,(R Z436 u77 77),(R Z436 u77 77)⟩,⟨(R u91 Z1393 91),(R Z6432 u104 104),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2454,(R (R Z7183 u77 77) u104 104),Z2454,Z2454⟩,Z4096⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),(R Z5858 u117 117),(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨Z1712,(R Z6644 u47 47),Z1712,Z1712⟩,⟨(R Z2687 u56 56),(R Z7446 u28 28),(R Z2687 u56 56),(R Z2687 u56 56)⟩,Z4474⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4996,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z912 u84 84) u90 90),Z6142,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R (R Z1922 u102 102) u117 117),Z6887,(R (R Z1922 u102 102) u117 117),(R (R Z1922 u102 102) u117 117)⟩,⟨(R u126 Z3207 126),(R Z7750 u28 28),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R Z298 u102 102),(R Z5243 u117 117),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u7 Z1139 7),Z6304,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2242,(R (R Z7028 u47 47) u104 104),Z2242,Z2242⟩,Z3521⟩,⟨⟨(R Z515 u12 12),(R Z5678 u107 107),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R Z1498 u77 77),Z6480,(R Z1498 u77 77),(R Z1498 u77 77)⟩,⟨(R u57 Z2512 57),(R Z7276 u116 116),(R u57 Z2512 57),(R u57 Z2512 57)⟩,(R (R Z4155 u84 84) u107 107)⟩,⟨⟨Z705,(R Z5990 u28 28),Z705,Z705⟩,⟨(R Z1760 u102 102),(R (R Z6684 u104 104) u116 116),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u63 Z2840 63),Z7501,(R u63 Z2840 63),(R u63 Z2840 63)⟩,Z4562⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5045,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z976,Z6182,Z976,Z976⟩,⟨(R u7 Z1996 7),(R Z6918 u77 77),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3325,(R Z7780 u116 116),Z3325,Z3325⟩⟩,⟨⟨(R u71 Z326 71),Z5301,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u120 Z1228 120),(R Z6344 u116 116),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2285,(R (R Z7063 u77 77) u104 104),Z2285,Z2285⟩,Z3647⟩,⟨⟨(R u76 Z582 76),(R Z5759 u107 107),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R u91 Z1585 91),(R Z6542 u28 28),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R Z2607 u116 116),(R Z7308 u77 77),(R Z2607 u116 116),(R Z2607 u116 116)⟩,Z4231⟩,⟨⟨Z774,(R Z6024 u116 116),Z774,Z774⟩,⟨Z1803,(R Z6746 u116 116),Z1803,Z1803⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R Z7578 u28 28),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩,(R Z4603 u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z5122 u84 84),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z1072 u87 87) u117 117),(R Z6226 u116 116),(R (R Z1072 u87 87) u117 117),(R (R Z1072 u87 87) u117 117)⟩,⟨(R u57 Z2093 57),(R Z6936 u28 28),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3385,(R (R Z7830 u47 47) u116 116),Z3385,Z3385⟩⟩,⟨⟨(R u71 Z361 71),Z5572,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u91 Z1369 91),(R Z6382 u104 104),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨(R Z2347 u77 77),(R Z7104 u47 47),(R Z2347 u77 77),(R Z2347 u77 77)⟩,Z3823⟩,⟨⟨(R u76 Z598 76),(R Z5802 u107 107),(R u76 Z598 76),(R u76 Z598 76)⟩,⟨(R Z1656 u128 128),(R Z6592 u47 47),(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨Z2659,(R (R (R Z7360 u28 28) u77 77) u116 116),Z2659,Z2659⟩,Z4404⟩,⟨⟨(R u76 Z802 76),(R Z6062 u28 28),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z1828,(R Z6808 u28 28),Z1828,Z1828⟩,⟨(R u121 Z2964 121),(R Z7627 u47 47),(R u121 Z2964 121),(R u121 Z2964 121)⟩,Z4668⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4919 u84 84),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z871,(R Z6108 u77 77),Z871,Z871⟩,⟨(R Z1868 u116 116),(R Z6866 u47 47),(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R (R Z3119 u116 116) u128 128),(R Z7723 u104 104),(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z5165 u84 84),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1116,(R (R Z6274 u77 77) u104 104),Z1116,Z1116⟩,⟨Z2177,(R Z6995 u28 28),Z2177,Z2177⟩,Z3470⟩,⟨⟨(R u26 Z459 26),(R Z5639 u117 117),(R u26 Z459 26),(R u26 Z459 26)⟩,⟨(R u76 Z1439 76),Z6448,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R (R (R (R Z2478 u46 46) u47 47) u64 64) u176 176),(R Z7197 u104 104),(R (R (R (R Z2478 u46 46) u47 47) u64 64) u176 176),(R (R (R (R Z2478 u46 46) u47 47) u64 64) u176 176)⟩,(R Z4108 u117 117)⟩,⟨⟨Z689,Z5958,Z689,Z689⟩,⟨(R u38 Z1724 38),(R Z6654 u104 104),(R u38 Z1724 38),(R u38 Z1724 38)⟩,⟨Z2735,(R Z7469 u104 104),Z2735,Z2735⟩,Z4488⟩⟩,⟨⟨⟨(R u65 Z32 65),Z5016,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z6150 u104 104),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u38 Z1931 38),(R Z6891 u28 28),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u63 Z3229 63),(R (R Z7754 u28 28) u104 104),(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩,⟨⟨(R u7 Z305 7),Z5272,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u7 Z1146 7),Z6316,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2247,(R (R Z7034 u47 47) u116 116),Z2247,Z2247⟩,Z3545⟩,⟨⟨(R u76 Z520 76),Z5687,(R u76 Z520 76),(R u76 Z520 76)⟩,⟨(R u126 Z1536 126),Z6490,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u121 Z2541 121),(R (R Z7285 u104 104) u116 116),(R u121 Z2541 121),(R u121 Z2541 121)⟩,(R Z4167 u84 84)⟩,⟨⟨(R u7 Z716 7),Z5998,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1764 u102 102),(R Z6696 u116 116),(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨(R u120 Z2908 120),(R Z7512 u28 28),(R u120 Z2908 120),(R u120 Z2908 120)⟩,Z4572⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5063 u84 84),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z983,(R Z6194 u28 28),Z983,Z983⟩,⟨(R u71 Z2021 71),(R (R Z6922 u28 28) u77 77),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3352,Z7799,Z3352,Z3352⟩⟩,⟨⟨(R (R u71 Z333 71) u87 87),(R Z5523 u107 107),(R (R u71 Z333 71) u87 87),(R (R u71 Z333 71) u87 87)⟩,⟨(R u57 (R u26 Z1244 26) 57),Z6354,(R u57 (R u26 Z1244 26) 57),(R u57 (R u26 Z1244 26) 57)⟩,⟨(R Z2289 u107 107),Z7068,(R Z2289 u107 107),(R Z2289 u107 107)⟩,Z3689⟩,⟨⟨(R u76 Z586 76),Z5772,(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1614,(R (R Z6552 u28 28) u104 104),Z1614,Z1614⟩,⟨(R Z2612 u116 116),(R Z7326 u77 77),(R Z2612 u116 116),(R Z2612 u116 116)⟩,(R Z4239 u117 117)⟩,⟨⟨(R Z783 u12 12),Z6032,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R Z1816 u107 107),(R Z6762 u116 116),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u121 Z2952 121),(R Z7591 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩,Z4624⟩⟩,⟨⟨⟨Z160,(R (R Z5129 u84 84) u107 107),Z160,Z160⟩,⟨Z1076,(R Z6236 u77 77),Z1076,Z1076⟩,⟨(R u121 Z2115 121),Z6940,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3412,(R Z7837 u47 47),Z3412,Z3412⟩⟩,⟨⟨(R u71 Z366 71),Z5588,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u91 Z1375 91),(R Z6392 u47 47),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R u126 Z2386 126),(R Z7153 u104 104),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3868⟩,⟨⟨Z612,(R (R Z5812 u107 107) u117 117),Z612,Z612⟩,⟨(R u1 Z1663 1),Z6602,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2663 u116 116),(R (R Z7388 u77 77) u104 104),(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z4416⟩,⟨⟨(R u1 Z814 1),Z6074,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1832,Z6823,Z1832,Z1832⟩,⟨Z3018,Z7637,Z3018,Z3018⟩,(R Z4680 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4933 u117 117),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u26 Z879 26),Z6116,(R u26 Z879 26),(R u26 Z879 26)⟩,⟨(R u38 Z1873 38),(R (R Z6875 u47 47) u104 104),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R (R Z7738 u28 28) u47 47),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u38 Z267 38),(R Z5173 u84 84),(R u38 Z267 38),(R u38 Z267 38)⟩,⟨Z1124,(R (R Z6284 u47 47) u77 77),Z1124,Z1124⟩,⟨Z2186,(R (R Z6999 u28 28) u116 116),Z2186,Z2186⟩,Z3495⟩,⟨⟨Z473,(R Z5663 u107 107),Z473,Z473⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),Z6460,(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨Z2493,(R Z7233 u104 104),Z2493,Z2493⟩,(R Z4123 u84 84)⟩,⟨⟨Z695,Z5970,Z695,Z695⟩,⟨Z1740,(R Z6664 u47 47),Z1740,Z1740⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),(R Z7477 u116 116),(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩,(R Z4498 u117 117)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5023 u107 107),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z941 u27 27),(R Z6162 u116 116),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R (R (R (R u38 Z1949 38) u46 46) u54 54) u166 166),Z6895,(R (R (R (R u38 Z1949 38) u46 46) u54 54) u166 166),(R (R (R (R u38 Z1949 38) u46 46) u54 54) u166 166)⟩,⟨(R (R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64) u191 191),(R (R (R Z7760 u28 28) u47 47) u104 104),(R (R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64) u191 191),(R (R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨(R u7 Z315 7),(R Z5279 u107 107),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1193,Z6326,Z1193,Z1193⟩,⟨Z2254,(R Z7051 u116 116),Z2254,Z2254⟩,Z3551⟩,⟨⟨(R u76 Z574 76),Z5693,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R Z1547 u90 90),Z6512,(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨Z2560,(R Z7294 u77 77),Z2560,Z2560⟩,(R (R Z4176 u84 84) u117 117)⟩,⟨⟨(R u71 Z739 71),Z6008,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1770,(R Z6715 u77 77),Z1770,Z1770⟩,⟨(R (R u120 (R (R Z2929 u104 104) u116 116) 120) u128 128),(R (R Z7526 u28 28) u104 104),(R (R u120 (R (R Z2929 u104 104) u116 116) 120) u128 128),(R (R u120 (R (R Z2929 u104 104) u116 116) 120) u128 128)⟩,Z4584⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5106 u84 84) u107 107),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1023,Z6206,Z1023,Z1023⟩,⟨(R u38 Z2032 38),(R Z6926 u77 77),(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨Z3359,(R Z7813 u116 116),Z3359,Z3359⟩⟩,⟨⟨(R u7 Z337 7),Z5530,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z6364 u28 28),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R (R (R (R Z2318 u46 46) u47 47) u61 61) u173 173),Z7073,(R (R (R (R Z2318 u46 46) u47 47) u61 61) u173 173),(R (R (R (R Z2318 u46 46) u47 47) u61 61) u173 173)⟩,Z3696⟩,⟨⟨(R u76 Z590 76),Z5781,(R u76 Z590 76),(R u76 Z590 76)⟩,⟨Z1637,(R (R Z6562 u28 28) u116 116),Z1637,Z1637⟩,⟨Z2623,(R Z7336 u77 77),Z2623,Z2623⟩,Z4376⟩,⟨⟨(R u76 Z791 76),(R Z6040 u77 77),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1820,Z6793,Z1820,Z1820⟩,⟨(R u121 Z2956 121),(R (R Z7595 u28 28) u116 116),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R Z4636 u117 117)⟩⟩,⟨⟨⟨(R Z165 u12 12),(R Z5133 u84 84),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1088,(R Z6244 u77 77),Z1088,Z1088⟩,⟨(R u121 Z2128 121),Z6947,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3422,(R (R Z7843 u47 47) u104 104),Z3422,Z3422⟩⟩,⟨⟨(R u1 Z389 1),(R Z5608 u107 107),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u91 Z1379 91),Z6400,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2429,(R Z7161 u116 116),Z2429,Z2429⟩,Z4056⟩,⟨⟨Z621,(R Z5828 u117 117),Z621,Z621⟩,⟨(R u65 Z1692 65),Z6614,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2670,Z7404,Z2670,Z2670⟩,(R Z4436 u107 107)⟩,⟨⟨(R u1 Z830 1),(R Z6082 u104 104),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1836,(R Z6841 u28 28),Z1836,Z1836⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z7671 u116 116),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩,(R Z4695 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4715 u117 117),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u65 Z849 65),(R Z6092 u47 47),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1846,Z6856,Z1846,Z1846⟩,⟨(R u121 (R u91 Z3059 91) 121),(R (R Z7694 u28 28) u47 47),(R u121 (R u91 Z3059 91) 121),(R u121 (R u91 Z3059 91) 121)⟩⟩,⟨⟨(R Z190 u84 84),(R Z5152 u84 84),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1103,(R (R Z6256 u28 28) u77 77),Z1103,Z1103⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),Z6965,(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,⟨Z3430,(R (R Z7852 u47 47) u116 116),Z3430,Z3430⟩⟩,⟨⟨(R u65 Z422 65),Z5615,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u91 Z1390 91),Z6416,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R Z2451 u127 127),(R (R Z7170 u47 47) u116 116),(R Z2451 u127 127),(R Z2451 u127 127)⟩,(R Z4086 u107 107)⟩,⟨⟨Z654,Z5841,Z654,Z654⟩,⟨(R u65 Z1701 65),(R Z6636 u104 104),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2681,(R Z7439 u104 104),Z2681,Z2681⟩,Z4462⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4977,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z897,(R Z6130 u28 28),Z897,Z897⟩,⟨Z1908,Z6884,Z1908,Z1908⟩,⟨(R u126 Z3204 126),(R (R Z7746 u28 28) u116 116),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R Z295 u102 102),(R Z5185 u84 84),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u7 Z1132 7),Z6296,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R Z2210 u47 47) u171 171),(R Z7022 u104 104),(R (R Z2210 u47 47) u171 171),(R (R Z2210 u47 47) u171 171)⟩,Z3505⟩,⟨⟨(R Z491 u90 90),(R Z5673 u107 107),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1495,Z6472,Z1495,Z1495⟩,⟨(R (R Z2506 u104 104) u128 128),(R (R Z7255 u28 28) u116 116),(R (R Z2506 u104 104) u128 128),(R (R Z2506 u104 104) u128 128)⟩,(R Z4142 u84 84)⟩,⟨⟨(R Z702 u77 77),Z5980,(R Z702 u77 77),(R Z702 u77 77)⟩,⟨Z1754,(R (R Z6678 u47 47) u104 104),Z1754,Z1754⟩,⟨(R u63 Z2836 63),Z7490,(R u63 Z2836 63),(R u63 Z2836 63)⟩,(R Z4556 u107 107)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5040,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z971,Z6176,Z971,Z971⟩,⟨(R u7 Z1987 7),Z6900,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3322,(R (R Z7767 u28 28) u47 47),Z3322,Z3322⟩⟩,⟨⟨(R u71 Z320 71),Z5296,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1207 u56 56),(R Z6338 u47 47),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R u76 Z2281 76),(R Z7060 u77 77),(R u76 Z2281 76),(R u76 Z2281 76)⟩,Z3642⟩,⟨⟨(R u76 Z579 76),(R Z5754 u107 107),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R u63 Z1569 63),(R Z6534 u28 28),(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨(R (R (R Z2586 u54 54) u58 58) u178 178),(R Z7300 u77 77),(R (R (R Z2586 u54 54) u58 58) u178 178),(R (R (R Z2586 u54 54) u58 58) u178 178)⟩,(R Z4219 u107 107)⟩,⟨⟨(R Z754 u77 77),(R Z6018 u47 47),(R Z754 u77 77),(R Z754 u77 77)⟩,⟨Z1790,Z6735,Z1790,Z1790⟩,⟨(R u57 Z2945 57),(R (R Z7559 u104 104) u116 116),(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4598 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5113 u84 84),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1049,Z6218,Z1049,Z1049⟩,⟨(R u57 Z2086 57),Z6932,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3378,(R (R Z7825 u104 104) u116 116),Z3378,Z3378⟩⟩,⟨⟨(R u7 Z342 7),Z5564,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R (R (R u26 Z1312 26) u28 28) u58 58) u154 154),Z6376,(R (R (R (R u26 Z1312 26) u28 28) u58 58) u154 154),(R (R (R (R u26 Z1312 26) u28 28) u58 58) u154 154)⟩,⟨(R Z2344 u77 77),Z7078,(R Z2344 u77 77),(R Z2344 u77 77)⟩,Z3793⟩,⟨⟨(R u76 Z595 76),(R Z5796 u107 107),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1649,(R Z6584 u104 104),Z1649,Z1649⟩,⟨Z2656,(R (R Z7356 u28 28) u77 77),Z2656,Z2656⟩,Z4392⟩,⟨⟨Z799,Z6052,Z799,Z799⟩,⟨Z1825,Z6799,Z1825,Z1825⟩,⟨(R u121 Z2961 121),(R Z7621 u116 116),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R Z4660 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4909 u84 84),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u65 Z856 65),Z6102,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R Z1865 u104 104) u116 116),Z6863,(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R Z7713 u104 104),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z5160 u84 84) u107 107),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1113,(R Z6268 u77 77),Z1113,Z1113⟩,⟨Z2164,(R Z6982 u28 28),Z2164,Z2164⟩,Z3446⟩,⟨⟨Z440,Z5630,Z440,Z440⟩,⟨(R u91 (R u76 Z1426 76) 91),Z6434,(R u91 (R u76 Z1426 76) 91),(R u91 (R u76 Z1426 76) 91)⟩,⟨Z2472,(R (R Z7186 u77 77) u116 116),Z2472,Z2472⟩,Z4100⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),(R Z5864 u117 117),(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨(R u38 Z1713 38),(R Z6646 u116 116),(R u38 Z1713 38),(R u38 Z1713 38)⟩,⟨(R Z2689 u56 56),(R (R Z7451 u28 28) u116 116),(R Z2689 u56 56),(R Z2689 u56 56)⟩,(R Z4478 u107 107)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z5000,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z913 u84 84),Z6144,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R Z1923 u117 117),Z6888,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u126 Z3208 126),(R (R Z7751 u28 28) u47 47),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u7 Z302 7),Z5245,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u7 Z1141 7),(R Z6310 u28 28),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2243,(R (R Z7029 u104 104) u116 116),Z2243,Z2243⟩,Z3522⟩,⟨⟨(R (R Z517 u12 12) u27 27),Z5681,(R (R Z517 u12 12) u27 27),(R (R Z517 u12 12) u27 27)⟩,⟨(R Z1499 u77 77),(R Z6484 u47 47),(R Z1499 u77 77),(R Z1499 u77 77)⟩,⟨(R u57 Z2516 57),(R Z7278 u104 104),(R u57 Z2516 57),(R u57 Z2516 57)⟩,(R (R Z4156 u84 84) u107 107)⟩,⟨⟨(R u7 Z707 7),(R Z5992 u28 28),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1761 u102 102),(R Z6688 u104 104),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R Z2848 u56 56),(R Z7502 u28 28),(R Z2848 u56 56),(R Z2848 u56 56)⟩,Z4564⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5047 u117 117),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z977,Z6184,Z977,Z977⟩,⟨(R u71 Z2016 71),(R Z6919 u77 77),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3326,(R Z7787 u104 104),Z3326,Z3326⟩⟩,⟨⟨(R u71 Z327 71),Z5305,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R Z1229 u84 84) u87 87),Z6348,(R (R Z1229 u84 84) u87 87),(R (R Z1229 u84 84) u87 87)⟩,⟨(R u76 Z2286 76),(R Z7064 u77 77),(R u76 Z2286 76),(R u76 Z2286 76)⟩,Z3649⟩,⟨⟨(R u76 Z583 76),Z5766,(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R u91 Z1591 91),(R Z6544 u28 28),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R Z2608 u116 116),(R Z7309 u77 77),(R Z2608 u116 116),(R Z2608 u116 116)⟩,Z4232⟩,⟨⟨Z778,Z6026,Z778,Z778⟩,⟨(R Z1813 u107 107),Z6757,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u121 Z2949 121),(R Z7588 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R (R Z4608 u107 107) u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z5123 u84 84) u117 117),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z1073 u87 87) u117 117),(R Z6228 u116 116),(R (R Z1073 u87 87) u117 117),(R (R Z1073 u87 87) u117 117)⟩,⟨(R u57 Z2095 57),Z6937,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3386,(R Z7831 u47 47),Z3386,Z3386⟩⟩,⟨⟨(R u71 Z362 71),Z5575,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u91 Z1370 91),(R Z6384 u104 104),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R u126 Z2377 126),(R (R Z7132 u28 28) u104 104),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3824⟩,⟨⟨Z603,(R (R Z5803 u107 107) u117 117),Z603,Z603⟩,⟨(R Z1657 u128 128),(R Z6594 u116 116),(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R Z2660 u116 116),(R (R Z7365 u77 77) u104 104),(R Z2660 u116 116),(R Z2660 u116 116)⟩,(R Z4405 u117 117)⟩,⟨⟨(R u76 Z803 76),(R Z6064 u28 28),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1829,Z6809,Z1829,Z1829⟩,⟨(R u126 (R u121 Z2992 121) 126),(R (R Z7630 u47 47) u116 116),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,Z4675⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4928 u107 107),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u26 Z873 26),Z6110,(R u26 Z873 26),(R u26 Z873 26)⟩,⟨(R (R Z1869 u104 104) u116 116),(R Z6867 u116 116),(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,⟨(R Z3120 u128 128),(R (R Z7724 u47 47) u104 104),(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5167 u84 84),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1118,(R (R Z6276 u77 77) u104 104),Z1118,Z1118⟩,⟨Z2180,(R (R Z6996 u28 28) u104 104),Z2180,Z2180⟩,Z3471⟩,⟨⟨(R Z462 u12 12),Z5641,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1447,Z6452,Z1447,Z1447⟩,⟨Z2481,(R Z7199 u47 47),Z2481,Z2481⟩,Z4114⟩,⟨⟨Z691,Z5962,Z691,Z691⟩,⟨Z1726,(R Z6656 u104 104),Z1726,Z1726⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),(R Z7471 u47 47),(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩,Z4490⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z5017 u117 117),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z917,Z6154,Z917,Z917⟩,⟨(R u38 Z1937 38),Z6892,(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R (R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64) u191 191),(R (R Z7756 u28 28) u47 47),(R (R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64) u191 191),(R (R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨(R u7 Z306 7),(R Z5273 u117 117),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1148 7),Z6318,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2248,(R Z7037 u77 77),Z2248,Z2248⟩,Z3547⟩,⟨⟨(R u91 (R u76 Z522 76) 91),Z5688,(R u91 (R u76 Z522 76) 91),(R u91 (R u76 Z522 76) 91)⟩,⟨(R u126 Z1541 126),Z6492,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u121 Z2542 121),(R Z7288 u116 116),(R u121 Z2542 121),(R u121 Z2542 121)⟩,(R Z4168 u84 84)⟩,⟨⟨(R u7 Z719 7),Z6002,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1765,(R (R Z6704 u47 47) u116 116),Z1765,Z1765⟩,⟨(R (R u120 (R (R Z2925 u104 104) u116 116) 120) u128 128),Z7516,(R (R u120 (R (R Z2925 u104 104) u116 116) 120) u128 128),(R (R u120 (R (R Z2925 u104 104) u116 116) 120) u128 128)⟩,(R Z4576 u117 117)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5066 u84 84),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z986,Z6198,Z986,Z986⟩,⟨(R u71 Z2022 71),(R Z6923 u77 77),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3353,(R Z7801 u116 116),Z3353,Z3353⟩⟩,⟨⟨Z334,Z5525,Z334,Z334⟩,⟨(R u57 (R u26 Z1245 26) 57),Z6356,(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨Z2295,Z7069,Z2295,Z2295⟩,Z3690⟩,⟨⟨(R u76 Z587 76),Z5774,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R Z6554 u28 28),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2613,(R Z7332 u77 77),Z2613,Z2613⟩,Z4247⟩,⟨⟨(R u76 Z785 76),Z6034,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R Z1817 u107 107),(R Z6764 u77 77),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u121 Z2953 121),(R (R Z7592 u28 28) u104 104),(R u121 Z2953 121),(R u121 Z2953 121)⟩,Z4628⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z5130 u84 84),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1077,(R Z6238 u77 77),Z1077,Z1077⟩,⟨(R u121 Z2117 121),(R Z6941 u104 104),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3413,(R Z7838 u116 116),Z3413,Z3413⟩⟩,⟨⟨(R u71 Z368 71),Z5591,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u91 Z1376 91),(R Z6394 u116 116),(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨(R u126 Z2390 126),(R Z7155 u47 47),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3918⟩,⟨⟨Z615,(R Z5819 u117 117),Z615,Z615⟩,⟨(R u1 Z1666 1),Z6604,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2664 u116 116),(R (R (R Z7390 u77 77) u104 104) u116 116),(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z4422⟩,⟨⟨(R u1 Z817 1),Z6076,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1833,(R Z6829 u28 28),Z1833,Z1833⟩,⟨(R u63 (R u57 Z3019 57) 63),(R (R Z7649 u28 28) u47 47),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩,Z4685⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4935,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u26 Z882 26),Z6118,(R u26 Z882 26),(R u26 Z882 26)⟩,⟨(R u38 Z1874 38),(R (R Z6876 u104 104) u116 116),(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨(R u126 (R u121 Z3157 121) 126),(R (R Z7739 u28 28) u116 116),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z268,(R Z5176 u84 84),Z268,Z268⟩,⟨Z1125,(R (R Z6286 u77 77) u116 116),Z1125,Z1125⟩,⟨Z2187,(R Z7004 u104 104),Z2187,Z2187⟩,Z3498⟩,⟨⟨(R u76 Z477 76),Z5665,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),Z6462,(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,⟨(R (R Z2501 u104 104) u128 128),(R Z7236 u116 116),(R (R Z2501 u104 104) u128 128),(R (R Z2501 u104 104) u128 128)⟩,(R Z4124 u84 84)⟩,⟨⟨Z696,Z5972,Z696,Z696⟩,⟨Z1741,(R Z6666 u116 116),Z1741,Z1741⟩,⟨(R u126 (R u120 Z2809 120) 126),(R Z7479 u104 104),(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩,Z4506⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5025 u107 107) u117 117),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z942 u27 27),Z6168,(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R (R (R (R u38 Z1950 38) u46 46) u54 54) u166 166),(R Z6896 u104 104),(R (R (R (R u38 Z1950 38) u46 46) u54 54) u166 166),(R (R (R (R u38 Z1950 38) u46 46) u54 54) u166 166)⟩,⟨Z3317,(R (R (R Z7761 u28 28) u104 104) u116 116),Z3317,Z3317⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z5281 u107 107) u117 117),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1196,Z6328,Z1196,Z1196⟩,⟨Z2256,(R Z7054 u77 77),Z2256,Z2256⟩,Z3609⟩,⟨⟨(R u76 Z575 76),Z5696,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1553,(R Z6516 u104 104),Z1553,Z1553⟩,⟨Z2576,(R Z7295 u77 77),Z2576,Z2576⟩,(R Z4184 u84 84)⟩,⟨⟨(R u71 Z740 71),(R Z6010 u104 104),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1773,Z6716,Z1773,Z1773⟩,⟨(R (R u120 (R (R Z2930 u104 104) u116 116) 120) u128 128),(R (R Z7528 u28 28) u47 47),(R (R u120 (R (R Z2930 u104 104) u116 116) 120) u128 128),(R (R u120 (R (R Z2930 u104 104) u116 116) 120) u128 128)⟩,(R Z4591 u107 107)⟩⟩,⟨⟨⟨Z87,(R Z5108 u84 84),Z87,Z87⟩,⟨Z1032,Z6208,Z1032,Z1032⟩,⟨(R u38 Z2041 38),(R (R Z6927 u77 77) u104 104),(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨Z3372,(R Z7821 u116 116),Z3372,Z3372⟩⟩,⟨⟨(R u7 Z338 7),Z5549,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u121 Z1279 121),Z6366,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R (R (R Z2319 u46 46) u47 47) u61 61) u173 173),Z7074,(R (R (R (R Z2319 u46 46) u47 47) u61 61) u173 173),(R (R (R (R Z2319 u46 46) u47 47) u61 61) u173 173)⟩,Z3725⟩,⟨⟨(R u76 Z591 76),(R Z5784 u117 117),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨Z1638,(R (R Z6564 u28 28) u116 116),Z1638,Z1638⟩,⟨Z2632,(R Z7337 u77 77),Z2632,Z2632⟩,Z4384⟩,⟨⟨(R u76 Z795 76),Z6042,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1821,Z6794,Z1821,Z1821⟩,⟨(R u121 Z2957 121),(R Z7596 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩,Z4643⟩⟩,⟨⟨⟨(R Z166 u12 12),(R Z5136 u84 84),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),(R Z6246 u77 77),(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨(R Z2131 u107 107),(R Z6949 u28 28),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3424,(R (R Z7844 u104 104) u116 116),Z3424,Z3424⟩⟩,⟨⟨(R u1 Z392 1),Z5610,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u91 Z1381 91),Z6404,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2431,(R Z7163 u104 104),Z2431,Z2431⟩,Z4068⟩,⟨⟨Z623,Z5830,Z623,Z623⟩,⟨(R u65 Z1694 65),(R Z6620 u47 47),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2674,(R Z7413 u28 28),Z2674,Z2674⟩,Z4439⟩,⟨⟨(R u65 Z840 65),(R Z6084 u104 104),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1837,(R (R Z6843 u28 28) u104 104),Z1837,Z1837⟩,⟨(R u63 (R u57 Z3030 57) 63),(R Z7675 u47 47),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩,(R Z4696 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4716 u117 117),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z851 65),(R Z6094 u116 116),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1848,(R Z6858 u104 104),Z1848,Z1848⟩,⟨Z3071,(R (R Z7695 u28 28) u116 116),Z3071,Z3071⟩⟩,⟨⟨Z194,(R Z5155 u84 84),Z194,Z194⟩,⟨Z1105,(R Z6258 u77 77),Z1105,Z1105⟩,⟨(R (R Z2160 u58 58) u170 170),(R Z6972 u28 28),(R (R Z2160 u58 58) u170 170),(R (R Z2160 u58 58) u170 170)⟩,Z3441⟩,⟨⟨(R u65 Z427 65),(R (R Z5621 u107 107) u117 117),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u91 Z1391 91),Z6424,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R (R Z2452 u107 107) u127 127),(R Z7173 u77 77),(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,(R Z4088 u107 107)⟩,⟨⟨Z657,(R Z5848 u117 117),Z657,Z657⟩,⟨(R u65 Z1703 65),Z6638,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2682,(R Z7442 u116 116),Z2682,Z2682⟩,Z4463⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4987 u117 117),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z909,Z6134,Z909,Z909⟩,⟨(R (R Z1920 u102 102) u117 117),(R Z6885 u77 77),(R (R Z1920 u102 102) u117 117),(R (R Z1920 u102 102) u117 117)⟩,⟨(R u126 Z3205 126),(R Z7748 u28 28),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R Z296 u102 102),(R (R Z5188 u84 84) u117 117),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u7 Z1135 7),Z6298,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R Z2212 u47 47) u171 171),(R Z7025 u116 116),(R (R Z2212 u47 47) u171 171),(R (R Z2212 u47 47) u171 171)⟩,Z3517⟩,⟨⟨Z493,(R Z5674 u107 107),Z493,Z493⟩,⟨(R Z1496 u77 77),(R Z6476 u104 104),(R Z1496 u77 77),(R Z1496 u77 77)⟩,⟨Z2507,(R Z7260 u104 104),Z2507,Z2507⟩,(R Z4152 u84 84)⟩,⟨⟨(R Z703 u77 77),Z5982,(R Z703 u77 77),(R Z703 u77 77)⟩,⟨Z1758,(R (R Z6680 u47 47) u104 104),Z1758,Z1758⟩,⟨Z2837,(R Z7491 u28 28),Z2837,Z2837⟩,Z4559⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5042,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z973,Z6178,Z973,Z973⟩,⟨(R u7 Z1990 7),(R Z6912 u104 104),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3323,(R (R Z7768 u28 28) u116 116),Z3323,Z3323⟩⟩,⟨⟨(R u71 Z322 71),Z5298,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u120 Z1223 120),(R Z6340 u47 47),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u76 Z2283 76),(R Z7061 u77 77),(R u76 Z2283 76),(R u76 Z2283 76)⟩,Z3644⟩,⟨⟨(R u76 Z580 76),(R Z5755 u107 107),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R Z1574 u27 27),(R Z6536 u28 28),(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨Z2596,(R (R Z7302 u77 77) u104 104),Z2596,Z2596⟩,Z4224⟩,⟨⟨Z758,(R Z6020 u47 47),Z758,Z758⟩,⟨Z1794,Z6741,Z1794,Z1794⟩,⟨(R u57 Z2946 57),(R Z7561 u47 47),(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R Z4600 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5115 u84 84),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1054,(R Z6222 u47 47),Z1054,Z1054⟩,⟨(R u57 Z2089 57),Z6933,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3382,(R Z7827 u47 47),Z3382,Z3382⟩⟩,⟨⟨(R u7 Z343 7),Z5566,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58) u154 154),Z6378,(R (R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58) u154 154),(R (R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58) u154 154)⟩,⟨(R Z2345 u77 77),Z7081,(R Z2345 u77 77),(R Z2345 u77 77)⟩,Z3795⟩,⟨⟨(R u76 Z596 76),(R (R Z5798 u107 107) u117 117),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R Z1654 u128 128),Z6586,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨Z2657,(R (R (R Z7357 u28 28) u77 77) u104 104),Z2657,Z2657⟩,Z4400⟩,⟨⟨Z800,Z6056,Z800,Z800⟩,⟨Z1826,Z6800,Z1826,Z1826⟩,⟨(R u121 Z2962 121),Z7622,(R u121 Z2962 121),(R u121 Z2962 121)⟩,Z4666⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4912 u84 84) u107 107),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z859,Z6104,Z859,Z859⟩,⟨(R Z1866 u104 104),(R Z6864 u104 104),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),(R Z7718 u104 104),(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R Z5161 u84 84) u107 107) u117 117),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1114,(R Z6270 u77 77),Z1114,Z1114⟩,⟨Z2171,Z6986,Z2171,Z2171⟩,Z3447⟩,⟨⟨(R u26 Z446 26),Z5636,(R u26 Z446 26),(R u26 Z446 26)⟩,⟨(R u91 Z1427 91),(R Z6438 u47 47),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R (R (R (R Z2475 u46 46) u47 47) u64 64) u176 176),Z7193,(R (R (R (R Z2475 u46 46) u47 47) u64 64) u176 176),(R (R (R (R Z2475 u46 46) u47 47) u64 64) u176 176)⟩,Z4103⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),Z5954,(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨(R u38 Z1718 38),(R Z6648 u116 116),(R u38 Z1718 38),(R u38 Z1718 38)⟩,⟨(R Z2691 u56 56),(R Z7456 u104 104),(R Z2691 u56 56),(R Z2691 u56 56)⟩,Z4483⟩⟩,⟨⟨⟨(R u65 Z30 65),Z5014,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z914 u84 84) u90 90),Z6146,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u38 Z1925 38),Z6889,(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R u126 Z3209 126),(R (R Z7752 u28 28) u116 116),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u7 Z303 7),Z5256,(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R u7 Z1143 7),(R Z6312 u28 28),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2244,(R Z7031 u47 47),Z2244,Z2244⟩,Z3524⟩,⟨⟨(R (R Z518 u12 12) u27 27),(R Z5683 u117 117),(R (R Z518 u12 12) u27 27),(R (R Z518 u12 12) u27 27)⟩,⟨(R u126 Z1530 126),(R Z6486 u116 116),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u57 Z2518 57),(R Z7281 u116 116),(R u57 Z2518 57),(R u57 Z2518 57)⟩,(R Z4160 u84 84)⟩,⟨⟨(R u7 Z710 7),Z5994,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1762,(R Z6690 u47 47),Z1762,Z1762⟩,⟨(R u120 Z2857 120),Z7506,(R u120 Z2857 120),(R u120 Z2857 120)⟩,Z4568⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5049,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z980,Z6186,Z980,Z980⟩,⟨(R u71 Z2018 71),(R Z6920 u77 77),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3328,(R (R Z7794 u47 47) u116 116),Z3328,Z3328⟩⟩,⟨⟨(R u71 Z329 71),(R Z5308 u117 117),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1235,Z6350,Z1235,Z1235⟩,⟨(R u76 Z2287 76),(R (R Z7066 u77 77) u116 116),(R u76 Z2287 76),(R u76 Z2287 76)⟩,Z3651⟩,⟨⟨(R u76 Z584 76),Z5768,(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R (R Z1603 u87 87) u127 127),(R Z6546 u28 28),(R (R Z1603 u87 87) u127 127),(R (R Z1603 u87 87) u127 127)⟩,⟨(R Z2610 u116 116),(R Z7314 u77 77),(R Z2610 u116 116),(R Z2610 u116 116)⟩,Z4233⟩,⟨⟨(R Z779 u12 12),Z6028,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1814,(R Z6759 u104 104),Z1814,Z1814⟩,⟨(R u121 Z2950 121),(R Z7589 u28 28),(R u121 Z2950 121),(R u121 Z2950 121)⟩,(R Z4614 u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z5125 u84 84),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1074 u117 117),Z6232,(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R u57 Z2097 57),Z6938,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3388,(R (R Z7834 u47 47) u104 104),Z3388,Z3388⟩⟩,⟨⟨(R u71 Z363 71),Z5579,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u91 Z1372 91),Z6386,(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R u126 Z2380 126),(R Z7133 u28 28),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3854⟩,⟨⟨Z606,(R Z5805 u107 107),Z606,Z606⟩,⟨(R Z1658 u128 128),(R Z6596 u116 116),(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨(R Z2661 u116 116),(R (R Z7378 u77 77) u104 104),(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z4414⟩,⟨⟨Z808,Z6068,Z808,Z808⟩,⟨Z1830,Z6811,Z1830,Z1830⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7631 u47 47),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,Z4676⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4931,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u26 Z875 26),Z6112,(R u26 Z875 26),(R u26 Z875 26)⟩,⟨(R (R Z1870 u104 104) u116 116),(R Z6871 u47 47),(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨(R Z3121 u116 116),(R (R Z7725 u104 104) u116 116),(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨Z247,(R Z5170 u84 84),Z247,Z247⟩,⟨Z1121,(R Z6278 u77 77),Z1121,Z1121⟩,⟨Z2183,(R Z6997 u28 28),Z2183,Z2183⟩,Z3472⟩,⟨⟨(R u76 Z467 76),Z5645,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1461,(R Z6454 u28 28),Z1461,Z1461⟩,⟨Z2484,(R Z7217 u28 28),Z2484,Z2484⟩,Z4115⟩,⟨⟨Z692,(R Z5966 u77 77),Z692,Z692⟩,⟨(R u38 Z1729 38),Z6658,(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨(R (R (R Z2741 u54 54) u61 61) u181 181),(R Z7472 u116 116),(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩,Z4491⟩⟩,⟨⟨⟨(R u65 Z34 65),Z5019,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z938 u27 27),(R Z6158 u47 47),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R (R (R (R u38 Z1945 38) u46 46) u54 54) u166 166),Z6893,(R (R (R (R u38 Z1945 38) u46 46) u54 54) u166 166),(R (R (R (R u38 Z1945 38) u46 46) u54 54) u166 166)⟩,⟨(R (R (R u63 (R Z3233 u61 61) 63) u64 64) u191 191),(R (R Z7757 u28 28) u116 116),(R (R (R u63 (R Z3233 u61 61) 63) u64 64) u191 191),(R (R (R u63 (R Z3233 u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨(R u7 Z310 7),Z5275,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u7 Z1149 7),Z6322,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2250,Z7038,Z2250,Z2250⟩,Z3548⟩,⟨⟨(R u91 (R u76 Z525 76) 91),(R Z5689 u117 117),(R u91 (R u76 Z525 76) 91),(R u91 (R u76 Z525 76) 91)⟩,⟨(R u126 Z1542 126),Z6500,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u121 Z2547 121),(R (R Z7290 u47 47) u116 116),(R u121 Z2547 121),(R u121 Z2547 121)⟩,(R Z4170 u84 84)⟩,⟨⟨(R u7 Z722 7),Z6004,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1767,(R Z6708 u47 47),Z1767,Z1767⟩,⟨(R (R u120 (R Z2926 u116 116) 120) u128 128),(R Z7523 u28 28),(R (R u120 (R Z2926 u116 116) 120) u128 128),(R (R u120 (R Z2926 u116 116) 120) u128 128)⟩,Z4582⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5067 u84 84),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z989,Z6200,Z989,Z989⟩,⟨(R u71 Z2023 71),(R Z6924 u77 77),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3355,(R Z7808 u104 104),Z3355,Z3355⟩⟩,⟨⟨(R u7 Z335 7),Z5526,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z6360,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2313,Z7070,Z2313,Z2313⟩,Z3691⟩,⟨⟨(R u76 Z588 76),(R Z5775 u117 117),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R Z6558 u28 28) u47 47),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2619,(R (R Z7333 u28 28) u77 77),Z2619,Z2619⟩,Z4248⟩,⟨⟨Z788,Z6036,Z788,Z788⟩,⟨Z1818,(R Z6765 u77 77),Z1818,Z1818⟩,⟨(R u121 Z2954 121),(R Z7593 u28 28),(R u121 Z2954 121),(R u121 Z2954 121)⟩,Z4631⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z5131 u84 84),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1079,(R Z6240 u77 77),Z1079,Z1079⟩,⟨(R u121 Z2119 121),Z6942,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3415,(R (R Z7840 u47 47) u116 116),Z3415,Z3415⟩⟩,⟨⟨(R Z386 u104 104),Z5592,(R Z386 u104 104),(R Z386 u104 104)⟩,⟨(R u91 Z1377 91),(R Z6396 u116 116),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨(R u126 Z2393 126),(R Z7156 u116 116),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3967⟩,⟨⟨Z618,Z5821,Z618,Z618⟩,⟨(R u1 Z1672 1),Z6606,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2665,(R (R Z7392 u47 47) u77 77),Z2665,Z2665⟩,Z4424⟩,⟨⟨(R u1 Z823 1),Z6078,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1834,Z6833,Z1834,Z1834⟩,⟨(R u57 Z3020 57),(R (R Z7650 u28 28) u116 116),(R u57 Z3020 57),(R u57 Z3020 57)⟩,Z4687⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4969,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z883,Z6120,Z883,Z883⟩,⟨(R u38 Z1879 38),(R Z6878 u47 47),(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R u126 Z3197 126),(R Z7741 u28 28),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z287,(R Z5178 u84 84),Z287,Z287⟩,⟨Z1126,(R (R Z6288 u77 77) u116 116),Z1126,Z1126⟩,⟨Z2188,(R Z7007 u116 116),Z2188,Z2188⟩,Z3500⟩,⟨⟨(R u76 Z479 76),Z5666,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),Z6464,(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨(R Z2503 u128 128),(R Z7243 u104 104),(R Z2503 u128 128),(R Z2503 u128 128)⟩,(R Z4135 u84 84)⟩,⟨⟨(R Z699 u77 77),Z5974,(R Z699 u77 77),(R Z699 u77 77)⟩,⟨Z1746,(R Z6668 u116 116),Z1746,Z1746⟩,⟨(R u126 (R u120 Z2813 120) 126),(R (R Z7481 u104 104) u116 116),(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩,Z4508⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5027 u107 107),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z943 u27 27),(R Z6170 u77 77),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨Z1977,Z6897,Z1977,Z1977⟩,⟨Z3318,(R (R Z7763 u28 28) u47 47),Z3318,Z3318⟩⟩,⟨⟨(R u7 Z317 7),(R Z5283 u107 107),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1203,(R Z6330 u104 104),Z1203,Z1203⟩,⟨Z2259,(R Z7055 u77 77),Z2259,Z2259⟩,Z3610⟩,⟨⟨(R u76 Z576 76),Z5700,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R u63 Z1557 63),(R Z6524 u47 47),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R Z7297 u28 28) u77 77),(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R (R Z2581 u54 54) u58 58) u178 178)⟩,Z4199⟩,⟨⟨(R u71 Z748 71),(R Z6012 u104 104),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1782,(R Z6729 u116 116),Z1782,Z1782⟩,⟨(R u57 Z2939 57),(R (R Z7529 u28 28) u116 116),(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R Z4592 u107 107)⟩⟩,⟨⟨⟨Z88,(R Z5109 u84 84),Z88,Z88⟩,⟨Z1044,Z6212,Z1044,Z1044⟩,⟨(R u38 Z2045 38),(R Z6928 u77 77),(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨Z3373,Z7822,Z3373,Z3373⟩⟩,⟨⟨(R u7 Z339 7),(R Z5557 u107 107),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u121 Z1280 121),Z6368,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),Z7075,(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,Z3727⟩,⟨⟨(R u76 Z592 76),(R Z5790 u107 107),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1640,Z6572,Z1640,Z1640⟩,⟨Z2651,(R (R Z7338 u77 77) u104 104),Z2651,Z2651⟩,(R Z4388 u107 107)⟩,⟨⟨(R u76 Z796 76),Z6044,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1822,Z6795,Z1822,Z1822⟩,⟨(R u121 Z2958 121),Z7612,(R u121 Z2958 121),(R u121 Z2958 121)⟩,Z4644⟩⟩,⟨⟨⟨(R u76 Z178 76),(R (R Z5148 u84 84) u107 107),(R u76 Z178 76),(R u76 Z178 76)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),(R Z6248 u77 77),(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨Z2136,Z6953,Z2136,Z2136⟩,⟨Z3425,(R (R (R Z7846 u47 47) u104 104) u116 116),Z3425,Z3425⟩⟩,⟨⟨(R u1 Z398 1),Z5611,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u91 Z1384 91),Z6408,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R (R Z2448 u107 107) u127 127),(R (R Z7165 u104 104) u116 116),(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,Z4072⟩,⟨⟨Z625,(R Z5833 u117 117),Z625,Z625⟩,⟨(R u65 Z1695 65),(R Z6622 u116 116),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2675,Z7416,Z2675,Z2675⟩,Z4448⟩,⟨⟨(R u65 Z843 65),Z6086,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1838,(R Z6844 u28 28),Z1838,Z1838⟩,⟨(R u57 Z3032 57),(R Z7676 u116 116),(R u57 Z3032 57),(R u57 Z3032 57)⟩,Z4702⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4904 u84 84),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z853 65),(R Z6096 u116 116),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1853,Z6859,Z1853,Z1853⟩,⟨(R (R (R Z3092 u58 58) u64 64) u188 188),(R Z7700 u104 104),(R (R (R Z3092 u58 58) u64 64) u188 188),(R (R (R Z3092 u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z5158 u84 84) u107 107),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1107,(R Z6260 u77 77),Z1107,Z1107⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),Z6976,(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,Z3443⟩,⟨⟨(R u65 Z428 65),(R Z5623 u107 107),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u91 Z1392 91),Z6428,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R (R Z2453 u107 107) u127 127),(R Z7179 u77 77),(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,Z4092⟩,⟨⟨Z663,Z5855,Z663,Z663⟩,⟨(R u65 Z1704 65),(R Z6642 u47 47),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2686,(R Z7445 u28 28),Z2686,Z2686⟩,Z4464⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4989,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z911 u84 84) u90 90),Z6138,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R (R Z1921 u102 102) u117 117),Z6886,(R (R Z1921 u102 102) u117 117),(R (R Z1921 u102 102) u117 117)⟩,⟨(R u126 Z3206 126),(R (R Z7749 u28 28) u104 104),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R Z297 u102 102),Z5233,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R u7 Z1137 7),Z6302,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R Z2215 u47 47) u171 171),(R Z7027 u104 104),(R (R Z2215 u47 47) u171 171),(R (R Z2215 u47 47) u171 171)⟩,Z3519⟩,⟨⟨(R (R Z514 u12 12) u27 27),(R (R Z5676 u107 107) u117 117),(R (R Z514 u12 12) u27 27),(R (R Z514 u12 12) u27 27)⟩,⟨(R Z1497 u77 77),Z6478,(R Z1497 u77 77),(R Z1497 u77 77)⟩,⟨(R u57 Z2509 57),(R Z7273 u104 104),(R u57 Z2509 57),(R u57 Z2509 57)⟩,(R (R Z4154 u84 84) u107 107)⟩,⟨⟨Z704,Z5984,Z704,Z704⟩,⟨(R Z1759 u102 102),(R (R Z6682 u104 104) u116 116),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u63 Z2839 63),(R Z7496 u104 104),(R u63 Z2839 63),(R u63 Z2839 63)⟩,Z4560⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5043 u117 117),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z974,Z6180,Z974,Z974⟩,⟨(R u7 Z1993 7),(R Z6915 u116 116),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3324,(R Z7777 u104 104),Z3324,Z3324⟩⟩,⟨⟨(R u71 Z324 71),(R Z5299 u117 117),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u120 Z1224 120),(R Z6342 u116 116),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u76 Z2284 76),(R Z7062 u77 77),(R u76 Z2284 76),(R u76 Z2284 76)⟩,Z3645⟩,⟨⟨(R u76 Z581 76),(R (R Z5757 u107 107) u117 117),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R u91 Z1580 91),(R Z6538 u28 28),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2605,(R Z7303 u77 77),Z2605,Z2605⟩,Z4228⟩,⟨⟨Z773,(R Z6022 u116 116),Z773,Z773⟩,⟨Z1797,(R Z6743 u104 104),Z1797,Z1797⟩,⟨(R u57 Z2947 57),(R Z7568 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4602 u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z5121 u84 84),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1070 u87 87),(R Z6224 u47 47),(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨(R u57 Z2091 57),Z6934,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3384,(R Z7828 u116 116),Z3384,Z3384⟩⟩,⟨⟨(R u7 Z344 7),Z5570,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u91 Z1368 91),Z6380,(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨(R Z2346 u77 77),(R Z7097 u28 28),(R Z2346 u77 77),(R Z2346 u77 77)⟩,Z3799⟩,⟨⟨(R u76 Z597 76),(R Z5800 u107 107),(R u76 Z597 76),(R u76 Z597 76)⟩,⟨(R Z1655 u128 128),Z6588,(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨Z2658,(R (R Z7358 u28 28) u77 77),Z2658,Z2658⟩,Z4403⟩,⟨⟨(R u76 Z801 76),Z6060,(R u76 Z801 76),(R u76 Z801 76)⟩,⟨Z1827,(R Z6801 u104 104),Z1827,Z1827⟩,⟨(R u121 Z2963 121),(R (R Z7625 u104 104) u116 116),(R u121 Z2963 121),(R u121 Z2963 121)⟩,Z4667⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4915 u84 84),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z864,(R Z6106 u77 77),Z864,Z864⟩,⟨(R (R Z1867 u104 104) u116 116),Z6865,(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨(R (R Z3118 u116 116) u128 128),(R Z7721 u116 116),(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z5163 u84 84) u107 107),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1115,(R Z6272 u77 77),Z1115,Z1115⟩,⟨Z2173,(R Z6993 u28 28),Z2173,Z2173⟩,Z3469⟩,⟨⟨(R u26 Z450 26),Z5638,(R u26 Z450 26),(R u26 Z450 26)⟩,⟨(R u91 (R u76 Z1430 76) 91),(R Z6440 u47 47),(R u91 (R u76 Z1430 76) 91),(R u91 (R u76 Z1430 76) 91)⟩,⟨(R (R (R (R Z2477 u46 46) u47 47) u64 64) u176 176),Z7195,(R (R (R (R Z2477 u46 46) u47 47) u64 64) u176 176),(R (R (R (R Z2477 u46 46) u47 47) u64 64) u176 176)⟩,Z4104⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),Z5956,(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨(R u38 Z1723 38),Z6652,(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨Z2731,Z7461,Z2731,Z2731⟩,Z4484⟩⟩,⟨⟨⟨(R u65 Z31 65),Z5015,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z915 u90 90),Z6148,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u38 Z1928 38),Z6890,(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R (R u126 Z3210 126) u128 128),(R Z7753 u28 28),(R (R u126 Z3210 126) u128 128),(R (R u126 Z3210 126) u128 128)⟩⟩,⟨⟨(R u7 Z304 7),Z5271,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1145 7),Z6314,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2245,(R Z7032 u116 116),Z2245,Z2245⟩,Z3525⟩,⟨⟨(R Z519 u27 27),Z5685,(R Z519 u27 27),(R Z519 u27 27)⟩,⟨(R u126 Z1535 126),(R Z6488 u116 116),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u121 Z2535 121),(R Z7283 u104 104),(R u121 Z2535 121),(R u121 Z2535 121)⟩,(R Z4162 u84 84)⟩,⟨⟨(R u7 Z713 7),Z5996,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1763 u102 102),(R Z6694 u116 116),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R (R (R Z2877 u87 87) u117 117) u127 127),(R Z7509 u47 47),(R (R (R Z2877 u87 87) u117 117) u127 127),(R (R (R Z2877 u87 87) u117 117) u127 127)⟩,Z4571⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5052 u117 117),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z982,Z6188,Z982,Z982⟩,⟨(R u71 Z2019 71),(R Z6921 u77 77),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3351,(R Z7798 u104 104),Z3351,Z3351⟩⟩,⟨⟨(R u71 Z331 71),Z5519,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u57 (R u26 Z1242 26) 57),Z6352,(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨(R u76 Z2288 76),(R Z7067 u77 77),(R u76 Z2288 76),(R u76 Z2288 76)⟩,Z3663⟩,⟨⟨(R u76 Z585 76),(R Z5770 u117 117),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨Z1606,(R (R Z6550 u28 28) u104 104),Z1606,Z1606⟩,⟨Z2611,(R (R Z7322 u28 28) u77 77),Z2611,Z2611⟩,Z4236⟩,⟨⟨(R Z780 u12 12),Z6030,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R Z1815 u107 107),(R Z6761 u47 47),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u121 Z2951 121),(R Z7590 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R Z4616 u107 107)⟩⟩,⟨⟨⟨Z141,(R Z5128 u84 84),Z141,Z141⟩,⟨(R (R Z1075 u87 87) u117 117),(R Z6234 u77 77),(R (R Z1075 u87 87) u117 117),(R (R Z1075 u87 87) u117 117)⟩,⟨(R u57 Z2099 57),Z6939,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3390,(R (R Z7835 u104 104) u116 116),Z3390,Z3390⟩⟩,⟨⟨(R u71 Z365 71),(R Z5582 u117 117),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u91 Z1373 91),(R Z6390 u47 47),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R u126 Z2384 126),Z7148,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3866⟩,⟨⟨Z609,(R Z5809 u107 107),Z609,Z609⟩,⟨Z1659,Z6600,Z1659,Z1659⟩,⟨(R Z2662 u116 116),(R (R Z7381 u77 77) u116 116),(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z4415⟩,⟨⟨Z811,Z6070,Z811,Z811⟩,⟨Z1831,(R Z6813 u104 104),Z1831,Z1831⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7633 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,(R Z4679 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4932,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z877,Z6114,Z877,Z877⟩,⟨Z1871,(R Z6874 u104 104),Z1871,Z1871⟩,⟨(R (R Z3123 u116 116) u128 128),(R Z7726 u104 104),(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩⟩,⟨⟨(R u38 Z265 38),(R Z5172 u84 84),(R u38 Z265 38),(R u38 Z265 38)⟩,⟨Z1123,(R Z6280 u77 77),Z1123,Z1123⟩,⟨Z2185,(R (R Z6998 u28 28) u47 47),Z2185,Z2185⟩,Z3489⟩,⟨⟨(R u76 Z470 76),(R Z5648 u117 117),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),(R Z6456 u28 28),(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨Z2487,(R Z7224 u47 47),Z2487,Z2487⟩,Z4116⟩,⟨⟨Z693,(R Z5968 u77 77),Z693,Z693⟩,⟨(R u38 Z1731 38),Z6660,(R u38 Z1731 38),(R u38 Z1731 38)⟩,⟨(R (R (R Z2743 u54 54) u61 61) u181 181),(R Z7474 u104 104),(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R (R Z2743 u54 54) u61 61) u181 181)⟩,Z4494⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5022 u107 107),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z940,(R Z6160 u47 47),Z940,Z940⟩,⟨(R (R (R (R u38 Z1948 38) u46 46) u54 54) u166 166),Z6894,(R (R (R (R u38 Z1948 38) u46 46) u54 54) u166 166),(R (R (R (R u38 Z1948 38) u46 46) u54 54) u166 166)⟩,⟨(R (R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64) u191 191),(R (R Z7759 u28 28) u104 104),(R (R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64) u191 191),(R (R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨(R u7 Z314 7),(R Z5277 u107 107),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1182,Z6324,Z1182,Z1182⟩,⟨Z2253,(R Z7048 u104 104),Z2253,Z2253⟩,Z3550⟩,⟨⟨(R u76 Z573 76),Z5691,(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R u126 Z1546 126),Z6508,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u121 Z2548 121),(R Z7293 u77 77),(R u121 Z2548 121),(R u121 Z2548 121)⟩,(R Z4172 u84 84)⟩,⟨⟨(R u71 Z736 71),Z6006,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1768,Z6713,Z1768,Z1768⟩,⟨(R (R u120 (R Z2928 u104 104) 120) u128 128),(R Z7524 u28 28),(R (R u120 (R Z2928 u104 104) 120) u128 128),(R (R u120 (R Z2928 u104 104) 120) u128 128)⟩,Z4583⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5071 u84 84),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z991 u28 28) u148 148),Z6202,(R (R Z991 u28 28) u148 148),(R (R Z991 u28 28) u148 148)⟩,⟨(R Z2024 u104 104),(R Z6925 u77 77),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z3357,(R (R Z7810 u104 104) u116 116),Z3357,Z3357⟩⟩,⟨⟨(R u7 Z336 7),(R Z5528 u117 117),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z6362 u28 28),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R (R (R (R Z2316 u46 46) u47 47) u61 61) u173 173),(R Z7072 u28 28),(R (R (R (R Z2316 u46 46) u47 47) u61 61) u173 173),(R (R (R (R Z2316 u46 46) u47 47) u61 61) u173 173)⟩,Z3694⟩,⟨⟨(R u76 Z589 76),Z5777,(R u76 Z589 76),(R u76 Z589 76)⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R Z6560 u28 28) u47 47),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2620,(R Z7335 u77 77),Z2620,Z2620⟩,Z4371⟩,⟨⟨(R u76 Z790 76),(R Z6038 u77 77),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1819,(R Z6767 u77 77),Z1819,Z1819⟩,⟨(R u121 Z2955 121),(R (R Z7594 u28 28) u47 47),(R u121 Z2955 121),(R u121 Z2955 121)⟩,Z4632⟩⟩,⟨⟨⟨Z164,(R Z5132 u84 84),Z164,Z164⟩,⟨Z1082,(R Z6242 u77 77),Z1082,Z1082⟩,⟨(R u121 Z2126 121),(R Z6944 u116 116),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3418,(R Z7842 u116 116),Z3418,Z3418⟩⟩,⟨⟨Z387,Z5596,Z387,Z387⟩,⟨(R u91 Z1378 91),Z6398,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R Z2396 u102 102),(R Z7158 u104 104),(R Z2396 u102 102),(R Z2396 u102 102)⟩,(R Z4052 u84 84)⟩,⟨⟨Z620,Z5826,Z620,Z620⟩,⟨(R u65 Z1689 65),(R Z6610 u104 104),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2668,(R (R Z7393 u77 77) u116 116),Z2668,Z2668⟩,Z4432⟩,⟨⟨(R u1 Z828 1),Z6080,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1835,(R Z6840 u28 28),Z1835,Z1835⟩,⟨(R u57 Z3021 57),Z7659,(R u57 Z3021 57),(R u57 Z3021 57)⟩,Z4688⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4970 u107 107),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u26 Z884 26),Z6122,(R u26 Z884 26),(R u26 Z884 26)⟩,⟨Z1888,(R Z6879 u116 116),Z1888,Z1888⟩,⟨(R u126 Z3198 126),(R Z7742 u28 28),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z290,(R (R Z5179 u84 84) u117 117),Z290,Z290⟩,⟨Z1127,(R Z6292 u77 77),Z1127,Z1127⟩,⟨Z2198,(R Z7017 u104 104),Z2198,Z2198⟩,Z3501⟩,⟨⟨(R u76 Z481 76),Z5667,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1475,Z6466,Z1475,Z1475⟩,⟨(R (R Z2504 u104 104) u128 128),(R Z7246 u116 116),(R (R Z2504 u104 104) u128 128),(R (R Z2504 u104 104) u128 128)⟩,(R Z4136 u84 84)⟩,⟨⟨(R Z700 u77 77),Z5976,(R Z700 u77 77),(R Z700 u77 77)⟩,⟨Z1752,Z6672,Z1752,Z1752⟩,⟨(R u126 Z2816 126),(R Z7484 u116 116),(R u126 Z2816 126),(R u126 Z2816 126)⟩,(R Z4554 u107 107)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5034,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u91 Z958 91),(R Z6172 u77 77),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u7 Z1981 7),(R Z6898 u47 47),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3319,(R (R Z7764 u28 28) u116 116),Z3319,Z3319⟩⟩,⟨⟨(R u71 Z318 71),Z5290,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1205 u56 56),(R Z6332 u104 104),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R Z2264 u12 12),(R Z7056 u77 77),(R Z2264 u12 12),(R Z2264 u12 12)⟩,Z3611⟩,⟨⟨(R u76 Z577 76),(R Z5703 u117 117),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R u63 Z1562 63),(R Z6526 u116 116),(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨(R (R (R Z2582 u54 54) u58 58) u178 178),(R Z7298 u77 77),(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R (R Z2582 u54 54) u58 58) u178 178)⟩,Z4203⟩,⟨⟨(R u71 Z749 71),Z6014,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1787,(R Z6732 u77 77),Z1787,Z1787⟩,⟨(R u57 Z2940 57),(R Z7543 u47 47),(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R Z4594 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5110 u84 84),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1046,(R Z6214 u104 104),Z1046,Z1046⟩,⟨(R Z2055 u56 56),(R (R Z6929 u47 47) u77 77),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨Z3375,(R Z7823 u104 104),Z3375,Z3375⟩⟩,⟨⟨(R u7 Z340 7),Z5561,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58) u154 154),Z6370,(R (R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58) u154 154),(R (R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2332,Z7076,Z2332,Z2332⟩,Z3729⟩,⟨⟨(R u76 Z593 76),(R (R Z5792 u107 107) u117 117),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1643,Z6576,Z1643,Z1643⟩,⟨Z2652,(R (R Z7340 u47 47) u77 77),Z2652,Z2652⟩,Z4390⟩,⟨⟨(R u76 Z797 76),Z6046,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1823,(R Z6796 u28 28),Z1823,Z1823⟩,⟨(R u121 Z2959 121),(R Z7613 u104 104),(R u121 Z2959 121),(R u121 Z2959 121)⟩,Z4654⟩⟩,⟨⟨⟨(R u76 Z182 76),(R Z5150 u84 84),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),(R Z6252 u77 77),(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨Z2151,(R Z6956 u47 47),Z2151,Z2151⟩,⟨Z3427,(R (R Z7847 u47 47) u104 104),Z3427,Z3427⟩⟩,⟨⟨(R u65 Z415 65),Z5612,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u91 Z1388 91),(R Z6410 u28 28),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R Z2449 u107 107),(R Z7167 u47 47),(R Z2449 u107 107),(R Z2449 u107 107)⟩,Z4074⟩,⟨⟨Z652,Z5838,Z652,Z652⟩,⟨(R u65 Z1698 65),Z6632,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2676,(R Z7420 u47 47),Z2676,Z2676⟩,Z4452⟩,⟨⟨(R u65 Z845 65),Z6088,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1839 u164 164),(R (R Z6845 u28 28) u47 47),(R Z1839 u164 164),(R Z1839 u164 164)⟩,⟨(R u121 Z3046 121),(R (R Z7679 u47 47) u104 104),(R u121 Z3046 121),(R u121 Z3046 121)⟩,Z4703⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27927 ok27927)
