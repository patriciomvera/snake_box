import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s35939 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 954848888546885643) (lf 7453250300183650320406) (lf 57349)) (node (lf 15369412773) (lf 131948912001078) (lf 15369412773) (lf 15369412773)) (node (lf 99135754527527676485877828) (lf 1130511268005314572) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 62129856716849) (lf 5534689829625983565832) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 106507) (lf 7114014727) (lf 855780690384781344) (lf 106507)) (node (lf 1433647) (lf 15033172026) (lf 1433647) (lf 1433647)) (node (lf 62127843418185) (lf 137998776467478) (lf 62127843418185) (lf 62127843418185)) (node (lf 16779215084) (lf 8191210127429340741640) (lf 16779215084) (lf 16779215084))) (node (node (lf 1812127763) (lf 131950724382826) (lf 891803991053746214) (lf 1812127763)) (node (lf 34638307680295) (lf 8855464088253328293964) (lf 34638307680295) (lf 34638307680295)) (node (lf 136354476007636) (lf 1103478676869480486) (lf 136354476007636) (lf 136354476007636)) (node (lf 3506477) (lf 909804095509102604) (lf 3506477) (lf 3506477))) (node (node (lf 18143888236565) (lf 864785693569187884) (lf 122058139566174) (lf 18143888236565)) (node (lf 55530505150531) (lf 16107044970) (lf 55530505150531) (lf 55530505150531)) (node (lf 65428391780391) (lf 138003206307928) (lf 65428391780391) (lf 65428391780391)) (node (lf 3359067) (lf 792714901499150356) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1335429) (lf 1035922481624170540) (lf 855766399552307222) (lf 1335429)) (node (lf 12416508069) (lf 1035940071326974006) (lf 12416508069) (lf 12416508069)) (node (lf 58829979639883) (lf 1103472078591655956) (lf 58829979639883) (lf 58829979639883)) (node (lf 679987) (lf 7231799291609604079624) (lf 679987) (lf 679987))) (node (node (lf 112711552868493) (lf 918844284475113544) (lf 999903577189629984) (lf 112711552868493)) (node (lf 12819226795) (lf 116561118134336) (lf 12819226795) (lf 12819226795)) (node (lf 12544308436063486623764) (lf 1130534358689366042) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 3547567) (lf 909801898499457032) (lf 3547567) (lf 3547567))) (node (node (lf 99516339626131) (lf 8855247889082935050268) (lf 1071957877793341482) (lf 99516339626131)) (node (lf 34638576050203) (lf 9150611997831264501844) (lf 34638576050203) (lf 34638576050203)) (node (lf 123160269275294) (lf 134701315325990) (lf 123160269275294) (lf 123160269275294)) (node (lf 3522871) (lf 8191120057635816423436) (lf 3522871) (lf 3522871))) (node (node (lf 4228128799) (lf 8486529189186280128556) (lf 7969903271426765963326) (lf 4228128799)) (node (lf 125907840344261) (lf 1130485978969063432) (lf 125907840344261) (lf 125907840344261)) (node (lf 62129454243941) (lf 1130534361105285182) (lf 62129454243941) (lf 62129454243941)) (node (lf 3539301) (lf 7453250299084138692628) (lf 3539301) (lf 3539301)))) (node (node (node (lf 2483101701) (lf 1008905281906409524) (lf 82470352060438) (lf 2483101701)) (node (lf 58827831877675) (lf 1117018059967332406) (lf 58827831877675) (lf 58827831877675)) (node (lf 12248998395249496195084) (lf 137998642053140) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 1728691) (lf 891787497707929608) (lf 1728691) (lf 1728691))) (node (node (lf 1187979) (lf 116554273030155) (lf 7453250307880231714852) (lf 1187979)) (node (lf 12953460909) (lf 918844282260521032) (lf 12953460909) (lf 12953460909)) (node (lf 6376022087) (lf 138002265882656) (lf 6376022087) (lf 6376022087)) (node (lf 3244303) (lf 7231790286609372577804) (lf 3244303) (lf 3244303))) (node (node (lf 10134634630) (lf 9150485866255372320796) (lf 1071957878195994672) (lf 10134634630)) (node (lf 12886466718) (lf 15435874394) (lf 12886466718) (lf 12886466718)) (node (lf 1859683) (lf 1130522265135022122) (lf 1859683) (lf 1859683)) (node (lf 3547567) (lf 8191210129628363997196) (lf 3547567) (lf 3547567))) (node (node (lf 6509830175) (lf 12080070708) (lf 909834882237677636) (lf 6509830175)) (node (lf 6912811079) (lf 1130507969201946632) (lf 6912811079) (lf 6912811079)) (node (lf 61030076604459) (lf 138001997692998) (lf 61030076604459) (lf 61030076604459)) (node (lf 3375473) (lf 909808493958610964) (lf 3375473) (lf 3375473)))) (node (node (node (lf 13221798021) (lf 9328869430) (lf 828755800259641370) (lf 13221798021)) (node (lf 1351106279510458380) (lf 918844280247222330) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 7449747535) (lf 1103478675795738646) (lf 7449747535) (lf 7449747535)) (node (lf 16712130791) (lf 7453250292487068925960) (lf 16712130791) (lf 16712130791))) (node (node (lf 2214731789) (lf 15033171975) (lf 855785095410728998) (lf 2214731789)) (node (lf 12148170915) (lf 8855473093253559795784) (lf 12148170915) (lf 12148170915)) (node (lf 729161) (lf 134702523777060) (lf 729161) (lf 729161)) (node (lf 3211553) (lf 675616915288408076) (lf 3211553) (lf 3211553))) (node (node (lf 1269787) (lf 9150666010240467468316) (lf 107764488208452) (lf 1269787)) (node (lf 5033730115) (lf 8855473108646722584676) (lf 5033730115) (lf 5033730115)) (node (lf 13134604255219358924836) (lf 1103500667773452336) (lf 13134604255219358924836) (lf 13134604255219358924836)) (node (lf 3490125) (lf 675621314945531924) (lf 3490125) (lf 3490125))) (node (node (lf 12013854883) (lf 9150611980239078457396) (lf 972886378143219782) (lf 12013854883)) (node (lf 40136939708425) (lf 1130484879725854732) (lf 40136939708425) (lf 40136939708425)) (node (lf 62129856929839) (lf 1103512765085892696) (lf 62129856929839) (lf 62129856929839)) (node (lf 3219847) (lf 82468741054486) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 548869) (lf 1026906486276390940) (lf 855785094336987158) (lf 548869)) (node (lf 125906229436549) (lf 918839882200645686) (lf 125906229436549) (lf 125906229436549)) (node (lf 119310502109321) (lf 134699570298892) (lf 119310502109321) (lf 119310502109321)) (node (lf 1657386792259289136) (lf 7231790284410349322248) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 1155211) (lf 475147) (lf 96764002959392) (lf 1155211)) (node (lf 7449485359) (lf 1080990361923141690) (lf 7449485359) (lf 7449485359)) (node (lf 101553901283135817486237712) (lf 1130493676758532122) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 3219847) (lf 882780299124572168) (lf 3219847) (lf 3219847))) (node (node (lf 14161191059) (lf 1138794) (lf 8781559997477323096102) (lf 14161191059)) (node (lf 65425170161703) (lf 8855473095452583051340) (lf 65425170161703) (lf 65425170161703)) (node (lf 52232909905995) (lf 1130507971215212582) (lf 52232909905995) (lf 52232909905995)) (node (lf 3244337) (lf 7453223273088327909388) (lf 3244337) (lf 3244337))) (node (node (lf 1279039888305635348) (lf 109962706092076) (lf 882809985938522174) (lf 1279039888305635348)) (node (lf 55531042086981) (lf 137999850315814) (lf 55531042086981) (lf 55531042086981)) (node (lf 131407143526567) (lf 134706147819630) (lf 131407143526567) (lf 131407143526567)) (node (lf 3277151) (lf 891794094777696276) (lf 3277151) (lf 3277151)))) (node (node (node (lf 1335431) (lf 1116987274916986924) (lf 7969876227838769135638) (lf 1335431)) (node (lf 12416508041) (lf 116555346772022) (lf 12416508041) (lf 12416508041)) (node (lf 99740291233317385855918090) (lf 1130496974890811412) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 2007267) (lf 7969669054559328321544) (lf 2007267) (lf 2007267))) (node (node (lf 6346382602072256233604) (lf 1026930672914726923) (lf 107759119400992) (lf 6346382602072256233604)) (node (lf 16040583343) (lf 8855446067257749012544) (lf 16040583343) (lf 16040583343)) (node (lf 119311307530437) (lf 137999849668640) (lf 119311307530437) (lf 119311307530437)) (node (lf 3227913) (lf 8191327221019652587528) (lf 3227913) (lf 3227913))) (node (node (lf 117108525670533) (lf 918820090991263772) (lf 7969849217236121141290) (lf 117108525670533)) (node (lf 1414164371814563866) (lf 1117009263874359380) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 14966964382) (lf 1103478677137915946) (lf 14966964382) (lf 14966964382)) (node (lf 3473723) (lf 7969786150348663422988) (lf 3473723) (lf 3473723))) (node (node (lf 6375596059) (lf 8855473077860397006892) (lf 999903577189777470) (lf 6375596059)) (node (lf 125908377247941) (lf 137997836353544) (lf 125908377247941) (lf 125908377247941)) (node (lf 62129454243913) (lf 134703328395332) (lf 62129454243913) (lf 62129454243913)) (node (lf 3309929) (lf 855785094202769428) (lf 3309929) (lf 3309929)))) (node (node (node (lf 4630618117) (lf 1116991672963498036) (lf 999881587628425238) (lf 4630618117)) (node (lf 90068884532267570048622602) (lf 1117019159478976566) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 112713566560397) (lf 137998642249748) (lf 112713566560397) (lf 112713566560397)) (node (lf 958549) (lf 74773770272776) (lf 958549) (lf 958549))) (node (node (lf 1302667) (lf 125351037190155) (lf 7969786163542802956324) (lf 1302667)) (node (lf 132503030833297) (lf 8265096218100487585864) (lf 132503030833297) (lf 132503030833297)) (node (lf 6375923735) (lf 134704670638112) (lf 6375923735) (lf 6375923735)) (node (lf 3408153) (lf 7969660049559096819724) (lf 3408153) (lf 3408153))) (node (node (lf 5972877333) (lf 9150539909450900865052) (lf 972874282441506864) (lf 5972877333)) (node (lf 1581121) (lf 16107044954) (lf 1581121) (lf 1581121)) (node (lf 7181492323) (lf 1130534359763107882) (lf 7181492323) (lf 7181492323)) (node (lf 3227973) (lf 909804097522712588) (lf 3227973) (lf 3227973))) (node (node (lf 4362346513) (lf 109963242962996) (lf 999906875724660804) (lf 4362346513)) (node (lf 127007083520195) (lf 1103492968507588616) (lf 127007083520195) (lf 127007083520195)) (node (lf 1630363545428901930) (lf 138002265931850) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 3539313) (lf 1071938082557263892) (lf 3539313) (lf 3539313)))) (node (node (node (lf 581639) (lf 136348502523958) (lf 999900282681540634) (lf 581639)) (node (lf 97318390292621) (lf 954875276826345530) (lf 97318390292621) (lf 97318390292621)) (node (lf 6375989319) (lf 138001058545686) (lf 6375989319) (lf 6375989319)) (node (lf 1693419988264583272) (lf 882806691161735176) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 3288473609) (lf 125351439925259) (lf 101166210482214) (lf 3288473609)) (node (lf 1387172460461703204) (lf 1117002666804592712) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 6510288981) (lf 1103490771363348516) (lf 6510288981) (lf 6510288981)) (node (lf 3227941) (lf 6272586616372495335436) (lf 3227941) (lf 3227941))) (node (node (lf 50031738740763) (lf 98967589650476) (lf 108863999836230) (lf 50031738740763)) (node (lf 97322144410151951708749891) (lf 1117018059967381604) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 1099008066820260004) (lf 138000521297968) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3293521) (lf 6272586620770541846548) (lf 3293521) (lf 3293521))) (node (node (lf 8338730055520019054755) (lf 126455917625396) (lf 999910174259544138) (lf 8338730055520019054755)) (node (lf 57730333745223) (lf 76973665943564) (lf 57730333745223) (lf 57730333745223)) (node (lf 13503521126143398363182) (lf 138004682096744) (lf 13503521126143398363182) (lf 13503521126143398363182)) (node (lf 3441021) (lf 6272631657866327261206) (lf 3441021) (lf 3441021))))) (node (node (node (node (lf 548875) (lf 810742500255236140) (lf 101165136740374) (lf 548875)) (node (lf 10847144907794593103878) (lf 1116998268757737526) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 118760746303624) (lf 134699570495500) (lf 118760746303624) (lf 118760746303624)) (node (lf 132507124990128) (lf 8191020976244990836744) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 1155085) (lf 105559156588551) (lf 108863999754272) (lf 1155085)) (node (lf 4228243495) (lf 1117024657037197370) (lf 4228243495) (lf 4228243495)) (node (lf 1728595) (lf 138001058578458) (lf 1728595) (lf 1728595)) (node (lf 3293443) (lf 7453376393276635529224) (lf 3293443) (lf 3293443))) (node (node (lf 12013756563) (lf 16644137080) (lf 8781650069469870669862) (lf 12013756563)) (node (lf 11437512780695877238806) (lf 9150666036628746534988) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1558297154224275530) (lf 1130512369261789222) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3375413) (lf 7010510422517748121612) (lf 3375413) (lf 3375413))) (node (node (lf 86321998758028) (lf 8855392013067104190508) (lf 8781532989073698357310) (lf 86321998758028)) (node (lf 97926681115941660810297348) (lf 138001997799494) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 131407143297191) (lf 1130514569895690302) (lf 131407143297191) (lf 131407143297191)) (node (lf 3440993) (lf 81370840039444) (lf 3440993) (lf 3440993)))) (node (node (node (lf 1597579) (lf 98959670804491) (lf 7969885235038023893014) (lf 1597579)) (node (lf 12416589961) (lf 126450683035702) (lf 12416589961) (lf 12416589961)) (node (lf 113263389532298) (lf 138001058529300) (lf 113263389532298) (lf 113263389532298)) (node (lf 2023651) (lf 693629111553441800) (lf 2023651) (lf 2023651))) (node (node (lf 7527046286980775231620) (lf 13422878792) (lf 6979977248) (lf 7527046286980775231620)) (node (lf 62126769446929) (lf 125357211287616) (lf 62126769446929) (lf 62126769446929)) (node (lf 1098997070630109380) (lf 16443179040) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 3178765) (lf 5682263784414951669772) (lf 3178765) (lf 3178765))) (node (node (lf 954848892909928580) (lf 10469425180) (lf 7453367404769078444074) (lf 954848892909928580)) (node (lf 34638576148527) (lf 136353669906516) (lf 34638576148527) (lf 34638576148527)) (node (lf 53332689952801) (lf 1130507971483648042) (lf 53332689952801) (lf 53332689952801)) (node (lf 3277119) (lf 909828289194442764) (lf 3277119) (lf 3277119))) (node (node (lf 10671579287) (lf 1116987273641803820) (lf 972881980096708670) (lf 10671579287)) (node (lf 8412670172896167502018) (lf 1130494775062216712) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 66527500738633) (lf 134703328591940) (lf 66527500738633) (lf 66527500738633)) (node (lf 3457387) (lf 972878684514615316) (lf 3457387) (lf 3457387)))) (node (node (node (lf 10000343173) (lf 9328607286) (lf 792718200034033690) (lf 10000343173)) (node (lf 95669055742090) (lf 1117024657037197366) (lf 95669055742090) (lf 95669055742090)) (node (lf 112713499443340) (lf 1130488178931875862) (lf 112713499443340) (lf 112713499443340)) (node (lf 2007253) (lf 8191093033839028895752) (lf 2007253) (lf 2007253))) (node (node (lf 1433735) (lf 131948912263179) (lf 882795693897973796) (lf 1433735)) (node (lf 132504104607889) (lf 116561655005256) (lf 132504104607889) (lf 132504104607889)) (node (lf 12618104419557378146326) (lf 134706147213344) (lf 12618104419557378146326) (lf 12618104419557378146326)) (node (lf 3195163) (lf 5682272791614206427148) (lf 3195163) (lf 3195163))) (node (node (lf 2214764553) (lf 8855446047466539712540) (lf 909831590682116158) (lf 2214764553)) (node (lf 175926222913568) (lf 1035951066711900256) (lf 175926222913568) (lf 175926222913568)) (node (lf 15504007363) (lf 1130507971886301232) (lf 15504007363) (lf 15504007363)) (node (lf 3227975) (lf 6051207677487115059220) (lf 3227975) (lf 3227975))) (node (node (lf 2617548835) (lf 8486457135990288580660) (lf 909835981749305414) (lf 2617548835)) (node (lf 8486430125394151096454) (lf 1103500665089097736) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16175177901) (lf 1130534361910591562) (lf 16175177901) (lf 16175177901)) (node (lf 3252619) (lf 8191048005539336503318) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1630343) (lf 1138742) (lf 882790196339834906) (lf 1630343)) (node (lf 97318390243469) (lf 1117009263874179130) (lf 97318390243469) (lf 97318390243469)) (node (lf 14966972619) (lf 1103490770423824406) (lf 14966972619) (lf 14966972619)) (node (lf 136905708437720) (lf 999900281473581064) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 5436219409) (lf 15301640203) (lf 1071957877524906022) (lf 5436219409)) (node (lf 101716973740197) (lf 136352864600136) (lf 101716973740197) (lf 101716973740197)) (node (lf 6510288969) (lf 137999715794980) (lf 6510288969) (lf 6510288969)) (node (lf 3227943) (lf 7305604284502109274124) (lf 3227943) (lf 3227943))) (node (node (lf 85232590957989897477251082) (lf 11543167020) (lf 111063023091786) (lf 85232590957989897477251082)) (node (lf 15235326147) (lf 136354743648356) (lf 15235326147) (lf 15235326147)) (node (lf 1892455) (lf 134703329247300) (lf 1892455) (lf 1892455)) (node (lf 3424597) (lf 7231817312605183361044) (lf 3424597) (lf 3424597))) (node (node (lf 10773348923200854310916) (lf 136351522422836) (lf 1071975465952673872) (lf 10773348923200854310916)) (node (lf 57729796874309) (lf 1103473177566429196) (lf 57729796874309) (lf 57729796874309)) (node (lf 131957436235950) (lf 630578716770140168) (lf 131957436235950) (lf 131957436235950)) (node (lf 3383707) (lf 828753600967917590) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 77978150488493595035746308) (lf 94564040146955) (lf 1071957876451164182) (lf 77978150488493595035746308)) (node (lf 15503515811) (lf 109958276907062) (lf 15503515811) (lf 15503515811)) (node (lf 58829174317131) (lf 1130485979774369812) (lf 58829174317131) (lf 58829174317131)) (node (lf 974947) (lf 6272568599774962565128) (lf 974947) (lf 974947))) (node (node (lf 81000833945388945089052676) (lf 1116998270033264704) (lf 12348882976) (lf 81000833945388945089052676)) (node (lf 11879702695) (lf 7822338327135587500096) (lf 11879702695) (lf 11879702695)) (node (lf 14295916739) (lf 1130514567479771162) (lf 14295916739) (lf 14295916739)) (node (lf 3416479) (lf 891787499989942280) (lf 3416479) (lf 3416479))) (node (node (lf 3557007381) (lf 8264916049926136627228) (lf 792726999885283370) (lf 3557007381)) (node (lf 16711688377) (lf 9150593983432754987092) (lf 16711688377) (lf 16711688377)) (node (lf 1826911) (lf 1103500667102363686) (lf 1826911) (lf 1826911)) (node (lf 3506485) (lf 7305676342096147333132) (lf 3506485) (lf 3506485))) (node (node (lf 10537304204) (lf 1116987273641672748) (lf 8191246185913173721150) (lf 10537304204)) (node (lf 117111747289283) (lf 1130480481410842632) (lf 117111747289283) (lf 117111747289283)) (node (lf 1071983720075411622) (lf 104461457227838) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3391845) (lf 828753600833699860) (lf 3391845) (lf 3391845)))) (node (node (node (lf 7158066364012550996100) (lf 900818890580885556) (lf 909809593470238742) (lf 7158066364012550996100)) (node (lf 101166211170440) (lf 1117015860944044086) (lf 101166211170440) (lf 101166211170440)) (node (lf 44535388921925) (lf 1103490770289606676) (lf 44535388921925) (lf 44535388921925)) (node (lf 2056403) (lf 8191047997842755108872) (lf 2056403) (lf 2056403))) (node (node (lf 647179) (lf 112157300195339) (lf 828753601907441700) (lf 647179)) (node (lf 11879702701) (lf 12885770304) (lf 11879702701) (lf 11879702701)) (node (lf 1098997070629994644) (lf 134703328296992) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 3293453) (lf 6272559594774731063308) (lf 3293453) (lf 3293453))) (node (node (lf 1237015) (lf 864776896402423836) (lf 909820590197129258) (lf 1237015)) (node (lf 11732417495893667069982) (lf 1117018059967332442) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 1585320401054597152) (lf 1130512369530224682) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3408193) (lf 1071957875780075532) (lf 3408193) (lf 3408193))) (node (node (lf 14966579351) (lf 136350985551916) (lf 1071961172301643838) (lf 14966579351)) (node (lf 8412670172895966150788) (lf 1130500272620437512) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 13282196226605860044872) (lf 138001997496390) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3244399) (lf 855765300040679444) (lf 3244399) (lf 3244399)))) (node (node (node (lf 11074117765) (lf 109955995058187) (lf 891797393312579610) (lf 11074117765)) (node (lf 26941055131685) (lf 105559156588602) (lf 26941055131685) (lf 26941055131685)) (node (lf 1695823) (lf 1130493676490096662) (lf 1695823) (lf 1695823)) (node (lf 8121147447) (lf 7453232278088559411208) (lf 8121147447) (lf 8121147447))) (node (node (lf 1695919) (lf 1138778) (lf 7010528451209908797478) (lf 1695919)) (node (lf 3959857203) (lf 1026930673317609544) (lf 3959857203) (lf 3959857203)) (node (lf 8120901717) (lf 1103475378200330276) (lf 8120901717) (lf 8120901717)) (node (lf 3391773) (lf 6493929530858903093260) (lf 3391773) (lf 3391773))) (node (node (lf 1261056276323024916) (lf 8855473069064303984668) (lf 104465953521726) (lf 1261056276323024916)) (node (lf 12953567408) (lf 15033253984) (lf 12953567408) (lf 12953567408)) (node (lf 57731139018789) (lf 1103492971191943216) (lf 57731139018789) (lf 57731139018789)) (node (lf 3195211) (lf 7305586274501646270484) (lf 3195211) (lf 3195211))) (node (node (lf 2886000675) (lf 12080332852) (lf 972886377069412422) (lf 2886000675)) (node (lf 1646665) (lf 137997836943368) (lf 1646665) (lf 1646665)) (node (lf 1080994217999302828) (lf 16845176912) (lf 1080994217999302828) (lf 1080994217999302828)) (node (lf 3473785) (lf 855766396733489174) (lf 3473785) (lf 3473785)))) (node (node (node (lf 13490004101) (lf 6040272907) (lf 891806189405683744) (lf 13490004101)) (node (lf 1062946280693907620) (lf 7114276922) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 16040845519) (lf 137998776270870) (lf 16040845519) (lf 16040845519)) (node (lf 136905573990584) (lf 7305766411889671651336) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 96766755176584) (lf 15436144742) (lf 8191210143922015158310) (lf 96766755176584)) (node (lf 1098979476296319140) (lf 9150593979034708475980) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 136903762026697) (lf 137999715991588) (lf 136903762026697) (lf 136903762026697)) (node (lf 3195179) (lf 101164465258508) (lf 3195179) (lf 3195179))) (node (node (lf 86871888846986) (lf 11543199788) (lf 12348883024) (lf 86871888846986)) (node (lf 15235375299) (lf 9150666050922397696102) (lf 15235375299) (lf 15235375299)) (node (lf 61029808365639) (lf 12348989520) (lf 61029808365639) (lf 61029808365639)) (node (lf 3359063) (lf 7969687075554907602964) (lf 3359063) (lf 3359063))) (node (node (lf 125906229436579) (lf 6040272950) (lf 1071975465952804952) (lf 125906229436579)) (node (lf 57730333810761) (lf 1103478675124649996) (lf 57730333810761) (lf 57730333810761)) (node (lf 131407076245678) (lf 7010393326728413020168) (lf 131407076245678) (lf 131407076245678)) (node (lf 85770967105564) (lf 8191102048734865047574) (lf 85770967105564) (lf 85770967105564)))))) (node (node (node (node (node (lf 90117) (lf 954848892238331932) (lf 7969759134248457289750) (lf 90117)) (node (lf 15369281669) (lf 136347495383094) (lf 15369281669) (lf 15369281669)) (node (lf 119310502125765) (lf 1103490769752735756) (lf 119310502125765) (lf 119310502125765)) (node (lf 62129454063665) (lf 5682263782215928414216) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 221195) (lf 9329000506) (lf 891809487940616224) (lf 221195)) (node (lf 3288719403) (lf 1117018059967332410) (lf 3288719403) (lf 3288719403)) (node (lf 62128917192781) (lf 1103512760656707606) (lf 62128917192781) (lf 62128917192781)) (node (lf 3162371) (lf 855758702970912776) (lf 3162371) (lf 3162371))) (node (node (lf 10134659219) (lf 136347495776267) (lf 7969885243834116915238) (lf 10134659219)) (node (lf 34638307680279) (lf 9150611993433217990732) (lf 34638307680279) (lf 34638307680279)) (node (lf 136354006204616) (lf 1130500274633703462) (lf 136354006204616) (lf 136354006204616)) (node (lf 3522861) (lf 999876089398689804) (lf 3522861) (lf 3522861))) (node (node (lf 18143888236557) (lf 9150449846254446313516) (lf 1071978769453793374) (lf 18143888236557)) (node (lf 46734412161093) (lf 16643981418) (lf 46734412161093) (lf 46734412161093)) (node (lf 61029808136231) (lf 138003608961118) (lf 61029808136231) (lf 61029808136231)) (node (lf 3391835) (lf 101165002129428) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1597573) (lf 94565113888779) (lf 7305793441184017317910) (lf 1597573)) (node (lf 11208532105) (lf 1117004865827602486) (lf 11208532105) (lf 11208532105)) (node (lf 58829979607107) (lf 1130493676355878932) (lf 58829979607107) (lf 58829979607107)) (node (lf 13651122103079349665842) (lf 7305586267904576503816) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 95118293049477) (lf 954873081225707592) (lf 104460584468512) (lf 95118293049477)) (node (lf 16040452267) (lf 1008911876090445888) (lf 16040452267) (lf 16040452267)) (node (lf 102762974708232082422267924) (lf 134701180551200) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 3383707) (lf 972852292208951304) (lf 3383707) (lf 3383707))) (node (node (lf 117108525670547) (lf 9150395794262824747036) (lf 7231979454286396899370) (lf 117108525670547)) (node (lf 32439015923739) (lf 1035944469642133588) (lf 32439015923739) (lf 32439015923739)) (node (lf 15034212510) (lf 137999850209318) (lf 15034212510) (lf 15034212510)) (node (lf 3359035) (lf 765688909446594572) (lf 3359035) (lf 3359035))) (node (node (lf 6375612447) (lf 1026915280154820652) (lf 8191264200311683235902) (lf 6375612447)) (node (lf 125908377215173) (lf 1103466580228128776) (lf 125908377215173) (lf 125908377215173)) (node (lf 66527500755045) (lf 1103490773510832196) (lf 66527500755045) (lf 66527500755045)) (node (lf 3359079) (lf 765693305882492948) (lf 3359079) (lf 3359079)))) (node (node (node (lf 4630585349) (lf 1026919680415924276) (lf 8191327228716233981974) (lf 4630585349)) (node (lf 58827831894059) (lf 15301640246) (lf 58827831894059) (lf 58827831894059)) (node (lf 1495239061920104460) (lf 1103500665894404116) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 9224480056518695862450) (lf 74772159660040) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1302673) (lf 116555346771979) (lf 7969759141945038684196) (lf 1302673)) (node (lf 11879686289) (lf 8855355999663247949896) (lf 11879686289) (lf 11879686289)) (node (lf 6376022039) (lf 7852392480) (lf 6376022039) (lf 6376022039)) (node (lf 3260687) (lf 7305577262904345001996) (lf 3260687) (lf 3260687))) (node (node (lf 10604437638) (lf 109961632350236) (lf 7969849220534656024624) (lf 10604437638)) (node (lf 105565935485086) (lf 131948912394330) (lf 105565935485086) (lf 105565935485086)) (node (lf 6913040483) (lf 1130525563669954602) (lf 6913040483) (lf 6913040483)) (node (lf 3359043) (lf 855760901994168332) (lf 3359043) (lf 3359043))) (node (node (lf 4362346525) (lf 105565196386356) (lf 7969903274725300846660) (lf 4362346525)) (node (lf 6912794691) (lf 1103489669972656136) (lf 6912794691) (lf 6912794691)) (node (lf 58830516477995) (lf 1103512763877933126) (lf 58830516477995) (lf 58830516477995)) (node (lf 3408241) (lf 972858889278717972) (lf 3408241) (lf 3408241)))) (node (node (node (lf 73735) (lf 126453166161974) (lf 7453250302382673575962) (lf 73735)) (node (lf 1351104630041640972) (lf 109957203165242) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 5302214727) (lf 1130500273559961622) (lf 5302214727) (lf 5302214727)) (node (lf 16645021926) (lf 8191120055436793167880) (lf 16645021926) (lf 16645021926))) (node (node (lf 3288473613) (lf 15033491552) (lf 882806693175001126) (lf 3288473613)) (node (lf 12148170899) (lf 9150620998433449492552) (lf 12148170899) (lf 12148170899)) (node (lf 991321) (lf 138001058660388) (lf 991321) (lf 991321)) (node (lf 3277089) (lf 8191029985643268849676) (lf 3277089) (lf 3277089))) (node (node (lf 32437539397651) (lf 131951865233436) (lf 972885284000301124) (lf 32437539397651)) (node (lf 5033746499) (lf 9150621013826612281444) (lf 5033746499) (lf 5033746499)) (node (lf 125909316706469) (lf 1103503966308384816) (lf 125909316706469) (lf 125909316706469)) (node (lf 3178833) (lf 693635708623208468) (lf 3178833) (lf 3178833))) (node (node (lf 15235080355) (lf 125356405981236) (lf 8781623065464292442182) (lf 15235080355)) (node (lf 48933703852103) (lf 1103464381473275916) (lf 48933703852103) (lf 48933703852103)) (node (lf 62129856897071) (lf 138003608305758) (lf 62129856897071) (lf 62129856897071)) (node (lf 3375485) (lf 972859988789952534) (lf 3375485) (lf 3375485))))) (node (node (node (node (lf 286727) (lf 85771235967004) (lf 882806692101259286) (lf 286727)) (node (lf 8412526040113556504708) (lf 954868679756480566) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 118760746303684) (lf 137998105182220) (lf 118760746303684) (lf 118760746303684)) (node (lf 132507192107185) (lf 7305577260705321746440) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1269899) (lf 1138746) (lf 1071953475719790624) (lf 1269899)) (node (lf 3154468903) (lf 15435874362) (lf 3154468903) (lf 3154468903)) (node (lf 101553901350691461298487312) (lf 1130494776270176282) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 3227907) (lf 7969876220142187741192) (lf 3227907) (lf 3227907))) (node (node (lf 10403111059) (lf 16107266160) (lf 91266445082662) (lf 10403111059)) (node (lf 65425170161687) (lf 9150621000632472748108) (lf 65425170161687) (lf 65425170161687)) (node (lf 52232909905947) (lf 1103489671985922086) (lf 52232909905947) (lf 52232909905947)) (node (lf 3260721) (lf 7969732107153134878732) (lf 3260721) (lf 3260721))) (node (node (lf 1279038238836817932) (lf 9150503889449974857772) (lf 7969876249829001691198) (lf 1279038238836817932)) (node (lf 46734412128261) (lf 138000118751274) (lf 46734412128261) (lf 46734412128261)) (node (lf 127008828350631) (lf 138004682702958) (lf 127008828350631) (lf 127008828350631)) (node (lf 3318163) (lf 909808493555613716) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1597575) (lf 11543085063) (lf 8191237156723686408214) (lf 1597575)) (node (lf 12416589989) (lf 1117009263874179126) (lf 12416589989) (lf 12416589989)) (node (lf 99740291233317385788735498) (lf 1103478675661520916) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2007251) (lf 8191029983444245594120) (lf 2007251) (lf 2007251))) (node (node (lf 7526974222789667537028) (lf 109958276907019) (lf 108857020432416) (lf 7526974222789667537028)) (node (lf 8781505959783715651750) (lf 9150593972437638709312) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 119311307530389) (lf 138000118136864) (lf 119311307530389) (lf 119311307530389)) (node (lf 3260681) (lf 972852293282758664) (lf 3260681) (lf 3260681))) (node (node (lf 117110136348821) (lf 1026906483658768412) (lf 8191210146121038413866) (lf 117110136348821)) (node (lf 1414162721943142426) (lf 14227947604) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1843297) (lf 1130500274902138922) (lf 1843297) (lf 1843297)) (node (lf 3522875) (lf 792710507210866700) (lf 3522875) (lf 3522875))) (node (node (lf 4228112407) (lf 9150620983040286703660) (lf 104460584615998) (lf 4228112407)) (node (lf 117111747289221) (lf 1103472077786349576) (lf 117111747289221) (lf 117111747289221)) (node (lf 66527500755017) (lf 138001863278660) (lf 66527500755017) (lf 66527500755017)) (node (lf 3342697) (lf 882806691967041556) (lf 3342697) (lf 3342697)))) (node (node (node (lf 2483200005) (lf 12080701492) (lf 8781650060673777647638) (lf 2483200005)) (node (lf 90068884532267569981440010) (lf 15435874358) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 130305886871693) (lf 1103512760522489876) (lf 130305886871693) (lf 130305886871693)) (node (lf 958517) (lf 6272631650169745866760) (lf 958517) (lf 958517))) (node (node (lf 1433739) (lf 126450683035659) (lf 792723701350400036) (lf 1433739)) (node (lf 12953460881) (lf 954873079279550536) (lf 12953460881) (lf 12953460881)) (node (lf 7986733079) (lf 138003608223776) (lf 7986733079) (lf 7986733079)) (node (lf 3424537) (lf 8191020978444014092300) (lf 3424537) (lf 3424537))) (node (node (lf 2214780937) (lf 116558702215196) (lf 972874283515314224) (lf 2214780937)) (node (lf 35738356162593) (lf 16643981402) (lf 35738356162593) (lf 35738356162593)) (node (lf 15504023779) (lf 134702523875376) (lf 15504023779) (lf 15504023779)) (node (lf 3342661) (lf 8781559983183671934988) (lf 3342661) (lf 3342661))) (node (node (lf 6510092321) (lf 8855355988668131672116) (lf 107759119499332) (lf 6510092321)) (node (lf 127007486189767) (lf 1130514566271811592) (lf 127007486189767) (lf 127007486189767)) (node (lf 1630361895557480490) (lf 1130525565817438282) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3359091) (lf 693636808134836246) (lf 3359091) (lf 3359091)))) (node (node (node (lf 1122439) (lf 136348770959414) (lf 7305766421785276301338) (lf 1122439)) (node (lf 95119232770189) (lf 112156226453562) (lf 95119232770189) (lf 95119232770189)) (node (lf 7449731143) (lf 1130507970141470742) (lf 7449731143) (lf 7449731143)) (node (lf 1693419988264583256) (lf 891813890416492552) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 5435957257) (lf 1080989262411497483) (lf 972878685722574886) (lf 5435957257)) (node (lf 1387172460461703188) (lf 13422641224) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 66526426865737) (lf 1130512369127571492) (lf 66526426865737) (lf 66526426865737)) (node (lf 3326245) (lf 828747003226963980) (lf 3326245) (lf 3326245))) (node (node (lf 50031738707987) (lf 864785690750533676) (lf 972886383511928902) (lf 50031738707987)) (node (lf 13356277955) (lf 15301689444) (lf 13356277955) (lf 13356277955)) (node (lf 1099004218327990436) (lf 1103512762401538096) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3342673) (lf 6493947549655459119124) (lf 3342673) (lf 3342673))) (node (node (lf 1351717) (lf 12080463924) (lf 111057654382666) (lf 1351717)) (node (lf 48933166964745) (lf 137998104789004) (lf 48933166964745) (lf 48933166964745)) (node (lf 13503516619794991923246) (lf 5460866824533992112136) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 3473789) (lf 6493992586751244533782) (lf 3473789) (lf 3473789))))) (node (node (node (node (lf 286739) (lf 94567328563244) (lf 972878684648833046) (lf 286739)) (node (lf 10847144912193109417990) (lf 12885426230) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 118760746287240) (lf 137998105378828) (lf 118760746287240) (lf 118760746287240)) (node (lf 16175186096) (lf 666607518621007880) (lf 16175186096) (lf 16175186096))) (node (node (lf 42333143965709) (lf 1008911878976176192) (lf 12348686368) (lf 42333143965709)) (node (lf 7449468967) (lf 16107044922) (lf 7449468967) (lf 7449468967)) (node (lf 696403) (lf 1130507970409906202) (lf 696403) (lf 696403)) (node (lf 3318163) (lf 891787498379329544) (lf 3318163) (lf 3318163))) (node (node (lf 14161240211) (lf 774704901438930972) (lf 7010555475006696325162) (lf 14161240211)) (node (lf 12953526453) (lf 131955086458956) (lf 12953526453) (lf 12953526453)) (node (lf 1558297154224275482) (lf 1130514568285077542) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3391797) (lf 7453232280287582666764) (lf 3391797) (lf 3391797))) (node (node (lf 10537353364) (lf 9150539918246993887276) (lf 7453376422963449479230) (lf 10537353364)) (node (lf 112713432342723) (lf 138002266234954) (lf 112713432342723) (lf 112713432342723)) (node (lf 135805189808295) (lf 138001460625470) (lf 135805189808295) (lf 135805189808295)) (node (lf 3490145) (lf 6272631656766815633428) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1335443) (lf 98965375074356) (lf 8191246163922941165590) (lf 1335443)) (node (lf 828759099600830600) (lf 131948912263222) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 112163810721930) (lf 1130507970007253012) (lf 112163810721930) (lf 112163810721930)) (node (lf 2023635) (lf 7231817306008113594376) (lf 2023635) (lf 2023635))) (node (node (lf 139275) (lf 112156226453515) (lf 130849266335776) (lf 139275)) (node (lf 11215908654132681342992) (lf 1035933474525855808) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1098997070630109332) (lf 16845832224) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 3195149) (lf 666609712812425228) (lf 3195149) (lf 3195149))) (node (node (lf 954862087519248530) (lf 918820090991296540) (lf 8781541985277836836906) (lf 954862087519248530)) (node (lf 34638576148511) (lf 1035951066443415642) (lf 34638576148511) (lf 34638576148511)) (node (lf 53332287299617) (lf 1103489672254357546) (lf 53332287299617) (lf 53332287299617)) (node (lf 3309887) (lf 101164465651724) (lf 3309887) (lf 3309887))) (node (node (lf 12819095707) (lf 11543593004) (lf 8781623061066245931070) (lf 12819095707)) (node (lf 7822338331541218279556) (lf 1103475376321282056) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 66528037642313) (lf 1130534361507938372) (lf 66528037642313) (lf 66528037642313)) (node (lf 3506539) (lf 101165002719252) (lf 3506539) (lf 3506539)))) (node (node (node (lf 11074084997) (lf 105557411676171) (lf 101165404782618) (lf 11074084997)) (node (lf 94569476931722) (lf 16107044918) (lf 94569476931722) (lf 94569476931722)) (node (lf 129756131049612) (lf 134700240994326) (lf 129756131049612) (lf 129756131049612)) (node (lf 2007221) (lf 6272640657369000624136) (lf 2007221) (lf 2007221))) (node (node (lf 1695879) (lf 131950724382810) (lf 891802893152731172) (lf 1695879)) (node (lf 8855301943827497320592) (lf 13422510152) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 1777753) (lf 138004682096672) (lf 1777753) (lf 1777753)) (node (lf 3244315) (lf 675616912067182604) (lf 3244315) (lf 3244315))) (node (node (lf 5972959253) (lf 9150593952646429409308) (lf 104465953325118) (lf 5972959253)) (node (lf 106115691389105) (lf 8855473106447699329120) (lf 106115691389105) (lf 106115691389105)) (node (lf 15504007331) (lf 1103489672657010736) (lf 15504007331) (lf 15504007331)) (node (lf 3293511) (lf 6124994653782087483412) (lf 3293511) (lf 3293511))) (node (node (lf 2885984291) (lf 8855392017465150701620) (lf 8191264204709729747014) (lf 2885984291)) (node (lf 1035937878814244998) (lf 1103503963624030216) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 15906676941) (lf 134704670638160) (lf 15906676941) (lf 15906676941)) (node (lf 3408249) (lf 765694402843901974) (lf 3408249) (lf 3408249)))) (node (node (node (lf 1122313) (lf 105562444922938) (lf 84669375315994) (lf 1122313)) (node (lf 130304007577741) (lf 14227767354) (lf 130304007577741) (lf 130304007577741)) (node (lf 16040714443) (lf 1130512368188047382) (lf 16040714443) (lf 16040714443)) (node (lf 136905708437688) (lf 101164197412872) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 9731940489) (lf 15301959780) (lf 7231979452087373643814) (lf 9731940489)) (node (lf 101716973740181) (lf 8855392030659290234956) (lf 101716973740181) (lf 101716973740181)) (node (lf 8120967257) (lf 1103500666968145956) (lf 8120967257) (lf 8120967257)) (node (lf 3309863) (lf 7453178237092054122508) (lf 3309863) (lf 3309863))) (node (node (lf 85232590957989897410068490) (lf 864785690750566444) (lf 972888582535184458) (lf 85232590957989897410068490)) (node (lf 13624729795) (lf 1080990361923174502) (lf 13624729795) (lf 13624729795)) (node (lf 61029942616135) (lf 134703463465030) (lf 61029942616135) (lf 61029942616135)) (node (lf 3473749) (lf 7305604288900155785236) (lf 3473749) (lf 3473749))) (node (node (lf 11611185315) (lf 105557411708982) (lf 122052770775120) (lf 11611185315)) (node (lf 44535120437257) (lf 1130494775330652172) (lf 44535120437257) (lf 44535120437257)) (node (lf 1080995317645164718) (lf 6051162634893771505672) (lf 1080995317645164718) (lf 1080995317645164718)) (node (lf 136348770959367) (lf 7010510428015306260502) (lf 136348770959367) (lf 136348770959367))))) (node (node (node (node (lf 1106053) (lf 94567328858156) (lf 7305766419586253045782) (lf 1106053)) (node (lf 15503581351) (lf 13422362678) (lf 15503581351) (lf 15503581351)) (node (lf 50032947060803) (lf 1130488178797658132) (lf 50032947060803) (lf 50032947060803)) (node (lf 974931) (lf 6493929528659879837704) (lf 974931) (lf 974931))) (node (node (lf 81000834017446539126980612) (lf 12886007872) (lf 130854232637472) (lf 81000834017446539126980612)) (node (lf 12819243183) (lf 8265060184905422045248) (lf 12819243183) (lf 12819243183)) (node (lf 14295916691) (lf 137999044706330) (lf 14295916691) (lf 14295916691)) (node (lf 3449251) (lf 8781541966586139164680) (lf 3449251) (lf 3449251))) (node (node (lf 5704491029) (lf 8855211860285916020764) (lf 891813892698193962) (lf 5704491029)) (node (lf 136352328261812) (lf 123159530176596) (lf 136352328261812) (lf 136352328261812)) (node (lf 6510338139) (lf 1130522264866586662) (lf 6510338139) (lf 6510338139)) (node (lf 3522869) (lf 7453250294686092181516) (lf 3522869) (lf 3522869))) (node (node (lf 1302559) (lf 11543461932) (lf 891817186803892286) (lf 1302559)) (node (lf 125907840311491) (lf 1103463281693196296) (lf 125907840311491) (lf 125907840311491)) (node (lf 1108012517094375590) (lf 138001460822078) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3424613) (lf 747678907372978196) (lf 3424613) (lf 3424613)))) (node (node (node (lf 1089541) (lf 954862082686615563) (lf 8191264178321450680342) (lf 1089541)) (node (lf 101166882275464) (lf 15033172022) (lf 101166882275464) (lf 101166882275464)) (node (lf 44535388921869) (lf 1130512368053829652) (lf 44535388921869) (lf 44535388921869)) (node (lf 2056371) (lf 693629116385280008) (lf 2056371) (lf 2056371))) (node (node (lf 647175) (lf 1080976070084001868) (lf 7010510435711887654948) (lf 647175)) (node (lf 12953460911) (lf 9150666030031676768320) (lf 12953460911) (lf 12953460911)) (node (lf 6376071239) (lf 138001863180320) (lf 6376071239) (lf 6376071239)) (node (lf 3326221) (lf 6493920523659648335884) (lf 3326221) (lf 3326221))) (node (node (lf 450583) (lf 8412580074508629049372) (lf 855785096081817648) (lf 450583)) (node (lf 11732412989545260630046) (lf 15301640282) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 15101313240) (lf 1130514568553513002) (lf 15101313240) (lf 15101313240)) (node (lf 3440961) (lf 7305766414088694906892) (lf 3440961) (lf 3440961))) (node (node (lf 14966841503) (lf 1116991671687888948) (lf 891820483728162884) (lf 14966841503)) (node (lf 8412670172896167501956) (lf 134702523547656) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 13282196226605860028488) (lf 1103500669249847366) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 3285391) (lf 882786896194338836) (lf 3285391) (lf 3285391)))) (node (node (node (lf 13221601413) (lf 112159514787894) (lf 84669374922778) (lf 13221601413)) (node (lf 26941055131661) (lf 105560230330426) (lf 26941055131661) (lf 26941055131661)) (node (lf 5436465227) (lf 1103473178237517846) (lf 5436465227) (lf 5436465227)) (node (lf 974951) (lf 8781397851398063046664) (lf 974951) (lf 974951))) (node (node (lf 7600842271574581133446) (lf 1026943867054456843) (lf 7305676356389798494246) (lf 7600842271574581133446)) (node (lf 3557187619) (lf 8855464086054305038408) (lf 3557187619) (lf 3557187619)) (node (lf 729173) (lf 1130496975964553252) (lf 729173) (lf 729173)) (node (lf 3440925) (lf 7231799293808627335180) (lf 3440925) (lf 3440925))) (node (node (lf 1261056275651919880) (lf 9150620974244193681436) (lf 1071961177267748926) (lf 1261056275651919880)) (node (lf 12953518256) (lf 9150666047623862812768) (lf 12953518256) (lf 12953518256)) (node (lf 13134604255219359170628) (lf 1130514568956166192) (lf 13134604255219359170628) (lf 13134604255219359170628)) (node (lf 3260747) (lf 7453160227091591118868) (lf 3260747) (lf 3260747))) (node (node (lf 11208532131) (lf 123157382692916) (lf 108858631127110) (lf 11208532131)) (node (lf 44535120453701) (lf 1103512759717183496) (lf 44535120453701) (lf 44535120453701)) (node (lf 1957999) (lf 134706147213392) (lf 1957999) (lf 1957999)) (node (lf 3506553) (lf 882787994900365334) (lf 3506553) (lf 3506553)))) (node (node (node (lf 13490069641) (lf 9328869434) (lf 909820588183601184) (lf 13490069641)) (node (lf 1062946280693907596) (lf 131948912263226) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1071978770998051014) (lf 1103500666028621846) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 3113076) (lf 7453340364479616499720) (lf 3113076) (lf 3113076))) (node (node (lf 1204243) (lf 15435874315) (lf 855775195645329446) (lf 1204243)) (node (lf 1098979476296319124) (lf 123158993305676) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 136904298930377) (lf 1103512761596231716) (lf 136904298930377) (lf 136904298930377)) (node (lf 3244331) (lf 855760899175350284) (lf 3244331) (lf 3244331))) (node (node (lf 85772310036618) (lf 7527136367765052981292) (lf 999917876880851032) (lf 85772310036618)) (node (lf 8338874188302428700867) (lf 131956831289446) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 61029808365607) (lf 16443179088) (lf 61029808365607) (lf 61029808365607)) (node (lf 3408215) (lf 693635713455046676) (lf 3408215) (lf 3408215))) (node (node (lf 12148121765) (lf 123151745237046) (lf 1071978764487688286) (lf 12148121765)) (node (lf 48933703852041) (lf 1130500272888872972) (lf 48933703852041) (lf 48933703852041)) (node (lf 1974385) (lf 7305541231908302716936) (lf 1974385) (lf 1974385)) (node (lf 85771235541020) (lf 6494019608349008805910) (lf 85771235541020) (lf 85771235541020)))))) (node (node (node (node (node (lf 155653) (lf 85767946993675) (lf 8191120063133374562326) (lf 155653)) (node (lf 99517413499013) (lf 475190) (lf 99517413499013) (lf 99517413499013)) (node (lf 110514274869385) (lf 1130512367516958732) (lf 110514274869385) (lf 110514274869385)) (node (lf 1657386792662138960) (lf 666607513789169672) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 352267) (lf 131950724382778) (lf 96762392346656) (lf 352267)) (node (lf 3288719399) (lf 15301640250) (lf 3288719399) (lf 3288719399)) (node (lf 62128917192777) (lf 1130534358420930582) (lf 62128917192777) (lf 62128917192777)) (node (lf 3187075) (lf 7305793433487435923464) (lf 3187075) (lf 3187075))) (node (node (lf 10403094675) (lf 136348770959466) (lf 8191246172719034187814) (lf 10403094675)) (node (lf 30239992635415) (lf 125358016593996) (lf 30239992635415) (lf 30239992635415)) (node (lf 136354476007624) (lf 101166210785318) (lf 136354476007624) (lf 136354476007624)) (node (lf 3178801) (lf 76972793528332) (lf 3178801) (lf 3178801))) (node (node (lf 15944730714125) (lf 105564659515436) (lf 130854232637544) (lf 15944730714125)) (node (lf 55530505183301) (lf 136355548954736) (lf 55530505183301) (lf 55530505183301)) (node (lf 108203214782563847118798918) (lf 16443179112) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3440987) (lf 855765297221861396) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1138823) (lf 94567328989228) (lf 7453367393773962166294) (lf 1138823)) (node (lf 12416589991) (lf 13690830902) (lf 12416589991) (lf 12416589991)) (node (lf 99739700883462732043010058) (lf 1103473178103300116) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2023669) (lf 7453160220494521352200) (lf 2023669) (lf 2023669))) (node (node (lf 112711552835717) (lf 109957203165195) (lf 891820483057057824) (lf 112711552835717)) (node (lf 12819226791) (lf 12885639232) (lf 12819226791) (lf 12819226791)) (node (lf 12544308434414017740820) (lf 137999715434528) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3178761) (lf 999873890375827464) (lf 3178761) (lf 3178761))) (node (node (lf 117110136283283) (lf 98966515908636) (lf 7305766430581369323562) (lf 117110136283283)) (node (lf 1414164371814629418) (lf 9150621005030519259220) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 123160269275294) (lf 1103512761730449446) (lf 123160269275294) (lf 123160269275294)) (node (lf 3391803) (lf 7305703363693911605260) (lf 3391803) (lf 3391803))) (node (node (lf 2080595991) (lf 9150611975841031946284) (lf 909831585313407038) (lf 2080595991)) (node (lf 117111478853765) (lf 1130488177992351752) (lf 117111478853765) (lf 117111478853765)) (node (lf 57731273498697) (lf 1130512371275055172) (lf 57731273498697) (lf 57731273498697)) (node (lf 3178857) (lf 828759098391920660) (lf 3178857) (lf 3178857)))) (node (node (node (lf 1409392645) (lf 98965375500340) (lf 972859989864153110) (lf 1409392645)) (node (lf 90067113590792198824411146) (lf 126450951569462) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1495237412451287052) (lf 1130525562193559572) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 991349) (lf 972852292208558088) (lf 991349) (lf 991349))) (node (node (lf 1433745) (lf 1080980468130512980) (lf 765702103586127908) (lf 1433745)) (node (lf 16174686381) (lf 9150503904843137646664) (lf 16174686381) (lf 16174686381)) (node (lf 5570617367) (lf 16442327072) (lf 5570617367) (lf 5570617367)) (node (lf 3293455) (lf 7453151215494289850380) (lf 3293455) (lf 3293455))) (node (node (lf 2214780949) (lf 8486457122796149047324) (lf 855780693203468336) (lf 2214780949)) (node (lf 105565935485086) (lf 868442) (lf 105565935485086) (lf 105565935485086)) (node (lf 7181475939) (lf 134701583761450) (lf 7181475939) (lf 7181475939)) (node (lf 3178821) (lf 7453367388276404027404) (lf 3178821) (lf 3178821))) (node (node (lf 6509830173) (lf 7527172400960118521908) (lf 909834883848290372) (lf 6509830173)) (node (lf 98531217785703672605851654) (lf 1103490769484300296) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1630363545429098570) (lf 1130534361642156102) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3457393) (lf 999880487445594132) (lf 3457393) (lf 3457393)))) (node (node (node (lf 188423) (lf 9329000502) (lf 101165405175834) (lf 188423)) (node (lf 1351106279510409228) (lf 1117002666804314170) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 6375989323) (lf 101165137043478) (lf 6375989323) (lf 6375989323)) (node (lf 2039929) (lf 7305703361494888349704) (lf 2039929) (lf 2039929))) (node (node (lf 5435957261) (lf 15033171979) (lf 891813892429758502) (lf 5435957261)) (node (lf 98968060313746) (lf 126457259802696) (lf 98968060313746) (lf 98968060313746)) (node (lf 53332287332425) (lf 1130507971080994852) (lf 53332287332425) (lf 53332287332425)) (node (lf 3178789) (lf 675616916899020812) (lf 3178789) (lf 3178789))) (node (node (lf 50029725442067) (lf 136349911810076) (lf 107764488405060) (lf 50029725442067)) (node (lf 5570617411) (lf 126459138850916) (lf 5570617411) (lf 5570617411)) (node (lf 130307497435301) (lf 1130525564072607792) (lf 130307497435301) (lf 130307497435301)) (node (lf 3211601) (lf 6051225691885624573972) (lf 3211601) (lf 3211601))) (node (node (lf 12013887651) (lf 8855473082258443518004) (lf 999907975907491910) (lf 12013887651)) (node (lf 57729796874311) (lf 1130485979237498892) (lf 57729796874311) (lf 57729796874311)) (node (lf 61030076833871) (lf 1130534363252768862) (lf 61030076833871) (lf 61030076833871)) (node (lf 3391869) (lf 999881586956828694) (lf 3391869) (lf 3391869))))) (node (node (node (node (lf 548871) (lf 1116978478823964700) (lf 891813891356016662) (lf 548871)) (node (lf 1368103) (lf 105560230330422) (lf 1368103) (lf 1368103)) (node (lf 110514207752328) (lf 1103500665357533196) (lf 110514207752328) (lf 110514207752328)) (node (lf 16175186156) (lf 666607517010395144) (lf 16175186156) (lf 16175186156))) (node (node (lf 1400971) (lf 900825487919087680) (lf 104465953177632) (lf 1400971)) (node (lf 4228243499) (lf 131948912394298) (lf 4228243499) (lf 4228243499)) (node (lf 101553901350691461298454544) (lf 1130496975293464602) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 3252619) (lf 8191237149027105013768) (lf 3252619) (lf 3252619))) (node (node (lf 12013723795) (lf 16644104312) (lf 1071947978161913894) (lf 12013723795)) (node (lf 11437512784544503578662) (lf 126457528238156) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 52232909840411) (lf 1130511269750145062) (lf 52232909840411) (lf 52232909840411)) (node (lf 3309873) (lf 738667311682322444) (lf 3309873) (lf 3309873))) (node (node (lf 1279039888305586188) (lf 112161729380396) (lf 8191237178713918963774) (lf 1279039888305586188)) (node (lf 97926090784102505085681668) (lf 138000521404464) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 135805726941383) (lf 1130511271360757822) (lf 135805726941383) (lf 135805726941383)) (node (lf 3375457) (lf 81369229426708) (lf 3375457) (lf 3375457)))) (node (node (node (lf 1204363) (lf 11543085067) (lf 882787997316579350) (lf 1204363)) (node (lf 11879620745) (lf 14227767350) (lf 11879620745) (lf 11879620745)) (node (lf 927853687049044106) (lf 1130500273425743892) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 2007219) (lf 675614717875765256) (lf 2007219) (lf 2007219))) (node (node (lf 7527046280383705464964) (lf 1080973871060746312) (lf 108858631045152) (lf 7527046280383705464964)) (node (lf 1450033) (lf 123158187999296) (lf 1450033) (lf 1450033)) (node (lf 117112149942421) (lf 134701985955872) (lf 117112149942421) (lf 117112149942421)) (node (lf 3293449) (lf 999873891047030792) (lf 3293449) (lf 3293449))) (node (node (lf 117110136283269) (lf 1035913683047727132) (lf 855777394668585002) (lf 117110136283269)) (node (lf 1564735) (lf 9150666041026793046100) (lf 1564735) (lf 1564735)) (node (lf 53332690018385) (lf 138001058709546) (lf 53332690018385) (lf 53332690018385)) (node (lf 3211583) (lf 882806691430170636) (lf 3211583) (lf 3211583))) (node (node (lf 6375596055) (lf 126455380754476) (lf 1071961172301447230) (lf 6375596055)) (node (lf 125907840311429) (lf 1130493675550572552) (lf 125907840311429) (lf 125907840311429)) (node (lf 66528037642341) (lf 1103500669115629636) (lf 66528037642341) (lf 66528037642341)) (node (lf 3359083) (lf 891813891221798932) (lf 3359083) (lf 3359083)))) (node (node (node (lf 4630814725) (lf 12080021515) (lf 738675003700281370) (lf 4630814725)) (node (lf 783720904639398026) (lf 136347495776310) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 130305886822541) (lf 1130534358286712852) (lf 130305886822541) (lf 130305886822541)) (node (lf 2040053) (lf 6493992579054663139336) (lf 2040053) (lf 2040053))) (node (node (lf 1695883) (lf 7114276875) (lf 7305766427282834440228) (lf 1695883)) (node (lf 16174817457) (lf 8855392028460266979400) (lf 16174817457) (lf 16174817457)) (node (lf 12618104422856315781190) (lf 16442523680) (lf 12618104422856315781190) (lf 12618104422856315781190)) (node (lf 3490073) (lf 666609717644263436) (lf 3490073) (lf 3490073))) (node (node (lf 5972959255) (lf 10469720092) (lf 8781623053369664536624) (lf 5972959255)) (node (lf 175926223028272) (lf 9150612004428334268512) (lf 175926223028272) (lf 175926223028272)) (node (lf 15369789635) (lf 138001058758704) (lf 15369789635) (lf 15369789635)) (node (lf 3162439) (lf 5682272796012252938260) (lf 3162439) (lf 3162439))) (node (node (lf 87046201075363972919820304) (lf 112162266251316) (lf 972885278631592004) (lf 87046201075363972919820304)) (node (lf 127007486173379) (lf 134699301863432) (lf 127007486173379) (lf 127007486173379)) (node (lf 16175177957) (lf 134703731245130) (lf 16175177957) (lf 16175177957)) (node (lf 3391859) (lf 6272586621870053474326) (lf 3391859) (lf 3391859)))) (node (node (node (lf 1237127) (lf 1105974) (lf 8191210137324945391642) (lf 1237127)) (node (lf 130303739125925) (lf 13690830906) (lf 130303739125925) (lf 130303739125925)) (node (lf 7449862223) (lf 1103489670912180246) (lf 7449862223) (lf 7449862223)) (node (lf 1693419988130267224) (lf 101164197216264) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 3288604689) (lf 1080989264223535204) (lf 999900283486847014) (lf 3288604689)) (node (lf 11363716796102272647188) (lf 9150666034429723279432) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 5973385289) (lf 1130514568150859812) (lf 5973385289) (lf 5973385289)) (node (lf 3162407) (lf 7010456379322219577356) (lf 3162407) (lf 3162407))) (node (node (lf 85231410240267290920763402) (lf 1080958476085542956) (lf 108864000032838) (lf 85231410240267290920763402)) (node (lf 13624713411) (lf 9150666049822886068324) (lf 13624713411) (lf 13624713411)) (node (lf 9003074083391570215076) (lf 1130534360165761072) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3375445) (lf 828747003763834900) (lf 3375445) (lf 3375445))) (node (node (lf 55528894341157) (lf 9150666023434607001652) (lf 1071967769371410506) (lf 55528894341157)) (node (lf 57729259986953) (lf 1103472078054785036) (lf 57729259986953) (lf 57729259986953)) (node (lf 132507192058031) (lf 5534653800828964536328) (lf 132507192058031) (lf 132507192058031)) (node (lf 3506557) (lf 828752501456273430) (lf 3506557) (lf 3506557))))) (node (node (node (node (lf 548883) (lf 94567328596012) (lf 999900282413105174) (lf 548883)) (node (lf 88859811120685952352403462) (lf 1026930672914726966) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1663051) (lf 1130534357749841932) (lf 1663051) (lf 1663051)) (node (lf 16175169712) (lf 5682272789415183171592) (lf 16175169712) (lf 16175169712))) (node (node (lf 42334217805837) (lf 1035933476740448320) (lf 118759604551712) (lf 42334217805837)) (node (lf 7449600047) (lf 16643981370) (lf 7449600047) (lf 7449600047)) (node (lf 6107603027) (lf 1130511268944838682) (lf 6107603027) (lf 6107603027)) (node (lf 3326211) (lf 7969885227341442498568) (lf 3326211) (lf 3326211))) (node (node (lf 1220629) (lf 774704901707366428) (lf 7305703380186586021930) (lf 1220629)) (node (lf 136902151184565) (lf 136353133035596) (lf 136902151184565) (lf 136902151184565)) (node (lf 1558297154224209946) (lf 134701315129382) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3424565) (lf 828755799320117260) (lf 3424565) (lf 3424565))) (node (node (lf 10537353356) (lf 116559775957036) (lf 891817185193279550) (lf 10537353356)) (node (lf 117111478853827) (lf 138003608412254) (lf 117111478853827) (lf 117111478853827)) (node (lf 1108016365720846534) (lf 1130522266477199422) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3514795) (lf 6493992585651732906004) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1597587) (lf 98965375107124) (lf 891795196571336726) (lf 1597587)) (node (lf 101166882275492) (lf 737334) (lf 101166882275492) (lf 101166882275492)) (node (lf 113263322349706) (lf 1103489670777962516) (lf 113263322349706) (lf 113263322349706)) (node (lf 2023603) (lf 7305604282303086018568) (lf 2023603) (lf 2023603))) (node (node (lf 385041) (lf 112159514902604) (lf 999917870841004064) (lf 385041)) (node (lf 11216124826914795126800) (lf 126456722931776) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 9002984002601856041108) (lf 134702925594656) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3244301) (lf 6051198665889813790732) (lf 3244301) (lf 3244301))) (node (node (lf 954862087049461892) (lf 85767947239452) (lf 909820588586516522) (lf 954862087049461892)) (node (lf 96111964126363120197550110) (lf 1117015860944044122) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1585320401457315920) (lf 1130511270018580522) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3350935) (lf 972878683977744396) (lf 3350935) (lf 3350935))) (node (node (lf 14966579355) (lf 9150666019036560490540) (lf 999903577860980798) (lf 14966579355)) (node (lf 8412634141899923931268) (lf 1130496974085505032) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 13282160193960349040712) (lf 1130514570432561222) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3539307) (lf 1071957876316946452) (lf 3539307) (lf 3539307)))) (node (node (node (lf 13221568645) (lf 105562444922934) (lf 855768595756744730) (lf 13221568645)) (node (lf 95668988559498) (lf 16643981366) (lf 95668988559498) (lf 95668988559498)) (node (lf 1062962225558880396) (lf 137998775877654) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 2023543) (lf 828753600028393480) (lf 2023543) (lf 2023543))) (node (node (lf 1433759) (lf 136348770959450) (lf 90166933454884) (lf 1433759)) (node (lf 1466419) (lf 123158724870216) (lf 1466419) (lf 1466419)) (node (lf 6510288981) (lf 1103473179177041956) (lf 6510288981) (lf 6510288981)) (node (lf 3277083) (lf 6051207673089068548108) (lf 3277083) (lf 3277083))) (node (node (lf 5972860937) (lf 123155772080156) (lf 972881985465417790) (lf 5972860937)) (node (lf 106115624272048) (lf 126458870415456) (lf 106115624272048) (lf 106115624272048)) (node (lf 1035953273856082082) (lf 1103490772168654896) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3342663) (lf 6272568606372032331796) (lf 3342663) (lf 3342663))) (node (node (lf 3422855203) (lf 9150539922645040398388) (lf 909835983359918150) (lf 3422855203)) (node (lf 1035941177416278150) (lf 1130525561388253192) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 15906676909) (lf 138003608223824) (lf 15906676909) (lf 15906676909)) (node (lf 3424633) (lf 792716001010778134) (lf 3424633) (lf 3424633)))) (node (node (node (lf 9740205138888510980100) (lf 112159514787898) (lf 101166210138144) (lf 9740205138888510980100)) (node (lf 130303739076749) (lf 123151745499194) (lf 130303739076749) (lf 130303739076749)) (node (lf 14966972615) (lf 1130514567211335702) (lf 14966972615) (lf 14966972615)) (node (lf 1121531563521802424) (lf 1071957875511640072) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 11879456909) (lf 126453166194790) (lf 7305766428382346068006) (lf 11879456909)) (node (lf 99517816152213) (lf 9150539935839179931724) (lf 99517816152213) (lf 99517816152213)) (node (lf 123709622493385) (lf 1130525563267301412) (lf 123709622493385) (lf 123709622493385)) (node (lf 3326247) (lf 693631315408535564) (lf 3326247) (lf 3326247))) (node (node (lf 87421711769747) (lf 94564040261676) (lf 118759604551760) (lf 87421711769747)) (node (lf 14161600707) (lf 1117019159479009382) (lf 14161600707) (lf 14161600707)) (node (lf 61029942616103) (lf 138001998348358) (lf 61029942616103) (lf 61029942616103)) (node (lf 3490133) (lf 7453178241490100633620) (lf 3490133) (lf 3490133))) (node (node (lf 12148056227) (lf 109955995090998) (lf 130849266532432) (lf 12148056227)) (node (lf 57730333745221) (lf 1103475376589717516) (lf 57730333745221) (lf 57730333745221)) (node (lf 131957436039342) (lf 6272523563778688778248) (lf 131957436039342) (lf 131957436039342)) (node (lf 774704907143184412) (lf 7305658333195195957270) (lf 774704907143184412) (lf 774704907143184412))))) (node (node (node (node (lf 1138821) (lf 1008900880973791243) (lf 7969849206241004863510) (lf 1138821)) (node (lf 1035923583015338118) (lf 954875276826345526) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 58829979623499) (lf 134700106776596) (lf 58829979623499) (lf 58829979623499)) (node (lf 811091) (lf 828744803935240200) (lf 811091) (lf 811091))) (node (node (lf 81000834017453136398098442) (lf 12885426187) (lf 104458973855776) (lf 81000834017453136398098442)) (node (lf 16040468655) (lf 9150503900445091135552) (lf 16040468655) (lf 16040468655)) (node (lf 1744981) (lf 1130525562596212762) (lf 1744981) (lf 1744981)) (node (lf 3482023) (lf 909801896888844296) (lf 3482023) (lf 3482023))) (node (node (lf 5704687637) (lf 9150359765465805717532) (lf 972878685991010346) (lf 5704687637)) (node (lf 34638576115755) (lf 1026937270387376212) (lf 34638576115755) (lf 34638576115755)) (node (lf 12913153249393756454942) (lf 1103503965637296166) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3359031) (lf 765688907835981836) (lf 3359031) (lf 3359031))) (node (node (lf 2214846491) (lf 9150593961442522431532) (lf 8781541996272953114686) (lf 2214846491)) (node (lf 125908377182403) (lf 1130484879457419272) (lf 125908377182403) (lf 125908377182403)) (node (lf 1108016365720617126) (lf 1071961172771455038) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3457381) (lf 6494019607249497178132) (lf 3457381) (lf 3457381)))) (node (node (node (lf 872488965) (lf 954862086377865268) (lf 972859988790345750) (lf 872488965)) (node (lf 101166882259080) (lf 1035953265466703926) (lf 101166882259080) (lf 101166882259080)) (node (lf 42336231399437) (lf 1130514567077117972) (lf 42336231399437) (lf 42336231399437)) (node (lf 1859795) (lf 101164196823048) (lf 1859795) (lf 1859795))) (node (node (lf 647215) (lf 1117004867103031372) (lf 7010528450110397169700) (lf 647215)) (node (lf 16174686383) (lf 131954281152576) (lf 16174686383) (lf 16174686383)) (node (lf 6376071191) (lf 134703462531104) (lf 6376071191) (lf 6376071191)) (node (lf 3162383) (lf 828743704692031500) (lf 3162383) (lf 3162383))) (node (node (lf 86871553228934) (lf 8855301932278463594524) (lf 891813893100847152) (lf 86871553228934)) (node (lf 105565935485086) (lf 126450951569498) (lf 105565935485086) (lf 105565935485086)) (node (lf 1843422) (lf 134701583564842) (lf 1843422) (lf 1843422)) (node (lf 3506497) (lf 855760900383555596) (lf 3506497) (lf 3506497))) (node (node (lf 999903581552459926) (lf 12080037940) (lf 7969885260326791331908) (lf 999903581552459926)) (node (lf 1630279) (lf 138001058430984) (lf 1630279) (lf 1630279)) (node (lf 61030076801099) (lf 1130525565549002822) (lf 61030076801099) (lf 61030076801099)) (node (lf 3309935) (lf 891794095449096212) (lf 3309935) (lf 3309935)))) (node (node (node (lf 11074183301) (lf 116553870131211) (lf 828753601236353050) (lf 11074183301)) (node (lf 24741897609229) (lf 1080969471201902650) (lf 24741897609229) (lf 24741897609229)) (node (lf 5436465223) (lf 1130494776001740822) (lf 5436465223) (lf 5436465223)) (node (lf 7986798647) (lf 6494019600652427411464) (lf 7986798647) (lf 7986798647))) (node (node (lf 1187857) (lf 123152416636939) (lf 8781415882289246978086) (lf 1187857)) (node (lf 3557187603) (lf 9150611991234194735176) (lf 3557187603) (lf 3557187603)) (node (lf 8120967257) (lf 1103478676735262756) (lf 8120967257) (lf 8120967257)) (node (lf 3522845) (lf 7305586270103599759372) (lf 3522845) (lf 3522845))) (node (node (lf 1261056276323024904) (lf 126454307012636) (lf 891820490707484740) (lf 1261056276323024904)) (node (lf 1597507) (lf 131956428636256) (lf 1597507) (lf 1597507)) (node (lf 13134604255219359170596) (lf 134701986218032) (lf 13134604255219359170596) (lf 13134604255219359170596)) (node (lf 3440973) (lf 675621313334919188) (lf 3440973) (lf 3440973))) (node (node (lf 11476967587) (lf 8486529193584326639668) (lf 1071965570347958342) (lf 11476967587)) (node (lf 48933166964805) (lf 1130534357481406472) (lf 48933166964805) (lf 48933166964805)) (node (lf 62129856929895) (lf 138004682096720) (lf 62129856929895) (lf 62129856929895)) (node (lf 3539321) (lf 891795194289324054) (lf 3539321) (lf 3539321)))) (node (node (node (lf 900799099506311300) (lf 123154631229498) (lf 999892582073188384) (lf 900799099506311300)) (node (lf 1062944631225090188) (lf 737338) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 62127843434569) (lf 1130525562327777302) (lf 62127843434569) (lf 62127843434569)) (node (lf 2056429) (lf 855758701360300040) (lf 2056429) (lf 2056429))) (node (node (lf 1543675923) (lf 15436177510) (lf 8781505954281794551846) (lf 1543675923)) (node (lf 1098977826827436180) (lf 8486529206778466173004) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1117015867454554312) (lf 1130534359360454692) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3375405) (lf 882782497342226444) (lf 3375405) (lf 3375405))) (node (node (lf 86871821664394) (lf 8265006130714777223212) (lf 118759604682840) (lf 86871821664394)) (node (lf 1613893) (lf 136354877866086) (lf 1613893) (lf 1613893)) (node (lf 56631493189671) (lf 16845832272) (lf 56631493189671) (lf 56631493189671)) (node (lf 3424599) (lf 747678904554356756) (lf 3424599) (lf 3424599))) (node (node (lf 15369347237) (lf 126450682773558) (lf 15369347237) (lf 15369347237)) (node (lf 57729796874249) (lf 1130507969470382092) (lf 57729796874249) (lf 57729796874249)) (node (lf 62129856913489) (lf 7453115184498247565320) (lf 62129856913489) (lf 62129856913489)) (node (lf 85771235573788) (lf 828755799991205910) (lf 85771235573788) (lf 85771235573788)))))) (node (node (node (node (node (lf 286725) (lf 85771235835932) (lf 828759098526138390) (lf 286725)) (node (lf 125906229502117) (lf 900825483422728246) (lf 125906229502117) (lf 125906229502117)) (node (lf 119310502125705) (lf 1130514566540247052) (lf 119310502125705) (lf 119310502125705)) (node (lf 1657386792662138928) (lf 828743704423596040) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 614411) (lf 136348770959418) (lf 999895880608120864) (lf 614411)) (node (lf 4228259887) (lf 126450951569466) (lf 4228259887) (lf 4228259887)) (node (lf 101553310987325458780586000) (lf 137999044313114) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 3195139) (lf 7453367386077380771848) (lf 3195139) (lf 3195139))) (node (node (lf 12013707411) (lf 868363) (lf 909818391173873702) (lf 12013707411)) (node (lf 34638307581975) (lf 1035940071595622476) (lf 34638307581975) (lf 34638307581975)) (node (lf 1117015867454554312) (lf 138001058676774) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3211569) (lf 7305649320498383061004) (lf 3211569) (lf 3211569))) (node (node (lf 18143888187405) (lf 7527172396562072010796) (lf 7305793463174249873470) (lf 18143888187405)) (node (lf 55531042054213) (lf 137999045009434) (lf 55531042054213) (lf 55531042054213)) (node (lf 131407143526599) (lf 16845832296) (lf 131407143526599) (lf 131407143526599)) (node (lf 3490139) (lf 882786895388737556) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1204359) (lf 1080958476085461003) (lf 882787995705966614) (lf 1204359)) (node (lf 11879637129) (lf 1026937269984591926) (lf 11879637129) (lf 11879637129)) (node (lf 99740291179273090748661770) (lf 1130494775867523092) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 2056437) (lf 675614716265152520) (lf 2056437) (lf 2056437))) (node (node (lf 112711552966797) (lf 109960491647048) (lf 107757508788256) (lf 112711552966797)) (node (lf 16040452263) (lf 8412724209487914467392) (lf 16040452263) (lf 16040452263)) (node (lf 12544308436063486509076) (lf 134701314785312) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 3211529) (lf 74773770665992) (lf 3211529) (lf 3211529))) (node (node (lf 99516339626117) (lf 864776894657511452) (lf 7453340383171314171946) (lf 99516339626117)) (node (lf 1414164371814629402) (lf 126458065109076) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 123160269275294) (lf 1130534359494672422) (lf 123160269275294) (lf 123160269275294)) (node (lf 3440955) (lf 7453277316283856453644) (lf 3440955) (lf 3440955))) (node (node (lf 4228112411) (lf 125355869110316) (lf 972881979022901310) (lf 4228112411)) (node (lf 125907571875973) (lf 134699301470216) (lf 125907571875973) (lf 125907571875973)) (node (lf 66528037642343) (lf 1130514570298343492) (lf 66528037642343) (lf 66528037642343)) (node (lf 3228009) (lf 792714903646765076) (lf 3228009) (lf 3228009)))) (node (node (node (lf 2483134469) (lf 1080962875944468532) (lf 8781623039076013375510) (lf 2483134469)) (node (lf 90068884478223274941366282) (lf 1080990361923141686) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 130305886871749) (lf 134700107366420) (lf 130305886871749) (lf 130305886871749)) (node (lf 958565) (lf 999873890375434248) (lf 958565) (lf 958565))) (node (node (lf 1695889) (lf 14228185172) (lf 7305703376888051138596) (lf 1695889)) (node (lf 132504104607917) (lf 112163608428616) (lf 132504104607917) (lf 132504104607917)) (node (lf 7986733127) (lf 16844980256) (lf 7986733127) (lf 7986733127)) (node (lf 3326223) (lf 666609716033650700) (lf 3326223) (lf 3326223))) (node (node (lf 1543675913) (lf 8855392004271011168284) (lf 8781505959779352690736) (lf 1543675913)) (node (lf 12819218590) (lf 1117024657037197402) (lf 12819218590) (lf 12819218590)) (node (lf 6778806339) (lf 138000118644778) (lf 6778806339) (lf 6778806339)) (node (lf 3195205) (lf 7969876222341210996748) (lf 3195205) (lf 3195205))) (node (node (lf 53330676293661) (lf 8855337974269622157364) (lf 972885277557784644) (lf 53330676293661)) (node (lf 113812943986883) (lf 1130512367248523272) (lf 113812943986883) (lf 113812943986883)) (node (lf 1630363545429098538) (lf 134703731048522) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3482023) (lf 81370840432660) (lf 3482023) (lf 3482023)))) (node (node (node (lf 319495) (lf 131950724382774) (lf 972878684917268506) (lf 319495)) (node (lf 97318390292645) (lf 13422362682) (lf 97318390292645) (lf 97318390292645)) (node (lf 7449731147) (lf 134702523662358) (lf 7449731147) (lf 7449731147)) (node (lf 13872496543863466164312) (lf 855785093397463048) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 2214731785) (lf 15033524320) (lf 909828290939273254) (lf 2214731785)) (node (lf 1482805) (lf 1080973869248757832) (lf 1482805) (lf 1482805)) (node (lf 66526963769429) (lf 1103489671851704356) (lf 66526963769429) (lf 66526963769429)) (node (lf 3195173) (lf 693631310576697356) (lf 3195173) (lf 3195173))) (node (node (lf 50031738724379) (lf 9150395803058917769260) (lf 1071964475802632260) (lf 50031738724379)) (node (lf 6644359235) (lf 1080989262411546724) (lf 6644359235) (lf 6644359235)) (node (lf 1099008066820260036) (lf 134701986414640) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3244369) (lf 6125012668180596998164) (lf 3244369) (lf 3244369))) (node (node (lf 15235113123) (lf 9150620987438333214772) (lf 8781650087062056714310) (lf 15235113123)) (node (lf 44535120453641) (lf 1130488178260787212) (lf 44535120453641) (lf 44535120453641)) (node (lf 13503521126143666798638) (lf 134706147213416) (lf 13503521126143666798638) (lf 13503521126143666798638)) (node (lf 3416479) (lf 82470351667222) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 286731) (lf 10470121500) (lf 909828289865531414) (lf 286731)) (node (lf 10846928735012479320070) (lf 1080969471201902646) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 972888033719779464) (lf 1130525561656688652) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 132507124990128) (lf 7969660047360073564168) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 1663115) (lf 954868683447631936) (lf 107764488110112) (lf 1663115)) (node (lf 7449468971) (lf 868410) (lf 7449468971) (lf 7449468971)) (node (lf 101553901350691461164236816) (lf 1130500273828397082) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 3285391) (lf 882780300735184904) (lf 3285391) (lf 3285391))) (node (node (lf 14161207443) (lf 16643981323) (lf 999890383721447462) (lf 14161207443)) (node (lf 11437512784544503578646) (lf 1117004865827848268) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 50033349713947) (lf 1103490771497566246) (lf 50033349713947) (lf 50033349713947)) (node (lf 3326257) (lf 828753600296828940) (lf 3326257) (lf 3326257))) (node (node (lf 86322065875085) (lf 8412670155297269645356) (lf 882809987549134910) (lf 86322065875085)) (node (lf 97926681079912863791333380) (lf 138001460928574) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 135805726941351) (lf 1130512370872401982) (lf 135805726941351) (lf 135805726941351)) (node (lf 3408225) (lf 972858889278324756) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1335435) (lf 11543863340) (lf 891795194960723990) (lf 1335435)) (node (lf 12416491657) (lf 125351037190198) (lf 12416491657) (lf 12416491657)) (node (lf 927853687049044106) (lf 134702523645972) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 2056439) (lf 8781325793804024987656) (lf 2056439) (lf 2056439))) (node (node (lf 7527046286980976582794) (lf 1117002667811340360) (lf 122052099571744) (lf 7527046286980976582794)) (node (lf 62126769446957) (lf 1026926275271098432) (lf 62126769446957) (lf 62126769446957)) (node (lf 119311307415701) (lf 138000520839200) (lf 119311307415701) (lf 119311307415701)) (node (lf 3326217) (lf 5534689831825006821388) (lf 3326217) (lf 3326217))) (node (node (lf 810733704834072708) (lf 1116978477548355612) (lf 8781505956480817807402) (lf 810733704834072708)) (node (lf 35738356244535) (lf 131955623329876) (lf 35738356244535) (lf 35738356244535)) (node (lf 53332690018337) (lf 855777395541000234) (lf 53332690018337) (lf 53332690018337)) (node (lf 3244351) (lf 891813890684928012) (lf 3244351) (lf 3244351))) (node (node (lf 6375858207) (lf 1080958476085968940) (lf 8191327250706466537534) (lf 6375858207)) (node (lf 125908377182341) (lf 1103473177297993736) (lf 125908377182341) (lf 125908377182341)) (node (lf 62129454227529) (lf 1130525565414785092) (lf 62129454227529) (lf 62129454227529)) (node (lf 3441003) (lf 101165002522644) (lf 3441003) (lf 3441003)))) (node (node (node (lf 9463472261) (lf 12080734260) (lf 765696601867157530) (lf 9463472261)) (node (lf 783720904639398026) (lf 868406) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 129756131049668) (lf 1103466581167652886) (lf 129756131049668) (lf 129756131049668)) (node (lf 2007269) (lf 7305649318299359805448) (lf 2007269) (lf 2007269))) (node (node (lf 1302663) (lf 9329000538) (lf 855774096133701668) (lf 1302663)) (node (lf 16174686353) (lf 9150539933640156676168) (lf 16174686353) (lf 16174686353)) (node (lf 12618104422856315781142) (lf 16845176864) (lf 12618104422856315781142) (lf 12618104422856315781142)) (node (lf 3162395) (lf 8781316788803793485836) (lf 3162395) (lf 3162395))) (node (node (lf 5972877321) (lf 8412724189696705167388) (lf 891817192172601406) (lf 5972877321)) (node (lf 175926223028256) (lf 125359358771296) (lf 175926223028256) (lf 175926223028256)) (node (lf 15369789603) (lf 1103486374122078256) (lf 15369789603) (lf 15369789603)) (node (lf 3211591) (lf 675621310113693716) (lf 3211591) (lf 3211591))) (node (node (lf 1335331) (lf 8412670159695316156468) (lf 999906876395864132) (lf 1335331)) (node (lf 927851487757353094) (lf 137997836746760) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 16175177933) (lf 138002266128458) (lf 16175177933) (lf 16175177933)) (node (lf 3539315) (lf 7010456384819777716246) (lf 3539315) (lf 3539315)))) (node (node (node (lf 1368199) (lf 442379) (lf 882790194729222170) (lf 1368199)) (node (lf 130303739125901) (lf 1026937269984591930) (lf 130303739125901) (lf 130303739125901)) (node (lf 13893198023) (lf 1130511268676403222) (lf 13893198023) (lf 13893198023)) (node (lf 136905775325369) (lf 972878683709308936) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 5436088337) (lf 1117018061242564708) (lf 101166210678822) (lf 5436088337)) (node (lf 1387172460461588500) (lf 131954818023496) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 66526963769417) (lf 134701180911652) (lf 66526963769417) (lf 66526963769417)) (node (lf 3211559) (lf 7231817308207136849932) (lf 3211559) (lf 3211559))) (node (node (lf 85232590831888008332066826) (lf 1116987273641377836) (lf 1071965575314260038) (lf 85232590831888008332066826)) (node (lf 14161584323) (lf 131956697071716) (lf 14161584323) (lf 14161584323)) (node (lf 1099008066820014244) (lf 138001461477438) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3391829) (lf 7010456383720266088468) (lf 3391829) (lf 3391829))) (node (node (lf 10773132750418740527108) (lf 131953475846196) (lf 118754235842640) (lf 10773132750418740527108)) (node (lf 48933703852101) (lf 1130493675819008012) (lf 48933703852101) (lf 48933703852101)) (node (lf 131957436235982) (lf 5682227753418909384712) (lf 131957436235982) (lf 131957436235982)) (node (lf 3539325) (lf 8191093041535610290198) (lf 3539325) (lf 3539325))))) (node (node (node (node (lf 548899) (lf 94564040146951) (lf 101165136936982) (lf 548899)) (node (lf 11745419427) (lf 1035937872303685686) (lf 11745419427) (lf 11745419427)) (node (lf 50033081294923) (lf 1103464382010146836) (lf 50033081294923) (lf 50033081294923)) (node (lf 958563) (lf 675614713043927048) (lf 958563) (lf 958563))) (node (node (lf 80999653353768227677749252) (lf 105560230330375) (lf 122058139484192) (lf 80999653353768227677749252)) (node (lf 11879702699) (lf 109964048269376) (lf 11879702699) (lf 11879702699)) (node (lf 745555) (lf 1130512368456482842) (lf 745555) (lf 745555)) (node (lf 3350935) (lf 8191246156226359771144) (lf 3350935) (lf 3350935))) (node (node (lf 29139004465171) (lf 7084324429206577840156) (lf 7969786166841337839658) (lf 29139004465171)) (node (lf 16711622837) (lf 14227816532) (lf 16711622837) (lf 16711622837)) (node (lf 1558295504352788506) (lf 137999850012710) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3473717) (lf 7010528436916257636364) (lf 3473717) (lf 3473717))) (node (node (lf 86321998758028) (lf 94565114265644) (lf 7969885257028256448574) (lf 86321998758028)) (node (lf 125907571876035) (lf 1103458883646619656) (lf 125907571876035) (lf 125907571876035)) (node (lf 1108016365720846502) (lf 1130525565012131902) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3375461) (lf 738671708118220820) (lf 3375461) (lf 3375461)))) (node (node (node (lf 1597603) (lf 864790093830291508) (lf 8781541974282720559126) (lf 1597603)) (node (lf 96768164659336) (lf 1080987063388209206) (lf 96768164659336) (lf 96768164659336)) (node (lf 1679437) (lf 1130511268542185492) (lf 1679437) (lf 1679437)) (node (lf 2056419) (lf 693629114774667272) (lf 2056419) (lf 2056419))) (node (node (lf 385035) (lf 1026932874555457612) (lf 130849266532384) (lf 385035)) (node (lf 11216124835161333678096) (lf 1080969471202246720) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 1098995421161226388) (lf 138001460477984) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3260685) (lf 6124985642184786214924) (lf 3260685) (lf 3260685))) (node (node (lf 954862087519248516) (lf 10469457948) (lf 8191264189316566958122) (lf 954862087519248516)) (node (lf 11732417495893935505438) (lf 15033172058) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 1585320401457315872) (lf 1103490771766001706) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3375425) (lf 999900281742016524) (lf 3375425) (lf 3375425))) (node (node (lf 12819095703) (lf 131952938975276) (lf 8781650082664010203198) (lf 12819095703)) (node (lf 8412670170696942895236) (lf 1103478674856214536) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 13282196222757368004680) (lf 134703462613062) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3162479) (lf 855765298430066708) (lf 3162479) (lf 3162479)))) (node (node (node (lf 10000375941) (lf 109960223064118) (lf 882790193923620890) (lf 10000375941)) (node (lf 1417261) (lf 900825483422728250) (lf 1417261) (lf 1417261)) (node (lf 129756131000460) (lf 1103472078725873686) (lf 129756131000460) (lf 129756131000460)) (node (lf 991351) (lf 7305658325498614562824) (lf 991351) (lf 991351))) (node (node (lf 1695903) (lf 1106010) (lf 828755801064947750) (lf 1695903)) (node (lf 3691421747) (lf 8486529204579442917448) (lf 3691421747) (lf 3691421747)) (node (lf 5973385289) (lf 1130494776941264932) (lf 5973385289) (lf 5973385289)) (node (lf 3375389) (lf 6272568601973985820684) (lf 3375389) (lf 3375389))) (node (node (lf 5972959241) (lf 9150611967044938924060) (lf 999903583229689918) (lf 5972959241)) (node (lf 12953567416) (lf 1080987063388291168) (lf 12953567416) (lf 12953567416)) (node (lf 1876069) (lf 1130512369932877872) (lf 1876069) (lf 1876069)) (node (lf 3457353) (lf 828744804740546580) (lf 3457353) (lf 3457353))) (node (node (lf 6644080675) (lf 116560312827956) (lf 8781560015069509140550) (lf 6644080675)) (node (lf 1035941177349128326) (lf 134699302060040) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 15906480301) (lf 16442523728) (lf 15906480301) (lf 15906480301)) (node (lf 3449251) (lf 101165136347158) (lf 3449251) (lf 3449251)))) (node (node (node (lf 9731907717) (lf 116557561364538) (lf 855777391849848864) (lf 9731907717)) (node (lf 792728653582860428) (lf 126450683035706) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 16040714439) (lf 134700241387542) (lf 16040714439) (lf 16040714439)) (node (lf 1121531563521802424) (lf 7231979435594699227144) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 11879456905) (lf 1117019160754192486) (lf 7453340380972290916390) (lf 11879456905)) (node (lf 101716973625493) (lf 13690945612) (lf 101716973625493) (lf 101716973625493)) (node (lf 136904298930389) (lf 134701181108260) (lf 136904298930389) (lf 136904298930389)) (node (lf 3162411) (lf 765688905285763084) (lf 3162411) (lf 3162411))) (node (node (lf 711654513434574986) (lf 1116987273641410604) (lf 122058139484240) (lf 711654513434574986)) (node (lf 15235342531) (lf 15435907174) (lf 15235342531) (lf 15235342531)) (node (lf 57731273252903) (lf 138002266783818) (lf 57731273252903) (lf 57731273252903)) (node (lf 3539285) (lf 693635711844433940) (lf 3539285) (lf 3539285))) (node (node (lf 15369281699) (lf 112155286782006) (lf 999917871512141912) (lf 15369281699)) (node (lf 57729259970569) (lf 1130496974353940492) (lf 57729259970569) (lf 57729259970569)) (node (lf 1080995317645164718) (lf 6493884492663606050824) (lf 1080995317645164718) (lf 1080995317645164718)) (node (lf 810733704162213916) (lf 7969741119849947774998) (lf 810733704162213916) (lf 810733704162213916))))) (node (node (node (node (lf 1204357) (lf 1026915279751708683) (lf 8191210135125922136086) (lf 1204357)) (node (lf 11879637157) (lf 112156226453558) (lf 11879637157) (lf 11879637157)) (node (lf 58829174300739) (lf 137998641659924) (lf 58829174300739) (lf 58829174300739)) (node (lf 811059) (lf 7010438362724686807048) (lf 811059) (lf 811059))) (node (node (lf 86321394720901) (lf 12886040640) (lf 972881979022753824) (lf 86321394720901)) (node (lf 11745452199) (lf 8412670166292385923136) (lf 11745452199) (lf 11745452199)) (node (lf 12544308436063486623812) (lf 137999044902938) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 3514795) (lf 8191264170624869285896) (lf 3514795) (lf 3514795))) (node (node (lf 46732801187861) (lf 8486313007608072929308) (lf 999900283755282474) (lf 46732801187861)) (node (lf 34638576115739) (lf 8855464092651374805076) (lf 34638576115739) (lf 34638576115739)) (node (lf 15034212558) (lf 1130525563401519142) (lf 15034212558) (lf 15034212558)) (node (lf 3408183) (lf 7969759128750899150860) (lf 3408183) (lf 3408183))) (node (node (lf 2214846487) (lf 123156845821996) (lf 909831583702794302) (lf 2214846487)) (node (lf 117111747322053) (lf 1103464381204840456) (lf 117111747322053) (lf 117111747322053)) (node (lf 9076870067985174806694) (lf 1103512763341062206) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3506533) (lf 7010528441314304147476) (lf 3506533) (lf 3506533)))) (node (node (node (lf 1409359877) (lf 98962086723595) (lf 999881586957221910) (lf 1409359877)) (node (lf 1400875) (lf 1080989262411497526) (lf 1400875) (lf 1400875)) (node (lf 44535388872717) (lf 134700107169812) (lf 44535388872717) (lf 44535388872717)) (node (lf 1859763) (lf 882780298318970888) (lf 1859763) (lf 1859763))) (node (node (lf 81605370723245044590002182) (lf 13690830859) (lf 7305676355290286866468) (lf 81605370723245044590002182)) (node (lf 132504104607919) (lf 136352327729216) (lf 132504104607919) (lf 132504104607919)) (node (lf 5973270551) (lf 138001997414432) (lf 5973270551) (lf 5973270551)) (node (lf 3211535) (lf 7010429357724455305228) (lf 3211535) (lf 3211535))) (node (node (lf 86871553228934) (lf 105563585773596) (lf 972878686393663536) (lf 86871553228934)) (node (lf 12886466734) (lf 1080990361923141722) (lf 12886466734) (lf 12886466734)) (node (lf 1843416) (lf 138000118448170) (lf 1843416) (lf 1843416)) (node (lf 3522881) (lf 7969849200743446724620) (lf 3522881) (lf 3522881))) (node (node (lf 4362346527) (lf 1116991671687921716) (lf 891820485338775620) (lf 4362346527)) (node (lf 4899528771) (lf 1103486371437723656) (lf 4899528771) (lf 4899528771)) (node (lf 61030076801067) (lf 134703462809670) (lf 61030076801067) (lf 61030076801067)) (node (lf 3342703) (lf 891794097059708948) (lf 3342703) (lf 3342703)))) (node (node (node (lf 13221666949) (lf 6040240139) (lf 7010510430214329516058) (lf 13221666949)) (node (lf 26941055082509) (lf 12885426234) (lf 26941055082509) (lf 26941055082509)) (node (lf 6376005711) (lf 1130496975025029142) (lf 6376005711) (lf 6376005711)) (node (lf 974903) (lf 7305676339897124077576) (lf 974903) (lf 974903))) (node (node (lf 1140957193) (lf 1080987065200279648) (lf 828759099599880230) (lf 1140957193)) (node (lf 3959873587) (lf 125357748158536) (lf 3959873587) (lf 3959873587)) (node (lf 794713) (lf 1130500274499485732) (lf 794713) (lf 794713)) (node (lf 3178785) (lf 7453160222693544607756) (lf 3178785) (lf 3178785))) (node (node (lf 1261056276323008520) (lf 10469851164) (lf 909834889216999492) (lf 1261056276323008520)) (node (lf 4765294659) (lf 136354475212896) (lf 4765294659) (lf 4765294659)) (node (lf 13134604253569890156580) (lf 138000521101360) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3457357) (lf 7969669061156398088212) (lf 3457357) (lf 3457357))) (node (node (lf 11476983971) (lf 8855464075059188760628) (lf 8191327255104513048646) (lf 11476983971)) (node (lf 57729259987013) (lf 1103463281961631756) (lf 57729259987013) (lf 57729259987013)) (node (lf 62129856929871) (lf 134704670769240) (lf 62129856929871) (lf 62129856929871)) (node (lf 3187075) (lf 909809593067241494) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1138699) (lf 125353654517818) (lf 101166881308704) (lf 1138699)) (node (lf 1062946280693858444) (lf 1117015860944044090) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 53331750395977) (lf 134700241584150) (lf 53331750395977) (lf 53331750395977)) (node (lf 2007277) (lf 7969849198544423469064) (lf 2007277) (lf 2007277))) (node (node (lf 1812111379) (lf 131948912394251) (lf 7453376409769309945894) (lf 1812111379)) (node (lf 1098979476296204436) (lf 1026932872340865100) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 123159866671304) (lf 1130496976098770982) (lf 123159866671304) (lf 123159866671304)) (node (lf 3457325) (lf 891789696731185164) (lf 3457325) (lf 3457325))) (node (node (lf 1286173) (lf 8412580083304722071596) (lf 1071975470918910040) (lf 1286173)) (node (lf 55530236715075) (lf 1117024657037197418) (lf 55530236715075) (lf 55530236715075)) (node (lf 65428391780423) (lf 134704671424600) (lf 65428391780423) (lf 65428391780423)) (node (lf 3490135) (lf 765693303332274196) (lf 3490135) (lf 3490135))) (node (node (lf 12148056197) (lf 7114014774) (lf 12148056197) (lf 12148056197)) (node (lf 57730333745161) (lf 1103489670241091596) (lf 57730333745161) (lf 57730333745161)) (node (lf 62129856913457) (lf 8190984947447971807240) (lf 62129856913457) (lf 62129856913457)) (node (lf 900805696441352220) (lf 7010528442413815775254) (lf 900805696441352220) (lf 900805696441352220)))))))
set_option maxRecDepth 524288 in
private def p35939 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x11b407680bf0d7a1a143828289067e0d2415b89978bfe351a36ac7bb0da9003601992a5006e008433e82a501124b1413c8243067e49ec1a38349015a02a406b819b037606dc21b817f086a0d6c114860f001a4a1c6318c5918a231d463e82590b8214344cb528780ca1b3c2e089b30b824a1c12c8c8919ea33e428685ff16854a1e657814b177100360068c5e8d9f0a3c0428d5b19da33046e5825901da11b4948400d995634ac6468d431a7603b41448083020211b4286800c848719f412186cf01124a1c94c82a5254e09e4962c1df04a94a6694c92c4a58f0a841a352c5a58a35b4953d2a7067d4b169438d270d9e022412182570cfa0ab413c82a104aa00cc9528ca101064b1496180ed19a54b1615086cf01120954014927b08b24a0406d81bb1bc94b0e142806725864a42943d28703361b3c121826b1a9202141388d6d050606ec6f29281036e32140328cd301da02fc35e86850e0a095c15992c386920cfa960c2a5068d205e40b86eca57f4a2c6ee528799a64a1c95f8bdca50f0d1c0689286a57f08bc6c552bd8fbe1bb2367c6cf01924af2367c2432576334c33e86cf04fa4af40db8c8502964afa95ec24325760a6c95e52bf845a2f7295ed2a706854a5e3f086d08d9f305412192bb19a6038494b829b0102095c133825519fa00cc01b8047254a32840c180970d621a1436792bd0686035c0dd81b7086a37946428dd1020214340b752bd84864a9c95dc67d04f609fc04682a1256d4ae613f92b783ba095295ac437161611246e28db31bba0f6c3ad8de5256711c429452b18fbe1d323adc45d00d206a4347c0bf0d7a1a143b1851b090d1a2636887e10d7d00360b786d10daa1a2434786bf0eb602fc00684248487090c6c552af811605e2942d2850306022460a52ab868e0a6c1ad4243848601ac0688bdd2556334a121c2431ada4a261a9833e84874a6c6a4824304b233f49448cd3045e2f74955c347036e4aa60a58c84a54b06cc93a528984864a6c6a480d5053635b412c8cfd19a64a1c1178bdca50f05440a58c4d190a20ae081813c902f1f7c35242439056205c121833e902f206c40b92992536352406181bb036e06cc6f28c851942040494392a884870d1c1a4929b1a9220ac4ba89970486206c40b9299010a4a22415d29925363524042882b105e25e44d9824325560cfc1a492a52513031406c829b1ada4a2466952ad8fe21f2a955c1bb036e06cc6f28c8519421434954cdd1161613246e252a5a54a4a9e1a98d8aa54b0d2494d8d4912f226cc121882b253202146b6834703763794669928101da4a4294dc08d25354a8e06c8528a463023c91852a18d261bca94fc5450b8a1a8e35187aca53b1bcc05f86930d894a6e1508250a533334c94bc19b033a067c6508c85252b022c085529383b2083a085c10b02f94a46159928f817e4a3638287df0d794a2e07882b30e0a1a1435e80bf08b6117493f528981da0acc382870b0d0a1a3c35e86e3017e4a046f285250a5607340bf928502f23282943cca119a64a1494080830a1a265c4ba824302de1b4434486bf017e03bc6ee528582fe06040c18c4d182a4a0e02b80a8a50311a4232927f9b8a2c2c6e8527d819e03441a3527b818603141a35279895e04d23e2c6070d3b1a743e2527784022c0293ac08b02f949ce23a8528a4e311d429d43418c6e18bc2cb433f8682035419f47218ca20e7c25846a18d421c8292ed25d0e4507860f081e30c8549be9328534a06f40dc7fa8575206919ce32683190ce549b632684f90ce11a7e34f87daa4d7071429b526982ce062290dc7d30d331a643f2921aa4cf1f4c389c7e70e25133632d83c109991a8e35187e38fc619ea932d25b0f1d498e32686728e6f1a8c39b52618f261a7c39e834ea4bf1cdc38ec7f10e391dc6324869b8ee21a6c3f4c7e90cf549763f88710a46b0bac38ac67b246a1c5292dc6990fca19ea335c6450cd5496609d830ea4af1f5c3b846cd8d3e1b3292ac3530c251e063f88780a4a7193433852518eda1de63f887788db71b6c168c7d70e290afe16882bf01b5493e32f84df0276133a926c6370c521a02126c2a104990ac615881c906a1492e14f824ea493192426b8493093d491e00f8035076510b61b9842c9617023c237837308692c06329831305f12bf657e8b010b4216b45854b019622168c5844afd96062c042d38afc9d2b491c75183e51d29491e91f8ea707d23a4a922c00700020a141089243856a490637687df0e0948fe1fc83e31d3148f603883cea47703340698038a473191c2b092378cf61e6c91ac7d70fd148ce038846f079d48c62388434a45f0bdc097522d80e219c433083d6a45711e406d46778cc219da914c45b091519e627d8678a44f193433c52258e9a488e3ef8762a4430a742fb442d811e11bc216521f979614345ea45238ca608042b7451f8a46035c28f521d8cf60d343f287e70e7113ce32c84f30cd5486e322867a8c5718e43158680a433107428892178cf61e0490ac7f10fc5484e1518250a423077c12647998fce1e62907c67b0dfe1f1c3f5520d8bae1a02905c11303254826322865709c619aa903c6450cb219aa902c499093600e22f0c5df0bc202fa901c2af0c11480616f832f064943e68db91990b0643e28ffc1df053e08728fec51b092e1442333c6450ccd2be6240848515f1) (ReplayFast.packedGroup 6 0x4bc4121810b001a19f431b862f0d0a08bc3078597263631d45e5814b19814c6e585932f01762dea4dbc2e924ba0c9a4d6c7f10e451a161828b3f02160034121867d0c6e18bc30785970d0a33b467c931d0bfe15d413c8cdb0d1b4c6c4d646858c6e189c33e8569046e4cf4342931d04f21a342ff85dd1a8e09644d6468d811e26dc12c825f1a722fdc6a3858301e6013c5b080ad0ab2112469a468583a2019c14493351b9e1a3410885ff0dda1a1438282b501da330299ec06b1616373c34685ff0aea26dc5b092bb0ab203cc0278da7080a01f2346c25704b24a6c69d4305967e4bc4182868d18ea317c98ec08f26791a361828b3f0216003412186370c5e1a340478b0b0b3e4c7467f933d8542095401b84352677035c1a3531d96164c741508d390b064cde09d8a44a63b2c2c047834701ae06ec21a803704aa4c4669c8b738992350a346cd3b1a260234150825104aa095c0198cc1254a03b40cf8c99068e020c0dd92c308da372a182cb3f060a35dc00683050486042c683862f0c6e2c2c2cf82891aea160c98e9322860b021459f92f102160034121867d0c6e18bc307859716e64cf499d868d033e373c0768305161611ac6e05267961636e25b9cd131a462c2c2ff8d110ae62dca59fc10b001a090c99b8b3f0b82499c076868ca4cf090c59f85c126824b5499b8467010e042c0068305033e1a3633e86370c5e183c2cb933b199d0c160338289258602fc12c86c10d1a1bc497992930b0215d4182833f06320c4c4f58b830c960ba49338668967f4d0496a933700ce090c233808702160a2459f929b262232ac0cf80bf0d821a34378814b176a08bc6a38cdb0aea07441085343828e2ed2988d29b01e234fa59fd34125aa4cdc033824308ce021c08582890cfa095c59f8279045e351c5da85ff01d24a3c0cf8caa967f4aec044825726824cdc1218467010e042c006867d0c6e18bc150825500664a949a192c301da321c3078597199e17fc2ba8b3f26222dcc20e80a716114d0e0cf81a5190d4d0699b824308ce021c978810b001a4d0462f808d0542094412a82570066315495280ed18a2067496153418b824cf299fc6f925af4b5c15a533d8cfa18dc317860f0b2e320499dc5ff0aea2dca99cc25917dd4cde0068d07001a32a4121800d02164bc499b8cff18ba01942338087051203b40cf8d230bfe4a3c12c8cd7045e052c5d8533798ba0194233808705120234150825104aa095c01992a51916069465480ed251e17fc69153359a26160c6da53338fc21aca947d28f05694cc668885731a454cbe2c185751b814cb66458c990b062c2c64b532b81e2345a90ac6230cf648543e552ad8c464ab43cb5329a46e1572993c5dd16894c9602c80a8a647021403381d925e6091c37793218fc21be2969d2d30de14c7e03392f2a63b2a2c1208b76a6374b9c5b953198d7a1f7c358531780b602b298ac0e304be0ad2989c089009e02a2988cb3f1512059c4ac530f809e01440cb474d807a1a4c03a82110d4a005c342874d07894c36233846b1b691d563aa8697817e1a5c36346938dda1bcc34286930d4a1d4c968530b8d8202fa984d2cb05124b346468d391a7e2ed42358601167e2a240b49307817e1af436086850d1a1a943a892d1a5a201d2982c0bf078a1b04981c7d10ea14c060db8346a5ff09ac12852fd8de61e2c3a952fb80ce01a468852f9810a0a2497c84610c022dcc59f8a8904820ad438286850d7a1bb405f92f302d2322a97ccd171b724bcc23586f30d261d4c1e283632566372297bc21125eb073c12a52f383b20842978c1b725df01b40a152eb81ce32ba973c2411511042e0858caf01de357a972c4c91aad042e972808904864b8c0068d030526019c08580d5033606cc6478083017e1b0434686f11ad215d410881cf03b20954695410ba5ca02240068d0304864bac08592e6a5db160c1e252eb810602146478d2b24ea0a84974c03304a94b9e971829300ce02fc360868d0de20d1c1508d2b03b24ba2085c08902154b9612192e3001a340c149806725762fec94d80811a564b9497592e7017e0d1c065810b995e06740cf8c8f0216318a975c1d90526019c360868d0de24ba610885751ad14b969728bfaa5cf02040cd80bf25cb038465752e388ce11ac970cd5b1616355a96fc0db005a04fa93dc5c106c61434215400d854a0034367c19b068d02ee30085ff1bb10036121927b001a4b5495d929b054a0884114833f068e0d240dd81b701764b7c3678beb17ca052c5cc52df995e2ee40a58c628d9f021412d80e3001502ee05d846708da11ac36792dd961636f293dc00d25764a6c152824324f60d1a96dcc971616326296cc6b325af1f84383400d801a088496ac35b067d4b4e3e886c08e1b1a4c38652d180120f12005c28905664a44382800b00ca01a43428c5f18e61bdc5858247259f170463a52cd8106021464652cb81e203a45e7400d854a00341a352c999c60964696400d836e003462c8ca50296338c1148baca54f02240bf81810152015c611400d836e00346578c6302962ee41148d4c801b090c1528089258a003493d81d3051e02140db81bb033601bc31b862f04b24a1c19f821d06920acc2ca870516161a1437b82470b8231d403286cea50f03b40788cc6a4f706cc0db81bb033634ac6468c5f1a8632ac144808300ca)) (q (ReplayFast.packedGroup 6 0x315463580e705224ed41ac93a9069622749dbd29518aa06cc635834b036a31f49d7819b2522095c9b48c5f0482297a9dad295036a31f49d781b318d60a4462a80e70336035c06a80c900c64ecc05f86bd0fbe1ac49da8be5007a4d9460c810502f605fc04c8437086231d421d8c78a76b4a5462a935702a230629d9c0850102317c9d8d39b17c94ebe232846918ea2c2c63953ad83660c1c9b953ab88ca02fa9d4cd51060e318a9d3c29b26d94e9666f8d2b011a4ada9d1c29d0bf14e7e9cf8ca0a71b07749c653a180da06e409f539f864235229cec4351ab51d263e88748a68f040c9a3539b811209a41285399a63202fa9cbc6bf017d1a2619080bf0d1205b2911c0bf2446121a9cac0bf091a488e91186bca7270a7430653919a560c846a8538f811a0a7a9c6c08d04ce094a9b2c14726c94e2e190816ca7131aa435a5387864209129c2c4970a36144a9c1c08504894e0693a810503314df636280bf26f3117c232846924ce3302392c7e70e494d960a88c54a64b1dac39a86baa5af022407a827126491cee3ea873a8d2f1a5c3b5429f83be0a7c12a52d58f161a42962c6690fcb19ec3e987e70fc92c0600f804f033205ea55bc7bb0d851a7e34f8774936f192c4db47838fce1e0a3eac7d70fa926be36280be904b324c94a8c6a8edf1f9c3b7473785b20baa0bccb010e6e26bc4128ab7252a4b546a88c6b00ca32dc076819f02f2035406b81b51b2e4b5c6988255258a00dc6848435050a36440438465251e17ec2fa936aa5af03b4042828325ae36842fa85f90bf615c4947932308d234242c88d8ea5af11b49b24179a52a4b546358cb7033e01946a8882502fa05e40198035020a06649bc8d3125ae4df46d0936508b2119c9bfc4351b214d96141808501da4d929becc6b26ee4dee23c84771b2e13246c753778cfa4d3296bcd511a620a0c04280ed104a036421a8d9126ee0a9c684932303b215c412385ef0df217ec96b53779aa234c4141808501da4ddc6d05379a52a31ac0cf80ed00ca4da412a80a701b20a0415184311b423644043937788ce4d969b2928ea6d736849b2c6011b254c0612a8d30a5ab26041ac89b293030d244c08a8ea43b18045464ab7935e1cdc1ac8ab6904b19f4046808904f6209255bca8f135e26046494ab380ce4a4c10792f5191926ce4c08a5a935f0cfc39b8b010216323c4d7800b0692322c142806726b60d1c06b819b0376321c9a58c9d01da2c2c64c808708ca4a424d7c6cf257602249ad867d258a4b5411082788e6f2c0439b810b16024c0439bca8f0e6e26cc4c0ca4f065e2ae239bd36b055a2e3c6cd921d0c6e189c115867d0ad226bc112862f13022abc16282b9156e16849b28ab28e470d3439b8722935f0b0418c82cd135e268c2d689b0a6d74dac4d9c2c113654dae55c8a8f1ade0cbc52753658b2e166c23b85f4a6033244643935b04624c049b24b0196022a3a9b2d36b18a14d8616c82e98c960ba2580cb0126c24d929b7cd6f0442089467282591aa14d86085825726d234c494a8c6b1ade4dbc12c825d1aa22ff4118936117814dd69338d90a6e7052c65b53719b22119c6d0536981164da29b7cd6f0116095c672822f04562f046a8936f17fa096c69881dd04a54dbe94a8c6b26c34d5c9b0536d83660d1a9b2cb0104ae324c94d935b068e32340db8c51190e32449b2936b82962e929b4c25304a200cc06a927499f318045c04b01865a189c31d86370cfa293c1978ab926ce2c044f5835706322e0c1ac82cd170215a45b581ed0b5a33e29b3c35704560d629b2c231045e323c12c8c88838303bc05f81c1090d4d7e9af8cb6a6c705f40829361828e30ca9afd29526bb052c635529583624a529abc08b020a063c0bd410ba6b606cc9ab810b06854d6e15493598536002a085c1b302160aec1a3410b83664d54085535783660ab4005935585520d1a9a9c14b26a3051c60f534f991a170464c521fa43e2e929a6c6150be91b3e36792d4a69718dc31793498b3617e296ac2ad25a94d161b180188d9f4a6c15686cf00160aa4980834701ae066c0d981bb0bf217d496685fb268a08a42c892cb2696317c5d08c5518fa0a0c0319349251d4d2e9658065269632ac6658cbf050611a4947534b80ca4d2c141928f2692052c5ea534b82962ed29a4c46908ca2f1c9a18db4a68b18dc3178c5d19fe32a468f859b00ca0a0c0768b0b251e119468952c388d21194342528781e64c4a941c0c301924a0a60dd28718362f840c08be69837061c0c18c1aa50f307c643818517d51b3e367934525364a1c9614c239846051462c52c385520a1410680670c6e18bc1a380d7037617e42fa85fb0366166c96683bd25864a3c99e84651a854d1e03681b702794b0e154828500ce4b0c22c85f90bea15c42fd924325e51b3e9a282a90d9d4d16156800a936f0b644db5339833632ac0ce819f191a4a5462f46f78fbe1bda66dccdb26722fda9a1cb0b2683052c639533d9a762c2c69c532b8fa21bc298ecc5f268630a266dc25f04b6336a354c7d10d512cfe2e08d129513119c23586859a262c2c688400b80160cfa182c4c90a52347a005c685001a2cfc689824302164bc498e8cff010a2c2c688846b0c5e18dc2cf932b18ba0c1433e83491952067c005860f1a4609042ff857315111a1634292d4a63703c405f4685967e) (q (ReplayFast.packedGroup 6 0x10dc58586bd0fbe1d8c9da832115162a0429892670b06345a9dacd931b1e14c41f38486a763066c9d793b51b214ebe1908a7d06762a3c286850b0b7e344c5c9830986124bd618092148d731ae465b52418b8229e2506c0e727d91ae666083210b82143453c43398bc20ce4429819b01aa03240318c5118ba31f404186b9275e490462f8255006e2834642829325ea4a7407480df2762318a97ac0d7019e15c42c183d718e5283619c885318a2178463e80c901ae03549208c5f18ba09449d786b90106066c03185f90bea15c4506929d050a0b14631529da53a0842920c3390bc231f49d78c5d0d72214c62880830336035c06a806305164bd464285f90ae20844379878b0d8a490297ac33918ba0a2c2f08c7d275e214c62892f518ea4ed628693438b822d1297ac85318a2020c0cd80d70192018c585843518e60d741b6858318de0f841e287510fa21b04920c0bf141b039c62a45e5990a18dc317824b150e1be42cf87e116161afc63a8467017d178619c81b918ba1ae44298c51010606ec635829118aa039c317819b01ae035403186370bc226049f185e5190a17e42b882110b3631e43798b0b0f1631d4362845b017d179635c885318a2020c14880e70336018c2f286f30f161b1405f842108d64d0c63a45e5852208442ba8c808bc30ce40dc8c5d0d72214c6288083037631ac1488c5501ce066c06b80d500c6178410885710bca17e46318c850b0631cc5858c7508ce02fc35e86bf0fbe1f8435886f925ea317c19085c10495179635c885318a2020c62a80e718d6066c03182ad06b226cc9208c850bca4fba35cc0d50192073c0ec825518bd17860318339037206ec635885318a2317462a80e7141a020c148819b01ae035437986ed0f161f7c36287050d724ea41ac82b7136617ec2f085f519091ae60dc833910a6314462e81bb18d60a440cd86f30f161bc43e8872f0d724bd462f8321066d4bd642981b918a2020c62a80e701aa0324128939b04ae4f5c5f24a0d81060a440cd80d701aa032497a86f30de21e2c3e886c50e5e02fc19a832118be095401b843518ea116c63c433983360354031814b27964fac9e18291060e0ce49da80df141a4f245f586f127361f44655872f27c14ed60cd830705220ce40318a0d27921bcc378878b0fa21ab4397833506424ed40208cc700ea0ff466753bb88ce11ac9dd4a0d860e0ce41968359154a4f945064ab38642281219cc29110a6066c06a80c915661bc43e8872f06714f0e9e19372a7df0a4c03180e9017e1af436087df0fa21c1437882b70422177455c5241850a035c06a85f90bea15c42fd821124820ada9e1c0d502964fac9e580d7067e4f0c142828b052632bc6558cd325360b1c2fa53c381ae0354064806319660d4c65780e927de334c2fc85f50ae217ec15b87090fa21bc410892f327854fce12a8caaa7df176c00553eb8296214c9f593f127de321a9f8c1bb196d4fbe06a813902964fac66583492796035c064833f27e24fcc142828b05264fbc9d453f3a6020404041819b01ae035406780631b2603ac22f80bf0d7a1afc36087df0fc21f4435286870da21d6437882110ae217e46d085831b1e2c2c6c8850d02de05fc9f9835d00124fd61e883d900e94fce06180c900c60064212803b007a10dc0558bfc8f9b1f9c3e68622a7e313246c78b0b1b22143451a53ef9a62368412882c50be94fb60758cc6a7d74f2c0a58853060e28d44c08c8727cb0c1c14893e4a7d3076419093e784ae09129f2c08327ce32fc663819b00c603ac22e93e4a7cf020c0cd8063161633042108cc701d64f9605f86c10fa21bc49e453e3946a0cbc53e522f80ba48ba9f0c32106694f7e3548708a603035406481cf03b24c029eec36b079d4f6e295851ea7af00f49eb53d98ae217e29ebc183012d4f566a4938d19f94f4e2fc8d6ca767021404393b2a7a30a341418d50a5a32fac9ab8c1e90a74b440da8853278d4f3e06b80d508c6119c6de8de5279b16442fc53ad8b82372a429d2d110a64eb49e5c14b19514efe14a8d48a77b0d2c15b53b389924cf29d6d3ad25a2052c6608b0b099232fa9d6d38f25a205840bc93ad0b82052c65553ada5a2035c06a93ad0bf213242c8814b197d4eb60a58cd2a5a3214c0b08179036a06cc94a819b00c6317462a8c6b18fa4e3c07393af18be021414680bf0d7a1b043ef87d10d4a1d449d68c750b824b4464253ad81ae035406780c900c62c2c21a8c73006e0d741b6821d18de15c49bec3e107894b4606b80d500c617e42c8857118e632041f692d0a6cb14c42464853836a06cc94a819b01aa018c9d6936518aa31ac63e80e705224ebc42993b3017e1b043e886f125eb03540649293041e4bd462f4853a52a06cc9b28c6b0522315407393ad02c205e4031835918c60d2c42993b6a6cb01cc9df936501ce4b2c6575365a75a06d494a819b00c64ef414893650296307c665935717d602049e486f30f164df29e4c0d501924a4c10793c3a5ea32aa9dfd3c3277d4f1e0a58ccaa78b4bd46a153c381ce037c5f5935726a14f062369280a77f4ef414893ad02c205e40cd80d701aa018c0a5886f277e0b142fa8a5319a617742f092d3a5a6084a9dfca0526d225c41208caaa77b06cc9b953bb99822c2c65f53b98f761cc29daccab271a32929d6d3ad02c205e40d9929500c6) (ReplayFast.packedGroup 6 0x4dae9b5937f196d4e762648c6aa6ff0c2c9448cb2a6d74dac28c81bb26b94dae185936b1b2e4df69448d82a6d70fb406b80d50bea17ec2fc857100c64df40db84c926d54df606b80c91b2614c424687670fa21d441e2835d06c64dfa9b5c30b10a606f4972d28918d10c2e19c80d701aa0c2c9b58d51036e06ec0068c631aca4f34972536b8616035c06a867d26d64b8c9a68d6ca6d70ce49c7830b1a56214c647832101ae03549b58d571616356c9e68d6d26eb1704547536f851a0c8400a801702e6108c125536b90a60ce49c792cd061634ac146819b00c602fc36087d10ea2035c0648d6907da4dac1e2835d06c64e729b5c0d701aa15c42b993d28617035c06a867d269a0c2a640cde309923202983c3ed0bbf018c983430b90a60ce42ef800d271e32dc655830b190d132e06b80c900c6372c58584351b7a0d741b6937c86170c842ef8339271e19f46598221194a09e412c897886070c2c18192148987040428685bd02e60c7c26584c324294afe5858dca932f0ce49c78d3110a64b3406b80c900c601040e98019048e0d742e0937e8bbf0ce406b80d5258617d4006936f0bbe0d2c9b545dfa5860ce406b80d50bea00341ac936f132e4e3c9408853259a066c03192bf10a60ce49c792cd0336018c94885df1571265e06b80d50bea4dac15789b3055e297c06b80d50bea214c19c938f273e09044cb536f8672035c06a92c30bea00341ac937526de2af2a00c1b90bc14dbe9c7834b26de34c29bac339271e035c06a92c30bea00349408359157a0d2c6d0940108c2119c2359374a803214c19c938f259a066c031928ea61b4c346e284631ba14ffe6cb81b918d54ff612c8d30a7f71af405f5379800e01d29aecd9703724d724b9c34b064225ca961c67d0c294a069e882871a6117860a58c5e86734de465480e710a6322c04183390336018c2f08d1f258602fc35e87df0ec6035c06a92810bea17ec6918d17278b14c41fe848ca6f30ce406b80d5250217e42b885e110a6018c9bc8c9d1996020c07393c527f3035c06a85f90c6e18bc2cd8dd51616116c6e553c5833602fc36087d10de20354064929d25e64f129bcc33901ae035494085f90ae2214c0cd80c900c64de464380e725b64fd412a8037039e10d494e808719314fd69668c8d27db076494e52db88ca11a496d53798672035c06a92810bf215c40cd806301064fd49f993ed26f24a729f9c0d50192073c0ec93f2a7eb020c19c80d701aa4a042fc85710336032403186370c5e039c2cd83bd16164fd40e7801303b2095499e84650a1a02fc35f86c30fc21eec368878902de4fde0e2851ca7eb4a7422f93eb88ca3722946c0bf06964a3415b53e587ce12329e5c32114e94ec623284691b222c2c6c7433981ae035494085f5067206dc06493b105220a141458d31260235429d8c0d701aa4a042fa8339036e0324684828d050e33fc6819301858a0942940c339036e4a04976d2ed05260a5468452ed9a4e0a446d05281941a0ce40db85e110a6066c06a80c900c64bb46938ca119a636846f29281010602fc35e87df0d4a1b949808d4904aa09440e781dd04ae33f4020929d00ea07c42d28de8a603214c65080830336018c94080bf0d7e1f8437c86d101ae030c064832103b2091412b928502e214346e88b0b086210d46e2843706da36cc1f0875b1bb94bb65068339036e178442992ed1a3e365c64e93011a860c849d8846708d64b7696e8dcaa7634c046a181d910a63274041819b01ae032403180bf0d7e1b043f087d10df21d4412585c11b962c2c21a8dbd06ba0db42c1937da6fa36ba980c853193a020c0cd80d701aa033c064806304aa00dc0e781dd086a33d46e5804108ce4a7405f85710b061af46de87df27ad4bb65068339036e066c031846d27960d6497693e5010602fc36087d10ea24ec49808ca91a12344c9f78d02a6034fac0db835901aa03240e781d1260209549d28cab1a764fbe1a5850d15494fae236819b00c6020c0db8359253a160c9fa93eb27de330428693e2a7eb15c406b80d5019e03246c78d3104aa00dc1eb53eba7de0d2c9f593e2a7df020c2368aa527de4fae2868d5aa7cb0ce40db835908da214c0cd80d50192322c6498c87191e32341a58255113a073c9f752ed867206dc9e5835908da214c0cd808525da322c6498c87191e07641a593eea79711b450688530336035c0648063279605e464593e5259a32349a780bf0b822c2c21a86c1265a325c1ae836d0fa232543a8937ca7cb214c0cd80d701aa033c064806304aa4e6c01b81cf17ce020401e80bf253a1af42b885830fbe325c9ebc6a527e94f2e19c80d5019e032497693cb195609540198140a79711b4506819b00c6020c05f86c10fa21d4497693b10d861eec3c486bd0fbe1ac406a80c92796143469d82512736095c9eb8c06a797066c28e85311a7e214c06a939b032a07144a644c1898e130490a53b181ae03540648063082a10d401b835d06da095469a8cff276a4cf2976c46d141a066c0318083017e1b0c3dd8731067206dc31b862f27622c2c2cf92eca787160c97953b58b064df2976c0c901ae0ce40db846d0336018c04180bf0d861eec39893b1086a0d7458586c10fa21d449da8ca9198e32fc1f392eca76b178419c853d0192035c0db846d0336018c04180bf0d861eec39893b10862)))) (q (q (ReplayFast.packedGroup 6 0x4aa60b3817f03720c2c4298339271e4b340c08183029630645f292d7284149ee0bf8cbf0302060c61d8c0525ae4a0c9f38cea8bc30ce49c785e11955300609c833901ae03549e68c00866f0cdc93d93c718f949ee19b850d18de2c2c6608dc1829631d2637c13918034d0465f41bd86160ce442981bd251204e406b80d5279a35d219bc339027230dc9c7816310a64b340cd8063036e132c190828d017e300435e86bf0fbe1f843b186d10df2265c0b68005002609141258257066e36f46f28b0b27590cde4298339271e4b340cd8063017e1b143c587bd0d861eec39886bd0fbe1a9409c830b0186035431386370cfa143493f833706920b4c10f94170bf601d42b485e90b4a2a1261bc0d701aa30dc9e08dbd279e4afa61bd3cd1b7a117c6dc4c0182fe0ce49c7813902c606dc265828d0642214c966819b00c602fc35e86bf0d861f7c3f087bb0ec61be43988997180236f46f28ccb161606040c18dcb188a303c2e0928304ae0922600c4cb051a0c84286927f066e070c65f8b0b0d71265e09c833901ae03542fa93cd0bf636f465f8dc1278a36e2265cd8f1b2e2c2c2868d9082c74cf42868d428273214c19c938f259a066c03184cb255204e46508c8d186e0a3c05f41398272265c53e413982c604e460092a90996214c19c938f259a066c031899724f602fca028c6ea4f704e4600830b10a60ce49c792cd03361afc3f086d102de04049728c6a932f04e460092a90996214c19c938f259a066c0318997017e49eca02c1bb27ff34c41478da0a4f70ce49c7885318df06f4a0e8242932f30044cb851903764d749f8499782720c2c42981bd251232cc0a5813901ae032463e850d18ea10d4a02836d18dd04e660092a90996214c19c938f259a066c0318139036e4ffc6988da1051e02fc35f87e10eb2265c93d8d90932f214c19c938f259a4aa40cd80631802132c6d08d31051e02fc06b80c9086a50141b68d8c82c7058c4cb81bb283550761478b72a837265c0db830b251231a42648d82932f05fc60092a909960c2c4298339271e4b340cd80631a62368465b828f0302060c05f8c3317fa1afc96b92830fc2339412b86870df2265a600d2a90996214c19c938f259a066c03193bf017e300461b541994fa0c845b9541581ae030c064867d015202bc011805b086a113a9a8c0bf19771af43ef86a500e930de265885301ae0324a068435280a0db464a4c0190a60ce49c792cd2552066c03184cb277e02fc36187bb0f12300469f8cab186e50046a185310a393006600885306724e3c96692a90336018c26593bf017e1afc3f086f90da20c2c190816d0026091412b9418986f214c19c938f259a4aa40cd806309964efc05f86bd0fbe1d8c06b80c91a7e32ac1f394011a8614342988d3b090e306e21b84309803214c19c938f259a4aa40cd806309964efc05f86bf0fc21be436880c3019205fc65d8c0118364a9c190941502e6004c07f8245186e095c02d80a8a54f32ac0c08c28980332ec0bf885306724e3c96692a90336018c26593bf017e1afc3f086f90da20c2c06180c926a20c84a0d8173283a004c600824504ae02a495383e718154d460bf885306724e3c96692a90336018c26593bf017e1af43ef87630186032469f8cab07ce060c5fb8057015610dc0e28486997732ec29e81b9284a509c9a88c54a84f06040a58c18a84b32ec29e81b90a560ce49c78853259a132c9df92a90336018c05f86bf0fc21be40b3830b283650740bf86bd0fbe1d8c06180c9180250840a58cc717d60f9c0559423886e121a65dc51f1975508662f8be518b24a0c9f3c1d327cd50760c18cab194a074c12e824499770c2c4298167283605fc19681bd197606040c1941d18823114a0fc5311501507618583390c4e18ec0818c01025e089417c4c0186724e3c26593bf2552214c966819b00be015ca0a8c0099770ce49c784cb277e0cb49548853259a066c06b80c919a632ac66594150d7232ec1b68434a837087c19c44c7898e4852a0cd2a707da505e1128d86a54f214c19c938f259a4aa40cd806309964efc05f86bf0fc21b4435e87df0d4a0c2c061821f00ea001401e804102da32949538beea82b018ca03541380c600ec03a541189923212a07c4c918e9503619c938f10a6502e0bc934f194150262e0842aa8030ce49c79400929b14344a64b7396e6317a9dfc28d277d501e05f94058d7a1f7c35280632807010c1f08074a6d704c460d52a9899611ac2348de503724aa466944cb899611a422e8dd50372331c0a58c788997035c06a85f50bf617e42b8833910a64e3c966819b0192018c9b584cb1a8e376414683e7017e500c36084890fa210dc3a88431078a0d8c6e744cba6d6035c06a85f90ae2214c19c938f0192018c1f684cb280a0f141ae8363086a3302a02d2cd03361d443e886c1017e0a3465544cb80c6032406b819b06724e3c42992cd01aa17e42b8936b07da500c2fa85fb280e5014246852b09961d443e886c1017e0a3428f8d428997018c1e283630a3e132aa02c3ed26d6035c06a85f90ae2214c19c938f259a066ca02540780c6032406b819b06724e3c42992cd01aa17e42b8936b07da500c2fa85fb26ca501669f828d0bbd500e3b3876b0fa21cd43a886c7078a02fc1ae8363051a4f4e21a8d3aa6ff14c49ca536ba6d6366c0db81bb1901) (ReplayFast.packedGroup 6 0x1afc36087e10fa21b4437c87510de24dbc9e38dbd279a4bcc68f53c780c64dce1f383c4a68b17d409c867d011a094412a802901b60b2430a4dab815e372c6ea8dab24fa365a98bc3531b0549f609c83469b5702bc23b8dbd07ce0d8c06380cd08b603ac012808300c6069c43e8d43051a02fc35e86bf0d821f7c3f087d10ec61be43a883c50ae217c42fd8489086e107421c843b049236bc607899784ae4c5a43ec063053e095468f81dd05220ce467a416b81d211a42bb9306815f02bc154828101b2032c286816b099636446c98431086e30020b5c0af054e0a7414080d90196142c28681a9004a020c031816b10fa2c2c2188435086e0db44cb85710bde17ec93e8d5f1b7236ac0748469280d49f60d4808300c603ac22f8c01017e369435e83f30fbe49ee3b18488932f06a404189971abe36e46d580e908d2301e1f085de932f06a4041806301d6117c60093ed1a2121f60318b931b92344c075845f03b202fc94e86bf0d821f843e886f90de2092c1078549061105ae05782a301a214340d48996815f04e433e8c07015e023c0b540af980e17d401280af0a1a04e46c88dc906864b0c93d853d198214c443e527ba4fa0afa603c0af0a1a04e4239875a815f04e433e80af011e11cc0b5c431086a00ac9b940af82d60a349a2850d03520094041806326ba372408080eb08be02fc35e86bf0d821f7c3f087d10d4a1d8c36886f90de205b405785f50bf217ec2b893c51b6a4f34689830703b20852057cdc901d6033406384771b6a0f9c60380af048905ae28681a9010605ac93d808f08e600ac21a497384b625ca9a2c06d004a04e433e927b051a4d140478473086210d49b9c0db06da4dcc22b53458a1a06a404180631b9203ac22f80bf0d7a1b043ef87d10ec61bc49a285f50bf217ec2b893c51b6a4f349798d12a78b117c07583e726f3146c2465345810614346e480eb0352018c22f80bf0d7e1f8437c86d10d7a1f7c352806d0272033406384771b6a0f9c6038245015e05b407d813e980f018c9bc40af82fe19f412b8c07015202bc02d844e980f19f42298c07012a29b293dc50d0352020c0b59285132f265c99e416b9b9234ec22f808d053e095442981cf24f500960b4816b004a4f1415493451b2d4f1609c934518df0d1c6cb475b868e3642012c025010631bc0478473086210dc9e282810552364c3ad84caa78b19f4637808f08e610c421a836d08ae00ac09c80db26e703d49bb4c6f804a143409c93551b210096286832118de00a4012802b01a2034c12a93d2a68b020c1908d43011a0a7c151928504aa347c6e581cf03ba0a4467a80411baa018c075845b253a02fc2b886bf0bf21f8423b8687268a36f2637c50d02d2020c1908c6f02c6023414f82a304aa073c93d9285811a0a8c12a803708e610d293dc0631b6a3724689847701d6117c1488dc18bf232ee2b8929c98df0c840b4899788d2143404181390cfa214c0478473086210d421b803706da115c4cb8c011a7e0a8c12a4c0181061d6e07583e70eb5265e140828701b6095407a8d2a90a7018c6608d3b1b92039c046829f054609541f38d1303ba0a446768339817e010465d4337a71e34fa185d4111bc906f62648dd48273283419c885301ae035409c81bd192e2c2c9e6940c837b0cdc09c885306724e3c966819b01ae035403181bd037606e46008997061631bc5858dc124f61b443f086bf250a02fa93dc16f02e204041908c6a8617265c0de81bb066e04e49e2830b24f62c2c942d3ad26e149ee6e2930d08c2499a185d3c5132e035406b8339027206f40dd8c0103720cdc1858853271e4b340cd80c300c602fc35f87e10da21be43ac928524f62c2c9e3810102e60c849b953c798d631d49b79408a4f7363c190927aa78b37040de499781aa035c19c81bd279a31ba0dec339271e265c0de80d501ae04e46008243051e0c2c61bd2891a59265e0de8339061604e461b833710a64e3c966819b00c602fc4cb9289036e32cc0a58c68932f1b0c3dd87890d7e1f843ac86f90da24b340cd899702e205bc00a93c50642363c6d08b0b281236429e2c6c30f761e246558d430a3a14c469f49978336030c064817f132e4a149d68d8f196e2c2c0c081831b2230cc5fe85c100ae10a421b80aaa75b0c8453e528599a63684942832104ae05cc0098244932f32ac9fb8d42837b0ce409c8c3710a64e3c966819b01ae03540318997037a1dac0db873518021b1e36380bea7170c849ba535d98fa143463a45e19bca143493f433782720ce406b80d5066e06ec0dc8c010bc231bc58593cd26ba052c9d6535d990a119c63a4c6f837231ba600cc01051a0a3c6c793cd1b4130069c78d311a724f349df45e18bc20cdc0dc81bb0272214c19c938f259a066c06b80d500c602fc35f87e10da21be46008b0b279a37049ae816d0026040412592cf19094d7619b8dc103761464190935d196d370619c938f280232aa600cc731a72363c080938a8bc30cdc0dc85e1180237049d6d3bb19a5370609c93ad08c2119c9338dc0a75b49fc9a0c45b1bb94b963e8868a8bc30cdc0dc81bb06724e3c60085e125534efc9ff45e1866e06e4600816702fe04e4185885306724e3c966819b0186032403180bf0d7e1f8436886f90eb2178493d8b0b2552334c9f88cc126de17042138249086e025412b80af17d5)) (q (ReplayFast.packedGroup 6 0x2ec600828f00c602fc36087d10ea21af43ef87630a1636845858a8f197e4b061f38c070bba4de2603c3e7011e4ed2285c08303520a3c28581670646301c6d0cd93251235f2603c29900c602fc35e87df0dbe2c2c09c92c100c602fc35e87df0ec60f9c603857f0af24de45c7c6270c5e177457592150c8a19245c78b8316564a2427c8674817706a404183211b420a649758da105320a349e08063017e4ebc35e86c10fbe1f443b18751017536865858da101d637749a280eb161636e42b98dd8a68b18dc31793449b430a346d040bba78619f43088d5f01762a4a9e1ca8f1616023c9e0867d0c222a4c2ee86011aae0f9c9dad3c706ba146ca118432a75f19f46b68ddd0c222a4c9acc6031bd136869e08063017e1b143c587bd161619f46d08a8f26b217743068a92a6b317a42fd93ae9b434f0403180bf0d7a1f7c352806f161637146ee83e7180e15c410e81db19fa010403a4c0787ce177a1b3c31f015e00941b38c071b4203a40758d930536357a6d0c025015e0c7c1b38c07011e036421a836d06ba0a049e081a90106018c05f86c10fa21d449ac80251802018c2658d09276a3632603cb0b047e0cb419082ab0c5e18dc2cf8c0715162a3c2ee82bd1525301e31786370b3e301c6934367941a0c7c0128da1015e2c2c1b394072782020c0d48c01051e018c05f86c10fa21bc49e1800b1a11501e0058d8e86cf00949e0808303520c7c6d08c01051e018c05f86bd0fbe1d8c31780af161618dc2cf940706ce2a2c54785dd281a32fe65f853d283d50361f3858327cf4d946544367810606a41478063017e142c0b3832306ce4f9a6bacd8f06860d4c6ba43678d7a1f7c36f813906ce4b069608531197d4f9e09c8d0927ce0d0a1b3c6c10fa21d4409c858306ce0d1c5c7540782720d1c6c952c19b1e0d0c1a481cd197d368601280af063e0c849608da0a80b0db407a8456a5832a3c3178b0b0c6e167c54585dd152619f43064da19a4e18bc58586370b3e2c2c603cdc51516131e2bb8de8863f04e418f84c7271e4b0469844c7804a0c7c60080af011e4f040d48083098e368406c828105420a5c21a84cb1a1235441b6858301d2301c6c64da1898e009418f8c01015e04e495a8da125da0a2414983431a064f9e1a98d069b43023c12a8037086610dc12882570c5e2c2c31b859f278206a40418063017e1af43ef86b128024f9c224939b280930061218da0898f0c7c698927d004a352467f829302c602bc04780d9086210dc263431f815e023c01293c10352020c031831f01b20a0421a836d18024e3c14c81631a6a34ac02183e101d24d42600c0af011e0c7c06c8435006e0a04600829704a6501c975c0e925d5501e012862f015e2c2c31b859f011e10d41b68431278206a40418063017e1af43ef86a52806501633e84570c22029c9fb8167151e2a2c2ee8a92a807018c6e294031b653006057808f063e036421884370502058c263cc011a7d0c7e0578025256a131c9c781630a164e3c6a4831f17172c2c33e860d275d0c7e9c78d3f2782020c0d48063277e02fc36087d10ea235245c5831f06ce4ffe2b98d46a56b03a406f80eb1a7e357c9cd8c0a898f009419692ed0c5e02bc58586370b3e023c9e081a90106018c33e80bf0d7a1f7c35892b5098e094412a8257006e10cc21b93ff02ce2a3c54585dd152618449cd93e7280300f404d53ff886e095c03180bf0d7a1f7c358862f0c6e167c33e809d27ce4e6c053861127ef258c4af93f18bba25729f3cc0b17e630141f393d78b06177a263c0252782020c0d4832d25da018c05f86c10fa21d4431780af161618dc2cf850b02c62e2c67f858315160c7c69f8367a78e0d9c26352b5811e020c09c8d4904a2095412b803703ba10cc67e8437256a010404d8c14a7a715cc6e753af951e18dc3178a930bba4d162ca8a8a9b57374431b862f27a502be012850d0a164f040d4808300c6372407580af050202fc36187bb0e624ebc69d8dab26b636426d5c50d1b92374433e83211b560a649a24dab8a1a36ac6e853d38b3e4f3e99a8a8aa75f4f0404181a91b9203ac0318281017e1b143c587bd019637445c9867d05420a7c14b8d911a2618446ad8601152617a418f92258b0215ec90a40af8a1a372407580251ba24f040d48083027202bc6d78d3b0eb60c8491253458c22356c3008a92a44b372429e941f198136be031808d053e09546898029006e073c0ee829319da02fc02086bd253a1f7c2b893d7266902be2868dc901d6009409c847b077a02bc69d8daf068e132a6d7c50d1ba2372433e83210c1a2a4c2fe8dce9b5706a414793ae815f034c06680250a1a37449e081a9010604e4031829f04aa344c01981cf052602fc36087d10de2083c09e834726ba0c1c6c84025815e00940478b0b08e610c421a8dbd086e0d741b68daf00860f846d58dd48df71aa437d4dab8106018c075845d1b560a041548d97034e4d426d5c45d01d617d42fc85fb0ae2122491293c698df15dc6f1430981d2118c9834025815e372c2878b95004a020c0318dd501d6116c6378281054e0aa41518d1f1b2e350c0ec81a7017e1afc36087e10fa21be4378824b2526170c1844c6f815e375409c8dab268a350c9e781a718dd4f3e0578dcb02724f3c637537388b6018c1b19372a79f17e42b8845b01d6020c031828d017e) (q (ReplayFast.packedGroup 6 0x18c6ad933525f115fe36087d10ea21af43ef876307ce4dcc2c18d030a3e180496345798492009423885791b224a246bb45798af20924012847918024dd405d4579804a11c406c824902721d6c22c80830492009423c8c0101760a3c0318169017e1b043e887510d7a1f7c3b1832307ce143c9b985790afe147c2958b8f091902ee0128479049202ec97b938f001a34c297bc02508f219f405d861107ce0924600847108ea116406c80cd02c218dc317859f0d66094412b8bef02d22a2c2c18a931a052fbe536808300c62fbc6ad8c378c024a3a536c2890526340a359c06300e634ac67f8583261102ee12480bb271e30dc69840bb8492009423c8c0108e211d422c808300c618dc317859f0d664f3c53680bb0a1633fc14992f726721d5205dc0bb033a2faa536c67d012210ec2298a6c8d670924012845901b2020c09c816902ce4ffc35980bb0a1634c41a183531a5902ee124802508f23004238845917ee02ec5f953ff8492009423c8c0108e2116469d8d1301770a4c05d46b3807a10ec04c86b30fc21d9468653ed860e4f962e089fea7a711d46dc4249941a09229e6c06f0532036a5cacdc91bba17045ca53c39816142c69f53b59a92142c60a52f58c6e18bc97a53af87da37625cac3bd0c6e18bc5ca8d168493009409c92b3004a04e412484590a514e6e15393cc99d70d2c52d4b918c6e18bc14e85f924e6166a124cb91004a04e4124939b271633aa9cdc249004a04e49bed3490a514de60318cba9b83018c6e0534988ea11e46e2424997220a34124938b1b920f9c04181a700c602fc36087d10ea21af43ef86a5262e4f4c9e3531780c6002403a52c78a561232951d33527d90926012867d25464b1c1248dd108f24bfe153934ca58f2e441468083034e018c05f86c10fa21bc49638d1325e615dc6e752a397220a3404181a700c602fc35e87df0ec6009409c92ff053209246e884790bea14942fd8dc90a564f92124cb91051a020c0d38063017e1afc3f086f90d7a1f7c3b186a50642009409c92a307ce343421b841d0876504c44182490a52095c0638479015a305297fc3bd004a18dc31792c71ba211e497ac29d26914b1e5c8828d0106069c03180bf0d7e1f8437c86bd0fbe1d8c1908025254604e4686841d049614a40ec84791a4d4a8e09c852924f311e46ee4d0d87ce4f6c2434b91804a34345c8522588ba34fa686c13925652e460128139063e4bd49638295034e0094041813900c602fc36087d10ea22e449c78d3b1a1a4bfa68dc1390a5134369c78d3f27fe4dca5c8d2c7004a04e498b8d0d172233ae9398db4972300940d3808319d6143c5c84ceb827249cc6884b91852a018c05f81392546023409c825104aa095c0e781dd24e61b043e886f10d7a1f7c372829500c62e44675804103de084410782d72449343604682950106069c03180bf0d821f443788139077a2fbc68993350422084c0e7830704aa31d4068814297df020c03180bf02720d8c5f792a3011a1afc3f086870d7a1f7c37286a50106018c128825504ae008401981cf03ba335c020801903de01d407f82e707d60f846138d1b24f234325f7c08d00c604e42c1852901b209540b2c1cf253902ee046808300c602fc0128139052e4e34285825104aa095c0e780bb24e636d435f87e10d0e1af43ef86b10106018c6758c050082059205dc08300c602fc35f87e10d0e1af43ef86b117de01049a28d1317e60d8c05d534580c64ad25f7c6bf0fc21a1c35e87df0d62020c0318ced17de0d8c01e80bb8176025a98bc2950106069c03180bf0d821f443a881391a7633fc97b92ffa4e634e297bc58326e634fa963c025063e04e496392f5a4e64c32963cd49011a0a7c19692ed034e020c09c8063017e1af43ef86a519fa49cc6e24cfd99fa0f9c6ee4cfd811a04e40318075007a01042948c1519fa036497f52c18d821f443788d49011a0a7c693832d25da04e403193d5052e074412a820f005200cc1838da1827a32122efc2870522340a2bdc67d05464d3220dc0631a2234e404682a325ed0c7e09c80af88f214a2012c025015e0c7c5858dbd083636842ef8d970af60674665457b9bca15ec147846b0106018c0ec92b58b064a722efc3210bbd2a4e33e86010c222a4a2efcb8b1bc9106e01280af1bca0c7c5858dbd08d6023c0418d43053e347c1498583256a106c6cb81a70bbd4ad60578d4301d24ad414b8d648bbf4b0458585df1b794b065858dbd07ce375218fc0af063e36860758dd4997f15cc5434b958b3e16062c18a868a170a5c9cd431f815e372c18f850b1b2d15ee68f937d0019142e01280af001604e414d93170685106e09c92c6863f00940578de5063e4e3c9c58d42863f00940578de508ce020c0d38063052a02fc35f87e10df2347c18f8d430b820c840ec824a863f02bc68f80251bca119c04181a700c60a5405f850f063e35941b3c3670bfe378a1b3c08d052a02fc36087d10de22e54947825704a6073c94e820f0b0215ec97a431f811a1afc3f086870d7a1f7c35880af0106018c14b939b04a209546078257039e00f40b2d401012e106c05dc165003102be506831f004a02bc1b380bb18020a3c9e081a90106018c05f86bd0d821b143ef87d10f161d8c3a887bd0a1600346a884cb1b26179e30092c10bcd142e01293c1010606a418f80af06ce) (ReplayFast.packedGroup 6 0x2fc0128cbb1bba4eb458583bd034e020c6ea894d267a0a5c6d7494d80e2009409c88d9129a036c14b8d3e929b058407a93c3198e06540c1894c9977009409c86370c5e167c93e8cf91975320609c92f5053a17d403882c91a2e34fc14881d91b810b9e0d383c3004a020c03180cd01b2320497680bf0d7a1f7c35886e514fa0c8469f93c3271a0954128803d19e2008401981cf04ae07bc04b82e7023205fc0978c40997700949d692c09903069c1e1808300c611cc23b8dc91a2e36e41b18291017e1b043e8875109864ebc1e244c38aee37621e1c3c30986116468d44c3898634241e181390a520094041847508f211c46c78c011b22160c1b193731b4a1d3c599c7e10eb1130e1e181390986116422e846108b62e4493f44c3878604e4261852894ef023414b80da90fb023c21844c3834e0f0c012808300c611d423c847125da02fc35e86bf0fbe1f843b18759098634446898d2706c62ccc68644c38106069c03180bf0d7e1f843ac86f90d7a1f7c358847108ea0364066802509860f9c9a48db510fa10a421285c100123202261c083034e018c05f86bf0fc21d6437c86bd0fbe1a9431784790c6e11d42cf847101a600942618db510fa214e98b84248987020c0d38063017e1afc3f086d1004a04e4261832102e629dc07d81010b063682261c083034e018c05f93d725810f0e012808300c60f0c2618c1310a6365c6848d8f035201c45858d911a6a4bb460080bf0d7a1afc3ef87e10d4a1d646d2835d002e4c5c1ec8cba9a6b04e414e85f50bf20b242b88d9b1a620ff414592c69827117c22d92dc90a7069c26183c3004a020c09c806318264bb405f86c30f761e2493e88531a3e14742988ca890a72c2c04181a700c602fc01288531a6a4eb436187bb0f121afc3f08759034e009404192f69a6b0f640388083034e018c1ae8017197732ec1e84853804a4a9c9d68b0b00e21b0c3dd87890d7e1f843ac81a7004a020c09c92c110a61474569852d1a6a0a5c6d782c9084a120c5a44d35a67a35042128403087234d293ec6370c5e37142cf8b4114fa2d1446b85dd06422d2469c82970591304e012813925ea0a742fa85f900e22c2c2fd8571059249f460993ad19fd304e0d38025010604e40318291017e1afc3f08759258e0ff46e78d47084a10ec1908c1310f603d406d52c780c602fc35e87df0d4a01d4003929ca4fb069c041806324fa347c69183fd19fe4b1c14680be8593023412882c901b54b1e35e87df0ec64f9a93ec017034e020c03182912539130e1e180250106018c06680d908b2130c6cb8d8f03522c2c23b8d9125da300405f86bd0d7e1f7c3f086b10eb23694004927d268634c293ec50b04a22ff412b843b01353696a0484251a6210ec2858bfc898711641e180250106018c0d38da525da02fc35f86c30fc21eec3ac878924fa2c2c96384c3275a4bde33e88530a3a11fc2128af7267a142c22948539b96350c212850b0876303a261c3c300c600946d284590106069c97680bf24fa04e435f87e10da22c2c26192c707b21b043e886f101a60d7400b83d30ae20842261c1a701062e2468f8d131a4e2d14261885318b94b1e012867d254e4b1c5a28ad307962d042ee860d16914b1e35f87e10eb21b440d38459018e0334012808324fe4b042128321086e10e421d81711b6630540bf805b01554a9e35e87df0d4a4c5a93ec0d9019a009431b862f1b8a167c53e8b4516820c842ee8d3926022d226d2c1a708b20364066808308e611dc6da8d11052202fc35e86bf0fbe1f8435886d10df21d6443e842500124dbc640cd390a1609446028257013521f614880c7019a020c21b843908763694602850b00b634e49f480ac8787009431b862f077a21f497a859f0786342467c8c0087870ef443e92f525da11740418063034e0f0c05f4b33a81210ec215ccff0a162fca1e1c45d07ce0ef497a86c10fa21d4435f87e10eb21b4435e87df0ec6069c31786370b3e009459983c3011e10c421a843706ba122499393c6878714f41f3845d077a009404183c3278e4cd42c1842b1a3e32a42ee9364966714f40128de519a64b0429893ca87870094041801506c60f0c0b78cc1038a2cca43ec3bd004a18dc317887d1b2e34240d48c81180235d62cf8cf98b062d02640c45d004a020c03184731b220d8c64093730aee366a640c74f0ea21f843e887590d82109405f843b05162e3e5fe850b1a6121f61f3845d02722e3c97688530106069c06c80cd004a5064185887d04aa13240e7934518b92e3e0d380d901a6033422e80830272018c5c780bf051a0a4468f8cff0992095462e8033027d2e3e239845d02721afc36087e10fa21b443a88579278e1d6c429c0d302851d6e64085771a3e132462e457f81a604fc0d380d9019a020c01980fb020609540b9816f06424a9a2bcc1a7004a020c00a836302e60c844294025941a0092147c2a924f902ee154934c804b009409c80bb0a510926047843481770924012847508f202ec6c7800b02720364124802508ea35d405dc249004a11e405d8d93001604e406c82490176364c1a183531af902ee124802508f23004238867d017615e4308828f001a36446a885c119f10a3e01284790cfa15e43088249180202ec14783e708e211d422c808302c2018c31b862f0b3e1d6c2e0857f017e05a4547475b8272))))) (q (q (q (ReplayFast.packedGroup 6 0x540a182e70cfa18440128a6d0852023400a92ed0106018c05f86bd0fbe1a94012800d05ce19f43088143053e01c4429927f000a01d41ec83f327ba36ca002c08300c602fc35f87e10eb21b44012803b0012001401e842502de15e460a843702fe095c0584429802a4bb4214814290a7050c173867d002a1844006802510a64e3c9548b43034e29ea5a1cc011b1e34c43008b0b257d29ee0418063017e1b0c3dd8789271e0b9c33e80150c2200340128a7b08ea35d46404a7b9b8a34e4300832114f5214e0a182e70cfa0054308800d004a0a7c23a8d0d004a003400a82e70cfa18440a1829f16164bb406c80cd0106018c4298c011b2218045a1928f0b82095c469c2511a61214e06c80cd08520944342c2570af3020c031802527c64a42214c08300c602fc35f87e10eb21be436886bd0fbe1a94173867d002a1844006802502c229b420dd27f1a924e7c9b78d4114f61204212429f94da37120a1c2e70cfa0054308800d004a35446ab8d6d19fa2c2c6ad81431a36359405d81a70106018c14a80bf0d8a1e2c3de86c30f761e2435f87e10eb21af43ef86a5004a14742f484850906214a0a1c2e7011a0a7c6818295034e0094041806301b209540e7929d01772d142ee8b48802b04e49aa800d05ce009400a938f0d6611dc69a4015801a02ec09c81431b4a003405d814305ce00940418063002a363c6848b0b0af60a146c88d31017e076435f93790fc217e42f786d10eb2032c06285fb251e095c12d825917fa339402c80ad015210dc0bf8429048205c200ac2e70cfa18540418063001a02ec14380bf0d7e1f843ac86d10d7a1f7c3528143004a17bc20d83211a8205cc53d8015002612049bc84250d09106e00680bb028617d41518c6f07fa351a0a1c0250106018c06c847908ee34346888d8f052202fc35e86c10fbe1f4438286f1028615c42f883398bf64f8c15b41439a22018c979841a81770b9c041867d1aa2355c0d384770af64e6c6958d030bbe07649bc86150bdd003617380250c6e18bc33e83bd017618440a1800d2532167c5368cf91a05050e19c81391b4a02ec0a1938f25520094173867d0c2233f419c83e70106018c05f86bd0d7e1f7c3f087630eb215e46008d310c0236844698489183636422bcc0bb02864e3c954808300c602fc35f87e10da21af43ef86a5004a0b9c33e861119fa0f9c5f783211a81050e17380bb0672009433e8611027214a42bc8a6d061601b409c8143061515e61de862f0c6e167c6818cf91ad902ee19c82e70cfa02ec17383390d6604e46d285788d6719f497f457986720f9c17380830272018c2bc93d1017e1af435f86c10fbe1f843e886a50da21bc46a083211a124b1c94985710bf2034409d814318d515e617386b30af2177c1428d088af31acc19c83e70106018c05f8c6f250a0a8c9ec857898df020c03180bf0d821f4437886bf0fc21b4435e87df0e0a1a940128cff1a624b1c03a8571000a001c2f78173041e17ec19782b68d670b9c6a88d2b250a0a8c953433985ce009433e8339271e1acc006861119fa31bc0d38d0d180234c42388601257f36442e08b4298df00941738339271e1acc006867d0c2233f495483e70106018c05f86bd0d7e1f7c3f086a50da231bc6a0832124fb29b46004d41804a020c0318d4099fb4e4453e4c6f8cfa18446958bef9a9229b63008b488d67036409c847918de036409c83470d65265e6b284c918c51ace23980d905ce020c031867d0d664f4493e46b388e60ce49c780d905ce020c031867d1a6234ac143927c86730b9c012867d0672184435981a718022d2430089971aa11ace173833900160b9c19c8a6d0d660f9c11f82e714da00945f793ad1a112fbe0418063017e1afc3f086d10d7a1f7c352802502c24b1c03a8583000a30049cf817294db4bb453692988d6719f417380d9019a05841f383390d66094412a81dd04fe095c01b83bd0106018c05f86bd0fbe1a943b192bf258211ec5f78cfca5830f9c1de8433086e1124244860128051ace1de862f0c6e167c33e86110d66352295fcd03274a35b40e893448673036409c8479067231be1a38d0c8673036409c83470671265e09c857f81b20d1a19cc47907ce020c19c8d1f1b2e0a4463792c6867311cc06c80cd07ce0b9c0418063132e15fc12a81dd254e34246a88ce5050a0ce2953c2e70106018c33e85df24fb02fc2bc92418ae2363630a85f0932f11cc06380d9019a0f9c173808300c64f4405f86bd0af21f7c2b887630be217ec2448cbb086e36446a8843b08724a3c5fe89971b1915fe1738025010604e40318d2b1a620a1c05f86bf0fc21324368857f18bd370623b8db89b5f11e46ea4da58a523432640cdbd1a86379458583212482372a45ac43b11690b9e173829902720d1c6404da186c650226bad38f14fa14741908531195535060b9800500e934d66c793ad1a7134360d381a91b2d320664082e7271e34b46b78cbb804a4eb2640c22505cd15e636087d10ea21afc3f086d126e64f1c2bc8d90868704e414d834306a632ca4a6d2d3017d0b9e173813907870a6c1a342e78786364c1e1802502720b9c22c852908b225349e08de508d6119c95f927c929b116497a8b0b27d63752173c2e70786346c01286370c5e11d423c927927a635d468b42e78786345c0d3808300c60f0c1738c8125da) (ReplayFast.packedGroup 6 0x2fc362878b0f7a2dcc2e08dcf187717f42f44c1b8cfa18346a48d470bfa0ff45774c07800a0c74263842906864bb460344c781b20334002817902724d249398471098e17046da4c0781b2033409c84c3252a05f4019810504aa2fbc5858b3d967a31ca5f7c00502f22e445b985c10eb12e46039931c898703ac22c80d9019a00140bc8063192e3284585934f19324e342858251010e32245f38257017e010421d931901350c763178343063a050c06980cd027205f40198637077a03642ca821c82870364066813902fa00cc12a8105252a00140bc84c308e2050c0d58c8518ea2e2e2e08c5e82874efc00281790f921d340a1858316e732145a1c14718991f260758459004a1d6663a81471879130e94a862f077a18dc2cf80d9019a04e40be803304aa4efc082803507ce03ac22c800502f2018c214847b086610dc34784c316e6021405f86bd0fbe1d8c24484870a622d042ee8cd28d1f31f40a38c4489874efc1f380eb00c6130c3a680850d1d1d366a4858319fd130e1de862f0c6e167c9df80eb00c616fc04284c28b7f33fc62f84c1860e292a18ec00502f22e1c650874d271e32349a785bf08e232745c5831d09811d360028ca1052a0f9c1de80eb08b205e431b862f0b3e322c2c1874d269e11c42bc8b408e9b0014031850b0e9a2f9a2bcc0051942322c2c183bd0c5e18dc2cf829501d61164031842908f6327447d84c3817e1af436087df0fa21d8c3a88c068687001409c829d0af20a74002813906862e441a184c3000a1d6c3e4829d0eb217d23e4c29d068617d4261813925ea01c415f80ba8eb719f40458089011e2f9c22988b519311d6609c82cf27990d0e002875b06861d623adc477019a2d0a1a1c00508f211cc3e4875b271e001423c842908b2034c0668a0d053a04e41a1929502fa00cc10e8571004a0a345b943438eb64e3c00284790852116406380cd141a0a74646828d0686009421b8439087615c464a8be70be2016c16280ac8eb7001423c84730f92001423c842908b2033414e813917de4a540be803304aa1d6c1468c0b852233fa3adca0d0eb600925f7c00508f210a422c8a0d19160a440128a7b8aee327a261c29d000a04e426185799926022c957817d004e04142bc800526f62092261ca0d053a001409c8a7b09862e4664d885381164abc0be8027020a15e642980da8987283453d80050272130c2bc939b192e022c957817d279a04144294579941a29ec97a8b0b09860a742fa85f90ae215e41468085000a04e40318b910852304c05f86bd0fbe1d8c5f78d131b9e0ff49634bef8bf628340028179083a48a424483fd1bc614c466744c3853a283453d85f50bf615e41468085000a018c22e83e71a3610a405f84c30d7a1f7c3b193c5091232746e58437011610c253dc00508f210a423b847308b203342bc828d053a2d0c53d87589687001409c8b3f992e4a540be8c73020a2cf60a38c3a94f7001426187c99932372c94a940e8af30a7400281390af24e3c646808b255e05f408287c9279a214e07a81988f930014646929518be022c23c84771a8613242634685a5621a922bcc853053a001409c857925ea17e42fa8071077a15c4164933d1a7e33fc6a3808708b60a441fe927308524b1a2bcc853053a0014066847308f211dc34284c70af210a414887c890a7037c07593c28f93116414e800509861d6664d8daf0e7f4a542648c78898f001409c8c97098e34e2342c0050272322c2638cfe8af3001409c8c991a76131e974817c898700140bc841d068510a60d581af18fa4a5464e4343810e0f9c0318025017e15c435e85f10fbe17ec93d402580c6021c3aa9372800b001407480eb1abe009400280e70685106e6848c010c6e18bc2cf8d8f0b062cf2173c7c90e821cfc1a8428f9a4e131c6e24025804a001407480df01d6357c6c993ad27850016173800500160a3c002401386962962002c01308b204e400293b10a52365a002ccbb000902ee9f18aa4800b02ec002433786962a92002c013000a377423584671b722c2c6e4431fa5c635b205dc01305ce0054912933d08ca0c7c6a1401588b215ea009c2e70026002c1478013800a364c65d8013002a0b9c05d938f004a19f46a4860f1a8e0a7e2ff8b4880270014214808300c6005417380bb271e4a0405f86bf0fc21be436883371b260014173802501060c8443d817302e2004c07f817f048a095c12d82591882302c67886b300ba031c05440bb800a02ec65d8d9282872cfc69340bb800a364c14f82e7004a19f405d81431a4d02ee00284290106018c14f92ed002a0b9c012867d1a7e18446ee80bb011a02fc35e87df0e0a4a740e793e304a6095c159433984a6095c947429f800a10a4041806305ce0a7c9e880bf0d7a1f7c382841b1b8200540128d171b2607649bc83390bdd10a60d38d9288370a7c17393d1000a020c0318d171b2607640d384c325390a7e00a80051a2e34fc6c98291011a0a8c12881a70d09050e3078b450c6e18bc5a485dd0b2e2d0200ac00505ce357a002c00508ba118422d8c13063e49fa006c321060e27e2002c2e7002a002c173867d002a1844012814314da0054002938f2552020c0318025001a0b9c33e861102862d0c0d380bf0d7e1f843ac86f90da21af43ef86a502c2106a002c8530272369400a814305ce19f4308802524fa)) (q (ReplayFast.packedGroup 6 0x14012935f1925009618e8005027200940a1806f271e131c180816b1616023c20a80050272018c33e81bd24fe4b8464b933d01d205f40428035086a10cc22c8471086e02fc6dc861125ba1af43008a6d0fbe1d8c28d848a837b023c09c806306860ce40be92eb006a041421a843308b211c421b899716e606f405f808518be4ecc6a141bd8d7a1f7c3b181bd07ce11ee30084888673001409c8063191e31449668ca101d211ac05f86bd0d821b143ef87d10f161d8c3a887bd067213242948c9c8687001409c8063252a323c9668ca101d211ac05f86bd0d821b143ef87d10f161d8c3a887bd0672092401a813e86730014650846b191e03a433e84711936184464e85e714d90c0623986b2828700940028139028605ae959842882870094585808f000a04e459f831d004a177c180808f027205ac94a817d006a10d40a18471037b06f463c416b8bbe0c0420a800500c632846478c8b265a11ac07493f502d609241b68c9507c24b1c349800f042105ae0028ca108d610549968c8b161618bc31b859f08e205ac64d857911950c0658580050272018c2399285049200d41b69275192a323c64b8c8b191a010c1f080e900ea1a943ef86ed14f64bca012c02506024e3c39f808b027205f408292950eb20094180938f0e7e022c09c817d020a4a540028179271e10c45a185c1028e30a2180c301004a0c74002813925da0ce494a8343035610a49398c7286870c74012830125da0ce4045813902fa041494a8759004a4bb418e8301067211ec1a1846726810d0e9b4808b027205f408292eb252a2dcc2618343010e018c05f86c10fa21bc435e87df0e0a1ac412b800502f20ad494885dd27c64a74109841d000e0744183809b18b209ac5f244c398c6051c6164339800a04e4650873f191e326464b8c8b010e119c19c927308510ce6074808d000a05e403180bf0d7a1b043ef87d10e0a1bc42618c51060e253410785dd039e0ce2261c0e9011a0014261803304a6095c15a86011935130e09c8071027d0c060128301271e311439f447b800a05e494a8431011604e40be810526a510c65c58c84860b356c69585c11ad90c06012831d000a0c0418284290f92050c2df4305863a0094180808b027205f40828033252a130c2948025063a0c040459295027205f4019810509860c14012831d25da0c0494a857b25d60ef49868431132e4da412b847a8af7021c60d45098992372a23dc3bd0c5e18dc2cf8063180e4a442c18a8b065e2532218c30101164a54975813902fa00cc08284c3077a4c34031843108f630f404292a2898703642614301877a18bc31b859f000a19f46508c8f1916160c3088c9b0c022dea0b5c08d000a018c06c8255039e4a7410884290d260f9c2df4025863a009435980250f92009409c8529063a0094180808b252a04e40be810502d60d0e62e8147184d05ae18e802502d60c04045929502724bac0be8027020a4ddc15180350bbe2e4459e83d70eb20764042937908ca1a3a180c5df000a04e464c8c8b0a5200142bd8c8d03b205e42e18087191e03a45c380630852327496d929d017e4de436085ef0fa217ec378928f2526090432e830114fa142490a416b804a0c74359802502d64a543e4831d25d6022c09c817d020a0d0c15184310eb11f2600281390a5210a2218c36308c6021c2ef8139252a018c05f86bf0d821f843e886870de210c43e48305860a31723e4c08b027205f408280fb252a018c0ec8019007e306418392928863022c09c817d020a4a545c8416b804a0c740028c990d660c740028c8f027214a40028c8b010e0a1c2148c9d02d6327a1a1c3bd2695009618e8139019a11dc012929502fa041459e831d01b2033409c802502fa00cc12a84c7020a4a54002847908520d0c2b88430898f4f449408d2a88631f246ec8d3f1b92357c0428308868719f46c64025800a11e42148a0d08ee116406c8063191e326464d8c9d192e0a1c043802507ce02fc2b886bd0be21f7c2fd876326ca321a18ec00502720c74649882501164d8a18ec343027219f418e84c7271e0a64429873f011e10c421a94052799131e18e80050272131c5f7808f161610d464b803502f92fbe2638343063a04e45f78853052e3116045813902fa041494a8c3d0eb2022c09c817d020a4a5400281790b822e4261ec08b027205f4082929516e52fbe0028139192e1cfc038808d052e094416180da898f0c7409c85290c5e0d0c31b83bd0b3e4bb418e80050272018c21484c7082a023c21a803506ba0db493a8c9519424cb41f0846b078a23ec3a887d10d82283405f44c786860c74002817902722fbc263929510a60a5c23d8c070b82306ea078dca980f4a541854bef8686001421492ed063a05e409c8bef01164a540be8853020a0a5c23d868f16e613249674bef81d60ef498680051942322c64c858300491cfe002940a898f001464d431d800a0c742df80d9019a0d0c09c84c719364a540be8033020a09549338bee8b7f0364066800502f204e493c8471193637240be85c10066095469f44c7863a001464d873f1ba9130e12a8bee88f718bc31b83bd0b3e1d342df431d81b2034c0668343000a04e431b862f063a131c2148c07271e4efc261929502fa00cc082821d08f62c2c2ca447b8ae24e3c9df8005085203ac22c817900c611ec1e58c1b010a) (q (ReplayFast.packedGroup 6 0x4f746d34163801a035c06a85f501924c040b1800d01aa035c2fc85710bea06f4041819b06020d0c2658321079e317468b8ca900ca040422d80ef017e1afc3f086d102da05fc1629414879f00141e783070e7e2e821e7c1d900ce035406b85f90ae2066c067867d061627fc4fc8215089e1084379836b0f161b1405f831d080a0f3a265c083033634fc6558cff18be116c077841b80ce0c1c4a643438cfa114c0ca834306420c2c26583071a2e32a420d8bf28997315463c841b17c90d0e69f8cab19fe2fdc62f843b03060c1c4944163801a035c06a85f501924c0400681b9037a0ef4041830102c60c841a084cb1a3e07641a144cb8a1a02ec11883568687019c0dc80d501ae17e42b8819b27f2332c1a18dd482c714f469f8cab02c6350c215c531166d10a66078ccb1baa106e0c1843b12650d0629e8005243e2f545e78ba90a6229d2185c9ff13f210744fb41bd837a0b2600285c2837b00340de80d725ea374499a862f0c6e167c6d58b410642059c69d895d0a1606520dec00d01ae4bd4976862f0c6e167c98692fb0106066c06a80c905920d040de823f271a142c1288255032a095c0e7830b0836344462e8ca90856335c1b181010306011c07080190852025a20dc30718e631545f2858301c24a72185c30b26624cbc185c9fd1462059c49641bd8c5e18dc2cf81bd0616344467f8d230642170465f43418c5e18dc2cf8d27190a37141838de90aee27f4518939f02ce142c0ca892c8593003406b92f503720b241188357028602ea185c3070b020c8462f41bd8af204f619093e4804b00145da83210b7d0036006800503790036012867d0616300400683bd24e6132c6c9860d1b3617f45a4400d801a08fc1858b8f271a33940238d0900ce00949b88d9101064bb4046829704aa073c6c78363027a31ac08081a500321a1c3f086bf017e03946c9430b804a0034285823f0cfa0c2c1de9273027a0d04306841b1b9e344c6e88dc90bfa13062ba8b7a883719f4306845308361304284868f060e2d2468b85fd1a4514262bd8a4f0bba294a260cd27060e37749da85e10876287a147c00517ba119c5d88067051d0c2e012800d0a1618dc317867d0b3e04f4185851908a613045c98d1318ea374499a83071462291451084972431130633e850b08a602349c6829704a2095c12a8083034e142431786370b3e4bec0e7823f0982179435982311a0d1ace33e8453060e31e45f28c730876160c58645e58a1608fc2bd86b30856179468b457b8af628c2359c5831b7230142f2c43b144915ee522841d144113060418c851bba4ed49ea8dc5020215ea185c62f027a009431b859f0616344c63a8dd1266a1302185c00d011a0a5c1288025027a0c2c34786b2861718bc31b859f0616349c6888d1f1a4614342b98a3086171794518932f061637122f2c50d1bca4cbc5254509a61a4bec002828f179504f6006808d052e04f412a42c98c5e18dc2cf800517622f745e3921f19f10096006808d052e0954164847908ee009464e8c97027a13246284025801a0b2423b8479011a0a5c12a80251b2e363c09e939c8593023414b825500520b242fa4025801a023414b8255004a04f42f2850918e9179601292fb0106142c046829704aa073c1288257271a106c08085e50a1a1ace16080ba8bcb37546de8cf5181e15ee1b180470876039404d801908534b9435a441b8cfa114c9ae8c7917ca10ec57b413d806600a409e428f800a2ec45e78bad17320a44023843b01ca05a69cc809a801b18dc317800d051e502c0d38d0d1b2234246988c0124e617042cf8d8f0836160c0b48a86851f15ec649828f085115ee686828fa4e60092006c00525de0034a05857b051e170c19085e51a2631d41838a048bcb0c841de85e50d661d3453c84310b820c1c693474d877a1794294868e8e7f08c463446b388ea4eb4347c50d26ba0c1c68f45e5864227e44ff850d0b824df46f2428f800a0a3c2e1c5c317810a3e317800d0c6e167c2bd940b25de0c841478d1318ea374499a830713f90a3e2bd800d28164bbc18092cd051d16061838c73190a10c42c0428f86420a3c2f285e7a716349a2f2d2fb03b20c1c6398c5518f23214218858301de1792147c62f0c6e167c4ff89fd0b820a3a2dfc00517622e849f68bdc8af70034a0592ef1a6233fc62f83070af20ef49398163146915e631b862f1a72167c3a68a4a801b4bbc002867d053a00340bc8c9319322e946458c51193601ac07b83070af211dc06d80890af61d6a2bccc51004a325c2648c9c801b4bbc2bc85bf00e20ef423b9273053a19f400680f701b6022422985e71b22132c6c988b517f9179e190885110f6220c43a935d083a0c1c68945bf86024b34012800d0b7e170e1188d6e8b7f009497a832125f614f453e935d0b7e14262848db48b7f1164286935d1a3e332c6d78101060e03bc4fd80bf0d7e1f8436881c502d900360028bb117422f0490f800c8af30a74002867d176a34c469d8cff18be01ac07b83070af211dc06d808910ca21842bdc453083a216a2bccc5f004a4c42261c2bb01b510d615e80da868703bc94e43399b9203bc660431d800a2ea40778bce86030c04146828b1a110c066058d30837b2e941188c9082d7001405d921f046235dc0a1c50d1b0504e623c86b2804b11e497a4005800a4d6c09c8347000b) (ReplayFast.packedGroup 6 0x342431b862f0cfa183c2cb813d1b3507266b78d51196e03b4684828500ce00145e081c908f208bc67281d1049617ec29480c901aa17e42b882110dda1f7c38282b504ae0964469424b88f2092a147c4790bf6092e2fa80d50a51072665b8d970a1a364c29e842a837b143c90a4163800a2ed45e783210b82487209ec5ff098100962ee8b40802b09644ba4013802a00342ef8359002600946898d5b1982019c1a580ed037a372c0dc824b18e9009600980d5019200341ac801502c614640dc80bb004a09440b881c9195231541838a131302107409e41c984ae02ec28785df034e020c0e4834b01da26cc210829f0b7a0a3c5c48c5d0606284a14fcd27051f019c94841c98176143c6818b8d2752284c4c09219027b281405d81671262029c512402586b2177c01281c9195232ac6698c55060e04f20e4c0bb034e020c1a580ed136610842188065017e1b0c3dd87310392170467f824b860e284a0e4c1a71a4e352418393e082c700341ac80150392092c6818caf063e35940338162839300341ac8015051e0c8414f81c919a61ae466541c98696072214fca5914b614342e08de483930c1418f8d651102058a009c00d06b200542ef81a70106004c6898d5b1982019c1a580ed079e06f46e5852908b20aaa0deccc1034e020c9e080bf154a297c35e81670fbe1b7c0e685311b91004e0068359002a177c0d380830026072412581bd1952334c14f8528861715645b0429f80ce4eec04680d904a2331c12b80f1186d06f62ef834b053e349c33e8611037a345a14fc0ed0696069c041829f08ce14a4155c067011a0364128825725210a7e1a581a7010614a4033808d01b249e412882572515092e0068359002a0a7c1a5824b1a4e2a2468f850d1122058a14fc67d19a6332c286860f053e333a125c3590696092c55280ed00ce119c1ac81630a1e119c03381a701060d9a125d3ef1bc907261ac85df034e020c6818caf063e35b403381631aca0724294424580ce08420e4c067195e023406c847504aa357c6ab81cf01de4ad20b8c08d0cfa4ae412841638bbe069c041850d154a072c0e4851d017e2adc3c44013801a0d6400a85df034e020c33e82ab004a004c0b1806b02e2022407980db08ea184497d830b0642091416486bf0fc21be412581d90bcd092e12585c119a60d2c9ac8a5c861735246558d3f069606f63008abc82e3003400a8359004a19f413d819502e2132c006801506b200940ca8171002614a40ec80670642177c0d3808308ea06f43f086bf061609165ca8db8837b0c8404186f92716091412d8c1482e332ac5fb834b030624fa0b1c00517ba2ed45d485c1064233aa009c00d06b20a3c1a080130bbe05c40b14025860a4e445474015804a0a8c046825104ae00342ef81a7010606f46898d5b1982019c1a580ed002a4a420dec00d004a0a8c0de80d726ed06f633e808d0546094412a81dd04fe073c01482570bbe069c0418005002a06f423c80db01e614245dc41bd86b2177c0d380830852142407980db08ee14f497d83391a2e32a40de8d1e8673020c0d385df06721b043e886f10cfa49041084509800a2ec45d492cb00ce0d2c9484429995e3594286853d0856357a012c02501ae035421485f4899732a44b98bf288530034961428f801a0d641474025801a00941e7cd3b0642356c1ac8cc10696297a1a1c6c3017d0d0633e827b032a0d041908343079e14346658973181d0f3e52c89750696096c5f54343995e2fec6b281830a1a24d21a0cd2b17ee32ac6a181830696143449c4013800a2ed45dc8ba9243e0c8400941638642058c68f4025804a33fc190800d1a060d64654834b14b214340578d1e8593116c98d41638a1a29f2012c00d004a177c1ac8163015e05c60798067034e020c147832103b20ce435f87e10da21be4122825726260b240bf817102da04049ae43398616357c6638dd501da4eaa185c45b017e03c40778cae859303cc03593131056064a147c53d1a5632ac6a18d3f037b0d2c28685311545058e00683590cfa114c0ca80af0cfa09ec29e8163064210a4286893514d629d452c8975012a071c5f541638a7a34ac5fb8cab1a8634fc21d834b0a622a6a012c005176a0c840578340801b003406480d5033600946498c991916021c033829102c6502c650938d0a1609442338c8917ce095c02381bd02d2039464d41bd8876326a0b1cc8b0522019c64c80870336035c06a80c90bf2326c2b8845b037a142c12a8be7039e058a0decc991936116c06a80d70bf215c4645819b037a03bc64341bd8522019c9fa4025804a0b220b1c0e5253900960128005179608c46bb4025801a0354064802504aa00dc019802104a2095c285938d0c5e058c0de80830336035c06786270c6e19f431c828f08a618342cb856907a2101c202867109620c2c0ca936b27ed0c2e33e860d1bba30546f4816b88762bf2012c00d02d6058c97681bd004a0ce419093750c6e18bc2cb867d0c1a349c6428de9060e27f41858a01089e16a420289f48673352467f84cb0aea351a0b5c00d03720ce4118835702d50ce629e8005243e2f545e7842b1751058e0de8083001a035c06a80c90bea17ec0b18d131b9e019c148833918ea0d0c9808d3a86870c1c55943399b920ef40cd80d7019e06e466083391b96304c05f86bd0fbe1d8c9b283d907e2)))) (q (q (ReplayFast.packedGroup 6 0x1b8a284c7e10a1115be3f087468adb1f84373456b8fde19ea2b4c7ed0cf5159e3f5867a8a3b1f3c311450f8f96188a1b4c74306d1006634a80188a171a2c00c45098d0e0062265c6830031131e325873689834d6c1a344b98cc249b225bc08d24950936046824c896b193433b40b1811202c2056c089015912ce327856885fb194c17e442f811e10ba219c08f08650876037821c84ab023412a424f811a093a128c08d04a112c6046921084a7023412944318ca212ca1e8c07107a101f6035807c8157022405540a9811202a209fc06d027d10ae32785668853193c2b744238c9e15aa210c64f0ad9107e32884b887af194425a43d58ca212c21e9c651096d0bee32982fa85ff194c17f42f98ca60be21e7c64d0ce905de045817682f7022c0bd436780e20f4a1a0c07107a9005620a801486731984929433786e648ca18fc06f23fd0c760028bce860b00145e542b3800a2f1a155c00517710a7e0028bb4851f00145d44215800a2e82108c005173105f60028bc082f300145ec41718ba61a020b4c06d1055058e081814180da05020a1c7c70dfd04f609e818303023b1209ecf01030a3e2a09cc28701da0d2c15940bfa42e47f205dc07107ad012e3c58732804b439c183900e802b00349d38015168a00540128178802b00349448c91001a0a6c1a380d7067e18dc3178025059a17d400a4025801a0a6c1a381bb2512050a00ac597048600945a4400d809635dc0258d6f001a005402581c1010e05840bc83550176108405f938f0446131c09c84c71a9a32cc0d5806501da0d2c96492908273021c94a8c5518c60c141a5831c817f00340b09295009605e400a8355017610840e08087011604e40b185df042a02fc09e80d5033605a46a6817119664adc076834b252227cc1208145185105c6006867d26ae114a0b4d29518aa318c07693b6827b4a540b08179042a0b24035808b0c4e18ec31b867d255e05f4019810503320bec07980a70416159c1d0807c81fb0204071825f008e025a025c00d002a012c0028bcb0452344c1178ced03a236442ef929518ea0194183820f0dda1f7c3828d5b02c205e41ac8cc101da0d2c4f982b30482095c9b48d3a80970a7c114822f252a04e40438161017e20946848cb71aa2366c672819f050a03b40e8804b24ea035406b81b51b2e4ec494e85710aea17e4600404b83a20a14043816102f203ec0828c33009603f494e8211083e0ce207ec0870aea15dc6008d8f08ee04f46c940bf86b24a5409c808702c205e42ef80bb0842108c20e830503560cdc06a8169195e32a4652830727e64f24379878b0d8a1a4405f80e325a203f415541698356177c94a813902d24d5c18f4169851e05c40b4834b19b64a420b4cbfb19be34ac12e804702d10cde94a81390bbe0c14045817d01f6041419b8ca9194a307c18381d10096083c19cc01925aa1bca19bc08b02fa04140d585df252a04e418fc31f01da0d2c948825726d20514611825918510c7e0a28c2c860b4a5462a8c6318b20684076834b2522095c12c936918bd0a7e043816102f24a540028bc117722e84143806503560d649658ba9060a0d2c9b48257053e4a4218ed38f00d2225c639816508610c1694a800517722e845d4834b060a05145ce4305800a2ed45dc867d26ae2e6413d825b130900560028015044a089c5de4301806a0ee2155c04b0031058e0b18c68838300145de4015800a170c0068161252a05e400a823106ae0704285867d08a60aaa10ac215017507060068015046208b407b81c0859301440458b0083830d5c00683011aee18dc31d81e9017601ac94a813902c205e4045867d010e1084211841d1a5a31a40b18a2508a6113c9ab804f1a0e076494986f30f161b14348876900fa0f641c9803901f600640e08c1f009632920e0c1c11af90aae05d8d77042b10746348a2502c70c1c683413980ca019c62e401582c205e494a808b000a2ec45e58ba91742019c148808703420c1c00a8bdd08ce17045da9369271a142c12b8bad173203840238169083a28d200ac08700ce001414e8bcf063a116c05f86c10fa21bc400a8215039e076412a8bb4802b0a7400285710bf211dc5ec8577178d0036002800d002a2e941148c90802b003400282ab001a4e3c33e82c9063e0c8400a8229044609e46bb81630c2a04e41828d8b152635f2182cd69060a35b46af85fd1519058e1908d4d1b0614344ba825919c5005618f8321059200349c7800502c60cdc00a8221177900560028bb90cfa2eb413c8014866f001409c921e82c700145dc8bcb0cfa2f743088162863f00349c78005176a08a469642c9801a089c1644303806e0ee2164c005044a2ef2155cbc1045235ba147c0ed01c22fea0e4c3e52609059623b939a802715c406a85f0801b004c64580671932021c0068c930bbe323c0bc8359190e06841a580ed03920a3ca058ca1011a119c05f86bd0fbe1c1494893bd04ae17740b28252851f324c6458179051e0a7e2108336851f021c14780ed0342019c946424b811a484a0e4c00d0026324c1ac8c8b0bbe323c64380ed1932021c0d08067193a4b6c05f86bd0fbe1d8c1a58c9d190e03b464c8179193614f42988aa3083a48a43018c9e827b0744078845b050a019c164929d0d7a15c43ef85ef0bf21c142fd82a327fa0ad2009c013001a36440e48c011aa2) (ReplayFast.packedGroup 6 0x139c2b487e90cee186a5e0c4e9177b125425048039006046c08c883c90071fdc08e880297733d3475781831e9d22f632f92588fe7124c26d84a08127221c04987f3101a059c46a47f390d60b7c044808b062621243258197022a48d220cc2eb06671a443bb40938112022c049819510190cc6044808b0329024e049833102fe0224016801d011a022c189812f109204647588f6504ba3da2198c17f011200b400e808d011608ac189812f109204647588f6b04b63da2049c86b05be20a45de8331066620a4044808d177220a40bf87f30692023c044807f005a0074046808b045607ec13d812f1092175c08c8905117a3ac47ba8f6b012610649484bbd81120234193872705a20b0413b81eb26c20c4c4244bb9858209da5dac5d104f51f163e285669763159c2f3855a975b0224046808b1dd2413c0c38f68975321c4197889e974b00f43f3c4630fcd2e860b388ce973b15142d6855c971b2e345c5cb8b1f0a061477d47258e4a1c7a5c6cb8d20a92e66116835a972b194c3404b9385b248d25c8c02d019204fa5c7c69b093d21d63228874971b3dbc0c38eec971706040c18ebe9713016c056432584821f8c4d6832483cb07940f38642970f146c5b9c7830f1e14da5a1c08708ca1ad259fc0f504d202b2223c4470d012cf623b834084cf099c4294b0180a601f2570c5b10b5a2b8256dc5a70b56168c56d4afd8a8a157a57bc43b08723b023f2c6450fca481a55ec73b240d2ade12c938295671804399c5c10e652a8e286842495370fec1f990289527017409a46d58b220872213c5c1084d1ade36a86b7013105b60d2810102d92a3e28486a6951b074c12e9382848f0a0c0e98259048d2a26235857307892a1e30082b6948b11bc5224a7b83660a8419e427384e629e607a80ac94eb029c0cc4a6d88f24882535c5430ab9297e24984d509412976160835a94b70c64913413783f60be2099c137003e04ca52cc6bf0f1d29161b983d094631924512c69b09411ebe2ad86c10f5d288634d84a6943f173430a43bb8c96159a1d8c3b100460eea506c5670d3a1822502c6370d0127fe1b683b293fb0b5c34882e893f318fc21049f7840e0bf22e4c7e30bca17224fac20105fd27ce1d484209367495c39345358f1e14d24cbc54f0071260633b87db0cd525d604180870a2e12544b9c78524ae12824a6c2cd06b5186e3ea84a10c3619aa49cc6190ab524d62a7854d00711bce379844292670e0c220875d24ae492239dc73b069d24b609582fc91a71f5490448cb823e062a45ac68f04c5225e10082f891230e8c1ea46d7935a1b5a441c64f0d012206345856a90eb1f94333485b85b20caa429c1dd049d1fbe04380810fdd1fb604380850fd920ae26e86450caa20963f2866a8fe30b041aa47ef8906110a3f6c5450b95145e24a85168fd7019c3a9930325424c2c007824483570dac201923c835306ac0d281a8835706ac7e781ad20d906ae0d581a7035e3f420d4c1a9034e407a3f3c36307da1f861e2868500e91f7e02180e9066b0fdc03a404b850e0d2c4d7804b06691f5e071843d0092026a3e8c04f01551f3e2eb84548f97031c06285f482ef04440bb473384b2074c39947c98c4a1a023e3c04100e916362c6845f08d247422c6d1e908ba474a2c3c5870b1a190a3dfc37706ea190a344c085051a1a223dec8170489009601291508f770dbc1d947b78c62498a3d8c40700f91eb622f86b48f57150c2af47a98b9e1a023d3c321034e05b23cac1bb0f291e8e0988137020e0be23cec245002e0f123cdc47501751e56154922a8f2711d41a0478b86d61e2623a923c8f0f10fc04c477f876e174c229477d82a241ea3bac36b24791dae01b83b48ec31934340475f850a15d42ff924304891d6e35a927a8eb30aa42fb47578066082a3a8c71505d11d361b580ba8e9715c405d47478d5201d23a1c47706d60f423a0c6530c9a0c6a39fc5591e911cde2bb873586be0f12399c283267e091a398c2a906891cae019810d05f6082a38dc3a10ba61a86926842a8a3b1a8428e470386d60eda37fd25b0e3d1bee37d807486df0dc41b786428df306a435a427584ea1a02379c6750ad11bc697e83c48ddb019c94e46e980ce2532184c08706111a4e03486928dcf02149c346e388be4d9236fc28727791b76326922c8db311749e346d185164c8a365c3fb247d19e6326867880eb018c03a455f8c8e157a0b6c08302d9083e033820e8137020404d4247810a091a0b7c08302dd05ce0418172878b01a41e240978102025a213c087084d084e0338212884b021c21240998102026204ec08101390bb632582ec85d7192c17542ef8c960bba251c6490945129e32484a6894b192425244a18c921282334c6450cd119b6322866c893f192424f45618c8e15822adc6470ab51576323855c8d8b1f5c3be46c38fae1b2a360c7d70f351afe3f386d88a171f4428546bd8fa21e9a35cc7d10dd11ad63ef93fa89971f7c26546b38fbe1eda34ac7410e551a463a0871a8d1f1d04381468b8e821b72343c7950f251a0e3ca87868cf71e543bf46778f2a1dd233ac7950ec119c63e387b08c4f1f1c3af46238f8e1d5a2f3c7c70f39143e3f8850e86d31fc41b445e58fe21eb22f0c7f10f45177e39a87be8b871cd43d545bf8e6a1daa2dec7350e9516063c587bc8af71e2c3d445798f76)) (q (ReplayFast.packedGroup 6 0x146408c851c4d320666b800500da0f9c1f69040893f125424f400599020014678814700d6390a678c14500093206002814519ae0f9c6404ce5a4ca14e239ec081010e3c4a1a8c3510a721a1c39e4cd7800a335c0a3807100da3392676c2af06a132de65b83f307ee476a675c3f71b45339681783fd2069338e0c380e10131337e319843099b718f41e94cd7800a01ac038806d19a7388c0a28e40999f0fc47494cb387ca32ca315c62b07a5332e12f809a996f32dc8dd4cc78b9a27fa3ecc7d90cd933061f28e128d2f1a5c2454cbf84824802643c14b1f110c762649044800b0c746438005195532ee0ec86ec99570fac1f683e723dd321e0028c870639303e2ba8c0e992b0a2c98f4c8780e2329218ec00500e201ac74a8e9900e201ac74a8eab00e201ac74a83e31d4d0ace2e8868080570cf473c4005990e0014159802b07b20c741ed806b192a3a3c2578caa992b01ac0bc806b17ae1a02614c01506090c766438005056600ac0358ea680570f64035802b00360f941ef8e89063a3252159c005190e0f64038806b0056006c1598e9318520fc464a8e849853001403580711d31001600283e107e601c40368c29205d00160028c86996f0ff48df4cab8056006c1db85d30765325625783b70766174c6554005800a0f64015801b192a12bc1db83b302e3193c0b84c9580e201b465b83e7192a408a65bd0270296429a652cca507f60ff48f04ca5a3b20ffc8ed4c8780e201ac6438e0b1f7a0ff47df4c87990e0f9c6524c8780d6321c7064cb387be3a22657c54b096532ae013801b172a04d2654c3e1239532961f68fc68b3b16743188598993f402c0a5908e993b446c12d913c9937326c82c81851dfd326e0c381811de132560a590a49927175c05384569923074460a4c8f8fa61c4c1744c89991238146f581831c0532266448df1030a38c2644c187030237ba643c07100d6384c1f28e0a8fc3005c00387e0990b01c4036806b1c5a0f947114c8180e201ac72483e51c813166036806b18b131e62ea868098eb124c24f4c7380e201ac2084c6fa7be0ad2635c56f071931a6038806d00d63aa471584bf1d2d318e2fa859c98bf39bc0a68e1c98b3315462c8e0700da01ac62ec1451c3931660368c5500d638f262acc55029605447ab4c559f06051c7eb4c519c4e05147064c4d8296425a622ce2b1c8e05147084c3d987a443c8828573222130f661e91e50aea479a61ec5770b0647ea61bc64b24dd30ce38982ea983f307c9274c2d829605447ae4c29829642aa613c07100da01ac8068e6b029642424fcc5d5040e27e417c4c238a96166a60fc7790f19306e2498c1924a2493a60cc11d14bd305614286ec8d271a4c122434fa4be0d3a609c111020e064a607c1d105270a4c12247478e8e1d9a605c04f01e601f2603c0c7018a17e2602c36d085d300603281ad135d12c614c826909612ff61d7805d08411cee39d866c97f711cc1bc842e97ef01b496f4bf389f21c825f7c38717d715142ad4be7870a16c42ad4be5832a064c02b80ac93ff152c21547af896610ac03089fe8b8b15143d785c4979f0b8c09282fc979717742a485c4976b0e5c1d380388603007c1804b9d80b602c2480d1671cea0f848b748df91be202a476c089011a1754103827c91bf022404682c111b307ec13b485183f60bfa405c88b10a220bc0498331172223644058241011a04ec7fe48d9812623640b38bcb011a022c830477f811e0224018801d0efe1142462c11b0fe522b608a84a0910b150c323921490ff21fc77084391db521fe21d843d204d219e330926290cb499429b48618d36297a428c09310c20cc43fd816710260234045886520c1211e33b849e908b173434048258c8a209240ac2cd0c2920460b39384900f496c3e986698cae19aa279cf831eda060c75e409397220c6404988070cd213cc409833110360c4c408808b0fea2f3c08c816702763d323eec2eb0d221f7433544f385822ed43228089011a09ec13b85d70baa07ac40a886711da240445d865905be1514189884726c21c5c38886910bce143c3ee855d0abe124427985b106fa0e2446f88ad118a210e27a83d4902b07ac18992090fa61e643899361108a2e7442147fd8aba179c38b4669900e0c640498089011a214440a8659176a22143fe87d30cd216b4160887f17bb07f413b47fd90a20cc43fe871317b92ed6044808d058e2ed25eec313106a2f6616b811905d52f5616b82ea979f00b400e8313025d065e044808b032d201e18c80931722201c4288659011e00b400e808d062620d416b8331025e1ff408c82eb0e221de443d84e30276125c2678f551eb614345e748078662201a5d0c5e90b0226ba432c24110c9201e016801d062604bc5c88ba10ff62f5440382411015201e016801d025e0234403813b1ea9201e06680c90182023c00e808d1006201c5ec813b1fa52f660a2815102a6400470c90030a1a01f480284f50a412f56046808b101609047e68f69028a413a5d0c02d003a0c4c0978b910112022c5d68ba1179e2f5476881451dcd2e86189802d003a04bc5d6824117412f5612d825d030e4144115904c979f02240458eb104b609747b5822b1ec92f2e1208908975b02345d68bcb030606147bf4bcb975a02240468eb903023bda5e3c0cb0192023c1a3800c97432e84405461b8c8a) (q (ReplayFast.packedGroup 6 0x2a1e3248b8e94ef0b3428a48e991d2481a21ac2cf0869296627d925293fb0b5c17449f593fa15aa4c0c47301b51c561568278894b15a438a82eb0cee188425249338cee129a2aac3790aa9240e32588ff89262892478c4730bf123ae2a2932891d30b5c64742c7858e185246ec4e115d1236e0e3885a91a3071449d48c388e6184a45fc5ad0b5e2ba245cc6450c8e2782457c005115d22d6019803504aa0364124486581aa035c43245358f0614d2176c2d705d902fe32580be91570b1413f48a9806a008c09a48a38c962e4a440c6770f3d20e61bc883890cb095401b824890c30e844ff485b8a36219241cc36d085520b623985f4904f152c40c418d838e0632411c8810319207e2a185a117611bce16086f2903b13fc91348198cc21652403cfb50c023eba3ffc13b20311b2e65286ca8fdf2d2c5be8af10782146c8ef47d581e21d6a3dec981094d1ed642d925d26c11ece2ee8b268f0f13744034585878216123bec6490ad219dc68d473f8c92218230dc11f0c351cf6325811f14491cc600288388e571c54177470183fa10a237ec38715f91bce0fe827e8dcf00143ff46e3800a228a0c4c1c70a7229640c446df8cee297a36ac1c715750b0e161827e8d47071c6724689834e1a2234fc1030e551a0e0788a868ceb011c66545c987da32ca2cfc5a315c1166607287868a2b173c30a4445851a1b9a221c0ef0dc510ce07686de884b116c21243bb808a338a136c5a114d5098e15386d484c306ec398424b862627d20a1c083010e32645858c97010a32349c78c8b250a328431b862f0b3d014e0da8cf880530164105400384c2213445c84370c9600a413180530006092c0a18081010a021c78d88b90baa09b44758f090fda1ecc33a873f0889092e0298003010202140438f1b0ba2092c309826f852e0942125c5d10102021c042824b1e35000e42682610052098c45c84370c960eec0a1826f00a602040428f1d109a09840148f21117210dc43e847308de3c640018df51e2a02ce1188612800702cc00183e700ea02cc04080850d5e16fc3718ef684df213413080290776077c13188b9086e10cc06c82a3085e0dcc137443383be22e421b824f006e10bc239846f04df021c042859d11f61a8c2a485ca816f160c3494053909a09840148263117210dc32580b704de050c219853d04c609bc0438081010a17340299137226a41ec298881d0f6a236a219c26304de22e421b80ad00ae013c0438085086639843be8fa0886710dc056802103be093c14b8437015a013c02c823684df22e433f867d010e020404285d50ba209d413788eb21821fb43d98675088a156489c40b7909a098401488b9086e02dc063887c816f22e421b83bb016e02b21ddc2630c961a0a131c8b9010e020404288ff0776173447481ed04c61bf438087810cea11141c48385118622ac379869f11b9079e041808510b502de0118432805309844268083010e02040428519005223fc1dd85cd11d207b413186fd0f0214544664029909a098428c864b010202143ea87ef005202dc0f5856b116a110a05bc083010e021483181b501023c6c2e6864b11721a0c21b807f218202dc07a8273227244d45c4801b009e44c473083f30ab222a420682bd08ea036a05bc085010e192c30985db0b9100a642682610c961a0c0148053818a0942014c84d0c96098434181df0fde1f542e6800f016e021c04088190e7a00a4793881f03ba082c1278f4900a601841518dfd1e8a3d2c3ef85750f7900a60418081010e3bcc0da81df0e7a182c14b8f491e96093c2ba802903ce23ec53b84750b31207e040808701063bcc0da807f046e01ac30984790546036a40cc1df117210dc0568021009e01641278297046d1fbe42688b9086e11c443e459f8b06167c47d47d58c9622e434184370287209c2ec8567010e020404281430c4e19c413184450b9607ac1be854108451d7623a81aa8db71b6c17546838baa174468988ea8887020c0438443104e173440f87ed0f661a0c28a88188887020c04385d50ba223ac3f687b30d06145446843bb91fe17444114261909a0eec13088b90fde2374221853e8d3f021c8fe88cc8777189c1dd444384c222e422188c30eba22ac27d89031a361a7c904475d810e020424089328887134c13088b909ea13dc221466d8cae21d2221c087010222ac48184810b66110c33687d50eb91bce27a853a84c322e413086a30fda20b42ea88f08d47192c35142618c96021c04285c9010e0204042920f04c2180437948b99172174c45f48b9917223c23dac7ed03da22d43da48b98c96347c68b85d71171347e042808103da098c347864b0ad5345e3258d169a3704743f94d179a26208a45cc8b91a271a8c3f64d118cc219ca686c63324a5342606f8099271201d2683c63f0b35340e23982a30be51a4e3f0869299ff0e2457e4b0794d615742a28b0696c716bc2d485b316c533f61f38cb699572b942ee8aea994b2b8c74a46cb95c63a9c3658eaa95c732ac6524adb8b4216bc2d68ae295af2b7456d8ad699f3044c93a4cf583a20a4410747d181e61f42678c553007112de2738874884b0d8421c842483bf077c25b4cd7809a0fc42ac838e8a4b11c429245f183b608722f7c5ef01b217c2642c28701e2180c9ca4b1989b6137c2718b1899030b5c90a42938b060a4a002c06d00d6) (ReplayFast.packedGroup 6 0x2d123f7c4650d11127e7bf87ee84df127c13743ad8b9a0eb46ba48158b9a20520fbc5cd0c9e07dc0fe8a05940a12ca474c0f30159220e2a6839d08551eee0a881451c3507de2e686150b9a07dc657822d0456070444141f78b9a193c0fb822d0456070434041f7857a0b3c16681f70b9a10a425983af0a9e08743d7c31b00fa08e2350c4e31e3507de2e681f70d41163e94a86ce87670324293426f9eda3d2a0fbc5cd03ee1852101c58f0c8507de16781f70b9a1eec1018563045a087c11583b30f5e0dac13784d30a7d09be5c4826f0a0645f48b5911d1e6a39bc8b990eb08c60fb42bb80df05161a4a0fbca1f248e173432782cf17121eec101856303ee08b411584e507661ebc17281c106d60dbc331857109fa3cd48be917322d639bc8ba80e517491eee16682bd0b9a193c65784b30c6e18fc318854f0f76087402a831b04711dbe00288b0893f19ac3e9876f1ede23a424f4f55875e3d522f6c5ed04a9400602f81349f0b3e1455f4c5d85aa0bea367cc551c7a317470342ab85561b3c1084fd18752115a7afc39d09320f4a794c5cd09653c7e88e913f04b63cd2461c08f1ebd20e641c88c304913c2e78591171e5209748644f0b9e16096412f8f1e9e173c2c12d90c29f9f4e040ca46cfa5361b3c12d829e8b3301242cc4fcd83ba094a7afc36d0071383e7da8f8f1c1e052c7af4fb59c8a38a40a88fe29c8b05140a38e44893f28d424f8a2c9f430c945ba4f8b84920032718c0c31c6105d60ba81929edb3db44dc4f85952a0cbc52a47ef8a3e1fba7bfc9c911d2286a184c28306113dd61b58f649edf275c24f89d89edb2e0c1208a949ed70f941fe8e6a9ed3048401c4f6585c20b8c01c4f55873a3d527adc2a704393d560958bcf05fa0b8401c48d782560bfa277c8e30a36235a273d2050072048c21844e589ca139c27747ef8fde2d7a7a5ca950f6a27c2272caf1166213945af44e789d6139c56a4f49a2aa44fc1a5909496272bbc23f8b12820f041c084864293f70b6416b89fa939711fc7a449c7939611fc4e34f49870613948e34f4780b202b23fec1ed0ff93d1623a84109e3b136c78e4f2789b62cb2456c02d11593c8632083d49e37136c78d4f1d89c22b2a78dc4e1159d3c56294853a82b70f840ad49e58b4616b44f24f13a02645ec264916a9e13031406183449e030dac1b34ef784762c0411a4b798b4a2de2779c31312993bc609d90129ddb33fc17c4ac587122b12456c01d026a065a2c2c5dd0b091a3e4da81ed13d9144e249865f0276144c26781610ef6064c3b788ac84cb1a3c1324ee9862a0d5a52cc66114b13b9e28c853c8f3f0e1c2d7879e9c63031c2944ac5870e2b122e3c5a10bba171a3c3c6450f0d1f3632f851b092e1f347184cf18aa233c26c5c5531b153b6e9028ed187320f4a6eecddd07a53aa60e58e9582763f5a67fc1f503fe00e21e5c3cb0b352f063c29257178123ae2e784568fb30e244998cfe8c0f4c9424345e58bce1f622e3c64724b61f8c47587c30bca181c12c85c69cc30b3c30945138cbe144a561c5d90d01144e09d8512955f0e241c38ac28a272abc2894d979b2e2d72723c2d7023a0baa718c77b249d1d5e02e87569bfb146c0e58b7389be2dcc8fe4df182560bea6f7c1cb09be37a62418ce49bcb07ac17c4de3862e0f3a6eec37d0abd3766323925a8f43302c11b45c78a8a171a347c68f0f411826225819485cf0b9c3044dd58f221b146d34dd18e261b22573c13b0cbe125c28d9385155f2b9c26749a393460abc5574d69871235a233dc6470cf615a26e7c13b144d372e28d85369b93191c4754dc58706471c8e1843b1e8d106608e84189b83064c0ca8dbd80ae04d26dcc10f028136d657391fc9b67080421147c5855e1f126d7c021006604d26d5c3191299369e24b851b249d36963e08b169b4318d49314d9b855e181a6c9c11d11fd1f0616b8d928bc317843e0475183d61d426cbc5dd16a9364e08e8d2a9b23031c2934d8d88e210ba5e0c11d1781362e10c859a9b0717342144d3f82c234fa6bec021006e0eca6bbc055046d35d610184289adb2bec1c18ad489df2c6c2778ad09ad3124c5434d65a02639bc0a38fb0938b120c24289c48437166c2ca821b0be914be4f89209243627c2296c52d235214cc850452d8a5e14b484e4d5fa13e469c29891ae9ab70b5c6954535883a14d2422c64f1089355e11092628a6b146c29a91fc9aa313e452d4d4d8b9a1d826a4c6330952494a6a3c59b0b2e350e23b923c90c3174c4304d418ba60ea44ff4d3f822a064a69dc1eb08452d9e2a5842295cf1b143c24ad995ce16b42d98ad895cf2d9c2d88ae69a730ea469ac5d3085527d60f689f49a6317e43094d2d823234ae325923499f3191c67c4c9783da325a693c0f50151348e03e823c8db7134c41243e987f20fd41f491ba83170b5c08c86db0315347e2a781f70965345e19b859c99232dc4469c64511a61fa23fec7fd05dd211e0768c909073173441c479f97d6211c3cf4d138b9e1d8267cd23717d5338e1c483871581332e03083b6996704ec4b84ca58c4a18a42ca4ca18c6a18fc2ca4c9989923b2a64bc2d7191f192c3a84c8d8af61d4a499c9330f3d129632484a499170b5c32e850e97270b3c30a4997885212cc1d68996971f4e4c30a4ae18c1a4e8c30a4abb83d612ca47fc64911fd)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x416e06680cb005e17e410e8e9b9d3615d472b5059819200b409f8e230276218a82bc0cd01960ce42fc49978ba6265a82ac037006a0b926eec4910c3a377266dc5d10ec11e9e1d48cdb0f4d414e0fd8278a0a30b7408b82ea97d70e245f549e597ae27946eb504f8c9a194432989ed023a2cb2807c3e707e6403a826c67f011a022413d880aa08b19fc30a500fa01e36fa4f2c3e71b7d27764f289dd0b4e277a817c0eb01d23572814d3cd0b2d409e30f82e8a0474ab42ad500f9b6201847c5500583a2400e14282449fcb11241dc4fe38a862ec27eac64d0ca22c627c7c0550e053e2e32786510e0525264a4811d12452c965908b2d0b422c924adc95b0b422582195c24106551c5618c87f0847f0cbc900834d047e1c527c4c10700713dfe32392368ed700843b54cc18902472a474c1fd0baa12ca2c2c5a90b090b6e16d82ea809f013c4744c819f160db4006442b8baa10aa2a3c4790e15061e0c38c8119810e0612f801700121bbc999856d0cea07c42a3838117613dee2e98428830f061c6604f79a29e15dc8704a63850a00462bb8010816f11ac05b4a618482298420e8a629eef097421e898c9ee7037c03a4f71834203bc3634f6f85460952391d201065e1c8a7b3c3850ab53d2e27b92529dfb3be488391d50b0647b277ccef921fe15cc8844ef98aee15d48eb4eef9dde06140c08efc9ddf3bbc0c390569c5f38bc7614e159c2a3ada775cec91ef2060c7c74e719ee2060c7c34e2f9f12060c7b94e159ece060c7be4cc19df206047754c81830a414a62fcf911d9a060c7bd47bb830e061482d470b855217d2022c0450dc312bc29f44d9839a15e4385448b98be055c0a59012888f0e742ec421580620ed207cc1e5049d011629f8cc11ce213640a28f4b0ca214f43ae8f3501c202441a4852b1c4e085471186cf08ba01140d0819d1c3e38541a9808b01f21eec2238e2508760eec35d85bf090e122c00286010f2a38ba223c4471901011602280e1039a1b849998099086e10ec6408e249d233a5c2868e909e970544660c4d90a7e13d47b78cc10a7a14fc3ae8f351e95330673884d90a7e13d47b7853d0eba33027b7c0910332250a700c14d1c013d860a58f609eb30c549134f538aee1a4a7a6c2910d69380e1b184630789136629f84f509ee13645788e710a7e14f43ae84af0306061c70192951e9633067058cc11c193d2e0a58c2d07ce3d62789c01f1e25380e7b98f7707ce380a193c2df064d3cd60dc92ee9e373d340a58e029e2700d41da4e719c3639be718853c86df00dc01a82e506dd386e02a807d1b03102429f4d758b7a1aea6afcd5f0aee43342ac91869abf42ec2ac90f28a5b14b46af4d5180a204d2691d2ef0282030c00f807c8fd711bc1b980ba80231fac1e28011002e1bb2663ccc7155a071449f4cc78396070c4aa4c8186da3632619c11d186531be0748c6f00e931a615385f086070184181820a989b116c2444c1980c2082a5c7c31704022a3e6d082f88ea3192c3a84a25863e08d2510c9ad064d23e603088c291e3160c2ba916c88f703c423d48b180c64d42305c60b0d01212e07882b5091216fc387482b8872335a3b6d087210613247ea4669a1d60c1c8aa454181d201d2069ca21109619a4069882b11c601c4037806d0c9621b432f82d70276001448688b109f2231c249811d18323d647a9876d0a1e15042be859b11f121a60a381511fc919a60698027003604d448684ef89f21dba069c82b10d2034c929890c81a7034c067852711c601b433487db0d0e13bc63488f1208520ae415886989be238a415c82b1442226c471806d144a21a418d8ea8944b20ac44d88e310da01b40e5813b1fae19bc7f14a218f0e238a45cd015189a39c2149c46b03a20a4a415c8e3105622e24f9c2d9064d23c60a58536917322e448680270036296c337813518b122e6002890d1aa222c2455c13b10d1220e0a381451c9120e616a850e8fdf2a3c03a47af85be0cbc186468385121a0a380c5d50e011e9e2e989f28ceb038c33a46f18c9622e236dcb0b00191b4e3258c808097068402542938b061bc414945638c922882272c2c503f608f226cc6570db614fa20ccd1b05b2106224fc11b1449115602f9247026110ae0fe8cae875b014403e42cf83d615820fbc0d501ae17d207dc64f0b9a03ec1008a0481f717340fb80fb014e07f445540fb83ee0b3c1d480fa859f17345c7860d198e23c422740fb81f6140c29f40fb83ee0eb42e68d1f01f60ea4441842b0c7a0f4c091826f0ede00e2137c089011e115207dc1f7075a141c07d802700d601b409a86e3115e136470740fb8b9a07dc07d8cc704de10a40f58507102a115c6058b190636458c8be8e6f07ee127a137ca45089d03ee0fb8815075a173468f80fb0a96158c18d826f018a0af4691426f863608743d782cf046903ee27285cd1a3e094c13784b303ee0eb440a839b1aea03ec283817f1b0215c428f831b067e419c88e917b22aa1e9c369932b192a43ac10f8223107244fc737917300c603a43f74d818b9a347c0fb83ad102a0e6c6ba85070c9e36040fb839b06ce147c40a850706363c4a6c0c10f021a386a137c4e50b9a347c0fb83ad102a0e6c6ba811302220df40b085cd096607ac283864f063609bc6c086550c85386e18d86631b02190a6bac0392002065a5d2cb590a36) (ReplayFast.packedGroup 6 0x204e6f38dbf0b063482407c0610771016e02d864f0ca20db47f2480d88723132401c52b09f91fde3fb85750aee370a3fbcd250ae6343a39fc05b1f151c8e4f283e507fa2f12379c945023a247a288c11d0236249224ac49512e6144234cca2d14e60cbc550452181ee128602a807c88330f9c1ed8e8e87670fc48ec4323859a08f2137c12b032d0726157872281bf174c06f41bd892a046c25041a989ea14fa06fc3a904dd01fe27a8430804b01fc3e99209004901fe34c8025922200940668031017600940668031247a344418684b900fe06a400e802d026a022404581911006037c0de82d910821fdc0e38bad06463d8a0dec8350efa21da0d4c837111e106443940df8112022c00e802d026a06444018d2b10821cfc41e40b384ba096c7ca407f804a03340188911247a296405d402b8c8e4a7a012c88b0166237c1d9802b00e6009444c81a9112900961d980cb005e08740598b91005601cc064808b06920cf406f81a910d60b7c1978521004a06f403f85770276406a0dec0b30112022c17b819117162032012c86b0cba032c06480b306920cf41d9802f043a2e440158073011e08e4012820111de191c2a181bd11a906a606580c9067a00bc10e80cd011e0234045831704722ea40fd85210a5217e477e81a921f214340e4881a81bf032c06480b306920cf41d9802f043a00ac03988f710c60c5c197823901be07ec410824111e90ece0598911061b0c5c43340df8112023478b803d01be023c04691270fce4492184c22504ed04f61208722816700ac1d9884910d60b5c03980c9005a007409f8331101a04bc08c8bd50e221c7440780b3065a023c044808b18aa1bcc3f88bad17720c341a9813d034a052c1848f80901f0074016812f019204fc18d86ce901342340a590088fdf051c7d443b387660cc4064802d027e0074045812f0de701cc379814702a23f2a379cf1b1ec51486835857720bd0ece19883b289670fb465b43b3819a032c06480c10a42200c5fb86f309f20ecc047814702a221a47ef8fdd0a1a12ca379c07302aa3ed2290c01d005a04bc290880f01920224016808b1dd6053c09f8bb88a430074016812f011e0224045880f0fe204f40648089005a022c290813f177204ec41945218a420fb40648089005a022c379888d09f213ec09f888f11262ee42648c1b10a91bce0658089005e070c75980df007a1f9c2b88577043a3df2186c65d061a0c3c2bb8c868a4303240168319027e3152259c3ed114d01fe031808f011201fc046808b21b2417c78890f71fe643d485d81d301be00f408083ed06c61fba1d9c0cd019213dc29041c990f6090446741a9835215d42b990da835344cc2bb90dc805700ac0d481c9122106a601581a90766022425985d50de623a41188808896708b411880cb0182202c16985cd0966202631892630196032419e802f043a21ac44c888711ee0cbc7bc41a9819603241a381a88ff7032c06483448feb327479747f1993638ba222c4450fe237cc12c8df68fe3096c12e8e4c835306a401543b391fa032c06685f9005e08741d98e9a839303340658827039217342fa43b38aee0eca0e4c54b0cc2166c6ab8cae8353072444588710fe206a441747f1865e2424044808d0482480478b91130e4e097c16890bd13fa080442741c9913e02240468bdd101506a6044808d17b902ce04987f0805700ac059891082db18d468340b382da033406580b3062e498c31a86610bf2184c11682f8816705b400e80c100fa0f642fd80cd019600bc0599263244e198427c821d0bf22b8430983310ba208b440181a881670074060807d02da00b40e48197016635420e4c08d046202241178277045205b400e80c100fa0f642fd81a9100602ce27c9057016506a600e802d025e032409f81a90ff620243fb87f503da04ec7a841a98112022c5d68e151c5e15dc64a85b90b861bd20b6c1a90cc205b20d4d26324a6033406580c1011200b400e808d011608c41178317045209dc03e81a90bea13e42048d510322200c47e808f011211440468efd03922bdc7cb8fa31d8e3ddc7dd416d82da23f20e4c8b70b4222ea0b6c90b0b4223ca015c16d039200aa1d9c0cb019a17e4065802f043a023c72c808d0766396c2b988f48393032c064834712122e44065802f043a033404685f903920ecc2bb88fc8767394c2e08e5a8393032c017821d011e39ec7128e591df20c1c43141a9819a032c631416d82da032c0648346830b12bc1db416d8ae200ac047808900fe0234045891117220ecc40981a902da37b470c8e2b1c4a0a3423483631c4e01a407281c882db219c5c883b30ae20224016808d011613246ff8e391cc60c841468df50e9e4c8494b8a8d02da39440bf8185245e38426fac08f1d3e0d8c23183c507ca3a921d9c3b31c3e132474043b3811e39ec0448df90cc200c400e83b314b23d2c1db85c91cee114421e88a0876703341d947f18fe2202a222cdf51c96097c72e402ba0b200ac2228813819a03242944445811638d40478e90805719849318d11062e204c2b8808b1c6a023472f80cb019200740178e5703b232543779321088a393c1058257005511160468e5f03b2022c71a80891bf6032c064825d005711140154813819200b409f8e23011a397c04482250442399413b8e4f04b204ec4095059a0b64162748ce9111a9)) (q (ReplayFast.packedGroup 6 0xcc5f08bdf034a3b1c00b8deb0b023b0c45380b6834b080c76740178b02005c761404b806a021c7628473049100b62c08ec30b123abc64c802d034a3aec025802700260c8471880da834b069476785891d5e00b4009829d07f60c860d28ecf0b123abc2c08ec308f23262151c5811d8616242648eae809723540d28ecf06423adc2c48eaf0b023b0c01a80d905520a8c75f8eb9060e012c1a5c46304923b120d2c58b0b123abc09d85811d8611ac2c48eaf034a0a0404183211d6e160c374432180660c841a588d51d761a4e14c821c86970c841a585891d5e069404185811d860a043498ecf1d7a08a47668deb0ae64c1a349c32100663d6a1a5c5811d8600cc2358f5b1d9d0c861a58ecc80971624757808300ca0c840258eb286971604761834b0b1615c42c48eaf034a020c2c08ec305023af411493071bd517ee4468eb68b0316247578065050200d4349845908ea11bc23b8ecb1d8a3b1c76781ad010e17ec36385bf097a3b242c0836707b2100c7608ecd0bfa20322c0c69308ea3b2c2c48eaf08b206b476385fb050211bc762808700ca26bc2c084771d9e15c461d8ecc8d2700d4349923c8e93067c75946938b123abc0dc84070e923aca2f4c0d90439083e183820e8b1717ec763458980264bba146c58b0b26190a140c2810066004c12a8eb9051a0d1c75f4203843a1624101441b834621ca1fdc871037322dc6f541b7850a3acc0768477033e019c20381b70ae20f44522879306ba0dac7628ecb1d822d0c57b874519ae3b320dbc28501da074412286ef254215bc0db8ecb08be300404385e8836f11dc19b875d247a3b14760835d10563b32009c1b91bd606dc1ec801308363b0a0dcc1b71d8e004c76180d707f60fcc44a41b79d8e06dc22f8ecb037222646f541b99d8e06dc22d8ec500263b0c0dc8ec90be7101c19b41b99d8e06dc22f8ecb03723abc133c14d1d6506de1338ebf036e06ec7578ecb0be612f476445f38d2637ac0098ec3080e106e06b80c3108d099e76385fb04ce1a4c6f580131d86035c061841b1d5e17cc2038847a47a1cde011807c8be717cc764441b91763adc76385fb0e6e066c148841a8e930534764473780263b0c06b808701063b147588373036206d47578ecb097a48f42038ec88d273acc34980831d6206c443b46939d8e17ec13388bb1d6e066c42392c68bf703bc75942678ae2004c7618ec70bf637ac7598737080a101c7668ec11d9214cc34980131d861fac76388bb1d6e019c0cd80d51d8a20841b084870ece1d8c3a486b510560a2c1428eb51d72099c75d473780263b0c06b83408bf715c40098ec30336035c44f873707a229141b58ec51d82021c2fd489f91763adc423c291113e3afa39bc571119e004c761819b08063b0402188b10d27021c47745fb808622c2009c8bb1d6e23dc75781b71d7e0a447638eb301de1cdc6f583e708ba1a4c2c18ecf1d8e23dc7578eb301de06c47588083033622ec75b8067036e3afc14881b91d961cdc6f583e710e617ec009473791ee3abc6918ec708ba23dc75781b11d62020c0cd88bb1d6e019c75980ef036e3afc148930b260606e4765873709763b222f9c5f3108e3b3a47bcec708ba22ec75b8067033612fc7648eb301de132476581bb036a3afc7588291060e020c98593032656052c6f588f70e6f0f642048ecd0e6e3b0247bc8bb1d6e030c5808cf51d6923d601a814091e7079412a489983722262477c7eb1d8922ee75988bb0336052c7578ebd036e06c40dc82251d7e3ac47658ecd1d76020c4778ec700c60ff422f8c8491df052c75781b91d9614c476348d581da3aca2f9cec9119e37ac0cd80d701aa3acc0a68eaf1d7a06c41148231045e3ac475b8ebb1d6a020c033829103a203b40d086ed0e0a15c421985fb0be5211e7598ebd02ae37ac0d88eb1010606e4765819b08da3b341148231045e3adc75d8eb50aea211a467cec902ae3aca45dc88d1bd522de0a58eb2914f089475e489f836e226643b8eb2912b3b240d58ec0912711dc05d488f88ee17ca00bc227002e3aea446c2291d7921ee301880c8fab18043ea487782963aba40bc81700e921ce22f937e90e301ac07b80da8343068414386b490d715dc766486980821e1e0758074878b1e1c1e248639d7608c475e485581e2180c24647b98aee091200bc0171d991e1e64685b48543021465d41d98bfe15d40ec8085001e3ae43af82a104ae09420ecc28500ce1bb494781cf03b2095c1268eb88ea708bc75e46b388b617a619b8ec489b304fc75740178ae60f94144860108ba005c1e287530b0217a200bc601051215cc22e80170f7217a200bc0170012180414480f109b20ad412b857307ca1aa49958075048a37ac75b82231d6a09640ef8eb889b315cc144860108ba1c1435985e8816f3aec14480f107ce02dc75b84d904423af226ccebb1d9a15cc1f3860108ba03c475a804100ea1ab4357857b0b7e16e43c3848c86971174763413982720d2c0d084d889e717441629052830f061c279484f956a2a2c1978a4a9093290c558832f150921064c28971065e25e241ec5f1047920de84a88359c7a053c7eb4833829e05540ab8f4e905f20bc12e82591db120be76a825b1fd5209e64f8e68904320847e0843d1d8d208621f84391d891d1e07587471019078e01b81e31e520ee240dc35f1511) (q (ReplayFast.packedGroup 6 0x2de6544901c96e7150c2d0855a903f191c40f441988323a9c65491da96c70e048dc441999fa106474c43a1874234d2448c63309f222425b0d1b9234a17048964b57a30245b4264901695b317f4301914c94cb2a442d78a64917f2b645b488bf16fd2d0e2028f0095ef174c6574af386d61014063923c87670f7c1d94ae1a39a47841ed91ee95b74264301907e95af425c79b818320d12b36323864916412b2622d843b090e4c9404d4aaf8ba21852551c4f5083d2a3690283d295132a2426484bd232d2a268cc84bf235d21fe1e48ca08f6321fc3d88edf087e40e2542c4610c021232121c24300191fbe3f78e66926f365c5ab442f88e610ba43dc0f107e221ea37cc0830df11ee60e887b885cb0b9449b4a7b80d601447c447d588c21f52059c0b3001d27568f885ff2291274e5be8b850b422dc24e8c9ab136a16844d249af8a02102a4c2c6410932126c67f892c930312ec25e901a88e306d42389275006a09224bcc6350c7e165a4b9c5a50a863d9a49fc49b025d0cce1998bbc926319d496c93148c3316c430c47bb8f763c140c08ef4842b007410a46e589961b940f845118a22252c08c89d685cb24c449f41e183c20b94146497187b201d24a4c9570b5e25824a3c949023604644ea46d1a1f61b448964945a02e3fb42ac900a92630cbc49849219f22220c7f3491f923e42142ff90b2923f180c2fe908a9217454c89d860122b51b565ad86d512c1242631a862d0c76190447948fd8c7e18d431d864103ca4e3c7b7859691ef197c52a433d81ae036419e420f8522083a20cc3e5083111ee230847a90d30ff443442aba5760aaa477c03d1ee51c2e31786370bde166c23b8b0b0e16003236dc6db1b1d144e26d85128d3f007c34f41498292391205bc36b016d235619b8452907b20f411d48cf850a1ee240dc3df103506be0d78ba0917b04a40918cf090eb0e8422746198c8a1fa443a86c10c322f9a1a8c1c706a122ee3238ce490230cbc45b478397e618cc936474d8a3620443c1878f09be49aa29bc4130e9a1042274c1cb09d214da45bc2df1179043e081810f086122c623c85f4914f19842a58caf1aae351a44fc64f18f1127e2498649093d1a6e08d869b0fe522662718ef0912b13dc52d4809878246fa284d1211e72096c8a0438196fa2e142ee8b8285bb20247334117a13640640a58e7481fb0744033825f008e02043778381266615b428480fd03de0b7408b8d2a905f137c26d84e11591061602f81848f5b1eb44178ed6911b41543df45fb827617ea43bd0751fe2052c72a42a5854a0872439c31510e51b5e0b381c3065e49a436b832690e70be431a83ce90d713dc91348638232356a3ccc659071b1914962404980920e346ba80988abb07b43cc8713204e15720aec06500c605720b7c06902dd137657884dd15a90afe15f8358908f10241d848378b5e16b4578482b955e2b341c28af290470b2c1ad40af837602ba406c3a11ef501c60388f748173119c05c47b190fe40923d6c091105e3fa412f8ffa8f3b1efc91e4755804200cc0984753806600dc6be8997076d1d2e17b8a928e9304cc3a3cd51020a065239dc43f087a467a379c6f3023604644e84735865e2a5a376c46515451ba649a820705451ade6d082fa8d670b8c0a045fb823205646e88bd48be71efc1b345ab827628ea178c65324c60bc4321459f998e4252025c04b16c6167c2d885ab16c1167e5b1859f16d90b9e24082e68b3f155c5b18b788b1700dc129416f903611ac3aa40e1809203840c186b702dd0996132855c8b1324d421142c78ba20b1a2c0c4230c7e0bf21d5c3ab07a5151e0e1873a8a67175c13f4525806a008c09744d989b2046c08e892089b3251c08c89d28917023c03782a7130111be28d8b72834b06947958f0d04b23c8a213c961023227b2210c1b524e90fee6b283fb1eae055470e43fb829e0524703434b84820f0488d42a197d2208a121c54704850a2e14582a08643122c41b42cf873e107a151c5d508410a061be82ce84cf06ec2934205840a04b417e42039db600e20ecc45f035e1ad20dcc1330d9d06de02887b0834b069488c825d2195069612f825b2189044e07787ac81730d84213404b95ae167c56d8aec801f1624757800f0371005e02183f30f0d004e02183f30e8d003e4318ec70bf6005c009800f09b10046142845d07ca15dc42a876726064cac3ce400f850a23547668eb3033e003c761845d07ca0042007c04b1d66067c14280671d9a180c46a800f04ce3b2420386b3135e1c342198ebf1d7a07641178ecf036e3ad2007c2851d9a021c05c800f1d8a0dcc23781131d920fe442a876726561d2c1224113810e17cc762404b9d66004c29585311d96012c04385251d89012e759819f0ea63acc2998ec90a623b2c29588d51d9a3ad40e8804b1d861d7423a8407247a13fc05bc37507a5012e22e8577182900b622e83db0e69005e01a85811d86005c22c834a802f162c2c48eaf0e9202dc00b8eb700963afc2c08ec310d6005c75b802d1d6216247578065050200cc15086ed1d7207441268a7b1d6a4e3412b834925223aea025c5811d86162475780171d6e0c1c0898ecf009621ac14080170dd23ada089c0171d6e160476182810b061ba405bc2a31d9600d404392311d89005e1518ecb002e03640098528802f00b475881130222) (ReplayFast.packedGroup 6 0x24f40e58950840b2f3c37482a30c7e0812468c8e303862344553494f86ce0dd41ea43ab8c820eaa49dc26f196d23f60788a8491ef195c47b462d8c5a23f2010c02f0041078e0ed81e2915f0f6449d4255873622ba104c25504de08223eac26f193915360d992ae873715341cd46458c8a2b32164c2c9261d1d4e14487d483470fb47a9402180421d4a0d0c0ed0341044e0d1811283c700840f1413981da04e249dc3fd201d24263258c8a8dd323b437445498cb61522471c93b0396253a421d16522da0f6c8bc42cb825609bc18988430595092e189854b040236cc125885780be1e8a1c8c16302820b8c17d42c385820c4c09b81fb0ca60e444c242338626214409682c104664e3c63c425584de238a050c5d701420b0a035c85700d60ae412a48d98c820bcc6464233826e07ec1198c0b00fa2364062890899ff3dbc2ce4cfd80be0ee263cc1fb18f223624c2c23d11fa1f4446c4843930a3b441a3407f80fe210a534c387070a29a2140c281104d2ee60fa81ff05ee2ee267ac641191b3b441d54be797be231c17f43ab85c22f7c1d5890c95b3134c29f8b18874b0c4c320849b09321f7203fc3a5072a2f7c44d807e93ab2b644ea46598cfa190c083920a81a719640698bcf05c20e945f343918bae0e424cacb2b14e62a8465f89948657058416f832a841304ac06983d304123232165c31306b60d5c1a382c1059600d401180ad254a065253cc63f05c20b8c4558db280b30164138c27114f1043e08781408b7b4bc41ab43918626194c0fd82c1026e23f413c4019803216f41c84cf1947e168c523414fa012053c7334ce58b46213a66fc31f04f1333e733908d02a23ea265dc41108260f241dc45b58af616d254fca6f144e2c744c78cbf153d32de1898c9c9953173c1c9844f1616103264fcc071cc13276095882705f6326e1d2839512190d1e27781ff03ea0d1a277c2f905fe049c486434789de243417d42bf818a030c0638347057d32661e4840c835f11b40d747a18ba213cc0fd82c5063e1e8413f4c8d83f2226a2a7c0250a9e092c93b85c9873a0b845ef44b3896617246678e84990f3dac73683ed22d131e6605823c98e7146c59d4c6383ee0d1a57bc20115ed3166099800e98ab265c2cb4c4d818e0b4a61dc29d04750e6e1cd8d3480b3016402e8198984f152c611836b1a8d153e100854e9837031c0544c1595264004211454f804a108c2c0854d0a9e2f7a23cc4790a79300628d8b54910322042af4bf7818636425efc12d17bd2fce808814b1cd92fa60308d76955f0b145574be7872a00e25f0c24122392f7e09280388fcb1f945784a5784de261241bc12b04de20da3f2ca1b09c61f92503c0a703291e663cc8af0906f2614218479994361e6456f883715dd1cd65ee8a0717ba1cd452b4bdd94ce0cbc50d4ae7a03a39fc0a5909e83cb079412942a1812a0a822fdc1c509be17ea0b3c16715cd2ef609d90169773226c218434f83860d3a21ec43d177210ec21c8f2c9773457c21f8f30887b3ccc8b8843d22c10ed614190d686df0dbc1da47258e4a22da5dac32f03960d3e1a788b6975b08e456e82348a4308e4290823495bb03dc03e4ac5a52a064a55ed0550f392a3611a887104712a26605819893674264739814b202d130e16584c2800b00145464985800a261245ec005117910d600284348b1300142c446e9800a1ba23a9c0050ea5265e0028cf0857f001415f48f9800a23e2101c005040524d600289348987001426148c3800a230a273c00509cd24360028f6491c700147aa48c7800a33fa457c005132d22ae0028bb48f2b00143ca40db800a036a01cc0050071226e002920490eb1fa41688bd5022a29d20e3c1c71bd10c9e32987a8837b059c0de89b3064d21b6329920c90af175c053827c906b473c8e2850d20e11fe65678ac515b91f760028eec8ee3366c6ec87c28dcf498429c466b87320f52277c005024e3da2002c0050dce0c6437392270cd613bc373458589a6296a2a4c5490b091dbe1af829281a3034417e40d38256034a398c5d310e91b8e34382fc8d37052c0a28b9a8d0f1904218453382560f4a1c6cf4b09ee337a0c8c6490d35034e49680d18c820f4a00dc0ad032100161c6801b0a66034c45783170e62034437180050f82215a069c01b0d0e034c18b86e78a662432343c533071a13ec486465983f624b2299c38d09a61f94436438d98e61dba037d1b921fa15dc8ce406d9512407a035c0a70a65009e32b838c803701bc036806b004e006c32c81350d9d1966037865900da01ac19084f501a519a6334901280df01bc335c8c718b20454067c7710fe501be32c80cf113601b4035832118b213d409588e303963f5c455806d11c6072c7eb806b0642134c613806f10ee2af432b866b0fb61a1c3fc84c924d51966067889b00de01b40358005115e19641be87dd175a209c37381c310ee3f5c41a8857157b0c1c55e4bad80da01ac28183208fbb1cc406788af18b20454002806d00d60c8426986570fba0b5c42b482782561ef61e9864105f51966036806b064201b40358c590cb21b8c25788268cb3316408a80cf115e001442b865909a61ef21a2c5430926196c1c3902281a313dc06940cf91360344067806f00da01ac1a2876f0cf2238c43681cb10ee0b741838fd69743141419046058bba18125c5c4c9208d)))) (q (q (ReplayFast.packedGroup 6 0x11562bf8ee8888f12bc22a43998a1a3a8218ad0b107ce42b2147c921049705447b041f9942a0a3c1ff83f507f23a220c2c1f9030a0f841f9919483f3462473b83e7230d06ce0fc8e2c815700d41db405981560c4c02c8b9905fd02ae18980590156049c411807c822f06ec29e405981563bcc1cc824b00b20c540d984ff07220d5c29e80af10ce1e4c3aa879f022d06ce13788c5104d0166055824b062a06cc1ad82ff00b206620d9c0ab024e092c18a835706b6111c138819503663f3a223c31506ae0d6c17c863b0ec209cc9d381948497092c1cc43aba07a2a6c714439986260e44190432384de04ac3ee42cb906e0ec20f4c0d904a207a2147ca47051e0fc41f98eaa851f3a8c1fb91ee849702ac165850281570c4c0554233910638b2108c581025a16220fcd04107e640b20c2ce7907b639f2055c1850156208c46b4179948224bc51c88bb14a102ae0c2823301560be417f880b0c760b840968b95058605e41cc85c9064617620bcc185049602ac17c864107aa13dc31d8b9505fe04b431f8233047a0b34211854e81572534119818502f2018440581f90466202c0c2824b02f201842238823075602ac2ec8b95042201141474447895e0bec405863b121a23142238b9482f30614119817907aa202c1d241798466092c0c287bd025a13dc10081f510e6012c1aa8179172a153e2a7896090e706140fa87bd025a237c1618201095608cc439823b057626a419b896118522e52439c21f06b5153e19b84190f31092e119818504960be417f82e1101604b4161854f04960be40c2864107aa28a4282454f895e0dac43986cb0fc9059e4cc896f12ee26740b3891c84973bcc548854f04961374100804b12da3aac5438f0115c52a3e5478960952306142a784b503fe07d44698a9111be0b0c1b586cb15e12a460c2854f11be0e941ea44dd89c213720fcc1f9073a0b0a119c2330309153e282824b8cca06141a4824b0a9d2a3e19b8418950f13742f7879f23f125b64b68a1589c228524b6c4dd12da147c8fb42c3921a0b0a542c22702d929be319837a94af295c2ba857722dd295e872857321e1293e820902d087e3b924e5caf916222cb44e58b5a949b10643f24a47a39a471c1fe8e8a94530c54547405f80be0eda0c2cef3030928668ab9015060e43b250bcb2907062c3a0c2c1851e3a2cac24f895e90fb115c43e418591a6061250ad1cd1d560fcc8f74a01806a008c09849d58f460bfa4d4c5510b3a20b41bd47bf8b361efc91d879c931f0aa4631496d95a6146c56a44b3807e00f4007435584760a941aa4419896610624b1c5a90b5e2d924b0c5d91a4e11424a0c2f707a602dc319863d06ce24ae1108d4692032e142d78b7091af2c0403e812d05fd1d566438754918b12bc3eec39911ad0eae1d283d508620e6409283ab0fb903f60e880fd20051bf64ea91f9229618048f7424b84961bf23cfccab15dd1bf637e8d110bde2bbc65583150722406477482670afe460c1a084c922dd1bf627b8f5884970c5491386fd04951d56739917907ce45b237ecd110bde3ba46888315072215fc1a092630c6a0be417d84af17321e7a2c2c58516b9092e77482331a220c5494d83910afe0d0412545538c7e0dea1a5c63f0aa2154c161cbdf05f5092e161813b1ffa40341e0824a85872804523834b12d9092e97389a8830b06142698f590d4106160c2894106260b0c0c2850311ba092c1c890130dfa16bc09d8a408dfb1bf409d8a2a8dfb04ec49788c514810b0e0c2850306262374596896102363ec43aa82c3136a2a441298be0830b0c541c886fd030a219c2f78cab2032461418a8867171e04ec50b85a1142906160c286fc8f3f24044c785dd0276292a0c2c315072234445c7922724c618d417c82fb03fe04c401a818506ce258c4c7849302761e7c24f892a931f405c80583df2019258e2f789631b9e16bc3d9918492c717bc3d99018918b046c462493394de09044c746fd8dfa2bba462c38712662fba37ec963165e23143b985e7062a2e3c931863505f207ac37e8b6e93f32d7c0e289649283250424f8ace93ef04ec51c49858482264a2c2c51b169115fe06c933a84cf06ec2bf82668a9f2ae42a78b830b0a0c544c28391202604ec5274985862a13e4339863505f6045447f8b2a92a345bc87885772309135626a8b1c91c7135459548dd8702238a2a7cab90a9e23742698f588a9f2ae44a883130a9e26148be454f95d22dfc45f85a90a9e092c5ba498595d22dfc2818985117e29341c88bbc930b153c6c38b950ba62c3c240917892a32e0418a895110ce17bc65583910ffe28624a8c31524c618d417c886712a125f6643884292a30c544a8835b06ae08b41e180d712fa0d04643497d96b212141ad82ad1af22832102c9f9095e081242bc85705fd187632485670bce0e1c2ad861d150d22ee0e284851175254618a92271a220c5427b839112a228a4565813b16460f04374900c92a30c54339863505f6045447f4909a0324044300900684fb0234044827c91db125c484420785aa3792102c8ed040e08144fb8f5f075e243246bc3ab05f50a0614088d6927b07144be493583860a8a094c129024624d2302c4850c09238e2f7917e82b7056c26845238b9a148a0adc15b0945006e977929502c6030c00d453394ae14ca104c20104111ba63c9853c8547) (ReplayFast.packedGroup 6 0x13848aa40f9802a04c419f84f701f20bec171814111a63e143ee40f9802a13dc09888d3067e058c7c282dc802b04c400a80c10ff61fbc058cb9105ba2ea444540158262005409b86350162059c1e780f882cf13fc058c015026e18ec0fd86410c6a10f4170885117be02c41e788dc8163005409b863b03f6190431a843d09ca081409b813105c605044b0851f1171005600a80b102cd05e658c86fd1709059e098922701f32c642cf40b189fe0056098833f002a489c0b382ff05f607fc320863b05c6243433580b10282137407c4167802a04940b39287250604fc1904167825a049408a813102f20054913833f11a6194c0b381f505ea231c44d87e50cd605040de832122a61fbc11680c70c2645641558c0707f20f942c3919682cf04b40988015244e0cfc32982f90422190431d8635121a0f343f780f703ca19ac0b34211825a049408a8131067e234c17c86410c6a2434931866b037a0c849d0852d14fe2cd451c8aab0dae254a00ac01504220bea00ac5c903ea07fc161803502f204c42578015250e02c494185cf027e113c4b08b0b12f900562e482f503ea07fc1618035113604c419f81790ca600543f7822d0446031c30982ab180e0d2c4b587be802b12bc17a8035040204c419f8653028225844be837306ee0054321896b0c330b7447989b28b930be4108c63524c614120bcc131042207ac0fa820103fe226c16180350b921fbc11180c3027e18643358179244e210a0bcc33f11a612d43f284dd0cd205e230cc5c90fde08440fa81ff05861f2c111820103d604c419f861905f625e45fb800506fa22ec424873511e648e2421c8d30fca012c8bc8af91141186606187cb018e07ac257861912d62fdc1a0833f1176210c39a4619806a0cfc62a85270c3222ee8ac866322ad186645d87348b9308440fa81ff0586172447a83208b9308440fa81ff0b921b3c0988211040207d40ff85c912c2194c25786190c5e25ac34085d912fa24ec60d834092d71984282461984220bd4098820103ea07fc2e48961113607ac19f861905ba22ee424884f11e61f4e2a188de8c33194c1a587d28b9323d4161421182620cfc469865305fe0be409686410c7618d417081e5042217243f780f7018a18646058131096a13747858f49130517260b18320879b19042e483d484230be45e782ff095e0f343f78211117506f60de8840917718ec32986410c6a07943e58c0b018605dc098833f01ee2fdc45d890b921616148ab48bb85ca22ec2c28ad6879b0bfc25782f905c22f3c5f3821105fe04c40b183cd12c30cfc49b43cd85fe08f40988163095e25f41e6834112bb036462643cd91ae12bc4be83cd0a4e22e619f88b905ba26cc2c285af109124ee2288a4512f910f632987ef181603dc062843c926f1cd416e49218e6a4552479c84f0b4a212246fc647265103e617d86350c82194c36787ef045a088c0628f490cd203e478f896a8d3f1a7c0a04843909e21242d2884291bb00d40a08ba091af035406182d28c3308745d641678fca13747858f4912f6059c30c897e918b161450c8a0f146e37f451948bb90921cd442085af034922865bf8dc916d9220e6e49239160e29ac1c48b228cc7198c2c243c3822a1f62189c563166104c6098831306ae0d6c08b83c28723234c5c242bb86da102a098c31302620aec1c8835b045a1b3a3eccb83162a2cc43ec8b7082630c4c4a6813090fb234c2c0440f946e24dc09d904a874b17745b242a18476164c2074131862604c41ad41bd92ca27e41508b1482630aec116831307220c841898131072221f418982bb00b224ec280851f0402219c11681bd074921f618982bb072208b418989b288ab0e4c20641bd8cc622e2098c1bd02620c4c43e886708aa02ea43ec2bb11be04c4463831303f6080434f81f503fe0b0c1168501064106f615d822d00b2104415d81bd04ce4d9a331c66310161684639480b8a362d02331cb550b422d3a1d2c585117106f618982bb03ea07fc46f81310586140443384d3118e07ec100869f08aa48845ab821f26ce0cb452b8a8b164e292c5a081bd12b904c615d92d7045a237c17a81ff00b2194c01a8131074a0e544058a5b0cc6103a405c2bb03fe00d4098805909f2237c1d283950ca60bd411692d7081a198e1e487eb06ee198c00a86428fa7070432142bb8626253415d458196be146c5a542bb86260aec1ad44ef834a059c32b86670fa637644d342bb80b2160449d831305f20aec32982ff0c7618d431f82e111be29ec27792630a022c6446988dc8f4717bc40545818626237c02c82bb00f20be417f87a3193619042c083d490e71fac205480ba3f219b41c0458180b20c4c17c863524c6237c15d82ff0ca618ec31f82e114f613bc53c85810b13234c4e9458180b20c4c17c82bb0ca60bfc31d86350c7e0b8446f8a7b09de498c26985ef0cda1622277c3c915090aee189823d00b20c4c17c88df0576202c49d84ef0b0218d493183c90a021042405c05906260be431a92631016215c280841290170c4c15d858105f20b8417188df00b22f9c64d8c988fdf2c0403e805105fd10f647982768113023c044843d11411f763f790088f7b2c741c18afe8f2726942d789b48eab299454142ab8cfa0034640887c802b003418282ab043e00522c4c3812309160617c823905c208722a7c3b11499)) (q (ReplayFast.packedGroup 6 0x49d203fc015104e140403f416b816205ac1e68d130c5e498a1e6c015026202c4047834711a60db44138f8502d626bc2e7833f0a0e2c646ca8b9482d700540478347006a11cc2fa81f7054e05ac3858b9482d749d430440b182620cfc00a80b102d62e3c913926309a618cc31a86310cc204dc17c82fb0d3e07ac0fa81ff022a048409584ff079a0dec1be840905ba102e4248699109e124c2a1888109450f361a3923b019617e21dcc1150b910b2e16585a282d705ac09b81fb05c20ee416284f30bda28921dcc131002a199c41b816b026e2c6431f833f11d2179420883b91e92234c55f43b9950a29b4272416b82620054333883701620ee4027816b03ea08b446982531f0a2c641d9c33f0cda450c79f825b225105ae1dc8131002a199c0b5833f01620ecc1e6837d009e01e441b82ff0d66045411388d300362c64334866a879b04c400a866702d6102c1d943b982620054333816b08220ece41b8b1901f6167c1d883b282d704c400a8667106e02c42f2841100f2013c03d840b06fa1a4c35981eb0402088c1dc8371163204c419f8655079a46848d391b102d63cfa1e6c3cd0ac119560988015106e0cfc0b6859b00360bec32a8669022a209433546b38262005441b8b190cda08d40ef8f0a8d270a74169466d867e21048d091a71e7e10ec4c645e58262005433388371632167c36587cb0fdd15864248f850bca1582335c5631455199e00a85050faa140215dcda1026d02c60588015011e0d1c01b8f6f09e604dc31a8bfb08e6086c2f740b1802a023c1a3836d104e04c405882f905f6080408a8667244e07ac58c82ba8ccf00dc129833f09a6172430cc3950fc626b447f860b932a28b21cac6470729172647f86988b47102c1d987e48577234c3ec40b18162168c00a808f05760d1a2d1c015011e0d1c058836d104e04c441783b30b3f0cfc49040b18c6a0054047834706da209c05843e9965e1ecc59543dd90162d521d9c3b307d20f748e583e3237d0ece57083b3238e0f948de43dd87de0f748ed44ef9d0646ac1f3919a89d7089c4bc44a780962d8a207c4fd1632147c2c091ae857b21247c28699081e16c41c384a70ee619dc2f387db1272199a13bc277057a2c8224fc8d31ed9122e46986470fd21b045c18b310b122fac58a440f9f0a13ac34c43958c9234bc4998b1c847308f434982388423084439a438391a62df216fc5810a3e3db48954027950629045b482df004d0c968c59129142e09dc49982bd87060e1c5814277870a0e1c57a40a990520904443402795060c944d24015802a02a433c8027015214fc46984d304ed0a6689d915921c2454c008914e84ef2cc424f896483cb234c0a7c5ef03c903260a7915481530af413b80c9004e1adc0fd81f504a604c419f81ff02c60e5464f80a905320b741168cc721023f6477d907704b632ca14cd22709a60a621cac201026207ac2f78163067e147c45d83950532122c33184df081d13968be866322f5122e424884f0a86168446f42bd861a09da14cc29905c909de06481fb02620cfc100802704ee1a7c1908b19045a088c7a486691416127c49340c9804e005417f82f90192275214cc49f0d3109de0138500819301e40b183210c6a02c6931850080ff2c648aa4027802a02c40fa81ff004e01fc06680c909ea3c5203fc89b00fd009e00a80b1053204c40fa81ff244e0af417d8277004a009a13bc89b04ed009e19f802687f344b48a2825b1e850f364248ce51f090e5619f915910921f4c42742bd8c820bd421842998262005427c833f0a3e234c7c2858122ad09de5ef839507a902c600a82f9016204c431a8de3067e3c8464d8025004f009c8ac41678a3e16044fb901e804f009c7c240b185f218fc17f801509f212bc0b18db30162059c0dec2c509e64e3c11a416782620cfc31d886d11a63e1416e91590fa2101c0b3938f044e09da0b3c8d302da17bc14c40b182620bfc00a84f509f212bc19f82f905c218fc320811501624a1c203816711d60af411386130bb6234c0de9159004a2f7c1bd841516e200ac5c142bd85fe0be431d81150262194c0b682350c160cfc46981bd22b20a6652b8b7c82cf0054058840700f64a1c17f813109ea12bc27c84d305f20b8431f86350c822f3c14c81df044e0af40b3848b06f613bc0128be682cf147c19f8595121621247c2884f0b46059a15ec2e10c7e18d406a80d70436087214cc2f905fe005427c84f5026202c4203807b02c612bc26982e10c7e19040b6823511ae0b4c06580d917be149c1bd8415067e22ec4628f85109e169c0b340b185fe005425782f905c202c406080c517be103411c83c9043902c617f84af002a04c419f82f905c22f3c14c840d047208f415e821d079202c45f34299826208e411e829905a50d2e1ed918e85870f941ef918880bf04ec528401580be1fbc737801482cf19b47c240f981aa235c41e405f80be0bec0b386b307f5017e0b380f902620cfc02f8b8f0402215c6c18b6711a617bc7c283810d4246ca02fc0f91402059c02f922705850bc68d091290b8246ca161c7e503f2059e16182ff05f6190431d86350c7e0bc40b342c382ce0c340b18b8f02620cfc49b833f0c310846424884f11e63dfc2a1855b12e60e1c5348a1d065e2a62102cf8503cb0e048ad41678a0603e607c8131244e234c19f87e51f0a) (q (ReplayFast.packedGroup 6 0x25ac1118141019102e6931881d0c6a37c2058c03704a604c4469833f104e148c40e87e51f0a2dc458c84fd231644a41c38210804f2a541408a210f2d004e03f8131002a009c07c839b00260df4191839301720aec058879f04da16bc2d28b7a8173213c42481e50b4a1cd2009c07f004e0e6c07c813105420b7c00980b184122dba009c13100fe009c00a803700d60e6c19f88270b160a841ca80f905860b7c2b385e70fc61e044698381017202c41e3832703d60bc4009922685e32d845358b76817310dc28f82f1233246d48c6912b103615cc3a78b3316822d5405c91fc85e316141ee85dd17490b7e1cd833f2372198c28f91b6858704c419f839b05862dbc104915a8587209c01b806b0b1604c419f82c30f3e0fa41c3918f224616942d7868c858704c415dc33f22b50a8600a8827004e0e6c07c8131109e212434c85430c8e196c26d849311fe0aec90a426d8f3e0fa4417861c84232ca44c28a7084130e945b5406b83f601aa0f2c8490c8e3f8c42740f9804e01fc00a855101f20e4c1e482c310320a8207cc07f004e2bdc00a813111a60cfc18687e51f0a03e41b58827163213f45c28b710b5e46c207cc59d19420be410f84e10a0a450c8d991b10bfe2e12013c03702620cfc104836b06ee36cc136821105be009c0fd832703c9009e01b820906d60ddc6d9826d042204c400a807f01620f1c16f8827067e094c1ca802716de2d3c582848301f2004c209804f23121cec79e40f996c2268c506402782620cfc104837706d636cc01b826d0422005403f80b1078e0b7c4138253072a234c01a837b004e0c9c0f580131bc618d417d8141022a03e424583cd07121fa492b82f10b422c32178ca5f16b903e6178901d1702168499b4013880e03e42938663234646a48db8e81231a17f40094327864e0be21bdc13111a6209c058833f231e46948dc83810ace179c1bd8de30c6a0be40f5888286f7101c11c91ab03d610e458342df802a04c4413869909b60b7a193c6350472101c6f142df909e196c4138699092621242e488850577045462e421184da08241bb836b1b6600544138131067e02c40068375006e01fc10882bb026e07ec21e42bb867e094c16f82bb064e258c5b743278b5e1694584882b16a611fc8c442bba31e46e45b087bd19c60fa2108c131042109b6104836b002a209c098833f0792234c15d87e5163213f413642bb87920c9a136cf851396469a104c03700fe0054104826d06f60f0c15d813703f618d411c84091bc50aee104801500fe09b41bd83c3006a00dc01888ab06fa1f5415d8131067e094c1e78de30c6a0be417d81eb028204542058395081e1044116848b16de2d3c26a8b61074a46b43019146891748dc2af8afd0a86238c5a8440fa36246cc80e82f1232e15cc99b440b8d32136c20543cf806a00dc104803104da22ac129801500fe0dec1e1837d0faa04c419f84d3108e08e40f583cf072a368417d81150ac60f321e7c8490d32213c20586470a86157c249865b022a1e5c41c82fa878700d401b803111561f5409888d3067e3e141c0802703f608e4204840e86f700d401b8209006209b44558371002a1f54469807f103221fc17c82fb163207ac1e1426d857601fc161848b04da12d46f1426d802a0aec1a582f90262082409b807f05861f54100848b05f604540f584d30b9209b43db837a859715d42b990f484db0cfc01b8253072a12442b5856714621a542f38b27153e09b459742c38aa229bc2ca420982620cfc15d800d002a234c03f83cf059608245c78f8507020b0a165c01502620cfc15d800d0596194c1d8812b10a22b0a272c0c510790f3e3298ca1112e04dc56142cb857601fc00a882706960be410082cb091613fc1e784b58c6618c41bd42cb8aa22064165448b8262234c1c08f85006e0cfc1a5813704a60de67b6912e869719042a942df867e1e7c24591ad232244bc5688adf19c610e453089868587141c20742bb80fe0de416f8819058612d415d834a852746e48cd90cf052643ea25ac36d10e50d2e1b6807f06f20b7c40c82c3081a2e3c01a8141002a209c269834a858701fc1bc82df10322e3c00a836d104e04c4161443d8c6a10f411c42c3882a0cfc24582c310921a6442788f3070e2022245c735067e1e7c5688adf005646441c48ac085bf00541b683790262234c03f833f1f0a0b7c6d982a1070216248dc42a186da209c1bc859d10fe165417c85010446087c150440f963246ca013cf850c8a122c013434b8a3e04c419f817f009e066408a85c90696198c8cc91a9231a46dc7a085730bfa10fc584434b8a3e46e48cd91ab231e3d0c8da902100d211ac04080e50b320f742c281ad0d62178c35a42c386960b0c8c383f123290d2e8cd834b23550b7e4138db3059713f4165407f802a01fc0b5c331068d01fe03f8477006e098c0b582df244e498c31a866105f6301c2fc81b718750b7e01b8f6f09e604c4469833f1f0a0b7a0b5c07f006e098c00a816b08ee103c1e492210476101c913440f88ee0d04193c36b104e13fc25a416b802a01fc1b5882702620cfc46985ef1f0a0f2420740b1811e0dcc1a3407f82620cfc058816b001a0c9c03f44a3a32e469c1f291b080ff01fc18685ee879b15ac34a860a80ff04c419f816b001a02c45ca88d303ee3e1403f844d002a0cc41a38195006a) (ReplayFast.packedGroup 6 0xc429981788063004c18b88d315e200bc035808903f600c437086e305fa18d431f8125194211e410d403180d602240fd80d100260bcc0b188d3062e04c432981f9083212ac19b833f1f0a00342c3828d046e00c44808b61170500c61568419066e09a43e7890103f2134c0d9805f02762844018892f03860b9a044c02f00d6234c009831702622bc40f28089067e3e140be8167030a04963ae853c8113004c18b81310ca60bdc179812d024a12bc25686cb06d60cfc7c2808902fa265c5ef828d03d248f20f2c013062e234c578802f00d610640f280b7023648f20f2c06b0262004c18b88d315e2106419b833f001a25040fc865305e604b4255828d046e2a3c34041bd8f5a051c2224185920213ba035c013062e234c281813100260c5c3cc806b067e053c2768b3082f304dc3cc41678ca610c436586330c8249c43ce41378a0607e208dc4750a7902c609d8a54805f004c18b802f0a0a012c26e87a2805f004c18b802f046208bc11480b1023624b4299826f02da0154038411b98160664028807d0a0e234c3e58178816304c40098317005e08bc08d80b105fa141434340b18fca0cfc028807d018605a428284dd17ee02c47c2852d02cd02c619f81370cae02c48d8411b8fca0cfc58c850700d6427c8d888d1026e046a03fcb6100fd05ae14782331c2504de2d985b116dd048609088bf0eaa1e4c1208f9f20ee05147ff41219d06092c851402f80260c5c282802e823716bc36a402f80260c5c01781210262004c18b802f023602245dc412182421dac10a8f13026d053e8d38e7f07fa46c209bc7e509ba1b2c1b5814117be383a090c1f90f3100be009831702620cfc3f288d316e23e145c285af005d046e19f88d301123e1446c82fd09ba058c57340fb967a183207cc8d31f09032e02a8b9300f9032620482388173234c4dc88d317062a5455f8cbf14a902c64128f84802b17bc469833f00290226469891080ff0fe4368406b85ca1a6408d82bc806324a45118547141100be2838b19236100567c284a6802704c4329802f11a60cfc04480130f5218bc9318f8502fa08b428a4013811207ec00a81ff002601fc0358198802704c400a801311a600c433c8f85011208040fd869f067e01ac17d8197068e0f240b682230fb901ae00a8121002602240fd806a806304c40098015011208040fd81eb1f9a1a7c064803110d6498c31a82fb022a02c419f80b905b900c619f88d300610326044820103f6005434f8fcd02620cfc469830d00633e14018812b15121f72044c015002600bc32982ff05f218ec3d486530c760acc090806b8a7a38c42108be480630ec43f285030d420c92017c031002604c419f88d30bde00bc33c8204805f00540648347032e0454017801d178e09bc06680c10262234c19f803107a21fbc07c8b8f0ec20edc06580fb00d6061404440fb8efe176207ccf85067e053a064c13111a6004c06486791f0a0cfc018814e8197212442787350b4a02c410380ca8193032435b801301922e3c0988031002a045409580b901f20be40f580b1006a050419f82dc81f3368406440cb8d32212442787350c920d12064c0310bde04c4469833f040902e673787ee81631a644248735070e102a03fc271015a013c272403182620c3400a807f002a00c417d812b026e0be444b869f02620cfc186865311a63e1405883bd06ea0f2436d86a10a060a34334808e816304c40188137002a0be405c8013061a0bec44b812b11a63e14058833f0a56194c0648223053103260be8455158502e610f859d0f961a4a058c33f0fca1a8428184a280630c3400a8131006201fe1a38027819a032c46985f5004d00c61718141061a04c401882ff040201fc1e480b70d42140c1fd822d016101fe01882ff061a05b4111807e8063008c171814105c218fc1868015026204ac17a803106d60f246d986a10a062eb413180b109d60c82018c015025600c4170830d026232840b682a711a63dbc3e5882d1f0a0d2c05c8a7915ee10ac350850305a62e241d940b9994205b4153882d06960df400a88b100260c343e582e105ea008c05c87ef081214ea05cc12b0262234c3e58115047a1a4c035854f1976134c18940b1867e3d2419f917d22aa3e1442485ad1132283a047c8d314a901fe09888d31f0a0b8c0a0833f0fb9004e00a801302d5009e012808f011a0cfc4828f8516c1004e009802703f606f2013c013004e02e400a87d5026202c403f922724c6134c31a82fb022a0cfc01b82530c3102e61cb852280ff0054098833f00fe009c009803704a602c405c88d30faa39841ca8b7101920df41b6836b07262e2407c8b7d0a86159c2f3855b0abe15cc8c991251e76170412e89b081f30cfc1bc40c9802a04c403f8013004e234c3ea8b71067e02c401b825301720f641ae80c90b9e32a4309844f045a089c1b982931abe2df2064c33f072a2dc454a8b310fc626b40648389093e448a064ca9d1446262c65f8b0e81731f5401a83c910fe167417c82230282140406440b1802a009c09888d30faa3e14913926309a618d41dc82fa804f004c013813709e618b43d040278262005400980b901f61f9403f88d31f0a0cfc058837d06d60dc407c80270c8a2dc45be85430b4a2ec2013c12b05f6064c16a816116e22a5432380270b4a3e844d540f9806a1674650859505f2))))) (q (q (q (ReplayFast.packedGroup 6 0x7747b741ad886e10fc871836d085d037687880dd21be41d407b8e550186132417d8ff081bb020403490e908be0bfc06e828911fa1d8c35a86f9035a0bf217cc60321dd044e07a80f304750006876800102262c2c87341ab835605447cc41ab80e6030c1844113a1d2117c06181130ece1d943548b33266606ac86f80f501ee3c3c83a843b07760be2184c16910ed06ae17f90e9050e43840d58f0f0612438c4778af31ca90c2621285990a1a05fc2a6905c835703cc72a907502a221dc9a38f9882270bfc87480dd090e10ec78780f50226437a000d0e921da117c17f80011e1e03cc07a90df0226395403190e908be03743b186f910ee4a5482e413f85fe044c8744001800241d2089c85521dd000604090e921da117c17f80c50356044c03180011caa03dc86f830921ce04fc12b825f04b642e442990d68613018c72a807b066d06ae17f90e901ba031c3b18487087e10ec87190e703560cdc875840502ae395217fd0e9018e0f6417f90eb07de0f8c871877521c90bfe87480c705fe43bc1f881ab21c50bfe87490e507ca43ba17ed05d252a3fc217cc2f910ed0bee0a882f982d23e6217acc49188e1a02179cd11058e1c542f7800a84ab1984281408b940e022c53a810503fa0952178c86524e906be32587e30ad626b40d742e385b234b20d7c691035d0b86324856a8407137c101423f91a6251a036c06d16f1078e27084cc837b12bc800416587b208fc7808367006a05041d540b9817214ea059c1650166004c10689e9138626f44eb89c10cba192437f87ae82cb059417181bd00260b840bc89e913de16844f1416585c6089428a822905e2184c1538165043a078c20642078c8e081a178c2f105c6089411484f90c26059420842f1837a0b82171c22505c6004c50f89e900260b9c2d289e285cf004c4e442e3802627bc4f485a9139107ee0fd89e0837b004c332831b0167234c171405f837a02cc02f42e386320b8600989f085bf234c2dc42bb85760b7c1f683e51c850b7e85583fd1c810b76469857b0b710b5607380eb1fc10b4e4698a50858719ec26742bd8a96198449540a389760c7200ec01d01450aee18a8e488567440c25e8ff4854711a40d142a18e8e066214cc2a3038a24d45544293917a0f4a147c01306350a360ee8013041509be0f6826e801b0cfc006428183da1eaa13bcabd247909c6325872a84df004c4dd426d89ea0b3a0d1c0e9050a068a131c3ed0b6d094e078928f0eb6095c21b804e8293383c41982530292054c70b425390663804702406d930201b208dc11b0f3902ae00f80aa849734341eb42419f1a390c0a38fe0847f0d041b380c70e6d02de05b83668467201c7d24005913600142048430843700cc00f820a815302a44824215923e42c485b8601211104865b48121179508463f58f01089d07d62d481f48413097488a42078c92192c4e742059186114a101cb872709080666385388167003c059825f1f3902de29280b683ff046448e41fb93da16844f341f7931207b44e441f58c0a17842a4405d80ba082a0f4c721127e0b3a0f0c0a714ea07840ca41e5a5560d5a0f0c1052001072631787c88367040c6e041af898e34fc4f94197a336160c87d41858a8607b446f4179912249b20bbc01303c105d614a81ae82df0f7c0b7416781de106a070c19d01c1053e1c4838515a104fe0728ac8825318f409483d28263193c502400b8582002a096c0f704fd049e56a848115f5049639a83c1109d025604a899282432c0c59c841d16d1034e32f865b1491034628e88108197032c11b40b99e8a14da051c0c100f9028613b87f881133bbc738800e80ff30b4628406b828a388202fc0b31f2500560e58014806328fc2d38a3c802b070c48c40138262004c00a831701f10056098833f002a004c02f85d10061017e469813100260c5c54a8a550e4a02e2018cb9502fa08c430a402783961b9a00ac13100260c5c4698f85067e005410080310bde0e046ce805f0baa009a018c01500260c5c098842b00bd009e54a8abf14aa496c2b587390d2a08fa00ac0150262004c18b806b03f601fc01380d30c8a234c018407f8262004c18b88d31f0a259454a8abf069e2952038d38f19fd01ae0988013062e017e46989b9152a2e1455f8a551eda0722018cf8514aa496c38f88b7152900be2718f26802b004c18b8131002a004c18b8031181608c4114802f11a606646058051025601f43e5859d1a2e1c0c350850308a21bf45768b111b8a2cb2017c13100260c5c018822f0452234c0178f85067e2bc460582fd05c625e40fb8177027e2e344a48fb920420514851402f8262004c18b802f006208c4117822911a62bc4605805100fa03140618f090f9605a42ce8071014210b429f844716e22c543d8806b0b5e017a035c38500d501c62ce88d30ae23e14128833700fd01ae5278cc100bd00c60098317026200c403580d103f602240cb82fd067e1f9431a863f11a63e1431680a300e20612051c02301460c246a340d18062004c18b81310ca602240cb80d111a60cfc3f28f8502fa04940fa81ff15863f340cb820302ea4bbc090407f920201fa092c17d0ca60bf467a8ac281a304c4009831711a63e1419f87e50a061a840a7408980d600c40098317026204ac09387030a061a84469833f0fca3e148d88e7f07da465a035c013062e) (ReplayFast.packedGroup 6 0x3dc2194c0030d2d0c9e00186c68647000c1a1428180064e5a0fac0030a1503ce29e879501e505964e289c682b7056c59b88d31696059452d832682b7234c5a5815b15a607d40bc8b3b002627640b28a3514b22d047a5838d0c6604541ea8bd506fa1c5c2f38b7305022d24557899a83eb2c5c009877d13b1059600989d9146a234c5a5815b15a613e46d2415b82b6234c5a5415b82ca004c4ec8b17023a124c2708a3505ae197c09d8e4718661c64364877b0cee056a0b2c16506462a920b2c165166e0c64688894d16822d240fa8b448647059451a8323166d0c9e5528a3506472ed453e416584d62d041e084e1146a04ec0b2431584b6097c85f42f785ee097412f8d2885ef336412d8cdc85e30d643a042d19b8204ca0f3c74b05ee1d5a0f1c3d9102d062e021833482871d0418a408793b627ec1914085822a09c2040c44d032a066408281bc8007234c00180808107047458d40818102020c043808511120ca439486950ce2241c2e586170ad5020644e8889065e21ba001c1e3121e296c27d84f700b202040d58087010a000c0a1829f060a22d4178408183c6243c52d84fb00b2062c4268a5b09a6020c040811d12ea1fcc40287770d16232a0c5c1e3121e296c27b84fb00b2020c040883b1002062c42e400380061d820f1c8e5121e004c0f382d1010e47f43c286c51a2223ec1938087092e146c13781e310b10c9e52d808709f209bc42e42d185a2021c137883085a3021c0418bc10a2d079e41f8a5b0106021419388c109f2229443c81e70f6a1c9c39481eb05a2189c33884c7022a0ccc3d388cd0fda2322199c087010222cc23f844100060df431543279a361ddc3488e4710bd0c9661f8c2b0c02312a120c8d30141059627b810f02ca40c2079c5cf0c2101f6079807c80ff01fc120412d981604b403e432385d2276a190cc2f18621a020ffc1ff12cd0c7646989b8862b36e418a864284db019c7a641f98d963c040fc4217802627ba01bc367068200dc2f442038b42169457741218026276a002c04b022a004c0c1811d063a04644698325000a04840c9816103522d6c1018b4682432df42d080130de204845a684df042d04860098b7d0b421bc413685670ce2048210bcb4d10b62ce2018c0310b5a04ec6784031827600c2002c0130306047418e8119022a054c0a2815111a6012c1908b7d064a0c8c562804b16fa009419380790812101c0028333044e085c11485f1200e40444a2860316d90c8e218841f1b7238a4809822906450cce28f8663206615dc7fc43278a3e198c715432592b6255a190c32115450c8e7148ff7080a15dc818432189ea043c6c08e2884db012c136831d91a62c92089c1c50225005600a893d122d01ae03f83fd07e201ac70441fb83f61db412d907920fa13247e9431b9fb638fc0a38f868507047425241d38506074c55b40198032107a189c54b06250c5e1998bd4862b04340a040d38cae034a15fc8d313d905de2c981768183030415f43138cc2309c211430d8c9621d2184cbd71b7e0f846d8413f81ca04fa17fc967023a264a17ec13b14050bee6ea8dca85f3369c4dd41dd83ba25ba137cdb51b4d09ae3308f4a84d313ec52d424d849a119423691d6849b474c23391e68417051471141fb9e063bfc2648ed28263173430a8131045608b40e088448263173409840a991a602a20eec26f1481075e0b18db907a507560b18ac481bf34e41d480df025106ee4a38c58836f06ec29441ad809e0a820d5cc0b054104be02b8105031e04ba0d0c0370046082a0c1c9dd03f50606074824700821bea07fc0ff0001042688591f50b06476a080d10d0aee477207fc8f112a10386062829d205101a621981a10e090126043845b0872488a016c10300a206b200fc36118d61a9a00cc133025e04241ea4001a0ea00040d58e55003e3fc40a6814521d63e640db82f900a2439487190e906be0f6c22e801301de43bc034905d020200647878183087e04fc2cc804901c200b429886bb092a437c2df887a8033007c7f881451f3206ac72a80510002053487582f921c643a40db90e506be0f6c00980ef00d24174080808308ba067c032801901fe00b600f8ff1028a3e640d58e5500a200040a690eb05f2438c87481b721ca0d7c1ed801301de01a482e8101010643bc0328d05045a42e40268cd70e8a4ac4265802d03aa075c32d84c5242900668778001086e02b412b8181045a2cfc00c90b921ae0e241c581d30dc9060687790df046a180c129826b076900661168b3f2172435c026855903a6006207fc08321de437c11a860304a60a1c14190e121ae0774135824c80d30414097813502fe063c24e8f0f009310fc024401fa52a06ac72a81631f32054c8758f350002050400f807d080e439403490e908ba03bc87783d900660be4871905d1f3203fc0c0819d21da14c409f8f0f04d24bc487042698106321434490df21ae0a5c134824e85f3102402a8bad045a3bda0d6c013026906ae03981511f32058c43b413f887e181c2cc41138276249a079c0f303290006718800081bb14ac5fb4001800243a4876853120e90006876800121ca044c7879075010201a487482ff01ba059c0d58e5501ee0be486f40dd81ba43a422f81ab1caa03dc86f828321ae04fc3b28b33266606b4873836308761bb426482fc835b43a40d686752172)) (q (ReplayFast.packedGroup 6 0x236070808d00920164327864d01b2012c3fb82c516fa16c44d040d981b2028646980e101560124326867f16fa0284108812c81c318a4312859701c23292050c0ab0092193c32686510141038633f80490156193c3268651044e087c5ed8bd71756234c07088d501430ec40508bc281c3234c0558049066e2f24327864d0e7e12c45e18bb30ab217045b440ab8156012433f8337026e038446a41378c9e194402483b1027902ae02480590c9a194409b8dbf07d602aa09bc6510092016432683ff07da140c6dd408d8092016432786290c4a19443298257011a06841168ccb043e351c1b3813682fb0fd42818bd0827b012402c864d0ca21a842818dad07ee377a09bc309026e33ac5e2413787be0fb45e1408d827a0234048c2311af5023609e808d0122012402c8137179a04fe6db83ed1bad04f6046809104ae012402c80a90e4604de02480590c9a194439f81368153012433f804f01520cdc070c73f089d02a61188d730462012402c83e51b09024602480590c9e194433f8c0901222ffc1d888d508a6300c1b683e7076e01545cb4091809201641f88c10811b023404882570092016432786510cfe02a4070802111aa0ec409f8165027a2f0a0b2c3f707e22f3209fc64f0ca2012433f809104ae023405480e1004223541d880590c9a08c46b883f507e2140c6e9402180b2193c328867f1b6e0fc41fe8da300422f12070c0a90122012402c864f0c9a194433f8dd71b7e23541d88db107de02ae2818dde8153012402c80ab07da0f840548db0815702ac06dcbd701b308c46c240ab8122012402c864f0ca219fc1ef83e51b522f34010c3b10156008407040a9852e01243288021049d0236048804900b2193c328867f011a0ec405588d5015203641f6802101b6038602a820481b72ecc12e8baa811b024402480590cfe023406d88d501520f7c06c40db8092193c32686510481036667b825d1a8902a6674825d1a6d0236673825d1a6501260468049004a3612046c049011a19fc012864d0456351413e80a880931934328865301b208c40248133047e30745cd814b02ae080c62185011e6a14f2024c0d904620f6432686510cfe194c0bf8165174e012494a8b9f029a1a6c5e88105031e14040de8b9708ae14ac5e1840d179a04fc216845b1791012606c8231044a05945d78067174e08ac5d580db07b2193c31486250c9a194432981931746065408a88a901c2067407a8b9f029a2f44280852b02fa2f3429e85190362166c2cb84030f2a2f0c5df8559060e0a445138a2f009212520d8c64d0f362f142bb838282fb03bc5e6416581b208ac11283d902ca328c653817d01c2314c0d880eb198906c60e8864d0f8e1a9495e820f196a0d4c147417d983a064c0a3929518a505960a5815102ca064c94a8c1682cb03640ab814b01ce05fc11583d90c9a194432980e118f6315c28087c70a561a9c35593330af20594082818f037a2f8c636859918ed0596073817f0c9a313c0ce81cd01ef0d2414740e18ca2194c94a81b281b7194433f8653199a2f5c14e815118fe0bd494a80e081b3036406d8bbb1962194433f865302fa05440d8832101c3040c16840db9b0a18a43128227045a000467080db1ae615dc2cd864f0c9a2df42718d7f02ca07542048c671ae204ec2ac8a3c81b71934328840715b235fa06cc64d1b0a03640fb80f7044e00044698b7d01c2036a06cc1f701b218a43128227079621c20fbccb10cfe2eec0be815102d20c82070c5770aea35cc23b8d8881b718a431284c3086a036c07081f682fb05f4633429d829608c45eb41658c9a194433f86530266059206cc6290c4a036407042038c9a1944329823f182d07de326829b053a06167c283811b3d05f65dd814b1961059611f8320829f375c5eb805913ca1d0c1f98db0827b0ff46d4412d975e2f142c18bda80b3004c4e487e5025a0164330826b24a6134c5688a1b023a0c5c0ad412d802604b4577813115be286c56a8dd90ef6369c0ad412d9392286c16b8c8f139204b44a1814f027a2b7c50d830d03ed053e16589c8827b286c16b8059029e1d44657412d90c6286a02ccae500b21f9409682f302c904b654b8059027a053c0b2833f17ba35bc0be822f059204b20b2c7e5029e1d8209ec2e71436218c4a1405982ca04c4577813d00b1059656f864705ce0c444c44059952e01644e48a9713121f946d5864b029e1f942b5869102ca2b7c50d867313fa18c455d4165840606120a7c2e702ca2a5c3f2867d029e2b7c6a68aef113e04f64c48aeb055e286c09e8a66829f053c4c4864b062327d450d414f8bae1f9433e8cdb029e2bbc165c64b02ca2a5c5638def15a9053e2eb8ac70fca053c27b8a1b0f822b420a7caeb0a8a1f9433e8cdb1436053c32f82cb06fa0f5424886d285972bbc3f2826b103e2b920a7cad1029e0a0a0b2c16515de1f946888319195617bc50d85bd0ffd05966d587e4821305944ed405d8ef21c7416b88ed02760c442be84d0805300a402e800e82030404084409386b20d5c04984c2832f12ec5c5406f832e01ba080c1010aea15cc88041978596065a15dc2290625082e03f816b05760ff41f2820b1c150aae78482aa84db174c7e84003800609b2034c00300d1094e001825282eb000c0ba416f800605ba0ecc00303b1059e00181668667000c3a9432f8006) (q (ReplayFast.packedGroup 6 0xec03a86ad0d5e1c342df82b70d06110c05e8d251a3a123406e87948077193c3288653007600fc021803d008230946858bf119aa04d4099812f03ce281c180402f812e2e6c030805b1786005c0048baf050a019c5e680950ca2194c454809917a600bc5ed8461013610dc21c8d8d179100be03086510c9a02740178bd0813b02545e68009175e019c00b828500c2025c5cd86510ca604cc04c8bd302fe2eec010864f0c9a08dc28081e70a56095c5d38139015e2efa04dcbbb00c2005c0048baf050a2f34078809509121da438682b706921d0204cc167174d025e04b8061802e01845e6405b979a005c02d80618c062f5a02dc01700ae018402d8b97013200245d78285179a03c404a864f0ca20ad4383870f266616fc04e81f3013610dc21d830111f22f2204dc0210cfe016c04a8bcd002e03c402b8b9700c202640048baf050a0ad438393330e1e16fc04e827b1096026c23d845b248a2f6c5e485711a0502763268653057e193c3288303132226d421b809d0c36123a04cc64f04ae096c1468bb280b72f5c04c8bcd00b62f2422d8057002e00245d7828501e2025432786510c06212c15a84370e12203c981836b178a15dc701409980ae193c329825704362f3400b86510ca62a4c5cd8bd70c06025e469904e812b0024010823707b2193c3288095012e2f0c5e68ccb06d62f141f28bd6812f02545e683f117ad025604a80971b5205946eb4097812a0f6409f864f0ca200240108be90e050256457805780120282014c6510ca604ca00bc0211aba2edc0048d01205e005c35393330d4a018c01080291856051c63092f11a9e0a440ec8f351ac500a6010864f0ca2194c454813302fe00a45fc803d0b3202646a9843719f900a63288653004236f40818cad0296318200bc0210c9e194432980171aa600a43e388ef00ea33745fc803f1856352c0f388a90266029c67e40298042005c6a9864f0ca219fc1ec83e70762355439f88d48013002401080291aba04f402b8259063e34f202bc021001200a46eb8097044219fc66f80ea805300a4004809501b20c7c05580f701f6193c32686510ca600146108057026a328c081814b18ad03ee01088d30c9a193c329818303da2db430185fd1ad60a9c10e80330042193c32686510ca600146de8c2a81ef00846b38cf704b2351206cc009063e02540108029205e002433f827901d6359c67b8d4501b20f644f2814f148a379c5598dcc81b30084004867f012a09e407580d9005103ae327864d11a6274206cc0211ace33dc07b85ef1bcd025e04a80210479025611081db001200843268c69054a0d544698184805300a41108bba805300245eb88d30c9a193c0108bb7179a180c5b686530cfe2eac66f868e801300245eb802101b200a400485710cfe375c0758de70b2236fc4f280971b0a088404a40eb8c5218942ed80fb0b290366014800901b203ac2c88dd71bce03ee07d8cf70442361207dc6010512193c32880f707b20fcc6d883b10e7e10dc4988c1081ef010432686530c020afc144864f0ca231bc2a081ed0d5e2db458f85bf0cae12dc47e40eb804203648178219005200242b8864f0ca6375c6df8ca513ca025c22e85db06fa30643f08cf70082150435286a7256215b47018dcd00b6077c6a281a5030217140f840d980122f5a04bc9e5081a016204ac27f19ee016c02085411b9a1a149b94029801200846b340098052008400482211a9500a6014802100122edc6ae83fd0ae2337443482dd0d5900a60108009176e35741fe805901d615c432686510cfe17f46b585911aaa1034208845d09a600a411087e119ba21a402086a50d4e1f9c95893330ada356436c805b06ca2fe413f81df015607c40f7809b012e16b439e8094805300846a580098ae2036400485ff0c06376c2c88db707da01642068021205e04f402087c70fce1a9c6e3933308e6016c6048675086e3012004c0d90ae204b41ec8029051203dc11082df004240bc2b887a50b864ac435780750f8e002409e8cfb0db2164467440f780520a242b880d9025a0f646bd80fb1b121e942e1859125621abc6b9878700121b62014c57101b204b41ec864d0432194c15f8021205e193c09b813d01ee08f407d86bd0b861c2435782b50f0e23bc12b803f005103de1ec8021205e193416f86bd0e1203dc15b413d99de08846bd41378082150463786ad03da16d2096c64f0ca201640b283ed07fa36dc6d487030b220ec439f80611bb610dc604812d19dd03663278651179a180c06c805902ca0f945e18bc507621cfc3818591086e2e5c0308bdb175604b6144893081b32f343018571025a234c5e883d9179a180c010864f0c9a19fc32985b916da1e949588bbb04422eac06c868f080609fc5e2805b1c062f22096c64d0ca200ba07dc57101c30f6416f40db8ab2328a06ccbab0ab22f0a055c02105ee2fe45f6825917e902a632686510a010286010823681231fdc409408d8aee2df2024c15119990086024864d0ca202ac048805901b2008404684770eea05f45e14091811a01240108d4300462b72010c0a101b202ac024864f0c521894326859b00960b140488bc51b6e08b405480208123012406c80ab00b20f940488bcc814302ac05040d98156036a046c0ab011a028611382251775023607080490c9e193433f80a10462023407d804b1b09) (ReplayFast.packedGroup 6 0x19841ce83af074600946c584e7007212bc02e8111032501762a5866100ba229a076c445028e03b20cece81028e46620cbcc89028e1fc20cac2e30195063e05782e8830b05948bc41838a06095493141818a3602f20bfc3d9071d036e1ec80da81b30f6406c4059880201620bec3bf00b105de1ed805882df0f9402c416788fa01620b2c3e700b1053e1f9805882970ff402c414787da016209fc37f00b104f61f8805882730f7c02c413787ee016209ac48500b104be1ff8058825b138402c412b8782016208dc5af00b1045e04c8be481bf15dc06f40ed81da045c78c82591e49045e18a8208820f004c29740a3822e028c0839036814715cc0514117832e40dc25e91e2820f0acc25e857523c103ee1c2805881ef07e402c40f1875a0f4c27f40af85b20b5c05740eda17e3c1c12d90c681a3197c06840eb91a60bfa06fc8d304c50376469842681b7234c2db40d991a616ea069c8d31629032e4698a94817b234c5af40b191a62cc2057c8d3140502ae4698a708153234c4b240a791a62e0a052c5a500b1028606382aa813b0a4c00f406b94b6016433e8895007606ac035409b8b1a118c126400b85820d6400582c7131d026616083590afe0b041ac853d022e14a2040c4d700b101ae29e84f707b2020420c801300d61e22040c3d9274200d4040406b915205ac03f806b07fa0fc471f40978416016204ac47700c90246719850d1d0d023620c8058804713ec02c802301031e2420c4005800a0dba03ac0051119019e002811a80cb001413b4061800a17ca02ec0050cb1016e002817680af00143d4404b800a4832024c005020d010e0028274807f0014340401f800a190a00cc78311a6004c01f80430ba6007c1cf83d5059e006431e8bfc808700fc4308b7d01a6056c00f81a90086134c024895314722f6424b805d0e21012601f815b003e012420a8730809309bc23781c5125d00fe0ad801f0352010c378839f007e175c22b85810096029426981e88087276c491874d137d00fe024803f03fe046464b892e807f00fc138401f8352037c1cf801f07a6124420f84d310fa234c47b8b7101620b0a00fc0df11a600141cf801f025621f4378851f022a075c0ad805718fa1a0200fc39f025621f4378851f022a075c0ad849d07b2234c5b88057202a40ac00f822f1fde1564824401f82fe10dc715902b00863424771844b05aa40ec00f807480af0bf44fb87e911461b1417c404ba4b61e3c5af926b12c901264f08a41169a17ec4ab403f9ab6077201dc00501021a02018c97d00b100be0b8802d8c5e19ca014c5a900b100862788058802f120402c4011870e0162004c4d312050016326865115b200a4010867f0c1e004401480090c9e18a4312864d0ca2005c0178ddf005a35fc62182290b2e0012017c009006208bc0174031805200242038ca50c9e1934328867f1b0a00140168320805f0024203840907b200a4018802f1bcd00c60148009080e329420480210c9e19343288005045200b4048832518420c2c61a402f801236fc6d88cf704521dbc69040178c9a194428180290012193c31486250c9a00c2008c0290012193c31486250c9a004401780170063377c0258597045235fa017c011199200a40088de1004235846ef85ff07b231ec03282890012067c01784051b5a374c2308333087e094c606402f9bbe00a46f0864d1b7632942b98382802300a400480210cfe00bc3078ca500760f6420480a90a56016c02b80310bfe00440248cb880630084327864d18c23554018857316f9004602b8009007e319c6388c770452004462d403f8c9a193c0028031007e2df42b98da280b700a40108de718fe359c6eb8dbf199a01940cf828911fa03c422e85bf064d015e0148009004235ac6ed8c831b1233446e180f108ba067c1148a631a4901260048cc5197a32c422e835f0ae608bc06d83c4807f01942ff82890012194432980ed033e05bc6db8c3908c2094c3a4403b80523294010867f0c1e193c326865100b2012c6f38c7f1ace375c6df828908c2019430080f107b636c41d88437199a067c4018328805f00243268651080e140a014c009005e08bc01488d3005e0024010864f0c9a19fc01f8229007635846798ddf0092101430a8dd31b5a180c2ac8b6c809334646ef86290c4a19346dd859b011900ee328864d0a0200ec29e403f8c9a194456c402980b2234c01780090042193c32686510cfe194c1178c0b035609fc4a3802903763084615825f045200fc17a80cb0f2500fe33f802104fe193c32682f5184230ac61a800f0ab2097c4d2403b805e008405782f0805f1934328802f0a023f546bf402f8012193c3288d7b005e01646c283f107ca35c47c78d72805f36140108d4b1af6005c29580090c9e1934301853f080e10246b98d71002200041118ce10ab2234c5b640098012005e0109044801300240178017007600fc3018048807f0544662403b801200bc00b86510ca6015c01d8cc5187e2a4c081814b18ed00ee328867f0ca6180c66682f51526040c0a58c7e80130084004823b0c9a194c15f8021005e40bc04a80170012193c328803b050a1d041a48359056e0b4c196870905ae1aa499587c700ea001c01f804320060bb432e87110e3a0c3c0a58ca3183a32e4454813303ce0784407403b804240bc68a8741194e00841a48359209a)))) (q (q (ReplayFast.packedGroup 6 0x2ab2013cf01129d00660058019198e04b408c8027007a1c6436685ab02b100f65ec8a3a804f04b4013813500a5009e08c8539004e0d440c4878f0f221e3414381a70d7e1c4c361818d17b2414417782eb05b6131c0ae815f01c600f419d825f0c3e1884397872d27721ae40fa929726660c8c0f8813f02fa0da40b984170ce9014e2fd8a52803302f405f81c313de014c4f48019005204ac05b4019817a27bc05f802102f2278c3238019139a13e4060853f13b5030626f81c680a7008405e89ef017e014c00c817914b227344f189db0906191c26f86a280a7008405e80c10cc23d2c02940c1818209ac01040c1801604b405e89ef13b604d41008d410f1e37644f140bf8016270a05ec00b138602a44ed813113c6137c32388db02b502de05b90ac8153008427b853e80a7002c4ed81c509be04241008cc324c900b6516801313ae0b5c2888d2a8047002c26c80a88017008418c8021005a296c2698d9300a6002c4a580530026002c0118b1b026600b408c81c51f05026e02e8fc71c1a3c0409b8fba811302243f881390f76317a01fc7f50a12257c2c193f112b1002e01f8a5d0016208c5f2403f86ae4e9c1ad400b86ae0d6c14d936d0042014c00980c1115a0d5c1ad829b001609a4128871b10ce00fc52d81931b8222a405e821b054a08e4133857f151a263c203815b0492066c04d800101fe300484b911f051603bc012404b820a49d201fcdab004100b6009802d00962732016c013017e00b409889e2805b00b401080cb002627ac52d84d312d2064447f82e1137a249408a869503260cac4e0402d8042004c4f580c104d2276c52d84d3005a120c29a815a805b02fc00989df0baa00b401f40bf8026014c4eb802114b6134c6b4404b8042014c52d80bf14ee085c009800b12d2004c38d89e3002627ac2e38021002634444f4400b8016012a065c01300a6275a060c02100a6296c05fc02309fd02f600980531b5d020e04189da816b1e942e192bd0d5e091405a8970805b00b4010401f804204c400f40b190ce0082048c033043608e2033d0d121aa05dc869405380420c64029405780ce01dc04880b1026e015c71b40b1a38214348374091829604f4048407780ee052c09e8e8c80ef3a9409b91c880cf019c41a814f00ed014e0f280210162498c31983d314b613e4029886701ae0d0401840b180420c640108a5b09f2219c41184a1015f3c04056c0ad014f02ac053916c815b02ac73540a980260a640998f82814f052c8b4408f89be136c58d408589be146c85a4049a44e0086009852f014e02b4011804902b6060404280130a5e02f41c88135004230da024c08f003201240ad40a7832a02a204cc51f22ed0216047801311ee205464880a70a8a1bc404c852f03da063c05787170e22179c28780851bb90266163831c805f047c017408f820e026404740ad81f2032c0d7810680b304ac014805880b70f4c04e81231942016c4bc40ab8156051c0b78e6c81570614739409f82ee053c73540998f8202c2049c0fb239501de83991f30a1a47aa035ce0d1f8604bc7e3405d9c1a3f1c0a38fbc80af3a742868ea480a7208c1d64049817a029c069841d017e041a012c02522e100be04088fe8047004c017852f005e008c6ad808e808b03940718fa6805f09a444a8d110632004c01180450ce618c401d8133182a208c0178105022d01166d58269112a0c640098045013206ac0e0803f00d61762022c269112a344418c8013004604cc01dcfb300763eac7808fad02de3eba01dc13d1f5d008e0118013008a1442011c53d009204540c98099033201140da801300460d5c1ac8093063208c407a853f08ea140c029840d00762e22011c1150326042c01f8023252a02640cc832d00ae013c0a480450a06013c0db80c708ea2e242064057822a00fc011801301320114075819302c205c4648852f03da04744db80aa8047004c04c81990632296c134882300d6302c0568b890045014e9b4847104860a7c18285c1014d012608a81990a7a0b341ad83590662012404f879524a9012608a81990132064c29e82cd06b2012402b80ad018e06d42944049836a1302022c53d008a045402e819306620664163805307a60b341ac80c101e62e22022c1150352225402280490332302c2c78192808b011429e40679d5a0e6471d40459e6a011202fc05f215642c40a38e4280bf017c0b2816f1c91017e720814b2159011608a81a9008a0f4c31986390c82019c02f807f00ee0c6c0a781771c8101de0a881451c4205dc711405f8352045402283d30c72190431980670c7a2254009822f1816066406e842300be32440a2811b205a41040bb903480bf108c648811b216242a40bb90ac808b045444a81a900261e2c02f8e1b181601dc56e819901ba01143e58214808b05140228ee11dba05bc772405f822a06a43c5807f02d6052c0b78cd280bb2254024c0130a5e04640544039a02205148494025a2ee1434832401f80ba35242a5866107520e741d783a308562e740cf801f08561984613802503be086401c810d0222152c0cf80491a22219c15e8229044a03b491e8d43067a017c00ac015108208545c6891a81db065c0768919122a244c5da8916833f19f4453405d9a920ea402e8d11034a152c330819f003d0696216800c833f017431d86610746309c609805a80bb) (ReplayFast.packedGroup 6 0x124021803b0efa28b201dc0490086001c007813b0f822c6c0e58fd6805702c402480130056010c5938a4b0f8227a2015c00f0162001c5258ea90021003e01680b1000e004c09d8c65003e003c05f802b05ae150c3e6815a80132c6c00980830026276c00480488063124c60f84e8800f02040098049000e00c4099804f0a2200ea018c08700fe0204024804f010e00c402786e8810f01240278c0b000e004c15040818092001c027818280ff0124003804f030602ba03ed15d094239aa036c03900da01640518c3c802b146c008400b80160052039c00b014101ae005812480d3002c089400d80160032031c00b11ad00860bc802080bb002c17240598016213a029c00b1081014625c8020809f13ec010404da4a60082023c66f004101163308020808713e4010404180162a8201cc00b067d00be9318020805b002c509402b80162ac200fc00b1569003e0058aac800f13dc01040039f8e008400f80071f7a000c0158405080e092c0478fc28007001c7de8e0d000604dc01740038016383403180071f7a000c7d38041001e14dc22c8477067a3f247c68fb70bfe01a2007c0210082000c7d38e0d000e3ef400c866f005a100c7dd87df0d4a1ab437b857b008a003c7cd8221007215647cb400f80063e9c70687df0d4e4ccc0038fbd0fd63f040098c41041a15d411b8fc91126068412b87d70086003a022c0071f7a000c7d38013188203842ff8fc900ea224a020c0031f4e38340038fbd003215c402084031f761f7c35286ad257a15ec06d80e10ab217fc7cb8fc904423e6c8018c95039e0142020c3390041001e0018fa7077a0104003805c8083000c7d38019045208bc0158f9b1f2e0a142bb87b90dea170c06d85591f7610240228fc2803f008400f802b09f63f0c0208fbd008b12fc25d8f5d1e6a3f12020c021003e00ac52c801904523e6c1178f9703a23f1c3f58b431f823eec2ac8361009a0104377856f0ada05fc0f884371042095c02740418042007c0158a59003208a47cd822f1f2e07447e38003181e3f24449847711ea3d741078fb7055234c43ac402b803208a47cd822f1f2e07440018fa7050a3f1c605800f008a097c3af8fc9005640144678571167a3ef2015c04704be1bbc995856d0e1207c408d9314803f008400580031f4e383403180e9003e13ec7e3805d026e3eec780836b0eba1dd42b88d431f8a0cf47e48fb70bfe05d200fc02100d60ce405c40038042002c00c82251f3608ac7cb80410d4a4af401581d104623834620805325de050479a92f1033600cc7e28fb700060a4400f8465048a19bc01681431f8215c42aa4053803208c403f4041805600641188e0d04563e5c0208fc712e2062c02e802f9f761dd406b92ef00fd00ae00c82311c1a039c7c640078042002c20884f9005a3f1c2068fbd1c1a0ab407480071f3608dc14282a30aee068c7e2846b08c63cd47e48fc11eba09841b68fb7101e0c1c22482130966078a003cfc71f7a001c074801904423e5c02089710d4a1bdc01c802f0ae2086407087e70bfe3f2401580519ede3e8a015c02b048d00be00c8221005e3e5a01cc01904423e5c7e380db0ae200be059831f1146074c7d1402d826200b47d385571f8e383401c8fbd00ba001c06d85710ae600ba003c0e900321e942e192bd0d5e25c40038041119e3e5c1108f9a807300847068131003200b47d380e91f8e19bc01c8137066e3eec7e08f01184e10ac2c8822103be3f247cb8fa30bfe1cca01cc131005a3e9c2ab8fc71c1a100c7dd87df0d5a15ec06d80d90ae217fc017c5ef1f91007e00f8fc2805b00847e38019005a198401780390462383409b8c271f7500e61128018805f00b400c80210cc20894115842b18462d9c01e840307921b72016c5571f8e0064016802f1c1a08941158f9b1f2e01040e88039007a48847e48575016a036a01ec00b12b900e600c82251f3608ac7cb81d10082095c15c81f10dd6170c06d80df0aea3ef44478fc8805f08c400c402d803208c404d4025804208bc15d401f82ae05547c64019803239b400f9092803300640169011004a101c8b480210cf2132404c40258042004c01680391f5e014400c802509ee3544099810500f9009600c802d00723ebc27f84af22c20eb406380c322f2149c09c9169247a0cdc01a815b24ea0092016c0210016004c00c80291f5e424c0168d230cf2020c0e58aa1023a270a016c021003213e469140298042040c6a884f902d2030c1d64019a12645d40a681530032404200fc07302a22fcc00cc1631f5d005e09a8b128023002c556801102622d3c323801316b228ec4ed854505ae2a04068849702b50046009801706fa00445a78b5d023633e45ac401780162d740088b4f02362ab44ed88e10032267c0f68771055e157439c87c3056233b41a69203037e0a540b38017065e0a042ef9333003e1ff41dd8264803f150c2a285ea803300445a7801919262d7408d812701262bea008c00b16ba00640088aad13b6192c2b3856b0c461a74348802906fa0ea4093812d00b22d54215801f2406267a014c8e7025234ec04340118032276c5ae8b1b002200b41be8d6d0116174c4cf89ff16aa00a40058b5d155a192c3e285dd16b100b658d89db0c961fa492b808118e9004658d89db169e0044141401993b6255400c802f0059006600589550032)) (q (ReplayFast.packedGroup 5 0x6c0098337001a019406b92ef018e033404a815b00160044295851b0006003c1e980f10096015a007c4af094205ac0a58c448007006c857903f039605140348003095e016a005c0210036004c00587eb06ce003403a400b8042004401c800f07a6007c02f802700d6002c74981511f79002e298800b02a23a5a013c0270a6206748da4027a32a46ac0a38e7c803f004401c8d230032128401180c5018e34c42fa802700de292c5458bb5003d00a68a28029219d003e008852b0072058c257800f003203c400b8c0b004603140638d310bea009c0378009228a019c014d0fb1e86366407e402780b201ac0809037027604d45294021802214ac0268633008a10c4013816301ee006401183ad018a031c5fb8d310bee01b2008c0a9024202a44fd815b092e004451d802100a2197c5a7888516a9009632586fe8003009400040238452000200dc047000100661188000802f08bc000400f881a0232005c00b02de052c705400b9c2605947df4009801204f409c9194801346240b79186800f001c004813d029e3a0a004ce7d026e46aa003d1891cee052c8c740018092000402780b100120f74004800725e23cd4058805922ad00260038141006602c497780d5043a035c01a80bb0bf203fa000c001016204c400380131a464bbc0a0809101aa0b1441e4001800e050401a803325de035c06a92f102c600040178045043a17dc05d80ff00b2333a000c0070092004c01492950012348c97892ef0282013c203807900f6035406b8063006600bc3188045043a17dc11a821b10a60e8400d8f470016061c01f80008013001c0249295002600a40c980070092348c00780b10092001c69180430026081c027814100664bbc06b80d5080e08742fb80ff0ad22c9c37986df0011003e2048700800f001c318802e800f004c01880170092010c0f584d3000e045413888ff13ad001e009800f0262001c01881fd0092005c021802b1a6a02c42f78019035a1b3a00cc0490086004c01181330d9e08b400c89090466051456d402b801e00c42b2802a802f02c400b803b00fa003c01881fd026200dc1a0803d047501f60558019013e029c03e403b802e031c1a080ac802f012400384ff001e04c4605826d002d00c600780b10076020468f8429047200c429040818076003c00381310ba6005a01dc00f016201240098043101a00ec017863108460e9c204823d047209cc6d78199037100ee00780b10092347c06484288063087406284a080570724017400f806200ac00780070022072c74a8a43014a426200bc011002e0062018c00f000e012400980430076276c4de89d7006201fe28d815a8077) (q (ReplayFast.packedGroup 3 0x137c0429043039604ec016400180024f6c00840018042006c008852b0072000431c863d0c8212a42558db90936056c24c80030a36001c6058023000a351c0bd805d00c20222003c07702d50016010800109562a22001c0070046351c0308009002a46d2000c0210022002c001800d0002017c04681c5095e01745628096800300840058003001a004c00d8d8b002214ac69180191816007401180010b3a166c0b680050c6e027407887cb00e2017455781c503f6014a006c5710026008400d80110072003400c8c0b002e008c00080290b3a0024002cc0b00aa128406280c700e6001428a85f4801b009c02f40038042) (ReplayFast.packedGroup 2 0x4c00280250002000c002811d145a01044088a72800b001c00489bd017e00144ed4007937a00040018511000e056c773851280130004047400583960bec0ad40038006004c00240078002275a002c001019e275a001c0011ab628b426d890280030044295851f000201fc008400182b60004021810f0022)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35939 : (runProg 6 (evenMask 217) (s35939,get4 s35939 0) p35939).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z313 := (m.upC 6 0 [2, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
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
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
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
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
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
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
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
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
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
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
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
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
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
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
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
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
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
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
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
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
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
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [57] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6193 := (m.poolC false [10, 27] [57] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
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
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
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
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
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
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6457 := (m.poolC false [20, 30] [57] 0 0 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6593 := (m.poolC false [30, 51] [57] 0 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6597 := (m.poolC false [30, 54] [57] 0 0 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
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
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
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
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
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
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h12 h28 h30 h43 h46 h54 h61 h63 h64 h76 h80 h84 h91 h93 h94 h104 h107 h109 h110 h116 h117 h127 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have good : Claims4 f s35939 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4083,Z7232,(R u1 Z3 1)⟩,⟨(R u84 Z905 84),(R (R Z5428 u91 91) u93 93),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1839,Z6072,Z1839,Z1839⟩,⟨Z2888,Z6731,Z2888,Z2888⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4405 u93 93) u117 117),(R Z7435 u80 80),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1129,(R (R (R Z5571 u63 63) u93 93) u127 127),Z1129,Z1129⟩,⟨Z2042,(R Z6228 u116 116),Z2042,Z2042⟩,⟨(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128),Z6853,(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4712 u117 117),(R Z7613 u104 104),(R u1 Z398 1)⟩,⟨Z1352,Z5740,Z1352,Z1352⟩,⟨(R (R Z2291 u76 76) u107 107),Z6406,(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,⟨Z3533,(R Z6940 u80 80),Z3533,Z3533⟩⟩,⟨⟨Z653,(R Z5243 u117 117),(R (R Z7766 u28 28) u116 116),Z653⟩,⟨Z1718,(R (R (R Z5870 u63 63) u117 117) u127 127),Z1718,Z1718⟩,⟨Z2631,(R Z6556 u28 28),Z2631,Z2631⟩,⟨Z3733,(R Z7071 u80 80),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z4236,(R Z7263 u116 116),(R u65 Z22 65)⟩,⟨(R u84 Z998 84),(R Z5459 u91 91),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1885,Z6114,Z1885,Z1885⟩,⟨(R u57 Z2947 57),Z6756,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z289,Z4472,(R Z7458 u80 80),Z289⟩,⟨(R u71 Z1169 71),(R (R Z5616 u63 63) u127 127),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2159 u46 46),Z6292,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z3339,(R Z6872 u116 116),Z3339,Z3339⟩⟩,⟨⟨Z472,Z4949,(R Z7651 u28 28),Z472⟩,⟨Z1461,Z5777,Z1461,Z1461⟩,⟨(R (R Z2449 u107 107) u109 109),(R Z6442 u116 116),(R (R Z2449 u107 107) u109 109),(R (R Z2449 u107 107) u109 109)⟩,⟨Z3579,Z6979,Z3579,Z3579⟩⟩,⟨⟨(R u7 Z713 7),Z5298,Z7783,(R u7 Z713 7)⟩,⟨Z1750,Z5964,Z1750,Z1750⟩,⟨Z2667,Z6600,Z2667,Z2667⟩,⟨Z3783,Z7112,Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4288,(R (R Z7285 u104 104) u116 116),(R u1 Z38 1)⟩,⟨Z1032,(R Z5497 u91 91),Z1032,Z1032⟩,⟨(R Z1946 u46 46),(R Z6152 u104 104),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u121 Z2963 121),(R Z6786 u80 80),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4559 u109 109),Z7506,(R u71 Z318 71)⟩,⟨(R u84 Z1219 84),(R Z5659 u117 117),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u43 Z2200 43),(R Z6328 u80 80),(R u43 Z2200 43),(R u43 Z2200 43)⟩,⟨Z3385,Z6893,Z3385,Z3385⟩⟩,⟨⟨(R (R (R Z543 u76 76) u91 91) u107 107),Z5000,(R Z7696 u28 28),(R (R (R Z543 u76 76) u91 91) u107 107)⟩,⟨(R (R (R Z1602 u91 91) u93 93) u127 127),(R (R (R Z5831 u63 63) u109 109) u127 127),(R (R (R Z1602 u91 91) u93 93) u127 127),(R (R (R Z1602 u91 91) u93 93) u127 127)⟩,⟨Z2507,Z6480,Z2507,Z2507⟩,⟨Z3620,Z7006,Z3620,Z3620⟩⟩,⟨⟨(R u12 Z765 12),(R (R (R Z5339 u63 63) u93 93) u127 127),(R Z7803 u104 104),(R u12 Z765 12)⟩,⟨(R u43 Z1773 43),Z5996,(R u43 Z1773 43),(R u43 Z1773 43)⟩,⟨Z2735,(R Z6648 u116 116),Z2735,Z2735⟩,⟨Z3826,(R Z7158 u104 104),Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4340 u91 91) u109 109),(R Z7333 u28 28),(R u65 Z71 65)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5521 u93 93),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u7 Z1987 7),Z6190,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z3046 121),Z6823,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4669 u63 63) u127 127),(R Z7588 u28 28),(R u7 Z336 7)⟩,⟨(R u121 Z1270 121),Z5699,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u43 (R u12 Z2251 12) 43),(R Z6362 u28 28),(R u43 (R u12 Z2251 12) 43),(R u43 (R u12 Z2251 12) 43)⟩,⟨Z3470,(R Z6912 u104 104),Z3470,Z3470⟩⟩,⟨⟨Z599,Z5054,(R (R Z7743 u28 28) u104 104),Z599⟩,⟨(R u1 Z1666 1),Z5854,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2586 u54 54),Z6518,(R Z2586 u54 54),(R Z2586 u54 54)⟩,⟨Z3677,(R Z7051 u116 116),Z3677,Z3677⟩⟩,⟨⟨(R u65 Z851 65),Z5406,(R Z7828 u116 116),(R u65 Z851 65)⟩,⟨Z1822,Z6032,Z1822,Z1822⟩,⟨Z2829,Z6698,Z2829,Z2829⟩,⟨Z3868,(R (R Z7197 u80 80) u104 104),Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z4100,(R Z7248 u28 28),(R u1 Z7 1)⟩,⟨Z910,(R Z5432 u91 91),Z910,Z910⟩,⟨Z1859,(R Z6082 u104 104),Z1859,Z1859⟩,⟨(R (R Z2904 u54 54) u64 64),Z6740,(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R (R Z4419 u63 63) u93 93) u127 127),(R (R Z7442 u80 80) u116 116),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1139 7),(R Z5578 u93 93),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2053,Z6240,Z2053,Z2053⟩,⟨Z3320,(R Z6858 u104 104),Z3320,Z3320⟩⟩,⟨⟨(R u65 Z422 65),(R (R (R Z4720 u63 63) u117 117) u127 127),Z7622,(R u65 Z422 65)⟩,⟨Z1359,Z5744,Z1359,Z1359⟩,⟨Z2306,Z6416,Z2306,Z2306⟩,⟨Z3547,Z6953,Z3547,Z3547⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z5257 u63 63) u127 127),(R Z7771 u104 104),(R (R Z675 u30 30) u46 46)⟩,⟨Z1729,Z5902,Z1729,Z1729⟩,⟨Z2652,(R Z6566 u28 28),Z2652,Z2652⟩,⟨Z3754,(R Z7075 u80 80),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4248,Z7268,(R u65 Z26 65)⟩,⟨(R u84 Z1004 84),(R (R Z5469 u91 91) u117 117),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1895,Z6124,Z1895,Z1895⟩,⟨(R u121 Z2951 121),Z6760,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z294,Z4491,(R (R Z7466 u80 80) u116 116),Z294⟩,⟨(R u71 Z1175 71),Z5635,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2164,(R Z6300 u80 80),Z2164,Z2164⟩,⟨Z3353,Z6878,Z3353,Z3353⟩⟩,⟨⟨Z484,(R Z4955 u91 91),Z7656,Z484⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5784 u117 117),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R (R (R Z2453 u107 107) u109 109) u127 127),Z6450,(R (R (R Z2453 u107 107) u109 109) u127 127),(R (R (R Z2453 u107 107) u109 109) u127 127)⟩,⟨Z3594,Z6988,Z3594,Z3594⟩⟩,⟨⟨(R u7 Z720 7),Z5304,(R Z7788 u104 104),(R u7 Z720 7)⟩,⟨Z1755,(R Z5972 u80 80),Z1755,Z1755⟩,⟨Z2672,(R Z6610 u104 104),Z2672,Z2672⟩,⟨Z3799,(R Z7128 u28 28),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4308,(R Z7290 u116 116),(R u1 Z42 1)⟩,⟨Z1047,(R Z5501 u91 91),Z1047,Z1047⟩,⟨Z1957,(R Z6164 u116 116),Z1957,Z1957⟩,⟨(R u62 (R u57 Z2971 57) 62),(R (R Z6791 u80 80) u116 116),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4627 u109 109),Z7518,(R u71 Z324 71)⟩,⟨Z1224,Z5665,Z1224,Z1224⟩,⟨(R u43 Z2207 43),(R Z6334 u80 80),(R u43 Z2207 43),(R u43 Z2207 43)⟩,⟨Z3433,Z6897,Z3433,Z3433⟩⟩,⟨⟨(R u12 Z550 12),Z5019,(R Z7723 u104 104),(R u12 Z550 12)⟩,⟨Z1606,(R (R (R Z5836 u63 63) u109 109) u127 127),Z1606,Z1606⟩,⟨(R u57 Z2518 57),Z6492,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3635,(R Z7025 u116 116),Z3635,Z3635⟩⟩,⟨⟨(R u12 Z775 12),(R (R Z5362 u63 63) u127 127),(R Z7809 u104 104),(R u12 Z775 12)⟩,⟨Z1794,Z6006,Z1794,Z1794⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z6656 u104 104),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨Z3832,(R Z7166 u104 104),Z3832,Z3832⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4362 u91 91),(R Z7359 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1105,(R Z5532 u93 93),Z1105,Z1105⟩,⟨(R u7 Z1995 7),(R Z6196 u28 28),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z6840 u28 28),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4679 u117 117),(R (R Z7592 u28 28) u104 104),(R u7 Z340 7)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5703 u117 117),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u12 Z2255 12),Z6374,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3491,Z6920,Z3491,Z3491⟩⟩,⟨⟨Z615,(R (R Z5207 u63 63) u127 127),(R (R Z7749 u28 28) u104 104),Z615⟩,⟨Z1680,(R Z5858 u117 117),Z1680,Z1680⟩,⟨(R Z2608 u116 116),(R Z6528 u116 116),(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3694,Z7056,Z3694,Z3694⟩⟩,⟨⟨Z859,(R (R Z5411 u63 63) u127 127),(R Z7834 u104 104),Z859⟩,⟨Z1826,(R Z6041 u80 80),Z1826,Z1826⟩,⟨(R Z2850 u63 63),(R Z6712 u116 116),(R Z2850 u63 63),(R Z2850 u63 63)⟩,⟨Z3876,Z7203,Z3876,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4192,(R (R Z7252 u28 28) u104 104),(R u1 Z14 1)⟩,⟨(R Z940 u20 20),(R Z5441 u91 91),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R (R Z1869 u104 104) u116 116),(R Z6094 u116 116),(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,⟨(R (R Z2928 u104 104) u128 128),Z6745,(R (R Z2928 u104 104) u128 128),(R (R Z2928 u104 104) u128 128)⟩⟩,⟨⟨Z247,(R Z4437 u109 109),(R (R Z7446 u28 28) u80 80),Z247⟩,⟨(R u7 Z1146 7),(R Z5584 u93 93),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2083,(R Z6256 u28 28),Z2083,Z2083⟩,⟨Z3325,Z6863,Z3325,Z3325⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4732 u63 63) u127 127),Z7631,(R u65 Z430 65)⟩,⟨(R Z1365 u28 28),Z5750,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6424,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3563,Z6962,Z3563,Z3563⟩⟩,⟨⟨(R (R Z700 u80 80) u110 110),Z5274,Z7775,(R (R Z700 u80 80) u110 110)⟩,⟨Z1736,Z5926,Z1736,Z1736⟩,⟨Z2658,Z6580,Z2658,Z2658⟩,⟨Z3760,(R (R Z7080 u80 80) u116 116),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4255 u91 91),Z7274,(R u65 Z30 65)⟩,⟨(R u84 Z1013 84),(R (R Z5483 u91 91) u109 109),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R (R Z1921 u109 109) u117 117),(R Z6132 u28 28),(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,⟨(R u121 Z2955 121),(R Z6764 u80 80),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z298,(R (R Z4510 u63 63) u127 127),(R (R (R Z7481 u80 80) u104 104) u116 116),Z298⟩,⟨Z1202,(R (R Z5642 u63 63) u127 127),Z1202,Z1202⟩,⟨(R Z2183 u110 110),(R (R Z6310 u28 28) u80 80),(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨Z3372,Z6885,Z3372,Z3372⟩⟩,⟨⟨(R Z488 u76 76),(R (R (R Z4965 u63 63) u91 91) u127 127),Z7661,(R Z488 u76 76)⟩,⟨Z1564,(R (R Z5788 u63 63) u127 127),Z1564,Z1564⟩,⟨Z2463,Z6460,Z2463,Z2463⟩,⟨Z3610,(R Z6995 u28 28),Z3610,Z3610⟩⟩,⟨⟨(R u71 Z742 71),(R Z5308 u117 117),(R Z7792 u116 116),(R u71 Z742 71)⟩,⟨Z1759,Z5980,Z1759,Z1759⟩,⟨Z2680,(R Z6622 u116 116),Z2680,Z2680⟩,⟨Z3806,(R Z7133 u28 28),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4316 u91 91) u93 93),(R Z7296 u80 80),(R u65 Z63 65)⟩,⟨(R (R Z1073 u93 93) u117 117),(R Z5506 u91 91),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R (R Z1972 u104 104) u110 110),Z6172,(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6803,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4639 u109 109),(R Z7544 u116 116),(R u71 Z328 71)⟩,⟨Z1228,(R (R Z5671 u63 63) u127 127),Z1228,Z1228⟩,⟨(R u43 Z2213 43),(R Z6346 u80 80),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z3443,Z6901,Z3443,Z3443⟩⟩,⟨⟨(R u12 Z557 12),Z5039,(R Z7735 u28 28),(R u12 Z557 12)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5843 u117 117),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2547 121),Z6500,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3645,Z7039,Z3645,Z3645⟩⟩,⟨⟨(R u1 Z814 1),Z5377,(R Z7818 u104 104),(R u1 Z814 1)⟩,⟨Z1814,Z6014,Z1814,Z1814⟩,⟨(R u126 Z2813 126),Z6672,(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨Z3854,Z7185,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R Z4368 u63 63) u91 91) u127 127),(R Z7375 u116 116),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1114,(R Z5549 u93 93),Z1114,Z1114⟩,⟨(R u71 Z2018 71),Z6206,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R Z3118 u116 116) u128 128),(R Z6845 u28 28),(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4691 u63 63) u127 127),(R Z7596 u28 28),(R u7 Z344 7)⟩,⟨Z1316,(R (R Z5707 u63 63) u127 127),Z1316,Z1316⟩,⟨(R u12 Z2260 12),(R Z6384 u104 104),(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3501,Z6925,Z3501,Z3501⟩⟩,⟨⟨Z623,(R (R (R Z5221 u63 63) u91 91) u127 127),(R (R Z7754 u28 28) u104 104),Z623⟩,⟨(R u65 Z1695 65),(R (R Z5862 u63 63) u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2613,(R Z6538 u28 28),Z2613,Z2613⟩,⟨Z3710,Z7060,Z3710,Z3710⟩⟩,⟨⟨(R Z887 u20 20),(R (R Z5417 u63 63) u127 127),(R Z7845 u104 104),(R Z887 u20 20)⟩,⟨Z1830,Z6050,Z1830,Z1830⟩,⟨(R (R Z2873 u117 117) u127 127),(R Z6716 u80 80),(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩,⟨Z3881,(R Z7217 u28 28),Z3881,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4223 u109 109),(R Z7256 u28 28),(R u1 Z18 1)⟩,⟨(R u84 Z947 84),(R (R Z5450 u91 91) u117 117),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1874,Z6104,Z1874,Z1874⟩,⟨(R u57 Z2939 57),Z6752,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z269,Z4464,(R (R (R Z7451 u28 28) u80 80) u116 116),Z269⟩,⟨(R u71 Z1161 71),Z5598,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 Z2117 121),Z6272,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3331,(R Z6867 u116 116),Z3331,Z3331⟩⟩,⟨⟨(R u12 Z452 12),Z4930,(R Z7641 u116 116),(R u12 Z452 12)⟩,⟨(R u84 Z1438 84),Z5772,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2401,Z6434,Z2401,Z2401⟩,⟨Z3569,Z6975,Z3569,Z3569⟩⟩,⟨⟨(R (R (R Z704 u80 80) u94 94) u110 110),(R Z5290 u109 109),Z7779,(R (R (R Z704 u80 80) u94 94) u110 110)⟩,⟨Z1743,Z5956,Z1743,Z1743⟩,⟨(R Z2662 u116 116),(R Z6593 u116 116),(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3776,(R Z7097 u28 28),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4266,(R Z7278 u104 104),(R u65 Z34 65)⟩,⟨(R (R u84 Z1020 84) u116 116),(R Z5492 u91 91),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z1925,Z6142,Z1925,Z1925⟩,⟨(R u121 Z2959 121),Z6776,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u7 Z310 7),(R Z4539 u117 117),(R Z7491 u28 28),(R u7 Z310 7)⟩,⟨(R u84 Z1209 84),(R (R (R Z5649 u63 63) u117 117) u127 127),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R Z2188 u110 110),(R Z6318 u80 80),(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨Z3378,Z6889,Z3378,Z3378⟩⟩,⟨⟨Z493,(R Z4983 u109 109),(R Z7676 u116 116),Z493⟩,⟨(R Z1578 u63 63),(R Z5826 u109 109),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R (R Z2480 u46 46) u64 64),Z6468,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3615,(R Z7000 u28 28),Z3615,Z3615⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z5312 u63 63) u127 127),(R Z7796 u116 116),(R u71 Z749 71)⟩,⟨Z1763,Z5988,Z1763,Z1763⟩,⟨(R Z2691 u20 20),(R Z6636 u104 104),(R Z2691 u20 20),(R Z2691 u20 20)⟩,⟨Z3821,(R Z7143 u116 116),Z3821,Z3821⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4323 u91 91),(R Z7300 u80 80),(R u65 Z67 65)⟩,⟨Z1077,(R (R Z5513 u93 93) u109 109),Z1077,Z1077⟩,⟨Z1977,Z6180,Z1977,Z1977⟩,⟨(R u57 Z3022 57),Z6812,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z332 71),(R (R (R Z4648 u63 63) u109 109) u127 127),Z7569,(R u71 Z332 71)⟩,⟨(R u57 Z1242 57),(R Z5694 u117 117),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u43 Z2245 43),Z6354,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z3452,Z6906,Z3452,Z3452⟩⟩,⟨⟨(R (R u12 Z569 12) u28 28),Z5048,(R (R Z7739 u28 28) u116 116),(R (R u12 Z569 12) u28 28)⟩,⟨(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R (R Z5849 u63 63) u117 117) u127 127),(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R (R Z1656 u80 80) u94 94) u128 128)⟩,⟨Z2576,Z6510,Z2576,Z2576⟩,⟨Z3663,Z7046,Z3663,Z3663⟩⟩,⟨⟨(R u1 Z823 1),(R (R (R Z5396 u63 63) u109 109) u127 127),(R Z7823 u104 104),(R u1 Z823 1)⟩,⟨Z1818,(R Z6024 u116 116),Z1818,Z1818⟩,⟨(R Z2821 u117 117),(R (R Z6684 u104 104) u116 116),(R Z2821 u117 117),(R Z2821 u117 117)⟩,⟨Z3862,(R Z7193 u80 80),Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),(R (R Z4391 u93 93) u109 109),(R Z7427 u80 80),(R u84 Z183 84)⟩,⟨(R Z1124 u94 94),(R (R (R Z5562 u93 93) u109 109) u117 117),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u71 Z2023 71),(R Z6216 u104 104),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R Z3123 u116 116) u128 128),Z6849,(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩⟩,⟨⟨(R (R Z386 u80 80) u104 104),(R (R Z4706 u63 63) u127 127),Z7602,(R (R Z386 u80 80) u104 104)⟩,⟨(R Z1336 u94 94),Z5736,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2282,(R Z6396 u116 116),Z2282,Z2282⟩,⟨Z3519,(R (R Z6936 u28 28) u80 80),Z3519,Z3519⟩⟩,⟨⟨(R (R Z649 u93 93) u109 109),(R (R (R Z5234 u63 63) u93 93) u127 127),(R (R (R Z7761 u28 28) u104 104) u116 116),(R (R Z649 u93 93) u109 109)⟩,⟨(R u65 Z1704 65),Z5866,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2625,(R (R Z6549 u28 28) u104 104),Z2625,Z2625⟩,⟨Z3716,Z7064,Z3716,Z3716⟩⟩,⟨⟨Z899,(R (R (R Z5423 u91 91) u93 93) u109 109),(R Z7851 u116 116),Z899⟩,⟨Z1835,Z6058,Z1835,Z1835⟩,⟨(R (R Z2877 u117 117) u127 127),Z6722,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,⟨(R Z4062 u91 91),Z7224,(R Z4062 u91 91),(R Z4062 u91 91)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4084,Z7234,(R u1 Z4 1)⟩,⟨(R u84 Z906 84),(R (R Z5429 u91 91) u93 93),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1846,Z6074,Z1846,Z1846⟩,⟨Z2897,Z6732,Z2897,Z2897⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4408 u93 93) u117 117),(R Z7437 u80 80),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1132 7),(R Z5575 u93 93),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2044,Z6230,Z2044,Z2044⟩,⟨Z3317,(R Z6854 u116 116),Z3317,Z3317⟩⟩,⟨⟨(R u65 Z415 65),(R Z4715 u117 117),Z7614,(R u65 Z415 65)⟩,⟨Z1353,Z5741,Z1353,Z1353⟩,⟨(R (R Z2292 u76 76) u107 107),Z6408,(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,⟨Z3534,(R Z6943 u80 80),Z3534,Z3534⟩⟩,⟨⟨Z654,Z5245,(R Z7767 u28 28),Z654⟩,⟨Z1723,(R (R (R Z5871 u63 63) u117 117) u127 127),Z1723,Z1723⟩,⟨Z2632,(R Z6560 u28 28),Z2632,Z2632⟩,⟨Z3735,(R (R Z7072 u28 28) u80 80),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z4239 u117 117),Z7265,(R u65 Z23 65)⟩,⟨(R u84 Z999 84),(R Z5462 u91 91),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1888,Z6116,Z1888,Z1888⟩,⟨(R (R u57 Z2948 57) u61 61),Z6757,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨Z290,Z4474,(R (R Z7459 u80 80) u116 116),Z290⟩,⟨(R u71 Z1171 71),(R Z5625 u109 109),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2160,(R Z6294 u80 80),Z2160,Z2160⟩,⟨Z3341,(R Z6874 u104 104),Z3341,Z3341⟩⟩,⟨⟨Z473,Z4950,Z7652,Z473⟩,⟨Z1464,(R Z5779 u117 117),Z1464,Z1464⟩,⟨(R (R (R Z2450 u107 107) u109 109) u127 127),(R Z6444 u116 116),(R (R (R Z2450 u107 107) u109 109) u127 127),(R (R (R Z2450 u107 107) u109 109) u127 127)⟩,⟨Z3589,(R Z6980 u116 116),Z3589,Z3589⟩⟩,⟨⟨(R u7 Z714 7),(R Z5299 u117 117),Z7784,(R u7 Z714 7)⟩,⟨Z1752,Z5966,Z1752,Z1752⟩,⟨Z2668,Z6602,Z2668,Z2668⟩,⟨Z3784,(R Z7113 u104 104),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4292,Z7287,(R u1 Z39 1)⟩,⟨Z1038,(R (R (R Z5498 u63 63) u91 91) u127 127),Z1038,Z1038⟩,⟨(R (R Z1948 u46 46) u54 54),Z6154,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u121 Z2964 121),(R (R Z6788 u80 80) u104 104),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4575 u117 117),Z7508,(R u71 Z320 71)⟩,⟨(R u84 Z1220 84),Z5660,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u43 Z2202 43),(R (R Z6329 u80 80) u104 104),(R u43 Z2202 43),(R u43 Z2202 43)⟩,⟨Z3386,Z6894,Z3386,Z3386⟩⟩,⟨⟨(R (R (R Z544 u76 76) u91 91) u107 107),(R (R Z5001 u63 63) u127 127),Z7701,(R (R (R Z544 u76 76) u91 91) u107 107)⟩,⟨(R (R Z1603 u93 93) u127 127),(R (R Z5832 u109 109) u117 117),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨(R u57 Z2509 57),Z6484,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3621,(R Z7007 u116 116),Z3621,Z3621⟩⟩,⟨⟨(R u12 Z770 12),(R (R Z5351 u63 63) u127 127),Z7804,(R u12 Z770 12)⟩,⟨(R u43 Z1779 43),Z5998,(R u43 Z1779 43),(R u43 Z1779 43)⟩,⟨Z2738,Z6650,Z2738,Z2738⟩,⟨Z3827,(R Z7163 u104 104),Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4352 u91 91),Z7337,(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R Z5524 u93 93) u109 109),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u7 Z1990 7),Z6192,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R (R Z3069 u91 91) u107 107) u127 127),Z6826,(R (R (R Z3069 u91 91) u107 107) u127 127),(R (R (R Z3069 u91 91) u107 107) u127 127)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4670 u63 63) u127 127),(R Z7589 u28 28),(R u7 Z337 7)⟩,⟨(R u121 Z1271 121),Z5700,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u43 (R u12 Z2252 12) 43),(R Z6364 u28 28),(R u43 (R u12 Z2252 12) 43),(R u43 (R u12 Z2252 12) 43)⟩,⟨Z3472,Z6914,Z3472,Z3472⟩⟩,⟨⟨Z605,(R (R Z5055 u63 63) u127 127),(R Z7744 u28 28),Z605⟩,⟨(R u1 Z1672 1),Z5855,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2596,Z6522,Z2596,Z2596⟩,⟨Z3689,(R Z7053 u80 80),Z3689,Z3689⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z5407 u63 63) u127 127),Z7829,(R u65 Z853 65)⟩,⟨Z1823,Z6034,Z1823,Z1823⟩,⟨Z2832,(R Z6704 u116 116),Z2832,Z2832⟩,⟨Z3873,(R Z7198 u80 80),Z3873,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z4108 u117 117),(R Z7249 u28 28),(R u1 Z10 1)⟩,⟨Z915,(R Z5433 u91 91),Z915,Z915⟩,⟨(R (R Z1865 u104 104) u116 116),(R Z6084 u104 104),(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨Z2908,Z6741,Z2908,Z2908⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R (R Z4420 u63 63) u93 93) u127 127),(R Z7443 u80 80),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1141 7),(R (R (R Z5580 u63 63) u93 93) u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2054,Z6244,Z2054,Z2054⟩,⟨Z3321,Z6859,Z3321,Z3321⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4728 u63 63) u127 127),(R (R Z7625 u104 104) u116 116),(R u65 Z424 65)⟩,⟨Z1360,Z5745,Z1360,Z1360⟩,⟨Z2308,Z6418,Z2308,Z2308⟩,⟨Z3548,Z6955,Z3548,Z3548⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z5266,Z7772,(R (R Z677 u30 30) u46 46)⟩,⟨Z1730,Z5906,Z1730,Z1730⟩,⟨Z2655,(R Z6568 u28 28),Z2655,Z2655⟩,⟨Z3756,(R Z7076 u80 80),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4249 u63 63) u127 127),Z7269,(R u65 Z27 65)⟩,⟨(R u84 Z1007 84),(R Z5471 u91 91),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1897,Z6126,Z1897,Z1897⟩,⟨(R u121 Z2952 121),Z6761,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z295,(R Z4499 u117 117),(R (R Z7469 u80 80) u104 104),Z295⟩,⟨Z1177,Z5636,Z1177,Z1177⟩,⟨Z2166,(R Z6304 u80 80),Z2166,Z2166⟩,⟨Z3355,(R Z6879 u116 116),Z3355,Z3355⟩⟩,⟨⟨Z485,(R Z4960 u91 91),Z7657,Z485⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R (R Z5785 u63 63) u117 117) u127 127),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2454,Z6452,Z2454,Z2454⟩,⟨Z3596,(R Z6990 u116 116),Z3596,Z3596⟩⟩,⟨⟨(R u7 Z722 7),Z5305,(R (R Z7789 u104 104) u116 116),(R u7 Z722 7)⟩,⟨Z1756,Z5974,Z1756,Z1756⟩,⟨Z2674,(R Z6612 u104 104),Z2674,Z2674⟩,⟨Z3800,(R Z7129 u28 28),Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4310 u63 63) u127 127),Z7291,(R u1 Z43 1)⟩,⟨Z1049,(R (R (R Z5502 u63 63) u91 91) u127 127),Z1049,Z1049⟩,⟨Z1960,Z6166,Z1960,Z1960⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6794,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4631 u109 109),(R Z7520 u116 116),(R u71 Z325 71)⟩,⟨(R u84 Z1225 84),(R Z5668 u117 117),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u43 Z2208 43),(R Z6340 u80 80),(R u43 Z2208 43),(R u43 Z2208 43)⟩,⟨Z3434,Z6898,Z3434,Z3434⟩⟩,⟨⟨(R u12 Z551 12),(R (R Z5020 u63 63) u127 127),(R Z7728 u116 116),(R u12 Z551 12)⟩,⟨Z1614,(R (R (R Z5837 u63 63) u109 109) u127 127),Z1614,Z1614⟩,⟨(R u121 Z2535 121),(R Z6494 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3641,Z7026,Z3641,Z3641⟩⟩,⟨⟨(R u12 Z777 12),Z5370,(R (R Z7810 u104 104) u116 116),(R u12 Z777 12)⟩,⟨Z1797,Z6008,Z1797,Z1797⟩,⟨(R (R Z2744 u54 54) u61 61),Z6664,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3833,(R Z7173 u80 80),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4364 u91 91),Z7363,(R u71 (R u65 Z115 65) 71)⟩,⟨Z1108,(R (R Z5534 u93 93) u109 109),Z1108,Z1108⟩,⟨(R u7 Z1996 7),Z6200,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z6841 u28 28),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u7 Z341 7),Z4683,(R Z7593 u28 28),(R u7 Z341 7)⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R (R Z5704 u63 63) u117 117) u127 127),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2256,Z6376,Z2256,Z2256⟩,⟨Z3496,(R Z6922 u28 28),Z3496,Z3496⟩⟩,⟨⟨Z618,(R Z5209 u91 91),(R Z7750 u28 28),Z618⟩,⟨(R u65 Z1689 65),(R (R (R Z5859 u63 63) u117 117) u127 127),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2610 u116 116),Z6530,(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3696,Z7057,Z3696,Z3696⟩⟩,⟨⟨Z864,(R (R (R Z5414 u63 63) u117 117) u127 127),(R (R Z7835 u104 104) u116 116),Z864⟩,⟨Z1827,(R Z6044 u80 80),Z1827,Z1827⟩,⟨(R Z2851 u63 63),Z6713,(R Z2851 u63 63),(R Z2851 u63 63)⟩,⟨Z3877,Z7204,Z3877,Z3877⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4196 u91 91),(R Z7253 u28 28),(R u1 Z15 1)⟩,⟨(R Z942 u20 20),(R (R (R Z5442 u63 63) u91 91) u127 127),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R (R Z1870 u104 104) u116 116),(R Z6096 u116 116),(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨(R (R (R Z2929 u104 104) u116 116) u128 128),(R Z6746 u116 116),(R (R (R Z2929 u104 104) u116 116) u128 128),(R (R (R Z2929 u104 104) u116 116) u128 128)⟩⟩,⟨⟨Z262,Z4444,(R (R (R Z7448 u28 28) u80 80) u104 104),Z262⟩,⟨(R u7 Z1148 7),(R (R (R Z5585 u63 63) u93 93) u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u57 (R u43 Z2086 43) 57),Z6260,(R u57 (R u43 Z2086 43) 57),(R u57 (R u43 Z2086 43) 57)⟩,⟨Z3326,(R Z6864 u104 104),Z3326,Z3326⟩⟩,⟨⟨(R u65 Z431 65),(R Z4922 u91 91),Z7634,(R u65 Z431 65)⟩,⟨(R u84 Z1431 84),(R (R Z5751 u63 63) u127 127),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6428,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3564,Z6965,Z3564,Z3564⟩⟩,⟨⟨(R (R (R Z701 u80 80) u94 94) u110 110),Z5275,Z7776,(R (R (R Z701 u80 80) u94 94) u110 110)⟩,⟨Z1739,Z5930,Z1739,Z1739⟩,⟨Z2659,(R Z6584 u104 104),Z2659,Z2659⟩,⟨Z3762,Z7083,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4256 u91 91),Z7275,(R u65 Z31 65)⟩,⟨(R u84 Z1017 84),(R (R Z5485 u91 91) u109 109),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R (R Z1922 u109 109) u117 117),Z6136,(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨(R u121 Z2956 121),Z6771,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4523 u109 109),(R (R Z7482 u80 80) u104 104),(R u7 Z302 7)⟩,⟨(R Z1203 u20 20),(R Z5643 u117 117),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R Z2185 u110 110),(R (R Z6312 u28 28) u80 80),(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨Z3373,(R Z6886 u80 80),Z3373,Z3373⟩⟩,⟨⟨(R Z489 u76 76),(R Z4968 u93 93),Z7672,(R Z489 u76 76)⟩,⟨Z1565,(R Z5818 u109 109),Z1565,Z1565⟩,⟨Z2472,Z6462,Z2472,Z2472⟩,⟨Z3611,(R (R Z6996 u28 28) u104 104),Z3611,Z3611⟩⟩,⟨⟨(R u71 Z745 71),(R (R (R Z5309 u63 63) u117 117) u127 127),Z7793,(R u71 Z745 71)⟩,⟨Z1760,Z5982,Z1760,Z1760⟩,⟨Z2683,Z6628,Z2683,Z2683⟩,⟨Z3808,(R (R Z7135 u28 28) u116 116),Z3808,Z3808⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4319 u91 91),(R (R Z7297 u28 28) u80 80),(R u65 Z64 65)⟩,⟨(R (R Z1074 u93 93) u117 117),(R (R (R Z5507 u63 63) u91 91) u127 127),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R (R Z1974 u104 104) u110 110),(R Z6174 u80 80),(R (R Z1974 u104 104) u110 110),(R (R Z1974 u104 104) u110 110)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6806,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4640 u109 109),(R Z7550 u116 116),(R u71 Z329 71)⟩,⟨Z1232,(R (R (R Z5686 u63 63) u109 109) u127 127),Z1232,Z1232⟩,⟨Z2242,(R Z6348 u80 80),Z2242,Z2242⟩,⟨Z3445,(R Z6902 u80 80),Z3445,Z3445⟩⟩,⟨⟨(R u12 Z559 12),Z5040,(R (R Z7736 u28 28) u104 104),(R u12 Z559 12)⟩,⟨Z1637,Z5844,Z1637,Z1637⟩,⟨(R u121 Z2548 121),Z6502,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3649,Z7040,Z3649,Z3649⟩⟩,⟨⟨(R u1 Z817 1),Z5379,Z7820,(R u1 Z817 1)⟩,⟨(R Z1815 u107 107),Z6018,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u126 Z2815 126),(R Z6674 u104 104),(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z3859,(R Z7190 u80 80),Z3859,Z3859⟩⟩⟩,⟨⟨⟨Z141,(R Z4372 u93 93),(R (R Z7390 u104 104) u116 116),Z141⟩,⟨Z1118,(R (R (R Z5550 u63 63) u93 93) u127 127),Z1118,Z1118⟩,⟨(R u71 Z2019 71),Z6208,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R Z3119 u116 116) u128 128),(R (R Z6846 u28 28) u116 116),(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4692 u63 63) u127 127),Z7597,(R u71 Z361 71)⟩,⟨Z1317,Z5714,Z1317,Z1317⟩,⟨(R u12 Z2261 12),Z6386,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3505,Z6926,Z3505,Z3505⟩⟩,⟨⟨Z625,(R Z5222 u93 93),(R Z7755 u28 28),Z625⟩,⟨(R u65 Z1698 65),(R Z5863 u117 117),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2619,(R Z6542 u28 28),Z2619,Z2619⟩,⟨Z3712,Z7061,Z3712,Z3712⟩⟩,⟨⟨(R u84 Z891 84),(R (R Z5418 u91 91) u93 93),(R (R Z7846 u104 104) u116 116),(R u84 Z891 84)⟩,⟨Z1831,Z6052,Z1831,Z1831⟩,⟨(R Z2874 u117 117),Z6717,(R Z2874 u117 117),(R Z2874 u117 117)⟩,⟨Z3966,Z7218,Z3966,Z3966⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4224 u109 109),Z7258,(R u65 Z19 65)⟩,⟨(R u84 Z950 84),(R (R (R Z5453 u63 63) u91 91) u127 127),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1876,Z6108,Z1876,Z1876⟩,⟨(R u57 Z2940 57),Z6753,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z270,(R (R Z4466 u63 63) u127 127),(R (R Z7452 u28 28) u80 80),Z270⟩,⟨(R u71 Z1163 71),Z5601,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 Z2119 121),(R Z6276 u104 104),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3333,Z6868,Z3333,Z3333⟩⟩,⟨⟨(R u12 Z453 12),Z4934,(R Z7645 u28 28),(R u12 Z453 12)⟩,⟨(R (R Z1443 u76 76) u91 91),(R (R Z5773 u63 63) u127 127),(R (R Z1443 u76 76) u91 91),(R (R Z1443 u76 76) u91 91)⟩,⟨(R u43 Z2402 43),Z6436,(R u43 Z2402 43),(R u43 Z2402 43)⟩,⟨Z3570,Z6976,Z3570,Z3570⟩⟩,⟨⟨Z705,(R (R (R Z5291 u63 63) u109 109) u127 127),(R Z7780 u116 116),Z705⟩,⟨Z1744,Z5958,Z1744,Z1744⟩,⟨(R Z2663 u116 116),(R Z6596 u116 116),(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3778,(R Z7102 u104 104),Z3778,Z3778⟩⟩⟩,⟨⟨⟨Z35,Z4275,Z7280,Z35⟩,⟨(R (R u84 Z1021 84) u116 116),(R (R (R Z5493 u63 63) u91 91) u127 127),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z1928,Z6144,Z1928,Z1928⟩,⟨(R u121 Z2960 121),(R Z6777 u116 116),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u7 Z313 7),Z4544,Z7492,(R u7 Z313 7)⟩,⟨(R u84 Z1213 84),Z5650,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u43 Z2194 43),(R Z6320 u80 80),(R u43 Z2194 43),(R u43 Z2194 43)⟩,⟨Z3380,Z6890,Z3380,Z3380⟩⟩,⟨⟨(R u43 (R u12 Z503 12) 43),Z4985,(R Z7688 u28 28),(R u43 (R u12 Z503 12) 43)⟩,⟨(R Z1579 u63 63),(R (R (R Z5827 u63 63) u109 109) u127 127),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R (R (R Z2501 u104 104) u110 110) u128 128),Z6472,(R (R (R Z2501 u104 104) u110 110) u128 128),(R (R (R Z2501 u104 104) u110 110) u128 128)⟩,⟨Z3616,Z7002,Z3616,Z3616⟩⟩,⟨⟨(R u71 Z751 71),(R Z5325 u91 91),(R Z7798 u104 104),(R u71 Z751 71)⟩,⟨Z1764,(R Z5990 u28 28),Z1764,Z1764⟩,⟨(R Z2692 u20 20),Z6638,(R Z2692 u20 20),(R Z2692 u20 20)⟩,⟨Z3823,(R Z7147 u104 104),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4328 u91 91),(R (R Z7305 u80 80) u116 116),(R u65 Z68 65)⟩,⟨Z1079,(R (R Z5517 u93 93) u117 117),Z1079,Z1079⟩,⟨(R u7 Z1981 7),Z6182,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 (R u43 Z3032 43) 57),Z6817,(R u57 (R u43 Z3032 43) 57),(R u57 (R u43 Z3032 43) 57)⟩⟩,⟨⟨(R u71 Z333 71),Z4651,Z7571,(R u71 Z333 71)⟩,⟨(R u57 Z1244 57),Z5695,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u43 (R u12 Z2246 12) 43),Z6356,(R u43 (R u12 Z2246 12) 43),(R u43 (R u12 Z2246 12) 43)⟩,⟨Z3454,Z6909,Z3454,Z3454⟩⟩,⟨⟨(R (R u12 Z570 12) u28 28),Z5049,(R Z7740 u28 28),(R (R u12 Z570 12) u28 28)⟩,⟨(R (R (R Z1658 u80 80) u94 94) u128 128),Z5850,(R (R (R Z1658 u80 80) u94 94) u128 128),(R (R (R Z1658 u80 80) u94 94) u128 128)⟩,⟨(R Z2581 u54 54),Z6512,(R Z2581 u54 54),(R Z2581 u54 54)⟩,⟨Z3666,Z7047,Z3666,Z3666⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z5402 u63 63) u127 127),(R (R Z7825 u104 104) u116 116),(R u65 Z840 65)⟩,⟨Z1819,Z6026,Z1819,Z1819⟩,⟨Z2825,(R Z6686 u104 104),Z2825,Z2825⟩,⟨Z3863,(R Z7194 u80 80),Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u84 Z186 84),(R (R Z4392 u93 93) u109 109),(R Z7428 u80 80),(R u84 Z186 84)⟩,⟨(R Z1126 u94 94),(R (R Z5563 u93 93) u109 109),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R Z2024 u104 104),Z6218,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),Z6850,(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64)⟩⟩,⟨⟨Z387,(R (R Z4707 u63 63) u127 127),(R Z7603 u116 116),Z387⟩,⟨(R Z1337 u94 94),(R (R Z5737 u63 63) u127 127),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2285,Z6398,Z2285,Z2285⟩,⟨Z3521,(R Z6937 u80 80),Z3521,Z3521⟩⟩,⟨⟨(R (R Z650 u93 93) u109 109),Z5236,(R Z7763 u28 28),(R (R Z650 u93 93) u109 109)⟩,⟨Z1706,(R (R Z5867 u63 63) u127 127),Z1706,Z1706⟩,⟨Z2626,(R (R Z6550 u28 28) u104 104),Z2626,Z2626⟩,⟨Z3718,(R Z7066 u116 116),Z3718,Z3718⟩⟩,⟨⟨(R u84 Z901 84),(R (R Z5424 u91 91) u93 93),(R Z7852 u116 116),(R u84 Z901 84)⟩,⟨Z1836,Z6060,Z1836,Z1836⟩,⟨Z2878,Z6724,Z2878,Z2878⟩,⟨(R Z4064 u91 91),Z7227,(R Z4064 u91 91),(R Z4064 u91 91)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4091 u109 109),Z7235,(R u1 Z5 1)⟩,⟨Z907,(R (R (R (R Z5430 u63 63) u91 91) u93 93) u127 127),Z907,Z907⟩,⟨Z1848,Z6076,Z1848,Z1848⟩,⟨(R (R Z2899 u54 54) u64 64),(R Z6733 u80 80),(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4412 u93 93),(R (R Z7439 u80 80) u104 104),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1135 7),(R (R (R Z5576 u63 63) u93 93) u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2047,Z6232,Z2047,Z2047⟩,⟨Z3318,Z6856,Z3318,Z3318⟩⟩,⟨⟨(R u65 Z418 65),(R Z4716 u117 117),Z7615,(R u65 Z418 65)⟩,⟨Z1355,(R (R Z5742 u63 63) u127 127),Z1355,Z1355⟩,⟨(R (R Z2293 u76 76) u107 107),(R Z6409 u28 28),(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,⟨Z3545,(R (R Z6944 u80 80) u116 116),Z3545,Z3545⟩⟩,⟨⟨Z657,(R (R Z5246 u63 63) u127 127),(R (R Z7768 u28 28) u116 116),Z657⟩,⟨Z1724,(R (R Z5872 u63 63) u127 127),Z1724,Z1724⟩,⟨Z2634,(R (R Z6562 u28 28) u116 116),Z2634,Z2634⟩,⟨Z3737,(R Z7073 u80 80),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z4240 u117 117),Z7266,(R u65 Z24 65)⟩,⟨(R u84 Z1001 84),(R (R (R Z5463 u63 63) u91 91) u127 127),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1893,Z6118,Z1893,Z1893⟩,⟨(R u121 Z2949 121),Z6758,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z292,(R Z4483 u109 109),(R Z7461 u80 80),Z292⟩,⟨(R u71 Z1172 71),(R (R (R Z5631 u63 63) u109 109) u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2161 u46 46),(R Z6296 u80 80),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3351,(R Z6875 u104 104),Z3351,Z3351⟩⟩,⟨⟨Z476,(R (R Z4951 u63 63) u127 127),Z7653,Z476⟩,⟨(R (R Z1469 u30 30) u61 61),Z5781,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R (R Z2451 u109 109) u127 127),Z6446,(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,⟨Z3591,Z6985,Z3591,Z3591⟩⟩,⟨⟨(R u7 Z716 7),Z5301,(R Z7785 u116 116),(R u7 Z716 7)⟩,⟨Z1753,Z5968,Z1753,Z1753⟩,⟨Z2669,Z6604,Z2669,Z2669⟩,⟨Z3793,(R Z7118 u28 28),Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4300 u117 117),(R Z7288 u116 116),(R u1 Z40 1)⟩,⟨Z1044,(R (R Z5499 u91 91) u117 117),Z1044,Z1044⟩,⟨(R (R Z1949 u46 46) u54 54),Z6160,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6789 u80 80),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u71 Z321 71),Z4580,(R Z7510 u116 116),(R u71 Z321 71)⟩,⟨(R u84 Z1221 84),Z5661,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u43 Z2204 43),(R (R Z6330 u80 80) u104 104),(R u43 Z2204 43),(R u43 Z2204 43)⟩,⟨Z3388,Z6895,Z3388,Z3388⟩⟩,⟨⟨(R u12 Z547 12),Z5016,(R Z7703 u116 116),(R u12 Z547 12)⟩,⟨(R (R Z1604 u91 91) u127 127),(R (R (R (R Z5834 u63 63) u109 109) u117 117) u127 127),(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,⟨(R u57 Z2512 57),(R Z6486 u116 116),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3632,Z7010,Z3632,Z3632⟩⟩,⟨⟨(R u12 Z771 12),Z5352,(R Z7806 u116 116),(R u12 Z771 12)⟩,⟨Z1788,Z6002,Z1788,Z1788⟩,⟨(R (R Z2740 u54 54) u61 61),Z6652,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3829,(R Z7164 u104 104),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4356 u91 91) u117 117),(R (R Z7357 u28 28) u104 104),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5530 u93 93),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u7 Z1992 7),(R Z6193 u28 28),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3071,Z6832,Z3071,Z3071⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4671 u63 63) u127 127),(R Z7590 u28 28),(R u7 Z338 7)⟩,⟨(R (R Z1282 u91 91) u93 93),(R (R Z5701 u63 63) u127 127),(R (R Z1282 u91 91) u93 93),(R (R Z1282 u91 91) u93 93)⟩,⟨Z2253,Z6368,Z2253,Z2253⟩,⟨Z3488,(R Z6915 u116 116),Z3488,Z3488⟩⟩,⟨⟨Z606,(R (R Z5056 u63 63) u127 127),(R (R Z7746 u28 28) u116 116),Z606⟩,⟨(R u1 Z1674 1),(R (R Z5856 u63 63) u127 127),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2605,Z6524,Z2605,Z2605⟩,⟨Z3690,Z7054,Z3690,Z3690⟩⟩,⟨⟨(R u65 Z854 65),Z5409,(R Z7830 u116 116),(R u65 Z854 65)⟩,⟨Z1824,Z6036,Z1824,Z1824⟩,⟨Z2837,Z6708,Z2837,Z2837⟩,⟨Z3874,(R Z7199 u80 80),Z3874,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4116,(R Z7250 u28 28),(R u1 Z11 1)⟩,⟨Z917,(R (R Z5439 u91 91) u117 117),Z917,Z917⟩,⟨(R (R Z1867 u104 104) u116 116),Z6086,(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨(R (R (R Z2925 u104 104) u116 116) u128 128),(R Z6743 u104 104),(R (R (R Z2925 u104 104) u116 116) u128 128),(R (R (R Z2925 u104 104) u116 116) u128 128)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4424,(R (R Z7444 u28 28) u80 80),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1143 7),(R (R Z5581 u93 93) u117 117),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2055,Z6248,Z2055,Z2055⟩,⟨Z3322,Z6860,Z3322,Z3322⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4730 u63 63) u127 127),(R Z7626 u104 104),(R u65 Z427 65)⟩,⟨(R Z1363 u28 28),(R (R Z5746 u63 63) u127 127),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2310,Z6420,Z2310,Z2310⟩,⟨Z3550,(R Z6957 u116 116),Z3550,Z3550⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R Z5267 u63 63) u127 127),Z7773,(R (R Z678 u30 30) u46 46)⟩,⟨Z1734,Z5910,Z1734,Z1734⟩,⟨Z2656,Z6572,Z2656,Z2656⟩,⟨Z3758,(R (R Z7077 u80 80) u104 104),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4251 u63 63) u127 127),(R Z7270 u116 116),(R u65 Z28 65)⟩,⟨(R u84 Z1008 84),(R (R (R Z5472 u63 63) u91 91) u127 127),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R Z1919 u109 109),Z6128,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u121 Z2953 121),(R Z6762 u116 116),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z296,Z4504,(R (R Z7472 u80 80) u116 116),Z296⟩,⟨Z1182,(R (R Z5637 u63 63) u127 127),Z1182,Z1182⟩,⟨Z2171,(R Z6306 u80 80),Z2171,Z2171⟩,⟨Z3357,(R Z6881 u116 116),Z3357,Z3357⟩⟩,⟨⟨Z486,(R Z4961 u91 91),(R Z7658 u116 116),Z486⟩,⟨Z1553,Z5786,Z1553,Z1553⟩,⟨Z2459,(R Z6456 u28 28),Z2459,Z2459⟩,⟨Z3608,(R Z6993 u28 28),Z3608,Z3608⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z5306 u63 63) u127 127),(R Z7790 u104 104),(R u7 Z723 7)⟩,⟨Z1757,Z5976,Z1757,Z1757⟩,⟨Z2677,Z6614,Z2677,Z2677⟩,⟨Z3801,(R Z7130 u28 28),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4311 u63 63) u127 127),(R Z7293 u80 80),(R u1 Z45 1)⟩,⟨(R Z1070 u93 93),(R (R Z5504 u91 91) u117 117),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z1969,Z6168,Z1969,Z1969⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6795,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4635 u109 109) u117 117),Z7532,(R u71 Z326 71)⟩,⟨(R u84 Z1226 84),Z5669,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u43 Z2210 43),(R (R Z6342 u80 80) u116 116),(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨Z3437,(R Z6899 u116 116),Z3437,Z3437⟩⟩,⟨⟨(R u12 Z553 12),(R (R (R Z5035 u63 63) u109 109) u127 127),Z7729,(R u12 Z553 12)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5841,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2541 121),(R Z6496 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3642,Z7037,Z3642,Z3642⟩⟩,⟨⟨Z782,(R (R Z5372 u63 63) u127 127),(R Z7813 u116 116),Z782⟩,⟨Z1803,(R Z6010 u104 104),Z1803,Z1803⟩,⟨(R u126 Z2809 126),(R Z6666 u116 116),(R u126 Z2809 126),(R u126 Z2809 126)⟩,⟨Z3835,Z7176,Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R Z4366 u63 63) u91 91) u127 127),Z7367,(R u71 (R u65 Z125 65) 71)⟩,⟨Z1109,(R (R (R Z5541 u63 63) u93 93) u127 127),Z1109,Z1109⟩,⟨(R u7 Z1997 7),Z6202,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R Z3097 u28 28) u64 64),(R (R Z6843 u28 28) u104 104),(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R u7 Z342 7),Z4684,(R Z7594 u28 28),(R u7 Z342 7)⟩,⟨(R Z1312 u28 28),Z5705,(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u12 Z2257 12),Z6380,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z3498,Z6923,Z3498,Z3498⟩⟩,⟨⟨Z620,(R Z5219 u91 91),(R (R Z7752 u28 28) u116 116),Z620⟩,⟨(R u65 Z1692 65),Z5860,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2611,Z6532,Z2611,Z2611⟩,⟨Z3707,(R Z7058 u28 28),Z3707,Z3707⟩⟩,⟨⟨Z882,Z5415,(R Z7842 u116 116),Z882⟩,⟨Z1828,Z6046,Z1828,Z1828⟩,⟨Z2858,Z6714,Z2858,Z2858⟩,⟨Z3878,(R Z7205 u28 28),Z3878,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4200 u93 93),(R Z7254 u28 28),(R u1 Z16 1)⟩,⟨Z943,(R Z5448 u91 91),Z943,Z943⟩,⟨Z1871,Z6100,Z1871,Z1871⟩,⟨(R (R (R Z2930 u104 104) u116 116) u128 128),Z6748,(R (R (R Z2930 u104 104) u116 116) u128 128),(R (R (R Z2930 u104 104) u116 116) u128 128)⟩⟩,⟨⟨Z267,Z4452,(R (R Z7449 u28 28) u80 80),Z267⟩,⟨(R u7 Z1149 7),(R (R (R Z5586 u63 63) u93 93) u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u57 Z2089 57),Z6264,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3327,Z6865,Z3327,Z3327⟩⟩,⟨⟨Z440,(R Z4923 u93 93),Z7636,Z440⟩,⟨Z1433,(R (R Z5752 u63 63) u127 127),Z1433,Z1433⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z6430 u104 104),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3566,(R Z6972 u28 28),Z3566,Z3566⟩⟩,⟨⟨(R (R (R Z702 u80 80) u94 94) u110 110),(R (R Z5276 u63 63) u127 127),(R Z7777 u104 104),(R (R (R Z702 u80 80) u94 94) u110 110)⟩,⟨Z1740,Z5942,Z1740,Z1740⟩,⟨(R Z2660 u116 116),Z6588,(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3763,Z7084,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4260 u93 93),(R Z7276 u116 116),(R u65 Z32 65)⟩,⟨(R (R u84 Z1018 84) u116 116),(R (R (R (R Z5487 u63 63) u91 91) u109 109) u127 127),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R (R Z1923 u109 109) u117 117),Z6138,(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R u121 Z2957 121),Z6772,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4524 u109 109),(R Z7483 u80 80),(R u7 Z305 7)⟩,⟨(R Z1205 u20 20),(R (R Z5646 u63 63) u127 127),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2186,(R Z6314 u80 80),Z2186,Z2186⟩,⟨Z3375,Z6887,Z3375,Z3375⟩⟩,⟨⟨(R Z490 u76 76),(R (R Z4971 u93 93) u109 109),(R Z7673 u104 104),(R Z490 u76 76)⟩,⟨Z1574,(R Z5821 u109 109),Z1574,Z1574⟩,⟨(R (R Z2475 u46 46) u64 64),Z6464,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3613,(R Z6997 u28 28),Z3613,Z3613⟩⟩,⟨⟨(R u71 Z746 71),Z5310,(R Z7794 u116 116),(R u71 Z746 71)⟩,⟨Z1761,Z5984,Z1761,Z1761⟩,⟨(R Z2689 u20 20),Z6632,(R Z2689 u20 20),(R Z2689 u20 20)⟩,⟨Z3809,(R Z7136 u28 28),Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4320 u91 91),(R Z7298 u80 80),(R u65 Z65 65)⟩,⟨(R (R Z1075 u93 93) u117 117),(R (R (R Z5508 u63 63) u91 91) u127 127),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R Z1975 u110 110),(R Z6176 u80 80),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨Z3018,(R Z6808 u28 28),Z3018,Z3018⟩⟩,⟨⟨(R u71 Z330 71),(R Z4644 u109 109),(R (R Z7559 u104 104) u116 116),(R u71 Z330 71)⟩,⟨Z1235,(R (R Z5692 u63 63) u127 127),Z1235,Z1235⟩,⟨(R u43 Z2243 43),Z6350,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3446,Z6903,Z3446,Z3446⟩⟩,⟨⟨(R u12 Z561 12),(R (R Z5041 u63 63) u127 127),(R Z7737 u28 28),(R u12 Z561 12)⟩,⟨(R (R Z1654 u94 94) u128 128),(R (R Z5846 u63 63) u127 127),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R Z2556 u117 117),Z6506,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3651,Z7041,Z3651,Z3651⟩⟩,⟨⟨(R u1 Z819 1),Z5380,(R Z7821 u116 116),(R u1 Z819 1)⟩,⟨(R Z1816 u107 107),Z6020,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u126 Z2816 126),(R Z6680 u104 104),(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3860,(R Z7191 u80 80),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4380 u93 93),(R (R Z7413 u28 28) u80 80),(R Z164 u20 20)⟩,⟨Z1121,(R (R Z5559 u93 93) u109 109),Z1121,Z1121⟩,⟨(R u71 Z2021 71),Z6212,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R Z3120 u128 128),(R Z6847 u28 28),(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4696 u117 117),Z7598,(R u71 Z363 71)⟩,⟨Z1322,Z5715,Z1322,Z1322⟩,⟨Z2279,Z6392,Z2279,Z2279⟩,⟨Z3506,(R Z6930 u116 116),Z3506,Z3506⟩⟩,⟨⟨Z626,(R (R Z5227 u93 93) u109 109),(R (R Z7759 u28 28) u104 104),Z626⟩,⟨(R u65 Z1700 65),(R Z5864 u117 117),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2620,(R Z6544 u28 28),Z2620,Z2620⟩,⟨Z3713,Z7062,Z3713,Z3713⟩⟩,⟨⟨(R u84 Z892 84),(R (R Z5419 u91 91) u93 93),(R (R Z7848 u104 104) u116 116),(R u84 Z892 84)⟩,⟨Z1832,Z6054,Z1832,Z1832⟩,⟨(R (R Z2875 u117 117) u127 127),Z6719,(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩,⟨Z4056,Z7220,Z4056,Z4056⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4227,Z7261,(R u65 Z20 65)⟩,⟨(R Z969 u91 91),(R Z5454 u91 91),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1879,(R Z6110 u80 80),Z1879,Z1879⟩,⟨(R u57 Z2945 57),(R Z6754 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z271,(R (R Z4467 u63 63) u127 127),(R (R Z7456 u80 80) u104 104),Z271⟩,⟨(R u71 Z1165 71),Z5606,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2136,Z6284,Z2136,Z2136⟩,⟨Z3335,(R Z6869 u104 104),Z3335,Z3335⟩⟩,⟨⟨(R u12 Z456 12),Z4935,(R Z7648 u28 28),(R u12 Z456 12)⟩,⟨Z1458,(R Z5775 u117 117),Z1458,Z1458⟩,⟨(R Z2425 u63 63),Z6438,(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3572,(R Z6977 u104 104),Z3572,Z3572⟩⟩,⟨⟨(R u7 Z707 7),Z5296,Z7781,(R u7 Z707 7)⟩,⟨Z1746,Z5960,Z1746,Z1746⟩,⟨(R Z2664 u116 116),Z6597,(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3780,Z7107,Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4276,(R Z7283 u104 104),(R u1 Z36 1)⟩,⟨(R (R u84 Z1022 84) u116 116),(R Z5494 u91 91),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨Z1931,Z6148,Z1931,Z1931⟩,⟨(R u121 Z2961 121),(R (R Z6783 u28 28) u80 80),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z316 7),Z4548,Z7503,(R u7 Z316 7)⟩,⟨(R u84 Z1215 84),(R (R Z5651 u63 63) u127 127),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u43 Z2196 43),(R Z6322 u80 80),(R u43 Z2196 43),(R u43 Z2196 43)⟩,⟨Z3382,(R Z6891 u28 28),Z3382,Z3382⟩⟩,⟨⟨(R (R Z540 u76 76) u91 91),Z4988,(R Z7690 u28 28),(R (R Z540 u76 76) u91 91)⟩,⟨(R (R Z1600 u91 91) u93 93),(R (R Z5828 u109 109) u117 117),(R (R Z1600 u91 91) u93 93),(R (R Z1600 u91 91) u93 93)⟩,⟨(R (R (R (R Z2504 u80 80) u104 104) u110 110) u128 128),(R Z6474 u104 104),(R (R (R (R Z2504 u80 80) u104 104) u110 110) u128 128),(R (R (R (R Z2504 u80 80) u104 104) u110 110) u128 128)⟩,⟨Z3618,(R Z7004 u104 104),Z3618,Z3618⟩⟩,⟨⟨(R Z754 u80 80),(R (R (R Z5326 u63 63) u91 91) u127 127),Z7799,(R Z754 u80 80)⟩,⟨Z1765,(R Z5992 u28 28),Z1765,Z1765⟩,⟨Z2731,Z6644,Z2731,Z2731⟩,⟨Z3824,(R Z7153 u104 104),Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4331 u91 91),(R Z7322 u28 28),(R u65 Z69 65)⟩,⟨Z1082,(R Z5518 u93 93),Z1082,Z1082⟩,⟨(R u7 Z1984 7),Z6184,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z3033 57),Z6818,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z334,(R Z4659 u117 117),Z7577,Z334⟩,⟨(R u57 Z1245 57),Z5696,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u43 Z2248 43),Z6358,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z3458,Z6910,Z3458,Z3458⟩⟩,⟨⟨(R (R u12 Z571 12) u28 28),(R (R Z5050 u63 63) u127 127),(R Z7741 u28 28),(R (R u12 Z571 12) u28 28)⟩,⟨Z1659,(R (R Z5851 u63 63) u127 127),Z1659,Z1659⟩,⟨(R Z2582 u54 54),(R Z6514 u104 104),(R Z2582 u54 54),(R Z2582 u54 54)⟩,⟨Z3674,(R Z7048 u104 104),Z3674,Z3674⟩⟩,⟨⟨(R u65 Z843 65),Z5403,(R Z7826 u104 104),(R u65 Z843 65)⟩,⟨Z1820,Z6028,Z1820,Z1820⟩,⟨Z2826,(R Z6688 u104 104),Z2826,Z2826⟩,⟨Z3864,(R Z7195 u80 80),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),(R Z4396 u93 93),(R Z7431 u80 80),(R Z189 u76 76)⟩,⟨(R Z1127 u94 94),(R (R (R (R Z5565 u63 63) u93 93) u109 109) u127 127),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2036,Z6224,Z2036,Z2036⟩,⟨(R u126 Z3197 126),(R Z6851 u104 104),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4708 u63 63) u127 127),Z7604,(R u1 Z389 1)⟩,⟨(R Z1339 u94 94),Z5738,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R Z2289 u107 107),Z6400,(R Z2289 u107 107),(R Z2289 u107 107)⟩,⟨Z3527,(R Z6938 u80 80),Z3527,Z3527⟩⟩,⟨⟨(R (R Z651 u93 93) u109 109),Z5240,(R (R Z7764 u28 28) u116 116),(R (R Z651 u93 93) u109 109)⟩,⟨Z1712,(R (R Z5868 u63 63) u127 127),Z1712,Z1712⟩,⟨Z2629,(R (R Z6552 u28 28) u104 104),Z2629,Z2629⟩,⟨Z3719,(R Z7069 u80 80),Z3719,Z3719⟩⟩,⟨⟨(R u84 Z903 84),(R (R Z5426 u91 91) u93 93),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1837,Z6068,Z1837,Z1837⟩,⟨Z2884,Z6725,Z2884,Z2884⟩,⟨(R Z4068 u93 93),(R Z7228 u28 28),(R Z4068 u93 93),(R Z4068 u93 93)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4092 u109 109),(R Z7238 u28 28),(R u1 Z6 1)⟩,⟨Z908,(R Z5431 u91 91),Z908,Z908⟩,⟨Z1853,Z6080,Z1853,Z1853⟩,⟨(R (R Z2900 u54 54) u64 64),(R Z6738 u28 28),(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4416 u93 93),(R Z7441 u80 80),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1137 7),(R (R Z5577 u93 93) u117 117),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2052,(R Z6236 u80 80),Z2052,Z2052⟩,⟨Z3319,Z6857,Z3319,Z3319⟩⟩,⟨⟨(R u65 Z421 65),(R (R (R Z4719 u63 63) u117 117) u127 127),(R Z7621 u116 116),(R u65 Z421 65)⟩,⟨Z1358,(R Z5743 u117 117),Z1358,Z1358⟩,⟨(R Z2294 u76 76),(R Z6412 u28 28),(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z3546,Z6952,Z3546,Z3546⟩⟩,⟨⟨Z663,Z5247,Z7769,Z663⟩,⟨Z1726,Z5890,Z1726,Z1726⟩,⟨Z2651,(R (R Z6564 u28 28) u116 116),Z2651,Z2651⟩,⟨Z3739,(R Z7074 u80 80),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4243,(R Z7267 u104 104),(R u65 Z25 65)⟩,⟨(R u84 Z1002 84),(R Z5467 u91 91),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1894,Z6120,Z1894,Z1894⟩,⟨(R u121 Z2950 121),(R Z6759 u104 104),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z293,(R Z4484 u109 109),(R (R Z7463 u80 80) u104 104),Z293⟩,⟨(R u71 Z1174 71),Z5632,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2162 u46 46),(R Z6298 u80 80),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨Z3352,(R (R Z6876 u104 104) u116 116),Z3352,Z3352⟩⟩,⟨⟨Z483,(R Z4953 u91 91),Z7654,Z483⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z5782 u63 63) u127 127),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R (R Z2452 u107 107) u127 127),Z6448,(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3593,Z6986,Z3593,Z3593⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z5302 u63 63) u127 127),(R Z7787 u104 104),(R u7 Z719 7)⟩,⟨Z1754,(R Z5970 u80 80),Z1754,Z1754⟩,⟨Z2671,Z6608,Z2671,Z2671⟩,⟨Z3795,(R Z7123 u104 104),Z3795,Z3795⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4304,Z7289,(R u1 Z41 1)⟩,⟨Z1046,(R Z5500 u91 91),Z1046,Z1046⟩,⟨Z1956,(R Z6162 u116 116),Z1956,Z1956⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z6790 u80 80),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4586 u63 63) u127 127),Z7515,(R u71 Z322 71)⟩,⟨Z1223,(R (R Z5662 u63 63) u127 127),Z1223,Z1223⟩,⟨(R u43 Z2206 43),(R (R Z6332 u80 80) u104 104),(R u43 Z2206 43),(R u43 Z2206 43)⟩,⟨Z3390,(R Z6896 u104 104),Z3390,Z3390⟩⟩,⟨⟨(R u12 Z548 12),Z5018,Z7704,(R u12 Z548 12)⟩,⟨(R (R (R Z1605 u91 91) u93 93) u127 127),(R Z5835 u109 109),(R (R (R Z1605 u91 91) u93 93) u127 127),(R (R (R Z1605 u91 91) u93 93) u127 127)⟩,⟨(R u57 Z2515 57),(R Z6488 u116 116),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3633,Z7012,Z3633,Z3633⟩⟩,⟨⟨Z774,Z5360,(R Z7808 u104 104),Z774⟩,⟨Z1792,Z6004,Z1792,Z1792⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z6654 u104 104),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3830,(R (R Z7165 u104 104) u116 116),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4360 u91 91),(R Z7358 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1103,(R (R (R Z5531 u63 63) u93 93) u127 127),Z1103,Z1103⟩,⟨(R u7 Z1993 7),(R Z6194 u28 28),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R Z3092 u64 64),(R Z6839 u28 28),(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4672 u63 63) u127 127),(R Z7591 u28 28),(R u7 Z339 7)⟩,⟨Z1288,(R Z5702 u117 117),Z1288,Z1288⟩,⟨Z2254,Z6370,Z2254,Z2254⟩,⟨Z3489,(R Z6917 u80 80),Z3489,Z3489⟩⟩,⟨⟨Z609,Z5206,(R Z7747 u28 28),Z609⟩,⟨(R u1 Z1675 1),(R Z5857 u117 117),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R Z2607 u116 116),(R Z6526 u116 116),(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3691,Z7055,Z3691,Z3691⟩⟩,⟨⟨(R u65 Z856 65),Z5410,Z7831,(R u65 Z856 65)⟩,⟨Z1825,Z6040,Z1825,Z1825⟩,⟨(R Z2849 u63 63),(R Z6710 u116 116),(R Z2849 u63 63),(R Z2849 u63 63)⟩,⟨Z3875,(R (R Z7200 u80 80) u116 116),Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4120 u63 63) u127 127),(R Z7251 u28 28),(R u1 Z13 1)⟩,⟨(R Z938 u20 20),(R Z5440 u91 91),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R Z1868 u116 116),Z6092,(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R (R Z2926 u116 116) u128 128),Z6744,(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4432,(R (R Z7445 u28 28) u80 80),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1145 7),(R (R (R (R Z5583 u63 63) u93 93) u117 117) u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2056,Z6252,Z2056,Z2056⟩,⟨Z3324,(R Z6861 u116 116),Z3324,Z3324⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4731 u63 63) u127 127),(R Z7630 u116 116),(R u65 Z428 65)⟩,⟨(R Z1364 u28 28),(R Z5748 u117 117),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2313,Z6422,Z2313,Z2313⟩,⟨Z3551,(R Z6961 u28 28),Z3551,Z3551⟩⟩,⟨⟨Z683,Z5271,(R Z7774 u116 116),Z683⟩,⟨Z1735,Z5918,Z1735,Z1735⟩,⟨Z2657,Z6576,Z2657,Z2657⟩,⟨Z3759,(R Z7078 u80 80),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4252 u63 63) u127 127),(R Z7273 u104 104),(R u65 Z29 65)⟩,⟨(R u84 Z1010 84),(R (R Z5482 u91 91) u109 109),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R Z1920 u117 117),(R Z6130 u28 28),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u121 Z2954 121),Z6763,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z297,Z4506,(R (R Z7480 u80 80) u104 104),Z297⟩,⟨Z1197,(R Z5639 u117 117),Z1197,Z1197⟩,⟨Z2177,(R Z6308 u80 80),Z2177,Z2177⟩,⟨Z3359,Z6884,Z3359,Z3359⟩⟩,⟨⟨(R Z487 u76 76),(R Z4964 u91 91),Z7659,(R Z487 u76 76)⟩,⟨Z1554,(R (R Z5787 u63 63) u127 127),Z1554,Z1554⟩,⟨Z2461,Z6457,Z2461,Z2461⟩,⟨Z3609,(R Z6994 u28 28),Z3609,Z3609⟩⟩,⟨⟨(R u7 Z725 7),(R Z5307 u117 117),Z7791,(R u7 Z725 7)⟩,⟨Z1758,Z5978,Z1758,Z1758⟩,⟨Z2678,Z6620,Z2678,Z2678⟩,⟨Z3805,(R (R Z7132 u28 28) u104 104),Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4312 u63 63) u127 127),(R Z7295 u80 80),(R u65 Z62 65)⟩,⟨(R Z1072 u117 117),(R (R (R (R Z5505 u63 63) u91 91) u117 117) u127 127),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R (R Z1971 u104 104) u110 110),Z6170,(R (R Z1971 u104 104) u110 110),(R (R Z1971 u104 104) u110 110)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6799,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4636 u109 109) u117 117),(R Z7537 u116 116),(R u71 Z327 71)⟩,⟨(R u84 Z1227 84),Z5670,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u43 Z2212 43),(R (R Z6344 u80 80) u116 116),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z3441,Z6900,Z3441,Z3441⟩⟩,⟨⟨(R u12 Z555 12),Z5036,(R Z7734 u28 28),(R u12 Z555 12)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5842 u63 63) u127 127),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2542 121),Z6498,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3644,(R Z7038 u80 80),Z3644,Z3644⟩⟩,⟨⟨Z811,Z5376,(R Z7815 u116 116),Z811⟩,⟨(R Z1813 u107 107),(R Z6012 u104 104),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u126 Z2812 126),(R Z6668 u116 116),(R u126 Z2812 126),(R u126 Z2812 126)⟩,⟨Z3841,Z7179,Z3841,Z3841⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R Z4367 u63 63) u91 91) u127 127),(R Z7372 u104 104),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1112,(R Z5545 u93 93),Z1112,Z1112⟩,⟨(R u71 Z2016 71),Z6204,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3107,(R Z6844 u28 28),Z3107,Z3107⟩⟩,⟨⟨(R u7 Z343 7),Z4688,(R (R Z7595 u28 28) u116 116),(R u7 Z343 7)⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R Z5706 u63 63) u127 127),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2259,(R Z6382 u104 104),Z2259,Z2259⟩,⟨Z3500,Z6924,Z3500,Z3500⟩⟩,⟨⟨Z621,(R Z5220 u91 91),(R Z7753 u28 28),Z621⟩,⟨(R u65 Z1694 65),(R (R Z5861 u63 63) u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2612 u116 116),(R Z6536 u28 28),(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3708,Z7059,Z3708,Z3708⟩⟩,⟨⟨(R Z885 u20 20),(R (R Z5416 u63 63) u127 127),(R (R Z7844 u104 104) u116 116),(R Z885 u20 20)⟩,⟨Z1829,Z6048,Z1829,Z1829⟩,⟨(R (R Z2872 u117 117) u127 127),Z6715,(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩,⟨Z3879,Z7212,Z3879,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4221 u109 109),(R (R Z7255 u28 28) u116 116),(R u1 Z17 1)⟩,⟨(R u84 Z944 84),(R Z5449 u91 91),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1873,Z6102,Z1873,Z1873⟩,⟨(R u57 Z2935 57),(R Z6749 u80 80),(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨Z268,(R Z4453 u117 117),(R (R Z7450 u28 28) u80 80),Z268⟩,⟨(R u71 Z1158 71),(R (R Z5597 u63 63) u127 127),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u57 (R u43 Z2095 43) 57),Z6268,(R u57 (R u43 Z2095 43) 57),(R u57 (R u43 Z2095 43) 57)⟩,⟨Z3328,Z6866,Z3328,Z3328⟩⟩,⟨⟨Z446,Z4924,Z7639,Z446⟩,⟨(R u84 Z1435 84),(R (R (R Z5767 u63 63) u109 109) u127 127),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6432 u104 104),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3568,Z6973,Z3568,Z3568⟩⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R (R Z5288 u109 109) u117 117),Z7778,(R (R Z703 u94 94) u110 110)⟩,⟨Z1741,Z5954,Z1741,Z1741⟩,⟨(R Z2661 u116 116),Z6592,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3775,(R Z7090 u104 104),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4264,Z7277,(R u65 Z33 65)⟩,⟨(R (R u84 Z1019 84) u116 116),(R Z5491 u91 91),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1924,Z6140,Z1924,Z1924⟩,⟨(R u121 Z2958 121),(R Z6774 u104 104),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u7 Z309 7),Z4532,(R (R Z7488 u80 80) u116 116),(R u7 Z309 7)⟩,⟨(R Z1207 u20 20),(R Z5647 u117 117),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R Z2187 u110 110),(R Z6316 u80 80),(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3376,Z6888,Z3376,Z3376⟩⟩,⟨⟨(R Z492 u76 76),(R (R (R Z4978 u63 63) u93 93) u127 127),Z7675,(R Z492 u76 76)⟩,⟨(R Z1577 u63 63),(R (R (R Z5822 u63 63) u109 109) u127 127),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R (R Z2477 u46 46) u64 64),Z6466,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3614,(R Z6998 u28 28),Z3614,Z3614⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z5311 u63 63) u127 127),Z7795,(R u71 Z748 71)⟩,⟨Z1762,Z5986,Z1762,Z1762⟩,⟨(R Z2690 u20 20),(R Z6634 u104 104),(R Z2690 u20 20),(R Z2690 u20 20)⟩,⟨Z3818,(R Z7140 u104 104),Z3818,Z3818⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4322 u91 91),(R Z7299 u80 80),(R u65 Z66 65)⟩,⟨Z1076,(R Z5509 u93 93),Z1076,Z1076⟩,⟨(R (R Z1976 u104 104) u110 110),Z6178,(R (R Z1976 u104 104) u110 110),(R (R Z1976 u104 104) u110 110)⟩,⟨(R u57 (R u43 Z3021 43) 57),Z6811,(R u57 (R u43 Z3021 43) 57),(R u57 (R u43 Z3021 43) 57)⟩⟩,⟨⟨(R u71 Z331 71),(R (R (R Z4646 u63 63) u109 109) u127 127),(R Z7568 u28 28),(R u71 Z331 71)⟩,⟨(R u57 Z1239 57),Z5693,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u43 Z2244 43),Z6352,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3451,Z6905,Z3451,Z3451⟩⟩,⟨⟨(R u12 Z564 12),Z5045,(R Z7738 u28 28),(R u12 Z564 12)⟩,⟨(R (R (R Z1655 u80 80) u94 94) u128 128),(R Z5847 u117 117),(R (R (R Z1655 u80 80) u94 94) u128 128),(R (R (R Z1655 u80 80) u94 94) u128 128)⟩,⟨Z2560,Z6508,Z2560,Z2560⟩,⟨Z3656,(R Z7043 u28 28),Z3656,Z3656⟩⟩,⟨⟨(R u1 Z821 1),(R (R Z5381 u63 63) u127 127),Z7822,(R u1 Z821 1)⟩,⟨(R Z1817 u107 107),(R Z6022 u116 116),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u126 Z2818 126),(R (R Z6682 u104 104) u116 116),(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3861,(R (R Z7192 u28 28) u80 80),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u84 Z179 84),(R Z4384 u93 93),(R Z7425 u80 80),(R u84 Z179 84)⟩,⟨(R Z1123 u94 94),(R (R Z5561 u93 93) u109 109),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u71 Z2022 71),(R Z6214 u104 104),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R Z3121 u116 116),Z6848,(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨(R u71 Z366 71),Z4704,Z7599,(R u71 Z366 71)⟩,⟨Z1328,(R (R (R Z5731 u63 63) u109 109) u127 127),Z1328,Z1328⟩,⟨Z2280,(R Z6394 u116 116),Z2280,Z2280⟩,⟨Z3517,(R Z6934 u80 80),Z3517,Z3517⟩⟩,⟨⟨(R Z646 u93 93),(R Z5233 u93 93),(R (R Z7760 u28 28) u104 104),(R Z646 u93 93)⟩,⟨(R u65 Z1701 65),(R (R (R Z5865 u63 63) u117 117) u127 127),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2623,(R Z6548 u28 28),Z2623,Z2623⟩,⟨Z3715,(R Z7063 u104 104),Z3715,Z3715⟩⟩,⟨⟨(R u84 Z894 84),(R (R Z5420 u91 91) u93 93),(R Z7849 u116 116),(R u84 Z894 84)⟩,⟨Z1834,Z6056,Z1834,Z1834⟩,⟨(R Z2876 u127 127),Z6720,(R Z2876 u127 127),(R Z2876 u127 127)⟩,⟨Z4060,Z7223,Z4060,Z4060⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4231,Z7262,(R u65 Z21 65)⟩,⟨(R u84 Z997 84),(R (R Z5456 u91 91) u109 109),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1883,(R Z6112 u80 80),Z1883,Z1883⟩,⟨(R u57 Z2946 57),Z6755,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z284,(R (R Z4468 u63 63) u127 127),(R Z7457 u80 80),Z284⟩,⟨(R u71 Z1167 71),Z5611,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2157 u46 46),(R Z6288 u116 116),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z3337,Z6871,Z3337,Z3337⟩⟩,⟨⟨Z459,Z4947,(R Z7649 u28 28),Z459⟩,⟨Z1459,Z5776,Z1459,Z1459⟩,⟨(R (R (R Z2448 u107 107) u109 109) u127 127),Z6440,(R (R (R Z2448 u107 107) u109 109) u127 127),(R (R (R Z2448 u107 107) u109 109) u127 127)⟩,⟨Z3574,Z6978,Z3574,Z3574⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z5297 u63 63) u127 127),(R Z7782 u104 104),(R u7 Z710 7)⟩,⟨Z1749,Z5962,Z1749,Z1749⟩,⟨Z2665,Z6598,Z2665,Z2665⟩,⟨Z3782,Z7109,Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4283 u109 109),(R Z7284 u104 104),(R u1 Z37 1)⟩,⟨Z1023,(R Z5496 u91 91),Z1023,Z1023⟩,⟨Z1937,(R Z6150 u104 104),Z1937,Z1937⟩,⟨(R u121 Z2962 121),(R Z6785 u80 80),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4551 u63 63) u127 127),Z7505,(R u7 Z317 7)⟩,⟨Z1217,(R (R Z5652 u63 63) u127 127),Z1217,Z1217⟩,⟨(R u43 Z2198 43),(R Z6324 u80 80),(R u43 Z2198 43),(R u43 Z2198 43)⟩,⟨Z3384,Z6892,Z3384,Z3384⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R (R Z4990 u63 63) u127 127),(R Z7693 u28 28),(R (R Z541 u76 76) u107 107)⟩,⟨(R (R (R Z1601 u91 91) u93 93) u127 127),(R Z5829 u109 109),(R (R (R Z1601 u91 91) u93 93) u127 127),(R (R (R Z1601 u91 91) u93 93) u127 127)⟩,⟨(R (R (R (R Z2506 u80 80) u104 104) u110 110) u128 128),(R Z6476 u104 104),(R (R (R (R Z2506 u80 80) u104 104) u110 110) u128 128),(R (R (R (R Z2506 u80 80) u104 104) u110 110) u128 128)⟩,⟨Z3619,Z7005,Z3619,Z3619⟩⟩,⟨⟨(R u12 Z764 12),(R Z5338 u93 93),(R Z7801 u116 116),(R u12 Z764 12)⟩,⟨(R u43 Z1767 43),Z5994,(R u43 Z1767 43),(R u43 Z1767 43)⟩,⟨Z2732,(R Z6646 u116 116),Z2732,Z2732⟩,⟨Z3825,(R Z7156 u116 116),Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4339 u91 91) u109 109),Z7323,(R u65 Z70 65)⟩,⟨Z1088,(R (R (R Z5520 u63 63) u93 93) u127 127),Z1088,Z1088⟩,⟨(R u7 Z1986 7),Z6188,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 (R u43 Z3034 43) 57),Z6822,(R u57 (R u43 Z3034 43) 57),(R u57 (R u43 Z3034 43) 57)⟩⟩,⟨⟨(R u7 Z335 7),Z4664,(R Z7578 u28 28),(R u7 Z335 7)⟩,⟨(R u57 Z1248 57),(R (R Z5697 u63 63) u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u43 (R u12 Z2249 12) 43),Z6360,(R u43 (R u12 Z2249 12) 43),(R u43 (R u12 Z2249 12) 43)⟩,⟨Z3469,Z6911,Z3469,Z3469⟩⟩,⟨⟨(R (R u12 Z572 12) u28 28),(R (R (R Z5053 u63 63) u117 117) u127 127),(R Z7742 u28 28),(R (R u12 Z572 12) u28 28)⟩,⟨(R u1 Z1663 1),(R (R Z5852 u63 63) u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2585 u54 54),(R Z6516 u104 104),(R Z2585 u54 54),(R Z2585 u54 54)⟩,⟨Z3675,Z7049,Z3675,Z3675⟩⟩,⟨⟨(R u65 Z849 65),Z5405,Z7827,(R u65 Z849 65)⟩,⟨Z1821,Z6030,Z1821,Z1821⟩,⟨Z2828,(R Z6694 u116 116),Z2828,Z2828⟩,⟨Z3866,(R Z7196 u80 80),Z3866,Z3866⟩⟩⟩,⟨⟨⟨Z194,(R Z4400 u93 93),(R (R Z7434 u28 28) u80 80),Z194⟩,⟨(R Z1128 u94 94),(R Z5570 u93 93),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2041,(R Z6226 u116 116),Z2041,Z2041⟩,⟨(R u126 Z3204 126),Z6852,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4711 u117 117),Z7612,(R u1 Z392 1)⟩,⟨(R Z1340 u94 94),(R Z5739 u117 117),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R (R Z2290 u76 76) u107 107),Z6404,(R (R Z2290 u76 76) u107 107),(R (R Z2290 u76 76) u107 107)⟩,⟨Z3531,(R Z6939 u80 80),Z3531,Z3531⟩⟩,⟨⟨Z652,Z5241,(R Z7765 u28 28),Z652⟩,⟨Z1715,(R Z5869 u117 117),Z1715,Z1715⟩,⟨Z2630,(R Z6554 u28 28),Z2630,Z2630⟩,⟨Z3722,(R Z7070 u80 80),Z3722,Z3722⟩⟩,⟨⟨(R u84 Z904 84),(R (R (R Z5427 u91 91) u93 93) u117 117),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1838,Z6070,Z1838,Z1838⟩,⟨Z2885,Z6728,Z2885,Z2885⟩,⟨Z4074,Z7229,Z4074,Z4074⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35939 ok35939)
